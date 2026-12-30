/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.ShortExact
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.ScalarIsogeny
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Center

/-!
# The symplectic group covers the center quotient of the symplectic similitude group

Every symplectic similitude over an algebraically closed field is the product of a scalar matrix and
a symplectic matrix. So the composite `Sp₂ₘ → GSp₂ₘ → GSp₂ₘ / Z` of the inclusion with the quotient
by the center is surjective on points over algebraically closed fields, and its kernel is the center
of `Sp₂ₘ`. This is used to transfer properties of `Sp₂ₘ` to the adjoint group of `GSp₂ₘ`.

Since the formation of `Sp₂ₘ` commutes with change of the base, the same holds for the homomorphism
from `Sp₂ₘ` over an extension `K` of `k` to the scalar extension of `GSp₂ₘ / Z`.

## Main definitions

* `TauCeti.SymplecticSimilitude.symplecticCenterQuotientMap`: the homomorphism
  `Sp₂ₘ → GSp₂ₘ / Z`, in coordinates.
* `TauCeti.SymplecticSimilitude.symplecticCenterQuotientBaseChangeMap`: the homomorphism
  `Sp₂ₘ → (GSp₂ₘ / Z)_K` over an extension `K` of the base field.

## Main results

* `TauCeti.SymplecticSimilitude.mapDomain_symplecticCenterQuotientMap_eq_one_iff`: its kernel on
  points is the center of `Sp₂ₘ`.
* `TauCeti.SymplecticSimilitude.mapDomain_symplecticCenterQuotientMap_surjective`: it is surjective
  on points over algebraically closed fields.
* `TauCeti.SymplecticSimilitude.mapDomain_symplecticCenterQuotientBaseChangeMap_eq_one_iff` and
  `TauCeti.SymplecticSimilitude.mapDomain_symplecticCenterQuotientBaseChangeMap_surjective`: the
  same statements after base change.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.SymplecticSimilitude

open ConstantFormSimilitude (kernelInclusionCoordinateMap)

universe u v

variable (k : Type u) [Field k] (m : ℕ)

/-- **The homomorphism `Sp₂ₘ → GSp₂ₘ / Z`** from the symplectic group to the quotient of the
symplectic similitude group by its center, in coordinates. -/
noncomputable def symplecticCenterQuotientMap :
    (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)).centerQuotient.obj ⟶
      Symplectic.coordinateHopfAlgebra k m :=
  (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)).centerQuotientι ≫
    kernelInclusionCoordinateMap k (m + m) (JFin m k)

/-- `symplecticCenterQuotientMap` is the inclusion `Sp₂ₘ → GSp₂ₘ` followed by the quotient by the
center. -/
theorem symplecticCenterQuotientMap_def :
    symplecticCenterQuotientMap k m =
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)).centerQuotientι ≫
        kernelInclusionCoordinateMap k (m + m) (JFin m k) :=
  (rfl)

variable {k m}

/-- On points `symplecticCenterQuotientMap` is the inclusion `Sp₂ₘ → GSp₂ₘ` followed by the quotient
by the center. -/
theorem mapDomain_symplecticCenterQuotientMap {A : Type*} [CommRing A] [Algebra k A]
    (q : WithConv (Symplectic.coordinateHopfAlgebra k m →ₐ[k] A)) :
    BialgHom.mapDomain (symplecticCenterQuotientMap k m).hom q =
      BialgHom.mapDomain
        (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)).centerQuotientι.hom
        (BialgHom.mapDomain (kernelInclusionCoordinateMap k (m + m) (JFin m k)).hom q) := by
  rw [symplecticCenterQuotientMap_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply]

/-- **The kernel of `Sp₂ₘ → GSp₂ₘ / Z` on points is the center of `Sp₂ₘ`.** -/
theorem mapDomain_symplecticCenterQuotientMap_eq_one_iff {A : Type*} [CommRing A] [Algebra k A]
    {q : WithConv (Symplectic.coordinateHopfAlgebra k m →ₐ[k] A)} :
    BialgHom.mapDomain (symplecticCenterQuotientMap k m).hom q = 1 ↔
      Symplectic.pointsMulEquiv k m (A := A) q ∈ Subgroup.center (GLSymplecticFin m A) := by
  rw [mapDomain_symplecticCenterQuotientMap,
    FiniteTypeCommHopfAlgCat.mapDomain_centerQuotientι_eq_one_iff]
  refine ⟨fun hq ↦ Subgroup.mem_center_iff.2 fun h ↦ ?_, fun hq ↦ ?_⟩
  · obtain ⟨h, rfl⟩ := (Symplectic.pointsMulEquiv k m (A := A)).surjective h
    -- The inclusion of `Sp₂ₘ` is injective on points, so it reflects commutation.
    have hc : Commute h q := .of_map (BialgHom.mapDomain_injective_of_surjective _
      (ConstantFormSimilitude.kernelInclusionCoordinateMap_surjective k (m + m) (JFin m k)))
        (hq.commute _).symm
    exact (hc.map (Symplectic.pointsMulEquiv k m (A := A))).eq
  · obtain ⟨c, hc, hc2⟩ := (GLSymplecticFin.mem_center_iff _).1 hq
    refine ConstantFormSimilitude.isCentralPoint_of_pointsMulEquiv_fst_eq_scalar
      (c := Units.mkOfMulEqOne c c (by rw [← sq, hc2])) ?_
    rw [coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap]
    exact Units.ext (by rw [hc, Matrix.GeneralLinearGroup.coe_scalar, Units.val_mkOfMulEqOne])

/-- **`Sp₂ₘ → GSp₂ₘ / Z` is surjective on points over algebraically closed fields**: a similitude
becomes symplectic after division by a square root of its multiplier. -/
theorem mapDomain_symplecticCenterQuotientMap_surjective (L : Type*) [Field L] [IsAlgClosed L]
    [Algebra k L] :
    Function.Surjective (BialgHom.mapDomain (A := L) (symplecticCenterQuotientMap k m).hom) := by
  let G := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)
  intro p
  obtain ⟨g, rfl⟩ := CommHopfAlgCat.mapDomain_surjective_of_injective L G.centerQuotientι
    G.faithfullyFlat_centerQuotientι.injective p
  obtain ⟨⟨r, h⟩, hh⟩ :=
    (ConstantFormSimilitude.scalarMulPoints_surjective_iff k (m + m) (JFin m k)).2
      (fun _ ↦ Units.isSquare_coe_iff.1 (IsAlgClosed.isSquare _)) (pointsMulEquiv k m L g)
  have hmem : (h : GL (Fin (m + m)) L) ∈ GLSymplecticFin m L :=
    GLSymplecticFin.mem_iff.2 (by simpa using (ConstantForm.mem_pointsSubgroup_iff _).1 h.property)
  -- The similitude `g` is the product of the scalar `r` and the symplectic matrix `h`.
  let z := (pointsMulEquiv k m L).symm
    (ConstantFormSimilitude.scalarMulPoints k (m + m) (JFin m k) L (r, 1))
  let q := (Symplectic.pointsMulEquiv k m (A := L)).symm ⟨h, hmem⟩
  have hz : HopfAlgebra.IsCentralPoint z :=
    ConstantFormSimilitude.isCentralPoint_of_pointsMulEquiv_fst_eq_scalar
      (c := r) (by simp [z])
  have hg : g =
      z * BialgHom.mapDomain (kernelInclusionCoordinateMap k (m + m) (JFin m k)).hom q := by
    apply (pointsMulEquiv k m L).injective
    refine Subtype.ext ?_
    rw [map_mul, Subgroup.coe_mul, coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, ← hh]
    exact Prod.ext (by simp) (by simp)
  refine ⟨q, ?_⟩
  rw [mapDomain_symplecticCenterQuotientMap, hg, map_mul,
    G.mapDomain_centerQuotientι_eq_one_iff.2 hz, one_mul]

/-! ### Base change -/

section BaseChange

variable (k) (K : Type max u v) [CommRing K] [Algebra k K] (m)

/-- **The homomorphism `Sp₂ₘ → (GSp₂ₘ / Z)_K`** over a `k`-algebra `K`, in coordinates: the scalar
extension of `symplecticCenterQuotientMap`, read on `Sp₂ₘ` over `K`. -/
noncomputable def symplecticCenterQuotientBaseChangeMap :
    CommHopfAlgCat.baseChange (K := K)
        (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)).centerQuotient.obj ⟶
      Symplectic.coordinateHopfAlgebra K m :=
  CommHopfAlgCat.baseChangeMap (symplecticCenterQuotientMap k m) ≫
    (Symplectic.coordinateHopfAlgebraBaseChangeIso k K m).hom

/-- `symplecticCenterQuotientBaseChangeMap` is the scalar extension of
`symplecticCenterQuotientMap`, composed with the base-change isomorphism of `Sp₂ₘ`. -/
theorem symplecticCenterQuotientBaseChangeMap_def :
    symplecticCenterQuotientBaseChangeMap k m K =
      CommHopfAlgCat.baseChangeMap (symplecticCenterQuotientMap k m) ≫
        (Symplectic.coordinateHopfAlgebraBaseChangeIso k K m).hom :=
  (rfl)

variable {k K m} {A : Type*} [CommRing A] [Algebra K A] [Algebra k A] [IsScalarTower k K A]

/-- The point of `GSp₂ₘ / Z` over `k` underlying the image of a point of `Sp₂ₘ` over `K` is the
image of the underlying point of `Sp₂ₘ` over `k`. -/
theorem baseChangePointsMulEquiv_symm_mapDomain_symplecticCenterQuotientBaseChangeMap
    (q : WithConv (Symplectic.coordinateHopfAlgebra K m →ₐ[K] A)) :
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (R := A)).symm
        (BialgHom.mapDomain (symplecticCenterQuotientBaseChangeMap k m K).hom q) =
      BialgHom.mapDomain (symplecticCenterQuotientMap k m).hom
        ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (R := A)).symm
          (BialgHom.mapDomain
            (Symplectic.coordinateHopfAlgebraBaseChangeIso k K m).hom.hom q)) := by
  rw [symplecticCenterQuotientBaseChangeMap_def,
    CommHopfAlgCat.baseChangePointsMulEquiv_symm_mapDomain_baseChangeMap_comp]

variable (k) in
/-- **The kernel of `Sp₂ₘ → (GSp₂ₘ / Z)_K` on points is the center of `Sp₂ₘ`.** -/
theorem mapDomain_symplecticCenterQuotientBaseChangeMap_eq_one_iff
    {q : WithConv (Symplectic.coordinateHopfAlgebra K m →ₐ[K] A)} :
    BialgHom.mapDomain (symplecticCenterQuotientBaseChangeMap k m K).hom q = 1 ↔
      Symplectic.pointsMulEquiv K m (A := A) q ∈ Subgroup.center (GLSymplecticFin m A) := by
  rw [← MulEquiv.map_eq_one_iff (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (R := A)).symm,
    baseChangePointsMulEquiv_symm_mapDomain_symplecticCenterQuotientBaseChangeMap,
    mapDomain_symplecticCenterQuotientMap_eq_one_iff,
    Symplectic.pointsMulEquiv_baseChangePointsMulEquiv_symm_mapDomain]

/-- **`Sp₂ₘ → (GSp₂ₘ / Z)_K` is surjective on points over algebraically closed fields.** -/
theorem mapDomain_symplecticCenterQuotientBaseChangeMap_surjective (L : Type*) [Field L]
    [IsAlgClosed L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    Function.Surjective
      (BialgHom.mapDomain (A := L) (symplecticCenterQuotientBaseChangeMap k m K).hom) := by
  intro p
  let e := AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (R := L)
    (A := (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)).centerQuotient.obj)
  obtain ⟨q, hq⟩ := mapDomain_symplecticCenterQuotientMap_surjective (m := m) L (e.symm p)
  -- Read the point `q` of `Sp₂ₘ` over `k` as a point `q'` over `K`.
  let i := Symplectic.coordinateHopfAlgebraBaseChangeIso k K m
  let q' := AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (R := L) q
  have hi : BialgHom.mapDomain i.hom.hom (BialgHom.mapDomain i.inv.hom q') = q' := by
    rw [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]
    exact CommHopfAlgCat.toConv_comp_inv_comp_hom i (A := CommAlgCat.of K L) q'
  refine ⟨BialgHom.mapDomain i.inv.hom q', e.symm.injective ?_⟩
  rw [baseChangePointsMulEquiv_symm_mapDomain_symplecticCenterQuotientBaseChangeMap, hi,
    MulEquiv.symm_apply_apply, hq]

end BaseChange

end TauCeti.SymplecticSimilitude
