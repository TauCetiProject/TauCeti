/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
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

## Main definitions

* `TauCeti.SymplecticSimilitude.symplecticCenterQuotientMap`: the homomorphism
  `Sp₂ₘ → GSp₂ₘ / Z`, in coordinates.

## Main results

* `TauCeti.SymplecticSimilitude.mapDomain_symplecticCenterQuotientMap_eq_one_iff`: its kernel on
  points is the center of `Sp₂ₘ`.
* `TauCeti.SymplecticSimilitude.mapDomain_symplecticCenterQuotientMap_surjective`: it is surjective
  on points over algebraically closed fields.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.SymplecticSimilitude

open ConstantFormSimilitude (kernelInclusionCoordinateMap)

universe u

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
theorem mapDomain_symplecticCenterQuotientMap {A : Type u} [CommRing A] [Algebra k A]
    (q : WithConv (Symplectic.coordinateHopfAlgebra k m →ₐ[k] A)) :
    BialgHom.mapDomain (symplecticCenterQuotientMap k m).hom q =
      BialgHom.mapDomain
        (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)).centerQuotientι.hom
        (BialgHom.mapDomain (kernelInclusionCoordinateMap k (m + m) (JFin m k)).hom q) :=
  ofConv_injective (AlgHom.ext fun x ↦ by
    simp only [symplecticCenterQuotientMap, BialgHom.mapDomain_apply_apply,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply])

/-- **The kernel of `Sp₂ₘ → GSp₂ₘ / Z` on points is the center of `Sp₂ₘ`.** -/
theorem mapDomain_symplecticCenterQuotientMap_eq_one_iff {A : Type u} [CommRing A] [Algebra k A]
    {q : WithConv (Symplectic.coordinateHopfAlgebra k m →ₐ[k] A)} :
    BialgHom.mapDomain (symplecticCenterQuotientMap k m).hom q = 1 ↔
      Symplectic.pointsMulEquiv k m (A := A) q ∈ Subgroup.center (GLSymplecticFin m A) := by
  rw [mapDomain_symplecticCenterQuotientMap,
    FiniteTypeCommHopfAlgCat.mapDomain_centerQuotientι_eq_one_iff]
  refine ⟨fun hq ↦ Subgroup.mem_center_iff.2 fun h ↦ ?_, fun hq ↦ ?_⟩
  · obtain ⟨h, rfl⟩ := (Symplectic.pointsMulEquiv k m (A := A)).surjective h
    have hc := (hq.commute (BialgHom.mapDomain
      (kernelInclusionCoordinateMap k (m + m) (JFin m k)).hom h)).map (pointsMulEquiv k m A)
    have hc' := congrArg (fun p : pointsSubgroup k m A ↦ (p : GL (Fin (m + m)) A × Aˣ).1) hc.eq
    have hfst (p : WithConv (Symplectic.coordinateHopfAlgebra k m →ₐ[k] A)) :=
      congrArg Prod.fst (coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap p)
    exact Subtype.ext ((congrArg₂ (· * ·) (hfst h) (hfst q)).symm.trans
      (hc'.symm.trans (congrArg₂ (· * ·) (hfst q) (hfst h))))
  · obtain ⟨c, hc, hc2⟩ := (GLSymplecticFin.mem_center_iff _).1 hq
    refine ConstantFormSimilitude.isCentralPoint_of_pointsMulEquiv_fst_eq_scalar
      (c := Units.mkOfMulEqOne c c (by rw [← sq, hc2])) ?_
    rw [coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap]
    exact Units.ext hc

/-- **`Sp₂ₘ → GSp₂ₘ / Z` is surjective on points over algebraically closed fields**: a similitude
becomes symplectic after division by a square root of its multiplier. -/
theorem mapDomain_symplecticCenterQuotientMap_surjective (L : Type u) [Field L] [IsAlgClosed L]
    [Algebra k L] :
    Function.Surjective (BialgHom.mapDomain (A := L) (symplecticCenterQuotientMap k m).hom) := by
  let G := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)
  intro p
  obtain ⟨g, rfl⟩ := CommHopfAlgCat.mapDomain_surjective_of_injective L G.centerQuotientι
    G.faithfullyFlat_centerQuotientι.injective p
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (multiplierPoints k m L (pointsMulEquiv k m L g) : L) two_pos
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact Units.ne_zero _ (hr.symm.trans (zero_pow two_ne_zero))
  obtain ⟨h, hh⟩ := ConstantFormSimilitude.exists_scalarMulPoints_eq k (m + m) (JFin m k)
    (pointsMulEquiv k m L g) (r := Units.mk0 r hr0) (Units.ext hr)
  have hmem : (h : GL (Fin (m + m)) L) ∈ GLSymplecticFin m L :=
    GLSymplecticFin.mem_iff.2 (by simpa using (ConstantForm.mem_pointsSubgroup_iff _).1 h.property)
  -- The similitude `g` is the product of the scalar `r` and the symplectic matrix `h`.
  let z := (pointsMulEquiv k m L).symm
    (ConstantFormSimilitude.scalarMulPoints k (m + m) (JFin m k) L (Units.mk0 r hr0, 1))
  let q := (Symplectic.pointsMulEquiv k m (A := L)).symm ⟨h, hmem⟩
  have hz : HopfAlgebra.IsCentralPoint z :=
    ConstantFormSimilitude.isCentralPoint_of_pointsMulEquiv_fst_eq_scalar
      (c := Units.mk0 r hr0) (by simp [z])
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

end TauCeti.SymplecticSimilitude
