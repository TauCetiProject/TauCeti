/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Family
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Product.Map
import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.LinearAlgebra.Dual.Basis

/-!
# The torus and the root lines in the Lie algebra of a Chevalley group over the integers

Let `D` be a Chevalley datum with group scheme `G_D` over `ℤ`. We prove that the cotangent space of
`G_D` at the identity is the product of those of the torus and of the root subgroups. So `Lie G_D`
is spanned by the images of the Lie algebra of the torus and of those of the root subgroups, the
root lines. Here the Lie algebra is the dual of the cotangent space at the identity.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.bijective_cotangentSpaceFamilyMap`: the cotangent space of
  `G_D` at the identity is the product of those of the torus and of the root subgroups.
* `TauCeti.DynkinType.ChevalleyDatum.free_cotangentSpace_coordinateHopfAlgebra`: the cotangent
  space of `G_D` at the identity is free over `ℤ`.
* `TauCeti.DynkinType.ChevalleyDatum.finrank_cotangentSpace`: the rank of the cotangent space of
  `G_D` at the identity over `ℤ` is the rank of `t` plus the number of roots.
* `TauCeti.DynkinType.ChevalleyDatum.finrank_dual_cotangentSpace`: the Lie algebra of `G_D`
  over `ℤ` has the same rank. The versions of both with the suffix `_baseChange` are over every
  nontrivial commutative ring.
* `TauCeti.DynkinType.ChevalleyDatum.range_dualCotangentMap_sup_iSup_range_eq_top`: `Lie G_D` is
  spanned by the images of the Lie algebra of the torus and of those of the root subgroups.

## References

* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, 4.1.2.
-/

open TauCeti.AdditiveGroup TrivSqZeroExt WithConv

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

section Coordinates

/-! The generic point of the big cell is a product of root elements over two lists `lₙ` and `lₚ`,
with a torus element between them. We assume its image in the points over `A` in this form. -/

variable {A : Type} [CommRing A] {lₙ lₚ : List (Fin t.numRoots)}
    (hprod : ∀ (a : Fin t.numRoots → A) (s : Fin t.rank → Aˣ),
      (D.pointsPresentation _).map (D.pointsPresentation A) (bigCellCoordinateRingLift a s)
        D.genericBigCellPoint = D.rootProd lₙ A a * D.torusPoints A s * D.rootProd lₚ A a)
include hprod

/-- The product map of the torus and the root subgroups evaluates the generic point of the big cell
at the coordinates. -/
private theorem mulEquiv_productPoint [Algebra ℤ A] (s : Fin t.rank → Aˣ)
    (a : Fin t.numRoots → A) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      (BialgHom.productPoint D.torusCoordinateMap.hom
        (fun γ ↦ (D.rootSubgroupCoordinateMap γ).hom) lₙ lₚ (SplitTorus.pointsMulEquiv.symm s)
        fun γ ↦ gaPointsMulEquiv.symm (.ofAdd (a γ))) =
    (D.pointsPresentation _).map (D.pointsPresentation A) (bigCellCoordinateRingLift a s)
      D.genericBigCellPoint := by
  have htorus : (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      (D.torusCoordinateMap.hom.mapDomain (SplitTorus.pointsMulEquiv.symm s)) =
        D.torusPoints A s := by
    rw [mulEquiv_mapDomain_torusCoordinateMap, MulEquiv.apply_symm_apply]
  have hroot (γ) : (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)
      ((D.rootSubgroupCoordinateMap γ).hom.mapDomain (gaPointsMulEquiv.symm (.ofAdd (a γ)))) =
        D.rootSubgroupPoints γ A (.ofAdd (a γ)) := by
    rw [mulEquiv_mapDomain_rootSubgroupCoordinateMap, MulEquiv.apply_symm_apply]
  rw [hprod, BialgHom.productPoint_def, rootProd_def, rootProd_def]
  simp only [map_mul, map_list_prod, List.map_map, Function.comp_def, htorus, hroot]

/-- A product of points of the torus and the root subgroups in the order of the big cell is the
identity only if all factors are. -/
private theorem eq_one_of_productPoint_eq_one {_ : Algebra ℤ A}
    {q : WithConv (MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ)) →ₐ[ℤ] A)}
    {a : Fin t.numRoots → WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)}
    (h : BialgHom.productPoint D.torusCoordinateMap.hom
      (fun γ ↦ (D.rootSubgroupCoordinateMap γ).hom) lₙ lₚ q a = 1) : q = 1 ∧ ∀ γ, a γ = 1 := by
  obtain ⟨s, rfl⟩ := SplitTorus.pointsMulEquiv.symm.surjective q
  obtain ⟨b, rfl⟩ : ∃ b : Fin t.numRoots → A,
      (fun γ ↦ gaPointsMulEquiv.symm (.ofAdd (b γ))) = a :=
    ⟨fun γ ↦ (gaPointsMulEquiv (a γ)).toAdd, by simp⟩
  have hE := D.mulEquiv_productPoint hprod s b
  rw [h, map_one, ← map_one (D.torusPoints A),
    ← map_genericBigCellPoint_bigCellCoordinateRingLift_zero] at hE
  have hf := D.map_genericBigCellPoint_injective A hE
  constructor
  · rw [MulEquiv.map_eq_one_iff]
    refine funext fun i ↦ Units.ext ?_
    simpa using (congr($hf (t.bigCellTorusCoordinate i))).symm
  · intro γ
    rw [MulEquiv.map_eq_one_iff, ofAdd_eq_one]
    simpa using (congr($hf (t.bigCellRootCoordinate γ))).symm

/-- A point whose image under a local homomorphism is the identity is a product of points of the
torus and the root subgroups. -/
private theorem exists_productPoint_eq {B : Type} [CommRing B] {i : Algebra ℤ A} {j : Algebra ℤ B}
    {k : A →ₐ[ℤ] B} {g : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)}
    (hg : AlgHom.mapValue k g = 1) (hk : IsLocalHom (k : A →+* B)) :
    ∃ (q : WithConv (MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ)) →ₐ[ℤ] A))
      (a : Fin t.numRoots → WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A)),
      BialgHom.productPoint D.torusCoordinateMap.hom
        (fun γ ↦ (D.rootSubgroupCoordinateMap γ).hom) lₙ lₚ q a = g := by
  -- The points of `D` are defined with the canonical `ℤ`-algebra structures.
  obtain rfl : i = Ring.toIntAlgebra A := Subsingleton.elim _ _
  obtain rfl : j = Ring.toIntAlgebra B := Subsingleton.elim _ _
  have hmap := GeneralLinear.IntegralPointsPresentation.mulEquiv_mapPoints
    (D.pointsPresentation A) (D.pointsPresentation B) (CommAlgCat.ofHom k) g
  rw [HopfAlgebra.mapPoints_apply, ← AlgHom.mapValue_apply, CommAlgCat.hom_ofHom, hg,
    map_one] at hmap
  obtain ⟨y, hy⟩ := (D.map_mem_range_bigCellMul_iff_of_isLocalHom (k : A →+* B)).1
    ⟨1, (D.bigCellMul_one B).trans hmap⟩
  obtain ⟨b, hb⟩ := D.exists_map_genericBigCellPoint_eq_bigCellMul y
  exact ⟨_, _, ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).injective
    ((D.mulEquiv_productPoint hprod y.2.1 b).trans (hb.trans hy))⟩

end Coordinates

public section

/-- **The cotangent space of a Chevalley group over `ℤ`** at the identity is the product of those of
the torus and of the root subgroups. -/
theorem bijective_cotangentSpaceFamilyMap :
    Function.Bijective (BialgHom.cotangentSpaceFamilyMap (R := ℤ) D.torusCoordinateMap.hom
      fun γ ↦ (D.rootSubgroupCoordinateMap γ).hom) := by
  refine BialgHom.bijective_cotangentSpaceFamilyMap_of_productPoint (l₁ := t.negRootList ht)
    (l₂ := t.posRootList ht) ?_ ?_
  -- A point over `B[ε]` that reduces to the identity over `B` lies in the big cell, since
  -- `B[ε] → B` is a local homomorphism.
  · intro B _ _ g hg
    obtain ⟨q, a, rfl⟩ := D.exists_productPoint_eq D.map_genericBigCellPoint hg
      ⟨fun _ ↦ isUnit_iff_isUnit_fst.2⟩
    rw [BialgHom.mapValue_productPoint] at hg
    obtain ⟨hq, ha⟩ := D.eq_one_of_productPoint_eq_one D.map_genericBigCellPoint hg
    exact ⟨q, a, hq, ha, rfl⟩
  -- Uniqueness holds for all points, not only for those over the identity.
  · intro B _ _ q a _ _ h
    exact D.eq_one_of_productPoint_eq_one D.map_genericBigCellPoint h

section Rank

open scoped TensorProduct
open Derivation

-- Use the `ℤ`-module structures of the coordinate algebra and its cotangent space, rather than
-- those of the underlying additive groups.
attribute [local instance high] Algebra.toModule Ideal.instModuleCotangentOfAlgebra

/-- The cotangent space of the group scheme of a Chevalley datum at the identity is free over `ℤ`,
since it is the product of those of the torus and of the root subgroups. -/
instance free_cotangentSpace_coordinateHopfAlgebra :
    Module.Free ℤ (Bialgebra.CotangentSpace ℤ D.coordinateHopfAlgebra) := by
  have : Algebra.Smooth ℤ (MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ))) :=
    SplitTorus.algebraSmooth_coordinateRing ℤ (Fin t.rank)
  have : Module.Projective ℤ (Bialgebra.CotangentSpace ℤ D.coordinateHopfAlgebra) :=
    .of_equiv (LinearEquiv.ofBijective _ D.bijective_cotangentSpaceFamilyMap).symm
  exact Module.free_of_finite_type_torsion_free'

/-- The cotangent space at the identity of a Chevalley group over `ℤ` has rank the rank of the root
system plus the number of roots. This is tagged `simp↓` to match before the coordinate algebra is
unfolded. -/
@[simp↓]
theorem finrank_cotangentSpace :
    Module.finrank ℤ (Bialgebra.CotangentSpace ℤ D.coordinateHopfAlgebra) =
      t.rank + t.numRoots := by
  let e := (LinearEquiv.ofBijective _ D.bijective_cotangentSpaceFamilyMap).dualMap.symm.trans
    ((Module.dualProdDualEquivDual ℤ _ _).symm.trans
      ((cotangentLinearEquiv.trans SplitTorus.tangentLinearEquiv).prodCongr
        ((LinearMap.lsum ℤ _ ℤ).symm.trans (LinearEquiv.piCongrRight fun _ ↦
          cotangentLinearEquiv.trans AdditiveGroup.gaTangentLinearEquiv))))
  rw [← Module.dual_finrank_eq, e.finrank_eq]
  simp

/-- The cotangent space at the identity of a Chevalley group over a nontrivial commutative ring `K`
has rank the rank of the root system plus the number of roots. This is tagged `simp↓` for the same
reason as `TauCeti.DynkinType.ChevalleyDatum.finrank_cotangentSpace`. -/
@[simp↓]
theorem finrank_cotangentSpace_baseChange (K : Type*) [CommRing K] [Nontrivial K] :
    Module.finrank K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)) =
      t.rank + t.numRoots := by
  rw [← (Bialgebra.cotangentSpaceBaseChangeEquiv ℤ K D.coordinateHopfAlgebra).finrank_eq,
    Module.finrank_baseChange, finrank_cotangentSpace]

/-- **The rank of the Lie algebra of a Chevalley group over `ℤ`** is the rank of the root
system plus the number of roots. This is tagged `simp↓` for the same reason as
`TauCeti.DynkinType.ChevalleyDatum.finrank_cotangentSpace`. -/
@[simp↓]
theorem finrank_dual_cotangentSpace :
    Module.finrank ℤ (Module.Dual ℤ (Bialgebra.CotangentSpace ℤ D.coordinateHopfAlgebra)) =
      t.rank + t.numRoots := by
  rw [Module.dual_finrank_eq, finrank_cotangentSpace]

/-- **The rank of the Lie algebra of a Chevalley group over a nontrivial commutative ring `K`** is
the rank of the root system plus the number of roots. This is tagged `simp↓` for the same reason as
`TauCeti.DynkinType.ChevalleyDatum.finrank_cotangentSpace`. -/
@[simp↓]
theorem finrank_dual_cotangentSpace_baseChange (K : Type*) [CommRing K] [Nontrivial K] :
    Module.finrank K (Module.Dual K (Bialgebra.CotangentSpace K
      (K ⊗[ℤ] D.coordinateHopfAlgebra))) = t.rank + t.numRoots := by
  rw [Module.dual_finrank_eq, finrank_cotangentSpace_baseChange]

end Rank

/-- **The Lie algebra of a Chevalley group over `ℤ`** is spanned by the images of the Lie algebra
of the torus and of the Lie algebras of the root subgroups, the root lines. -/
theorem range_dualCotangentMap_sup_iSup_range_eq_top :
    LinearMap.range (Derivation.dualCotangentMap (R := ℤ) D.torusCoordinateMap.hom) ⊔
      ⨆ γ, LinearMap.range (Derivation.dualCotangentMap (D.rootSubgroupCoordinateMap γ).hom) = ⊤ :=
  Derivation.range_dualCotangentMap_sup_iSup_range_eq_top_of_bijective
    D.bijective_cotangentSpaceFamilyMap

end

end TauCeti.DynkinType.ChevalleyDatum
