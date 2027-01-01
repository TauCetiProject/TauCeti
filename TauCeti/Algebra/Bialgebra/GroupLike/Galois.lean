/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.Coalgebra.GroupLike.BaseChange
public import TauCeti.Algebra.TensorProduct.Galois
import Mathlib.FieldTheory.PurelyInseparable.Basic
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.PurelyInseparable
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower

/-!
# Galois-fixed characters are defined over the ground field

Let `L / k` be a Galois extension, possibly of infinite degree, and `A` a bialgebra over `k`. The
group `L ≃ₐ[k] L` acts on the group-like elements of the scalar extension `L ⊗[k] A` through the
scalar factor. A group-like element of `A` extends to the group-like element `1 ⊗ g`, which is
fixed by this action. Conversely, a fixed group-like element of `L ⊗[k] A` is a fixed tensor, so it
is `1 ⊗ a` for some `a ∈ A`
(`TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq`), and `a` is
group-like because being group-like descends along the faithfully flat extension
`k → L` (`TauCeti.isGroupLikeElem_one_tmul_iff`).

For the coordinate Hopf algebra `A` of an affine group `G` over `k`, the group-like elements are
the characters of `G` defined over `k`. So the characters of `G` over `k` are exactly the
characters over `L` fixed by `Gal(L / k)`. No finiteness, smoothness or commutativity hypothesis on
`A` is needed for this. Over a perfect field the algebraic closure is a Galois extension, which
gives the description of rational characters as Galois-fixed geometric characters in
`TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Rational`.

## Main declarations

* `TauCeti.exists_groupLikeBaseChange_eq_iff_forall_smul_eq`: a group-like element of `L ⊗[k] A`
  is the scalar extension of one of `A` exactly when it is fixed by `L ≃ₐ[k] L`.
* `TauCeti.groupLikeEquivFixedPoints`: for a Hopf algebra `A`, the group-like elements
  of `A` are multiplicatively equivalent, by scalar extension, to the fixed group-like elements of
  `L ⊗[k] A`.
* `GroupLike.exists_groupLikeBaseChange_eq_prod_smul`: if `L / k` is finite, the product of the
  conjugates of a group-like element of `L ⊗[k] A`, for a commutative bialgebra `A` over `k`, comes
  from a group-like element of `A`.
* `TauCeti.span_groupLike_eq_top_iff_forall_smul_eq`: if the group-like elements of `L ⊗[k] A` span
  it and `L / K` is normal, then those of `K ⊗[k] A` span it exactly when the automorphisms of `L`
  over `K` fix the group-like elements of `L ⊗[k] A`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64 (Galois descent of vector spaces) and §12.c.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §AG.14 and §8.12.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]

/-- **Galois-fixed characters are defined over the ground field.** For a Galois extension
`L / k`, a group-like element of `L ⊗[k] A` is the scalar extension `1 ⊗ g` of a group-like
element `g` of `A` if and only if it is fixed by every automorphism of `L` over `k`. -/
theorem exists_groupLikeBaseChange_eq_iff_forall_smul_eq [Ring A] [Bialgebra k A]
    (χ : GroupLike L (L ⊗[k] A)) :
    (∃ g : GroupLike k A, groupLikeBaseChange g = χ) ↔ ∀ σ : L ≃ₐ[k] L, σ • χ = χ := by
  constructor
  · rintro ⟨g, rfl⟩ σ
    apply GroupLike.val_injective
    rw [ScalarAut.val_smul, val_groupLikeBaseChange, ScalarAut.smul_tmul, map_one]
  · intro hχ
    obtain ⟨a, ha⟩ :=
      (GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq χ.val).mp fun σ ↦ by
        rw [ScalarAut.tensorProductMap_eq_smul, ← ScalarAut.val_smul, hχ σ]
    have hga : IsGroupLikeElem k a :=
      (isGroupLikeElem_one_tmul_iff (K := L) a).mp (ha ▸ χ.isGroupLikeElem_val)
    exact ⟨⟨a, hga⟩, GroupLike.val_injective ((val_groupLikeBaseChange _).trans ha)⟩

variable (L) in
/-- For a Galois extension `L / k` and a Hopf algebra `A` over `k`, scalar extension
identifies the group-like elements of `A` with the group-like elements of `L ⊗[k] A` fixed by
`L ≃ₐ[k] L`. -/
noncomputable def groupLikeEquivFixedPoints [Ring A] [HopfAlgebra k A] :
    GroupLike k A ≃* FixedPoints.subgroup (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] A)) :=
  MulEquiv.ofBijective
    ((groupLikeBaseChange (R := k) (K := L) (A := A)).codRestrict _ fun g ↦
      (FixedPoints.mem_subgroup _ _ _).mpr <|
        (exists_groupLikeBaseChange_eq_iff_forall_smul_eq _).mp ⟨g, rfl⟩)
    ⟨fun _ _ h ↦ groupLikeBaseChange_injective (congrArg Subtype.val h), fun χ ↦
      let ⟨g, hg⟩ := (exists_groupLikeBaseChange_eq_iff_forall_smul_eq χ.val).mpr
        ((FixedPoints.mem_subgroup _ _ _).mp χ.property)
      ⟨g, Subtype.ext hg⟩⟩

/-- The identification of group-like elements with fixed group-like elements of the scalar
extension is scalar extension. -/
@[simp]
theorem coe_groupLikeEquivFixedPoints_apply [Ring A] [HopfAlgebra k A] (g : GroupLike k A) :
    (groupLikeEquivFixedPoints L g : GroupLike L (L ⊗[k] A)) = groupLikeBaseChange g :=
  (rfl)

/-- The inverse of `TauCeti.groupLikeEquivFixedPoints` descends a fixed group-like element of the
scalar extension to the group-like element whose scalar extension it is. -/
@[simp]
theorem groupLikeBaseChange_groupLikeEquivFixedPoints_symm [Ring A] [HopfAlgebra k A]
    (χ : FixedPoints.subgroup (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] A))) :
    groupLikeBaseChange ((groupLikeEquivFixedPoints L).symm χ) =
      (χ : GroupLike L (L ⊗[k] A)) := by
  rw [← coe_groupLikeEquivFixedPoints_apply, MulEquiv.apply_symm_apply]

/-- **The Galois norm of a character is defined over the ground field.** For a finite Galois
extension `L / k` and a commutative bialgebra `A` over `k`, the product of the conjugates of a
group-like element of `L ⊗[k] A` is the scalar extension of a group-like element of `A`. -/
theorem _root_.GroupLike.exists_groupLikeBaseChange_eq_prod_smul [FiniteDimensional k L]
    [CommRing A] [Bialgebra k A] (χ : GroupLike L (L ⊗[k] A)) :
    ∃ g : GroupLike k A, groupLikeBaseChange g = ∏ σ : L ≃ₐ[k] L, σ • χ :=
  (exists_groupLikeBaseChange_eq_iff_forall_smul_eq _).2 (Finset.smul_prod_perm χ)

section Tower

variable {k K L A : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L] [CommRing A] [Bialgebra k A]

/-- The descent in `span_groupLike_eq_top_iff_forall_smul_eq` for a Galois extension `L / K`: if
`Gal(L / K)` fixes the group-like elements of `L ⊗[k] A`, then `K ⊗[k] A` is spanned by its own. -/
private theorem span_groupLike_eq_top_of_forall_smul_eq_of_isGalois [IsGalois K L]
    (hL : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)
    (h : ∀ (σ : L ≃ₐ[K] L) (χ : GroupLike L (L ⊗[k] A)), σ.restrictScalars k • χ = χ) :
    Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[k] A))) = ⊤ := by
  let t := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K A L
  have ht (σ : L ≃ₐ[K] L) (x : L ⊗[K] (K ⊗[k] A)) : t (σ • x) = σ.restrictScalars k • t x := by
    have h := TensorProduct.baseChangeTowerBialgEquiv_symm_map (f := σ.toAlgHom) (x := t x)
    rw [BialgEquiv.symm_apply_apply, ← AlgEquiv.toAlgHom_restrictScalars,
      ScalarAut.algebraTensorProductMap_eq_smul, ScalarAut.algebraTensorProductMap_eq_smul] at h
    rw [← h, BialgEquiv.apply_symm_apply]
  refine span_groupLike_eq_top_of_surjective (K := L) (fun χ ↦ ?_) ?_
  · refine (exists_groupLikeBaseChange_eq_iff_forall_smul_eq χ).mpr fun σ ↦ ?_
    apply t.mapGroupLike.injective
    apply GroupLike.val_injective
    rw [BialgEquiv.val_mapGroupLike, ScalarAut.val_smul, ht, ← BialgEquiv.val_mapGroupLike,
      ← ScalarAut.val_smul, h]
  · rw [← Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top] at hL ⊢
    exact (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv t.toCoalgEquiv).mpr hL

/-- **Spanning by characters is detected by the automorphisms of a normal extension.** Let
`L / K` be a normal extension of fields over `k` such that `L ⊗[k] A` is spanned by its group-like
elements. Then `K ⊗[k] A` is spanned by its group-like elements exactly when every automorphism of
`L` over `K` fixes the group-like elements of `L ⊗[k] A`. For the coordinate ring `A` of a group of
multiplicative type split by `L`: the group is diagonalizable over `K` exactly when `Aut(L / K)`
acts trivially on its characters over `L`. -/
theorem span_groupLike_eq_top_iff_forall_smul_eq [Normal K L]
    (hL : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤) :
    Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[k] A))) = ⊤ ↔
      ∀ (σ : L ≃ₐ[K] L) (χ : GroupLike L (L ⊗[k] A)), σ.restrictScalars k • χ = χ := by
  refine ⟨fun h σ ↦ GroupLike.smul_eq_self_of_span_eq_top h σ.commutes, fun h ↦ ?_⟩
  -- Descend first to the separable closure `S` of `K` in `L`, which is Galois over `K`.
  let S := separableClosure K L
  have : IsScalarTower k S L := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k K L, IsScalarTower.algebraMap_apply k K S,
      ← IsScalarTower.algebraMap_apply K S L]
  let t := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k S A L
  have hS : Submodule.span S (Set.range (GroupLike.val (R := S) (A := S ⊗[k] A))) = ⊤ := by
    refine span_groupLike_eq_top_of_isPurelyInseparable (L := L) ?_
    rw [← Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top] at hL ⊢
    exact (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv t.toCoalgEquiv).mpr hL
  refine span_groupLike_eq_top_of_forall_smul_eq_of_isGalois hS fun σ χ ↦ ?_
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := S) L σ
  apply (groupLikeScalarTowerEquiv (K := L) hS).injective
  rw [groupLikeScalarTowerEquiv_smul hS (τ.restrictScalars k) _ fun a ↦ ?_, h]
  exact (AlgEquiv.restrictNormal_commutes τ S a).symm

end Tower

end TauCeti
