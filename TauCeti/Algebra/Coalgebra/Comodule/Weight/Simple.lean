/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Decomposition

/-!
# Comodules of a single weight and the simple comodules of a diagonalizable group

Let `C` be a coalgebra and `c` a group-like element of `C`. A `C`-comodule `M` has weight `c` if
its coaction is `m ↦ m ⊗ c`, that is, if its weight space
`GroupLike.weightSpace (M := M) c` is all of `M`. When `C` is the coordinate ring of an affine
group `G`, the group-like elements are the characters of `G`, and `M` has weight `c` when `G`
acts on `M` through the character `c`.

Every linear map between comodules of the same weight is a morphism of comodules. Over a domain,
a torsion-free comodule of weight `d` has no nonzero vector of another weight, so there is no
nonzero morphism from a comodule of weight `c ≠ d` to it.

Over a field, a one-dimensional comodule has a unique weight, its endomorphisms are the
scalars, and two one-dimensional comodules are isomorphic exactly when they have the same weight.

Now suppose that the coalgebra `C` over the field `k` is spanned by its group-like elements. For
a commutative Hopf algebra this says that `C` is the coordinate ring of a diagonalizable group,
for instance the monoid algebra `k[X]` of a split torus with character group `X`. Every comodule
is then the direct sum of its weight spaces, and every line in a weight space is a subcomodule,
so a simple comodule is one-dimensional. Hence the simple representations of a diagonalizable
group are its characters: a simple comodule has a unique weight, which determines it up to
isomorphism. Each group-like element is the weight of a simple comodule, the line it spans in
`C`; that line and the resulting decomposition of `C` are in
`TauCeti.Algebra.Coalgebra.Comodule.Weight.PeterWeyl`.

## Main declarations

* `GroupLike.weightSpace_weightSubcomodule`: the weight subcomodule of `c` has weight `c`.
* `TauCeti.Comodule.Hom.ofGroupLikeWeightSpaceEqTop`: a linear map between comodules of the same
  weight, as a morphism of comodules.
* `TauCeti.Comodule.Hom.eq_zero_of_groupLikeWeightSpace_eq_top`: there is no nonzero morphism
  between comodules of different weights.
* `TauCeti.Comodule.existsUnique_groupLikeWeightSpace_eq_top_of_finrank_eq_one`: a one-dimensional
  comodule has a unique weight.
* `TauCeti.Comodule.exists_bijective_hom_iff_of_finrank_eq_one`: one-dimensional comodules are
  isomorphic exactly when their weights agree.
* `TauCeti.Comodule.finrank_eq_one_of_groupLikeSetSpan_eq_top`: over a coalgebra spanned by its
  group-like elements, a simple comodule is one-dimensional.
* `TauCeti.Comodule.existsUnique_groupLikeWeightSpace_eq_top_of_groupLikeSetSpan_eq_top`: such a
  simple comodule has a unique weight.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 12.c.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 2.2.
-/

public section

open scoped TensorProduct

universe u v w x

/-! ### Comodules of a single weight -/

section Semiring

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [TauCeti.Comodule R C M]
variable [AddCommMonoid N] [Module R N] [TauCeti.Comodule R C N]

/-- The weight subcomodule of a group-like element `c` has weight `c`: with its inherited
coaction, all its vectors are weight vectors of weight `c`. -/
@[simp]
theorem GroupLike.weightSpace_weightSubcomodule [Module.Flat R C] (c : GroupLike R C) :
    weightSpace (M := weightSubcomodule (M := M) c) c = ⊤ := by
  refine eq_top_iff.mpr fun n _ ↦ mem_weightSpace.mpr ?_
  refine Module.Flat.rTensor_preserves_injective_linearMap
    (SMulMemClass.subtype (weightSubcomodule (M := M) c)) Subtype.val_injective ?_
  rw [TauCeti.Subcomodule.subtype_rTensor_coact, LinearMap.rTensor_tmul,
    SMulMemClass.subtype_apply, mem_weightSubcomodule.mp n.property]

namespace TauCeti.Comodule.Hom

/-- A linear map between two comodules of the same weight `c`, on both of which the coaction is
`m ↦ m ⊗ c`, as a morphism of comodules. -/
def ofGroupLikeWeightSpaceEqTop {c : GroupLike R C} (f : M →ₗ[R] N)
    (hM : GroupLike.weightSpace (M := M) c = ⊤) (hN : GroupLike.weightSpace (M := N) c = ⊤) :
    Hom R C M N where
  toLinearMap := f
  map_coact := by
    ext m
    have hm : m ∈ GroupLike.weightSpace (M := M) c := hM ▸ Submodule.mem_top
    have hfm : f m ∈ GroupLike.weightSpace (M := N) c := hN ▸ Submodule.mem_top
    rw [LinearMap.comp_apply, LinearMap.comp_apply, GroupLike.mem_weightSpace.mp hm,
      TensorProduct.map_tmul, LinearMap.id_apply, GroupLike.mem_weightSpace.mp hfm]

/-- The linear map underlying `Hom.ofGroupLikeWeightSpaceEqTop f` is `f`. -/
@[simp]
theorem ofGroupLikeWeightSpaceEqTop_toLinearMap {c : GroupLike R C} (f : M →ₗ[R] N)
    (hM : GroupLike.weightSpace (M := M) c = ⊤) (hN : GroupLike.weightSpace (M := N) c = ⊤) :
    (ofGroupLikeWeightSpaceEqTop f hM hN).toLinearMap = f :=
  (rfl)

/-- The morphism `Hom.ofGroupLikeWeightSpaceEqTop f` acts as `f`. -/
@[simp]
theorem coe_ofGroupLikeWeightSpaceEqTop {c : GroupLike R C} (f : M →ₗ[R] N)
    (hM : GroupLike.weightSpace (M := M) c = ⊤) (hN : GroupLike.weightSpace (M := N) c = ⊤) :
    ⇑(ofGroupLikeWeightSpaceEqTop f hM hN) = f :=
  (rfl)

end TauCeti.Comodule.Hom

end Semiring

namespace TauCeti.Comodule

section Domain

variable {k : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [CommRing k] [IsDomain k] [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [Module.Projective k C]
variable [AddCommGroup M] [Module k M] [Comodule k C M]
variable [AddCommGroup N] [Module k N] [Module.IsTorsionFree k N] [Comodule k C N]

/-- A torsion-free comodule of weight `d` over a domain has no nonzero vector of any other
weight. -/
theorem _root_.GroupLike.weightSpace_eq_bot_of_weightSpace_eq_top {c d : GroupLike k C}
    (hd : GroupLike.weightSpace (M := N) d = ⊤) (hcd : c ≠ d) :
    GroupLike.weightSpace (M := N) c = ⊥ := by
  have h : Disjoint (GroupLike.weightSpace (M := N) c) (GroupLike.weightSpace (M := N) d) :=
    (iSupIndep_groupLikeWeightSpace (k := k) (C := C) (M := N)).pairwiseDisjoint hcd
  rwa [hd, disjoint_top] at h

/-- There is no nonzero morphism from a comodule of weight `c` to a torsion-free comodule of a
different weight `d`. -/
theorem Hom.eq_zero_of_groupLikeWeightSpace_eq_top {c d : GroupLike k C}
    (hc : GroupLike.weightSpace (M := M) c = ⊤) (hd : GroupLike.weightSpace (M := N) d = ⊤)
    (hcd : c ≠ d) (f : Hom k C M N) : f = 0 := by
  ext m
  have hm := f.map_mem_groupLikeWeightSpace (hc ▸ Submodule.mem_top : m ∈ GroupLike.weightSpace c)
  rwa [GroupLike.weightSpace_eq_bot_of_weightSpace_eq_top hd hcd, Submodule.mem_bot] at hm

end Domain

variable {k : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [AddCommGroup M] [Module k M] [Comodule k C M]
variable [AddCommGroup N] [Module k N] [Comodule k C N]

/-! ### One-dimensional comodules -/

/-- **A one-dimensional comodule has a unique weight:** its coaction is `m ↦ m ⊗ c` for exactly
one group-like element `c`. For a coordinate Hopf algebra, `c` is the character by which the
group acts on the line. -/
theorem existsUnique_groupLikeWeightSpace_eq_top_of_finrank_eq_one
    (h : Module.finrank k M = 1) :
    ∃! c : GroupLike k C, GroupLike.weightSpace (M := M) c = ⊤ := by
  simpa only [Subcomodule.top_toSubmodule, top_le_iff] using
    Subcomodule.existsUnique_le_groupLikeWeightSpace_of_finrank_eq_one
      (⊤ : Subcomodule k C M) (by rwa [Subcomodule.top_toSubmodule, finrank_top])

/-- The comodule endomorphisms of a one-dimensional comodule are the scalars. -/
theorem Hom.exists_eq_smul_id_of_finrank_eq_one (h : Module.finrank k M = 1)
    (f : Hom k C M M) : ∃ c : k, f = c • Hom.id k C M := by
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h f.toLinearMap
  exact ⟨c, Hom.toLinearMap_injective (by rw [hc, Hom.smul_toLinearMap, Hom.id_toLinearMap])⟩

/-- **One-dimensional comodules are classified by their weights:** two one-dimensional comodules
of weights `c` and `d` are isomorphic exactly when `c = d`. -/
theorem exists_bijective_hom_iff_of_finrank_eq_one (hM : Module.finrank k M = 1)
    (hN : Module.finrank k N = 1) {c d : GroupLike k C}
    (hc : GroupLike.weightSpace (M := M) c = ⊤) (hd : GroupLike.weightSpace (M := N) d = ⊤) :
    (∃ f : Hom k C M N, Function.Bijective f) ↔ c = d := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, ?_⟩
  · have : Nontrivial M := Module.nontrivial_of_finrank_eq_succ hM
    by_contra hcd
    exact Hom.ne_zero_of_injective hf.injective (f.eq_zero_of_groupLikeWeightSpace_eq_top hc hd hcd)
  · rintro rfl
    have := Module.finite_of_finrank_eq_succ hM
    have := Module.finite_of_finrank_eq_succ hN
    let e : M ≃ₗ[k] N := LinearEquiv.ofFinrankEq M N (hM.trans hN.symm)
    refine ⟨Hom.ofGroupLikeWeightSpaceEqTop e.toLinearMap hc hd, ?_⟩
    rw [Hom.coe_ofGroupLikeWeightSpaceEqTop]
    exact e.bijective

/-! ### Coalgebras spanned by their group-like elements -/

/-- **A simple comodule over a coalgebra spanned by its group-like elements is
one-dimensional.** For a commutative Hopf algebra this says that a simple representation of a
diagonalizable group is one-dimensional. -/
theorem finrank_eq_one_of_groupLikeSetSpan_eq_top
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤)
    [IsSimpleOrder (Subcomodule k C M)] : Module.finrank k M = 1 := by
  have : Nontrivial M := nontrivial_of_isSimpleOrder k C M
  -- The weight spaces span `M`, so one of them contains a nonzero vector `v`.
  obtain ⟨c, hc⟩ : ∃ c : GroupLike k C, GroupLike.weightSpace (M := M) c ≠ ⊥ := by
    by_contra! h
    exact top_ne_bot (α := Submodule k M)
      ((iSup_groupLikeWeightSpace_eq_top (M := M) hC).symm.trans (iSup_eq_bot.mpr h))
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hc
  -- The line spanned by `v` is a nonzero subcomodule, hence everything.
  let L : Subcomodule k C M := Subcomodule.ofSubmodule (k ∙ v) fun m hm ↦
    ⟨⟨m, hm⟩ ⊗ₜ[k] c.val, by
      rw [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
        coact_eq_tmul_of_mem_span (GroupLike.mem_weightSpace.mp hv) hm]⟩
  have hLv : L.toSubmodule = k ∙ v := Subcomodule.ofSubmodule_carrier _ _
  have hL : L = ⊤ := (eq_bot_or_eq_top L).resolve_left
    (Subcomodule.ne_bot_iff.mpr ⟨v, Submodule.mem_span_singleton_self v, hv0⟩)
  rw [finrank_eq_one_iff_of_ne_zero v hv0, ← hLv, hL, Subcomodule.top_toSubmodule]

/-- **A simple comodule over a coalgebra spanned by its group-like elements has a unique
weight:** its coaction is `m ↦ m ⊗ c` for exactly one group-like element `c`. -/
theorem existsUnique_groupLikeWeightSpace_eq_top_of_groupLikeSetSpan_eq_top
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤)
    [IsSimpleOrder (Subcomodule k C M)] :
    ∃! c : GroupLike k C, GroupLike.weightSpace (M := M) c = ⊤ :=
  existsUnique_groupLikeWeightSpace_eq_top_of_finrank_eq_one
    (finrank_eq_one_of_groupLikeSetSpan_eq_top hC)

end TauCeti.Comodule
