/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Puncture.Coherence

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Information sets of linear codes

An information set is a set of retained coordinates on which restriction gives a linear
isomorphism from the code to the full word space. Thus every message on these coordinates
extends to exactly one codeword. The inverse is a systematic encoder, without making a
canonical choice of information coordinates.

This file characterizes information sets by puncturing and shortening, constructs the
restriction equivalence and the dual basis of the code (`TauCeti.IsInformationSet.basis`), and
proves that every finite-length linear code has an information set of cardinality equal to its
dimension. A set of that many coordinates is an information set
exactly when no nonzero codeword vanishes on it. Information sets are preserved by coordinate
reindexing. These results provide the intrinsic input for systematic matrix presentations.

Applied in coordinates, they show that every subspace of a module with a finite basis `e` has a
basis indexed by some of the indices of `e` whose coordinates are the matching `e`-coordinates
(`Module.Basis.exists_basis_submodule_repr_eq`).

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, Sections 1.2–1.4.
-/

public section

namespace TauCeti

variable {F ι : Type*} [Field F]

/-- A retained set of coordinates is an information set if restriction to it is bijective
on the code. -/
def IsInformationSet (C : LinearCode F ι) (s : Set ι) : Prop :=
  Function.Bijective (fun x : C ↦ fun i : s ↦ (x : ι → F) i)

/-- The defining restriction criterion for an information set. -/
theorem isInformationSet_def (C : LinearCode F ι) (s : Set ι) :
    IsInformationSet C s ↔
      Function.Bijective (fun x : C ↦ fun i : s ↦ (x : ι → F) i) := Iff.rfl

/-- Restriction to an information set is bijective. -/
theorem IsInformationSet.bijective {C : LinearCode F ι} {s : Set ι}
    (h : IsInformationSet C s) :
    Function.Bijective (fun x : C ↦ fun i : s ↦ (x : ι → F) i) := h

/-- Restriction to an information set is injective. -/
theorem IsInformationSet.injective {C : LinearCode F ι} {s : Set ι}
    (h : IsInformationSet C s) :
    Function.Injective (fun x : C ↦ fun i : s ↦ (x : ι → F) i) := h.bijective.1

/-- Every word on an information set is the restriction of a codeword. -/
theorem IsInformationSet.surjective {C : LinearCode F ι} {s : Set ι}
    (h : IsInformationSet C s) :
    Function.Surjective (fun x : C ↦ fun i : s ↦ (x : ι → F) i) := h.bijective.2

/-- Codewords agreeing on an information set are equal. -/
theorem IsInformationSet.ext {C : LinearCode F ι} {s : Set ι}
    (h : IsInformationSet C s) {x y : C} (hxy : ∀ i : s, (x : ι → F) i = (y : ι → F) i) :
    x = y := h.injective (funext hxy)

/-- The empty set is an information set of the zero code. -/
@[simp]
theorem isInformationSet_bot : IsInformationSet (⊥ : LinearCode F ι) ∅ :=
  Function.bijective_of_subsingleton' _

/-- All coordinates form an information set of the whole word space. -/
@[simp]
theorem isInformationSet_top : IsInformationSet (⊤ : LinearCode F ι) Set.univ := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext i
    exact congrFun hxy ⟨i, Set.mem_univ i⟩
  · intro y
    exact ⟨⟨fun i ↦ y ⟨i, Set.mem_univ i⟩, Submodule.mem_top⟩, rfl⟩

/-- Every message on an information set extends to exactly one codeword. -/
theorem isInformationSet_iff_existsUnique (C : LinearCode F ι) (s : Set ι) :
    IsInformationSet C s ↔ ∀ y : s → F, ∃! x : C, ∀ i : s, (x : ι → F) i = y i := by
  simp only [isInformationSet_def, Function.bijective_iff_existsUnique, funext_iff]

/-- Restriction to an information set is a linear equivalence. Its inverse is the systematic
encoder with those information coordinates. -/
noncomputable def IsInformationSet.equiv {C : LinearCode F ι} {s : Set ι}
    (h : IsInformationSet C s) : C ≃ₗ[F] (s → F) :=
  LinearEquiv.ofBijective ((LinearMap.funLeft F F (Subtype.val : s → ι)).domRestrict C) h

/-- The information-set equivalence reads the retained coordinates. -/
@[simp]
theorem IsInformationSet.equiv_apply {C : LinearCode F ι} {s : Set ι}
    (h : IsInformationSet C s) (x : C) (i : s) : h.equiv x i = (x : ι → F) i := (rfl)

/-- Encoding a message preserves each information coordinate. -/
@[simp]
theorem IsInformationSet.equiv_symm_apply {C : LinearCode F ι} {s : Set ι}
    (h : IsInformationSet C s) (y : s → F) (i : s) :
    (h.equiv.symm y : ι → F) i = y i :=
  congrFun (h.equiv.apply_symm_apply y) i

/-- A retained set is an information set exactly when puncturing fills its word space and
shortening to the complementary coordinates gives the zero code. -/
theorem isInformationSet_iff_puncture_eq_top_and_shorten_compl_eq_bot
    (C : LinearCode F ι) (s : Set ι) :
    IsInformationSet C s ↔ puncture C s = ⊤ ∧ shorten C sᶜ = ⊥ := by
  constructor
  · intro h
    constructor
    · apply top_unique
      intro y _
      obtain ⟨x, hx⟩ := h.2 y
      exact mem_puncture.mpr ⟨x, x.property, fun i ↦ congrFun hx i⟩
    · apply bot_unique
      intro y hy
      obtain ⟨x, hx, hx0, hxy⟩ := mem_shorten.mp hy
      have hz : (⟨x, hx⟩ : C) = 0 := h.1 (by
        funext i
        exact hx0 i (by simpa only [Set.mem_compl_iff, not_not] using i.property))
      have hxz : x = 0 := congrArg Subtype.val hz
      apply funext
      intro i
      simpa [hxz] using (hxy i).symm
  · rintro ⟨hp, hs⟩
    constructor
    · intro x z hxz
      have hd : (fun i : ↥(sᶜ) ↦ (x : ι → F) i - (z : ι → F) i) ∈ shorten C sᶜ := by
        refine mem_shorten.mpr ⟨(x : ι → F) - (z : ι → F), C.sub_mem x.property z.property, ?_,
          fun _ ↦ rfl⟩
        intro i hi
        have his : i ∈ s := by simpa using hi
        exact sub_eq_zero.mpr (congrFun hxz ⟨i, his⟩)
      rw [hs, Submodule.mem_bot] at hd
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ s
      · exact congrFun hxz ⟨i, hi⟩
      · exact sub_eq_zero.mp (congrFun hd ⟨i, hi⟩)
    · intro y
      have hy : y ∈ puncture C s := hp ▸ Submodule.mem_top
      obtain ⟨x, hx, hxy⟩ := mem_puncture.mp hy
      exact ⟨⟨x, hx⟩, funext hxy⟩

/-- Puncturing to an information set gives the whole word space. -/
@[simp]
theorem IsInformationSet.puncture_eq_top {C : LinearCode F ι} {s : Set ι}
    (h : IsInformationSet C s) : puncture C s = ⊤ :=
  ((isInformationSet_iff_puncture_eq_top_and_shorten_compl_eq_bot C s).mp h).1

/-- Shortening to the complement of an information set gives the zero code. -/
@[simp]
theorem IsInformationSet.shorten_compl_eq_bot {C : LinearCode F ι} {s : Set ι}
    (h : IsInformationSet C s) : shorten C sᶜ = ⊥ :=
  ((isInformationSet_iff_puncture_eq_top_and_shorten_compl_eq_bot C s).mp h).2

/-- A finite information set has one coordinate per dimension of the code. -/
theorem IsInformationSet.ncard_eq_finrank {C : LinearCode F ι} {s : Set ι}
    [Finite s] (h : IsInformationSet C s) : s.ncard = Module.finrank F C := by
  let := Fintype.ofFinite s
  rw [h.equiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact (Set.fintypeCard_eq_ncard s).symm

/-- A finite set of as many coordinates as the dimension of a finite-dimensional code is an
information set exactly when no nonzero codeword vanishes on it. -/
theorem isInformationSet_iff_forall_eq_zero_of_ncard_eq {C : LinearCode F ι} {s : Set ι}
    [FiniteDimensional F C] [Finite s] (hs : s.ncard = Module.finrank F C) :
    IsInformationSet C s ↔ ∀ x ∈ C, (∀ i ∈ s, x i = 0) → x = 0 := by
  let := Fintype.ofFinite s
  let f := (LinearMap.funLeft F F (Subtype.val : s → ι)).domRestrict C
  have hf : ⇑f = fun x : C ↦ fun i : s ↦ (x : ι → F) i := by
    ext
    simp [f, LinearMap.funLeft_apply]
  -- Restriction is a linear map between spaces of the same dimension.
  have hdim : Module.finrank F C = Module.finrank F (s → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard, hs]
  rw [isInformationSet_def, ← hf, Function.Bijective,
    ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim, and_self,
    injective_iff_map_eq_zero]
  constructor
  · intro h x hx hxs
    exact congrArg Subtype.val (h ⟨x, hx⟩ (funext fun i ↦ by simpa [hf] using hxs i i.property))
  · rintro h ⟨x, hx⟩ hfx
    exact Subtype.ext (h x hx fun i hi ↦ by simpa [hf] using congrFun hfx ⟨i, hi⟩)

/-- Every finite-dimensional linear code has a finite information set. No particular set is
canonical; finite-length codes are a special case. -/
theorem exists_isInformationSet (C : LinearCode F ι) [FiniteDimensional F C] :
    ∃ s : Set ι, s.Finite ∧ IsInformationSet C s := by
  classical
  let v : ι → Module.Dual F C := fun i ↦ (LinearMap.proj i).comp C.subtype
  have hv : Submodule.span F (Set.range v) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    have hx' : (x : ι → F) ≠ 0 := by simpa using hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx'
    exact ⟨v i, Set.mem_range_self i, hi⟩
  obtain ⟨s, _, _, hspan, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty F v) (Set.empty_subset Set.univ)
  have hs : Submodule.span F (Set.range fun i : s ↦ v i) = ⊤ := by
    rw [← Set.image_eq_range]
    apply top_unique
    rw [← hv]
    exact Submodule.span_le.mpr (by simpa using hspan)
  let b : Module.Basis s F (Module.Dual F C) := Module.Basis.mk hli hs.ge
  have : Finite s := Module.Finite.finite_basis b
  let e : C ≃ₗ[F] (s → F) := (Module.evalEquiv F C).trans b.dualBasis.equivFun
  have he : ∀ x : C, e x = fun i : s ↦ (x : ι → F) i := by
    intro x
    funext i
    simp only [e, LinearEquiv.trans_apply, Module.Basis.dualBasis_equivFun,
      Module.evalEquiv_apply, Module.Dual.eval_apply]
    exact congrArg (fun f : Module.Dual F C ↦ f x) (Module.Basis.mk_apply hli hs.ge i)
  refine ⟨s, Set.toFinite s, ?_⟩
  rw [isInformationSet_def, ← funext he]
  exact e.bijective

/-- The basis of a code dual to a finite information set `s`: its `j`-th vector is the codeword
whose restriction to `s` is the `j`-th standard basis vector. Its coordinates are the
coordinates at `s`. -/
noncomputable def IsInformationSet.basis {C : LinearCode F ι} {s : Set ι} [Finite s]
    (h : IsInformationSet C s) : Module.Basis s F C :=
  (Pi.basisFun F s).map h.equiv.symm

/-- The vectors of the basis dual to an information set are the encodings of the standard basis
vectors. -/
theorem IsInformationSet.basis_apply [DecidableEq ι] {C : LinearCode F ι} {s : Set ι} [Finite s]
    (h : IsInformationSet C s) (j : s) : h.basis j = h.equiv.symm (Pi.single j 1) := by
  simp [IsInformationSet.basis]

/-- The coordinates of a codeword in the basis dual to an information set are its retained
coordinates. -/
@[simp]
theorem IsInformationSet.basis_repr_apply {C : LinearCode F ι} {s : Set ι} [Finite s]
    (h : IsInformationSet C s) (x : C) (j : s) : h.basis.repr x j = (x : ι → F) j := by
  simp [IsInformationSet.basis]

/-- A coordinate reindexing carries an information set to its inverse image. -/
theorem IsInformationSet.reindex {C : LinearCode F ι} {s : Set ι}
    (h : IsInformationSet C s) {κ : Type*} (e : κ ≃ ι) :
    IsInformationSet (reindex C e) (e ⁻¹' s) := by
  rw [isInformationSet_iff_puncture_eq_top_and_shorten_compl_eq_bot] at h ⊢
  constructor
  · rw [puncture_reindex, h.1, reindex_top]
  · rw [← Set.preimage_compl, shorten_reindex, h.2, reindex_bot]

/-- Being an information set is invariant under coordinate reindexing. -/
@[simp]
theorem isInformationSet_reindex_iff {C : LinearCode F ι} {s : Set ι}
    {κ : Type*} (e : κ ≃ ι) :
    IsInformationSet (reindex C e) (e ⁻¹' s) ↔ IsInformationSet C s := by
  constructor
  · intro h
    simpa [← Set.preimage_comp] using h.reindex e.symm
  · exact fun h ↦ h.reindex e

end TauCeti

namespace Module.Basis

variable {F ι : Type*} [Field F]

/-- Every subspace `W` of a module with a finite basis `e` has a basis indexed by a set `s` of
indices of `e`, whose coordinate functionals are the `e`-coordinates at `s`: the basis dual to an
information set of the image of `W` in coordinates. -/
theorem exists_basis_submodule_repr_eq [Finite ι] {N : Type*} [AddCommGroup N] [Module F N]
    (e : Basis ι F N) (W : Submodule F N) :
    ∃ (s : Set ι) (b : Basis s F W), ∀ (x : W) (j : s), b.repr x j = e.repr x j := by
  obtain ⟨s, -, hs⟩ := TauCeti.exists_isInformationSet (W.map e.equivFun.toLinearMap)
  refine ⟨s, hs.basis.map (e.equivFun.submoduleMap W).symm, fun x j ↦ ?_⟩
  simp

end Module.Basis
