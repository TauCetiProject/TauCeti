/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Support-minimal vectors of a submodule of finitely supported functions

Let `S` be a submodule of `ι →₀ R`. A vector `v` of `S` is *support-minimal* in `S`
(`Submodule.IsSupportMinimal`) if it is nonzero and no nonzero vector of `S` has support strictly
contained in the support of `v`; these are the *elementary vectors* of `S` in the sense of
Rockafellar.

Over a division ring `K` the support-minimal vectors are rigid. A vector of `S` whose support lies
in that of a support-minimal `v` is a scalar multiple of `v`
(`Submodule.IsSupportMinimal.eq_smul_of_support_subset`), and this characterizes support
minimality (`Submodule.isSupportMinimal_iff_forall_exists_eq_smul`). Consequently, if rescaling
the coordinates of `v` by a function `f : ι → K` keeps it in `S`, then `f` is constant on the
support of `v` (`Submodule.IsSupportMinimal.apply_eq_apply_of_smul_mem`).

This is the linear algebra behind atomically stable virtual characters. Expanding a virtual
character in the basis of irreducible characters identifies it with a finitely supported coefficient
vector, and the stable virtual characters with a submodule `S`. A virtual character is atomically
stable when its coefficient vector is support-minimal in `S`. An operator acting on each irreducible
character by a scalar, such as an element of the Bernstein centre, rescales the coordinates, so when
it preserves stability the rigidity statement says that it has one eigenvalue on all constituents of
an atomically stable character.

Every nonzero vector of `S` has a support-minimal vector of `S` supported inside its support
(`Submodule.exists_isSupportMinimal_support_subset`), and over a division ring the support-minimal
vectors span `S` (`Submodule.span_setOf_isSupportMinimal`).

## Main definitions

* `Submodule.IsSupportMinimal S v`: `v` is a nonzero vector of `S` and every nonzero vector of `S`
  with support contained in that of `v` has the same support.

## Main results

* `Submodule.isSupportMinimal_iff_forall_support_ssubset`: support minimality as the absence of a
  nonzero vector of `S` with strictly smaller support.
* `Submodule.isSupportMinimal_iff_minimal`: support minimality as minimality of the support among
  the supports of nonzero vectors of `S`, in the sense of Mathlib's `Minimal`.
* `Submodule.IsSupportMinimal.smul_eq_smul_of_support_subset`: over a commutative ring, a vector of
  `S` supported inside the support of a support-minimal `v` satisfies `v i • w = w i • v`.
* `Submodule.IsSupportMinimal.eq_smul_of_support_subset`: over a division ring, a vector of `S`
  supported inside the support of a support-minimal `v` is a multiple of `v`.
* `Submodule.isSupportMinimal_iff_forall_exists_eq_smul`: the corresponding characterization.
* `Submodule.IsSupportMinimal.apply_eq_apply_of_smul_mem`: **scalar rigidity**, a coordinate
  rescaling `f` with `f • v ∈ S` is constant on the support of a support-minimal `v`.
* `Submodule.isSupportMinimal_smul_iff`: support minimality is invariant under nonzero scalars.
* `Submodule.isSupportMinimal_single_iff`: a single-coordinate vector is support-minimal exactly
  when it is a nonzero vector of `S`.
* `Submodule.isSupportMinimal_span_singleton_iff`, `Submodule.isSupportMinimal_top_iff`: the
  support-minimal vectors of a line are its nonzero vectors, and those of the whole space are the
  nonzero multiples of the basis vectors.
* `Submodule.exists_isSupportMinimal_support_subset`, `Submodule.span_setOf_isSupportMinimal`:
  existence of support-minimal vectors, and that they span `S`.

## References

* R. T. Rockafellar, *The elementary vectors of a subspace of `R^N`*, in Combinatorial Mathematics
  and its Applications (1969), 104–127.
* D. Hansen, *Excursion operators and the stable Bernstein center*, Forum Math. Pi 14 (2026),
  §1.1, the definition of atomic stability and Corollary 1.2.
-/

public section

open Finset

namespace Finsupp

/-- If `x` and `y` agree at coordinate `i`, then `x - y` is supported inside
`(x.support ∪ y.support).erase i`. -/
theorem support_sub_subset_erase_of_apply_eq {ι M : Type*} [DecidableEq ι] [AddGroup M]
    {x y : ι →₀ M} {i : ι} (h : x i = y i) :
    (x - y).support ⊆ (x.support ∪ y.support).erase i :=
  subset_erase.mpr ⟨support_sub, by simp [h]⟩

/-- Eliminating coordinate `i` from `v` and `w` by cross-multiplying leaves a vector supported on
the union of their supports, with `i` removed. -/
theorem support_smul_sub_smul_subset_erase {ι R : Type*} [DecidableEq ι] [CommRing R]
    (v w : ι →₀ R) (i : ι) :
    (v i • w - w i • v).support ⊆ (w.support ∪ v.support).erase i :=
  (support_sub_subset_erase_of_apply_eq (by simp [mul_comm])).trans
    (erase_subset_erase i (union_subset_union support_smul support_smul))

variable {ι K : Type*} [DivisionRing K]

/-- Subtracting from `w` the multiple of `v` that agrees with `w` at a coordinate `i` where `v`
does not vanish leaves a vector supported on the union of the supports, with `i` removed. -/
theorem support_sub_mul_inv_smul_subset_erase [DecidableEq ι] (v w : ι →₀ K) {i : ι}
    (hi : v i ≠ 0) :
    (w - (w i * (v i)⁻¹) • v).support ⊆ (w.support ∪ v.support).erase i :=
  (support_sub_subset_erase_of_apply_eq (by simp [mul_assoc, inv_mul_cancel₀ hi])).trans
    (erase_subset_erase i (union_subset_union subset_rfl support_smul))

end Finsupp

namespace Submodule

variable {ι R K : Type*}

section Semiring

variable [Semiring R] {S : Submodule R (ι →₀ R)} {v w : ι →₀ R}

/-- A vector `v` is *support-minimal* in a submodule `S` of `ι →₀ R` if `v` is a nonzero vector of
`S` and every nonzero vector of `S` whose support is contained in the support of `v` has the same
support. -/
structure IsSupportMinimal (S : Submodule R (ι →₀ R)) (v : ι →₀ R) : Prop where
  /-- A support-minimal vector of `S` lies in `S`. -/
  mem : v ∈ S
  /-- A support-minimal vector is nonzero. -/
  ne_zero : v ≠ 0
  /-- A nonzero vector of `S` supported inside the support of `v` has the support of `v`. -/
  support_eq_of_support_subset ⦃w : ι →₀ R⦄ :
    w ∈ S → w ≠ 0 → w.support ⊆ v.support → w.support = v.support

/-- Support minimality is the absence of a nonzero vector of `S` whose support is strictly
contained in that of `v`. -/
theorem isSupportMinimal_iff_forall_support_ssubset :
    S.IsSupportMinimal v ↔ v ∈ S ∧ v ≠ 0 ∧ ∀ w ∈ S, w.support ⊂ v.support → w = 0 := by
  refine ⟨fun h ↦ ⟨h.mem, h.ne_zero, fun w hw hwv ↦ ?_⟩, fun ⟨hv, hv0, h⟩ ↦ ⟨hv, hv0, ?_⟩⟩
  · by_contra hw0
    exact hwv.ne (h.support_eq_of_support_subset hw hw0 hwv.subset)
  · intro w hw hw0 hwv
    by_contra hne
    exact hw0 (h w hw (hwv.ssubset_of_ne hne))

/-- A vector of `S` whose support is strictly contained in that of a support-minimal vector is
zero. -/
theorem IsSupportMinimal.eq_zero_of_support_ssubset (hv : S.IsSupportMinimal v) (hw : w ∈ S)
    (hwv : w.support ⊂ v.support) : w = 0 :=
  (isSupportMinimal_iff_forall_support_ssubset.mp hv).2.2 w hw hwv

/-- Support minimality is minimality of the support among the supports of the nonzero vectors
of `S`. -/
theorem isSupportMinimal_iff_minimal :
    S.IsSupportMinimal v ↔
      v ∈ S ∧ Minimal (fun s : Finset ι ↦ ∃ w ∈ S, w ≠ 0 ∧ w.support = s) v.support := by
  refine ⟨fun h ↦ ⟨h.mem, ⟨v, h.mem, h.ne_zero, rfl⟩, ?_⟩, fun ⟨hv, hmin⟩ ↦ ⟨hv, ?_, ?_⟩⟩
  · rintro _ ⟨w, hw, hw0, rfl⟩ hwv
    exact (h.support_eq_of_support_subset hw hw0 hwv).ge
  · obtain ⟨w, -, hw0, hwv⟩ := hmin.prop
    rintro rfl
    exact hw0 (Finsupp.support_eq_empty.mp (hwv.trans Finsupp.support_zero))
  · intro w hw hw0 hwv
    exact le_antisymm hwv (hmin.2 ⟨w, hw, hw0, rfl⟩ hwv)

/-- The zero vector is not support-minimal. -/
@[simp]
theorem not_isSupportMinimal_zero : ¬ S.IsSupportMinimal 0 := fun h ↦ h.ne_zero rfl

/-- A single-coordinate vector is support-minimal in `S` exactly when it is a nonzero vector
of `S`. -/
@[simp]
theorem isSupportMinimal_single_iff {i : ι} {c : R} :
    S.IsSupportMinimal (Finsupp.single i c) ↔ Finsupp.single i c ∈ S ∧ c ≠ 0 := by
  refine ⟨fun h ↦ ⟨h.mem, Finsupp.single_ne_zero.mp h.ne_zero⟩, fun ⟨hmem, hc⟩ ↦
    ⟨hmem, Finsupp.single_ne_zero.mpr hc, fun w _ hw0 hwv ↦ ?_⟩⟩
  rw [Finsupp.support_single _ hc] at hwv ⊢
  exact (subset_singleton_iff.mp hwv).resolve_left
    (Finsupp.support_nonempty_iff.mpr hw0).ne_empty

/-- A support-minimal vector has nonempty support. -/
theorem IsSupportMinimal.support_nonempty (hv : S.IsSupportMinimal v) : v.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr hv.ne_zero

/-- A nonzero vector of `S` supported inside the support of a support-minimal vector is itself
support-minimal. -/
theorem IsSupportMinimal.of_support_subset (hv : S.IsSupportMinimal v) (hw : w ∈ S) (hw0 : w ≠ 0)
    (hwv : w.support ⊆ v.support) : S.IsSupportMinimal w := by
  have heq := hv.support_eq_of_support_subset hw hw0 hwv
  exact ⟨hw, hw0, fun u hu hu0 huw ↦ heq ▸ hv.support_eq_of_support_subset hu hu0 (heq ▸ huw)⟩

/-- Every nonzero vector of `S` has a support-minimal vector of `S` supported inside its
support. -/
theorem exists_isSupportMinimal_support_subset (hv : v ∈ S) (hv0 : v ≠ 0) :
    ∃ w, S.IsSupportMinimal w ∧ w.support ⊆ v.support := by
  -- Take a nonzero vector of `S` supported inside `v.support` of least support size.
  obtain ⟨w, ⟨hw, hw0, hwv⟩, hmin⟩ := (measure fun u : ι →₀ R ↦ u.support.card).wf.has_min
    {u | u ∈ S ∧ u ≠ 0 ∧ u.support ⊆ v.support} ⟨v, hv, hv0, subset_rfl⟩
  refine ⟨w, ⟨hw, hw0, fun u hu hu0 huw ↦ ?_⟩, hwv⟩
  by_contra hne
  exact hmin u ⟨hu, hu0, huw.trans hwv⟩ (card_lt_card (huw.ssubset_of_ne hne))

end Semiring

section CommRing

variable [CommRing R] {S : Submodule R (ι →₀ R)} {v w : ι →₀ R}

/-- Over a commutative ring, any vector `w ∈ S` supported inside the support of a support-minimal
vector `v` satisfies `v i • w = w i • v` for every coordinate `i`. -/
theorem IsSupportMinimal.smul_eq_smul_of_support_subset (hv : S.IsSupportMinimal v) (hw : w ∈ S)
    (hwv : w.support ⊆ v.support) (i : ι) :
    v i • w = w i • v := by
  classical
  by_cases hi : i ∈ v.support
  · refine sub_eq_zero.mp (hv.eq_zero_of_support_ssubset
      (S.sub_mem (S.smul_mem _ hw) (S.smul_mem _ hv.mem)) ?_)
    refine ((Finsupp.support_smul_sub_smul_subset_erase v w i).trans ?_).trans_ssubset
      (erase_ssubset hi)
    rw [union_eq_right.mpr hwv]
  · have hvi : v i = 0 := Finsupp.notMem_support_iff.mp hi
    have hwi : w i = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hi (hwv h)
    simp [hvi, hwi]

end CommRing

section DivisionRing

variable [DivisionRing K] {S : Submodule K (ι →₀ K)} {v w : ι →₀ K}

/-- A vector of `S` supported inside the support of a support-minimal vector `v` is a multiple of
`v`; the scalar is read off at any coordinate `i` where `v` does not vanish. -/
theorem IsSupportMinimal.eq_smul_of_support_subset (hv : S.IsSupportMinimal v) (hw : w ∈ S)
    (hwv : w.support ⊆ v.support) {i : ι} (hi : i ∈ v.support) :
    w = (w i * (v i)⁻¹) • v := by
  classical
  refine sub_eq_zero.mp (hv.eq_zero_of_support_ssubset (S.sub_mem hw (S.smul_mem _ hv.mem)) ?_)
  have hvi := Finsupp.mem_support_iff.mp hi
  refine ((Finsupp.support_sub_mul_inv_smul_subset_erase v w hvi).trans ?_).trans_ssubset
    (erase_ssubset hi)
  rw [union_eq_right.mpr hwv]

/-- A vector `v` is support-minimal in `S` exactly when it is a nonzero vector of `S` and every
vector of `S` supported inside its support is a multiple of `v`. -/
theorem isSupportMinimal_iff_forall_exists_eq_smul :
    S.IsSupportMinimal v ↔
      v ∈ S ∧ v ≠ 0 ∧ ∀ w ∈ S, w.support ⊆ v.support → ∃ c : K, w = c • v := by
  refine ⟨fun h ↦ ⟨h.mem, h.ne_zero, fun w hw hwv ↦ ?_⟩, fun ⟨hv, hv0, h⟩ ↦ ⟨hv, hv0, ?_⟩⟩
  · obtain ⟨i, hi⟩ := h.support_nonempty
    exact ⟨_, h.eq_smul_of_support_subset hw hwv hi⟩
  · intro w hw hw0 hwv
    obtain ⟨c, rfl⟩ := h w hw hwv
    exact Finsupp.support_smul_eq (left_ne_zero_of_smul hw0)

/-- **Scalar rigidity.** If rescaling the coordinates of a support-minimal vector `v` by
`f : ι → K` gives a vector of `S`, then `f` takes the same value at all points of the support
of `v`. -/
theorem IsSupportMinimal.apply_eq_apply_of_smul_mem (hv : S.IsSupportMinimal v) {f : ι → K}
    (hf : f • v ∈ S) {i j : ι} (hi : i ∈ v.support) (hj : j ∈ v.support) : f i = f j := by
  have hsupp : (f • v).support ⊆ v.support := fun k hk ↦ by
    simp only [Finsupp.mem_support_iff, Finsupp.coe_pointwise_smul, smul_eq_mul] at hk ⊢
    exact right_ne_zero_of_mul hk
  -- `f • v` is a multiple `c • v`, so every coordinate of `v` in its support is scaled by `c`.
  have heq := hv.eq_smul_of_support_subset hf hsupp hi
  have hcoord {k : ι} (hk : k ∈ v.support) : f k = (f • v) i * (v i)⁻¹ := by
    have := congr($heq k)
    simp only [Finsupp.coe_pointwise_smul, smul_eq_mul, Finsupp.smul_apply] at this
    exact mul_right_cancel₀ (Finsupp.mem_support_iff.mp hk) this
  rw [hcoord hi, hcoord hj]

/-- Support minimality is invariant under multiplication by a nonzero scalar. -/
@[simp]
theorem isSupportMinimal_smul_iff {c : K} (hc : c ≠ 0) :
    S.IsSupportMinimal (c • v) ↔ S.IsSupportMinimal v := by
  have hsupp : (c • v).support = v.support := Finsupp.support_smul_eq hc
  refine ⟨fun h ↦ ⟨(S.smul_mem_iff hc).mp h.mem, fun hv0 ↦ h.ne_zero (by simp [hv0]), ?_⟩,
    fun h ↦ h.of_support_subset (S.smul_mem c h.mem) (smul_ne_zero hc h.ne_zero) hsupp.subset⟩
  intro w hw hw0 hwv
  rw [← hsupp] at hwv ⊢
  exact h.support_eq_of_support_subset hw hw0 hwv

/-- In the line spanned by a vector, every nonzero vector is support-minimal. -/
@[simp]
theorem isSupportMinimal_span_singleton_iff {u : ι →₀ K} :
    (K ∙ u).IsSupportMinimal v ↔ v ∈ K ∙ u ∧ v ≠ 0 := by
  refine ⟨fun h ↦ ⟨h.mem, h.ne_zero⟩, fun ⟨hv, hv0⟩ ↦
    isSupportMinimal_iff_forall_exists_eq_smul.mpr ⟨hv, hv0, fun w hw _ ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hv
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp hw
  exact ⟨b * a⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ (left_ne_zero_of_smul hv0)]⟩

/-- In the whole space `ι →₀ K`, the support-minimal vectors are the nonzero multiples of the
basis vectors. -/
theorem isSupportMinimal_top_iff :
    (⊤ : Submodule K (ι →₀ K)).IsSupportMinimal v ↔ ∃ i, ∃ c ≠ 0, v = Finsupp.single i c := by
  classical
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.support_nonempty
    have hvi := Finsupp.mem_support_iff.mp hi
    have hsingle : (Finsupp.single i (v i)).support = {i} := Finsupp.support_single _ hvi
    have heq := h.support_eq_of_support_subset (mem_top) (Finsupp.single_ne_zero.mpr hvi)
      (hsingle ▸ singleton_subset_iff.mpr hi)
    exact ⟨i, v i, hvi, Finsupp.eq_single_iff.mpr ⟨(heq.symm.trans hsingle).subset, rfl⟩⟩
  · rintro ⟨i, c, hc, rfl⟩
    exact isSupportMinimal_single_iff.mpr ⟨mem_top, hc⟩

/-- The support-minimal vectors of `S` span `S`. -/
theorem span_setOf_isSupportMinimal (S : Submodule K (ι →₀ K)) :
    span K {v | S.IsSupportMinimal v} = S := by
  classical
  refine le_antisymm (span_le.mpr fun v hv ↦ hv.mem) fun v hv ↦ ?_
  -- Induct on the size of the support of `v`.
  induction hn : v.support.card using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  rcases eq_or_ne v 0 with rfl | hv0
  · exact zero_mem _
  -- Subtract from `v` a multiple of a support-minimal `w` to kill one coordinate of `v`.
  obtain ⟨w, hw, hwv⟩ := exists_isSupportMinimal_support_subset hv hv0
  obtain ⟨i, hi⟩ := hw.support_nonempty
  have hwi := Finsupp.mem_support_iff.mp hi
  have hlt : (v - (v i * (w i)⁻¹) • w).support.card < n := by
    refine hn ▸ card_lt_card (((Finsupp.support_sub_mul_inv_smul_subset_erase w v hwi).trans ?_)
      |>.trans_ssubset (erase_ssubset (hwv hi)))
    rw [union_eq_left.mpr hwv]
  have hrest := ih _ hlt _ (S.sub_mem hv (S.smul_mem _ hw.mem)) rfl
  simpa using add_mem hrest (smul_mem _ (v i * (w i)⁻¹) (subset_span hw))

end DivisionRing

end Submodule
