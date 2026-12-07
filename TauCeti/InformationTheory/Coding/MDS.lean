/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Bounds.Singleton
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.InformationSet
import TauCeti.InformationTheory.Hamming

/-!
# Maximum distance separable codes

A linear code of length `n`, dimension `k` and minimum distance `d` satisfies the Singleton bound
`k + d ≤ n + 1` (`TauCeti.finrank_add_hammingMinDist_le`). It is *maximum distance separable*
(MDS) when equality holds. The zero code has `k = d = 0` and is not MDS.

A nonzero code is MDS exactly when every nonzero codeword has weight greater than `n - k`. Over a
field it is MDS exactly when every set of `k` coordinates is an information set: a set of `k`
coordinates fails to be one precisely when some nonzero codeword vanishes on it. The Euclidean
dual of an MDS code of dimension `k < n` is again MDS. If a nonzero dual word `y` had weight at
most `k`, its support would extend to an information set `s` of `k` coordinates, and a codeword
equal to `1` at one point of the support of `y` and to `0` on the rest of `s` would have nonzero
dot product with `y`.

## Main definitions

* `TauCeti.IsMDS C`: the linear code `C` attains the Singleton bound.

## Main results

* `TauCeti.isMDS_iff_card_add_one_le`: a code is MDS exactly when `n + 1 ≤ k + d`.
* `TauCeti.IsMDS.ne_bot`: an MDS code is nonzero.
* `TauCeti.isMDS_iff_forall_hammingNorm`: a nonzero code is MDS exactly when every nonzero
  codeword has weight greater than `n - k`.
* `TauCeti.isMDS_iff_forall_isInformationSet`: a nonzero code over a field is MDS exactly when
  every set of `k` coordinates is an information set.
* `TauCeti.IsMDS.euclideanDual`: the Euclidean dual of an MDS code of dimension `k < n` is MDS.
* `TauCeti.isMDS_euclideanDual_iff`: for `0 < k < n` a code is MDS exactly when its Euclidean
  dual is.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Definition 5.3.1 and
  Proposition 5.3.3.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, Chapter 11 (the information-set characterization and the dual of an MDS code).
-/

public section

open Function Set

namespace TauCeti

section Semiring

variable {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq R] {C : LinearCode R ι}

/-- A linear code of length `n`, rank `k` and minimum distance `d` is *maximum distance separable*
(MDS) when it attains the Singleton bound: `k + d = n + 1`. The zero code has `k = d = 0` and is
not MDS. -/
def IsMDS (C : LinearCode R ι) : Prop :=
  Module.finrank R C + (C : Set (ι → R)).hammingMinDist = Fintype.card ι + 1

/-- The defining equation of an MDS code. -/
theorem isMDS_def :
    IsMDS C ↔ Module.finrank R C + (C : Set (ι → R)).hammingMinDist = Fintype.card ι + 1 :=
  Iff.rfl

/-- By the Singleton bound, a code is MDS exactly when `n + 1 ≤ k + d`. -/
theorem isMDS_iff_card_add_one_le [StrongRankCondition R] :
    IsMDS C ↔ Fintype.card ι + 1 ≤ Module.finrank R C + (C : Set (ι → R)).hammingMinDist :=
  ⟨Eq.ge, (finrank_add_hammingMinDist_le C).antisymm⟩

/-- The minimum distance of an MDS code of length `n` and rank `k` is `n + 1 - k`. -/
theorem IsMDS.hammingMinDist_eq (h : IsMDS C) :
    (C : Set (ι → R)).hammingMinDist = Fintype.card ι + 1 - Module.finrank R C := by
  rw [isMDS_def] at h
  omega

/-- The zero code is not MDS. -/
@[simp]
theorem not_isMDS_bot [Nontrivial R] : ¬IsMDS (⊥ : LinearCode R ι) := by
  simp [isMDS_def]

/-- An MDS code is nonzero. -/
theorem IsMDS.ne_bot [Nontrivial R] (h : IsMDS C) : C ≠ ⊥ := by
  rintro rfl
  exact not_isMDS_bot h

end Semiring

section Ring

variable {R ι : Type*} [Ring R] [StrongRankCondition R] [Fintype ι] [DecidableEq R]
  {C : LinearCode R ι}

/-- A nonzero linear code of length `n` and rank `k` is MDS exactly when every nonzero codeword
has weight greater than `n - k`. -/
theorem isMDS_iff_forall_hammingNorm (hC : C ≠ ⊥) :
    IsMDS C ↔ ∀ x ∈ C, x ≠ 0 → Fintype.card ι + 1 ≤ Module.finrank R C + hammingNorm x := by
  rw [isMDS_iff_card_add_one_le]
  refine ⟨fun h x hx hx0 ↦ h.trans ?_, fun h ↦ ?_⟩
  · grw [hammingMinDist_le_hammingNorm C.zero_mem hx hx0]
  · have hE : C.toAddSubgroup ≠ ⊥ := fun hE ↦
      hC (Submodule.toAddSubgroup_injective (hE.trans Submodule.bot_toAddSubgroup.symm))
    obtain ⟨x, hx, hx0, hd⟩ := exists_hammingNorm_eq_hammingMinDist hE
    rw [Submodule.coe_toAddSubgroup] at hd
    exact hd ▸ h x hx hx0

end Ring

section Field

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {C : LinearCode F ι}

/-- In an MDS code of dimension `k`, every set of `k` coordinates is an information set. -/
theorem IsMDS.isInformationSet (h : IsMDS C) {s : Set ι} (hs : s.ncard = Module.finrank F C) :
    IsInformationSet C s := by
  rw [isInformationSet_iff_forall_eq_zero_of_ncard_eq hs]
  intro x hx hxs
  by_contra hx0
  -- A nonzero codeword vanishing on `s` has weight at most `n - k`.
  have hw := (isMDS_iff_forall_hammingNorm h.ne_bot).1 h x hx hx0
  have hz : s.ncard ≤ (Finset.univ.filter fun i ↦ x i = 0).card := by
    rw [← ncard_coe_finset, Finset.coe_filter_univ]
    exact ncard_le_ncard hxs
  have := card_filter_eq_add_hammingDist x 0
  simp only [Pi.zero_apply, hammingDist_zero_right] at this
  omega

/-- A nonzero linear code of dimension `k` is MDS exactly when every set of `k` coordinates is an
information set. -/
theorem isMDS_iff_forall_isInformationSet (hC : C ≠ ⊥) :
    IsMDS C ↔ ∀ s : Set ι, s.ncard = Module.finrank F C → IsInformationSet C s := by
  refine ⟨fun h s hs ↦ h.isInformationSet hs, fun h ↦ ?_⟩
  refine (isMDS_iff_forall_hammingNorm hC).2 fun x hx hx0 ↦ ?_
  by_contra! hw
  -- A nonzero codeword of weight at most `n - k` vanishes on some set of `k` coordinates.
  have := card_filter_eq_add_hammingDist x 0
  simp only [Pi.zero_apply, hammingDist_zero_right] at this
  obtain ⟨t, hzt, ht⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i ↦ x i = 0) (n := Module.finrank F C) (by omega)
  have hs : (t : Set ι).ncard = Module.finrank F C := by rw [ncard_coe_finset, ht]
  exact hx0 <| (isInformationSet_iff_forall_eq_zero_of_ncard_eq hs).1 (h _ hs) x hx
    fun i hi ↦ (Finset.mem_filter.1 (hzt hi)).2

/-- The Euclidean dual of an MDS code of length `n` and dimension `k < n` is MDS. -/
theorem IsMDS.euclideanDual (h : IsMDS C) (hk : Module.finrank F C < Fintype.card ι) :
    IsMDS C.euclideanDual := by
  classical
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  have hD : C.euclideanDual ≠ ⊥ := by
    intro hD
    rw [hD, finrank_bot] at hdim
    omega
  refine (isMDS_iff_forall_hammingNorm hD).2 fun y hy hy0 ↦ ?_
  by_contra! hw
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy0
  -- The support of `y` has at most `k` elements, so it extends to a set `s` of `k` coordinates,
  -- which is an information set of `C`.
  have hT : (support y).ncard ≤ Module.finrank F C := by
    rw [← hammingNorm_eq_ncard_support]
    omega
  obtain ⟨s, hTs, -, hs⟩ := exists_subsuperset_card_eq (subset_univ (support y)) hT
    (by rw [ncard_univ, Nat.card_eq_fintype_card]; omega)
  -- Some codeword `x` is `1` at `i` and `0` at the other coordinates of `s`.
  obtain ⟨⟨x, hx⟩, hxs⟩ := (h.isInformationSet hs).surjective
    fun j : s ↦ if (j : ι) = i then (1 : F) else 0
  have hxj (j : ι) (hj : j ∈ s) : x j = if j = i then 1 else 0 := congrFun hxs ⟨j, hj⟩
  -- Its dot product with `y` is `y i ≠ 0`.
  have hxy := Submodule.mem_euclideanDual.1 hy x hx
  rw [dotProduct, Finset.sum_eq_single i] at hxy
  · simp only [hxj i (hTs hi), ↓reduceIte, one_mul] at hxy
    exact hi hxy
  · intro j _ hji
    by_cases hj : y j = 0
    · rw [hj, mul_zero]
    · simp [hxj j (hTs hj), hji]
  · simp

/-- A linear code of length `n` and dimension `0 < k < n` is MDS exactly when its Euclidean dual
is MDS. -/
theorem isMDS_euclideanDual_iff (hk₀ : 0 < Module.finrank F C)
    (hk : Module.finrank F C < Fintype.card ι) :
    IsMDS C.euclideanDual ↔ IsMDS C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.euclideanDual hk⟩
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  simpa using h.euclideanDual (by omega)

end Field

end TauCeti
