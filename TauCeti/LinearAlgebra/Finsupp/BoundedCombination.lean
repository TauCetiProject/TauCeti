/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Bounded integral linear combinations

Let `R` be a ring with a subring `S : Subring R` and a family `ν : ι → RingSeminorm R` of ring
seminorms (an empty index type `ι` drops the size condition and keeps only the integrality
condition). A finitely supported family `r : α →₀ R` has **bounded integral coefficients** on
`A : Set α` with denominator `d : R` and bound `B : ℝ` (`TauCeti.HasBoundedCoeffs S ν A d B r`)
when `r` is supported in `A`, every scaled coefficient `d * r x` lies in `S`, and
`∑ x ∈ r.support, ν i (r x) ≤ B` for all `i : ι`. A vector `z` in an `R`-module `Z` is a **bounded
integral linear combination** of `v : α → Z` (`TauCeti.IsBoundedCombination S ν v A d B z`) when it
equals `Finsupp.linearCombination R v r` for such an `r`.

This packages the denominator-and-size calculus for linear combinations:
- zero and addition (`HasBoundedCoeffs.zero`, `HasBoundedCoeffs.add`, `IsBoundedCombination.zero`,
  `IsBoundedCombination.add`), finite sums (`IsBoundedCombination.of_sum`), singletons
  (`IsBoundedCombination.smul_single`, `IsBoundedCombination.single`), monotonicity
  (`IsBoundedCombination.mono`), linear maps (`IsBoundedCombination.map`), submodule membership
  after clearing `d` (`IsBoundedCombination.smul_mem`), and denominator clearing
  (`IsBoundedCombination.smul_denom`);
- over a commutative ring `R`, substitution (`IsBoundedCombination.bind`,
  `IsBoundedCombination.bind_one`), scalar multiplication (`IsBoundedCombination.smul`,
  `IsBoundedCombination.of_eq_smul`), bilinear maps (`IsBoundedCombination.map₂`), and
  multilinear maps (`MultilinearMap.isBoundedCombination`).

## Main definitions and results

* `TauCeti.HasBoundedCoeffs`: finitely supported coefficients supported in `A` with denominator `d`
  into `S` and `ν`-sum at most `B` (with `HasBoundedCoeffs.zero` and `HasBoundedCoeffs.add`).
* `TauCeti.IsBoundedCombination` and `TauCeti.isBoundedCombination_iff`: vectors expressible as
  `Finsupp.linearCombination R v r` with `HasBoundedCoeffs S ν A d B r`.
* `TauCeti.IsBoundedCombination.bind`: substitution of bounded combinations multiplies denominators
  and bounds.
* `TauCeti.IsBoundedCombination.map₂`, `MultilinearMap.isBoundedCombination`:
  bilinear and multilinear maps send bounded combinations to bounded combinations with multiplied
  denominators and bounds.
* `TauCeti.IsBoundedCombination.smul_mem`: clearing `d` lands in any `S`-submodule containing `v`
  on `A`.

## References

* Adapted from `New.Seesaw.IsAdmissibleCoeffs` and `New.Seesaw.IsAdmissibleCombination` in
  `src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized from
  `ℂ` with `integralAway n`, natural denominators `d : ℕ`, and `ℂ`-automorphism norms to an
  arbitrary ring `R`, subring `S : Subring R`, family of `RingSeminorm R`, denominator `d : R`,
  and arbitrary bilinear and multilinear maps.
-/

public section

namespace TauCeti

section Ring

variable {R ι α Z Z' : Type*} [Ring R] [AddCommMonoid Z] [Module R Z]
  [AddCommMonoid Z'] [Module R Z']

/-- Finitely supported coefficients `r : α →₀ R` supported in `A`, with `d * r x ∈ S` for all `x`,
and `∑ x ∈ r.support, ν i (r x) ≤ B` for every ring seminorm `ν i`. -/
structure HasBoundedCoeffs (S : Subring R) (ν : ι → RingSeminorm R) (A : Set α) (d : R) (B : ℝ)
    (r : α →₀ R) : Prop where
  /-- Every point with a nonzero coefficient lies in `A`. -/
  support_subset : (r.support : Set α) ⊆ A
  /-- Scaling every coefficient on the left by `d` lands in `S`. -/
  mul_mem (x : α) : d * r x ∈ S
  /-- For every seminorm `ν i`, the sum of `ν i (r x)` is at most `B`. -/
  sum_le (i : ι) : r.sum (fun _ c ↦ ν i c) ≤ B

/-- A vector `z : Z` is a bounded integral linear combination of `v : α → Z` over `A` with
denominator `d` into `S` and `ν`-bound `B` if `z = Finsupp.linearCombination R v r` for some
`r : α →₀ R` satisfying `HasBoundedCoeffs S ν A d B r`. -/
def IsBoundedCombination (S : Subring R) (ν : ι → RingSeminorm R) (v : α → Z) (A : Set α)
    (d : R) (B : ℝ) (z : Z) : Prop :=
  ∃ r : α →₀ R, HasBoundedCoeffs S ν A d B r ∧ z = Finsupp.linearCombination R v r

/-- Characterization of `IsBoundedCombination` in terms of `HasBoundedCoeffs` and
`Finsupp.linearCombination`. -/
theorem isBoundedCombination_iff {S : Subring R} {ν : ι → RingSeminorm R} {v : α → Z}
    {A : Set α} {d : R} {B : ℝ} {z : Z} :
    IsBoundedCombination S ν v A d B z ↔
      ∃ r : α →₀ R, HasBoundedCoeffs S ν A d B r ∧ z = Finsupp.linearCombination R v r :=
  Iff.rfl

namespace HasBoundedCoeffs

variable {S : Subring R} {ν : ι → RingSeminorm R} {A : Set α} {d : R} {B B' : ℝ} {r r' : α →₀ R}

/-- Zero coefficients are bounded for every `B` that is nonnegative whenever `ι` is nonempty. -/
theorem zero (hB : ι → 0 ≤ B) : HasBoundedCoeffs S ν A d B (0 : α →₀ R) where
  support_subset := by simp
  mul_mem _ := by simp
  sum_le i := by simpa using hB i

/-- The sum of two bounded coefficient families has bound equal to the sum of their bounds. -/
theorem add (hr : HasBoundedCoeffs S ν A d B r) (hr' : HasBoundedCoeffs S ν A d B' r') :
    HasBoundedCoeffs S ν A d (B + B') (r + r') where
  support_subset := by
    classical
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
    · exact hr.support_subset h
    · exact hr'.support_subset h
  mul_mem x := by
    rw [Finsupp.add_apply, mul_add]
    exact S.add_mem (hr.mul_mem x) (hr'.mul_mem x)
  sum_le i := by
    classical
    let s : Finset α := r.support ∪ r'.support
    have hsum_le (f : α →₀ R) (hf : f.support ⊆ s) :
        ∑ x ∈ s, ν i (f x) = f.sum (fun _ c ↦ ν i c) := by
      rw [Finsupp.sum]
      exact (Finset.sum_subset hf fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]).symm
    calc (r + r').sum (fun _ c ↦ ν i c)
        ≤ ∑ x ∈ s, ν i (r x + r' x) := by
            rw [Finsupp.sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add
              fun _ _ _ ↦ apply_nonneg _ _
      _ ≤ ∑ x ∈ s, (ν i (r x) + ν i (r' x)) :=
            Finset.sum_le_sum fun x _ ↦ map_add_le_add (ν i) _ _
      _ = r.sum (fun _ c ↦ ν i c) + r'.sum (fun _ c ↦ ν i c) := by
            rw [Finset.sum_add_distrib, hsum_le r Finset.subset_union_left,
              hsum_le r' Finset.subset_union_right]
      _ ≤ B + B' := add_le_add (hr.sum_le i) (hr'.sum_le i)

end HasBoundedCoeffs

namespace IsBoundedCombination

variable {S : Subring R} {ν : ι → RingSeminorm R} {v : α → Z} {A : Set α} {d : R} {B : ℝ} {z : Z}

/-- Zero is a bounded integral combination for every `B` that is nonnegative whenever `ι` is
nonempty. -/
theorem zero (hB : ι → 0 ≤ B) : IsBoundedCombination S ν v A d B (0 : Z) :=
  ⟨0, .zero hB, by simp⟩

/-- The sum of two bounded integral combinations is a bounded integral combination with the summed
bound. -/
theorem add {B' : ℝ} {z' : Z} (hz : IsBoundedCombination S ν v A d B z)
    (hz' : IsBoundedCombination S ν v A d B' z') :
    IsBoundedCombination S ν v A d (B + B') (z + z') := by
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨r', hr', rfl⟩ := hz'
  exact ⟨r + r', hr.add hr', by simp⟩

/-- A finite sum `∑ x ∈ s, c x • v x` is a bounded integral combination over `(s : Set α)` whenever
each `d * c x ∈ S` and `∑ x ∈ s, ν i (c x) ≤ B` for every `i`. -/
theorem of_sum {s : Finset α} {c : α → R} (hc : ∀ x ∈ s, d * c x ∈ S)
    (hB : ∀ i : ι, ∑ x ∈ s, ν i (c x) ≤ B) :
    IsBoundedCombination S ν v s d B (∑ x ∈ s, c x • v x) := by
  classical
  refine ⟨Finsupp.indicator s fun x _ ↦ c x,
    ⟨Finsupp.support_indicator_subset _ _, fun x ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ s
    · simpa [hx] using hc x hx
    · simp [hx]
  · exact (Finsupp.sum_indicator_index _ (by simp)).trans_le (hB i)
  · rw [Finsupp.linearCombination_apply, Finsupp.sum_indicator_index _ (by simp)]

/-- A single scaled vector `c • v x` with `x ∈ A` is a bounded integral combination when
`d * c ∈ S` and `ν i c ≤ B` for every `i`. -/
theorem smul_single {c : R} {x : α} (hx : x ∈ A) (hc : d * c ∈ S) (hB : ∀ i : ι, ν i c ≤ B) :
    IsBoundedCombination S ν v A d B (c • v x) := by
  classical
  refine ⟨Finsupp.single x c, ⟨fun y hy ↦ ?_, fun y ↦ ?_, fun i ↦ ?_⟩, by simp⟩
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]
  · by_cases hy : x = y <;> simp [hy, hc]
  · simpa using hB i

/-- Each vector `v x` with `x ∈ A` is a bounded integral combination of bound `1` for any
denominator `d ∈ S`, provided `ν i 1 ≤ 1` for every `i`. -/
theorem single {x : α} (hx : x ∈ A) (hd : d ∈ S) (h1 : ∀ i : ι, ν i 1 ≤ 1) :
    IsBoundedCombination S ν v A d 1 (v x) := by
  simpa using smul_single (S := S) (ν := ν) (v := v) (c := 1) hx (by simpa using hd) h1

/-- Monotonicity in the support set `A`, the denominator `d` (multiplied on the left by `k ∈ S`),
and the bound `B`. -/
theorem mono (hz : IsBoundedCombination S ν v A d B z) {A' : Set α} (hA : A ⊆ A')
    {k : R} (hk : k ∈ S) {B' : ℝ} (hB : B ≤ B') :
    IsBoundedCombination S ν v A' (k * d) B' z := by
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨r, ⟨hr.support_subset.trans hA, fun x ↦ ?_, fun i ↦ (hr.sum_le i).trans hB⟩, rfl⟩
  rw [mul_assoc]
  exact S.mul_mem hk (hr.mul_mem x)

/-- A linear map `L : Z →ₗ[R] Z'` sends a bounded integral combination of `v` to one of `L ∘ v`
with the same support set, denominator, and bound. -/
theorem map (hz : IsBoundedCombination S ν v A d B z) (L : Z →ₗ[R] Z') :
    IsBoundedCombination S ν (L ∘ v) A d B (L z) := by
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, hr, by simp [Finsupp.linearCombination_apply, Finsupp.sum]⟩

/-- Clearing the denominator `d` lands in every `S`-submodule `M` containing `v x` for `x ∈ A`. -/
theorem smul_mem (hz : IsBoundedCombination S ν v A d B z) {M : Submodule S Z}
    (hv : ∀ x ∈ A, v x ∈ M) : d • z ∈ M := by
  obtain ⟨r, hr, rfl⟩ := hz
  rw [Finsupp.linearCombination_apply, Finsupp.smul_sum]
  refine sum_mem fun x hx ↦ ?_
  dsimp only
  rw [smul_smul]
  exact M.smul_mem ⟨d * r x, hr.mul_mem x⟩ (hv x (hr.support_subset hx))

/-- Clearing the denominator `d`: if `ν i d ≤ C` for all `i`, then `d • z` is a bounded integral
combination with denominator `1` and bound `C * B`. -/
theorem smul_denom (hz : IsBoundedCombination S ν v A d B z) {C : ℝ} (hC : ∀ i : ι, ν i d ≤ C) :
    IsBoundedCombination S ν v A 1 (C * B) (d • z) := by
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨d • r, ⟨fun x hx ↦ hr.support_subset (Finsupp.support_smul hx),
    fun x ↦ by simpa using hr.mul_mem x, fun i ↦ ?_⟩, ?_⟩
  · calc (d • r).sum (fun _ a ↦ ν i a)
        = ∑ x ∈ r.support, ν i (d * r x) := by
            rw [Finsupp.sum_smul_index' fun _ ↦ map_zero _]; simp [Finsupp.sum]
      _ ≤ ∑ x ∈ r.support, ν i d * ν i (r x) :=
            Finset.sum_le_sum fun x _ ↦ map_mul_le_mul (ν i) _ _
      _ = ν i d * ∑ x ∈ r.support, ν i (r x) := (Finset.mul_sum _ _ _).symm
      _ ≤ C * B :=
            mul_le_mul (hC i) (hr.sum_le i)
              (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
              ((apply_nonneg (ν i) d).trans (hC i))
  · simp [Finsupp.linearCombination_apply, Finsupp.smul_sum]

end IsBoundedCombination

end Ring

section CommRing

variable {R ι α α' Z Z' W : Type*} [CommRing R] [AddCommMonoid Z] [Module R Z]
  [AddCommMonoid Z'] [Module R Z'] [AddCommMonoid W] [Module R W]

namespace IsBoundedCombination

variable {S : Subring R} {ν : ι → RingSeminorm R} {v : α → Z} {A : Set α} {d : R} {B : ℝ} {z : Z}

/-- **Substitution.** If `z` is a bounded integral combination of `v` over `A` with denominator `d`
and bound `B`, and each `v x` (`x ∈ A`) is a bounded integral combination of `v'` over `A'` with
denominator `d'` and bound `B'`, then `z` is a bounded integral combination of `v'` over `A'` with
denominator `k * (d * d')` (for any `k ∈ S`) and any bound `C ≥ B * max B' 0`. -/
theorem bind {v' : α' → Z} {A' : Set α'} {d' k : R} {B' C : ℝ}
    (hz : IsBoundedCombination S ν v A d B z)
    (hv : ∀ x ∈ A, IsBoundedCombination S ν v' A' d' B' (v x))
    (hk : k ∈ S) (hB : B * max B' 0 ≤ C) :
    IsBoundedCombination S ν v' A' (k * (d * d')) C z := by
  classical
  obtain ⟨c, hc, rfl⟩ := hz
  have hcoeffs : ∀ x ∈ c.support, ∃ r : α' →₀ R, HasBoundedCoeffs S ν A' d' B' r ∧
      v x = Finsupp.linearCombination R v' r := fun x hx ↦ hv x (hc.support_subset hx)
  choose! r hr hv_eq using hcoeffs
  let t : α' →₀ R := ∑ x ∈ c.support, c x • r x
  refine ⟨t, ⟨fun y hy ↦ ?_, fun y ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · obtain ⟨x, hx, hy_mem⟩ := Finsupp.mem_support_finsetSum y hy
    exact (hr x hx).support_subset (Finsupp.support_smul hy_mem)
  · have hmul : k * (d * d') * t y = ∑ x ∈ c.support, k * (d * c x * (d' * r x y)) := by
      simp [t, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [hmul]
    exact sum_mem fun x hx ↦ S.mul_mem hk (S.mul_mem (hc.mul_mem x) ((hr x hx).mul_mem y))
  · let T : Finset α' := t.support
    have h_size (x : α) (hx : x ∈ c.support) : ∑ y ∈ T, ν i (r x y) ≤ max B' 0 := by
      calc ∑ y ∈ T, ν i (r x y)
          = ∑ y ∈ T with r x y ≠ 0, ν i (r x y) := by
              rw [Finset.sum_filter_of_ne]
              intro y _ hy
              exact fun h0 ↦ hy (by rw [h0, map_zero])
        _ ≤ ∑ y ∈ (r x).support, ν i (r x y) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_)
                fun _ _ _ ↦ apply_nonneg _ _
              exact Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hy).2
        _ ≤ B' := (hr x hx).sum_le i
        _ ≤ max B' 0 := le_max_left _ _
    calc t.sum (fun _ a ↦ ν i a)
        = ∑ y ∈ T, ν i (∑ x ∈ c.support, c x * r x y) := by
            simp [T, t, Finsupp.sum]
      _ ≤ ∑ y ∈ T, ∑ x ∈ c.support, ν i (c x) * ν i (r x y) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            exact (Finset.map_sum_le_sum (ν i) _ _).trans
              (Finset.sum_le_sum fun x _ ↦ map_mul_le_mul (ν i) _ _)
      _ = ∑ x ∈ c.support, ν i (c x) * ∑ y ∈ T, ν i (r x y) := by
            simp [Finset.mul_sum, Finset.sum_comm (s := T)]
      _ ≤ ∑ x ∈ c.support, ν i (c x) * max B' 0 :=
            Finset.sum_le_sum fun x hx ↦
              mul_le_mul_of_nonneg_left (h_size x hx) (apply_nonneg _ _)
      _ = (∑ x ∈ c.support, ν i (c x)) * max B' 0 := (Finset.sum_mul _ _ _).symm
      _ ≤ B * max B' 0 := mul_le_mul_of_nonneg_right (hc.sum_le i) (le_max_right _ _)
      _ ≤ C := hB
  · calc Finsupp.linearCombination R v c
        = ∑ x ∈ c.support, c x • Finsupp.linearCombination R v' (r x) := by
            rw [Finsupp.linearCombination_apply]
            exact Finset.sum_congr rfl fun x hx ↦ congrArg (c x • ·) (hv_eq x hx)
      _ = Finsupp.linearCombination R v' t := by
            simp only [t, map_sum, map_smul]

/-- Substitution without loss: if each `v x` (`x ∈ A`) is a bounded integral combination of `v'`
over `A'` with denominator `1` and bound `1`, then a bounded integral combination of `v` is one of
`v'` with the same denominator and bound. -/
theorem bind_one {v' : α' → Z} {A' : Set α'} (hz : IsBoundedCombination S ν v A d B z)
    (hv : ∀ x ∈ A, IsBoundedCombination S ν v' A' 1 1 (v x)) :
    IsBoundedCombination S ν v' A' d B z := by
  simpa using hz.bind hv S.one_mem (by simp)

/-- Scaling by `c ∈ S` with `ν i c ≤ 1` for all `i` preserves bounded integral combinations. -/
theorem smul (hz : IsBoundedCombination S ν v A d B z) {c : R} (hc : c ∈ S)
    (hν : ∀ i : ι, ν i c ≤ 1) :
    IsBoundedCombination S ν v A d B (c • z) :=
  (hz.map (LinearMap.lsmul R Z c)).bind_one fun _ hx ↦
    smul_single hx (by simpa using hc) hν

/-- If each `v x` (`x ∈ A`) equals `c • v' y` for some `c ∈ S` with `∀ i, ν i c ≤ 1` and `y ∈ A'`,
then a bounded integral combination of `v` is one of `v'` with the same denominator and bound. -/
theorem of_eq_smul {v' : α' → Z} {A' : Set α'} (hz : IsBoundedCombination S ν v A d B z)
    (hv : ∀ x ∈ A, ∃ c : R, c ∈ S ∧ (∀ i : ι, ν i c ≤ 1) ∧ ∃ y ∈ A', v x = c • v' y) :
    IsBoundedCombination S ν v' A' d B z := by
  refine hz.bind_one fun x hx ↦ ?_
  obtain ⟨c, hc, hν, y, hy, hxy⟩ := hv x hx
  rw [hxy]
  exact smul_single hy (by simpa using hc) hν

/-- **Bilinear maps.** A bilinear map `b : Z →ₗ[R] Z' →ₗ[R] W` sends bounded integral combinations
with denominators `d`, `d'` and bounds `B`, `B'` to a bounded integral combination over `A ×ˢ A'`
with denominator `d * d'` and bound `B * B'`. -/
theorem map₂ {v' : α' → Z'} {A' : Set α'} {d' : R} {B' : ℝ} {z' : Z'}
    (hz : IsBoundedCombination S ν v A d B z) (b : Z →ₗ[R] Z' →ₗ[R] W)
    (hz' : IsBoundedCombination S ν v' A' d' B' z') :
    IsBoundedCombination S ν (fun p : α × α' ↦ b (v p.1) (v' p.2)) (A ×ˢ A') (d * d') (B * B')
      (b z z') := by
  classical
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨r', hr', rfl⟩ := hz'
  let s : Finset (α × α') := r.support ×ˢ r'.support
  have hcomb :
      IsBoundedCombination S ν (fun p : α × α' ↦ b (v p.1) (v' p.2)) s (d * d') (B * B')
        (∑ p ∈ s, (r p.1 * r' p.2) • b (v p.1) (v' p.2)) := by
    refine of_sum (fun p _ ↦ ?_) (fun i ↦ ?_)
    · rw [mul_mul_mul_comm]
      exact S.mul_mem (hr.mul_mem p.1) (hr'.mul_mem p.2)
    · calc ∑ p ∈ s, ν i (r p.1 * r' p.2)
          ≤ ∑ p ∈ s, ν i (r p.1) * ν i (r' p.2) :=
              Finset.sum_le_sum fun p _ ↦ map_mul_le_mul (ν i) _ _
        _ = (∑ x ∈ r.support, ν i (r x)) * ∑ y ∈ r'.support, ν i (r' y) := by
              rw [Finset.sum_product, Finset.sum_mul_sum]
        _ ≤ B * B' := mul_le_mul (hr.sum_le i) (hr'.sum_le i)
              (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
              ((Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _).trans (hr.sum_le i))
  have heq : b (Finsupp.linearCombination R v r) (Finsupp.linearCombination R v' r') =
      ∑ p ∈ s, (r p.1 * r' p.2) • b (v p.1) (v' p.2) := by
    calc b (Finsupp.linearCombination R v r) (Finsupp.linearCombination R v' r')
        = ∑ y ∈ r'.support, ∑ x ∈ r.support, (r x * r' y) • b (v x) (v' y) := by
            simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
              map_smul, LinearMap.smul_apply, Finset.smul_sum, smul_smul, mul_comm (r' _)]
      _ = ∑ p ∈ s, (r p.1 * r' p.2) • b (v p.1) (v' p.2) := by
            rw [Finset.sum_comm, ← Finset.sum_product']
  rw [heq]
  simpa using hcomb.mono (by intro p hp; exact ⟨hr.support_subset (Finset.mem_product.mp hp).1,
    hr'.support_subset (Finset.mem_product.mp hp).2⟩) S.one_mem le_rfl

end IsBoundedCombination

/-- **Multilinear maps.** A multilinear map `M : (Π k, F k) →ₘₗ[R] W` sends a finite family of
bounded integral combinations with denominators `d k` and bounds `B k` to a bounded integral
combination over `Set.univ.pi A` with denominator `∏ k, d k` and bound `∏ k, B k`, provided
`ν i 1 ≤ 1` for every `i`. -/
theorem _root_.MultilinearMap.isBoundedCombination {S : Subring R} {ν : ι → RingSeminorm R}
    {κ : Type*} [Fintype κ]
    {α : κ → Type*} {F : κ → Type*} [∀ k, AddCommMonoid (F k)] [∀ k, Module R (F k)]
    {v : ∀ k, α k → F k} {A : ∀ k, Set (α k)} {d : κ → R} {B : κ → ℝ} {f : ∀ k, F k}
    (M : (Π k, F k) →ₘₗ[R] W) (h1 : ∀ i : ι, ν i 1 ≤ 1)
    (hf : ∀ k, IsBoundedCombination S ν (v k) (A k) (d k) (B k) (f k)) :
    IsBoundedCombination S ν (fun y : ∀ k, α k ↦ M fun k ↦ v k (y k)) (Set.univ.pi A)
      (∏ k, d k) (∏ k, B k) (M f) := by
  classical
  choose r hr hf_eq using hf
  let s : Finset (∀ k, α k) := Fintype.piFinset fun k ↦ (r k).support
  have hcomb :
      IsBoundedCombination S ν (fun y : ∀ k, α k ↦ M fun k ↦ v k (y k)) s
        (∏ k, d k) (∏ k, B k)
        (∑ y ∈ s, (∏ k, r k (y k)) • M fun k ↦ v k (y k)) := by
    refine IsBoundedCombination.of_sum (fun y _ ↦ ?_) (fun i ↦ ?_)
    · rw [← Finset.prod_mul_distrib]
      exact prod_mem fun k _ ↦ (hr k).mul_mem (y k)
    · calc ∑ y ∈ s, ν i (∏ k, r k (y k))
          ≤ ∑ y ∈ s, ∏ k, ν i (r k (y k)) :=
              Finset.sum_le_sum fun y _ ↦
                Finset.le_prod_of_submultiplicative_of_nonneg (ν i) (apply_nonneg _) (h1 i)
                  (map_mul_le_mul _) Finset.univ _
        _ = ∏ k, ∑ x ∈ (r k).support, ν i (r k x) :=
              (Finset.prod_univ_sum (t := fun k ↦ (r k).support)
                (f := fun k x ↦ ν i (r k x))).symm
        _ ≤ ∏ k, B k := by
              gcongr with k _
              · exact fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg (ν i) _
              · exact (hr k).sum_le i
  have heq : M f = ∑ y ∈ s, (∏ k, r k (y k)) • M fun k ↦ v k (y k) := by
    have hf' : f = fun k ↦ ∑ x ∈ (r k).support, r k x • v k x :=
      funext fun k ↦ hf_eq k
    rw [hf', M.map_sum_finset]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simpa using M.map_smul_univ (fun k ↦ r k (y k)) (fun k ↦ v k (y k))
  rw [heq]
  simpa using hcomb.mono (A' := Set.univ.pi A)
    (fun y hy k _ ↦ (hr k).support_subset (Fintype.mem_piFinset.mp hy k)) S.one_mem le_rfl

end CommRing

end TauCeti
