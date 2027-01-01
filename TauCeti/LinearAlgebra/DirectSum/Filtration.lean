/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module

/-!
# Maps to and from direct sums compatible with an exhaustive filtration

Let `N 0 ≤ N 1 ≤ ⋯` be an increasing sequence of submodules of `M`, and `f j : Q j → M` linear
maps with values in `N (j + 1)`. The sum `DirectSum.toModule R ℕ M f` out of `⨁ j, Q j` is
injective when `f j q ∈ N j` forces `q = 0`, and surjective when `N 0 = ⊥`, the filtration is
exhaustive, and every element of `N (J + 1)` is congruent modulo `N J` to a value of `f J`.

Dually, let `f : M → ⨁ j, Q j` be a linear map. It is injective when `N 0 = ⊥`, the filtration is
exhaustive, and an element of `N (j + 1)` with vanishing `j`-th component lies in `N j`. It is
surjective when it maps `N j` to the sum of the summands `Q i` with `i < j`, and `N (j + 1)` onto
`Q j`.

## Main declarations

* `DirectSum.toModule_injective_of_filtration`
* `DirectSum.toModule_surjective_of_filtration`
* `DirectSum.injective_of_filtration`
* `DirectSum.surjective_of_filtration`
-/

public section

open DirectSum

namespace DirectSum

section Injective

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] {Q : ℕ → Type*}
  [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)]

/-- The sum of maps `f j : Q j → M` out of the pieces of a direct sum is injective when `f j`
lands in the `(j + 1)`-st step of an increasing filtration of `M` and `f j q ∈ N j` implies
`q = 0`; this forces each `f j` to be injective with image meeting `N j` only in `0`. -/
theorem toModule_injective_of_filtration (N : ℕ → Submodule R M) (hN : Monotone N)
    (f : ∀ j, Q j →ₗ[R] M) (hmem : ∀ j q, f j q ∈ N (j + 1))
    (hzero : ∀ j q, f j q ∈ N j → q = 0) :
    Function.Injective (DirectSum.toModule R ℕ M f) := by
  classical
  have key (J : ℕ) : ∀ d : ⨁ j, Q j, (∀ j ∈ d.support, j < J) →
      DirectSum.toModule R ℕ M f d ∈ N J ∧ (DirectSum.toModule R ℕ M f d = 0 → d = 0) := by
    induction J with
    | zero =>
      intro d hd
      have : d = 0 := DFinsupp.support_eq_empty.mp <|
        Finset.eq_empty_of_forall_notMem fun j hj ↦ Nat.not_lt_zero _ (hd j hj)
      subst this
      simp
    | succ J ih =>
      intro d hd
      have hd' : ∀ j ∈ (d.erase J).support, j < J := by
        intro j hj
        rw [DFinsupp.support_erase, Finset.mem_erase] at hj
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (hd j hj.2)) hj.1
      obtain ⟨hmemJ, hzeroJ⟩ := ih _ hd'
      have hd_eq : d = d.erase J + DFinsupp.single J (d J) := (DFinsupp.erase_add_single J d).symm
      have hψd : DirectSum.toModule R ℕ M f d =
          DirectSum.toModule R ℕ M f (d.erase J) + f J (d J) := by
        have hsingle : DirectSum.toModule R ℕ M f (DFinsupp.single J (d J)) = f J (d J) :=
          DirectSum.toModule_lof R J (d J)
        rw [hd_eq, map_add, hsingle, DFinsupp.erase_add_single]
      refine ⟨hψd ▸ add_mem (hN J.le_succ hmemJ) (hmem J (d J)), fun h ↦ ?_⟩
      have hJ : d J = 0 := by
        refine hzero J (d J) ?_
        have : f J (d J) = -DirectSum.toModule R ℕ M f (d.erase J) :=
          eq_neg_of_add_eq_zero_right (hψd.symm.trans h)
        -- Negate in the additive group `⨁ j, Q j`, since `N J` need not be closed under negation
        -- when `R` is only a semiring.
        have hneg := (ih (-(d.erase J)) (by simpa only [DFinsupp.support_neg] using hd')).1
        rw [map_neg] at hneg
        exact this ▸ hneg
      have herase : d.erase J = 0 := hzeroJ (by simpa [hJ] using hψd.symm.trans h)
      rw [hd_eq, herase, hJ, zero_add, DFinsupp.single_zero]
  rw [injective_iff_map_eq_zero]
  intro d hd
  refine (key (d.support.sup id + 1) d fun j hj ↦ ?_).2 hd
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)

end Injective

section Surjective

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] {Q : ℕ → Type*}
  [∀ j, AddCommMonoid (Q j)] [∀ j, Module R (Q j)]

/-- The sum of maps `f j : Q j → M` out of the pieces of a direct sum is surjective when the
filtration `N` of `M` starts at `⊥`, is exhaustive, and every element of `N (J + 1)` is congruent
modulo `N J` to a value of `f J`. -/
theorem toModule_surjective_of_filtration (N : ℕ → Submodule R M) (h0 : N 0 = ⊥)
    (htop : ⨆ j, N j = ⊤) (f : ∀ j, Q j →ₗ[R] M)
    (hsplit : ∀ J, ∀ x ∈ N (J + 1), ∃ q, x - f J q ∈ N J) :
    Function.Surjective (DirectSum.toModule R ℕ M f) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff, ← htop, iSup_le_iff]
  intro J
  induction J with
  | zero => simp [h0]
  | succ J ih =>
    intro x hx
    obtain ⟨q, hq⟩ := hsplit J x hx
    obtain ⟨d, hd⟩ := ih hq
    refine ⟨d + DirectSum.of Q J q, ?_⟩
    have hof : DirectSum.toModule R ℕ M f (DirectSum.of Q J q) = f J q :=
      DirectSum.toModule_lof R J q
    rw [map_add, hd, hof, sub_add_cancel]

end Surjective

section ToDirectSum

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] {Q : ℕ → Type*}

/-- A linear map `f` from `M` to a direct sum is injective when the filtration `N` of `M` starts at
`⊥`, every element of `M` lies in some step, and an element of `N (j + 1)` lies in `N j` if the
`j`-th component of its image vanishes. -/
theorem injective_of_filtration [∀ j, AddCommMonoid (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → Submodule R M) (h0 : N 0 = ⊥) (hex : ∀ x, ∃ j, x ∈ N j) (f : M →ₗ[R] ⨁ j, Q j)
    (hmem : ∀ j, ∀ x ∈ N (j + 1), f x j = 0 → x ∈ N j) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨j, hj⟩ := hex x
  induction j with
  | zero => simpa [h0] using hj
  | succ j ih => exact ih (hmem j x hj (by simp [hx]))

/-- A linear map `f` from `M` to a direct sum is surjective when it is triangular for a filtration
`N` of `M`, in the sense that the components of `f x` from the `j`-th on vanish for `x ∈ N j`, and
its diagonal components `N (j + 1) → Q j` are surjective. -/
theorem surjective_of_filtration [∀ j, AddCommMonoid (Q j)] [∀ j, Module R (Q j)]
    (N : ℕ → Submodule R M) (f : M →ₗ[R] ⨁ j, Q j)
    (hzero : ∀ j, ∀ x ∈ N j, ∀ i, j ≤ i → f x i = 0)
    (hsurj : ∀ j q, ∃ x ∈ N (j + 1), f x j = q) : Function.Surjective f := by
  classical
  -- Correct the last nonzero component first.
  suffices h : ∀ (j : ℕ) (d : ⨁ j, Q j), (∀ i, j ≤ i → d i = 0) → ∃ x, f x = d from fun d ↦
    h (d.support.sup id + 1) d fun i hi ↦ DFinsupp.notMem_support_iff.1 fun hd ↦
      (Finset.le_sup (f := id) hd).not_gt hi
  intro j
  induction j with
  | zero => exact fun d hd ↦ ⟨0, by ext i; simp [hd i i.zero_le]⟩
  | succ j ih =>
    intro d hd
    obtain ⟨x, hx, hxd⟩ := hsurj j (d j)
    -- The parts of `f x` and of `d` below `j` are in the range.
    have h (e : ⨁ j, Q j) (he : ∀ i, j + 1 ≤ i → e i = 0) : ∃ y, f y = DFinsupp.erase j e :=
      ih _ fun i hi ↦ by
        obtain rfl | hi := hi.eq_or_lt
        · exact DFinsupp.erase_same
        · exact (DFinsupp.erase_ne hi.ne').trans (he i hi)
    obtain ⟨y, hy⟩ := h (f x) (hzero (j + 1) x hx)
    obtain ⟨z, hz⟩ := h d hd
    have hsplit {e e' : ⨁ j, Q j} (h : e' = DFinsupp.erase j e) : of Q j (e j) + e' = e := by
      rw [h]
      -- The inclusion `of` of a summand is by definition `DFinsupp.single`.
      exact DFinsupp.single_add_erase j e
    have hxy : f (x - y) = of Q j (d j) := calc
      f (x - y) = of Q j (d j) + f y + f (-y) := by
        rw [← hxd, hsplit hy, sub_eq_add_neg, map_add]
      _ = of Q j (d j) := by simp [add_assoc, ← map_add]
    exact ⟨x - y + z, by rw [map_add, hxy, hsplit hz]⟩

end ToDirectSum

end DirectSum
