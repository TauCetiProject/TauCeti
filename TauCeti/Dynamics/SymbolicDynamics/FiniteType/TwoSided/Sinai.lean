/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.TwoSided.Lipschitz
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Sinai's lemma: potentials that depend only on the future

Let `0 < θ < 1`, and let `φ` be a function on the two-sided subshift of finite type `sftTwoSided A`,
over a discrete alphabet, that is Lipschitz for the metric `d_θ x y = θ ^ min {|k| | x k ≠ y k}`.
**Sinai's lemma** (`TauCeti.exists_eq_sftFuture_add_coboundary`) says that `φ` is cohomologous to a
function of the future `(x 0, x 1, …)`: there are `ψ` on `sftOneSided A` and `u` on `sftTwoSided A`,
both Lipschitz for `d_√θ`, with

`φ x = ψ (x 0, x 1, …) + u (σ x) - u x`.

So `φ` and `ψ` have the same Birkhoff sums up to a bounded error
(`TauCeti.exists_abs_birkhoffSum_sub_le_of_mem_sftTwoSidedLipschitz`). For a finite alphabet, where
the one-sided shift has a transfer operator, this is a step towards reducing the thermodynamic
formalism of the two-sided shift to that of the one-sided shift.

The theorems are stated for every `θ < 1`, with the classes `TauCeti.sftTwoSidedLipschitz A θ` and
`TauCeti.sftLipschitz A √θ`. For `θ ≤ 0`, where `√θ = 0`, a function `φ` in the first class depends
only on `x 0` (and is constant if `θ < 0`), so it is already a function of the future.

For the proof with `0 < θ < 1`, let `r x` have the future of `x` and a past that depends only on
`x 0`. Then `u x = -∑' n, (φ (σ^n x) - φ (σ^n (r x)))` converges, since `σ^n x` and `σ^n (r x)`
agree at every coordinate `≥ -n`, and `φ - u ∘ σ + u` depends only on the future. If `x` and `y`
agree at the coordinates `k` with `|k| < m`, the `n`-th terms for `x` and `y` differ by at most a
constant times `min (θ ^ n) (θ ^ (m - n))`, and the sum of these is at most a constant times
`θ ^ (m / 2)`: this is the loss from `θ` to `√θ`.

## References

* W. Parry and M. Pollicott, *Zeta functions and the periodic orbit structure of hyperbolic
  dynamics*, Astérisque 187–188 (1990), Proposition 1.2.
-/

public section

open Function

namespace TauCeti

variable {α : Type*} {A : α → α → Bool} {θ : ℝ}

/-- A quantity that is at most `K t ^ (2 n)` and at most `K t ^ (2 (m - n))` is at most
`K t ^ m t ^ |⌊m / 2⌋ - n|`. -/
private theorem le_mul_pow_natAbs {a K t : ℝ} (hK : 0 ≤ K) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {m n : ℕ}
    (h₁ : a ≤ K * (t ^ 2) ^ n) (h₂ : a ≤ K * (t ^ 2) ^ (m - n)) :
    a ≤ K * t ^ m * t ^ (((m / 2 : ℕ) : ℤ) - n).natAbs := by
  rw [mul_assoc, ← pow_add]
  rw [← pow_mul] at h₁ h₂
  rcases le_or_gt (2 * n) m with h | h
  · exact h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht₀ ht₁ (by omega)) hK)
  · exact h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht₀ ht₁ (by omega)) hK)

section Series

variable {φ : sftTwoSided A → ℝ} {K : ℝ}

/-- Along the orbits of two points with the same future, a Lipschitz function differs by at most
`K θ ^ n` at the time `n`. -/
private theorem abs_sub_iterate_le_of_sftFuture_eq (hφ : ∀ (m : ℕ) (x y : sftTwoSided A),
      (∀ k : ℤ, k.natAbs < m → x.val k = y.val k) → |φ x - φ y| ≤ K * θ ^ m)
    {x y : sftTwoSided A} (hxy : sftFuture x = sftFuture y) (n : ℕ) :
    |φ ((sftTwoSidedShift A)^[n] x) - φ ((sftTwoSidedShift A)^[n] y)| ≤ K * θ ^ n :=
  hφ n _ _ fun k hk ↦ by
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + n by omega)
    rw [sftTwoSidedShift_iterate_apply, sftTwoSidedShift_iterate_apply, hj, ← sftFuture_apply, hxy,
      sftFuture_apply]

private theorem summable_sub_iterate_of_sftFuture_eq (hφ : ∀ (m : ℕ) (x y : sftTwoSided A),
      (∀ k : ℤ, k.natAbs < m → x.val k = y.val k) → |φ x - φ y| ≤ K * θ ^ m)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) {x y : sftTwoSided A} (hxy : sftFuture x = sftFuture y) :
    Summable fun n ↦ φ ((sftTwoSidedShift A)^[n] x) - φ ((sftTwoSidedShift A)^[n] y) :=
  .of_norm_bounded ((summable_geometric_of_lt_one hθ₀ hθ₁).mul_left K)
    fun n ↦ by simpa only [Real.norm_eq_abs] using abs_sub_iterate_le_of_sftFuture_eq hφ hxy n

/-- For `0 ≤ t < 1`, the series `∑' n, (φ (σ^n x) - φ (σ^n (r x)))` is Lipschitz for `d_t` as a
function of `x` if `φ` is Lipschitz for `d_(t ^ 2)`. Here `r x` has the future of `x`, and its past
depends only on `x 0`. -/
private theorem abs_tsum_sub_tsum_le {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (hφ : ∀ (m : ℕ) (x y : sftTwoSided A),
      (∀ k : ℤ, k.natAbs < m → x.val k = y.val k) → |φ x - φ y| ≤ K * (t ^ 2) ^ m)
    {r : sftTwoSided A → sftTwoSided A} (hr : ∀ x, sftFuture (r x) = sftFuture x)
    (hr' : ∀ (m : ℕ) (x y : sftTwoSided A), (∀ k : ℤ, k.natAbs < m → x.val k = y.val k) →
      ∀ k : ℤ, k.natAbs < m → (r x).val k = (r y).val k)
    {m : ℕ} {x y : sftTwoSided A} (hxy : ∀ k : ℤ, k.natAbs < m → x.val k = y.val k) :
    |∑' n, (φ ((sftTwoSidedShift A)^[n] x) - φ ((sftTwoSidedShift A)^[n] (r x))) -
      ∑' n, (φ ((sftTwoSidedShift A)^[n] y) - φ ((sftTwoSidedShift A)^[n] (r y)))| ≤
        2 * K * (∑' j : ℤ, t ^ j.natAbs) * t ^ m := by
  have hK : 0 ≤ K := by simpa using hφ 0 x x fun _ _ ↦ rfl
  have hsum (x : sftTwoSided A) := summable_sub_iterate_of_sftFuture_eq hφ (by positivity)
    (pow_lt_one₀ ht₀ ht₁ two_ne_zero) (hr x).symm
  have hinj : Injective fun n : ℕ ↦ ((m / 2 : ℕ) : ℤ) - n := fun a b h ↦ by simpa using h
  have hZ := summable_pow_natAbs ht₀ ht₁
  -- Two points that agree at the coordinates `k` with `|k| < m`, along their orbits.
  have hshift {x y : sftTwoSided A} (h : ∀ k : ℤ, k.natAbs < m → x.val k = y.val k) (n : ℕ) :
      |φ ((sftTwoSidedShift A)^[n] x) - φ ((sftTwoSidedShift A)^[n] y)| ≤ K * (t ^ 2) ^ (m - n) :=
    hφ _ _ _ fun k hk ↦ by simpa using h (k + n) (by omega)
  have hterm (n : ℕ) : ‖(φ ((sftTwoSidedShift A)^[n] x) - φ ((sftTwoSidedShift A)^[n] (r x))) -
      (φ ((sftTwoSidedShift A)^[n] y) - φ ((sftTwoSidedShift A)^[n] (r y)))‖ ≤
        2 * K * t ^ m * t ^ (((m / 2 : ℕ) : ℤ) - n).natAbs := by
    rw [Real.norm_eq_abs]
    refine le_mul_pow_natAbs (by positivity) ht₀ ht₁.le ?_ ?_
    · refine (abs_sub _ _).trans ?_
      linarith [abs_sub_iterate_le_of_sftFuture_eq hφ (hr x).symm n,
        abs_sub_iterate_le_of_sftFuture_eq hφ (hr y).symm n]
    · rw [sub_sub_sub_comm]
      refine (abs_sub _ _).trans ?_
      linarith [hshift hxy n, hshift (hr' m x y hxy) n]
  rw [← (hsum x).tsum_sub (hsum y), ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded
    (((hZ.comp_injective hinj).mul_left (2 * K * t ^ m)).hasSum) hterm).trans ?_
  rw [tsum_mul_left, mul_right_comm (2 * K)]
  gcongr
  exact tsum_comp_le_tsum_of_inj hZ (fun j ↦ by positivity) hinj

end Series

variable [TopologicalSpace α] [DiscreteTopology α]

/-- For `φ` Lipschitz for `d_(t ^ 2)`, `0 ≤ t < 1`, there is a function `w`, Lipschitz for `d_t`,
whose difference at two points with the same future is the sum of the differences of `φ` along their
orbits. -/
private theorem exists_forall_sub_eq_tsum [Nonempty (sftTwoSided A)] {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t < 1) {φ : C(sftTwoSided A, ℝ)} (hφ : φ ∈ sftTwoSidedLipschitz A (t ^ 2)) :
    ∃ w ∈ sftTwoSidedLipschitz A t, ∀ x y : sftTwoSided A, sftFuture x = sftFuture y →
      HasSum (fun n ↦ φ ((sftTwoSidedShift A)^[n] x) - φ ((sftTwoSidedShift A)^[n] y))
        (w x - w y) := by
  obtain ⟨s, -, hinv, hs'⟩ := exists_continuous_rightInvOn_range_sftFuture (A := A)
  have hs (x : sftTwoSided A) : sftFuture (s (sftFuture x)) = sftFuture x :=
    hinv (Set.mem_range_self x)
  obtain ⟨K, hK⟩ := mem_sftTwoSidedLipschitz_iff.1 hφ
  have hsum {x y : sftTwoSided A} := summable_sub_iterate_of_sftFuture_eq (x := x) (y := y)
    hK (by positivity) (pow_lt_one₀ ht₀ ht₁ two_ne_zero)
  let v (x : sftTwoSided A) : ℝ := ∑' n,
    (φ ((sftTwoSidedShift A)^[n] x) - φ ((sftTwoSidedShift A)^[n] (s (sftFuture x))))
  have hv : ∀ (m : ℕ) (x y : sftTwoSided A), (∀ k : ℤ, k.natAbs < m → x.val k = y.val k) →
      |v x - v y| ≤ 2 * K * (∑' j : ℤ, t ^ j.natAbs) * t ^ m := fun m x y hxy ↦
    abs_tsum_sub_tsum_le ht₀ ht₁ hK (r := fun x ↦ s (sftFuture x)) hs
      (fun m x y hxy k hk ↦ hs' m _ _ (by omega)
        (fun i hi ↦ by simpa using hxy i (by simpa using hi)) k (by omega)) hxy
  refine ⟨⟨v, continuous_of_forall_abs_sub_le_mul_pow_natAbs ht₁ hv⟩,
    mem_sftTwoSidedLipschitz_iff.2 ⟨_, hv⟩, fun x y hxy ↦ ?_⟩
  simpa only [ContinuousMap.coe_mk, v, hxy, sub_sub_sub_cancel_right] using
    (hsum (hs x).symm).hasSum.sub (hsum (hs y).symm).hasSum

/-- **Sinai's lemma.** On a two-sided subshift of finite type over a discrete alphabet, every
function `φ` in `sftTwoSidedLipschitz A θ`, `θ < 1`, is cohomologous to a function `ψ` of the future
`(x 0, x 1, …)`: `φ x = ψ (x 0, x 1, …) + u (σ x) - u x`, with `ψ` in `sftLipschitz A √θ` and `u` in
`sftTwoSidedLipschitz A √θ`. For `0 < θ`, this says that `φ` is Lipschitz for the metric `d_θ`, and
`ψ` and `u` for `d_√θ`; for `θ ≤ 0`, `φ` itself depends only on `x 0`. -/
theorem exists_eq_sftFuture_add_coboundary (hθ₁ : θ < 1) {φ : C(sftTwoSided A, ℝ)}
    (hφ : φ ∈ sftTwoSidedLipschitz A θ) :
    ∃ ψ ∈ sftLipschitz A √θ, ∃ u ∈ sftTwoSidedLipschitz A √θ, ∀ x,
      φ x = ψ (sftFuture x) + u (sftTwoSidedShift A x) - u x := by
  rcases isEmpty_or_nonempty (sftTwoSided A) with hX | hX
  · exact ⟨0, zero_mem _, 0, zero_mem _, fun x ↦ hX.elim x⟩
  rcases le_or_gt θ 0 with hθ₀ | hθ₀
  · -- For `θ ≤ 0` the function depends only on the coordinate `0`.
    obtain ⟨ψ, hψ, h⟩ := exists_mem_sftLipschitz_forall_eq_sftFuture
      (sftTwoSidedLipschitz_mono (hθ₀.trans (Real.sqrt_nonneg θ)) hφ) fun x y hxy ↦
        apply_eq_of_mem_sftTwoSidedLipschitz_of_nonpos hφ hθ₀
          (by simpa using sftFuture_eq_iff.1 hxy 0)
    exact ⟨ψ, hψ, 0, zero_mem _, fun x ↦ by simp [h x]⟩
  set t := √θ
  have ht₀ : 0 < t := Real.sqrt_pos.2 hθ₀
  have ht₁ : t < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hθ₁)
  have hθt : θ = t ^ 2 := (Real.sq_sqrt hθ₀.le).symm
  obtain ⟨w, hw, hdiff⟩ := exists_forall_sub_eq_tsum ht₀.le ht₁ (hθt ▸ hφ)
  -- The function `φ + w ∘ σ - w` depends only on the future.
  obtain ⟨ψ, hψ, h⟩ := exists_mem_sftLipschitz_forall_eq_sftFuture
    (f := φ + w.comp ⟨sftTwoSidedShift A, continuous_sftTwoSidedShift⟩ - w)
    (sub_mem (add_mem (sftTwoSidedLipschitz_mono
      (hθt.trans_le (pow_le_of_le_one ht₀.le ht₁.le two_ne_zero)) hφ)
      (comp_sftTwoSidedShift_mem_sftTwoSidedLipschitz hw ht₀)) hw) fun x y hxy ↦ by
    have hσ : sftFuture (sftTwoSidedShift A x) = sftFuture (sftTwoSidedShift A y) := by
      rw [semiconj_sftFuture x, semiconj_sftFuture y, hxy]
    have h₁ := (hasSum_nat_add_iff' 1).2 (hdiff x y hxy)
    simp only [Finset.sum_range_one, iterate_succ_apply, iterate_zero, id_eq] at h₁
    have h₂ := h₁.unique (hdiff _ _ hσ)
    simp only [sub_apply, add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    linarith
  refine ⟨ψ, hψ, -w, neg_mem hw, fun x ↦ ?_⟩
  have := h x
  simp only [sub_apply, add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at this
  simp only [neg_apply]
  linarith

/-- On a two-sided subshift of finite type over a discrete alphabet, the Birkhoff sums of a function
in `sftTwoSidedLipschitz A θ`, `θ < 1`, are, up to a bounded error, those of a function on the
one-sided subshift in `sftLipschitz A √θ`. For `0 < θ`, these are the functions that are Lipschitz
for the metrics `d_θ` and `d_√θ`. -/
theorem exists_abs_birkhoffSum_sub_le_of_mem_sftTwoSidedLipschitz (hθ₁ : θ < 1)
    {φ : C(sftTwoSided A, ℝ)} (hφ : φ ∈ sftTwoSidedLipschitz A θ) :
    ∃ ψ ∈ sftLipschitz A √θ, ∃ C, ∀ (n : ℕ) (x : sftTwoSided A),
      |birkhoffSum (sftTwoSidedShift A) φ n x - birkhoffSum (sftShift A) ψ n (sftFuture x)| ≤
        C := by
  obtain ⟨ψ, hψ, u, hu, h⟩ := exists_eq_sftFuture_add_coboundary hθ₁ hφ
  obtain ⟨C, hC⟩ := mem_sftTwoSidedLipschitz_iff.1 hu
  refine ⟨ψ, hψ, C, fun n x ↦ ?_⟩
  have hsum : birkhoffSum (sftTwoSidedShift A) φ n x -
      birkhoffSum (sftShift A) ψ n (sftFuture x) = u ((sftTwoSidedShift A)^[n] x) - u x := by
    have hφ' : ⇑φ = ⇑ψ ∘ sftFuture + (⇑u ∘ sftTwoSidedShift A - ⇑u) :=
      funext fun x ↦ (h x).trans (add_sub_assoc _ _ _)
    rw [hφ', birkhoffSum_add_apply, birkhoffSum_comp_sub_self_apply,
      semiconj_sftFuture.birkhoffSum_comp, add_sub_cancel_left]
  rw [hsum]
  simpa using hC 0 ((sftTwoSidedShift A)^[n] x) x (by simp)

end TauCeti
