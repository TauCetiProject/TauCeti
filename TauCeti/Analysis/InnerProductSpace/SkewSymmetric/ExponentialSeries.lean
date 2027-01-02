/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.InnerProductSpace.InfiniteSum
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.Analysis.SpecificLimits.ExponentialSeries

/-!
# Exponential series of skew-symmetric sequences

Let `u v : ℕ → F` be sequences in an inner product space with `⟪u m, v (n + 1)⟫ = -⟪u (m + 1), v n⟫`
for all `m` and `n`. The orbits `u n = Tⁿ x` and `v n = Tⁿ y` of a skew-symmetric, possibly
unbounded and only partially defined operator `T` satisfy this relation, and
`∑ tⁿ / n! u (n + k)` is then the exponential series of `exp (t T) Tᵏ x`. The relation passes to
such series. If `F` is complete and the exponential series of both sequences converge absolutely,
then the inner product of their sums is `⟪u j, v k⟫`. This says nothing about the norms of the two
sums separately. If `F` is complete and the relation holds for a sequence `v` paired with itself,
the case `u = v`, then the sum `∑ tⁿ / n! v (n + k)` has the norm of `v k`.

Consequently, for such a sequence `v`, a continuous linear functional `L` with
`L (v (n + 1)) = L (v n)` vanishes on `v` as soon as `∑ rⁿ / n! ‖v n‖` converges for some `r ≠ 0`.
In a complete space, for `0 < t < |r|`, the exponential series `w k = ∑ tⁿ / n! v (n + k)`, formally
`exp (t T) v k`, converges for every `k` and defines a sequence with the same relation and the same
norms `‖w k‖ = ‖v k‖`. The construction can therefore be repeated with the same `t` any number of
times. Each step multiplies `L` by `exp t > 1`, while `‖L (w 0)‖` stays bounded by `‖L‖ ‖v 0‖`, so
`L (v 0) = 0`. The general case follows by passing to the completion.

## Main results

* `Summable.inner_tsum_pow_div_factorial_smul_comp_add`: for a pair of sequences with the relation
  above in a complete space, the exponential series preserve inner products.
* `Summable.norm_tsum_pow_div_factorial_smul_comp_add`: for a single sequence that satisfies the
  relation with itself in a complete space, the exponential series preserves norms.
* `Summable.inner_tsum_smul_comp_add_succ`: series with arbitrary coefficients in the shifted
  sequences satisfy the skew-symmetry relation again.
* `TauCeti.apply_eq_zero_of_skew_of_apply_succ_eq`: a continuous linear functional that is constant
  along a skew-symmetric sequence with convergent exponential series vanishes on it.
-/

public section

open Finset
open scoped InnerProductSpace Nat

variable {𝕜 F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {u v : ℕ → F}

/-- The terms of degree `N` in the Cauchy product of two exponential series cancel for `N ≠ 0`. -/
private theorem sum_antidiagonal_inner_pow_div_factorial_smul
    (huv : ∀ m n, ⟪u m, v (n + 1)⟫_𝕜 = -⟪u (m + 1), v n⟫_𝕜) (t : ℝ) (N : ℕ) :
    ∑ p ∈ antidiagonal N, ⟪((t ^ p.1 / p.1 ! : ℝ) : 𝕜) • u p.1,
      ((t ^ p.2 / p.2 ! : ℝ) : 𝕜) • v p.2⟫_𝕜 = if N = 0 then ⟪u 0, v 0⟫_𝕜 else 0 := by
  have hterm : ∀ p ∈ antidiagonal N, ⟪((t ^ p.1 / p.1 ! : ℝ) : 𝕜) • u p.1,
      ((t ^ p.2 / p.2 ! : ℝ) : 𝕜) • v p.2⟫_𝕜 =
      (((-1) ^ p.1 * (t ^ p.1 / p.1 !) * (t ^ p.2 / p.2 !) : ℝ) : 𝕜) * ⟪u 0, v N⟫_𝕜 := by
    intro p hp
    rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      ← Nat.zero_add p.1, TauCeti.inner_eq_neg_one_pow_mul_of_skew huv, Nat.zero_add,
      Nat.add_comm p.2, mem_antidiagonal.1 hp]
    push_cast
    ring
  rw [sum_congr rfl hterm, ← sum_mul, ← RCLike.ofReal_sum,
    TauCeti.sum_antidiagonal_neg_one_pow_mul]
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [↓reduceIte, RCLike.ofReal_one, one_mul]
  · simp only [hN, ↓reduceIte, RCLike.ofReal_zero, zero_mul]

/-- **Exponential series of skew-symmetric sequences preserve inner products.** Let `u` and `v` be
sequences in a complete inner product space with `⟪u m, v (n + 1)⟫ = -⟪u (m + 1), v n⟫` for all `m`
and `n`. If the exponential series at `t` of the sequences `u (n + j)` and `v (n + k)` converge
absolutely, then the inner product of their sums is `⟪u j, v k⟫`. -/
theorem Summable.inner_tsum_pow_div_factorial_smul_comp_add [CompleteSpace F] {t : ℝ} {j k : ℕ}
    (hu : Summable fun n ↦ t ^ n / n ! * ‖u (n + j)‖)
    (hv : Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖)
    (huv : ∀ m n, ⟪u m, v (n + 1)⟫_𝕜 = -⟪u (m + 1), v n⟫_𝕜) :
    ⟪∑' n, ((t ^ n / n ! : ℝ) : 𝕜) • u (n + j), ∑' n, ((t ^ n / n ! : ℝ) : 𝕜) • v (n + k)⟫_𝕜 =
      ⟪u j, v k⟫_𝕜 := by
  have hu' : Summable fun n ↦ ‖((t ^ n / n ! : ℝ) : 𝕜) • u (n + j)‖ :=
    summable_norm_ofReal_smul_iff.2 hu
  have hv' : Summable fun n ↦ ‖((t ^ n / n ! : ℝ) : 𝕜) • v (n + k)‖ :=
    summable_norm_ofReal_smul_iff.2 hv
  have huv' (m n : ℕ) : ⟪u (m + j), v (n + 1 + k)⟫_𝕜 = -⟪u (m + 1 + j), v (n + k)⟫_𝕜 := by
    rw [Nat.add_right_comm n, Nat.add_right_comm m, huv]
  -- In the Cauchy product only the term `⟪u j, v k⟫` of degree zero survives.
  have h := (hu'.of_norm.hasSum.mapL (innerSL 𝕜)).sum_clm_apply_antidiagonal_of_summable_norm
    hv'.of_norm.hasSum (by simpa only [innerSL_apply_norm] using hu') hv'
  simp only [innerSL_apply_apply, sum_antidiagonal_inner_pow_div_factorial_smul
    (u := fun i ↦ u (i + j)) (v := fun i ↦ v (i + k)) huv' t, Nat.zero_add] at h
  exact h.unique (hasSum_ite_eq 0 _)

/-- **Exponential series of skew-symmetric sequences preserve norms.** Let `v` be a sequence in a
complete inner product space with `⟪v m, v (n + 1)⟫ = -⟪v (m + 1), v n⟫` for all `m` and `n`. If the
exponential series at `t` of the sequence `v (n + k)` converges absolutely, then its sum has the
norm of `v k`. -/
theorem Summable.norm_tsum_pow_div_factorial_smul_comp_add [CompleteSpace F] {t : ℝ} {k : ℕ}
    (hv : Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖)
    (hskew : ∀ m n, ⟪v m, v (n + 1)⟫_𝕜 = -⟪v (m + 1), v n⟫_𝕜) :
    ‖∑' n, ((t ^ n / n ! : ℝ) : 𝕜) • v (n + k)‖ = ‖v k‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), hv.inner_tsum_pow_div_factorial_smul_comp_add hv hskew,
    ← norm_eq_sqrt_re_inner]

/-- If `⟪u m, v (n + 1)⟫ = -⟪u (m + 1), v n⟫` for all `m` and `n`, then the sequences
`m ↦ ∑ cᵢ u (i + m)` and `n ↦ ∑ dᵢ v (i + n)` satisfy the same relation wherever the four series in
it converge. -/
theorem Summable.inner_tsum_smul_comp_add_succ {L M : SummationFilter ℕ} [L.NeBot] [M.NeBot]
    {c d : ℕ → 𝕜} {m n : ℕ} (hu : Summable (fun i ↦ c i • u (i + m)) L)
    (hu' : Summable (fun i ↦ c i • u (i + (m + 1))) L)
    (hv : Summable (fun i ↦ d i • v (i + n)) M)
    (hv' : Summable (fun i ↦ d i • v (i + (n + 1))) M)
    (huv : ∀ m n, ⟪u m, v (n + 1)⟫_𝕜 = -⟪u (m + 1), v n⟫_𝕜) :
    ⟪∑'[L] i, c i • u (i + m), ∑'[M] i, d i • v (i + (n + 1))⟫_𝕜 =
      -⟪∑'[L] i, c i • u (i + (m + 1)), ∑'[M] i, d i • v (i + n)⟫_𝕜 := by
  rw [hu.inner_tsum_tsum hv', hu'.inner_tsum_tsum hv, ← tsum_neg]
  refine tsum_congr fun a ↦ ?_
  rw [← tsum_neg]
  refine tsum_congr fun b ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, ← Nat.add_assoc b,
    huv, Nat.add_assoc a]
  ring

namespace TauCeti

/-! ### Iterated exponential steps along a skew-symmetric sequence -/

variable (𝕜) in
/-- The sequence `k ↦ ∑ tⁿ / n! v (n + k)`; for an orbit `v k = Tᵏ x` it is `exp (t T) v k`. -/
private noncomputable def expStep (t : ℝ) (v : ℕ → F) (k : ℕ) : F :=
  ∑' n, ((t ^ n / n ! : ℝ) : 𝕜) • v (n + k)

variable {t : ℝ}

/-- One exponential step preserves all the norms of the sequence. -/
private theorem norm_expStep [CompleteSpace F]
    (hv : ∀ m n, ⟪v m, v (n + 1)⟫_𝕜 = -⟪v (m + 1), v n⟫_𝕜)
    (hs : ∀ k, Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖) (k : ℕ) :
    ‖expStep 𝕜 t v k‖ = ‖v k‖ :=
  (hs k).norm_tsum_pow_div_factorial_smul_comp_add hv

/-- One exponential step preserves skew-symmetry of the sequence. -/
private theorem inner_expStep_succ [CompleteSpace F]
    (hv : ∀ m n, ⟪v m, v (n + 1)⟫_𝕜 = -⟪v (m + 1), v n⟫_𝕜)
    (hs : ∀ k, Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖) (m n : ℕ) :
    ⟪expStep 𝕜 t v m, expStep 𝕜 t v (n + 1)⟫_𝕜 =
      -⟪expStep 𝕜 t v (m + 1), expStep 𝕜 t v n⟫_𝕜 :=
  have hsum (k : ℕ) : Summable fun n ↦ ((t ^ n / n ! : ℝ) : 𝕜) • v (n + k) :=
    (summable_norm_ofReal_smul_iff.2 (hs k)).of_norm
  (hsum m).inner_tsum_smul_comp_add_succ (hsum (m + 1)) (hsum n) (hsum (n + 1)) hv

/-- One exponential step multiplies a functional that is constant on the sequence by `exp t`. -/
private theorem apply_expStep [CompleteSpace F]
    (hs : ∀ k, Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖) {L : F →L[𝕜] 𝕜}
    (hL : ∀ n, L (v (n + 1)) = L (v n)) (k : ℕ) :
    L (expStep 𝕜 t v k) = (Real.exp t : 𝕜) * L (v k) := by
  have hconst (n : ℕ) : L (v (n + k)) = L (v k) := by
    induction n with
    | zero => rw [Nat.zero_add]
    | succ n ih => rw [Nat.add_right_comm, hL, ih]
  have h₁ : HasSum (fun n ↦ L (((t ^ n / n ! : ℝ) : 𝕜) • v (n + k))) (L (expStep 𝕜 t v k)) :=
    (summable_norm_ofReal_smul_iff.2 (hs k)).of_norm.hasSum.mapL L
  have hexp : HasSum (fun n : ℕ ↦ t ^ n / n !) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have h₂ : HasSum (fun n : ℕ ↦ ((t ^ n / n ! : ℝ) : 𝕜) * L (v k)) ((Real.exp t : 𝕜) * L (v k)) :=
    ((RCLike.hasSum_ofReal 𝕜).2 hexp).mul_right _
  refine h₁.unique ?_
  simpa only [_root_.map_smul, smul_eq_mul, hconst] using h₂

/-- A continuous functional that is constant along a skew-symmetric sequence in a complete space
vanishes on its first term if the exponential series of all shifts converge at some `t > 0`. -/
private theorem apply_zero_eq_zero_of_skew [CompleteSpace F] (ht : 0 < t)
    (hv : ∀ m n, ⟪v m, v (n + 1)⟫_𝕜 = -⟪v (m + 1), v n⟫_𝕜)
    (hs : ∀ k, Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖) {L : F →L[𝕜] 𝕜}
    (hL : ∀ n, L (v (n + 1)) = L (v n)) : L (v 0) = 0 := by
  -- After `j` exponential steps the functional has grown by `exp t ^ j`, the vector not at all.
  have hgrowth (j : ℕ) : ∀ u : ℕ → F, (∀ m n, ⟪u m, u (n + 1)⟫_𝕜 = -⟪u (m + 1), u n⟫_𝕜) →
      (∀ k, Summable fun n ↦ t ^ n / n ! * ‖u (n + k)‖) → (∀ n, L (u (n + 1)) = L (u n)) →
      Real.exp t ^ j * ‖L (u 0)‖ ≤ ‖L‖ * ‖u 0‖ := by
    induction j with
    | zero =>
      intro u _ _ _
      rw [pow_zero, one_mul]
      exact L.le_opNorm _
    | succ j ih =>
      intro u hu hus hLu
      have hstep := ih (expStep 𝕜 t u) (inner_expStep_succ hu hus)
        (fun k ↦ by simpa only [norm_expStep hu hus] using hus k)
        (fun n ↦ by rw [apply_expStep hus hLu, apply_expStep hus hLu, hLu])
      rwa [norm_expStep hu hus, apply_expStep hus hLu, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (Real.exp_pos t), ← mul_assoc, ← pow_succ] at hstep
  exact norm_eq_zero.1 <| eq_zero_of_forall_pow_mul_le (Real.one_lt_exp_iff.2 ht)
    (norm_nonneg _) fun j ↦ hgrowth j v hv hs hL

/-- **A functional that is constant along a skew-symmetric sequence vanishes on it.** Let `v` be a
sequence in a real or complex inner product space with `⟪v m, v (n + 1)⟫ = -⟪v (m + 1), v n⟫` for
all `m` and `n`, as for the orbit `v n = Tⁿ x` of a skew-symmetric operator `T`. If
`∑ rⁿ / n! ‖v n‖` converges for some `r ≠ 0`, then every continuous linear functional `L` with
`L (v (n + 1)) = L (v n)` for all `n` is zero on every `v n`. The space need not be complete. -/
theorem apply_eq_zero_of_skew_of_apply_succ_eq {r : ℝ} (hr : r ≠ 0)
    (hv : ∀ m n, ⟪v m, v (n + 1)⟫_𝕜 = -⟪v (m + 1), v n⟫_𝕜)
    (hs : Summable fun n ↦ r ^ n / n ! * ‖v n‖) {L : F →L[𝕜] 𝕜}
    (hL : ∀ n, L (v (n + 1)) = L (v n)) (n : ℕ) : L (v n) = 0 := by
  have hr' : 0 < |r| / 2 := half_pos (abs_pos.2 hr)
  have hlt : |(|r| / 2)| < |r| := by rwa [abs_of_pos hr', half_lt_self_iff, abs_pos]
  -- Pass to the completion, where the exponential series converge at `|r| / 2` for every shift.
  have hext (x : F) : L.extend UniformSpace.Completion.toComplL (x : UniformSpace.Completion F) =
      L x :=
    L.extend_eq (e := UniformSpace.Completion.toComplL) UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe F) x
  have hzero := apply_zero_eq_zero_of_skew (v := fun i ↦ (v i : UniformSpace.Completion F)) hr'
    (fun i j ↦ by simpa only [UniformSpace.Completion.inner_coe] using hv i j)
    (fun k ↦ by
      simpa only [UniformSpace.Completion.norm_coe] using hs.pow_div_factorial_mul_comp_add hlt k)
    (L := L.extend UniformSpace.Completion.toComplL) fun i ↦ by rw [hext, hext, hL]
  rw [hext] at hzero
  induction n with
  | zero => exact hzero
  | succ n ih => rw [hL, ih]

end TauCeti
