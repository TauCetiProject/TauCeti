/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Transformation
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters

/-!
# Tricomi's function at the origin

Kummer's equation `z w'' + (b - z) w' - a w = 0` has a regular singular point at `z = 0` with
exponents `0` and `1 - b`, and Tricomi's function `U(a, b, z)` is a combination of the two
Frobenius solutions there. This file computes its limiting behaviour as `z → 0`:

* for `Re b < 1`, `U(a, b, z) → Γ(1 - b) / Γ(a - b + 1)`, for every `a` and every such `b`, the
  nonpositive integers included (DLMF 13.2.20–13.2.22);
* for `1 < Re b`, `z^{b - 1} U(a, b, z) → Γ(b - 1) / Γ(a)`, so the exponent-`(1 - b)` solution
  dominates unless `a` is a nonpositive integer, where this limit is `0`; this follows from the
  first case by Kummer's second transformation `U(a, b, z) = z^{1 - b} U(a - b + 1, 2 - b, z)`.

For `b ∉ ℤ` the first limit is read off the bracket formula DLMF 13.2.42, with Euler's
reflection formula `Γ(b) Γ(1 - b) = π / sin πb`; the remainder is jointly continuous in `(z, b)`
at `(0, b)`, so it tends to `0` uniformly for `b` on compact sets of nonintegers. At an integer
`b = n ≤ 0` the bracket formula degenerates, and the limit follows from the maximum modulus
principle applied to the entire function `b ↦ U(a, b, z) - Γ(1 - b) / Γ(a - b + 1)` on the disc
`|b - n| ≤ ½`, on whose boundary the noninteger case applies uniformly. This avoids the
logarithmic series of `U` at integer `b`.

## Main results

* `Complex.tendsto_kummerU_nhdsWithin_zero`: `U(a, b, z) → Γ(1 - b) / Γ(a - b + 1)` as `z → 0`,
  for `Re b < 1`.
* `Complex.tendsto_cpow_mul_kummerU_nhdsWithin_zero`: `z^{b - 1} U(a, b, z) → Γ(b - 1) / Γ(a)`
  as `z → 0`, for `1 < Re b`.

## References

* NIST Digital Library of Mathematical Functions, §13.2(iii), <https://dlmf.nist.gov/13.2.iii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7, §10.4.
* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  §6.2.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Real Topology

namespace Complex

/-- The remainder of Tricomi's function after its constant term at the origin, written through
the bracket formula. -/
private theorem kummerU_sub_eq {a b z : ℂ} (hb : ∀ n : ℤ, b ≠ n) (hz : z ≠ 0) :
    kummerU a b z - Gamma (1 - b) * (Gamma (a - b + 1))⁻¹ =
      π / sin (π * b) *
        ((regularizedHGFun {a} {b} z - (Gamma b)⁻¹) * (Gamma (a - b + 1))⁻¹ -
          z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z * (Gamma a)⁻¹) := by
  have hΓ : Gamma b ≠ 0 :=
    Gamma_ne_zero fun m h => hb (-m) (by rw [h, Int.cast_neg, Int.cast_natCast])
  have hrefl : Gamma (1 - b) = π / sin (π * b) * (Gamma b)⁻¹ := by
    rw [← Gamma_mul_Gamma_one_sub b]
    field_simp
  rw [kummerU_eq_div_sin a hb hz, hrefl]
  simp only [div_eq_mul_inv]
  ring

/-- The right-hand side of `kummerU_sub_eq`, as a function of `(z, b)`. -/
private def kummerURem (a : ℂ) (q : ℂ × ℂ) : ℂ :=
  π / sin (π * q.2) *
    ((regularizedHGFun {a} {q.2} q.1 - (Gamma q.2)⁻¹) * (Gamma (a - q.2 + 1))⁻¹ -
      q.1 ^ (1 - q.2) * regularizedHGFun {a - q.2 + 1} {2 - q.2} q.1 * (Gamma a)⁻¹)

/-- At a noninteger `b` with `Re b < 1`, the remainder tends to `0` jointly in `(z, b)`. -/
private theorem tendsto_kummerURem (a : ℂ) {b : ℂ} (hb : ∀ n : ℤ, b ≠ n) (hre : b.re < 1) :
    Tendsto (kummerURem a) (𝓝 (0, b)) (𝓝 0) := by
  have hs : sin (π * b) ≠ 0 :=
    sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ => hb n hn.symm)
  have hre' : 0 < (1 - b).re := by simp only [sub_re, one_re]; linarith
  have hpow : ContinuousAt (fun q : ℂ × ℂ => q.1 ^ (1 - q.2)) (0, b) :=
    (continuousAt_cpow_zero_of_re_pos hre').comp_of_eq
      (f := fun q : ℂ × ℂ => (q.1, 1 - q.2)) (x := (0, b)) (by fun_prop) rfl
  have hG : Continuous fun s : ℂ => (Gamma s)⁻¹ := differentiable_one_div_Gamma.continuous
  have hM : Continuous fun q : ℂ × ℂ => regularizedHGFun {a} {q.2} q.1 := by fun_prop
  have hM' : Continuous fun q : ℂ × ℂ =>
      regularizedHGFun {a - q.2 + 1} {2 - q.2} q.1 := by fun_prop
  have hc : ContinuousAt (kummerURem a) (0, b) := by
    refine ((continuousAt_const.div (g := fun q : ℂ × ℂ => sin (π * q.2)) (by fun_prop) hs).mul
      (((hM.continuousAt.sub (hG.comp continuous_snd).continuousAt).mul
        (hG.comp (f := fun q : ℂ × ℂ => a - q.2 + 1) (by fun_prop)).continuousAt).sub
        ((hpow.mul hM'.continuousAt).mul continuousAt_const)))
  have hpow0 : (0 : ℂ) ^ (1 - b) = 0 :=
    zero_cpow fun h => by rw [h, zero_re] at hre'; exact hre'.false
  have h0 : kummerURem a (0, b) = 0 := by
    rw [kummerURem, regularizedHGFun_zero, regularizedHGFunCoeff_singleton_zero, sub_self, hpow0]
    ring
  simpa only [h0] using hc.tendsto

/-- The remainder tends to `0` as `z → 0`, uniformly for `b` in a compact set of nonintegers
with `Re b < 1`. -/
private theorem eventually_forall_norm_kummerURem_lt (a : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hKZ : ∀ b ∈ K, ∀ n : ℤ, b ≠ n) (hKre : ∀ b ∈ K, b.re < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 0, ∀ b ∈ K, ‖kummerURem a (z, b)‖ < ε :=
  hK.eventually_forall_of_forall_eventually fun b hb =>
    ((tendsto_kummerURem a (hKZ b hb) (hKre b hb)).eventually (ball_mem_nhds 0 hε)).mono
      fun q hq => by simpa only [mem_ball, dist_zero_right] using hq

/-- The limit at the origin for noninteger `b` with `Re b < 1`. -/
private theorem tendsto_kummerU_nhdsWithin_zero_of_ne_intCast (a : ℂ) {b : ℂ}
    (hbZ : ∀ n : ℤ, b ≠ n) (hb : b.re < 1) :
    Tendsto (kummerU a b) (𝓝[≠] 0)
      (𝓝 (Gamma (1 - b) * (Gamma (a - b + 1))⁻¹)) := by
  have hR : Tendsto (fun z => kummerURem a (z, b)) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_kummerURem a hbZ hb).comp
      ((Continuous.prodMk_left b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hR' := hR.const_add (Gamma (1 - b) * (Gamma (a - b + 1))⁻¹)
  rw [add_zero] at hR'
  refine hR'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [kummerURem, ← kummerU_sub_eq hbZ hz]
  ring

/-- A point of the closed disc of radius `r` about an integer `n` has real part at most `n + r`. -/
private theorem re_le_of_mem_closedBall_intCast {n : ℤ} {r : ℝ} {b : ℂ}
    (hb : b ∈ closedBall (n : ℂ) r) : b.re ≤ n + r := by
  simpa only [intCast_re] using (re_mem_Icc_of_norm_sub_le b (mem_closedBall_iff_norm.mp hb)).2

/-- For `n ≤ 0` and `z ≠ 0`, the function `b ↦ U(a, b, z) - Γ(1 - b) / Γ(a - b + 1)` is
holomorphic on the closed disc `|b - n| ≤ ½`, which lies in `Re b ≤ ½`. -/
private theorem diffContOnCl_kummerU_sub (a z : ℂ) {n : ℤ} (hn : (n : ℝ) ≤ 0) :
    DiffContOnCl ℂ (fun b => kummerU a b z - Gamma (1 - b) * (Gamma (a - b + 1))⁻¹)
      (ball (n : ℂ) (1 / 2)) := by
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball _ (by norm_num)]
  intro b hb
  refine DifferentiableAt.differentiableWithinAt ?_
  have hre : b.re ≤ 1 / 2 := by linarith [re_le_of_mem_closedBall_intCast hb]
  have h1 : DifferentiableAt ℂ (fun b => kummerU a b z) b :=
    (differentiable_kummerU_left z).comp ((differentiable_const a).prodMk differentiable_id) b
  have h2 : DifferentiableAt ℂ (fun b => Gamma (1 - b)) b := by
    refine (differentiableAt_Gamma _ fun m hm => ?_).comp b (by fun_prop)
    have h := congrArg re hm
    simp only [sub_re, one_re, neg_re, natCast_re] at h
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h3 : DifferentiableAt ℂ (fun b => (Gamma (a - b + 1))⁻¹) b :=
    differentiable_one_div_Gamma.comp (f := fun b => a - b + 1) (by fun_prop) b
  exact h1.sub (h2.mul h3)

/-- The limit at the origin for integer `b = n ≤ 0`, by the maximum modulus principle on the
disc `|b - n| ≤ ½`, whose boundary consists of nonintegers with `Re b < 1`. -/
private theorem tendsto_kummerU_intCast_nhdsWithin_zero (a : ℂ) {n : ℤ} (hn : (n : ℝ) ≤ 0) :
    Tendsto (kummerU a n) (𝓝[≠] 0)
      (𝓝 (Gamma (1 - n) * (Gamma (a - n + 1))⁻¹)) := by
  have hS : ∀ b ∈ sphere (n : ℂ) (1 / 2), ∀ m : ℤ, b ≠ m := by
    intro b hb
    refine TauCeti.ne_intCast_of_mem_ball (n := n) ?_ ?_
    · rw [mem_sphere] at hb
      rw [mem_ball, hb]
      norm_num
    · rintro rfl
      norm_num at hb
  have hSre : ∀ b ∈ sphere (n : ℂ) (1 / 2), b.re < 1 := fun b hb => by
    linarith [re_le_of_mem_closedBall_intCast (sphere_subset_closedBall hb)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := eventually_forall_norm_kummerURem_lt a (isCompact_sphere (n : ℂ) (1 / 2)) hS hSre
    (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with z hz hzS
  have hmax := norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (diffContOnCl_kummerU_sub a z hn) (C := ε / 2)
    (fun b hb => by
      rw [frontier_ball _ (by norm_num)] at hb
      rw [kummerU_sub_eq (hS b hb) (hzS)]
      exact (hz b hb).le)
    (subset_closure (mem_ball_self (by norm_num)))
  rw [dist_eq_norm]
  linarith

/-- **The limit of Tricomi's function at the origin** (DLMF 13.2.20–13.2.22): for every `a` and
every `b` with `Re b < 1`, `U(a, b, z) → Γ(1 - b) / Γ(a - b + 1)` as `z → 0`.
At `b = 0` the limit is `1 / Γ(a + 1)`. -/
theorem tendsto_kummerU_nhdsWithin_zero (a : ℂ) {b : ℂ} (hb : b.re < 1) :
    Tendsto (kummerU a b) (𝓝[≠] 0)
      (𝓝 (Gamma (1 - b) * (Gamma (a - b + 1))⁻¹)) := by
  by_cases hbZ : ∀ n : ℤ, b ≠ n
  · exact tendsto_kummerU_nhdsWithin_zero_of_ne_intCast a hbZ hb
  push Not at hbZ
  obtain ⟨n, rfl⟩ := hbZ
  have h : n < 1 := by exact_mod_cast (by rwa [intCast_re] at hb : (n : ℝ) < 1)
  exact tendsto_kummerU_intCast_nhdsWithin_zero a (by exact_mod_cast (by omega : n ≤ 0))

/-- **The leading term of Tricomi's function at the origin** for `1 < Re b` (DLMF §13.2(iii)):
`z^{b - 1} U(a, b, z) → Γ(b - 1) / Γ(a)` as `z → 0`, for every `a`. For `a` not a nonpositive
integer this says `U(a, b, z) ∼ Γ(b - 1) / Γ(a) · z^{1 - b}`; for `a = 0, -1, -2, …` the limit is
`0`, since `U(a, b, ·)` is then a polynomial. -/
theorem tendsto_cpow_mul_kummerU_nhdsWithin_zero (a : ℂ) {b : ℂ} (hb : 1 < b.re) :
    Tendsto (fun z => z ^ (b - 1) * kummerU a b z) (𝓝[≠] 0)
      (𝓝 (Gamma (b - 1) * (Gamma a)⁻¹)) := by
  have h := tendsto_kummerU_nhdsWithin_zero (a - b + 1) (b := 2 - b)
    (by simp only [sub_re, re_ofNat]; linarith)
  rw [show 1 - (2 - b) = b - 1 by ring, show a - b + 1 - (2 - b) + 1 = a by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz
  rw [kummerU_eq_cpow_mul_kummerU a b hz0, ← mul_assoc, ← cpow_add _ _ hz0,
    show b - 1 + (1 - b) = 0 by ring, cpow_zero, one_mul]

end Complex
