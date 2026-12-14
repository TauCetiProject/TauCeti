/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Contiguous
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Equation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Transformation

/-!
# Wronskians of Tricomi's function and the basis `𝐌`, `U`

With Olver's regularized Kummer function `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` and
Tricomi's function `U(a, b, z) = Complex.kummerU a b z`, this file computes, on the slit plane and
for all complex `a` and `b`, the integers included,

* the Wronskian (DLMF 13.2.34) `𝒲{𝐌(a, b, z), U(a, b, z)} = -z^{-b} e^z / Γ(a)`;
* the Wronskian (DLMF 13.2.36)
  `𝒲{z^{1-b} 𝐌(a - b + 1, 2 - b, z), U(a, b, z)} = -z^{-b} e^z / Γ(a - b + 1)`;

with `𝒲{f, g} = f g' - f' g` and Mathlib's convention `1 / Γ(-n) = 0`. The first vanishes exactly
when `a ∈ {0, -1, -2, …}`. For every other `a` the pair `𝐌(a, b, ·)`, `U(a, b, ·)` is a basis of
the solutions of Kummer's equation `z w'' + (b - z) w' - a w = 0` (DLMF 13.2.1): on a preconnected
open subset of the slit plane every holomorphic solution is `c₁ 𝐌(a, b, z) + c₂ U(a, b, z)`, for
every `b`. At `a = 0` it is not, since `𝐌(0, b, z) = 1 / Γ(b)` and `U(0, b, z) = 1` are both
constant.

## Main results

* `Complex.wronskian_regularizedHGFun_singleton_kummerU`: DLMF 13.2.34;
* `Complex.wronskian_regularizedHGFun_singleton_kummerU_ne_zero_iff`: it is nonzero exactly
  when `a` is not a nonpositive integer;
* `Complex.wronskian_cpow_mul_regularizedHGFun_singleton_kummerU`: DLMF 13.2.36;
* `IsOpen.exists_eq_mul_add_mul_kummerU_of_kummerEquation`: the pair `𝐌`, `U` spans the
  solutions for `a ∉ {0, -1, -2, …}`.

## Implementation notes

For `b ∉ ℤ`, `U` is the combination `(π / sin πb) (𝐌(a, b, z) / Γ(a - b + 1) -
z^{1-b} 𝐌(a - b + 1, 2 - b, z) / Γ(a))` of the regularized pair (DLMF 13.2.42), so 13.2.34 is a
multiple of the Wronskian 13.2.33 of the pair
(`Complex.wronskian_regularizedHGFun_singleton_cpow_mul`). Rewriting the derivatives by DLMF
13.3.15 and 13.3.22, both sides are continuous in `b`, which gives the integers. DLMF 13.2.36
then follows from 13.2.34 at `(a - b + 1, 2 - b)` by Kummer's second transformation
`U(a, b, z) = z^{1-b} U(a - b + 1, 2 - b, z)` (DLMF 13.2.40), since
`𝒲{p f, p g} = p² 𝒲{f, g}`. No integral representation is used.

The statements are adapted from `wronskian_regularizedHGFun_kummerU` and
`wronskian_shifted_regularized_kummerU` in `DLMF/Confluent/BasicProperties/Wronskians.lean` of
B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>; there both Wronskians are
computed off the integers from the unregularized `M` and extended by locally uniform limits of
the derivatives, while here 13.2.34 is derived from 13.2.33 and 13.2.36 from 13.2.34.

## References

* NIST *Digital Library of Mathematical Functions*, 13.2.33, 13.2.34 and 13.2.36,
  <https://dlmf.nist.gov/13.2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, §10.5, p. 259.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, (9.10.11), p. 265.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

/-- **The Wronskian of `𝐌` and `U`** (DLMF 13.2.34): on the slit plane, for all `a` and `b`,
`𝐌(a, b, z) U'(a, b, z) - 𝐌'(a, b, z) U(a, b, z) = -z^{-b} e^z / Γ(a)`. At
`a ∈ {0, -1, -2, …}` both sides vanish. -/
theorem wronskian_regularizedHGFun_singleton_kummerU (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedHGFun {a} {b} z * deriv (kummerU a b) z -
        deriv (regularizedHGFun {a} {b}) z * kummerU a b z =
      -(z ^ (-b) * exp z) / Gamma a := by
  have hz0 := slitPlane_ne_zero hz
  rw [deriv_kummerU a b hz, deriv_regularizedHGFun_singleton]
  -- both sides are continuous in `b`; it suffices to prove the identity off the integers
  refine congrFun (eq_of_forall_ne_intCast
    (f := fun c => regularizedHGFun {a} {c} z * (-a * kummerU (a + 1) (c + 1) z) -
      a * regularizedHGFun {a + 1} {c + 1} z * kummerU a c z)
    (g := fun c => -(z ^ (-c) * exp z) / Gamma a) ?_ ?_ fun c hc => ?_) b
  · simp only [kummerU_def]
    fun_prop
  · fun_prop (disch := exact Or.inl hz0)
  -- off the integers, `U` is a combination of the regularized pair (DLMF 13.2.42)
  set u := regularizedHGFun {a} {c}
  set v := fun t : ℂ => t ^ (1 - c) * regularizedHGFun {a - c + 1} {2 - c} t
  set K := π / sin (π * c)
  have hu : HasDerivAt u (a * regularizedHGFun {a + 1} {c + 1} z) z :=
    hasDerivAt_regularizedHGFun_singleton a c z
  have hv : HasDerivAt v (deriv v z) z :=
    ((differentiableOn_cpow_mul_regularizedHGFun_singleton a c).differentiableAt
      (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  have hU : HasDerivAt (kummerU a c)
      (K * (a * regularizedHGFun {a + 1} {c + 1} z / Gamma (a - c + 1) - deriv v z / Gamma a))
      z := by
    refine (((hu.div_const _).sub (hv.div_const _)).const_mul K).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz0] with t ht
    exact kummerU_eq_div_sin a hc ht
  have : sin (π * c) ≠ 0 :=
    sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ => hc n hn.symm)
  have hK : K * (sin (π * c) * z ^ (-c) * exp z / π) = z ^ (-c) * exp z := by
    simp only [K]
    field_simp
  have hW := wronskian_regularizedHGFun_singleton_cpow_mul a c hz
  rw [hu.deriv] at hW
  rw [← deriv_kummerU a c hz, hU.deriv, kummerU_eq_div_sin a hc hz0]
  linear_combination (-K / Gamma a) * hW - hK / Gamma a

/-- The Wronskian of `𝐌` and `U` does not vanish at a point of the slit plane exactly when `a` is
not a nonpositive integer. -/
theorem wronskian_regularizedHGFun_singleton_kummerU_ne_zero_iff {a : ℂ} (b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    regularizedHGFun {a} {b} z * deriv (kummerU a b) z -
        deriv (regularizedHGFun {a} {b}) z * kummerU a b z ≠ 0 ↔ ∀ n : ℕ, a ≠ -n := by
  rw [wronskian_regularizedHGFun_singleton_kummerU a b hz, Ne, div_eq_zero_iff, neg_eq_zero,
    mul_eq_zero]
  simp only [cpow_eq_zero_iff, slitPlane_ne_zero hz, false_and, exp_ne_zero, false_or]
  constructor
  · exact fun h n hn => h (hn ▸ Gamma_neg_nat_eq_zero n)
  · exact fun h => Gamma_ne_zero h

/-- **The Wronskian of the shifted solution and `U`** (DLMF 13.2.36): on the slit plane, for all
`a` and `b`, with `v(z) = z^{1-b} 𝐌(a - b + 1, 2 - b, z)`,
`v(z) U'(a, b, z) - v'(z) U(a, b, z) = -z^{-b} e^z / Γ(a - b + 1)`. -/
theorem wronskian_cpow_mul_regularizedHGFun_singleton_kummerU (a b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z * deriv (kummerU a b) z -
        deriv (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z *
          kummerU a b z =
      -(z ^ (-b) * exp z) / Gamma (a - b + 1) := by
  have hz0 := slitPlane_ne_zero hz
  set f := regularizedHGFun {a - b + 1} {2 - b}
  set g := kummerU (a - b + 1) (2 - b)
  set p' := deriv (fun w : ℂ => w ^ (1 - b)) z
  have hp : HasDerivAt (fun w : ℂ => w ^ (1 - b)) p' z :=
    ((hasDerivAt_id z).cpow_const (c := 1 - b) hz).differentiableAt.hasDerivAt
  have hf : HasDerivAt f (deriv f z) z :=
    (differentiable_regularizedHGFun_of_card_le (by simp) z).hasDerivAt
  have hg : HasDerivAt g (deriv g z) z := (hasDerivAt_kummerU _ _ hz).differentiableAt.hasDerivAt
  -- Kummer's second transformation `U(a, b, ·) = p · g` near `z`
  have hU : HasDerivAt (kummerU a b) (p' * g z + z ^ (1 - b) * deriv g z) z :=
    (hp.fun_mul hg).congr_of_eventuallyEq <| by
      filter_upwards [eventually_ne_nhds hz0] with t ht
      exact kummerU_eq_cpow_mul_kummerU a b ht
  -- 13.2.34 at `(a - b + 1, 2 - b)`
  have hW := wronskian_regularizedHGFun_singleton_kummerU (a - b + 1) (2 - b) hz
  have hpow : z ^ (1 - b) * z ^ (1 - b) * z ^ (-(2 - b)) = z ^ (-b) := by
    rw [← cpow_add _ _ hz0, ← cpow_add _ _ hz0]
    ring_nf
  rw [hU.deriv, (hp.fun_mul hf).deriv, kummerU_eq_cpow_mul_kummerU a b hz0]
  linear_combination z ^ (1 - b) * z ^ (1 - b) * hW - exp z / Gamma (a - b + 1) * hpow

/-- **`𝐌` and `U` span the solutions of Kummer's equation** for `a ∉ {0, -1, -2, …}` and every
`b`: on a preconnected open subset `U` of the slit plane, every holomorphic solution of
`z w'' + (b - z) w' - a w = 0` is `c₁ 𝐌(a, b, z) + c₂ U(a, b, z)` with constants `c₁`, `c₂`. -/
theorem _root_.IsOpen.exists_eq_mul_add_mul_kummerU_of_kummerEquation {a : ℂ}
    (ha : ∀ n : ℕ, a ≠ -n) {b : ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUs : U ⊆ slitPlane) {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w U)
    (hwe : ∀ z ∈ U, z * deriv^[2] w z + (b - z) * deriv w z - a * w z = 0) :
    ∃ c₁ c₂ : ℂ, ∀ z ∈ U, w z = c₁ * regularizedHGFun {a} {b} z + c₂ * kummerU a b z := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  -- Kummer's equation in the form `P w'' + Q w' + R w = 0` of the second-order linear API
  have hform {f : ℂ → ℂ} (hf : ∀ z ∈ U, z * deriv^[2] f z + (b - z) * deriv f z - a * f z = 0)
      (z : ℂ) (hz : z ∈ U ∩ univ) :
      z * deriv (deriv f) z + (b - z) * deriv f z + -a * f z = 0 := by
    have h := hf z hz.1
    rw [Function.iterate_succ_apply, Function.iterate_one] at h
    linear_combination h
  exact hU.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ (P := fun z => z)
    (Q := fun z => b - z) (R := fun _ => -a) (fun z hz => slitPlane_ne_zero (hUs hz.1))
    (differentiable_regularizedHGFun_of_card_le (by simp)).differentiableOn
    ((analyticOnNhd_kummerU a b).differentiableOn.mono hUs) hw
    (hform fun z _ => regularizedHGFun_singleton_ode a b z)
    (hform fun z hz => kummerU_kummer_equation a b (hUs hz)) (hform hwe) hz₀
    ((wronskian_regularizedHGFun_singleton_kummerU_ne_zero_iff b (hUs hz₀)).2 ha)

end Complex
