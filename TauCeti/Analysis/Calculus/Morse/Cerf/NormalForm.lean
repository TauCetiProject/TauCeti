/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.BirthDeath
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.Morse.Cerf.CriticalValue

/-!
# Cerf's normal form of a birth

Let `g s : ℝ → ℝ` be a one-parameter family of functions of one variable with a birth–death point
at `(t, x)`: `(g t)'(x) = (g t)''(x) = 0`, `(g t)'''(x) > 0` and `∂ₛ (g s)'(x) < 0` at `s = t`.
This is the reduced family of a birth–death point after the splitting lemma
(`TauCeti.exists_normalized_splitting_chart_of_ker_eq_span_singleton`). Cerf's normal form says that
near `(t, x)` the family is the birth–death model `y ↦ y³ / 3 - σ y`
(`TauCeti.birthDeathPotential`) after a change of the parameter, a change of the variable depending
on the parameter, and the addition of a constant:

`g s (φ s y) = y³ / 3 - σ(s) y + c(s)`,

with `σ(t) = 0`, `σ'(t) > 0`, `φ t 0 = x` and `∂_y φ (t, 0) > 0`
(`TauCeti.exists_contDiffAt_apply_eq_birthDeathPotential_add`). The parameter `σ` and the constant
`c` are those of `TauCeti.exists_contDiff_birthDeathPotential_add_eq`, which match the critical
values of `g s` with those of the model; this file constructs the change of the variable `φ`.

## The model theorem

`TauCeti.exists_contDiffAt_apply_eq_birthDeathPotential` is the case of a family `H τ` whose
critical points include the critical points `±√τ` of the model for `τ > 0`, with the same critical
values. Then `D = H - (b³ / 3 - τ b)` and its derivative in `b` vanish on the parabola `τ = b²`, and
two Hadamard divisions, after the substitution `τ = b² - v`, give `D = (b² - τ)² P(τ, b)`. Look for
the change of variable as `b = y + e z` with `e = y² - τ`, so that it fixes the critical points of
the model. Then `b² - τ = e (1 + 2 y z + e z²)` and the difference of the values of the model at `b`
and `y` is `e² z (1 + y z + e z² / 3)`, so

`H τ b - (y³ / 3 - τ y) = e² (z (1 + y z + e z² / 3) + (1 + 2 y z + e z²)² P(τ, b))`.

At `(τ, y) = (0, 0)` the second factor is `z + P(0, 0)`, so the implicit function theorem solves its
vanishing for `z = ζ(τ, y)`, and `φ τ y = y + (y² - τ) ζ(τ, y)`.

## The normal form of a family

Reparametrize the family by a local inverse `ς` of `σ`, and replace the variable by
`χ(w) = r(w) β(r(w))`, where `r(w)² = ς(w²)` and `r ↦ r β(r)` is the curve of critical points of
`g (r²)` (`TauCeti.exists_contDiffAt_eventually_deriv_sq_mul_eq_zero`). For small `w > 0` the points
`χ(±w)` are the two critical points of `g (ς (w²))`, and their critical values are those of the
model at `σ (ς (w²)) = w²`, shifted by `c (ς (w²))`. So `H τ b = g (ς τ) (χ b) - c (ς τ)` satisfies
the hypotheses of the model theorem, and `φ s y = χ (φ₀ (σ s) y)` for the change of variable `φ₀`
of `H`.

## Main results

* `TauCeti.exists_contDiffAt_apply_eq_birthDeathPotential`: a family having the critical points and
  critical values of the birth–death model on the parabola `τ = w²` is the model after a change of
  the variable.
* `TauCeti.exists_contDiffAt_apply_eq_birthDeathPotential_add`: Cerf's normal form of a family of
  functions of one variable near a birth.
* `TauCeti.exists_contDiffAt_apply_eq_birthDeathPotential_add_of_mul_ne_zero`: the same near a
  birth or a death, with the signs of the third derivative and of the parameter derivative
  arbitrary.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
-/

public section

open Filter Function Set
open scoped Topology

namespace TauCeti

/-! ### Division by `b² - τ` -/

/-- **A first-order contact along the parabola.** Let `F` be a `C^{m + 2}` function of `(τ, b)`
that agrees with the birth–death potential `b³ / 3 - τ b` on the parabola `τ = b²` of its critical
points, and for which these points are critical as well, both for `b ≠ 0` near `0`. Then `F` is the
potential plus `(b² - τ)² P(τ, b)` for `b` near `0`, with `P` of class `C^m`. -/
private theorem exists_contDiff_eq_birthDeathPotential_add_sq_mul {m : ℕ} {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ (m + 2 : ℕ) F)
    (hcrit : ∀ᶠ w in 𝓝[≠] 0, deriv (fun b ↦ F (w ^ 2, b)) w = 0)
    (hval : ∀ᶠ w in 𝓝[≠] 0, F (w ^ 2, w) = birthDeathPotential (w ^ 2) w) :
    ∃ P : ℝ × ℝ → ℝ, ContDiff ℝ m P ∧ ∀ᶠ b in 𝓝 0, ∀ τ,
      F (τ, b) = birthDeathPotential τ b + (b ^ 2 - τ) ^ 2 * P (τ, b) := by
  set D : ℝ × ℝ → ℝ := fun p ↦ F p - birthDeathPotential p.1 p.2
  have hD : ContDiff ℝ (m + 2 : ℕ) D := hF.sub contDiff_birthDeathPotential_uncurry
  -- `D` vanishes on the parabola, so it is `(b² - τ) Q(τ, b)`.
  have hD0 : ∀ᶠ w in 𝓝 0, D (w ^ 2, w) = 0 :=
    ((hD.continuous.comp (by fun_prop : Continuous fun w : ℝ ↦ (w ^ 2, w))).continuousAt
      |>.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).1
        (hval.mono fun w hw ↦ by simp [D, hw])
  obtain ⟨Q, hQ, hDQ⟩ := hD.exists_contDiff_eq_sq_sub_smul (m := m + 1) hD0
  simp only [smul_eq_mul] at hDQ
  -- Since `F` is also critical on the parabola, `2 b Q(b², b) = ∂_b D (b², b) = 0` there.
  have hQ0 : ∀ᶠ w in 𝓝[≠] 0, Q (w ^ 2, w) = 0 := by
    have hQd : Differentiable ℝ Q := hQ.differentiable (by simp)
    filter_upwards [hcrit, nhdsWithin_le_nhds (eventually_eventually_nhds.2 hDQ),
      self_mem_nhdsWithin] with w hw hwQ hw0
    have heq : (fun b ↦ D (w ^ 2, b)) =ᶠ[𝓝 w] fun b ↦ (b ^ 2 - w ^ 2) * Q (w ^ 2, b) :=
      hwQ.mono fun b hb ↦ hb (w ^ 2)
    have hd : HasDerivAt (fun b ↦ (b ^ 2 - w ^ 2) * Q (w ^ 2, b))
        ((2 * w - 0) * Q (w ^ 2, w) + (w ^ 2 - w ^ 2) * deriv (fun b ↦ Q (w ^ 2, b)) w) w :=
      (((hasDerivAt_pow 2 w).sub_const _).congr_deriv (by ring)).mul
        (by fun_prop : Differentiable ℝ fun b ↦ Q (w ^ 2, b)).differentiableAt.hasDerivAt
    have hDd : deriv (fun b ↦ D (w ^ 2, b)) w = 0 := by
      have hFd' : Differentiable ℝ F := hF.differentiable (by simp)
      have hFd : DifferentiableAt ℝ (fun b ↦ F (w ^ 2, b)) w := by fun_prop
      simp only [D]
      rw [deriv_fun_sub hFd (differentiable_birthDeathPotential _ _), hw,
        deriv_birthDeathPotential]
      ring
    rw [heq.deriv_eq, hd.deriv] at hDd
    have hw0' : (2 : ℝ) * w ≠ 0 := mul_ne_zero two_ne_zero hw0
    simpa [hw0'] using hDd
  obtain ⟨P, hP, hQP⟩ := hQ.exists_contDiff_eq_sq_sub_smul
    (((hQ.continuous.comp (by fun_prop : Continuous fun w : ℝ ↦ (w ^ 2, w))).continuousAt
      |>.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).1 hQ0)
  simp only [smul_eq_mul] at hQP
  refine ⟨P, hP, ?_⟩
  filter_upwards [hDQ, hQP] with b hb hb' τ
  have h := hb τ
  rw [hb' τ] at h
  simp only [D] at h
  linear_combination h

/-! ### The change of variable -/

/-- **The equation of the change of variable.** For a `C^{n + 1}` function `P`, the equation

`z (1 + y z + e z² / 3) + (1 + 2 y z + e z²)² P(τ, y + e z) = 0`,  `e = y² - τ`,

has a solution `z = ζ(τ, y)` of class `C^{n + 1}` near the origin, by the implicit function
theorem: at `(τ, y) = (0, 0)` the left-hand side is `z + P(0, 0)`. -/
private theorem exists_contDiffAt_eventually_mul_add_sq_mul_eq_zero {n : ℕ} {P : ℝ × ℝ → ℝ}
    (hP : ContDiff ℝ (n + 1 : ℕ) P) :
    ∃ ζ : ℝ × ℝ → ℝ, ContDiffAt ℝ (n + 1 : ℕ) ζ (0, 0) ∧ ∀ᶠ p in 𝓝 (0, 0),
      ζ p * (1 + p.2 * ζ p + (p.2 ^ 2 - p.1) * ζ p ^ 2 / 3) +
        (1 + 2 * p.2 * ζ p + (p.2 ^ 2 - p.1) * ζ p ^ 2) ^ 2 *
          P (p.1, p.2 + (p.2 ^ 2 - p.1) * ζ p) = 0 := by
  set Φ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    q.2 * (1 + q.1.2 * q.2 + (q.1.2 ^ 2 - q.1.1) * q.2 ^ 2 / 3) +
      (1 + 2 * q.1.2 * q.2 + (q.1.2 ^ 2 - q.1.1) * q.2 ^ 2) ^ 2 *
        P (q.1.1, q.1.2 + (q.1.2 ^ 2 - q.1.1) * q.2)
  have hΦ : ContDiff ℝ (n + 1 : ℕ) Φ := by fun_prop
  set z₀ := -P (0, 0)
  have hΦ0 : Φ ((0, 0), z₀) = 0 := by simp [Φ, z₀]
  have hΦd : HasDerivAt (fun z ↦ Φ ((0, 0), z)) 1 z₀ := by
    have h : (fun z ↦ Φ ((0, 0), z)) = fun z ↦ z + P (0, 0) := by
      funext z
      simp [Φ]
    rw [h]
    simpa using (hasDerivAt_id z₀).add_const (P (0, 0))
  have hfd : (fderiv ℝ Φ ((0, 0), z₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) 1 = 1 :=
    ((hΦ.differentiable (by simp) _).hasFDerivAt.comp z₀
      (hasFDerivAt_prodMk_right ((0 : ℝ), (0 : ℝ)) z₀)).hasDerivAt.unique hΦd
  have hinv : (fderiv ℝ Φ ((0, 0), z₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ one_ne_zero),
      ContinuousLinearMap.ext_ring (by simp [hfd])⟩
  have hcd : ContDiffAt ℝ (n + 1 : ℕ) Φ ((0, 0), z₀) := hΦ.contDiffAt
  refine ⟨hcd.implicitFunction (by simp) hinv, hcd.contDiffAt_implicitFunction _ _, ?_⟩
  filter_upwards [hcd.eventually_apply_implicitFunction (by simp) hinv] with p hp
  rw [hΦ0] at hp
  exact hp

/-- **Cerf's normal form from the critical parabola.** Let `H τ` be a family of functions of one
variable, jointly `C^{n + 3}` near the origin, such that for `w ≠ 0` near `0` the point `w` is a
critical point of `H (w²)` at which `H (w²)` takes the value `-2 w³ / 3` of the birth–death
potential `y ↦ y³ / 3 - τ y` at `τ = w²`, `y = w`. Then near the origin `H` is the birth–death
potential after a change of the variable: there is `φ`, jointly `C^{n + 1}` near the origin, with
`φ 0 0 = 0` and `∂_y φ (0, 0) = 1`, such that `H τ (φ τ y) = y³ / 3 - τ y`.

The hypotheses only ask the critical points `±√τ` of the model at `τ > 0` to be critical points of
`H τ` with the same critical values; nothing is assumed for `τ < 0`, where the model has no critical
point. -/
theorem exists_contDiffAt_apply_eq_birthDeathPotential {n : ℕ} {H : ℝ → ℝ → ℝ}
    (hH : ContDiffAt ℝ (n + 3 : ℕ) (uncurry H) (0, 0))
    (hcrit : ∀ᶠ w in 𝓝[≠] 0, deriv (H (w ^ 2)) w = 0)
    (hval : ∀ᶠ w in 𝓝[≠] 0, H (w ^ 2) w = birthDeathPotential (w ^ 2) w) :
    ∃ φ : ℝ → ℝ → ℝ, ContDiffAt ℝ (n + 1 : ℕ) (uncurry φ) (0, 0) ∧ φ 0 0 = 0 ∧
      HasDerivAt (φ 0) 1 0 ∧
      ∀ᶠ p in 𝓝 (0, 0), H p.1 (φ p.1 p.2) = birthDeathPotential p.1 p.2 := by
  -- Replace `H` by a globally smooth function `F` agreeing with it near the origin.
  obtain ⟨F, hF, -, hFH⟩ := hH.exists_contDiff_eventuallyEq_of_finiteDimensional _
  have hpar : Tendsto (fun w : ℝ ↦ (w ^ 2, w)) (𝓝[≠] 0) (𝓝 (0, 0)) := by
    have h : Tendsto (fun w : ℝ ↦ (w ^ 2, w)) (𝓝 0) (𝓝 (0 ^ 2, 0)) :=
      ((continuous_pow 2).prodMk continuous_id).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  have hloc := hpar.eventually hFH.eventuallyEq_nhds
  have hcritF : ∀ᶠ w in 𝓝[≠] 0, deriv (fun b ↦ F (w ^ 2, b)) w = 0 := by
    filter_upwards [hcrit, hloc] with w hw hwF
    rw [← hw]
    exact (hwF.comp_tendsto ((by fun_prop : Continuous fun b : ℝ ↦ (w ^ 2, b)).tendsto w)).deriv_eq
  have hvalF : ∀ᶠ w in 𝓝[≠] 0, F (w ^ 2, w) = birthDeathPotential (w ^ 2) w := by
    filter_upwards [hval, hloc] with w hw hwF
    rw [← hw]
    exact hwF.eq_of_nhds
  obtain ⟨P, hP, hFP⟩ := exists_contDiff_eq_birthDeathPotential_add_sq_mul (m := n + 1) hF hcritF
    hvalF
  -- With `e = y² - τ` and `b = y + e z`, `F (τ, b) - (y³ / 3 - τ y)` is `e²` times the
  -- left-hand side of the equation solved by `ζ`.
  obtain ⟨ζ, hζ, hζeq⟩ := exists_contDiffAt_eventually_mul_add_sq_mul_eq_zero hP
  have hζd : DifferentiableAt ℝ ζ (0, 0) := hζ.differentiableAt (by simp)
  -- The change of variable `y ↦ y + (y² - τ) ζ (τ, y)` fixes the critical points `±√τ`.
  set f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + (p.2 ^ 2 - p.1) * ζ p)
  have hf : Tendsto f (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h : ContinuousAt f (0, 0) := by fun_prop
    simpa [f] using h.tendsto
  refine ⟨fun τ y ↦ y + (y ^ 2 - τ) * ζ (τ, y), ?_, by simp, ?_, ?_⟩
  · exact contDiffAt_snd.add (((contDiffAt_snd.pow 2).sub contDiffAt_fst).mul hζ)
  · have hz : DifferentiableAt ℝ (fun y : ℝ ↦ ζ (0, y)) 0 :=
      hζd.comp (0 : ℝ) (by fun_prop : DifferentiableAt ℝ (fun y : ℝ ↦ ((0 : ℝ), y)) 0)
    exact ((hasDerivAt_id' (0 : ℝ)).add (((hasDerivAt_pow 2 (0 : ℝ)).sub_const (0 : ℝ)).mul
      hz.hasDerivAt)).congr_deriv (by simp)
  · filter_upwards [hζeq, hf.eventually hFH,
      (continuous_snd.tendsto (0, 0)).comp hf |>.eventually hFP] with p hp hpH hpP
    obtain ⟨τ, y⟩ := p
    simp only [f, comp_apply, uncurry_apply_pair] at hpH hpP
    dsimp only at hp ⊢
    rw [← hpH, hpP τ]
    simp only [birthDeathPotential_apply]
    linear_combination (y ^ 2 - τ) ^ 2 * hp

/-! ### The normal form at a birth -/

/-- **Inverting the parameter change.** If `σ` is `C^{k + 2}` with `σ 0 = 0` and `σ'(0) > 0`, it
has a local inverse `ς` near `0`, of class `C^{k + 2}` at `0`, and `ς (w²) = (w ρ(w))²` near `0`
for an even function `ρ` of class `C^{k + 1}` at `0` with `ρ(0) > 0`: write `σ(s) = s λ(s)` with
`λ(0) > 0`, so that `ς(τ) = τ / λ(ς(τ))`, and take `ρ(w) = λ(ς(w²))^{-1/2}`. -/
private theorem exists_contDiffAt_eventually_comp_sq_eq_mul_sq {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k + 2 : ℕ) σ) (hσ0 : σ 0 = 0) (hσd : 0 < deriv σ 0) :
    ∃ ς ρ : ℝ → ℝ, ContDiffAt ℝ (k + 2 : ℕ) ς 0 ∧ ContDiffAt ℝ (k + 1 : ℕ) ρ 0 ∧
      0 < ρ 0 ∧ (∀ w, ρ (-w) = ρ w) ∧ (∀ᶠ τ in 𝓝 0, σ (ς τ) = τ) ∧
      (∀ᶠ s in 𝓝 0, ς (σ s) = s) ∧ ∀ᶠ w in 𝓝 0, 0 < ρ w ∧ ς (w ^ 2) = (w * ρ w) ^ 2 := by
  -- `σ(s) = s λ(s)` by Hadamard division, with `λ(0) = σ'(0)`.
  obtain ⟨L, hL, hLeq⟩ := ContDiff.exists_contDiff_sub_eq_smul (P := ℝ) (k := (k + 1 : ℕ))
    (Φ := fun q : ℝ × ℝ ↦ σ q.2) (by exact_mod_cast hσ.comp contDiff_snd)
  set l : ℝ → ℝ := fun s ↦ L (0, s)
  have hσl : ∀ s, σ s = s * l s := fun s ↦ by simpa [hσ0] using hLeq 0 s
  have hl : ContDiff ℝ (k + 1 : ℕ) l := hL.comp (by fun_prop)
  have hl0 : l 0 = deriv σ 0 := by
    have hd : HasDerivAt (fun s ↦ s * l s) (1 * l 0 + 0 * deriv l 0) 0 :=
      (hasDerivAt_id' 0).mul ((hl.differentiable (by simp)) 0).hasDerivAt
    rw [show σ = fun s ↦ s * l s from funext hσl, hd.deriv]
    ring
  -- The local inverse of `σ`.
  have hstrict : HasStrictDerivAt σ (deriv σ 0) 0 :=
    hσ.contDiffAt.hasStrictDerivAt_deriv (by simp)
  set e := (hstrict.hasStrictFDerivAt_equiv hσd.ne').toOpenPartialHomeomorph σ
  have he : (e : ℝ → ℝ) = σ := HasStrictFDerivAt.toOpenPartialHomeomorph_coe _
  have h0 : (0 : ℝ) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have he0 : e 0 = 0 := by rw [he, hσ0]
  have hsymm0 : e.symm 0 = 0 := by simpa [he0] using e.left_inv h0
  have hς : ContDiffAt ℝ (k + 2 : ℕ) e.symm 0 := by
    have ha : (0 : ℝ) ∈ e.target := he0 ▸ e.map_source h0
    refine e.contDiffAt_symm_deriv hσd.ne' ha ?_ ?_ <;> rw [hsymm0, he]
    exacts [hstrict.hasDerivAt, hσ.contDiffAt]
  have hσς : ∀ᶠ τ in 𝓝 0, σ (e.symm τ) = τ := by
    simpa [he0, he] using e.eventually_right_inverse' h0
  -- The function `ρ(w) = λ(ς(w²))^{-1/2}`.
  have hς' : ContDiffAt ℝ (k + 1 : ℕ) e.symm ((0 : ℝ) ^ 2) := by
    rw [zero_pow two_ne_zero]
    exact hς.of_le (by norm_cast; omega)
  have hlς : ContDiffAt ℝ (k + 1 : ℕ) (fun w ↦ l (e.symm (w ^ 2))) 0 :=
    hl.contDiffAt.comp 0 (ContDiffAt.comp (f := fun w : ℝ ↦ w ^ 2) 0 hς' (by fun_prop))
  have hlς0 : 0 < l (e.symm (0 ^ 2)) := by simpa [hsymm0, hl0] using hσd
  refine ⟨e.symm, fun w ↦ (√(l (e.symm (w ^ 2))))⁻¹, hς,
    (hlς.sqrt hlς0.ne').inv (Real.sqrt_pos.2 hlς0).ne', by simpa [hsymm0, hl0] using hσd,
    fun w ↦ by simp, hσς, by simpa [he] using e.eventually_left_inverse h0, ?_⟩
  have hsq : Tendsto (fun w : ℝ ↦ w ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  filter_upwards [hlς.continuousAt.eventually (Ioi_mem_nhds hlς0), hsq.eventually hσς] with w hw
    hσw
  have hw' : 0 < l (e.symm (w ^ 2)) := hw
  refine ⟨inv_pos.2 (Real.sqrt_pos.2 hw'), ?_⟩
  rw [mul_pow, inv_pow, Real.sq_sqrt hw'.le, eq_mul_inv_iff_mul_eq₀ hw'.ne', ← hσl, hσw]

/-- Of two points `a < b` of `{p, q}`, with `p < q`, `a` is `p` and `b` is `q`. -/
private theorem eq_and_eq_of_mem_pair {p q a b : ℝ} (hpq : p < q) (ha : a ∈ ({p, q} : Set ℝ))
    (hb : b ∈ ({p, q} : Set ℝ)) (hab : a < b) : a = p ∧ b = q := by
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd hab (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (hab.trans hpq) (lt_irrefl _)
  · exact absurd hab (lt_irrefl _)

variable {g : ℝ → ℝ → ℝ}

/-- **The critical values along the parabola.** Let `σ`, `c` match the critical values of `g` near
a birth at the origin (`TauCeti.exists_contDiff_birthDeathPotential_add_eq`), and let `r β(r)` be a
critical point of `g (r²)` for small `r`, with `β(0) > 0`. If `ς (w²) = r(w)²` and
`σ (ς (w²)) = w²` near `0`, for an odd `r` tending to `0` that is positive for `w > 0`, then for
small `w > 0` the points `±r(w) β(±r(w))` are the two critical points of `g (ς (w²))` near `0`, with
the critical values of the model `y ↦ y³ / 3 - w² y` at `±w`, shifted by `c (ς (w²))`. Hence for
small `w ≠ 0` the value of `g (ς (w²)) - c (ς (w²))` at `r(w) β(r(w))` is that of the model at
`w`. -/
private theorem eventually_sub_eq_birthDeathPotential {σ c ς r β : ℝ → ℝ}
    (hev : ∀ᶠ R in 𝓝[>] 0, ∀ᶠ s in 𝓝[>] 0, ∃ p q, p < q ∧
      {y ∈ Ioo (0 - R) (0 + R) | deriv (g s) y = 0} = {p, q} ∧
      g s p = birthDeathPotential (σ s) (-√(σ s)) + c s ∧
      g s q = birthDeathPotential (σ s) √(σ s) + c s)
    (hβ : ContinuousAt β 0) (hβ0 : 0 < β 0)
    (hcurve : ∀ᶠ r in 𝓝 0, deriv (g (r ^ 2)) (r * β r) = 0) (hr : Tendsto r (𝓝 0) (𝓝 0))
    (hrneg : ∀ w, r (-w) = -r w) (hrpos : ∀ᶠ w in 𝓝[>] 0, 0 < r w)
    (hςr : ∀ᶠ w in 𝓝 0, ς (w ^ 2) = r w ^ 2) (hσς : ∀ᶠ w in 𝓝 0, σ (ς (w ^ 2)) = w ^ 2) :
    ∀ᶠ w in 𝓝[≠] 0,
      g (ς (w ^ 2)) (r w * β (r w)) - c (ς (w ^ 2)) = birthDeathPotential (w ^ 2) w := by
  obtain ⟨R, hR, hR0⟩ := (hev.and self_mem_nhdsWithin).exists
  -- Along `w → 0⁺`, the parameter `ς (w²) = r(w)²` tends to `0⁺`.
  have hst : Tendsto (fun w ↦ ς (w ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun w ↦ r w ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hr.pow 2).mono_left nhdsWithin_le_nhds
      exact h.congr' (nhdsWithin_le_nhds (hςr.mono fun w hw ↦ hw.symm))
    · filter_upwards [hrpos, nhdsWithin_le_nhds hςr] with w hw hςw
      rw [hςw]
      exact pow_pos hw 2
  have hr' : Tendsto (fun w ↦ -r w) (𝓝 0) (𝓝 0) := by simpa using hr.neg
  have hrβ : Tendsto (fun w ↦ r w * β (r w)) (𝓝 0) (𝓝 0) := by
    simpa using hr.mul (hβ.tendsto.comp hr)
  have hrβ' : Tendsto (fun w ↦ -r w * β (-r w)) (𝓝 0) (𝓝 0) := by
    simpa using hr'.mul (hβ.tendsto.comp hr')
  have hIoo : Ioo (0 - R) (0 + R) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hpair : ∀ᶠ w in 𝓝[>] 0,
      g (ς (w ^ 2)) (r w * β (r w)) - c (ς (w ^ 2)) = birthDeathPotential (w ^ 2) w ∧
      g (ς (w ^ 2)) (-r w * β (-r w)) - c (ς (w ^ 2)) = birthDeathPotential (w ^ 2) (-w) := by
    filter_upwards [hst.eventually hR, hrpos, nhdsWithin_le_nhds (hςr.and hσς),
      nhdsWithin_le_nhds (hr.eventually (hcurve.and (hβ.eventually (Ioi_mem_nhds hβ0)))),
      nhdsWithin_le_nhds (hr'.eventually (hcurve.and (hβ.eventually (Ioi_mem_nhds hβ0)))),
      nhdsWithin_le_nhds (hrβ.eventually hIoo), nhdsWithin_le_nhds (hrβ'.eventually hIoo),
      self_mem_nhdsWithin] with w ⟨p, q, hpq, hset, hgp, hgq⟩ hrw ⟨hςw, hσw⟩ ⟨hcw, hβw⟩
      ⟨hcw', hβw'⟩ hIw hIw' hw
    have hβw : 0 < β (r w) := hβw
    have hβw' : 0 < β (-r w) := hβw'
    rw [neg_sq] at hcw'
    -- The two points of the critical curve over `ς (w²)` are the two critical points `p < q`.
    have hmem : ∀ y, y ∈ Ioo (0 - R) (0 + R) → deriv (g (r w ^ 2)) y = 0 →
        y ∈ ({p, q} : Set ℝ) := fun y hy hdy ↦ by
      rw [← hset, hςw]
      exact ⟨hy, hdy⟩
    obtain ⟨rfl, rfl⟩ := eq_and_eq_of_mem_pair hpq (hmem _ hIw' hcw') (hmem _ hIw hcw)
      (by nlinarith [mul_pos hrw hβw', mul_pos hrw hβw])
    rw [hσw, Real.sqrt_sq (le_of_lt hw)] at hgp hgq
    constructor <;> linarith
  -- For `w < 0`, apply the second equation at `-w > 0`.
  have hneg : Tendsto (fun w : ℝ ↦ -w) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun w hw ↦ neg_pos.2 hw⟩
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  refine ⟨?_, hpair.mono fun w hw ↦ hw.1⟩
  filter_upwards [hneg.eventually hpair] with w hw
  have h := hw.2
  rwa [neg_sq, ← hrneg, neg_neg] at h

/-- **The critical parabola in the new variable.** Let `σ`, `c` and `r β(r)` be as in
`eventually_sub_eq_birthDeathPotential`, and let `ς (w²) = (w ρ(w))²` near `0` for an even `ρ` of
class `C^{k + 1}` near `0` with `ρ(0) > 0`. Then `χ(w) = r(w) β(r(w))`, with `r(w) = w ρ(w)`, is of
class `C^{k + 1}` near `0` with `χ(0) = 0` and `χ'(0) = ρ(0) β(0)`, and for small `w` the point `w`
is a critical point of `b ↦ g (ς (w²)) (χ b) - c (ς (w²))`, with the critical value of the
birth–death model `y ↦ y³ / 3 - w² y` at `w` when `w ≠ 0`. -/
private theorem exists_contDiffAt_criticalParabola {k : ℕ} {σ c ς ρ β : ℝ → ℝ}
    (hg : ContDiff ℝ 1 (uncurry g))
    (hev : ∀ᶠ R in 𝓝[>] 0, ∀ᶠ s in 𝓝[>] 0, ∃ p q, p < q ∧
      {y ∈ Ioo (0 - R) (0 + R) | deriv (g s) y = 0} = {p, q} ∧
      g s p = birthDeathPotential (σ s) (-√(σ s)) + c s ∧
      g s q = birthDeathPotential (σ s) √(σ s) + c s)
    (hβ : ContDiffAt ℝ (k + 1 : ℕ) β 0) (hβ0 : 0 < β 0)
    (hcurve : ∀ᶠ r in 𝓝 0, deriv (g (r ^ 2)) (r * β r) = 0)
    (hρ : ContDiffAt ℝ (k + 1 : ℕ) ρ 0) (hρneg : ∀ w, ρ (-w) = ρ w)
    (hρev : ∀ᶠ w in 𝓝 0, 0 < ρ w ∧ ς (w ^ 2) = (w * ρ w) ^ 2)
    (hσς : ∀ᶠ τ in 𝓝 0, σ (ς τ) = τ) :
    ∃ χ : ℝ → ℝ, ContDiffAt ℝ (k + 1 : ℕ) χ 0 ∧ χ 0 = 0 ∧ HasDerivAt χ (ρ 0 * β 0) 0 ∧
      (∀ᶠ w in 𝓝 0, deriv (fun b ↦ g (ς (w ^ 2)) (χ b) - c (ς (w ^ 2))) w = 0) ∧
      ∀ᶠ w in 𝓝[≠] 0, g (ς (w ^ 2)) (χ w) - c (ς (w ^ 2)) = birthDeathPotential (w ^ 2) w := by
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ → ℝ, r = fun w ↦ w * ρ w := ⟨_, rfl⟩
  have hr : ContDiffAt ℝ (k + 1 : ℕ) r 0 := hr_def ▸ contDiffAt_id.mul hρ
  have hr0 : r 0 = 0 := by simp [hr_def]
  have hrt : Tendsto r (𝓝 0) (𝓝 0) := by simpa [hr0] using hr.continuousAt.tendsto
  have hβ' : ContDiffAt ℝ (k + 1 : ℕ) β (r 0) := by rw [hr0]; exact hβ
  have hςr : ∀ᶠ w in 𝓝 0, ς (w ^ 2) = r w ^ 2 := hρev.mono fun w hw ↦ by rw [hr_def]; exact hw.2
  have hrpos : ∀ᶠ w in 𝓝[>] 0, 0 < r w := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hρev] with w hw hρw
    rw [hr_def]
    exact mul_pos hw hρw.1
  have hsq : Tendsto (fun w : ℝ ↦ w ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have hχ : ContDiffAt ℝ (k + 1 : ℕ) (fun w ↦ r w * β (r w)) 0 := hr.mul (hβ'.comp 0 hr)
  refine ⟨fun w ↦ r w * β (r w), hχ, by simp [hr0], ?_, ?_,
    eventually_sub_eq_birthDeathPotential hev hβ.continuousAt hβ0 hcurve hrt
      (fun w ↦ by rw [hr_def]; simp only [hρneg, neg_mul]) hrpos hςr (hsq.eventually hσς)⟩
  · have hu : DifferentiableAt ℝ (fun w ↦ ρ w * β (r w)) 0 :=
      (hρ.mul (hβ'.comp 0 hr)).differentiableAt (by simp)
    convert (hasDerivAt_id' (0 : ℝ)).mul hu.hasDerivAt using 1
    · funext w
      rw [Pi.mul_apply, hr_def]
      ring
    · simp [hr0]
  · have hgd : Differentiable ℝ (uncurry g) := hg.differentiable (by simp)
    have hχ1 : ContDiffAt ℝ 1 (fun w ↦ r w * β (r w)) 0 := hχ.of_le (by simp)
    filter_upwards [hςr, hrt.eventually hcurve, hχ1.eventually (by simp)] with w hςw hcw hχw
    have hga : DifferentiableAt ℝ (g (ς (w ^ 2))) (r w * β (r w)) :=
      (hgd.comp (by fun_prop : Differentiable ℝ fun b : ℝ ↦ (ς (w ^ 2), b))) _
    refine ((hga.hasDerivAt.comp w (hχw.differentiableAt (by simp)).hasDerivAt).sub_const
      (c (ς (w ^ 2)))).deriv.trans ?_
    rw [hςw, hcw, zero_mul]

/-- **Cerf's normal form at a birth at the origin**, for a globally smooth family: this is
`TauCeti.exists_contDiffAt_apply_eq_birthDeathPotential_add` at `(t, x) = (0, 0)`. -/
private theorem exists_contDiffAt_apply_eq_birthDeathPotential_add_zero {k : ℕ}
    (hg : ContDiff ℝ (2 * k + 14 : ℕ) (uncurry g)) (h1 : deriv (g 0) 0 = 0)
    (h2 : deriv (deriv (g 0)) 0 = 0) (h3 : 0 < deriv (deriv (deriv (g 0))) 0)
    (hμ : deriv (fun s ↦ deriv (g s) 0) 0 < 0) :
    ∃ (σ c : ℝ → ℝ) (φ : ℝ → ℝ → ℝ), ContDiff ℝ (k + 1 : ℕ) σ ∧ ContDiff ℝ (k + 1 : ℕ) c ∧
      σ 0 = 0 ∧ 0 < deriv σ 0 ∧ ContDiffAt ℝ (k + 1 : ℕ) (uncurry φ) (0, 0) ∧ φ 0 0 = 0 ∧
      0 < deriv (φ 0) 0 ∧
      ∀ᶠ p in 𝓝 (0, 0), g p.1 (φ p.1 p.2) = birthDeathPotential (σ p.1) p.2 + c p.1 := by
  obtain ⟨σ, c, hσ, hc, hσ0, hσd, hev⟩ := exists_contDiff_birthDeathPotential_add_eq (k := k + 3)
    (t := 0) (x := 0) (hg.contDiffAt.of_le (by norm_cast)) h1 h2 h3 hμ
  obtain ⟨β, hβ, hβ0, hcurve⟩ := exists_contDiffAt_eventually_deriv_sq_mul_eq_zero (m := k + 2)
    (hg.of_le (by norm_cast; omega)).contDiffAt h1 h2 h3 hμ
  obtain ⟨ς, ρ, hς, hρ, hρ0, hρneg, hσς, hςσ, hρev⟩ :=
    exists_contDiffAt_eventually_comp_sq_eq_mul_sq (k := k + 2) hσ hσ0 hσd
  -- In the new variable `χ`, the critical points of `g (ς (w²))` are `χ(±w)`.
  obtain ⟨χ, hχ, hχ0, hχd, hcrit, hval⟩ := exists_contDiffAt_criticalParabola (c := c)
    (hg.of_le (by norm_cast; omega)) hev hβ hβ0 hcurve hρ hρneg hρev hσς
  -- `H τ b = g (ς τ) (χ b) - c (ς τ)` satisfies the hypotheses of the model theorem.
  have hH : ContDiffAt ℝ (k + 3 : ℕ) (fun p : ℝ × ℝ ↦ g (ς p.1) (χ p.2) - c (ς p.1)) (0, 0) :=
    ((hg.of_le (by norm_cast; omega)).contDiffAt.comp (0, 0)
      (((hς.of_le (by norm_cast; omega)).comp (0, 0) contDiffAt_fst).prodMk
        (hχ.comp (0, 0) contDiffAt_snd))).sub
      ((hc.of_le (by norm_cast; omega)).contDiffAt.comp (0, 0)
        ((hς.of_le (by norm_cast; omega)).comp (0, 0) contDiffAt_fst))
  obtain ⟨φ₀, hφ₀, hφ₀0, hφ₀d, hφ₀eq⟩ := exists_contDiffAt_apply_eq_birthDeathPotential (n := k)
    (H := fun τ b ↦ g (ς τ) (χ b) - c (ς τ)) hH (nhdsWithin_le_nhds hcrit) hval
  -- The change of variable is `y ↦ χ (φ₀ (σ s) y)`.
  have hφσ : uncurry φ₀ (σ 0, 0) = 0 := by rw [hσ0, uncurry_apply_pair, hφ₀0]
  refine ⟨σ, c, fun s y ↦ χ (φ₀ (σ s) y), hσ.of_le (by norm_cast; omega),
    hc.of_le (by norm_cast; omega), hσ0, hσd, ?_, by simp [hσ0, hφ₀0, hχ0], ?_, ?_⟩
  · have hin : ContDiffAt ℝ (k + 1 : ℕ) (fun p : ℝ × ℝ ↦ uncurry φ₀ (σ p.1, p.2)) (0, 0) :=
      (by rw [hσ0]; exact hφ₀ : ContDiffAt ℝ (k + 1 : ℕ) (uncurry φ₀) (σ 0, 0)).comp (0, 0)
        (((hσ.of_le (by norm_cast; omega)).contDiffAt.comp (0, 0) contDiffAt_fst).prodMk
          contDiffAt_snd)
    exact (by rw [hφσ]; exact hχ.of_le (by norm_cast; omega) :
      ContDiffAt ℝ (k + 1 : ℕ) χ (uncurry φ₀ (σ 0, 0))).comp (0, 0) hin
  · have hd : HasDerivAt (fun y ↦ χ (φ₀ (σ 0) y)) (ρ 0 * β 0 * 1) 0 := by
      rw [hσ0]
      exact (by rw [hφ₀0]; exact hχd : HasDerivAt χ (ρ 0 * β 0) (φ₀ 0 0)).comp 0 hφ₀d
    rw [hd.deriv, mul_one]
    exact mul_pos hρ0 hβ0
  · have hT : Tendsto (fun p : ℝ × ℝ ↦ (σ p.1, p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have h : ContinuousAt (fun p : ℝ × ℝ ↦ (σ p.1, p.2)) (0, 0) :=
        (hσ.continuous.comp continuous_fst).continuousAt.prodMk continuousAt_snd
      simpa [hσ0] using h.tendsto
    filter_upwards [hT.eventually hφ₀eq, (continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))).eventually
      hςσ] with p hp hp'
    rw [hp'] at hp
    linarith

/-- **Cerf's normal form of a birth in one variable.** Let `g s : ℝ → ℝ` be a one-parameter family
of functions of one variable, jointly of class `C^{2k + 14}` near `(t, x)`, with a birth–death point
at `(t, x)`: `(g t)'(x) = (g t)''(x) = 0`, `(g t)'''(x) > 0` and `∂ₛ (g s)'(x) < 0` at `s = t`. Then
near `(t, x)` the family is the birth–death model `y ↦ y³ / 3 - σ y` after a change of the
parameter, a change of the variable and the addition of a constant: there are `σ` and `c` of class
`C^{k + 1}`, with `σ(t) = 0` and `σ'(t) > 0`, and `φ`, jointly of class `C^{k + 1}` near `(t, 0)`,
with `φ t 0 = x` and `∂_y φ (t, 0) > 0`, such that

`g s (φ s y) = y³ / 3 - σ(s) y + c(s)`

for `(s, y)` near `(t, 0)`. The signs of `(g t)'''(x)` and of `∂ₛ (g s)'(x)` are those of the model;
the other cases reduce to this one by `y ↦ -y` and `s ↦ -s`. The regularity count is not
optimal. -/
theorem exists_contDiffAt_apply_eq_birthDeathPotential_add {k : ℕ} {t x : ℝ}
    (hg : ContDiffAt ℝ (2 * k + 14 : ℕ) (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x)
    (hμ : deriv (fun s ↦ deriv (g s) x) t < 0) :
    ∃ (σ c : ℝ → ℝ) (φ : ℝ → ℝ → ℝ), ContDiff ℝ (k + 1 : ℕ) σ ∧ ContDiff ℝ (k + 1 : ℕ) c ∧
      σ t = 0 ∧ 0 < deriv σ t ∧ ContDiffAt ℝ (k + 1 : ℕ) (uncurry φ) (t, 0) ∧ φ t 0 = x ∧
      0 < deriv (φ t) 0 ∧
      ∀ᶠ p in 𝓝 (t, 0), g p.1 (φ p.1 p.2) = birthDeathPotential (σ p.1) p.2 + c p.1 := by
  -- Replace the family by a globally smooth one agreeing with it near `(t, x)`, and translate
  -- `(t, x)` to the origin.
  obtain ⟨G, hG, -, hGg⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional _
  have hT : Tendsto (fun p : ℝ × ℝ ↦ (t + p.1, x + p.2)) (𝓝 (0, 0)) (𝓝 (t, x)) :=
    ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd)).tendsto'
      _ _ (by simp)
  obtain ⟨e1, e2, e3, e4⟩ := deriv_eq_of_eventually_eq_apply_add
    (g' := fun s a ↦ G (t + s, x + a)) (hT.eventually hGg)
  obtain ⟨σ, c, φ, hσ, hc, hσ0, hσd, hφ, hφ0, hφd, hφeq⟩ :=
    exists_contDiffAt_apply_eq_birthDeathPotential_add_zero (g := fun s a ↦ G (t + s, x + a))
      (hG.comp (by fun_prop)) (e1.trans h1) (e2.trans h2) (e3 ▸ h3) (e4 ▸ hμ)
  refine ⟨fun s ↦ σ (s - t), fun s ↦ c (s - t), fun s y ↦ x + φ (s - t) y,
    hσ.comp (contDiff_id.sub contDiff_const), hc.comp (contDiff_id.sub contDiff_const),
    by simpa using hσ0, by simpa [deriv_comp_sub_const] using hσd, ?_, by simp [hφ0], ?_, ?_⟩
  · have hφ' : ContDiffAt ℝ (k + 1 : ℕ) (uncurry φ) (t - t, 0) := by rwa [sub_self]
    exact contDiffAt_const.add (hφ'.comp (t, 0) ((contDiffAt_fst.sub contDiffAt_const).prodMk
      contDiffAt_snd))
  · simpa using hφd
  · have hφc : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, x + φ (p.1 - t) p.2)) (t, 0) := by
      have hT' : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 - t, p.2)) (t, 0) := by fun_prop
      have h : ContinuousAt (uncurry φ ∘ fun p : ℝ × ℝ ↦ (p.1 - t, p.2)) (t, 0) :=
        hφ.continuousAt.comp_of_eq hT' (by simp)
      exact continuousAt_fst.prodMk (continuousAt_const.add h)
    have hT : Tendsto (fun p : ℝ × ℝ ↦ (p.1 - t, p.2)) (𝓝 (t, 0)) (𝓝 (0, 0)) :=
      ((continuous_fst.sub continuous_const).prodMk continuous_snd).tendsto' _ _ (by simp)
    have hpt : (fun p : ℝ × ℝ ↦ (p.1, x + φ (p.1 - t) p.2)) (t, 0) = (t, x) := by simp [hφ0]
    filter_upwards [hT.eventually hφeq, (hφc.tendsto.mono_right (congrArg 𝓝 hpt).le).eventually
      hGg] with p hp hpG
    simp only [add_sub_cancel] at hp
    rw [hpG] at hp
    exact hp

/-- Cerf's normal form at a birth–death point with positive third derivative, whatever the sign of
the parameter derivative `∂ₛ (g s)'(x)`: when it is positive, apply
`TauCeti.exists_contDiffAt_apply_eq_birthDeathPotential_add` to the reversed family
`s ↦ g (2 t - s)`. -/
private theorem exists_contDiffAt_apply_eq_birthDeathPotential_add_of_pos {k : ℕ} {t x : ℝ}
    (hg : ContDiffAt ℝ (2 * k + 14 : ℕ) (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x)
    (hμ : deriv (fun s ↦ deriv (g s) x) t ≠ 0) :
    ∃ (σ c : ℝ → ℝ) (φ : ℝ → ℝ → ℝ), ContDiff ℝ (k + 1 : ℕ) σ ∧ ContDiff ℝ (k + 1 : ℕ) c ∧
      σ t = 0 ∧ deriv σ t * deriv (fun s ↦ deriv (g s) x) t < 0 ∧
      ContDiffAt ℝ (k + 1 : ℕ) (uncurry φ) (t, 0) ∧ φ t 0 = x ∧ 0 < deriv (φ t) 0 ∧
      ∀ᶠ p in 𝓝 (t, 0), g p.1 (φ p.1 p.2) = birthDeathPotential (σ p.1) p.2 + c p.1 := by
  rcases hμ.lt_or_gt with hμ | hμ
  · obtain ⟨σ, c, φ, hσ, hc, hσ0, hσd, hφ, hφ0, hφd, hφeq⟩ :=
      exists_contDiffAt_apply_eq_birthDeathPotential_add hg h1 h2 h3 hμ
    exact ⟨σ, c, φ, hσ, hc, hσ0, mul_neg_of_pos_of_neg hσd hμ, hφ, hφ0, hφd, hφeq⟩
  -- Reverse the parameter around `t`.
  have ht : 2 * t - t = t := by ring
  have hr : ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ (2 * t - p.1, p.2) := by fun_prop
  have hg' : ContDiffAt ℝ (2 * k + 14 : ℕ) (uncurry fun s ↦ g (2 * t - s)) (t, x) :=
    (by rwa [ht] : ContDiffAt ℝ (2 * k + 14 : ℕ) (uncurry g) (2 * t - t, x)).comp (t, x)
      (hr.contDiffAt.of_le le_top)
  have hμ' : deriv (fun s ↦ deriv (g (2 * t - s)) x) t = -deriv (fun s ↦ deriv (g s) x) t := by
    rw [deriv_comp_const_sub (fun s ↦ deriv (g s) x), ht]
  obtain ⟨σ, c, φ, hσ, hc, hσ0, hσd, hφ, hφ0, hφd, hφeq⟩ :=
    exists_contDiffAt_apply_eq_birthDeathPotential_add hg' (by rwa [ht]) (by rwa [ht])
      (by rwa [ht]) (by rw [hμ']; exact neg_neg_of_pos hμ)
  refine ⟨fun s ↦ σ (2 * t - s), fun s ↦ c (2 * t - s), fun s ↦ φ (2 * t - s),
    hσ.comp (contDiff_const.sub contDiff_id), hc.comp (contDiff_const.sub contDiff_id),
    by simp only [ht, hσ0], ?_, ?_, by simp only [ht, hφ0], by simpa only [ht] using hφd, ?_⟩
  · rw [deriv_comp_const_sub, ht]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hσd) hμ
  · exact (by rwa [ht] : ContDiffAt ℝ (k + 1 : ℕ) (uncurry φ) (2 * t - t, 0)).comp (t, 0)
      (hr.contDiffAt.of_le le_top)
  · have hT : Tendsto (fun p : ℝ × ℝ ↦ (2 * t - p.1, p.2)) (𝓝 (t, 0)) (𝓝 (t, 0)) :=
      hr.continuous.tendsto' _ _ (by rw [ht])
    filter_upwards [hT.eventually hφeq] with p hp
    simpa only [sub_sub_cancel] using hp

/-- **Cerf's normal form of a birth or a death in one variable.** Let `g s : ℝ → ℝ` be a
one-parameter family of functions of one variable, jointly of class `C^{2k + 14}` near `(t, x)`,
with a birth–death point at `(t, x)`: `(g t)'(x) = (g t)''(x) = 0` and
`(g t)'''(x) · ∂ₛ (g s)'(x) ≠ 0` at `s = t`. Then near `(t, x)` the family is the birth–death
model `y ↦ y³ / 3 - σ y` after a change of the parameter, a change of the variable and the
addition of a constant: there are `σ` and `c` of class `C^{k + 1}`, with `σ(t) = 0`, and `φ`,
jointly of class `C^{k + 1}` near `(t, 0)`, with `φ t 0 = x` and `∂_y φ (t, 0) ≠ 0`, such that

`g s (φ s y) = y³ / 3 - σ(s) y + c(s)`

for `(s, y)` near `(t, 0)`. The derivative `σ'(t)` is nonzero, of the sign opposite to
`(g t)'''(x) · ∂ₛ (g s)'(x)`; as the model has the two critical points `±√σ` for `σ > 0` and none
for `σ < 0`, the event is a birth when this product is negative and a death when it is positive. -/
theorem exists_contDiffAt_apply_eq_birthDeathPotential_add_of_mul_ne_zero {k : ℕ} {t x : ℝ}
    (hg : ContDiffAt ℝ (2 * k + 14 : ℕ) (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0)
    (h3 : deriv (deriv (deriv (g t))) x * deriv (fun s ↦ deriv (g s) x) t ≠ 0) :
    ∃ (σ c : ℝ → ℝ) (φ : ℝ → ℝ → ℝ), ContDiff ℝ (k + 1 : ℕ) σ ∧ ContDiff ℝ (k + 1 : ℕ) c ∧
      σ t = 0 ∧
      deriv σ t * (deriv (deriv (deriv (g t))) x * deriv (fun s ↦ deriv (g s) x) t) < 0 ∧
      ContDiffAt ℝ (k + 1 : ℕ) (uncurry φ) (t, 0) ∧ φ t 0 = x ∧ deriv (φ t) 0 ≠ 0 ∧
      ∀ᶠ p in 𝓝 (t, 0), g p.1 (φ p.1 p.2) = birthDeathPotential (σ p.1) p.2 + c p.1 := by
  -- Reduce to `TauCeti.exists_contDiffAt_apply_eq_birthDeathPotential_add` by the reflections
  -- `y ↦ 2 x - y` and `s ↦ 2 t - s`.
  rcases (left_ne_zero_of_mul h3).lt_or_gt with h3' | h3'
  swap
  · obtain ⟨σ, c, φ, hσ, hc, hσ0, hσd, hφ, hφ0, hφd, hφeq⟩ :=
      exists_contDiffAt_apply_eq_birthDeathPotential_add_of_pos hg h1 h2 h3'
        (right_ne_zero_of_mul h3)
    refine ⟨σ, c, φ, hσ, hc, hσ0, ?_, hφ, hφ0, hφd.ne', hφeq⟩
    rw [mul_left_comm]
    exact mul_neg_of_pos_of_neg h3' hσd
  -- Reflect the variable around `x`: the third derivative changes sign.
  have hx : 2 * x - x = x := by ring
  have hr : ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ (p.1, 2 * x - p.2) := by fun_prop
  have hg' : ContDiffAt ℝ (2 * k + 14 : ℕ) (uncurry fun s a ↦ g s (2 * x - a)) (t, x) :=
    (by rwa [hx] : ContDiffAt ℝ (2 * k + 14 : ℕ) (uncurry g) (t, 2 * x - x)).comp (t, x)
      (hr.contDiffAt.of_le le_top)
  have hd1 (s : ℝ) : deriv (fun a ↦ g s (2 * x - a)) = fun a ↦ -deriv (g s) (2 * x - a) :=
    funext fun a ↦ deriv_comp_const_sub (g s) (2 * x) a
  have hd2 : deriv (deriv fun a ↦ g t (2 * x - a)) = fun a ↦ deriv (deriv (g t)) (2 * x - a) := by
    rw [hd1]
    exact funext fun a ↦ by rw [deriv.fun_neg, deriv_comp_const_sub, neg_neg]
  have hd3 : deriv (deriv (deriv fun a ↦ g t (2 * x - a))) x =
      -deriv (deriv (deriv (g t))) x := by
    rw [hd2, deriv_comp_const_sub, hx]
  have hμ : deriv (fun s ↦ deriv (fun a ↦ g s (2 * x - a)) x) t =
      -deriv (fun s ↦ deriv (g s) x) t := by
    simp only [hd1, hx, deriv.fun_neg]
  obtain ⟨σ, c, φ, hσ, hc, hσ0, hσd, hφ, hφ0, hφd, hφeq⟩ :=
    exists_contDiffAt_apply_eq_birthDeathPotential_add_of_pos hg'
      (by simp only [hd1, hx, h1, neg_zero]) (by simp only [hd2, hx, h2])
      (by rw [hd3]; exact neg_pos.2 h3')
      (by rw [hμ]; exact neg_ne_zero.2 (right_ne_zero_of_mul h3))
  refine ⟨σ, c, fun s y ↦ 2 * x - φ s y, hσ, hc, hσ0, ?_, contDiffAt_const.sub hφ,
    by simp only [hφ0, hx], by rw [deriv_const_sub]; exact neg_ne_zero.2 hφd.ne', hφeq⟩
  rw [hμ] at hσd
  have h := mul_neg_of_pos_of_neg (neg_pos.2 h3') hσd
  linarith [show deriv σ t * (deriv (deriv (deriv (g t))) x * deriv (fun s ↦ deriv (g s) x) t) =
    -deriv (deriv (deriv (g t))) x * (deriv σ t * -deriv (fun s ↦ deriv (g s) x) t) by ring]

end TauCeti
