/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Lax pair of the Korteweg–de Vries equation

For a function `u` put `L_u φ = -φ'' + u φ` and `B_u φ = -4 φ''' + 6 u φ' + 3 u' φ`. The
commutator `[B_u, L_u] = B_u L_u - L_u B_u` is the operator of multiplication by `6 u u' - u'''`:
all terms in `φ'''`, `φ''` and `φ'` cancel. Hence a function `u(t, x)` solves the
Korteweg–de Vries equation `∂ₜu + ∂ₓ³u = 6 u ∂ₓu` exactly when `∂ₜ L_u = [B_u, L_u]`, the Lax
form of the equation from which the isospectrality of `L_{u(t)}` along a solution is derived.

The operators act on functions `𝕜 → 𝔸` with values in a normed commutative algebra, which covers
real and complex functions of a real variable.

## Main declarations

* `TauCeti.KdV.laxL`, `TauCeti.KdV.laxB`: the operators `L_u` and `B_u`.
* `TauCeti.KdV.laxB_laxL_sub_laxL_laxB`: for `u ∈ C³` and `φ ∈ C⁵`,
  `B_u (L_u φ) - L_u (B_u φ) = (6 u u' - u''') φ`.
* `TauCeti.KdV.forall_hasDerivAt_laxL_iff`: the Lax equation `∂ₜ L_u = [B_u, L_u]` on `C⁵`
  holds at time `t` exactly when `u` satisfies the Korteweg–de Vries equation at time `t`.
* `TauCeti.KdV.integral_laxB_mul_eq_neg_integral_mul_laxB`: for a bounded differentiable function
  `u` with bounded derivative, `B_u` is skew-symmetric on Schwartz functions,
  `∫ (B_u φ) ψ = -∫ φ (B_u ψ)`. This is the role of the term `3 u'`.

## References

* P. D. Lax, *Integrals of nonlinear equations of evolution and solitary waves*,
  Comm. Pure Appl. Math. 21 (1968), 467–490, (1.14)–(1.16).
* V. A. Marchenko, *Sturm–Liouville Operators and Applications*, Birkhäuser, 1986,
  (4.1.3)–(4.1.4).
* M. J. Ablowitz and H. Segur, *Solitons and the Inverse Scattering Transform*, SIAM, 1981,
  (1.2.24a).
-/

public section

noncomputable section

open MeasureTheory SchwartzMap

namespace TauCeti.KdV

section Commutator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {𝔸 : Type*} [NormedCommRing 𝔸]
  [NormedAlgebra 𝕜 𝔸]

/-- The Schrödinger operator `L_u φ = -φ'' + u φ` of the Lax pair of the Korteweg–de Vries
equation. -/
def laxL (u φ : 𝕜 → 𝔸) : 𝕜 → 𝔸 :=
  fun x ↦ -iteratedDeriv 2 φ x + u x * φ x

/-- The operator `B_u φ = -4 φ''' + 6 u φ' + 3 u' φ` of the Lax pair of the Korteweg–de Vries
equation. -/
def laxB (u φ : 𝕜 → 𝔸) : 𝕜 → 𝔸 :=
  fun x ↦ -4 * iteratedDeriv 3 φ x + 6 * u x * deriv φ x + 3 * deriv u x * φ x

@[simp]
theorem laxL_apply (u φ : 𝕜 → 𝔸) (x : 𝕜) :
    laxL u φ x = -iteratedDeriv 2 φ x + u x * φ x :=
  (rfl)

@[simp]
theorem laxB_apply (u φ : 𝕜 → 𝔸) (x : 𝕜) :
    laxB u φ x = -4 * iteratedDeriv 3 φ x + 6 * u x * deriv φ x + 3 * deriv u x * φ x :=
  (rfl)

/-- `L_u φ = -φ'' + u φ`, with `φ''` written as a nested `deriv`. -/
theorem laxL_eq_deriv (u φ : 𝕜 → 𝔸) :
    laxL u φ = fun y ↦ -deriv (deriv φ) y + u y * φ y := by
  funext y
  simp only [laxL_apply, iteratedDeriv_succ, iteratedDeriv_zero]

/-- `B_u φ = -4 φ''' + 6 u φ' + 3 u' φ`, with `φ'''` written as a nested `deriv`. -/
theorem laxB_eq_deriv (u φ : 𝕜 → 𝔸) :
    laxB u φ = fun y ↦
      -4 * deriv (deriv (deriv φ)) y + 6 * u y * deriv φ y + 3 * deriv u y * φ y := by
  funext y
  simp only [laxB_apply, iteratedDeriv_succ, iteratedDeriv_zero]

section Linear

variable {u φ ψ : 𝕜 → 𝔸} {x : 𝕜}

/-- `L_u` is additive at `x` on functions that are `C²` at `x`. -/
theorem laxL_add (hφ : ContDiffAt 𝕜 2 φ x) (hψ : ContDiffAt 𝕜 2 ψ x) :
    laxL u (φ + ψ) x = laxL u φ x + laxL u ψ x := by
  simp only [laxL_apply, iteratedDeriv_add hφ hψ, Pi.add_apply]
  ring

/-- `L_u` commutes with subtraction at `x` on functions that are `C²` at `x`. -/
theorem laxL_sub (hφ : ContDiffAt 𝕜 2 φ x) (hψ : ContDiffAt 𝕜 2 ψ x) :
    laxL u (φ - ψ) x = laxL u φ x - laxL u ψ x := by
  simp only [laxL_apply, iteratedDeriv_sub hφ hψ, Pi.sub_apply]
  ring

/-- `L_u` commutes with multiplication by a constant at `x` on functions that are `C²`
at `x`. -/
theorem laxL_const_mul (c : 𝔸) (hφ : ContDiffAt 𝕜 2 φ x) :
    laxL u (fun y ↦ c * φ y) x = c * laxL u φ x := by
  simp only [laxL_apply, iteratedDeriv_const_mul c hφ]
  ring

/-- `B_u` is additive at `x` on functions that are `C³` at `x`. -/
theorem laxB_add (hφ : ContDiffAt 𝕜 3 φ x) (hψ : ContDiffAt 𝕜 3 ψ x) :
    laxB u (φ + ψ) x = laxB u φ x + laxB u ψ x := by
  simp only [laxB_apply, iteratedDeriv_add hφ hψ,
    deriv_add (hφ.differentiableAt three_ne_zero) (hψ.differentiableAt three_ne_zero),
    Pi.add_apply]
  ring

/-- `B_u` commutes with subtraction at `x` on functions that are `C³` at `x`. -/
theorem laxB_sub (hφ : ContDiffAt 𝕜 3 φ x) (hψ : ContDiffAt 𝕜 3 ψ x) :
    laxB u (φ - ψ) x = laxB u φ x - laxB u ψ x := by
  simp only [laxB_apply, iteratedDeriv_sub hφ hψ,
    deriv_sub (hφ.differentiableAt three_ne_zero) (hψ.differentiableAt three_ne_zero),
    Pi.sub_apply]
  ring

/-- `B_u` commutes with multiplication by a constant at `x` on functions that are `C³`
at `x`. -/
theorem laxB_const_mul (c : 𝔸) (hφ : ContDiffAt 𝕜 3 φ x) :
    laxB u (fun y ↦ c * φ y) x = c * laxB u φ x := by
  simp only [laxB_apply, iteratedDeriv_const_mul c hφ,
    deriv_const_mul c (hφ.differentiableAt three_ne_zero)]
  ring

end Linear

variable {u φ : 𝕜 → 𝔸}

/-- The derivatives of `u` and `φ` that the Leibniz rule is applied to below are
differentiable. -/
private lemma differentiable_derivs (hu : ContDiff 𝕜 3 u) (hφ : ContDiff 𝕜 5 φ) :
    Differentiable 𝕜 u ∧ Differentiable 𝕜 (deriv u) ∧ Differentiable 𝕜 (deriv (deriv u)) ∧
      Differentiable 𝕜 φ ∧ Differentiable 𝕜 (deriv φ) ∧ Differentiable 𝕜 (deriv (deriv φ)) ∧
      Differentiable 𝕜 (deriv (deriv (deriv φ))) ∧
      Differentiable 𝕜 (deriv (deriv (deriv (deriv φ)))) := by
  have hu' (k : ℕ) (hk : k < 3) : Differentiable 𝕜 (deriv^[k] u) :=
    iteratedDeriv_eq_iterate (f := u) ▸ hu.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hφ' (k : ℕ) (hk : k < 5) : Differentiable 𝕜 (deriv^[k] φ) :=
    iteratedDeriv_eq_iterate (f := φ) ▸ hφ.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  exact ⟨hu' 0 (by norm_num), hu' 1 (by norm_num), hu' 2 (by norm_num), hφ' 0 (by norm_num),
    hφ' 1 (by norm_num), hφ' 2 (by norm_num), hφ' 3 (by norm_num), hφ' 4 (by norm_num)⟩

private lemma deriv_laxL (hu : ContDiff 𝕜 3 u) (hφ : ContDiff 𝕜 5 φ) :
    deriv (laxL u φ) =
      fun y ↦ -deriv (deriv (deriv φ)) y + deriv u y * φ y + u y * deriv φ y := by
  obtain ⟨hu₀, -, -, hφ₀, -, hφ₂, -, -⟩ := differentiable_derivs hu hφ
  rw [laxL_eq_deriv]
  funext y
  exact ((hφ₂ y).hasDerivAt.neg.add ((hu₀ y).hasDerivAt.mul (hφ₀ y).hasDerivAt)).deriv.trans
    (by ring)

private lemma iteratedDeriv_three_laxL (hu : ContDiff 𝕜 3 u) (hφ : ContDiff 𝕜 5 φ) :
    iteratedDeriv 3 (laxL u φ) = fun y ↦
      -deriv (deriv (deriv (deriv (deriv φ)))) y + deriv (deriv (deriv u)) y * φ y +
        3 * deriv (deriv u) y * deriv φ y + 3 * deriv u y * deriv (deriv φ) y +
        u y * deriv (deriv (deriv φ)) y := by
  obtain ⟨hu₀, hu₁, hu₂, hφ₀, hφ₁, hφ₂, hφ₃, hφ₄⟩ := differentiable_derivs hu hφ
  have hL₂ : deriv (deriv (laxL u φ)) = fun y ↦ -deriv (deriv (deriv (deriv φ))) y +
      deriv (deriv u) y * φ y + 2 * deriv u y * deriv φ y + u y * deriv (deriv φ) y := by
    rw [deriv_laxL hu hφ]
    funext y
    exact ((((hφ₃ y).hasDerivAt.neg.add ((hu₁ y).hasDerivAt.mul (hφ₀ y).hasDerivAt)).add
      ((hu₀ y).hasDerivAt.mul (hφ₁ y).hasDerivAt)).deriv).trans (by ring)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hL₂]
  funext y
  exact (((((hφ₄ y).hasDerivAt.neg.add ((hu₂ y).hasDerivAt.mul (hφ₀ y).hasDerivAt)).add
    (((hu₁ y).hasDerivAt.const_mul 2).mul (hφ₁ y).hasDerivAt)).add
    ((hu₀ y).hasDerivAt.mul (hφ₂ y).hasDerivAt)).deriv).trans (by ring)

private lemma iteratedDeriv_two_laxB (hu : ContDiff 𝕜 3 u) (hφ : ContDiff 𝕜 5 φ) :
    iteratedDeriv 2 (laxB u φ) = fun y ↦
      -4 * deriv (deriv (deriv (deriv (deriv φ)))) y + 3 * deriv (deriv (deriv u)) y * φ y +
        12 * deriv (deriv u) y * deriv φ y + 15 * deriv u y * deriv (deriv φ) y +
        6 * u y * deriv (deriv (deriv φ)) y := by
  obtain ⟨hu₀, hu₁, hu₂, hφ₀, hφ₁, hφ₂, hφ₃, hφ₄⟩ := differentiable_derivs hu hφ
  have hB₁ : deriv (laxB u φ) = fun y ↦ -4 * deriv (deriv (deriv (deriv φ))) y +
      3 * deriv (deriv u) y * φ y + 9 * deriv u y * deriv φ y + 6 * u y * deriv (deriv φ) y := by
    rw [laxB_eq_deriv]
    funext y
    exact (((((hφ₃ y).hasDerivAt.const_mul (-4)).add
      (((hu₀ y).hasDerivAt.const_mul 6).mul (hφ₁ y).hasDerivAt)).add
      (((hu₁ y).hasDerivAt.const_mul 3).mul (hφ₀ y).hasDerivAt)).deriv).trans (by ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hB₁]
  funext y
  exact (((((hφ₄ y).hasDerivAt.const_mul (-4)).add
    (((hu₂ y).hasDerivAt.const_mul 3).mul (hφ₀ y).hasDerivAt)).add
    (((hu₁ y).hasDerivAt.const_mul 9).mul (hφ₁ y).hasDerivAt)).add
    (((hu₀ y).hasDerivAt.const_mul 6).mul (hφ₂ y).hasDerivAt)).deriv.trans (by ring)

/-- The commutator of the Lax pair of the Korteweg–de Vries equation: for `u ∈ C³` and `φ ∈ C⁵`,
`B_u (L_u φ) - L_u (B_u φ) = (6 u u' - u''') φ`. So `[B_u, L_u]` is the operator of
multiplication by `6 u u' - u'''`. -/
theorem laxB_laxL_sub_laxL_laxB (hu : ContDiff 𝕜 3 u) (hφ : ContDiff 𝕜 5 φ) (x : 𝕜) :
    laxB u (laxL u φ) x - laxL u (laxB u φ) x =
      (6 * u x * deriv u x - iteratedDeriv 3 u x) * φ x := by
  rw [laxB_apply, laxL_apply u (laxB u φ), iteratedDeriv_three_laxL hu hφ,
    iteratedDeriv_two_laxB hu hφ, deriv_laxL hu hφ]
  simp only [laxL_eq_deriv, laxB_eq_deriv, iteratedDeriv_succ, iteratedDeriv_zero]
  ring

/-- The **Lax form** of the Korteweg–de Vries equation. For a function `u(t, x)` with `u(t, ·) ∈ C³`
at the time `t`, the operator equation `∂ₜ L_u = [B_u, L_u]`, tested at every point on every
`φ ∈ C⁵`, holds at `t` exactly when `u` satisfies `∂ₜu = 6 u ∂ₓu - ∂ₓ³u` at `t` and every point. -/
theorem forall_hasDerivAt_laxL_iff {u : 𝕜 → 𝕜 → 𝔸} {t : 𝕜} (hu : ContDiff 𝕜 3 (u t)) :
    (∀ φ : 𝕜 → 𝔸, ContDiff 𝕜 5 φ → ∀ x, HasDerivAt (fun s ↦ laxL (u s) φ x)
        (laxB (u t) (laxL (u t) φ) x - laxL (u t) (laxB (u t) φ) x) t) ↔
      ∀ x, HasDerivAt (fun s ↦ u s x) (6 * u t x * deriv (u t) x - iteratedDeriv 3 (u t) x) t := by
  constructor
  · intro h x
    -- Test the operator equation on the constant function `1`, for which `L_u 1 = u`.
    have := h (fun _ ↦ 1) contDiff_const x
    rw [laxB_laxL_sub_laxL_laxB hu contDiff_const] at this
    simpa only [laxL_apply, iteratedDeriv_const, two_ne_zero, ite_false, neg_zero, zero_add,
      mul_one] using this
  · intro h φ hφ x
    rw [laxB_laxL_sub_laxL_laxB hu hφ]
    exact ((h x).mul_const (φ x)).const_add _

end Commutator

section SkewSymmetry

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `B_u` is skew-symmetric on Schwartz functions: for a bounded differentiable function `u` with
bounded derivative, `∫ (B_u φ) ψ = -∫ φ (B_u ψ)`. The term `3 u'` in `B_u` is what makes this
hold. For real `u`, applied to the conjugate of `φ`, this is the skew-symmetry of `B_u` for the
`L²` inner product. -/
theorem integral_laxB_mul_eq_neg_integral_mul_laxB {u : ℝ → 𝕜} (hu : Differentiable ℝ u)
    (hu₀ : ∃ C, ∀ x, ‖u x‖ ≤ C) (hu₁ : ∃ C, ∀ x, ‖deriv u x‖ ≤ C) (φ ψ : 𝓢(ℝ, 𝕜)) :
    ∫ x, laxB u φ x * ψ x = -∫ x, φ x * laxB u ψ x := by
  have hmul (f g : 𝓢(ℝ, 𝕜)) : Integrable (fun x ↦ f x * g x) :=
    (pairing (ContinuousLinearMap.mul ℝ 𝕜) f g).integrable
  have hmul' {w : ℝ → 𝕜} (hw : AEStronglyMeasurable w) (hwb : ∃ C, ∀ x, ‖w x‖ ≤ C) (f g : 𝓢(ℝ, 𝕜)) :
      Integrable (fun x ↦ w x * f x * g x) := by
    obtain ⟨C, hC⟩ := hwb
    simpa [mul_assoc] using (hmul f g).bdd_mul hw
      (Filter.Eventually.of_forall hC)
  set D := derivCLM 𝕜 𝕜
  have hD (f : 𝓢(ℝ, 𝕜)) : ⇑(D f) = deriv f := funext (derivCLM_apply 𝕜 f)
  have hB (f : 𝓢(ℝ, 𝕜)) : laxB u f =
      fun x ↦ -4 * D (D (D f)) x + 6 * u x * D f x + 3 * deriv u x * f x := by
    rw [laxB_eq_deriv]
    simp only [hD]
  have hBint (f g : 𝓢(ℝ, 𝕜)) : Integrable (fun x ↦ laxB u f x * g x) := by
    refine ((((hmul (D (D (D f))) g).const_mul (-4)).add
      ((hmul' hu.continuous.aestronglyMeasurable hu₀ (D f) g).const_mul 6)).add
      ((hmul' (aestronglyMeasurable_deriv u volume) hu₁ f g).const_mul 3)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [hB, Pi.add_apply]
    ring
  -- `(B_u φ) ψ + φ (B_u ψ)` is the derivative of `-4 (φ'' ψ - φ' ψ' + φ ψ'') + 6 u φ ψ`.
  have hderiv (x : ℝ) : HasDerivAt
      (fun y ↦ -4 * (D (D φ) y * ψ y - D φ y * D ψ y + φ y * D (D ψ) y) +
        6 * (u y * φ y * ψ y))
      (laxB u φ x * ψ x + φ x * laxB u ψ x) x := by
    have hd (f : 𝓢(ℝ, 𝕜)) : HasDerivAt f (D f x) x := by
      rw [hD]
      exact f.hasDerivAt x
    refine (((((hd (D (D φ))).mul (hd ψ)).sub ((hd (D φ)).mul (hd (D ψ)))).add
      ((hd φ).mul (hd (D (D ψ))))).const_mul (-4)).add
      ((((hu x).hasDerivAt.mul (hd φ)).mul (hd ψ)).const_mul 6)
      |>.congr_deriv ?_
    simp only [hB, Pi.mul_apply]
    ring
  have hint : Integrable (fun y ↦ -4 * (D (D φ) y * ψ y - D φ y * D ψ y +
      φ y * D (D ψ) y) + 6 * (u y * φ y * ψ y)) :=
    ((((hmul (D (D φ)) ψ).sub (hmul (D φ) (D ψ))).add
      (hmul φ (D (D ψ)))).const_mul (-4)).add
      ((hmul' hu.continuous.aestronglyMeasurable hu₀ φ ψ).const_mul 6)
  have hint' : Integrable (fun x ↦ φ x * laxB u ψ x) := by
    simp_rw [mul_comm (φ _)]
    exact hBint ψ φ
  have := integral_eq_zero_of_hasDerivAt_of_integrable hderiv ((hBint φ ψ).add hint') hint
  rw [integral_add (hBint φ ψ) hint'] at this
  exact eq_neg_of_add_eq_zero_left this

end SkewSymmetry

end TauCeti.KdV
