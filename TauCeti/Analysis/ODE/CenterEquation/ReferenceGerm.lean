/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import TauCeti.Analysis.ODE.CenterEquation.LpSection
public import TauCeti.Analysis.ODE.CenterEquation.TailWeight
public import TauCeti.Analysis.ODE.CenterEquation.Truncation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Asymptotics.Expansion.Poincare
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.Deriv.ZPow
import TauCeti.MeasureTheory.Integral.Asymptotics

/-!
# The polynomial reference germ of a degenerate end

Let `μ` be a trajectory in a fixed chart `E` around a degenerate critical point `0`, written
`ι μ' + A μ + n(μ) = 0` with a linear part `A`, a nonlinearity `n(x) = Q(x, x) + O(‖x‖³)` and a
kernel vector `e`, `A e = 0`. On its polynomial branch the trajectory decays like `s⁻¹`, so it is
not a small displacement from the critical point in the weighted spaces `W_u` of a degenerate end
(`TauCeti.not_memLp_sqrt_tailWeight_smul`). These spaces measure differences from a polynomial
*reference germ* instead. This file constructs that germ and computes its residual.

The **fold reference germ** (`TauCeti.foldReferenceGerm a s₁ e h`) is

`U(s) = β(s) e + β(s)² h`,  `β(s) = a / (s - s₁)`,

with an amplitude `a`, an origin `s₁` and a second-order coefficient `h`. Its residual is
`r = ι U' + A U + n(U)`, the value of the section at the germ.

* **Residual of a quadratic germ.** Let `h` solve the homological equation
  `A h + Q(e, e) = κ ι e`. Then, for every amplitude `β → 0` with derivative `β'`, the residual of
  `β e + β² h` is `(β' + κ β²) ι e` up to `O(|β|³ + |β β'|)`
  (`TauCeti.isBigO_residual_smul_add_sq_smul_sub_smul`). The `β²` terms of `A U` and `n(U)`
  cancel by the choice of `h`. Applying a functional `ℓ` with `ℓ ∘ A = 0` and `ℓ (ι e) = 1` to the
  homological equation gives `κ = ℓ (Q(e, e))`, the fold coefficient of
  `TauCeti.isTheta_of_centerGraph`.
* **The leading coefficient is forced.** For the germ, `β' + κ β² = a (κ a - 1) / (s - s₁)²`, so
  the residual is `(a (κ a - 1) / (s - s₁)²) ι e + O(s⁻³)`, uniformly for origins near a given one
  (`TauCeti.isBigO_residual_foldReferenceGerm_sub_smul`). It is `O(s⁻³)` when `κ a = 1`
  (`TauCeti.isBigO_residual_foldReferenceGerm`), and, when `ι e ≠ 0`, only when `a = 0` or
  `κ a = 1` (`TauCeti.isBigO_residual_foldReferenceGerm_iff`). This is the cancellation needed
  for the leading `s⁻¹` term: a germ whose amplitude is not matched to the fold coefficient leaves
  a nonzero `s⁻²` term in its residual.
* **The residual lies in the target.** The target `L_u` of a degenerate end weights a section `η`
  by `σ^{1/2}` and its longitudinal part by `σ`, where `σ = O(s²)` is the tail weight of the
  trajectory (`TauCeti.isBigO_tailWeight`). For a matched germ, `σ r = O(s⁻¹)` and
  `σ^{1/2} r = O(s⁻²)`, so both lie in `L^q` on every far tail for `1 < q < ∞`
  (`TauCeti.memLp_tailWeight_smul_residual_foldReferenceGerm`,
  `TauCeti.memLp_sqrt_tailWeight_smul_residual_foldReferenceGerm`). Since the longitudinal
  projections have norm at most one, `σ Π_L r` is bounded pointwise by `σ r`. So the residual on
  such a tail, extended by zero, has both weighted components in `L^q`
  (`TauCeti.DegenerateEndWeight.memLp_sqrt_weight_smul_indicator_residual_foldReferenceGerm`,
  `TauCeti.DegenerateEndWeight.memLp_weight_smul_proj_indicator_residual_foldReferenceGerm`), so
  for `H` complete it is an element of `L_u` (`TauCeti.DegenerateEndWeight.ofMemLp`), which
  contains every section with finite weighted norms.
* **The amplitude is a separate parameter.** The variation of the germ in the amplitude `a` is
  `(s - s₁)⁻¹ e + (2 a / (s - s₁)²) h` (`TauCeti.hasDerivAt_foldReferenceGerm_amplitude`), which
  decays only like `s⁻¹` when `e ≠ 0`. So `σ^{1/2}` times it lies in no `L^q` on any tail
  (`TauCeti.not_memLp_sqrt_tailWeight_smul_deriv_foldReferenceGerm_amplitude`): the leading
  coefficient is not represented by the weighted difference space, and an affine chart around the
  germ has to carry it as a finite-dimensional parameter.
* **The origin is represented by the weighted space.** Changing the origin from `s₁` to `s₂`
  changes the germ by `O(s⁻²)`, with derivative `O(s⁻³)`
  (`TauCeti.isBigO_foldReferenceGerm_sub`, `TauCeti.isBigO_deriv_foldReferenceGerm_sub`): the
  decay of the translation variation `u_s` of the trajectory. A smooth cut-off of this difference
  (`TauCeti.exists_contDiff_eq_foldReferenceGerm_sub`) therefore defines an element of `W_u`
  (`TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_of_eventuallyEq_foldReferenceGerm_sub`),
  by the truncation criterion `TauCeti.DegenerateEndWeight.exists_mem_weightedSobolev_ofVelocity`.
  So on the tail, affine charts around two germs that differ only in their origin differ by a
  translation by an element of `W_u`.

## Main definitions

* `TauCeti.foldReferenceGerm a s₁ e h`: the germ `β e + β² h` with `β(s) = a / (s - s₁)`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
* J. Carr, *Applications of Centre Manifold Theory*, Springer, 1981, Chapter 2 (the reduced
  equation on a center manifold).
-/

public section

open Filter Topology Asymptotics Set MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-! ### The residual of a quadratic germ -/

section Residual

variable {ι : E →L[ℝ] F} {A : E →ₗ[ℝ] F} {n : E → F} {Q : E →L[ℝ] E →L[ℝ] F} {κ : ℝ} {e h : E}

/-- **The residual of a quadratic germ.** Let `A e = 0`, let `h` solve the homological equation
`A h + Q(e, e) = κ ι e`, and let `n(x) = Q(x, x) + O(‖x‖³)` near `0`. For an amplitude `β → 0`
along a filter, with any `β'`, the residual `ι U' + A U + n(U)` of the germ `U = β e + β² h`, with
`U' = β' e + 2 β β' h` its derivative when `β'` is that of `β`, is `(β' + κ β²) ι e` up to
`O(|β|³ + |β β'|)`. -/
theorem isBigO_residual_smul_add_sq_smul_sub_smul (hAe : A e = 0) (hAh : A h + Q e e = κ • ι e)
    (hn : (fun x ↦ n x - Q x x) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3) {α : Type*} {l : Filter α}
    {β β' : α → ℝ} (hβ : Tendsto β l (𝓝 0)) :
    (fun x ↦ ι (β' x • e + (2 * β x * β' x) • h) + A (β x • e + β x ^ 2 • h) +
        n (β x • e + β x ^ 2 • h) - (β' x + κ * β x ^ 2) • ι e) =O[l]
      fun x ↦ |β x| ^ 3 + |β x * β' x| := by
  set U : α → E := fun x ↦ β x • e + β x ^ 2 • h with hU
  have hAh' : A h = κ • ι e - Q e e := eq_sub_of_add_eq hAh
  -- The `β²` terms cancel; what is left is of order `|β β'|`, `|β|³` and `‖U‖³`.
  have hid : ∀ x, ι (β' x • e + (2 * β x * β' x) • h) + A (U x) + n (U x) -
      (β' x + κ * β x ^ 2) • ι e = (β x * β' x) • (2 • ι h) +
        β x ^ 3 • (Q e h + Q h e + β x • Q h h) + (n (U x) - Q (U x) (U x)) := by
    intro x
    simp only [hU, map_add, map_smul, hAe, hAh', add_apply, smul_apply]
    module
  have hle₁ : ∀ x, ‖|β x * β' x|‖ ≤ ‖|β x| ^ 3 + |β x * β' x|‖ := fun x ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
      abs_of_nonneg (show 0 ≤ |β x| ^ 3 + |β x * β' x| by positivity)]
    linarith [pow_nonneg (abs_nonneg (β x)) 3]
  have hle₂ : ∀ x, ‖β x ^ 3‖ ≤ ‖|β x| ^ 3 + |β x * β' x|‖ := fun x ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (show 0 ≤ |β x| ^ 3 + |β x * β' x| by positivity)]
    linarith [abs_nonneg (β x * β' x)]
  have hβO : (fun x ↦ β x) =O[l] fun _ ↦ (1 : ℝ) := hβ.isBigO_one ℝ
  -- `U = β (e + β h) = O(β)`, so `n(U) - Q(U, U) = O(‖U‖³) = O(β³)`.
  have hUO : U =O[l] β := by
    have hw : (fun x ↦ e + β x • h) =O[l] fun _ ↦ (1 : ℝ) := (isBigO_const_one ℝ e l).add
      ((isBigO_smul_const_self β h fun r ↦ (norm_smul r h).le).trans hβO)
    refine ((isBigO_refl β l).smul hw).congr (fun x ↦ ?_) fun x ↦ by simp
    simp only [hU, smul_add, smul_smul, sq]
  have hU0 : Tendsto U l (𝓝 0) := by
    have := (hβ.smul_const e).add ((hβ.pow 2).smul_const h)
    simpa [hU] using this
  have h₁ : (fun x ↦ (β x * β' x) • (2 • ι h)) =O[l] fun x ↦ |β x| ^ 3 + |β x * β' x| :=
    (isBigO_smul_const_self _ _ fun r ↦ (norm_smul r _).le).trans
      ((isBigO_refl _ l).norm_right.trans_le hle₁)
  have h₂ : (fun x ↦ β x ^ 3 • (Q e h + Q h e + β x • Q h h)) =O[l]
      fun x ↦ |β x| ^ 3 + |β x * β' x| := by
    have hw : (fun x ↦ Q e h + Q h e + β x • Q h h) =O[l] fun _ ↦ (1 : ℝ) :=
      (isBigO_const_one ℝ _ l).add
        ((isBigO_smul_const_self β _ fun r ↦ (norm_smul r _).le).trans hβO)
    exact (((isBigO_refl (fun x ↦ β x ^ 3) l).smul hw).congr_right fun x ↦ by simp).trans_le
      hle₂
  have h₃ : (fun x ↦ n (U x) - Q (U x) (U x)) =O[l] fun x ↦ |β x| ^ 3 + |β x * β' x| := by
    have hcube : (fun x ↦ ‖U x‖ ^ 3) =O[l] fun x ↦ β x ^ 3 := hUO.norm_left.pow 3
    exact ((hn.comp_tendsto hU0).trans hcube).trans_le hle₂
  exact ((h₁.add h₂).add h₃).congr_left fun x ↦ (hid x).symm

end Residual

/-! ### The fold reference germ -/

/-- The **fold reference germ** `U(s) = β(s) e + β(s)² h` with amplitude `β(s) = a / (s - s₁)`:
the polynomial reference trajectory of a degenerate end, with leading coefficient `a`, origin `s₁`
and second-order coefficient `h`. -/
noncomputable def foldReferenceGerm (a s₁ : ℝ) (e h : E) (s : ℝ) : E :=
  (a / (s - s₁)) • e + (a / (s - s₁)) ^ 2 • h

variable {a s₁ s : ℝ} {e h : E}

/-- The fold reference germ, unfolded. -/
theorem foldReferenceGerm_def :
    foldReferenceGerm a s₁ e h s = (a / (s - s₁)) • e + (a / (s - s₁)) ^ 2 • h :=
  (rfl)

/-- The fold reference germ of amplitude zero vanishes. -/
@[simp]
theorem foldReferenceGerm_zero : foldReferenceGerm 0 s₁ e h = 0 := by
  funext s
  simp [foldReferenceGerm_def]

/-- **The velocity of the fold reference germ.** Off its origin, `U' = β' e + 2 β β' h` with
`β = a / (s - s₁)` and `β' = -a / (s - s₁)²`. -/
theorem hasDerivAt_foldReferenceGerm (hs : s ≠ s₁) :
    HasDerivAt (foldReferenceGerm a s₁ e h)
      ((-(a / (s - s₁) ^ 2)) • e + (2 * (a / (s - s₁)) * -(a / (s - s₁) ^ 2)) • h) s := by
  have hβ : HasDerivAt (fun s ↦ a / (s - s₁)) (-(a / (s - s₁) ^ 2)) s := by
    simpa [neg_div] using ((hasDerivAt_id s).sub_const s₁).const_div_pow (sub_ne_zero.2 hs) a 1
  convert (hβ.smul_const e).add ((hβ.pow 2).smul_const h) using 1
  · funext x
    rfl
  · norm_num

/-- The derivative of the fold reference germ off its origin. -/
theorem deriv_foldReferenceGerm (hs : s ≠ s₁) :
    deriv (foldReferenceGerm a s₁ e h) s =
      (-(a / (s - s₁) ^ 2)) • e + (2 * (a / (s - s₁)) * -(a / (s - s₁) ^ 2)) • h :=
  (hasDerivAt_foldReferenceGerm hs).deriv

/-- The fold reference germ is differentiable off its origin. -/
theorem differentiableOn_foldReferenceGerm :
    DifferentiableOn ℝ (foldReferenceGerm a s₁ e h) {s₁}ᶜ :=
  fun _ hs ↦ (hasDerivAt_foldReferenceGerm hs).differentiableAt.differentiableWithinAt

/-- The fold reference germ is smooth off its origin. -/
theorem contDiffOn_foldReferenceGerm {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (foldReferenceGerm a s₁ e h) {s₁}ᶜ := by
  have hβ : ContDiffOn ℝ n (fun s ↦ a / (s - s₁)) {s₁}ᶜ :=
    contDiffOn_const.div (contDiffOn_id.sub contDiffOn_const) fun s hs ↦ sub_ne_zero.2 hs
  exact (hβ.smul contDiffOn_const).add ((hβ.pow 2).smul contDiffOn_const)

/-- The fold reference germ is continuous off its origin. -/
theorem continuousOn_foldReferenceGerm : ContinuousOn (foldReferenceGerm a s₁ e h) {s₁}ᶜ :=
  differentiableOn_foldReferenceGerm.continuousOn

/-- **The variation of the germ in its amplitude.** The derivative of `a ↦ U` is
`(s - s₁)⁻¹ e + (2 a / (s - s₁)²) h`. -/
theorem hasDerivAt_foldReferenceGerm_amplitude :
    HasDerivAt (fun a ↦ foldReferenceGerm a s₁ e h s)
      ((s - s₁)⁻¹ • e + (2 * a / (s - s₁) ^ 2) • h) a := by
  have hβ : HasDerivAt (fun a ↦ a / (s - s₁)) (s - s₁)⁻¹ a := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id a).mul_const (s - s₁)⁻¹
  convert (hβ.smul_const e).add ((hβ.pow 2).smul_const h) using 1
  · funext x
    rfl
  · congr 2
    generalize s - s₁ = x
    norm_num
    ring

/-! ### The residual of the fold reference germ -/

section GermResidual

variable {ι : E →L[ℝ] F} {A : E →ₗ[ℝ] F} {n : E → F} {Q : E →L[ℝ] E →L[ℝ] F} {κ : ℝ}

/-- **The residual of the fold reference germ.** Let `A e = 0`, let `h` solve the homological
equation `A h + Q(e, e) = κ ι e`, and let `n(x) = Q(x, x) + O(‖x‖³)` near `0`. The residual
`ι U' + A U + n(U)` of the germ `U` with amplitude `a / (s - t)` is
`(a (κ a - 1) / (s - t)²) ι e + O(s⁻³)`, uniformly for origins `t` near `s₁`. -/
theorem isBigO_residual_foldReferenceGerm_sub_smul (hAe : A e = 0) (hAh : A h + Q e e = κ • ι e)
    (hn : (fun x ↦ n x - Q x x) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3) (a s₁ : ℝ) :
    (fun p : ℝ × ℝ ↦ ι (deriv (foldReferenceGerm a p.2 e h) p.1) +
        A (foldReferenceGerm a p.2 e h p.1) + n (foldReferenceGerm a p.2 e h p.1) -
          (a * (κ * a - 1) / (p.1 - p.2) ^ 2) • ι e) =O[atTop ×ˢ 𝓝 s₁]
      fun p ↦ (p.1 ^ 3)⁻¹ := by
  have hsnd : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝 s₁, p.2 ≤ s₁ + 1 :=
    tendsto_snd.eventually (eventually_le_nhds (lt_add_one s₁))
  have hx : Tendsto (fun p : ℝ × ℝ ↦ p.1 - p.2) (atTop ×ˢ 𝓝 s₁) atTop :=
    tendsto_atTop_mono' _ (hsnd.mono fun p hp ↦ by linarith)
      (tendsto_atTop_add_const_right _ (-(s₁ + 1)) tendsto_fst)
  -- Uniformly in the origin, `(s - t)⁻³ ≤ 8 s⁻³` for large `s`.
  have hinv : (fun p : ℝ × ℝ ↦ ((p.1 - p.2) ^ 3)⁻¹) =O[atTop ×ˢ 𝓝 s₁] fun p ↦ (p.1 ^ 3)⁻¹ := by
    refine IsBigO.of_bound (2 ^ 3) ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (2 * (|s₁| + 1))), hsnd]
      with p h1 h2
    have hp1 : 0 < p.1 / 2 := by linarith [abs_nonneg s₁]
    have hle : p.1 / 2 ≤ p.1 - p.2 := by linarith [le_abs_self s₁]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (pow_pos (hp1.trans_le hle) 3)),
      abs_of_pos (inv_pos.2 (pow_pos (by linarith) 3))]
    calc ((p.1 - p.2) ^ 3)⁻¹ ≤ ((p.1 / 2) ^ 3)⁻¹ :=
          inv_anti₀ (pow_pos hp1 3) (pow_le_pow_left₀ hp1.le hle 3)
      _ = 2 ^ 3 * (p.1 ^ 3)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]
  have hβ : Tendsto (fun p : ℝ × ℝ ↦ a / (p.1 - p.2)) (atTop ×ˢ 𝓝 s₁) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx
  have hpos : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝 s₁, 0 < p.1 - p.2 := hx.eventually (eventually_gt_atTop 0)
  refine ((isBigO_residual_smul_add_sq_smul_sub_smul hAe hAh hn
    (β' := fun p : ℝ × ℝ ↦ -(a / (p.1 - p.2) ^ 2)) hβ).congr' ?_ ?_).trans
      (hinv.const_mul_left (|a| ^ 3 + a ^ 2))
  · filter_upwards [hpos] with p hp
    rw [deriv_foldReferenceGerm (sub_ne_zero.1 hp.ne'), foldReferenceGerm_def]
    congr 2
    field_simp
    ring
  · filter_upwards [hpos] with p hp
    generalize p.1 - p.2 = x at hp ⊢
    simp only [abs_mul, abs_neg, abs_div, abs_pow, abs_of_pos hp]
    field_simp
    linear_combination sq_abs a

/-- **The residual of the matched fold reference germ.** If the amplitude is matched to the fold
coefficient, `κ a = 1`, the residual `ι U' + A U + n(U)` of the germ is `O(s⁻³)`. -/
theorem isBigO_residual_foldReferenceGerm (hAe : A e = 0) (hAh : A h + Q e e = κ • ι e)
    (hn : (fun x ↦ n x - Q x x) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3) (hκa : κ * a = 1) (s₁ : ℝ) :
    (fun s ↦ ι (deriv (foldReferenceGerm a s₁ e h) s) + A (foldReferenceGerm a s₁ e h s) +
        n (foldReferenceGerm a s₁ e h s)) =O[atTop] fun s ↦ (s ^ 3)⁻¹ := by
  have := (isBigO_residual_foldReferenceGerm_sub_smul hAe hAh hn a s₁).comp_tendsto
    (tendsto_id.prodMk (tendsto_const_nhds (x := s₁)))
  simpa [Function.comp_def, hκa] using this

/-- **The leading coefficient of the germ is forced.** If `ι e ≠ 0`, the residual of the fold
reference germ is `O(s⁻³)` exactly when its amplitude vanishes or is matched to the fold
coefficient, `κ a = 1`. Otherwise the leading term `(a (κ a - 1) / (s - s₁)²) ι e` of
`TauCeti.isBigO_residual_foldReferenceGerm_sub_smul` is not `O(s⁻³)`. -/
theorem isBigO_residual_foldReferenceGerm_iff (hAe : A e = 0) (hAh : A h + Q e e = κ • ι e)
    (hn : (fun x ↦ n x - Q x x) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3) (he : ι e ≠ 0) (s₁ : ℝ) :
    (fun s ↦ ι (deriv (foldReferenceGerm a s₁ e h) s) + A (foldReferenceGerm a s₁ e h s) +
        n (foldReferenceGerm a s₁ e h s)) =O[atTop] (fun s ↦ (s ^ 3)⁻¹) ↔
      a = 0 ∨ κ * a = 1 := by
  have hsub := (isBigO_residual_foldReferenceGerm_sub_smul hAe hAh hn a s₁).comp_tendsto
    (tendsto_id.prodMk (tendsto_const_nhds (x := s₁)))
  simp only [Function.comp_def, id] at hsub
  refine ⟨fun hres ↦ ?_, fun h0 ↦ hsub.congr_left fun s ↦ ?_⟩
  · by_contra hne
    rw [not_or] at hne
    have hc : a * (κ * a - 1) ≠ 0 := mul_ne_zero hne.1 (sub_ne_zero.2 hne.2)
    -- The leading term `c (s - s₁)⁻² ι e` would be `O(s⁻³)`.
    have hlead := (hres.sub hsub).congr_left fun s ↦ sub_sub_cancel _ _
    have hscalar : (fun s : ℝ ↦ ((s - s₁) ^ 2)⁻¹) =O[atTop] fun s ↦ (s ^ 3)⁻¹ := by
      refine (isBigO_const_mul_left_iff hc).mp ?_
      simpa only [div_eq_mul_inv] using
        ((tendsto_const_nhds (x := ι e)).isTheta_smul he).2.trans hlead
    have hsmall : (fun s : ℝ ↦ (s ^ 3)⁻¹) =o[atTop] fun s ↦ (s ^ 2)⁻¹ :=
      isAsymptoticScale_inv_pow_atTop.isLittleO 2
    -- `s⁻²` is of the order of `(s - s₁)⁻²`, so it would be `O(s⁻³)` as well.
    have hsq : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ (s ^ 3)⁻¹ :=
      (isTheta_inv_sub_pow_atTop s₁ 2).2.trans hscalar
    exact isLittleO_irrefl (Eventually.frequently ((eventually_ne_atTop 0).mono
      fun s hs ↦ inv_ne_zero (pow_ne_zero 2 hs))) (l := atTop) (hsq.trans_isLittleO hsmall)
  · have : a * (κ * a - 1) = 0 := by
      rcases h0 with h0 | h0 <;> simp [h0]
    simp [this]

end GermResidual

/-! ### The residual in the weighted target -/

section Weighted

variable {G : Type*} [NormedAddCommGroup G] {γ : ℝ → G} {c₀ a₀ : ℝ} {q : ℝ≥0∞}
  {ι : E →L[ℝ] F} {A : E →ₗ[ℝ] F} {n : E → F} {Q : E →L[ℝ] E →L[ℝ] F} {κ : ℝ}

/-- The residual of the fold reference germ is continuous off its origin. -/
private lemma continuousOn_residual_foldReferenceGerm (hAe : A e = 0) (hnc : Continuous n) :
    ContinuousOn (fun s ↦ ι (deriv (foldReferenceGerm a s₁ e h) s) +
      A (foldReferenceGerm a s₁ e h s) + n (foldReferenceGerm a s₁ e h s)) (Ioi s₁) := by
  have hne : ∀ s ∈ Ioi s₁, s - s₁ ≠ 0 := fun s hs ↦ sub_ne_zero.2 (ne_of_gt hs)
  have h₁ : ContinuousOn (fun s ↦ a / (s - s₁)) (Ioi s₁) :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const) hne
  have h₂ : ContinuousOn (fun s ↦ a / (s - s₁) ^ 2) (Ioi s₁) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      fun s hs ↦ pow_ne_zero 2 (hne s hs)
  have hderiv : ContinuousOn (deriv (foldReferenceGerm a s₁ e h)) (Ioi s₁) :=
    ((h₂.neg.smul continuousOn_const).add
      (((continuousOn_const.mul h₁).mul h₂.neg).smul continuousOn_const)).congr
        fun s hs ↦ deriv_foldReferenceGerm (ne_of_gt hs)
  have hA : ContinuousOn (fun s ↦ A (foldReferenceGerm a s₁ e h s)) (Ioi s₁) :=
    ((h₁.pow 2).smul (continuousOn_const (c := A h))).congr fun s _ ↦ by
      simp [foldReferenceGerm_def, map_add, map_smul, hAe]
  exact ((ι.continuous.comp_continuousOn hderiv).add hA).add
    (hnc.comp_continuousOn (continuousOn_foldReferenceGerm.mono fun _ hs ↦ ne_of_gt hs))

/-- **The residual lies in the weighted target, longitudinal weight.** Let `σ` be the tail weight
of a curve `γ` with `s⁻² = O(‖γ‖)`, such as the velocity of a trajectory with a degenerate end, so
that `σ = O(s²)`. For a matched fold reference germ, `κ a = 1`, and a continuous nonlinearity, `σ`
times the residual lies in `L^q` on every far tail `(s₀, ∞)`, `s₀ > s₁`, for `1 < q < ∞`. -/
theorem memLp_tailWeight_smul_residual_foldReferenceGerm (hAe : A e = 0)
    (hAh : A h + Q e e = κ • ι e) (hn : (fun x ↦ n x - Q x x) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3)
    (hnc : Continuous n) (hκa : κ * a = 1) (hγc : Continuous γ) (hne : ∀ s ≥ a₀, γ s ≠ 0)
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖) (hq : 1 < q) (hq' : q ≠ ∞)
    {s₀ : ℝ} (hs₀ : s₁ < s₀) :
    MemLp (fun s ↦ tailWeight γ c₀ a₀ s • (ι (deriv (foldReferenceGerm a s₁ e h) s) +
      A (foldReferenceGerm a s₁ e h s) + n (foldReferenceGerm a s₁ e h s))) q
        (volume.restrict (Ioi s₀)) :=
  memLp_tailWeight_smul_of_isBigO hγc hne
    ((continuousOn_residual_foldReferenceGerm hAe hnc).mono fun _ hs ↦ hs₀.trans_le hs) hγ
    (isBigO_residual_foldReferenceGerm hAe hAh hn hκa s₁) hq hq'

/-- **The residual lies in the weighted target, transverse weight.** Under the hypotheses of
`TauCeti.memLp_tailWeight_smul_residual_foldReferenceGerm`, `σ^{1/2}` times the residual of a
matched fold reference germ lies in `L^q` on every far tail `(s₀, ∞)`, `s₀ > s₁`, for
`1 < q < ∞`. -/
theorem memLp_sqrt_tailWeight_smul_residual_foldReferenceGerm (hAe : A e = 0)
    (hAh : A h + Q e e = κ • ι e) (hn : (fun x ↦ n x - Q x x) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3)
    (hnc : Continuous n) (hκa : κ * a = 1) (hγc : Continuous γ) (hne : ∀ s ≥ a₀, γ s ≠ 0)
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖) (hq : 1 < q) (hq' : q ≠ ∞)
    {s₀ : ℝ} (hs₀ : s₁ < s₀) :
    MemLp (fun s ↦ √(tailWeight γ c₀ a₀ s) • (ι (deriv (foldReferenceGerm a s₁ e h) s) +
      A (foldReferenceGerm a s₁ e h s) + n (foldReferenceGerm a s₁ e h s))) q
        (volume.restrict (Ioi s₀)) := by
  refine ((continuous_tailWeight hγc hne).sqrt.continuousOn.smul
    ((continuousOn_residual_foldReferenceGerm hAe hnc).mono
      fun s hs ↦ hs₀.trans_le hs)).memLp_Ioi_of_isBigO_rpow (r := -2) ?_ ?_
  · refine ((isBigO_sqrt_tailWeight hγ).smul
      (isBigO_residual_foldReferenceGerm hAe hAh hn hκa s₁)).trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [smul_eq_mul, Real.rpow_neg hs.le, Real.rpow_two]
    field_simp
  · have : 1 < q.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq').2 hq
    linarith

/-- **The amplitude of the germ is not a weighted difference.** Let `σ` be the tail weight of a
curve `γ` with `‖γ‖ = O(s⁻²)`, eventually nonzero, such as the velocity of a trajectory on its
polynomial branch. If `e ≠ 0`, the derivative `(s - s₁)⁻¹ e + (2 a / (s - s₁)²) h` of the fold
reference germ in its amplitude (`TauCeti.hasDerivAt_foldReferenceGerm_amplitude`) decays only
like `s⁻¹`, so `σ^{1/2}` times it lies in `L^q` on no tail `(s₀, ∞)`, `0 < q < ∞`. An affine chart
around the germ therefore carries the leading coefficient as a separate finite-dimensional
parameter. -/
theorem not_memLp_sqrt_tailWeight_smul_deriv_foldReferenceGerm_amplitude {γ : ℝ → E}
    (he : e ≠ 0) (hne : ∀ᶠ s in atTop, γ s ≠ 0)
    (hγ : (fun s ↦ ‖γ s‖) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) (hq : q ≠ 0) (hq' : q ≠ ∞)
    (s₀ : ℝ) :
    ¬MemLp (fun s ↦ √(tailWeight γ c₀ a₀ s) • deriv (fun a ↦ foldReferenceGerm a s₁ e h s) a) q
      (volume.restrict (Ioi s₀)) := by
  simp only [hasDerivAt_foldReferenceGerm_amplitude.deriv]
  refine not_memLp_sqrt_tailWeight_smul hne hγ (IsBigO.norm_right ?_) hq hq' s₀
  have hw : Tendsto (fun s ↦ e + (2 * a / (s - s₁)) • h) atTop (𝓝 e) := by
    have : Tendsto (fun s : ℝ ↦ 2 * a / (s - s₁)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ (-s₁) tendsto_id).congr
        fun _ ↦ (sub_eq_add_neg _ _).symm)
    simpa using tendsto_const_nhds.add (this.smul_const h)
  have h₁ : (fun s : ℝ ↦ s⁻¹) =O[atTop] fun s ↦ (s - s₁)⁻¹ := by
    simpa using (isTheta_inv_sub_pow_atTop s₁ 1).2
  refine h₁.trans ((hw.isTheta_smul he).2.congr_right fun s ↦ ?_)
  rw [smul_add, smul_smul]
  congr 2
  generalize s - s₁ = x
  ring

end Weighted

/-! ### Changes of origin -/

section Origin

open scoped ContDiff

variable {a s₁ s₂ : ℝ} {e h : E}

/-- **Changing the origin of the germ costs `O(s⁻²)`.** Two fold reference germs with the same
amplitude and different origins differ by `O(s⁻²)` at `+∞`, the order of a translation
variation. -/
theorem isBigO_foldReferenceGerm_sub :
    (fun s ↦ foldReferenceGerm a s₂ e h s - foldReferenceGerm a s₁ e h s) =O[atTop]
      fun s : ℝ ↦ (s ^ 2)⁻¹ := by
  -- with `x = (s - s₂)⁻¹` and `y = (s - s₁)⁻¹`, the difference is
  -- `a (s₂ - s₁) x y e + a² (s₂ - s₁) x y (x + y) h`
  have hx : (fun s : ℝ ↦ (s - s₂)⁻¹) =O[atTop] fun s ↦ s⁻¹ := by
    simpa using (isTheta_inv_sub_pow_atTop s₂ 1).isBigO
  have hy : (fun s : ℝ ↦ (s - s₁)⁻¹) =O[atTop] fun s ↦ s⁻¹ := by
    simpa using (isTheta_inv_sub_pow_atTop s₁ 1).isBigO
  have h₁ : (fun s ↦ (a * (s₂ - s₁) * ((s - s₂)⁻¹ * (s - s₁)⁻¹)) • e) =O[atTop]
      fun s : ℝ ↦ (s ^ 2)⁻¹ :=
    (isBigO_smul_const_self _ e fun r ↦ (norm_smul r e).le).trans
      (((hx.mul hy).const_mul_left _).congr_right fun s ↦ by ring)
  have h₂ : (fun s ↦ (a ^ 2 * (s₂ - s₁) * ((s - s₂)⁻¹ * (s - s₁)⁻¹ *
      ((s - s₂)⁻¹ + (s - s₁)⁻¹))) • h) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹ :=
    (isBigO_smul_const_self _ h fun r ↦ (norm_smul r h).le).trans
      ((((hx.mul hy).mul (hx.add hy)).const_mul_left _).trans
        ((isAsymptoticScale_inv_pow_atTop.isLittleO 2).isBigO.congr_left fun s ↦ by ring))
  refine (h₁.add h₂).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop s₁, eventually_gt_atTop s₂] with s hs₁ hs₂
  have hs₁' : s - s₁ ≠ 0 := sub_ne_zero.2 hs₁.ne'
  have hs₂' : s - s₂ ≠ 0 := sub_ne_zero.2 hs₂.ne'
  simp only [foldReferenceGerm_def]
  rw [show a * (s₂ - s₁) * ((s - s₂)⁻¹ * (s - s₁)⁻¹) = a / (s - s₂) - a / (s - s₁) by
      field_simp; ring,
    show a ^ 2 * (s₂ - s₁) * ((s - s₂)⁻¹ * (s - s₁)⁻¹ * ((s - s₂)⁻¹ + (s - s₁)⁻¹)) =
      (a / (s - s₂)) ^ 2 - (a / (s - s₁)) ^ 2 by field_simp; ring]
  module

/-- **The velocity of a change of origin is `O(s⁻³)`.** The derivative of the difference of two
fold reference germs with the same amplitude and different origins is `O(s⁻³)` at `+∞`. -/
theorem isBigO_deriv_foldReferenceGerm_sub :
    deriv (fun s ↦ foldReferenceGerm a s₂ e h s - foldReferenceGerm a s₁ e h s) =O[atTop]
      fun s : ℝ ↦ (s ^ 3)⁻¹ := by
  -- with `x = (s - s₂)⁻¹` and `y = (s - s₁)⁻¹`, the derivative is
  -- `-a (s₂ - s₁) x y (x + y) e - 2 a² (s₂ - s₁) x y (x² + x y + y²) h`
  have hx : (fun s : ℝ ↦ (s - s₂)⁻¹) =O[atTop] fun s ↦ s⁻¹ := by
    simpa using (isTheta_inv_sub_pow_atTop s₂ 1).isBigO
  have hy : (fun s : ℝ ↦ (s - s₁)⁻¹) =O[atTop] fun s ↦ s⁻¹ := by
    simpa using (isTheta_inv_sub_pow_atTop s₁ 1).isBigO
  have h₁ : (fun s ↦ (-a * (s₂ - s₁) * ((s - s₂)⁻¹ * (s - s₁)⁻¹ *
      ((s - s₂)⁻¹ + (s - s₁)⁻¹))) • e) =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹ :=
    (isBigO_smul_const_self _ e fun r ↦ (norm_smul r e).le).trans
      ((((hx.mul hy).mul (hx.add hy)).const_mul_left _).congr_right fun s ↦ by ring)
  have h₂ : (fun s ↦ (-2 * a ^ 2 * (s₂ - s₁) * ((s - s₂)⁻¹ * (s - s₁)⁻¹ *
      ((s - s₂)⁻¹ * (s - s₂)⁻¹ + (s - s₂)⁻¹ * (s - s₁)⁻¹ + (s - s₁)⁻¹ * (s - s₁)⁻¹))) • h)
      =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹ := by
    refine (isBigO_smul_const_self _ h fun r ↦ (norm_smul r h).le).trans
      ((((hx.mul hy).mul (((hx.mul hx).add (hx.mul hy)).add (hy.mul hy))).const_mul_left
        _).trans ?_)
    refine ((isAsymptoticScale_inv_pow_atTop.isLittleO 3).isBigO.congr_left fun s ↦ ?_)
    ring
  refine (h₁.add h₂).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop s₁, eventually_gt_atTop s₂] with s hs₁ hs₂
  have hs₁' : s - s₁ ≠ 0 := sub_ne_zero.2 hs₁.ne'
  have hs₂' : s - s₂ ≠ 0 := sub_ne_zero.2 hs₂.ne'
  rw [show deriv (fun s ↦ foldReferenceGerm a s₂ e h s - foldReferenceGerm a s₁ e h s) s = _ from
    ((hasDerivAt_foldReferenceGerm hs₂.ne').sub (hasDerivAt_foldReferenceGerm hs₁.ne')).deriv]
  rw [show -a * (s₂ - s₁) * ((s - s₂)⁻¹ * (s - s₁)⁻¹ * ((s - s₂)⁻¹ + (s - s₁)⁻¹)) =
      -(a / (s - s₂) ^ 2) - -(a / (s - s₁) ^ 2) by field_simp; ring,
    show -2 * a ^ 2 * (s₂ - s₁) * ((s - s₂)⁻¹ * (s - s₁)⁻¹ *
      ((s - s₂)⁻¹ * (s - s₂)⁻¹ + (s - s₂)⁻¹ * (s - s₁)⁻¹ + (s - s₁)⁻¹ * (s - s₁)⁻¹)) =
      2 * (a / (s - s₂)) * -(a / (s - s₂) ^ 2) - 2 * (a / (s - s₁)) * -(a / (s - s₁) ^ 2) by
      field_simp; ring]
  module

/-- **A smooth cut-off of a change of origin.** For `b > max s₁ s₂`, the difference of the fold
reference germs with origins `s₂` and `s₁`, multiplied by the smooth transition
`Real.smoothTransition (s - b)`, is smooth on the whole line, vanishes on `(-∞, b]` and equals the
difference on `[b + 1, ∞)`. -/
theorem exists_contDiff_eq_foldReferenceGerm_sub {b : ℝ} (hb : max s₁ s₂ < b) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ (∀ s ≤ b, f s = 0) ∧
      ∀ s ≥ b + 1, f s = foldReferenceGerm a s₂ e h s - foldReferenceGerm a s₁ e h s := by
  have hU (c : ℝ) (hc : c ≤ max s₁ s₂) :
      ContDiffOn ℝ ∞ (foldReferenceGerm a c e h) (Ioi (max s₁ s₂)) :=
    contDiffOn_foldReferenceGerm.mono fun s hs ↦ (hc.trans_lt hs).ne'
  have hψ : ContDiff ℝ ∞ fun s ↦ Real.smoothTransition (s - b) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hsupp : tsupport (fun s ↦ Real.smoothTransition (s - b)) ⊆ Ioi (max s₁ s₂) :=
    (closure_minimal (fun s hs ↦ not_lt.1 fun hsb ↦
      Function.mem_support.1 hs (Real.smoothTransition.zero_of_nonpos (by linarith)))
        isClosed_Ici).trans
        fun s hs ↦ hb.trans_le hs
  refine ⟨fun s ↦ Real.smoothTransition (s - b) •
      (foldReferenceGerm a s₂ e h s - foldReferenceGerm a s₁ e h s),
    ContDiffOn.contDiff_smul_of_tsupport_subset
      ((hU s₂ (le_max_right _ _)).sub (hU s₁ (le_max_left _ _))) isOpen_Ioi hψ.contDiffOn hsupp,
    fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  · dsimp only
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]

end Origin

/-! ### Changes of origin in the weighted space -/

section WeightedOrigin

open scoped ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q : ℝ≥0∞) [Fact (1 ≤ q)]

namespace DegenerateEndWeight

/-- **A change of origin of the germ lies in `W_u`.** Let the velocity `v` of a trajectory be
smooth and never vanish, with the fold estimates `s⁻² = O(‖v s‖)` and `v' = O(s⁻³)` at `+∞`, and
take its weight data `TauCeti.DegenerateEndWeight.ofVelocity`. Let `f` be a smooth section that
vanishes on `(-∞, b)` and agrees at `+∞` with the difference of the fold reference germs with
origins `s₂` and `s₁`, such as the cut-off of `TauCeti.exists_contDiff_eq_foldReferenceGerm_sub`.
Then, for `1 < q < ∞`, there is an element of `W_u` whose components are the classes of
`σ^{1/2} f`, `(σ^{1/2} f)'` and `σ (Π_L f)'`. So, on the tail, affine charts around reference germs
that differ only in their origin differ by a translation by an element of the weighted difference
space. -/
theorem exists_mem_weightedSobolev_of_eventuallyEq_foldReferenceGerm_sub
    (hq : 1 < q) (hq' : q ≠ ⊤) {v : ℝ → H} {c₀ a₀ : ℝ} (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c₀)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) {a s₁ s₂ b : ℝ} {e h : H} {f : ℝ → H}
    (hf : ContDiff ℝ ∞ f) (hfb : ∀ s < b, f s = 0)
    (hfU : f =ᶠ[atTop] fun s ↦ foldReferenceGerm a s₂ e h s - foldReferenceGerm a s₁ e h s) :
    ∃ x ∈ (ofVelocity v c₀ a₀ hv hne hc).weightedSobolev q,
      x 0 =ᵐ[volume] (fun s ↦ √(tailWeight v c₀ a₀ s) • f s) ∧
      x 1 =ᵐ[volume] (deriv fun s ↦ √(tailWeight v c₀ a₀ s) • f s) ∧
      x 2 =ᵐ[volume] fun s ↦
        tailWeight v c₀ a₀ s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (f s)) s := by
  -- the derivatives agree on the open tail where `f` is the difference of the germs
  obtain ⟨T, hT⟩ := eventually_atTop.1 hfU
  have hderiv : deriv f =ᶠ[atTop]
      deriv fun s ↦ foldReferenceGerm a s₂ e h s - foldReferenceGerm a s₁ e h s :=
    (eventually_gt_atTop T).mono fun s hs ↦
      (show f =ᶠ[𝓝 s] fun s ↦ foldReferenceGerm a s₂ e h s - foldReferenceGerm a s₁ e h s from
        Filter.eventually_of_mem (Ioi_mem_nhds hs) fun r hr ↦ hT r (le_of_lt hr)).deriv_eq
  exact exists_mem_weightedSobolev_ofVelocity q hq hq' hv hne hc hfold hfold' hf hfb
    (isBigO_foldReferenceGerm_sub.congr' hfU.symm EventuallyEq.rfl)
    (isBigO_deriv_foldReferenceGerm_sub.congr' hderiv.symm EventuallyEq.rfl)

end DegenerateEndWeight

end WeightedOrigin

/-! ### The residual in `L_u` -/

section WeightedTarget

open scoped ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {q : ℝ≥0∞}
  {ι : E →L[ℝ] H} {A : E →ₗ[ℝ] H} {n : E → H} {Q : E →L[ℝ] E →L[ℝ] H} {κ a s₁ : ℝ} {e h : E}

namespace DegenerateEndWeight

/-- **The residual of the germ on a tail, transverse weight.** Let the velocity `v` of a trajectory
be smooth and never vanish, with the fold estimate `s⁻² = O(‖v s‖)` at `+∞`, and take its weight
data `TauCeti.DegenerateEndWeight.ofVelocity`. For a matched fold reference germ, `κ a = 1`, and a
continuous nonlinearity, let `r = ι U' + A U + n(U)` be the residual of the germ `U`, restricted to
a far tail `(s₀, ∞)`, `s₀ > s₁`, and extended by zero. Then `σ^{1/2} r` lies in `L^q` for
`1 < q < ∞`. With
`TauCeti.DegenerateEndWeight.memLp_weight_smul_proj_indicator_residual_foldReferenceGerm`, this
makes `r` an element of `L_u`, `TauCeti.DegenerateEndWeight.ofMemLp`, when `H` is complete. -/
theorem memLp_sqrt_weight_smul_indicator_residual_foldReferenceGerm (hAe : A e = 0)
    (hAh : A h + Q e e = κ • ι e) (hn : (fun x ↦ n x - Q x x) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3)
    (hnc : Continuous n) (hκa : κ * a = 1) {v : ℝ → H} {c₀ a₀ : ℝ} (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c₀)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖) (hq : 1 < q) (hq' : q ≠ ⊤)
    {s₀ : ℝ} (hs₀ : s₁ < s₀) :
    MemLp (fun s ↦ √((ofVelocity v c₀ a₀ hv hne hc).weight s) • (Ioi s₀).indicator (fun s ↦
      ι (deriv (foldReferenceGerm a s₁ e h) s) + A (foldReferenceGerm a s₁ e h s) +
        n (foldReferenceGerm a s₁ e h s)) s) q volume := by
  rw [ofVelocity_weight]
  exact ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2
    (memLp_sqrt_tailWeight_smul_residual_foldReferenceGerm hAe hAh hn hnc hκa hv.continuous
      (fun s _ ↦ hne s) hfold hq hq' hs₀)).ae_eq
    (.of_eq (funext fun s ↦ indicator_smul_apply _ _ _ s))

/-- **The residual of the germ on a tail, longitudinal weight.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.memLp_sqrt_weight_smul_indicator_residual_foldReferenceGerm`, `σ Π_L r`
lies in `L^q` for `1 < q < ∞`, where `r` is the residual of the germ on the tail `(s₀, ∞)` extended
by zero: the longitudinal projections have norm at most one, and `σ r` lies in `L^q`. -/
theorem memLp_weight_smul_proj_indicator_residual_foldReferenceGerm (hAe : A e = 0)
    (hAh : A h + Q e e = κ • ι e) (hn : (fun x ↦ n x - Q x x) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3)
    (hnc : Continuous n) (hκa : κ * a = 1) {v : ℝ → H} {c₀ a₀ : ℝ} (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c₀)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖) (hq : 1 < q) (hq' : q ≠ ⊤)
    {s₀ : ℝ} (hs₀ : s₁ < s₀) :
    MemLp (fun s ↦ (ofVelocity v c₀ a₀ hv hne hc).weight s • (ofVelocity v c₀ a₀ hv hne hc).proj s
      ((Ioi s₀).indicator (fun s ↦ ι (deriv (foldReferenceGerm a s₁ e h) s) +
        A (foldReferenceGerm a s₁ e h s) + n (foldReferenceGerm a s₁ e h s)) s)) q volume := by
  set r : ℝ → H := fun s ↦ ι (deriv (foldReferenceGerm a s₁ e h) s) +
    A (foldReferenceGerm a s₁ e h s) + n (foldReferenceGerm a s₁ e h s)
  have g₁ : MemLp (fun s ↦ tailWeight v c₀ a₀ s • (Ioi s₀).indicator r s) q volume :=
    ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2
      (memLp_tailWeight_smul_residual_foldReferenceGerm hAe hAh hn hnc hκa hv.continuous
        (fun s _ ↦ hne s) hfold hq hq' hs₀)).ae_eq
      (.of_eq (funext fun s ↦ indicator_smul_apply _ _ _ s))
  have hrm : AEStronglyMeasurable ((Ioi s₀).indicator r) volume :=
    (ofVelocity v c₀ a₀ hv hne hc).aestronglyMeasurable_of_sqrt_weight_smul
      (memLp_sqrt_weight_smul_indicator_residual_foldReferenceGerm hAe hAh hn hnc hκa hv hne hc
        hfold hq hq' hs₀).aestronglyMeasurable
  -- the longitudinal projections have norm at most one
  refine g₁.of_le ((ofVelocity v c₀ a₀ hv hne hc).aestronglyMeasurable_weight_smul_proj hrm)
    (ae_of_all _ fun s ↦ ?_)
  rw [ofVelocity_weight, ofVelocity_proj, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left ((ℝ ∙ v s).norm_starProjection_apply_le _) (norm_nonneg _)

end DegenerateEndWeight

end WeightedTarget

end TauCeti
