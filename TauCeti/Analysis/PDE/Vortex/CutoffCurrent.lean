/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
public import TauCeti.Analysis.PDE.Vortex.Flux.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.Vortex.ModulusBound
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# The cutoff current of a plane vortex

Let `x` be a plane vortex: in the coordinates of `TauCeti.Vortex.equation`, the connection is
`a = i b` with `b = b₁ ds + b₂ dt` (`TauCeti.Vortex.connectionForm`) and the section is
`α = 2 (p + i q)`. Its cutoff current `Θ = i F_a + d(χ(|α|²) τ)`
(`TauCeti.SeibergWitten.cutoffCurrent`) is the current whose slices along the normal discs of a
pseudoholomorphic curve locate the branches of the limiting curve in Taubes's analysis of
large-parameter Seiberg–Witten solutions, where the solutions converge, after dilation, to plane
vortices. This file computes it for a plane vortex and shows that it is a nonnegative density with
compact support whose harmonic moments are those of the counting measure of the zeros.

* **On the frame `(1, i)`.** A vortex is holomorphic, `∂bar_a α = 0`
  (`TauCeti.Vortex.covariantDBar_connectionForm_eq_zero`), so with `s = |α|²`
  `Θ(1, i) = (1 - χ(s)) (1 - s) / 8 + 2 χ'(s) |∇₁ α|²`
  (`TauCeti.Vortex.cutoffCurrent_connectionForm_apply_one_I`). This is nonnegative for a
  nondecreasing cutoff vanishing near `0` and equal to `1` above a threshold, because `|α| ≤ 1`
  (`TauCeti.Vortex.cutoffCurrent_connectionForm_apply_one_I_nonneg`). By the modulus-potential
  decomposition `χ(s) τ = d^c H(s)` with `H(s) = ∫₁ˢ χ(t) / t dt`, also
  `Θ(1, i) = (1 - s) / 8 + Δ(H ∘ s) / 2`
  (`TauCeti.Vortex.cutoffCurrent_connectionForm_apply_one_I_eq_add_laplacian`).
* **Compact support.** If `χ = 1` on `(c, ∞)` with `c < 1`, then `Θ` vanishes where `s > c`
  (`TauCeti.Vortex.cutoffCurrent_connectionForm_eq_zero_of_lt`), a neighbourhood of infinity
  when `|α| → 1` there (`TauCeti.Vortex.hasCompactSupport_cutoffCurrent_connectionForm`); in
  particular `Θ(1, i)` is integrable
  (`TauCeti.Vortex.integrable_cutoffCurrent_connectionForm_apply_one_I`). For a vortex with the
  degree-`m` end framing, the support lies within a distance depending only on `m` and `c` of the
  zeros (`TauCeti.Vortex.exists_mem_norm_sub_lt_of_cutoffCurrent_ne_zero`).
* **Moments.** For a smooth harmonic weight `g`, `∫ g Θ(1, i) = 2π ∑_{a ∈ D} g(a)`, where `D` is
  the zero divisor (`TauCeti.Vortex.integral_mul_cutoffCurrent_connectionForm_eq`). Against a
  cutoff `ψ` equal to `1` on a disc outside which `s > c`, Green's identity moves the term
  `Δ(H ∘ s) / 2` onto `Δ(ψ g)`, which vanishes where `ψ = 1`; elsewhere `H(s) = log s`
  (`TauCeti.SeibergWitten.modulusPotential_eq_log`), and the distributional scalar equation
  `Δ log |α|² = (|α|² - 1) / 4 + 4π ∑_{a ∈ D} δ_a`
  (`TauCeti.Vortex.integral_laplacian_mul_log_normSq_of_eq_one`) cancels the curvature term
  against the zeros. With `g = 1` this is the flux `∫ Θ(1, i) = 2π |D|`
  (`TauCeti.Vortex.integral_cutoffCurrent_connectionForm_apply_one_I`), and every complex
  polynomial weight follows (`TauCeti.Vortex.integral_cutoffCurrent_connectionForm_smul_eval_eq`).

The curvature `i F_a` has the same holomorphic moments
(`TauCeti.Vortex.integral_curvature_smul_eval_eq`), but its density `(1 - |α|²) / 8` is not
compactly supported, and it differs from `Θ` by the exact form `d(χ(|α|²) τ)`, which is of size
one on the cores of the vortex.

## Main definitions

* `TauCeti.Vortex.connectionForm x`: the real connection form `b₁ ds + b₂ dt` of a plane field.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial Real Complex InnerProductSpace Laplacian
open scoped ContDiff

namespace TauCeti.Vortex

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}

/-! ### The connection form of a plane field -/

/-- The real connection form `b = b₁ ds + b₂ dt` of a plane field `x = (b₁, b₂, p, q)`, whose
connection is `a = i b`. -/
def connectionForm (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (x z 0 • reCLM + x z 1 • imCLM)

@[simp]
theorem connectionForm_apply (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z v : ℂ) :
    connectionForm x z (fun _ ↦ v) = x z 0 * v.re + x z 1 * v.im := by
  simp [connectionForm]

theorem contDiff_connectionForm {n : WithTop ℕ∞} (hx : ContDiff ℝ n x) :
    ContDiff ℝ n (connectionForm x) := by
  have hc (i : Fin 4) : ContDiff ℝ n fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp (((hc 0).smul contDiff_const).add ((hc 1).smul contDiff_const))

/-- The covariant derivative of the section for the connection form is the plane covariant
derivative `TauCeti.Vortex.covariantDerivative`. -/
theorem covariantDeriv_connectionForm (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z v : ℂ) :
    SeibergWitten.covariantDeriv (connectionForm x) (sectionValue x) z v =
      covariantDerivative x z v := by
  rw [SeibergWitten.covariantDeriv_apply, covariantDerivative_apply, connectionForm_apply,
    real_smul, smul_eq_mul]
  ring

/-- The exterior derivative of the connection form on the frame `(1, i)` is the curvature
coefficient: `db(1, i) = ∂₁ b₂ - ∂₂ b₁`. -/
theorem extDeriv_connectionForm_apply_one_I (hx : DifferentiableAt ℝ x z) :
    extDeriv (connectionForm x) z ![1, I] = curvature x z := by
  have hc (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ x w i) z := differentiableAt_euclidean.1 hx i
  have hb : DifferentiableAt ℝ (connectionForm x) z :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
      (0 : Fin 1)).differentiableAt.comp z (((hc 0).smul_const _).add ((hc 1).smul_const _))
  rw [extDeriv_apply_pair_of_differentiableAt hb]
  simp only [connectionForm_apply, one_re, one_im, I_re, I_im, mul_one, mul_zero, add_zero,
    zero_add]
  rw [curvature_apply]

/-! ### The cutoff current of a vortex on the frame `(1, i)` -/

/-- A vortex is holomorphic: `∂bar_a α = 0` for the complex structure of `ℂ`, where the
holomorphicity rows of the vortex equation hold. -/
theorem covariantDBar_connectionForm_eq_zero (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) (h₁ : equation x z 1 = 0)
    (h₂ : equation x z 2 = 0) :
    SeibergWitten.covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) (connectionForm x)
      (sectionValue x) z = 0 := by
  ext v
  rw [SeibergWitten.covariantDBar_apply, AlmostComplexStructure.ofComplexModule_apply,
    smul_eq_mul, covariantDeriv_connectionForm, covariantDeriv_connectionForm,
    covariantDerivative_eq_mul_of_equation_eq_zero hp hq h₁ h₂ v,
    covariantDerivative_eq_mul_of_equation_eq_zero hp hq h₁ h₂ (I * v)]
  simp only [zero_apply]
  linear_combination (v * covariantDerivative x z 1 / 2) * I_sq

variable {χ : ℝ → ℝ}

/-- **The cutoff current of a vortex on `(1, i)`.** With `s = |α|²`,
`Θ(1, i) = (1 - χ(s)) (1 - s) / 8 + 2 χ'(s) |∇₁ α|²`. -/
theorem cutoffCurrent_connectionForm_apply_one_I (hx : ContDiff ℝ 2 x) (hsol : equation x z = 0)
    (hχ : DifferentiableAt ℝ χ (4 * (x z 2 ^ 2 + x z 3 ^ 2))) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] =
      (1 - χ (4 * (x z 2 ^ 2 + x z 3 ^ 2))) * ((1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8) +
        2 * deriv χ (4 * (x z 2 ^ 2 + x z 3 ^ 2)) * ‖covariantDerivative x z 1‖ ^ 2 := by
  have hc (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hdx : DifferentiableAt ℝ x z := hx.differentiable (by norm_num) z
  have hpd := (hc 2).differentiable (by norm_num) z
  have hqd := (hc 3).differentiable (by norm_num) z
  have h := SeibergWitten.cutoffCurrent_apply_pair_apply (AlmostComplexStructure.ofComplexModule ℂ)
    (contDiff_sectionValue (hc 2) (hc 3)).contDiffAt
    ((contDiff_connectionForm hx).differentiable (by norm_num) z)
    (by rwa [normSq_sectionValue]) hχ₀ 1
  rw [AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul, mul_one,
    covariantDBar_connectionForm_eq_zero hpd hqd (by simp [hsol]) (by simp [hsol]),
    extDeriv_connectionForm_apply_one_I hdx, curvature_apply,
    curvature_eq_of_equation_eq_zero hsol, covariantDeriv_connectionForm,
    normSq_sectionValue] at h
  rw [h]
  simp only [zero_apply, sub_zero, norm_zero]
  ring

/-- **The cutoff current of a vortex is nonnegative on `(1, i)`**, for a nondecreasing
differentiable cutoff vanishing near `0` and equal to `1` on `(c, ∞)`: `|α| ≤ 1`, `χ ≤ 1` and
`χ' ≥ 0`. -/
theorem cutoffCurrent_connectionForm_apply_one_I_nonneg (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hχ : Differentiable ℝ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχm : Monotone χ) {c : ℝ}
    (hχ₁ : EqOn χ 1 (Ioi c)) (z : ℂ) :
    0 ≤ SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] := by
  set s := 4 * (x z 2 ^ 2 + x z 3 ^ 2)
  have hs : s ≤ 1 :=
    normSq_le_one_of_tendsto ((contDiff_piLp 2).1 hx 2) ((contDiff_piLp 2).1 hx 3) hsol hlim z
  have hχs : χ s ≤ 1 := (hχm (le_max_left s (c + 1))).trans_eq
    (hχ₁ (show c < max s (c + 1) by simp))
  rw [cutoffCurrent_connectionForm_apply_one_I hx (hsol z) (hχ _) hχ₀]
  have := hχm.deriv_nonneg (x := s)
  have : 0 ≤ (1 - χ s) * ((1 - s) / 8) := mul_nonneg (by linarith) (by linarith)
  positivity

/-- The modulus potential `H(|α|²)` of a `C²` field is `C²`, for a `C¹` cutoff vanishing near
`0`. -/
private theorem contDiff_modulusPotential_normSq_sectionValue (hx : ContDiff ℝ 2 x)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    ContDiff ℝ 2 fun w ↦ SeibergWitten.modulusPotential χ (normSq (sectionValue x w)) := by
  have hc (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  exact (SeibergWitten.contDiff_modulusPotential_of_contDiff (n := 1) hχ hχ₀).comp
    (by simpa [normSq_sectionValue] using contDiff_const.mul (((hc 2).pow 2).add ((hc 3).pow 2)) :
      ContDiff ℝ 2 fun w ↦ normSq (sectionValue x w))

/-- **The cutoff current of a vortex as a Laplacian.** With `s = |α|²` and the modulus potential
`H(s) = ∫₁ˢ χ(t) / t dt`, `Θ(1, i) = (1 - s) / 8 + Δ(H ∘ s) / 2`: since `∂bar_a α = 0`, the cutoff
phase form is `d^c H(s)`, and `d d^c f (1, i) = Δ f / 2` on the plane. -/
theorem cutoffCurrent_connectionForm_apply_one_I_eq_add_laplacian (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (z : ℂ) :
    SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] =
      (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8 +
        2⁻¹ * Δ (fun w ↦ SeibergWitten.modulusPotential χ (normSq (sectionValue x w))) z := by
  set J := AlmostComplexStructure.ofComplexModule ℂ
  set F : ℂ → ℝ := fun w ↦ SeibergWitten.modulusPotential χ (normSq (sectionValue x w))
  have hc (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hα : ContDiff ℝ 2 (sectionValue x) := contDiff_sectionValue (hc 2) (hc 3)
  have hF : ContDiff ℝ 2 F := contDiff_modulusPotential_normSq_sectionValue hx hχ hχ₀
  -- Since `∂bar_a α = 0`, the cutoff phase form is the twisted differential of `H ∘ s`.
  have hτ : SeibergWitten.cutoffPhaseForm χ (connectionForm x) (sectionValue x) =
      J.twistedDifferential F := by
    funext w
    have hdbar := covariantDBar_connectionForm_eq_zero ((hc 2).differentiable (by norm_num) w)
      ((hc 3).differentiable (by norm_num) w) (by simp [hsol w]) (by simp [hsol w])
    rw [SeibergWitten.cutoffPhaseForm_eq_twistedDifferential_add J
      (SeibergWitten.hasDerivAt_modulusPotential hχ.continuous hχ₀ _) hχ₀.self_of_nhds
      (hα.differentiable (by norm_num) w)]
    have hE : SeibergWitten.cutoffDBarForm J χ (connectionForm x) (sectionValue x) w = 0 := by
      ext v
      rw [SeibergWitten.cutoffDBarForm_apply, hdbar]
      simp
    rw [hE, add_zero]
  -- On the plane, `d d^c F (1, i) = Δ F / 2`.
  have hΔ := J.laplacian_comp_add_re_smul_add_im_smul hF 0 1 z
  have hz (w : ℂ) : (0 : ℂ) + w.re • (1 : ℂ) + w.im • I = w := by
    simp [Complex.re_add_im]
  simp only [J, AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul, mul_one] at hΔ
  simp only [hz] at hΔ
  have hcurv := curvature_eq_of_equation_eq_zero (hsol z)
  rw [SeibergWitten.cutoffCurrent_apply, sub_apply, hτ,
    extDeriv_connectionForm_apply_one_I (hx.differentiable (by norm_num) z), curvature_apply,
    hcurv]
  simp only [J] at hΔ ⊢
  linarith

/-! ### Compact support and the moments of the cutoff current -/

/-- The cutoff current vanishes where `|α|² > c`, if `χ = 1` on `(c, ∞)`. -/
theorem cutoffCurrent_connectionForm_eq_zero_of_lt (hx : ContDiff ℝ 2 x) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    {c : ℝ} (hχ₁ : EqOn χ 1 (Ioi c)) (hz : c < 4 * (x z 2 ^ 2 + x z 3 ^ 2)) :
    SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z = 0 := by
  have hc (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  rw [← normSq_sectionValue] at hz
  refine SeibergWitten.cutoffCurrent_eq_zero (contDiff_sectionValue (hc 2) (hc 3)).contDiffAt
    (fun h ↦ ?_) (eventuallyEq_of_mem (Ioi_mem_nhds hz) hχ₁)
  rw [h, map_zero] at hz
  exact (nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχ₁).not_gt hz

/-- **The support of the cutoff current lies near the zeros.** Let `x` be a smooth plane vortex
with the degree-`m` end framing and zero divisor `D`, and let `χ` vanish near `0` and equal `1` on
`(c, ∞)` with `c < 1`. A point where the cutoff current is nonzero has `|α|² ≤ c`, so it lies within
distance `√(m (16 m + 1) / (1 - c))` of a zero; the bound depends only on `m` and `c`. -/
theorem exists_mem_norm_sub_lt_of_cutoffCurrent_ne_zero (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) (D.count ·))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c))
    (hz : SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ≠ 0) :
    ∃ a ∈ D, ‖z - a‖ < √(m * (16 * m + 1) / (1 - c)) := by
  have hs : 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ c := le_of_not_gt fun h ↦
    hz (cutoffCurrent_connectionForm_eq_zero_of_lt (hx.of_le (by simp)) hχ₀ hχ₁ h)
  by_contra! h
  have := one_sub_lt_normSq_of_forall_le_norm_sub hx hsol hframe hD (C := 16 * m + 1)
    (by linarith) (sub_pos.2 hc) h
  linarith

/-- Outside a disc, `|α|² > c` for every `c < 1`, when `|α| → 1` at infinity. -/
private theorem exists_pos_forall_lt_of_tendsto
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {c : ℝ}
    (hc : c < 1) : ∃ ρ > 0, ∀ z : ℂ, ρ ≤ ‖z‖ → c < 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by
  obtain ⟨K, hK, hKs⟩ := hasBasis_cocompact.eventually_iff.1 (hlim.eventually (lt_mem_nhds hc))
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_ball 0
  refine ⟨max ρ 1, by positivity, fun z hz ↦ hKs fun hzK ↦ ?_⟩
  linarith [mem_ball_zero_iff.1 (hρ hzK), le_max_left ρ 1]

/-- **The cutoff current of a vortex has compact support**, if `χ = 1` on `(c, ∞)` with `c < 1`:
it vanishes where `|α|² > c`, which holds near infinity. -/
theorem hasCompactSupport_cutoffCurrent_connectionForm (hx : ContDiff ℝ 2 x)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) :
    HasCompactSupport (SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x)) := by
  obtain ⟨ρ, -, hρ⟩ := exists_pos_forall_lt_of_tendsto hlim hc
  exact HasCompactSupport.intro (isCompact_closedBall 0 ρ) fun z hz ↦
    cutoffCurrent_connectionForm_eq_zero_of_lt hx hχ₀ hχ₁
      (hρ z (le_of_lt (by simpa using hz)))

/-- The cutoff current of a `C²` field on `(1, i)` is continuous, for a `C¹` cutoff vanishing near
`0`. -/
theorem continuous_cutoffCurrent_connectionForm_apply_one_I (hx : ContDiff ℝ 2 x)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    Continuous fun z ↦
      SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] :=
  have hc (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  (continuous_eval_const _).comp (SeibergWitten.contDiff_cutoffCurrent (m := 0) (n := 1)
    (contDiff_sectionValue (hc 2) (hc 3)) (contDiff_connectionForm (hx.of_le one_le_two)) hχ hχ₀
    le_rfl).continuous

/-- The cutoff current of a `C²` vortex field on `(1, i)` is integrable, for a `C¹` cutoff vanishing
near `0` and equal to `1` on `(c, ∞)` with `c < 1`, when `|α| → 1` at infinity. -/
theorem integrable_cutoffCurrent_connectionForm_apply_one_I (hx : ContDiff ℝ 2 x)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) :
    Integrable fun z ↦
      SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] :=
  (continuous_cutoffCurrent_connectionForm_apply_one_I hx hχ hχ₀).integrable_of_hasCompactSupport
    ((hasCompactSupport_cutoffCurrent_connectionForm hx hlim hχ₀ hc hχ₁).mono fun z hz h ↦
      hz (by simp [h]))

/-- **The cutoff current of a vortex against a test function.** For a smooth compactly supported
`φ`, with `s = |α|²` and `H` the modulus potential,
`∫ φ Θ(1, i) = ∫ φ (1 - s) / 8 + (1 / 2) ∫ Δφ H(s)`, by Green's identity. -/
private theorem integral_mul_cutoffCurrent_connectionForm_eq_add (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ z, φ z * SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] =
      (∫ z, φ z * ((1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8)) +
        2⁻¹ * ∫ z, Δ φ z * SeibergWitten.modulusPotential χ (normSq (sectionValue x z)) := by
  have hci (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hF := contDiff_modulusPotential_normSq_sectionValue hx hχ hχ₀
  have hs : Continuous fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by
    have := (hci 2).continuous
    have := (hci 3).continuous
    fun_prop
  have hint₁ : Integrable fun z ↦ φ z * ((1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8) :=
    (hφ.continuous.mul ((continuous_const.sub hs).div_const _)).integrable_of_hasCompactSupport
      hφc.mul_right
  have hint₂ : Integrable fun z ↦
      φ z * Δ (fun w ↦ SeibergWitten.modulusPotential χ (normSq (sectionValue x w))) z :=
    (hφ.continuous.mul hF.continuous_laplacian).integrable_of_hasCompactSupport hφc.mul_right
  have hgreen := (hF.contDiffOn (s := ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ))
    ).integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume)
      (⟨φ, hφ, hφc, subset_univ _⟩ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤)
  simp only [smul_eq_mul] at hgreen
  calc _ = ∫ z, (φ z * ((1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8) + 2⁻¹ *
        (φ z * Δ (fun w ↦ SeibergWitten.modulusPotential χ (normSq (sectionValue x w))) z)) :=
        integral_congr_ae (.of_forall fun z ↦ by
          rw [cutoffCurrent_connectionForm_apply_one_I_eq_add_laplacian hx hsol hχ hχ₀ z]
          ring)
    _ = _ := by
      rw [integral_add hint₁ (hint₂.const_mul 2⁻¹), integral_const_mul]
      exact congrArg _ (congrArg _ hgreen.symm)

/-- **The moments of the cutoff current of a vortex.** Let `x` be a `C²` vortex on the plane with
`|α| → 1` at infinity and zero divisor `D`, and let `χ` be a `C¹` cutoff vanishing near `0` and
equal to `1` on `(c, ∞)` with `c < 1`. For every smooth harmonic weight `g`,
`∫ g Θ(1, i) = 2π ∑_{a ∈ D} g(a)`: the normalized cutoff current `Θ(1, i) / 2π` has the same
harmonic moments as the counting measure of the zeros. -/
theorem integral_mul_cutoffCurrent_connectionForm_eq (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) {g : ℂ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hΔ : Δ g = 0) :
    ∫ z, g z * SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] =
      2 * π * (D.map g).sum := by
  have hc₀ := nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχ₁
  have hci (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  -- Outside the disc of radius `ρ`, `|α|² > c` and the cutoff current vanishes.
  obtain ⟨ρ, hρ₀, hρ⟩ := exists_pos_forall_lt_of_tendsto hlim hc
  -- A smooth cutoff `ψ` equal to `1` on the closed disc of radius `ρ`, and the test function
  -- `φ = ψ g`; since `Θ` vanishes where `ψ ≠ 1`, `∫ g Θ = ∫ φ Θ`.
  let ψ : ContDiffBump (0 : ℂ) := ⟨ρ, ρ + 1, hρ₀, by linarith⟩
  have hψ₁ (z : ℂ) (hz : ‖z‖ ≤ ρ) : ψ z = 1 :=
    ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)
  have hA : ∫ z, g z * SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z
      ![1, I] = ∫ z, ψ z * g z *
        SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] :=
    integral_congr_ae (.of_forall fun z ↦ by
      rcases le_or_gt ‖z‖ ρ with hz | hz
      · simp [hψ₁ z hz]
      · simp [cutoffCurrent_connectionForm_eq_zero_of_lt hx hχ₀ hχ₁ (hρ z hz.le)])
  -- `Δ (ψ g) = 0` where `ψ = 1`, and elsewhere `H(|α|²) = log |α|²`.
  have hE : ∫ z, Δ (fun w ↦ ψ w * g w) z *
        SeibergWitten.modulusPotential χ (normSq (sectionValue x z)) =
      ∫ z, Δ (fun w ↦ ψ w * g w) z * Real.log (4 * (x z 2 ^ 2 + x z 3 ^ 2)) :=
    integral_congr_ae (.of_forall fun z ↦ by
      dsimp only
      rcases lt_or_ge ‖z‖ ρ with hz | hz
      · have hφg : (fun w ↦ ψ w * g w) =ᶠ[𝓝 z] g := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
          simp [hψ₁ w (mem_ball_zero_iff.1 hw).le]
        simp [(laplacian_congr_nhds hφg).self_of_nhds, congrFun hΔ z]
      · rw [normSq_sectionValue,
          SeibergWitten.modulusPotential_eq_log hc hχ₁ (hρ z hz) (hc₀.trans_lt (hρ z hz))])
  -- The distributional scalar equation `Δ log |α|² = (|α|² - 1) / 4 + 4π ∑_{a ∈ D} δ_a`.
  have hfin : {z | sectionValue x z = 0}.Finite :=
    finite_setOfPred_sectionValue_eq_zero (k := 2) (by norm_num) (hci 0) (hci 1)
      ((hci 2).differentiable (by norm_num)) ((hci 3).differentiable (by norm_num))
      (fun w ↦ ⟨by simp [hsol w], by simp [hsol w]⟩) hlim
  have hzero (z : ℂ) (hz : sectionValue x z = 0) : ψ z = 1 := hψ₁ z <| le_of_not_gt fun h ↦ by
    have := hρ z h.le
    rw [← normSq_sectionValue, hz, map_zero] at this
    exact hc₀.not_gt this
  have hlog := integral_laplacian_mul_log_normSq_of_eq_one (hci 0) (hci 1) (hci 2) (hci 3) hsol
    hfin (isZeroMultiplicity_iff.1 hD) ψ.contDiff ψ.hasCompactSupport hzero hg
  have hmul : ∫ z, ψ z * g z * ((4 * (x z 2 ^ 2 + x z 3 ^ 2) - 1) / 4) =
      -2 * ∫ z, ψ z * g z * ((1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ by ring)
  have hsum : ∑ᶠ z, (D.count z : ℝ) * g z = (D.map g).sum := by
    simp_rw [← nsmul_eq_mul, Multiset.finsum_count_nsmul_eq_sum_map]
  rw [hA, integral_mul_cutoffCurrent_connectionForm_eq_add hx hsol hχ hχ₀ (ψ.contDiff.mul hg)
    ψ.hasCompactSupport.mul_right, hE, hlog, hmul, hsum]
  ring

/-- **The flux of the cutoff current of a vortex** is `2π` times the number of zeros, counted with
multiplicity: `∫ Θ(1, i) = 2π |D|`. -/
theorem integral_cutoffCurrent_connectionForm_apply_one_I (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) :
    ∫ z, SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] =
      2 * π * Multiset.card D := by
  simpa using integral_mul_cutoffCurrent_connectionForm_eq hx hsol hlim hD hχ hχ₀ hc hχ₁
    (g := fun _ ↦ 1) contDiff_const (by simp)

/-- **The holomorphic moments of the cutoff current of a vortex.** Under the hypotheses of
`TauCeti.Vortex.integral_mul_cutoffCurrent_connectionForm_eq`, for every complex polynomial `P`,
`∫ Θ(1, i) P = 2π ∑_{a ∈ D} P(a)`. -/
theorem integral_cutoffCurrent_connectionForm_smul_eval_eq (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) (P : ℂ[X]) :
    ∫ z, SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] • P.eval z =
      2 * π * (D.map fun z ↦ P.eval z).sum := by
  set Θ : ℂ → ℝ := fun z ↦
    SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] with hΘ
  have hΘc : HasCompactSupport Θ :=
    (hasCompactSupport_cutoffCurrent_connectionForm hx hlim hχ₀ hc hχ₁).mono fun z hz h ↦
      hz (by simp [hΘ, h])
  have hint : Integrable fun z ↦ Θ z • P.eval z :=
    ((continuous_cutoffCurrent_connectionForm_apply_one_I hx hχ hχ₀).smul
      P.continuous).integrable_of_hasCompactSupport hΘc.smul_right
  have hP : ContDiff ℂ ∞ fun z ↦ P.eval z := P.differentiable.contDiff
  have h2 : (2 * π * (D.map fun z ↦ P.eval z).sum : ℂ) =
      (2 * π : ℝ) • (D.map fun z ↦ P.eval z).sum := by
    rw [Complex.real_smul]
    push_cast
    ring
  -- Both sides have the same image under every real linear functional `L`, as `L ∘ P` is harmonic.
  have hL (L : ℂ →L[ℝ] ℝ) : L (∫ z, Θ z • P.eval z) = L (2 * π * (D.map fun z ↦ P.eval z).sum) := by
    have hΔ : Δ (fun z ↦ L (P.eval z)) = 0 :=
      funext fun z ↦ ((hP.contDiffAt.of_le (by simp)).harmonicAt.comp_CLM L).2.self_of_nhds
    simp only [← L.integral_comp_comm hint, h2, map_smul, map_multiset_sum, Multiset.map_map,
      Function.comp_def, smul_eq_mul]
    rw [← integral_mul_cutoffCurrent_connectionForm_eq hx hsol hlim hD hχ hχ₀ hc hχ₁
      (g := fun z ↦ L (P.eval z)) (L.contDiff.comp (hP.restrict_scalars ℝ)) hΔ]
    exact integral_congr_ae (.of_forall fun z ↦ by simp only [hΘ]; ring)
  exact Complex.ext (hL reCLM) (hL imCLM)

end TauCeti.Vortex
