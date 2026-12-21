/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Complex.ZeroMultiplicity
public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.TwistedDifferential
import TauCeti.Analysis.Complex.ContinuousLog.ArgumentPrinciple
import TauCeti.Analysis.Complex.Wirtinger.Laplacian
import TauCeti.Analysis.Complex.Wirtinger.Similarity.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.LogNormSq
import TauCeti.Analysis.PDE.SeibergWitten.HolomorphicGauge
import TauCeti.Analysis.PDE.SeibergWitten.LogModulusRatio
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Topology.Algebra.Module.LocalFactorization

/-!
# The argument principle for the cutoff current of a holomorphic pair

Let `(a, α)` be an abelian Higgs pair on the plane: an imaginary connection form `a = i b` and a
section `α : ℂ → ℂ`, holomorphic for `a`, `∂bar_a α = 0`. Its cutoff current
`Θ = i F_a + d(χ(|α|²) τ)` (`TauCeti.SeibergWitten.cutoffCurrent`) is the current whose slices
along the normal discs of a pseudoholomorphic curve locate the branches of the curve in Taubes's
analysis of large-parameter Seiberg–Witten solutions, and the moments of its slices define the
Newton polynomial whose roots are the branches. This file shows that, when `α` is in the vacuum
region `|α|² > c` outside a compact set, the harmonic moments of `Θ` on the frame `(1, i)` are
exactly those of `2π` times the counting measure of the zeros of `α`:

`∫ g Θ(1, i) = 2π ∑_{a ∈ D} g(a)`

for every smooth harmonic `g`, where `D` is the zero divisor of `α`
(`TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq`). So the slice moments of the
cutoff current of a holomorphic pair are the power sums of its zeros
(`TauCeti.SeibergWitten.integral_cutoffCurrent_apply_one_I_smul_eval_eq`), and its Newton
polynomial is `∏_{a ∈ D} (W - a)`. No curvature equation is assumed: the curvature `i F_a` enters
the current and the Laplacian of `log |α|²` with opposite signs and cancels.

Against a weight that is not harmonic the moments differ from those of the zeros by an integral
over the core region `|α|² ≤ c`, where the modulus potential `H(|α|²)` differs from `log |α|²`:

`∫ g Θ(1, i) = 2π ∑_{a ∈ D} g(a) + (1 / 2) ∫ Δg (H(|α|²) - log |α|²)`

(`TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq_add`). For the weights
`zˡ \bar z`, with `Δ (zˡ \bar z) = 4 l zˡ⁻¹`, this computes the mixed-moment errors
`Q_l - ∑_{a ∈ D} aˡ \bar a = (l / π) ∫ (H(|α|²) - log |α|²) zˡ⁻¹` of the normalized current
`Θ(1, i) / 2π` (`TauCeti.SeibergWitten.integral_cutoffCurrent_apply_one_I_smul_pow_mul_conj_eq`),
the terms that enter the equation of the Newton coefficients of the slices through
`TauCeti.eLpNorm_conjWirtingerDeriv_add_esymm_erase_le_of_newton`.

* **The zeros.** Since `∂bar_a α = ∂bar α + c α` with `c` the `(0,1)` part of `a`
  (`TauCeti.SeibergWitten.covariantDBar_ofComplexModule_apply`), the section solves a scalar
  equation `∂bar α = -c α`, so by the similarity principle it factors near each point as
  `(w - z) ^ n * v(w)` with `v` as regular as `b` and `v(z) ≠ 0`
  (`TauCeti.SeibergWitten.exists_contDiffAt_eq_pow_mul_of_covariantDBar_eq_zero`), and a
  factorization with a factor only continuous at `z` has a `Cᵏ` factor with the same exponent
  (`TauCeti.SeibergWitten.exists_contDiffAt_eq_pow_mul_of_covariantDBar_eq_zero_of_continuousAt`).
  In particular its zeros are isolated, so a section without zeros near infinity has finitely
  many.
* **`log |α|²`.** Away from the zeros, `Δ log |α|² = 2 db(1, i)`
  (`TauCeti.SeibergWitten.laplacian_log_norm_sq_eq_two_mul_extDeriv_apply_one_I`), and across
  them, as distributions, `Δ log |α|² = 2 db(1, i) + 4π ∑_{a ∈ D} δ_a`
  (`TauCeti.SeibergWitten.integral_laplacian_mul_log_norm_sq_of_covariantDBar_eq_zero`).
* **The cutoff current.** Since `∂bar_a α = 0`, the cutoff phase form is `d^c H(|α|²)` for the
  modulus potential `H` (`TauCeti.SeibergWitten.cutoffPhaseForm_eq_twistedDifferential_add`), so
  `Θ(1, i) = -db(1, i) + Δ(H ∘ |α|²) / 2`
  (`TauCeti.SeibergWitten.cutoffCurrent_apply_one_I_eq_neg_add_laplacian`).
* **The moments.** Against a cutoff `ψ` equal to `1` on a disc outside which `|α|² > c`, Green's
  identity moves `Δ(H ∘ |α|²) / 2` onto `Δ(ψ g)`, which is `Δg` where `ψ = 1`; elsewhere
  `H(s) = log s` (`TauCeti.SeibergWitten.modulusPotential_eq_log`). Writing `H(|α|²)` as
  `log |α|²` plus the core defect `H(|α|²) - log |α|²`, which is locally integrable
  (`TauCeti.locallyIntegrable_log_norm_sq`), the distributional identity for `log |α|²` cancels
  the curvature term against the zeros and leaves the integral of `Δg` against the defect.

For a plane vortex this gives the moments of its cutoff current
(`TauCeti.Vortex.integral_mul_cutoffCurrent_connectionForm_eq`).

## Main results

* `TauCeti.SeibergWitten.exists_contDiffAt_eq_pow_mul_of_covariantDBar_eq_zero`: local
  factorization of a holomorphic section at its zeros.
* `TauCeti.SeibergWitten.integral_laplacian_mul_log_norm_sq_of_covariantDBar_eq_zero`:
  `Δ log |α|² = 2 db(1, i) + 4π ∑_{a ∈ D} δ_a`.
* `TauCeti.SeibergWitten.cutoffCurrent_apply_one_I_eq_neg_add_laplacian`:
  `Θ(1, i) = -db(1, i) + Δ(H ∘ |α|²) / 2`.
* `TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq_add`: the moments of the
  cutoff current against any smooth weight, with the core correction.
* `TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq`: the harmonic moments of the
  cutoff current are those of `2π` times the counting measure of the zeros.
* `TauCeti.SeibergWitten.integral_cutoffCurrent_apply_one_I`: its flux is `2π |D|`.
* `TauCeti.SeibergWitten.integral_cutoffCurrent_apply_one_I_smul_eval_eq`: its moments against
  complex polynomials.
* `TauCeti.SeibergWitten.integral_cutoffCurrent_apply_one_I_smul_pow_mul_conj_eq`: its mixed
  moments `∫ Θ(1, i) zˡ \bar z`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Metric MeasureTheory Polynomial Set InnerProductSpace Laplacian
open scoped Topology Distributions ContDiff Real RealInnerProductSpace

namespace TauCeti.SeibergWitten

variable {b : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {α : ℂ → ℂ} {χ : ℝ → ℝ}

/-! ### The zeros of a holomorphic section -/

/-- A section holomorphic for the connection `i b` solves the scalar equation `∂bar α = -c α`,
where `c` is the `(0,1)` part of `i b`. -/
private theorem conjWirtingerDeriv_apply_one_eq_neg_mul {w : ℂ}
    (h : covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0) :
    conjWirtingerDeriv α w 1 = -connectionZeroOneForm b w 1 * α w := by
  have := covariantDBar_ofComplexModule_apply b α w 1
  rw [h, zero_apply] at this
  linear_combination -this

/-- **Local factorization of a holomorphic section.** Let `α` be differentiable and holomorphic for
the `Cᵏ` connection `i b`, `k ≥ 1`, and not identically zero. Then near every point `z`,
`α(w) = (w - z) ^ n * v(w)` for some `n` and some `v` of class `Cᵏ` at `z` with `v(z) ≠ 0`. -/
theorem exists_contDiffAt_eq_pow_mul_of_covariantDBar_eq_zero {k : ℕ∞} (hk : 1 ≤ k)
    (hb : ContDiff ℝ k b) (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    (hne : ∃ w, α w ≠ 0) (z : ℂ) :
    ∃ (n : ℕ) (v : ℂ → ℂ), ContDiffAt ℝ k v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, α w = (w - z) ^ n * v w := by
  have ha : ContDiffOn ℝ k (fun w ↦ -connectionZeroOneForm b w 1) univ :=
    (contDiffOn_connectionZeroOneForm_apply hb.contDiffOn 1).neg
  have heq (w : ℂ) (_ : w ∈ univ) :
      conjWirtingerDeriv α w 1 = -connectionZeroOneForm b w 1 * α w :=
    conjWirtingerDeriv_apply_one_eq_neg_mul (hdbar w)
  exact exists_contDiffAt_pow_mul_of_conjWirtingerDeriv_apply_one_eq_mul hk isOpen_univ ha
    hα.differentiableOn heq (mem_univ z)
    (not_eventually_eq_zero_of_conjWirtingerDeriv_apply_one_eq_mul hk isOpen_univ
      isPreconnected_univ ha hα.differentiableOn heq (by simpa using hne) (mem_univ z))

/-- **`Cᵏ` factors with a prescribed exponent.** Let `α` be differentiable and holomorphic for the
`Cᵏ` connection `i b`, `k ≥ 1`. A local factorization `α(w) = (w - z) ^ n * v(w)` with `v` only
continuous at `z` and `v(z) ≠ 0` can be replaced by one with the same exponent and a factor of
class `Cᵏ` at `z`. -/
theorem exists_contDiffAt_eq_pow_mul_of_covariantDBar_eq_zero_of_continuousAt {k : ℕ∞}
    (hk : 1 ≤ k) (hb : ContDiff ℝ k b) (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0) {z : ℂ}
    {n : ℕ} (hn : ∃ v : ℂ → ℂ, ContinuousAt v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, α w = (w - z) ^ n * v w) :
    ∃ v : ℂ → ℂ, ContDiffAt ℝ k v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, α w = (w - z) ^ n * v w :=
  exists_contDiffAt_pow_mul_of_conjWirtingerDeriv_apply_one_eq_mul_of_continuousAt hk isOpen_univ
    (contDiffOn_connectionZeroOneForm_apply hb.contDiffOn 1).neg hα.differentiableOn
    (fun w _ ↦ conjWirtingerDeriv_apply_one_eq_neg_mul (hdbar w)) (mem_univ z) hn

/-- A differentiable section holomorphic for a `C²` connection, with a zero multiplicity function,
is `C²`: near every point it is a power of `w - z` times a `C²` factor. -/
private theorem contDiff_of_isZeroMultiplicity (hb : ContDiff ℝ 2 b) (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    {n : ℂ → ℕ} (hn : IsZeroMultiplicity α n) : ContDiff ℝ 2 α :=
  contDiff_iff_contDiffAt.2 fun z ↦ by
    obtain ⟨v, hv, -, hfac⟩ := exists_contDiffAt_eq_pow_mul_of_covariantDBar_eq_zero_of_continuousAt
      (k := 2) (by norm_num) hb hα hdbar (isZeroMultiplicity_iff.1 hn z)
    have hp : ContDiffAt ℝ 2 (fun w : ℂ ↦ (w - z) ^ n z) z :=
      ((contDiffAt_id (𝕜 := ℝ)).sub contDiffAt_const).pow (n z)
    exact (hp.mul hv).congr_of_eventuallyEq hfac

/-! ### The Laplacian of `log |α|²` -/

/-- **The Laplacian of `log |α|²` off the zeros.** At a point `z` where `α` is `C²` and nonzero and
holomorphic nearby for the connection `i b`, `Δ log |α|² = 2 db(1, i)`. -/
theorem laplacian_log_norm_sq_eq_two_mul_extDeriv_apply_one_I {z : ℂ} (hα : ContDiffAt ℝ 2 α z)
    (hz : α z ≠ 0)
    (hdbar : ∀ᶠ w in 𝓝 z, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0) :
    Δ (fun w ↦ Real.log (‖α w‖ ^ 2)) z = 2 * extDeriv b z ![1, I] := by
  rw [laplacian_log_norm_sq_eq_sum_extDeriv
      AlmostComplexStructure.real_inner_ofComplexModule_ofComplexModule hα hz hdbar
      Complex.orthonormalBasisOneI,
    Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul, mul_one, I_mul_I]
  rw [ContinuousAlternatingMap.apply_vecCons_neg_right, ContinuousAlternatingMap.apply_vecCons_swap]
  ring

/-- **The distributional Laplacian of `log |α|²` for a holomorphic section.** Let `α` be
differentiable, holomorphic for a `C²` connection `i b`, with finitely many zeros and zero
multiplicities `n`. Then `Δ log |α|² = 2 db(1, i) + 4π ∑ n_z δ_z` as distributions: for every test
function `φ`, `∫ Δφ log |α|² = 2 ∫ φ db(1, i) + 4π ∑ᶠ z, n_z φ(z)`. -/
theorem integral_laplacian_mul_log_norm_sq_of_covariantDBar_eq_zero (hb : ContDiff ℝ 2 b)
    (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    {n : ℂ → ℕ} (hn : IsZeroMultiplicity α n) (hfin : {z | α z = 0}.Finite)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ)) :
    ∫ z, Δ (φ : ℂ → ℝ) z * Real.log (‖α z‖ ^ 2) =
      2 * (∫ z, φ z * extDeriv b z ![1, I]) + 4 * π * ∑ᶠ z, (n z : ℝ) * φ z := by
  have hα₂ := contDiff_of_isZeroMultiplicity hb hα hdbar hn
  have hL : Continuous fun z ↦ 2 * extDeriv b z ![1, I] :=
    continuous_const.mul ((continuous_eval_const _).comp
      (contDiff_extDeriv (r := 0) hb (by norm_num)).continuous)
  rw [integral_laplacian_mul_log_norm_sq (fun z ↦
    exists_contDiffAt_eq_pow_mul_of_covariantDBar_eq_zero_of_continuousAt (k := 2) (by norm_num) hb
      hα hdbar (isZeroMultiplicity_iff.1 hn z)) hfin hL
    (fun z hz ↦ laplacian_log_norm_sq_eq_two_mul_extDeriv_apply_one_I
      hα₂.contDiffAt hz (Eventually.of_forall hdbar)) φ, ← integral_const_mul]
  congr 2
  exact funext fun z ↦ by ring

/-! ### The cutoff current of a holomorphic section -/

/-- The modulus potential `H(|α|²)` of a `C²` section is `C²`, for a `C¹` cutoff vanishing near
`0`. -/
private theorem contDiff_modulusPotential_normSq (hα : ContDiff ℝ 2 α) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) : ContDiff ℝ 2 fun w ↦ modulusPotential χ (normSq (α w)) := by
  have hs : ContDiff ℝ 2 fun w ↦ normSq (α w) := by
    simp_rw [normSq_eq_norm_sq]
    exact (contDiff_norm_sq ℝ).comp hα
  exact (contDiff_modulusPotential_of_contDiff (n := 1) hχ hχ₀).comp hs

/-- **The cutoff current of a holomorphic section as a Laplacian.** Let `α` be `C²` and
holomorphic near `z` for the connection `i b`. With the modulus potential
`H(s) = ∫₁ˢ χ(t) / t dt`, `Θ(1, i) = -db(1, i) + Δ(H ∘ |α|²) / 2` at `z`: since `∂bar_a α = 0`, the
cutoff phase form is `d^c H(|α|²)`, and `d d^c f (1, i) = Δ f / 2` on the plane. -/
theorem cutoffCurrent_apply_one_I_eq_neg_add_laplacian (hα : ContDiff ℝ 2 α) {z : ℂ}
    (hdbar : ∀ᶠ w in 𝓝 z, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    cutoffCurrent χ b α z ![1, I] =
      -extDeriv b z ![1, I] + 2⁻¹ * Δ (fun w ↦ modulusPotential χ (normSq (α w))) z := by
  set J := AlmostComplexStructure.ofComplexModule ℂ
  set F : ℂ → ℝ := fun w ↦ modulusPotential χ (normSq (α w))
  have hF : ContDiff ℝ 2 F := contDiff_modulusPotential_normSq hα hχ hχ₀
  -- Near `z`, since `∂bar_a α = 0`, the cutoff phase form is the twisted differential of `H ∘ s`.
  have hτ : cutoffPhaseForm χ b α =ᶠ[𝓝 z] J.twistedDifferential F := by
    filter_upwards [hdbar] with w hw
    rw [cutoffPhaseForm_eq_twistedDifferential_add J
      (hasDerivAt_modulusPotential hχ.continuous hχ₀ _) hχ₀.self_of_nhds
      (hα.differentiable (by norm_num) w)]
    have hE : cutoffDBarForm J χ b α w = 0 := by
      ext v
      rw [cutoffDBarForm_apply, hw]
      simp
    rw [hE, add_zero]
  -- On the plane, `d d^c F (1, i) = Δ F / 2`.
  have hΔ := J.laplacian_comp_add_re_smul_add_im_smul hF 0 1 z
  have hz (w : ℂ) : (0 : ℂ) + w.re • (1 : ℂ) + w.im • I = w := by
    simp [Complex.re_add_im]
  simp only [J, AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul, mul_one] at hΔ
  simp only [hz] at hΔ
  rw [cutoffCurrent_apply, sub_apply, hτ.extDeriv_eq]
  simp only [J] at hΔ ⊢
  linarith

/-- A property holding near infinity holds outside a disc of positive radius. -/
private theorem exists_pos_forall_lt_of_eventually {c : ℝ}
    (hvac : ∀ᶠ z in cocompact ℂ, c < normSq (α z)) :
    ∃ ρ > 0, ∀ z : ℂ, ρ ≤ ‖z‖ → c < normSq (α z) := by
  obtain ⟨K, hK, hKs⟩ := hasBasis_cocompact.eventually_iff.1 hvac
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_ball 0
  refine ⟨max ρ 1, by positivity, fun z hz ↦ hKs fun hzK ↦ ?_⟩
  linarith [mem_ball_zero_iff.1 (hρ hzK), le_max_left ρ 1]

/-- **The cutoff current against a test function.** For a holomorphic `C²` section and a smooth
compactly supported `φ`, `∫ φ Θ(1, i) = -∫ φ db(1, i) + (1 / 2) ∫ Δφ H(|α|²)`, by Green's
identity. -/
private theorem integral_mul_cutoffCurrent_apply_one_I_eq_neg_add (hα : ContDiff ℝ 2 α)
    (hb : ContDiff ℝ 1 b)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ z, φ z * cutoffCurrent χ b α z ![1, I] =
      -(∫ z, φ z * extDeriv b z ![1, I]) +
        2⁻¹ * ∫ z, Δ φ z * modulusPotential χ (normSq (α z)) := by
  have hF := contDiff_modulusPotential_normSq hα hχ hχ₀
  have hdb : Continuous fun z ↦ extDeriv b z ![1, I] :=
    (continuous_eval_const _).comp (contDiff_extDeriv (r := 0) hb (by norm_num)).continuous
  have hint₁ : Integrable fun z ↦ φ z * extDeriv b z ![1, I] :=
    (hφ.continuous.mul hdb).integrable_of_hasCompactSupport hφc.mul_right
  have hint₂ : Integrable fun z ↦
      φ z * Δ (fun w ↦ modulusPotential χ (normSq (α w))) z :=
    (hφ.continuous.mul hF.continuous_laplacian).integrable_of_hasCompactSupport hφc.mul_right
  have hgreen := (hF.contDiffOn (s := ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ))
    ).integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume)
      (⟨φ, hφ, hφc, subset_univ _⟩ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤)
  simp only [smul_eq_mul, TestFunction.coe_mk] at hgreen
  calc _ = ∫ z, (2⁻¹ * (φ z * Δ (fun w ↦ modulusPotential χ (normSq (α w))) z) -
        φ z * extDeriv b z ![1, I]) :=
        integral_congr_ae (.of_forall fun z ↦ by
          rw [cutoffCurrent_apply_one_I_eq_neg_add_laplacian hα (Eventually.of_forall hdbar) hχ
            hχ₀]
          ring)
    _ = _ := by
      rw [integral_sub (hint₂.const_mul 2⁻¹) hint₁, integral_const_mul, ← hgreen]
      ring

/-- **The core defect `H(|α|²) - log |α|²` is supported in a disc.** Let `χ` vanish near `0` and
equal `1` on `(c, ∞)` with `c < 1`, and let `|α|² > c` outside a compact set. Then there is a disc
outside which `|α|² > c`, and outside which therefore `H(|α|²) = log |α|²`. -/
private theorem exists_pos_forall_modulusPotential_sub_log_eq_zero (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ}
    (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) (hvac : ∀ᶠ z in cocompact ℂ, c < normSq (α z)) :
    ∃ ρ > 0, (∀ z : ℂ, ρ ≤ ‖z‖ → c < normSq (α z)) ∧
      ∀ z : ℂ, ρ ≤ ‖z‖ → modulusPotential χ (normSq (α z)) - Real.log (‖α z‖ ^ 2) = 0 := by
  have hc₀ := nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχ₁
  obtain ⟨ρ, hρ₀, hρ⟩ := exists_pos_forall_lt_of_eventually hvac
  refine ⟨ρ, hρ₀, hρ, fun z hz ↦ ?_⟩
  rw [modulusPotential_eq_log hc hχ₁ (hρ z hz) (hc₀.trans_lt (hρ z hz)), normSq_eq_norm_sq,
    sub_self]

/-- **The core defect is integrable against continuous weights.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq_add`, for every continuous `p`
with values in a real normed space, `(H(|α|²) - log |α|²) • p` is integrable: the defect is
locally integrable and supported in a disc. -/
private theorem integrable_modulusPotential_sub_log_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hb : ContDiff ℝ 2 b) (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    {D : Multiset ℂ} (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c))
    (hvac : ∀ᶠ z in cocompact ℂ, c < normSq (α z)) {p : ℂ → E} (hp : Continuous p) :
    Integrable fun z ↦ (modulusPotential χ (normSq (α z)) - Real.log (‖α z‖ ^ 2)) • p z := by
  have hc₀ := nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχ₁
  have hα₂ := contDiff_of_isZeroMultiplicity hb hα hdbar hD
  obtain ⟨ρ, hρ₀, -, hG⟩ := exists_pos_forall_modulusPotential_sub_log_eq_zero hχ₀ hc hχ₁ hvac
  have hfin : {z | α z = 0}.Finite :=
    finite_setOfPred_eq_zero_of_eventually_eq_pow_mul (isZeroMultiplicity_iff.1 hD)
      (hvac.mono fun z hz h ↦ by rw [h, map_zero] at hz; exact hc₀.not_gt hz)
  have hloc : LocallyIntegrable fun z ↦
      modulusPotential χ (normSq (α z)) - Real.log (‖α z‖ ^ 2) :=
    (contDiff_modulusPotential_normSq hα₂ hχ hχ₀).continuous.locallyIntegrable.sub
      (locallyIntegrable_log_norm_sq (fun z ↦
        exists_contDiffAt_eq_pow_mul_of_covariantDBar_eq_zero_of_continuousAt (k := 2) (by norm_num)
          hb hα hdbar (isZeroMultiplicity_iff.1 hD z)) hfin)
  -- Cut `p` off by a bump `ψ` equal to `1` on the disc carrying the defect.
  let ψ : ContDiffBump (0 : ℂ) := ⟨ρ, ρ + 1, hρ₀, by linarith⟩
  refine (hloc.integrable_smul_right_of_hasCompactSupport (ψ.continuous.smul hp)
    ψ.hasCompactSupport.smul_right).congr (.of_forall fun z ↦ ?_)
  rcases lt_or_ge ‖z‖ ρ with hz | hz
  · simp [ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz.le)]
  · simp only [hG z hz, zero_smul]

/-- **Splitting off the core defect.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq_add`, let the core defect
`H(|α|²) - log |α|²` vanish outside the disc of radius `ρ`, and let `φ` be a compactly supported
`C²` function that agrees with `g` near every point of that disc. Then
`∫ Δφ H(|α|²) = ∫ Δφ log |α|² + ∫ Δg (H(|α|²) - log |α|²)`. -/
private theorem integral_laplacian_mul_modulusPotential_eq_add (hb : ContDiff ℝ 2 b)
    (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    {D : Multiset ℂ} (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c))
    (hvac : ∀ᶠ z in cocompact ℂ, c < normSq (α z)) {ρ : ℝ}
    (hG : ∀ z : ℂ, ρ ≤ ‖z‖ → modulusPotential χ (normSq (α z)) - Real.log (‖α z‖ ^ 2) = 0)
    {φ g : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφg : ∀ z : ℂ, ‖z‖ < ρ → φ =ᶠ[𝓝 z] g) :
    ∫ z, Δ φ z * modulusPotential χ (normSq (α z)) =
      (∫ z, Δ φ z * Real.log (‖α z‖ ^ 2)) +
        ∫ z, Δ g z * (modulusPotential χ (normSq (α z)) - Real.log (‖α z‖ ^ 2)) := by
  have hΔc : Continuous (Δ φ) := hφ.continuous_laplacian
  have hint₁ : Integrable fun z ↦ Δ φ z * modulusPotential χ (normSq (α z)) :=
    (hΔc.mul (contDiff_modulusPotential_normSq (contDiff_of_isZeroMultiplicity hb hα hdbar hD) hχ
      hχ₀).continuous).integrable_of_hasCompactSupport
        (hφc.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset _))).mul_right
  have hint₂ : Integrable fun z ↦ Δ φ z * Real.log (‖α z‖ ^ 2) :=
    (hint₁.sub (integrable_modulusPotential_sub_log_smul hb hα hdbar hD hχ hχ₀ hc hχ₁ hvac
      hΔc)).congr (.of_forall fun z ↦ by simp only [Pi.sub_apply, smul_eq_mul]; ring)
  rw [← sub_eq_iff_eq_add', ← integral_sub hint₁ hint₂]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  rcases lt_or_ge ‖z‖ ρ with hz | hz
  · simp only [(laplacian_congr_nhds (hφg z hz)).self_of_nhds]
    ring
  · simp only [← mul_sub, hG z hz, mul_zero]

/-- **The moments of the cutoff current of a holomorphic section against any weight.** Let `α`
be a differentiable section, holomorphic for a `C²` connection `i b`, with zero divisor `D`, and
let `χ` be a `C¹` cutoff vanishing near `0` and equal to `1` on `(c, ∞)` with `c < 1`. If
`|α|² > c` outside a compact set, then for every smooth weight `g`,

`∫ g Θ(1, i) = 2π ∑_{a ∈ D} g(a) + (1 / 2) ∫ Δg (H(|α|²) - log |α|²)`,

where `H` is the modulus potential. Since `H(s) = log s` for `s > c`, the correction is an
integral over the core region `|α|² ≤ c`; it vanishes for harmonic weights
(`TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq`). -/
theorem integral_mul_cutoffCurrent_apply_one_I_eq_add (hb : ContDiff ℝ 2 b)
    (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    {D : Multiset ℂ} (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c))
    (hvac : ∀ᶠ z in cocompact ℂ, c < normSq (α z)) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∫ z, g z * cutoffCurrent χ b α z ![1, I] =
      2 * π * (D.map g).sum +
        2⁻¹ * ∫ z, Δ g z * (modulusPotential χ (normSq (α z)) - Real.log (‖α z‖ ^ 2)) := by
  have hc₀ := nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχ₁
  have hα₂ := contDiff_of_isZeroMultiplicity hb hα hdbar hD
  -- Outside the disc of radius `ρ`, `|α|² > c`, the cutoff current vanishes and
  -- `H(|α|²) = log |α|²`.
  obtain ⟨ρ, hρ₀, hρ, hG⟩ := exists_pos_forall_modulusPotential_sub_log_eq_zero hχ₀ hc hχ₁ hvac
  -- A smooth cutoff `ψ` equal to `1` on the closed disc of radius `ρ`, and the test function
  -- `φ = ψ g`; since `Θ` vanishes where `ψ ≠ 1`, `∫ g Θ = ∫ φ Θ`.
  let ψ : ContDiffBump (0 : ℂ) := ⟨ρ, ρ + 1, hρ₀, by linarith⟩
  have hψ₁ (z : ℂ) (hz : ‖z‖ ≤ ρ) : ψ z = 1 :=
    ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)
  set φ : ℂ → ℝ := fun w ↦ ψ w * g w with hφdef
  have hφ : ContDiff ℝ ∞ φ := ψ.contDiff.mul hg
  have hφc : HasCompactSupport φ := ψ.hasCompactSupport.mul_right
  have hA : ∫ z, g z * cutoffCurrent χ b α z ![1, I] =
      ∫ z, φ z * cutoffCurrent χ b α z ![1, I] :=
    integral_congr_ae (.of_forall fun z ↦ by
      rcases le_or_gt ‖z‖ ρ with hz | hz
      · simp [hφdef, hψ₁ z hz]
      · simp [cutoffCurrent_eq_zero_of_lt hα₂.contDiffAt hχ₀ hχ₁ (hρ z hz.le)])
  -- Split `∫ Δφ H(|α|²)` into `∫ Δφ log |α|²` and the core defect; `Δφ = Δg` where `ψ = 1`.
  have hE := integral_laplacian_mul_modulusPotential_eq_add hb hα hdbar hD hχ hχ₀ hc hχ₁ hvac hG
    (g := g) (hφ.of_le (by simp)) hφc fun z hz ↦ by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
      simp [hφdef, hψ₁ w (mem_ball_zero_iff.1 hw).le]
  have hfin : {z | α z = 0}.Finite :=
    finite_setOfPred_eq_zero_of_eventually_eq_pow_mul (isZeroMultiplicity_iff.1 hD)
      (hvac.mono fun z hz h ↦ by rw [h, map_zero] at hz; exact hc₀.not_gt hz)
  -- The distributional identity `Δ log |α|² = 2 db(1, i) + 4π ∑_{a ∈ D} δ_a`.
  have hlog := integral_laplacian_mul_log_norm_sq_of_covariantDBar_eq_zero hb hα hdbar hD hfin
    ⟨φ, hφ, hφc, subset_univ _⟩
  simp only [TestFunction.coe_mk] at hlog
  -- The zeros lie in the disc, where `ψ = 1`.
  have hsum : ∑ᶠ z, (D.count z : ℝ) * φ z = (D.map g).sum := by
    simp_rw [← nsmul_eq_mul, Multiset.finsum_count_nsmul_eq_sum_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz ↦ ?_)
    refine (congrArg (· * g z) (hψ₁ z <| le_of_not_gt fun h ↦ hc₀.not_gt ?_)).trans (one_mul _)
    simpa [not_not.1 (mt hD.eq_zero_iff.2 (Multiset.count_ne_zero.2 hz))] using hρ z h.le
  rw [hA, integral_mul_cutoffCurrent_apply_one_I_eq_neg_add hα₂ (hb.of_le one_le_two) hdbar hχ hχ₀
    hφ hφc, hE, hlog, hsum]
  ring

/-- **The harmonic moments of the cutoff current of a holomorphic section.** Let `α` be a
differentiable section, holomorphic for a `C²` connection `i b`, with zero divisor `D`, and let
`χ` be a `C¹` cutoff vanishing near `0` and equal to `1` on `(c, ∞)` with `c < 1`. If `|α|² > c`
outside a compact set, then for every smooth harmonic weight `g`,
`∫ g Θ(1, i) = 2π ∑_{a ∈ D} g(a)`: the normalized cutoff current `Θ(1, i) / 2π` has the same
harmonic moments as the counting measure of the zeros of `α`. -/
theorem integral_mul_cutoffCurrent_apply_one_I_eq (hb : ContDiff ℝ 2 b) (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    {D : Multiset ℂ} (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c))
    (hvac : ∀ᶠ z in cocompact ℂ, c < normSq (α z)) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hΔ : Δ g = 0) :
    ∫ z, g z * cutoffCurrent χ b α z ![1, I] = 2 * π * (D.map g).sum := by
  simp [integral_mul_cutoffCurrent_apply_one_I_eq_add hb hα hdbar hD hχ hχ₀ hc hχ₁ hvac hg, hΔ]

/-- **The flux of the cutoff current of a holomorphic section** is `2π` times the number of its
zeros, counted with multiplicity: `∫ Θ(1, i) = 2π |D|`, under the hypotheses of
`TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq`. -/
theorem integral_cutoffCurrent_apply_one_I (hb : ContDiff ℝ 2 b) (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    {D : Multiset ℂ} (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c))
    (hvac : ∀ᶠ z in cocompact ℂ, c < normSq (α z)) :
    ∫ z, cutoffCurrent χ b α z ![1, I] = 2 * π * Multiset.card D := by
  simpa using integral_mul_cutoffCurrent_apply_one_I_eq hb hα hdbar hD hχ hχ₀ hc hχ₁ hvac
    (g := fun _ ↦ 1) contDiff_const (by simp)

/-- **The holomorphic moments of the cutoff current of a holomorphic section.** Under the
hypotheses of `TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq`, for every complex
polynomial `P`, `∫ Θ(1, i) P = 2π ∑_{a ∈ D} P(a)`. -/
theorem integral_cutoffCurrent_apply_one_I_smul_eval_eq (hb : ContDiff ℝ 2 b)
    (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    {D : Multiset ℂ} (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c))
    (hvac : ∀ᶠ z in cocompact ℂ, c < normSq (α z)) (P : ℂ[X]) :
    ∫ z, cutoffCurrent χ b α z ![1, I] • P.eval z = 2 * π * (D.map fun z ↦ P.eval z).sum := by
  have hα₂ := contDiff_of_isZeroMultiplicity hb hα hdbar hD
  set Θ : ℂ → ℝ := fun z ↦ cutoffCurrent χ b α z ![1, I] with hΘ
  have hΘc : HasCompactSupport Θ :=
    (hasCompactSupport_cutoffCurrent (b := b) hα₂ hχ₀ hχ₁ hvac).mono fun z hz h ↦
      hz (by simp [hΘ, h])
  have hint : Integrable fun z ↦ Θ z • P.eval z :=
    (((continuous_eval_const _).comp
      (continuous_cutoffCurrent hα₂ (hb.of_le one_le_two) hχ hχ₀)).smul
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
    rw [← integral_mul_cutoffCurrent_apply_one_I_eq hb hα hdbar hD hχ hχ₀ hc hχ₁ hvac
      (g := fun z ↦ L (P.eval z)) (L.contDiff.comp (hP.restrict_scalars ℝ)) hΔ]
    exact integral_congr_ae (.of_forall fun z ↦ by simp only [hΘ]; ring)
  exact Complex.ext (hL reCLM) (hL imCLM)

/-- **The mixed moments of the cutoff current of a holomorphic section.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq_add`, for every `l`,

`∫ Θ(1, i) zˡ \bar z = 2π ∑_{a ∈ D} aˡ \bar a + 2 l ∫ (H(|α|²) - log |α|²) zˡ⁻¹`.

So the mixed-moment error `Q_l - ∑_{a ∈ D} aˡ \bar a` of the normalized current `Θ(1, i) / 2π` is
`(l / π) ∫ (H(|α|²) - log |α|²) zˡ⁻¹`, an integral over the core region `|α|² ≤ c`. -/
theorem integral_cutoffCurrent_apply_one_I_smul_pow_mul_conj_eq (hb : ContDiff ℝ 2 b)
    (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    {D : Multiset ℂ} (hD : IsZeroMultiplicity α (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c))
    (hvac : ∀ᶠ z in cocompact ℂ, c < normSq (α z)) (l : ℕ) :
    ∫ z, cutoffCurrent χ b α z ![1, I] • (z ^ l * conj z) =
      2 * π * (D.map fun a ↦ a ^ l * conj a).sum +
        2 * l * ∫ z, (modulusPotential χ (normSq (α z)) - Real.log (‖α z‖ ^ 2)) • z ^ (l - 1) := by
  have hα₂ := contDiff_of_isZeroMultiplicity hb hα hdbar hD
  set Θ : ℂ → ℝ := fun z ↦ cutoffCurrent χ b α z ![1, I] with hΘ
  set G : ℂ → ℝ := fun z ↦ modulusPotential χ (normSq (α z)) - Real.log (‖α z‖ ^ 2) with hG
  set h : ℂ → ℂ := fun z ↦ z ^ l * conj z with hh
  have hhc : ContDiff ℝ ∞ h :=
    ((contDiff_id (𝕜 := ℂ) (E := ℂ)).pow l).restrict_scalars ℝ |>.mul conjCLE.contDiff
  have hΘc : HasCompactSupport Θ :=
    (hasCompactSupport_cutoffCurrent (b := b) hα₂ hχ₀ hχ₁ hvac).mono fun z hz h ↦
      hz (by simp [hΘ, h])
  have hint : Integrable fun z ↦ Θ z • h z :=
    (((continuous_eval_const _).comp
      (continuous_cutoffCurrent hα₂ (hb.of_le one_le_two) hχ hχ₀)).smul
        hhc.continuous).integrable_of_hasCompactSupport hΘc.smul_right
  have hintG : Integrable fun z ↦ G z • z ^ (l - 1) :=
    integrable_modulusPotential_sub_log_smul hb hα hdbar hD hχ hχ₀ hc hχ₁ hvac
      (continuous_id.pow _)
  have hR : (2 * π * (D.map h).sum + 2 * l * ∫ z, G z • z ^ (l - 1) : ℂ) =
      (2 * π : ℝ) • (D.map h).sum + (2 * l : ℝ) • ∫ z, G z • z ^ (l - 1) := by
    simp only [Complex.real_smul]
    push_cast
    ring
  -- Both sides have the same image under every real linear functional `L`: for the weight
  -- `L ∘ h`, `Δ (L ∘ h) = 4 l L(zˡ⁻¹)`.
  have hL (L : ℂ →L[ℝ] ℝ) : L (∫ z, Θ z • h z) =
      L (2 * π * (D.map h).sum + 2 * l * ∫ z, G z • z ^ (l - 1)) := by
    have hΔ : Δ (L ∘ h) = fun z ↦ 4 * l * L (z ^ (l - 1)) := funext fun z ↦ by
      rw [(hhc.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left, Function.comp_apply, hh,
        laplacian_pow_mul_conj, show (4 * l * z ^ (l - 1) : ℂ) = (4 * l : ℝ) • z ^ (l - 1) by
          simp [Complex.real_smul], map_smul, smul_eq_mul]
    have key := integral_mul_cutoffCurrent_apply_one_I_eq_add hb hα hdbar hD hχ hχ₀ hc hχ₁ hvac
      (L.contDiff.comp hhc)
    simp only [hΔ, Function.comp_apply] at key
    have hcore : ∫ z, 4 * l * L (z ^ (l - 1)) *
        (modulusPotential χ (normSq (α z)) - Real.log (‖α z‖ ^ 2)) =
          4 * l * L (∫ z, G z • z ^ (l - 1)) := by
      rw [← L.integral_comp_comm hintG, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun z ↦ by simp only [hG, map_smul, smul_eq_mul]; ring)
    have hcomm : ∫ z, Θ z * L (h z) = ∫ z, L (h z) * cutoffCurrent χ b α z ![1, I] :=
      integral_congr_ae (.of_forall fun z ↦ mul_comm _ _)
    rw [hR, ← L.integral_comp_comm hint, map_add, map_smul, map_smul, map_multiset_sum,
      Multiset.map_map]
    simp only [map_smul, smul_eq_mul, Function.comp_def]
    rw [hcomm, key, hcore]
    ring
  exact Complex.ext (hL reCLM) (hL imCLM)

end TauCeti.SeibergWitten
