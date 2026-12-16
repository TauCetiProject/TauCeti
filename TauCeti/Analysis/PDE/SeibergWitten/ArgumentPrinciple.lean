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
import TauCeti.Analysis.Complex.Wirtinger.Similarity.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.LogNormSq
import TauCeti.Analysis.PDE.SeibergWitten.HolomorphicGauge
import TauCeti.Analysis.PDE.SeibergWitten.LogModulusRatio
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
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

* **The zeros.** Since `∂bar_a α = ∂bar α + c α` with `c` the `(0,1)` part of `a`
  (`TauCeti.SeibergWitten.covariantDBar_ofComplexModule_apply`), the section solves a scalar
  equation `∂bar α = -c α`, so by the similarity principle it factors near each point as
  `(w - z) ^ n * v(w)` with `v` as regular as `b` and `v(z) ≠ 0`
  (`TauCeti.SeibergWitten.exists_contDiffAt_eq_pow_mul_of_covariantDBar_eq_zero`). In particular
  its zeros are isolated, so a section without zeros near infinity has finitely many.
* **`log |α|²`.** Away from the zeros, `Δ log |α|² = 2 db(1, i)`
  (`TauCeti.SeibergWitten.laplacian_log_norm_sq_eq_two_mul_extDeriv_apply_one_I`), and across
  them, as distributions, `Δ log |α|² = 2 db(1, i) + 4π ∑_{a ∈ D} δ_a`
  (`TauCeti.SeibergWitten.integral_laplacian_mul_log_norm_sq_of_covariantDBar_eq_zero`).
* **The cutoff current.** Since `∂bar_a α = 0`, the cutoff phase form is `d^c H(|α|²)` for the
  modulus potential `H` (`TauCeti.SeibergWitten.cutoffPhaseForm_eq_twistedDifferential_add`), so
  `Θ(1, i) = -db(1, i) + Δ(H ∘ |α|²) / 2`
  (`TauCeti.SeibergWitten.cutoffCurrent_apply_one_I_eq_neg_add_laplacian`).
* **The moments.** Against a cutoff `ψ` equal to `1` on a disc outside which `|α|² > c`, Green's
  identity moves `Δ(H ∘ |α|²) / 2` onto `Δ(ψ g)`, which vanishes where `ψ = 1`; elsewhere
  `H(s) = log s` (`TauCeti.SeibergWitten.modulusPotential_eq_log`), and the distributional identity
  for `log |α|²` cancels the curvature term against the zeros.

For a plane vortex this gives the moments of its cutoff current
(`TauCeti.Vortex.integral_mul_cutoffCurrent_connectionForm_eq`).

## Main results

* `TauCeti.SeibergWitten.exists_contDiffAt_eq_pow_mul_of_covariantDBar_eq_zero`: local
  factorization of a holomorphic section at its zeros.
* `TauCeti.SeibergWitten.integral_laplacian_mul_log_norm_sq_of_covariantDBar_eq_zero`:
  `Δ log |α|² = 2 db(1, i) + 4π ∑_{a ∈ D} δ_a`.
* `TauCeti.SeibergWitten.cutoffCurrent_apply_one_I_eq_neg_add_laplacian`:
  `Θ(1, i) = -db(1, i) + Δ(H ∘ |α|²) / 2`.
* `TauCeti.SeibergWitten.hasCompactSupport_cutoffCurrent`: the cutoff current of a section in the
  vacuum near infinity has compact support.
* `TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq`: the harmonic moments of the
  cutoff current are those of `2π` times the counting measure of the zeros.
* `TauCeti.SeibergWitten.integral_cutoffCurrent_apply_one_I`: its flux is `2π |D|`.
* `TauCeti.SeibergWitten.integral_cutoffCurrent_apply_one_I_smul_eval_eq`: its moments against
  complex polynomials.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex Filter Metric MeasureTheory Polynomial Set InnerProductSpace Laplacian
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

/-- The factorizations of a holomorphic section with a zero multiplicity function `n` can be
taken with `C²` factors and the exponents `n`. -/
private theorem exists_contDiffAt_eq_pow_mul_of_isZeroMultiplicity (hb : ContDiff ℝ 2 b)
    (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    {n : ℂ → ℕ} (hn : IsZeroMultiplicity α n) (z : ℂ) :
    ∃ v : ℂ → ℂ, ContDiffAt ℝ 2 v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, α w = (w - z) ^ n z * v w := by
  obtain ⟨m, V, hV, hV₀, hfacV⟩ := exists_contDiffAt_eq_pow_mul_of_covariantDBar_eq_zero
    (k := 2) (by norm_num) hb hα hdbar hn.exists_ne_zero z
  obtain ⟨v, hv, hv₀, hfac⟩ := isZeroMultiplicity_iff.1 hn z
  -- The exponent of a local factorization with a nonvanishing continuous factor is unique.
  obtain rfl : m = n z :=
    hV.continuousAt.eq_of_eventually_sub_pow_smul_eq hV₀ hv hv₀ <| nhdsWithin_le_nhds <| by
      filter_upwards [hfac, hfacV] with w hw hwV
      rw [smul_eq_mul, smul_eq_mul, ← hwV, ← hw]
  exact ⟨V, hV, hV₀, hfacV⟩

/-- A differentiable section holomorphic for a `C²` connection, with a zero multiplicity function,
is `C²`: near every point it is a power of `w - z` times a `C²` factor. -/
private theorem contDiff_of_isZeroMultiplicity (hb : ContDiff ℝ 2 b) (hα : Differentiable ℝ α)
    (hdbar : ∀ w, covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) b α w = 0)
    {n : ℂ → ℕ} (hn : IsZeroMultiplicity α n) : ContDiff ℝ 2 α :=
  contDiff_iff_contDiffAt.2 fun z ↦ by
    obtain ⟨v, hv, -, hfac⟩ := exists_contDiffAt_eq_pow_mul_of_isZeroMultiplicity hb hα hdbar hn z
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
  have hJ (v w : ℂ) : ⟪AlmostComplexStructure.ofComplexModule ℂ v,
      AlmostComplexStructure.ofComplexModule ℂ w⟫ = ⟪v, w⟫ := by
    simp only [AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul, Complex.inner, map_mul,
      conj_I]
    ring_nf
    simp [I_sq]
  rw [laplacian_log_norm_sq_eq_sum_extDeriv hJ hα hz hdbar Complex.orthonormalBasisOneI,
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
  rw [integral_laplacian_mul_log_norm_sq (exists_contDiffAt_eq_pow_mul_of_isZeroMultiplicity hb hα
    hdbar hn) hfin hL (fun z hz ↦ laplacian_log_norm_sq_eq_two_mul_extDeriv_apply_one_I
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

/-- The cutoff current vanishes where `|α|² > c`, if `χ = 1` on `(c, ∞)`. -/
private theorem cutoffCurrent_eq_zero_of_lt (hα : ContDiff ℝ 2 α) (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ}
    (hχ₁ : EqOn χ 1 (Ioi c)) {z : ℂ} (hz : c < normSq (α z)) : cutoffCurrent χ b α z = 0 := by
  refine cutoffCurrent_eq_zero hα.contDiffAt (fun h ↦ ?_)
    (eventuallyEq_of_mem (Ioi_mem_nhds hz) hχ₁)
  rw [h, map_zero] at hz
  exact (nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχ₁).not_gt hz

/-- A property holding near infinity holds outside a disc of positive radius. -/
private theorem exists_pos_forall_lt_of_eventually {c : ℝ}
    (hvac : ∀ᶠ z in cocompact ℂ, c < normSq (α z)) :
    ∃ ρ > 0, ∀ z : ℂ, ρ ≤ ‖z‖ → c < normSq (α z) := by
  obtain ⟨K, hK, hKs⟩ := hasBasis_cocompact.eventually_iff.1 hvac
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_ball 0
  refine ⟨max ρ 1, by positivity, fun z hz ↦ hKs fun hzK ↦ ?_⟩
  linarith [mem_ball_zero_iff.1 (hρ hzK), le_max_left ρ 1]

/-- The cutoff current of a section with `|α|² > c` near infinity has compact support, if `χ = 1`
on `(c, ∞)`. -/
theorem hasCompactSupport_cutoffCurrent (hα : ContDiff ℝ 2 α) (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ}
    (hχ₁ : EqOn χ 1 (Ioi c)) (hvac : ∀ᶠ z in cocompact ℂ, c < normSq (α z)) :
    HasCompactSupport (cutoffCurrent χ b α) := by
  obtain ⟨ρ, -, hρ⟩ := exists_pos_forall_lt_of_eventually hvac
  exact HasCompactSupport.intro (isCompact_closedBall 0 ρ) fun z hz ↦
    cutoffCurrent_eq_zero_of_lt hα hχ₀ hχ₁ (hρ z (le_of_lt (by simpa using hz)))

/-- **The cutoff current against a test function.** For a holomorphic `C²` section and a smooth
compactly supported `φ`, `∫ φ Θ(1, i) = -∫ φ db(1, i) + (1 / 2) ∫ Δφ H(|α|²)`, by Green's
identity. -/
private theorem integral_mul_cutoffCurrent_apply_one_I_eq_add (hα : ContDiff ℝ 2 α)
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
  have hc₀ := nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχ₁
  have hα₂ := contDiff_of_isZeroMultiplicity hb hα hdbar hD
  -- Outside the disc of radius `ρ`, `|α|² > c` and the cutoff current vanishes.
  obtain ⟨ρ, hρ₀, hρ⟩ := exists_pos_forall_lt_of_eventually hvac
  -- A smooth cutoff `ψ` equal to `1` on the closed disc of radius `ρ`, and the test function
  -- `φ = ψ g`; since `Θ` vanishes where `ψ ≠ 1`, `∫ g Θ = ∫ φ Θ`.
  let ψ : ContDiffBump (0 : ℂ) := ⟨ρ, ρ + 1, hρ₀, by linarith⟩
  have hψ₁ (z : ℂ) (hz : ‖z‖ ≤ ρ) : ψ z = 1 :=
    ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)
  have hA : ∫ z, g z * cutoffCurrent χ b α z ![1, I] =
      ∫ z, ψ z * g z * cutoffCurrent χ b α z ![1, I] :=
    integral_congr_ae (.of_forall fun z ↦ by
      rcases le_or_gt ‖z‖ ρ with hz | hz
      · simp [hψ₁ z hz]
      · simp [cutoffCurrent_eq_zero_of_lt hα₂ hχ₀ hχ₁ (hρ z hz.le)])
  -- `Δ (ψ g) = 0` where `ψ = 1`, and elsewhere `H(|α|²) = log |α|²`.
  have hE : ∫ z, Δ (fun w ↦ ψ w * g w) z * modulusPotential χ (normSq (α z)) =
      ∫ z, Δ (fun w ↦ ψ w * g w) z * Real.log (‖α z‖ ^ 2) :=
    integral_congr_ae (.of_forall fun z ↦ by
      dsimp only
      rcases lt_or_ge ‖z‖ ρ with hz | hz
      · have hφg : (fun w ↦ ψ w * g w) =ᶠ[𝓝 z] g := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
          simp [hψ₁ w (mem_ball_zero_iff.1 hw).le]
        simp [(laplacian_congr_nhds hφg).self_of_nhds, congrFun hΔ z]
      · rw [modulusPotential_eq_log hc hχ₁ (hρ z hz) (hc₀.trans_lt (hρ z hz)),
          normSq_eq_norm_sq])
  -- The distributional identity `Δ log |α|² = 2 db(1, i) + 4π ∑_{a ∈ D} δ_a`.
  have hfin : {z | α z = 0}.Finite :=
    finite_setOfPred_eq_zero_of_eventually_eq_pow_mul (isZeroMultiplicity_iff.1 hD)
      (hvac.mono fun z hz h ↦ by rw [h, map_zero] at hz; exact hc₀.not_gt hz)
  have hlog := integral_laplacian_mul_log_norm_sq_of_covariantDBar_eq_zero hb hα hdbar hD hfin
    ⟨fun w ↦ ψ w * g w, ψ.contDiff.mul hg, ψ.hasCompactSupport.mul_right, subset_univ _⟩
  simp only [TestFunction.coe_mk] at hlog
  have hsum : ∑ᶠ z, (D.count z : ℝ) * (ψ z * g z) = (D.map g).sum := by
    have hzero (z : ℂ) (hz : D.count z ≠ 0) : ψ z = 1 := hψ₁ z <| le_of_not_gt fun h ↦ by
      have := hρ z h.le
      rw [not_not.1 (mt hD.eq_zero_iff.2 hz), map_zero] at this
      exact hc₀.not_gt this
    have hterm (z : ℂ) : (D.count z : ℝ) * (ψ z * g z) = (D.count z : ℝ) * g z := by
      by_cases hz : D.count z = 0
      · simp [hz]
      · rw [hzero z hz, one_mul]
    simp_rw [hterm, ← nsmul_eq_mul, Multiset.finsum_count_nsmul_eq_sum_map]
  rw [hA, integral_mul_cutoffCurrent_apply_one_I_eq_add hα₂ (hb.of_le one_le_two) hdbar hχ hχ₀
    (ψ.contDiff.mul hg) ψ.hasCompactSupport.mul_right, hE, hlog, hsum]
  ring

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

end TauCeti.SeibergWitten
