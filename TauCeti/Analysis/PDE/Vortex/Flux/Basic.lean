/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Complex.ZeroMultiplicity
public import TauCeti.Analysis.PDE.Vortex.Decay
public import TauCeti.Analysis.PDE.Vortex.FieldSpace
public import TauCeti.Analysis.PDE.Vortex.Zeros
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Calculus.ContDiff.Removable
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Topology.Algebra.Module.LocalFactorization
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.Vortex.DerivativeDecay
import TauCeti.Analysis.PDE.Vortex.Divisor.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The flux of a plane vortex

In the coordinates of `TauCeti.Vortex.equation`, a field `x = (b₁, b₂, p, q)` has section
`α = 2 (p + i q)` (`TauCeti.Vortex.sectionValue`), so `|α|² = 4 (p² + q²)`. At a zero `z` of a
smooth vortex, `α` factors as `(w - z) ^ n v(w)` with `v(z) ≠ 0`
(`TauCeti.Vortex.exists_contDiffAt_sectionValue_eq_pow_mul`); the exponent `n` is the
multiplicity of the zero. Away from the zeros, `log |α|²` satisfies the scalar equation
`Δ log |α|² = (|α|² - 1) / 4` (`TauCeti.Vortex.laplacian_log_normSq_of_equation_eq_zero`).

Across the zeros the scalar equation holds in the sense of distributions, with point masses:

`Δ log |α|² = (|α|² - 1) / 4 + 4π ∑_z n_z δ_z`

(`TauCeti.Vortex.integral_laplacian_mul_log_normSq`). Indeed `log |α|²` differs from the `C²`
function `log |v|²` near `z` by `2 n_z log |w - z|`, and `log |w - z|` is `-2π` times the planar
Newtonian kernel `TauCeti.planarNewtonianKernel`, a fundamental solution of `-Δ`. Subtracting
these singular terms leaves a `C²` function (`TauCeti.exists_contDiff_eq_of_eventuallyEq_nhdsNE`)
to which Green's second identity applies.

Testing this identity against `χ_R h`, for dilated cutoffs `χ_R` and a smooth harmonic weight `h`
such that `h` and `Dh` are `O(|z|ᵏ)`, the left side tends to zero: `Δ(χ_R h)` lives on the annulus
`R ≤ |z| ≤ 2R`, where it is `O(Rᵏ⁻¹)`, while `log |α|²` decays exponentially there
(`TauCeti.tendsto_integral_laplacian_mul_smul_of_tendsto_cocompact`). This gives the moments of the
modulus defect against harmonic weights,

`∫ h (1 - |α|²) = 16π ∑_z n_z h(z)`

(`TauCeti.Vortex.integral_mul_one_sub_normSq_eq_mul_finsum`), and for `h = 1` the flux identity

`∫ (1 - |α|²) = 16π ∑_z n_z`

(`TauCeti.Vortex.integral_one_sub_normSq_eq_mul_finsum`). The integrals converge because
`1 - |α|²` decays exponentially, faster than every polynomial weight
(`TauCeti.Vortex.integrable_one_sub_normSq_smul_of_isBigO`). Since the curvature equation is
`∂₁ b₂ - ∂₂ b₁ = -(1 - |α|²) / 8` and `iF_a = -(∂₁ b₂ - ∂₂ b₁) ds ∧ dt`, the total flux
`(2π)⁻¹ ∫ iF_a` is the number of zeros of `α`, counted with multiplicity
(`TauCeti.Vortex.integral_curvature_eq_neg_mul_finsum`).

In terms of a zero divisor `D` of the section, whose multiplicities form a zero multiplicity
function (`TauCeti.IsZeroMultiplicity (sectionValue x) (Multiset.count · D)`), the total
multiplicity is the degree of `D`, so `(2π)⁻¹ ∫ iF_a = deg D`
(`TauCeti.Vortex.integral_curvature_eq_neg_mul_card`). If the section has the degree-`m` end
framing `α(z) (z / |z|)⁻ᵐ → 1`, its zeros form an effective divisor of degree `m`
(`TauCeti.Vortex.exists_sym_sectionValue_eq_pow_count_mul`). Hence
`∫ (1 - |α|²) = 16π m` and the flux `(2π)⁻¹ ∫ iF_a` equals the framing degree `m`
(`TauCeti.Vortex.integral_curvature_eq_of_tendsto_sectionValue_mul_inv_pow`). For `s > 1` every
continuous field of the affine Sobolev space `A_m^s` has this end framing, so every `C²` vortex in
`A_m^s` has flux `m` (`TauCeti.Vortex.integral_curvature_eq_of_mem_framedFieldSpace`).

The multiplicities enter through any function `n` with the local factorization property. The
similarity principle supplies one, and it is unique
(`ContinuousAt.eq_of_eventually_sub_pow_smul_eq`). Smoothness `C²` of the connection is assumed
so that the factor `v` is `C²`.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
-/

public section

noncomputable section

open Asymptotics Complex Filter Metric MeasureTheory Set Topology InnerProductSpace Laplacian
open scoped Distributions ContDiff Real

namespace TauCeti.Vortex

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- A multiplicity function for the zeros of the section vanishes off the zeros. -/
private theorem eq_zero_of_sectionValue_ne_zero {n : ℂ → ℕ}
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContinuousAt v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, sectionValue x w = (w - z) ^ n z * v w)
    {z : ℂ} (hz : sectionValue x z ≠ 0) : n z = 0 := by
  obtain ⟨v, -, -, hfac⟩ := hn z
  by_contra h
  exact hz (by simpa [zero_pow h] using hfac.self_of_nhds)

/-- Near each point `z₀`, and off `z₀`, the function `log |α|² + 4π ∑ n_z G(· - z)` agrees with
a function `C²` at `z₀`: writing `α = (w - z₀) ^ n z₀ * v` with `v` of class `C²`, the singular
part `2 n_{z₀} log |w - z₀| = -4π n_{z₀} G(w - z₀)` of `log |α|²` cancels. -/
private theorem exists_contDiffAt_eventuallyEq_log_normSq_add
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0) (hfin : {z | sectionValue x z = 0}.Finite) {n : ℂ → ℕ}
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContinuousAt v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, sectionValue x w = (w - z) ^ n z * v w) (z₀ : ℂ) :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ 2 g z₀ ∧
      (fun w ↦ Real.log (4 * (x w 2 ^ 2 + x w 3 ^ 2)) +
        4 * π * ∑ z ∈ hfin.toFinset, (n z : ℝ) * planarNewtonianKernel (w - z)) =ᶠ[𝓝[≠] z₀] g := by
  set S := hfin.toFinset
  have hne : ∃ w, sectionValue x w ≠ 0 := hfin.infinite_compl.nonempty
  obtain ⟨k, v, hv, hv₀, hfac⟩ := exists_contDiffAt_sectionValue_eq_pow_mul (k := 2) (by norm_num)
    hb₁ hb₂ (hp.differentiable (by norm_num)) (hq.differentiable (by norm_num))
    (fun w ↦ ⟨by simp [hsol w], by simp [hsol w]⟩) hne z₀
  obtain ⟨v', hv', hv'₀, hfac'⟩ := hn z₀
  have hk : n z₀ = k := hv'.eq_of_eventually_sub_pow_smul_eq hv'₀ hv.continuousAt hv₀
    (nhdsWithin_le_nhds <| hfac'.and hfac |>.mono fun w hw ↦ by
      simpa only [smul_eq_mul] using hw.1.symm.trans hw.2)
  refine ⟨fun w ↦ Real.log (‖v w‖ ^ 2) +
    4 * π * ∑ z ∈ S.erase z₀, (n z : ℝ) * planarNewtonianKernel (w - z), ?_, ?_⟩
  · exact ((hv.norm_sq ℝ).log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀))).add
      (contDiffAt_const.mul (ContDiffAt.sum fun z hz ↦ contDiffAt_const.mul
        (contDiffAt_planarNewtonianKernel_sub (Finset.ne_of_mem_erase hz).symm)))
  -- Split off the term of the sum at `z₀`; it vanishes when `z₀` is not a zero.
  have hsplit : ∀ w, ∑ z ∈ S, (n z : ℝ) * planarNewtonianKernel (w - z) =
      (n z₀ : ℝ) * planarNewtonianKernel (w - z₀) +
        ∑ z ∈ S.erase z₀, (n z : ℝ) * planarNewtonianKernel (w - z) := by
    intro w
    by_cases h : z₀ ∈ S
    · exact (Finset.add_sum_erase S _ h).symm
    · rw [Finset.erase_eq_of_notMem h, eq_zero_of_sectionValue_ne_zero hn
        fun h' ↦ h ((Set.Finite.mem_toFinset hfin).mpr h')]
      simp
  filter_upwards [nhdsWithin_le_nhds hfac,
    nhdsWithin_le_nhds (hv.continuousAt.eventually_ne hv₀), self_mem_nhdsWithin]
    with w hw hvw hwz
  have hwz' : ‖w - z₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwz)
  have hlog : Real.log (4 * (x w 2 ^ 2 + x w 3 ^ 2)) =
      2 * k * Real.log ‖w - z₀‖ + Real.log (‖v w‖ ^ 2) := by
    rw [← sq_norm_sectionValue x w, hw]
    simp [norm_pow, Real.log_mul, Real.log_pow, hwz', hvw]
    ring
  rw [hsplit w, hlog, hk, planarNewtonianKernel_def]
  field_simp
  ring

/-- The regular part of `log |α|²`: adding `4π ∑ n_z G(· - z)`, for the planar Newtonian kernel
`G`, to `log |α|²` off the zeros gives a `C²` function whose Laplacian is `(|α|² - 1) / 4`. -/
private theorem exists_contDiff_laplacian_eq_log_normSq_add
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0) (hfin : {z | sectionValue x z = 0}.Finite) {n : ℂ → ℕ}
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContinuousAt v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, sectionValue x w = (w - z) ^ n z * v w) :
    ∃ g : ℂ → ℝ, ContDiff ℝ 2 g ∧ Δ g = (fun w ↦ (4 * (x w 2 ^ 2 + x w 3 ^ 2) - 1) / 4) ∧
      ∀ w, sectionValue x w ≠ 0 → g w = Real.log (4 * (x w 2 ^ 2 + x w 3 ^ 2)) +
        4 * π * ∑ z ∈ hfin.toFinset, (n z : ℝ) * planarNewtonianKernel (w - z) := by
  set L : ℂ → ℝ := fun w ↦ Real.log (4 * (x w 2 ^ 2 + x w 3 ^ 2))
  set K : ℂ → ℝ := fun w ↦ ∑ z ∈ hfin.toFinset, (n z : ℝ) * planarNewtonianKernel (w - z)
  have hs : ContDiff ℝ 2 (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) := contDiff_normSq hp hq
  have hsne : ∀ {w}, sectionValue x w ≠ 0 → 4 * (x w 2 ^ 2 + x w 3 ^ 2) ≠ 0 := fun hw ↦
    mul_ne_zero four_ne_zero (mt (sectionValue_eq_zero_iff x _).mpr hw)
  -- Off the zeros every kernel term is harmonic.
  have hKh : ∀ w, sectionValue x w ≠ 0 → HarmonicAt (fun y ↦ 4 * π * K y) w := fun w hw ↦
    (HarmonicAt.sum (f := fun z y ↦ (n z : ℝ) * planarNewtonianKernel (y - z))
      fun z hz ↦ (harmonicAt_planarNewtonianKernel_sub fun h ↦ hw <| by
        rw [h]; exact (Set.Finite.mem_toFinset hfin).mp hz).const_smul
          (c := (n z : ℝ))).const_smul (c := 4 * π)
  have huc : ∀ w, sectionValue x w ≠ 0 → ContDiffAt ℝ 2 (fun y ↦ L y + 4 * π * K y) w :=
    fun w hw ↦ (hs.contDiffAt.log (hsne hw)).add (hKh w hw).1
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_eq_of_eventuallyEq_nhdsNE
    (exists_contDiffAt_eventuallyEq_log_normSq_add hb₁ hb₂ hp hq hsol hfin hn)
  have hgu' : ∀ w, sectionValue x w ≠ 0 → g =ᶠ[𝓝 w] fun y ↦ L y + 4 * π * K y :=
    fun w hw ↦ Filter.eventually_of_mem (hfin.isClosed.isOpen_compl.mem_nhds hw)
      fun w' hw' ↦ hgu w' (huc w' hw').continuousAt
  -- The Laplacian of `g` is `(|α|² - 1) / 4` everywhere: off the zeros by the scalar equation,
  -- since the kernel terms are harmonic there, and at the zeros by continuity.
  have hΔ : Δ g = fun w ↦ (4 * (x w 2 ^ 2 + x w 3 ^ 2) - 1) / 4 := by
    refine Continuous.ext_on (Set.Countable.dense_compl ℝ hfin.countable) hg.continuous_laplacian
      ((hs.continuous.sub continuous_const).div_const 4) fun w hw ↦ ?_
    have hw' : sectionValue x w ≠ 0 := hw
    have hα : x w 2 ^ 2 + x w 3 ^ 2 ≠ 0 := fun h ↦ hsne hw' (by rw [h, mul_zero])
    rw [(laplacian_congr_nhds (hgu' w hw')).eq_of_nhds]
    -- Write `L + 4π K` as a sum of functions to apply additivity of the Laplacian.
    change Δ (L + fun y ↦ 4 * π * K y) w = _
    rw [ContDiffAt.laplacian_add (hs.contDiffAt.log (hsne hw')) (hKh w hw').1,
      laplacian_log_normSq_of_equation_eq_zero hp.contDiffAt hq.contDiffAt hα
        (Eventually.of_forall hsol), (hKh w hw').2.self_of_nhds, Pi.zero_apply, add_zero]
  exact ⟨g, hg, hΔ, fun w hw ↦ hgu w (huc w hw).continuousAt⟩

/-- **The distributional scalar equation of a plane vortex.** Let `x` be a `C²` vortex whose
section `α` has finitely many zeros, and let `n z` be the multiplicity of the zero `z`, in the
sense that `α(w) = (w - z) ^ n z * v(w)` near `z` with `v` continuous and nonzero at `z`. Then
`Δ log |α|² = (|α|² - 1) / 4 + 4π ∑ n_z δ_z` as distributions: for every test function `φ`,
`∫ Δφ log |α|² = ∫ φ (|α|² - 1) / 4 + 4π ∑ᶠ z, n_z φ(z)`. -/
theorem integral_laplacian_mul_log_normSq
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0) (hfin : {z | sectionValue x z = 0}.Finite) {n : ℂ → ℕ}
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContinuousAt v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, sectionValue x w = (w - z) ^ n z * v w)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ)) :
    ∫ z, Δ (φ : ℂ → ℝ) z * Real.log (4 * (x z 2 ^ 2 + x z 3 ^ 2)) =
      (∫ z, φ z * ((4 * (x z 2 ^ 2 + x z 3 ^ 2) - 1) / 4)) +
        4 * π * ∑ᶠ z, (n z : ℝ) * φ z := by
  obtain ⟨g, hg, hΔ, hgu⟩ :=
    exists_contDiff_laplacian_eq_log_normSq_add hb₁ hb₂ hp hq hsol hfin hn
  set S := hfin.toFinset
  set K : ℂ → ℝ := fun w ↦ ∑ z ∈ S, (n z : ℝ) * planarNewtonianKernel (w - z) with hK
  -- Integrate against `Δφ`.
  set Φ : ℂ → ℝ := Δ (φ : ℂ → ℝ)
  have hΦc : Continuous Φ := (φ.contDiff.of_le (by simp)).continuous_laplacian
  have hΦs : HasCompactSupport Φ :=
    φ.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset _))
  have hint₁ : Integrable (fun z ↦ Φ z * g z) :=
    (hΦc.mul hg.continuous).integrable_of_hasCompactSupport hΦs.mul_right
  have hintG : ∀ y, Integrable (fun z ↦ Φ z * planarNewtonianKernel (z - y)) := fun y ↦ by
    have hc : Continuous fun z ↦ Φ (z + y) := hΦc.comp (continuous_id.add continuous_const)
    have hcs : HasCompactSupport fun z ↦ Φ (z + y) := hΦs.comp_homeomorph (Homeomorph.addRight y)
    have := (locallyIntegrable_planarNewtonianKernel.integrable_smul_left_of_hasCompactSupport
      hc hcs).comp_sub_right y
    simpa only [smul_eq_mul, sub_add_cancel] using this
  have hΦK : ∀ z, Φ z * K z = ∑ y ∈ S, (n y : ℝ) * (Φ z * planarNewtonianKernel (z - y)) :=
    fun z ↦ by
      rw [hK, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hintK : Integrable (fun z ↦ Φ z * K z) := by
    simp_rw [hΦK]
    exact integrable_finsetSum _ fun y _ ↦ (hintG y).const_mul _
  have hLae : (fun z ↦ Φ z * Real.log (4 * (x z 2 ^ 2 + x z 3 ^ 2))) =ᵐ[volume]
      fun z ↦ Φ z * g z - 4 * π * (Φ z * K z) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hfin.measure_zero volume)] with z hz
    rw [hgu z hz]
    ring
  have hGreen :
      ∫ z, Φ z * g z = ∫ z, φ z * ((4 * (x z 2 ^ 2 + x z 3 ^ 2) - 1) / 4) := by
    have := hg.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    simpa only [smul_eq_mul, hΔ] using this
  have hKint : ∫ z, Φ z * K z = -∑ y ∈ S, (n y : ℝ) * φ y := by
    simp_rw [hΦK]
    rw [integral_finsetSum _ fun y _ ↦ (hintG y).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_const_mul, integral_laplacian_mul_planarNewtonianKernel_sub
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport y, mul_neg]
  have hsum : ∑ᶠ z, (n z : ℝ) * φ z = ∑ y ∈ S, (n y : ℝ) * φ y := by
    refine finsum_eq_sum_of_support_subset _ fun z hz ↦ ?_
    have hnz : n z ≠ 0 := fun h ↦ hz (by simp [h])
    exact (Set.Finite.mem_toFinset hfin).mpr
      (by_contra fun h ↦ hnz (eq_zero_of_sectionValue_ne_zero hn h))
  rw [integral_congr_ae hLae, integral_sub hint₁ (hintK.const_mul _), integral_const_mul, hGreen,
    hKint, hsum]
  ring

/-- The distributional identity for `Δ log |α|²`, tested against `χ h` for a smooth compactly
supported cutoff `χ` that equals `1` at every zero of `α` and a smooth weight `h`:
`∫ Δ(χ h) log |α|² = ∫ χ h (|α|² - 1) / 4 + 4π ∑ᶠ z, n z h(z)`. -/
theorem integral_laplacian_mul_log_normSq_of_eq_one
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0) (hfin : {z | sectionValue x z = 0}.Finite) {n : ℂ → ℕ}
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContinuousAt v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, sectionValue x w = (w - z) ^ n z * v w)
    {χ h : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ z, sectionValue x z = 0 → χ z = 1) (hh : ContDiff ℝ ∞ h) :
    ∫ z, Δ (fun w ↦ χ w * h w) z * Real.log (4 * (x z 2 ^ 2 + x z 3 ^ 2)) =
      (∫ z, χ z * h z * ((4 * (x z 2 ^ 2 + x z 3 ^ 2) - 1) / 4)) +
        4 * π * ∑ᶠ z, (n z : ℝ) * h z := by
  have h := integral_laplacian_mul_log_normSq hb₁ hb₂ hp hq hsol hfin hn
    ⟨fun w ↦ χ w * h w, hχ.mul hh, hχc.mul_right, subset_univ _⟩
  simp only [TestFunction.coe_mk] at h
  rw [h]
  congr 2
  refine finsum_congr fun z ↦ ?_
  by_cases hz : sectionValue x z = 0
  · rw [hχ1 z hz, one_mul]
  · simp [eq_zero_of_sectionValue_ne_zero hn hz]

/-! ### Moments against harmonic weights -/

/-- `‖z‖ʲ log |α|² → 0` at infinity for a vortex with `|α| → 1` at infinity. -/
private theorem tendsto_norm_pow_smul_log_normSq
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (j : ℕ) :
    Tendsto (fun z ↦ ‖z‖ ^ j • Real.log (4 * (x z 2 ^ 2 + x z 3 ^ 2))) (cocompact ℂ) (𝓝 0) := by
  have hlog : (fun z ↦ Real.log (4 * (x z 2 ^ 2 + x z 3 ^ 2))) =O[cocompact ℂ]
      fun z ↦ Real.exp (-(1 / 4 * ‖z‖)) := .of_norm_left <| by
    simpa only [norm_iteratedFDeriv_zero] using (isBigO_iteratedFDeriv_log_normSq hp hq hsol hlim
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) 0).norm_left
  rw [← cobounded_eq_cocompact] at hlog ⊢
  exact (isBigO_norm_pow_smul_of_isBigO_exp_neg_mul_norm j (by norm_num : (1 / 8 : ℝ) < 1 / 4)
    hlog).trans_tendsto (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_norm_cobounded_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8))))

/-- **The moments of a plane vortex against a harmonic weight.** Let `x` be a `C²` vortex on the
whole plane whose section satisfies `|α| → 1` at infinity, with zero multiplicities `n`. Let `h` be
a smooth harmonic function such that `h` and its derivative are `O(‖z‖ᵏ)` at infinity. Then the
modulus defect `1 - |α|²` has the same moment against `h` as `16π` times the counting measure of
the zeros: `∫ h (1 - |α|²) = 16π ∑ᶠ z, n z h(z)`. For `h = 1` this is the flux identity
`TauCeti.Vortex.integral_one_sub_normSq_eq_mul_finsum`. -/
theorem integral_mul_one_sub_normSq_eq_mul_finsum
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {n : ℂ → ℕ}
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContinuousAt v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, sectionValue x w = (w - z) ^ n z * v w) {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hΔ : Δ h = 0) {k : ℕ} (hhk : h =O[cocompact ℂ] fun z ↦ ‖z‖ ^ k)
    (hdhk : fderiv ℝ h =O[cocompact ℂ] fun z ↦ ‖z‖ ^ k) :
    ∫ z, h z * (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) = 16 * π * ∑ᶠ z, (n z : ℝ) * h z := by
  have hfin : {z | sectionValue x z = 0}.Finite :=
    finite_setOfPred_sectionValue_eq_zero (k := 2) (by norm_num) hb₁ hb₂
      (hp.differentiable (by norm_num)) (hq.differentiable (by norm_num))
      (fun w ↦ ⟨by simp [hsol w], by simp [hsol w]⟩) hlim
  set N := ∑ᶠ z, (n z : ℝ) * h z
  set s : ℂ → ℝ := fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2) with hs
  set F : ℂ → ℝ := fun z ↦ (s z - 1) / 4 with hF
  -- The weighted defect is integrable.
  have hhF : Integrable fun z ↦ h z * F z := by
    refine ((integrable_one_sub_normSq_smul_of_isBigO volume hp hq hsol hlim hh.continuous
      hhk).const_mul (-1 / 4)).congr (.of_forall fun z ↦ ?_)
    simp only [hF, hs, smul_eq_mul]
    ring
  -- Dilated cutoffs `χ_m`, equal to `1` on a disc of radius `R m` containing every zero.
  obtain ⟨Cχ, hCχ⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := ℂ)
  obtain ⟨R₀, hR₀⟩ := hfin.isBounded.subset_closedBall 0
  set R : ℕ → ℝ := fun m ↦ m + (max R₀ 0 + 1) with hR
  have hRpos : ∀ m, 0 < R m := fun m ↦ by positivity
  have hRm : ∀ m : ℕ, (m : ℝ) ≤ R m := fun m ↦ by simp only [hR]; linarith [le_max_right R₀ 0]
  have hR₀m : ∀ m, R₀ < R m := fun m ↦ by
    simp only [hR]; linarith [le_max_left R₀ 0, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  choose χ hχ hχc hχ1 hχ0 hχD hχΔ hχI using fun m ↦ hCχ (R m) (hRpos m)
  -- The distributional identity tested against `χ_m h`.
  have hid : ∀ m, ∫ z, Δ (fun w ↦ χ m w * h w) z * Real.log (s z) =
      (∫ z, χ m z • (h z * F z)) + 4 * π * N := fun m ↦ by
    rw [integral_laplacian_mul_log_normSq_of_eq_one hb₁ hb₂ hp hq hsol hfin hn (hχ m) (hχc m)
      (fun z hz ↦ (hχ1 m z ((mem_closedBall_zero_iff.mp (hR₀ hz)).trans_lt (hR₀m m))).self_of_nhds)
      hh]
    congr 1
    exact integral_congr_ae (.of_forall fun z ↦ by simp only [hF, smul_eq_mul]; ring)
  -- As `m → ∞` the left side tends to `0` and the right side to `∫ h F + 4π N`.
  have hRt : Tendsto R atTop atTop := tendsto_atTop_mono hRm tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun m ↦ ∫ z, Δ (fun w ↦ χ m w * h w) z * Real.log (s z)) atTop (𝓝 0) := by
    simpa only [smul_eq_mul] using tendsto_integral_laplacian_mul_smul_of_tendsto_cocompact
      volume Complex.finrank_real_complex hRt (fun m ↦ (hχ m).of_le (by simp)) hχ1 hχ0 hχD hχΔ
      (hh.of_le (by simp)) hΔ hhk hdhk (tendsto_norm_pow_smul_log_normSq hp hq hsol hlim (k + 1))
  have hB : Tendsto (fun m ↦ ∫ z, χ m z • (h z * F z)) atTop (𝓝 (∫ z, h z * F z)) :=
    tendsto_integral_smul_of_eq_one_ball hRt (fun m ↦ (hχ m).continuous.aestronglyMeasurable)
      (fun m z hz ↦ (hχ1 m z hz).self_of_nhds) hχI hhF
  have hzero := tendsto_nhds_unique (by simpa only [hid] using hB.add_const (4 * π * N)) hA
  have h4 : ∀ z, h z * (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) = -4 * (h z * F z) := fun z ↦ by
    simp only [hF, hs]
    ring
  rw [integral_congr_ae (.of_forall h4), integral_const_mul]
  linarith

/-- **The flux identity for a plane vortex.** Let `x` be a `C²` vortex on the whole plane whose
section satisfies `|α| → 1` at infinity, and let `n z` be the multiplicity of the zero `z` of
`α`, in the sense that `α(w) = (w - z) ^ n z * v(w)` near `z` with `v` continuous and nonzero at
`z`. Then `∫ (1 - |α|²) = 16π ∑ᶠ z, n z`. -/
theorem integral_one_sub_normSq_eq_mul_finsum
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {n : ℂ → ℕ}
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContinuousAt v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, sectionValue x w = (w - z) ^ n z * v w) :
    ∫ z, (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) = 16 * π * ∑ᶠ z, (n z : ℝ) := by
  have hd : fderiv ℝ (fun _ : ℂ ↦ (1 : ℝ)) =O[cocompact ℂ] fun z ↦ ‖z‖ ^ 0 := by
    rw [fderiv_fun_const]
    exact isBigO_zero _ _
  simpa using integral_mul_one_sub_normSq_eq_mul_finsum hb₁ hb₂ hp hq hsol hlim hn
    (h := fun _ ↦ 1) contDiff_const laplacian_const
    ((isBigO_refl (fun _ : ℂ ↦ (1 : ℝ)) _).congr_right fun z ↦ (pow_zero _).symm) hd

/-- **The total flux of a plane vortex is the number of its zeros.** Let `x` be a `C²` vortex on
the whole plane whose section satisfies `|α| → 1` at infinity, and let `n z` be the multiplicity
of the zero `z` of `α`. Then the curvature coefficient `∂₁ b₂ - ∂₂ b₁` integrates to
`-2π ∑ᶠ z, n z`; equivalently, since `iF_a = -(∂₁ b₂ - ∂₂ b₁) ds ∧ dt`, the flux
`(2π)⁻¹ ∫ iF_a` is the number of zeros of `α`, counted with multiplicity. -/
theorem integral_curvature_eq_neg_mul_finsum
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {n : ℂ → ℕ}
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContinuousAt v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, sectionValue x w = (w - z) ^ n z * v w) :
    ∫ z, curvature x z = -(2 * π * ∑ᶠ z, (n z : ℝ)) := by
  have h : (fun z ↦ curvature x z) = fun z ↦ -((1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8) :=
    funext fun z ↦ by rw [curvature_apply]; exact curvature_eq_of_equation_eq_zero (hsol z)
  rw [h, integral_neg, integral_div,
    integral_one_sub_normSq_eq_mul_finsum hb₁ hb₂ hp hq hsol hlim hn]
  ring

/-! ### The flux of a framed vortex -/

/-- **The flux identity in terms of the zero divisor.** For a `C²` vortex on the whole plane with
`|α| → 1` at infinity and zero divisor `D`, `∫ (1 - |α|²) = 16π deg D`. -/
theorem integral_one_sub_normSq_eq_mul_card
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · D)) :
    ∫ z, (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) = 16 * π * Multiset.card D := by
  rw [integral_one_sub_normSq_eq_mul_finsum hb₁ hb₂ hp hq hsol hlim
    (isZeroMultiplicity_iff.1 hD), Multiset.finsum_count_eq_card]

/-! ### The modulus defect in terms of the section -/

/-- A `C²` vortex on the whole plane with `|α| → 1` at infinity has `|α|² ≤ 1`. -/
theorem sq_norm_sectionValue_le_one (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (z : ℂ) :
    ‖sectionValue x z‖ ^ 2 ≤ 1 := by
  rw [sq_norm_sectionValue]
  exact normSq_le_one_of_tendsto ((contDiff_piLp 2).1 hx 2) ((contDiff_piLp 2).1 hx 3) hsol hlim z

/-- A `C²` vortex on the whole plane with `|α| → 1` at infinity has `|α| ≤ 1`. -/
theorem norm_sectionValue_le_one (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (z : ℂ) :
    ‖sectionValue x z‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).1 (sq_norm_sectionValue_le_one hx hsol hlim z)

/-- A smooth vortex with `|α| → 1` at infinity and `|D α| ≤ B` has `|∇ |α|²| ≤ 2 B`, since
`|α| ≤ 1`. -/
theorem norm_fderiv_sq_norm_sectionValue_le {m : ℕ} {B : ℝ} (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hB : ∀ z, ‖fderiv ℝ (sectionValue x) z‖ ≤ B) (z : ℂ) :
    ‖fderiv ℝ (fun w ↦ ‖sectionValue x w‖ ^ 2) z‖ ≤ 2 * B := by
  have h₁ := norm_sectionValue_le_one (hx.of_le (by simp)) hsol
    (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe) z
  refine (norm_fderiv_norm_sq_le
    (differentiableAt_sectionValue_of_differentiableAt (hx.differentiable (by simp) z))).trans ?_
  nlinarith [norm_nonneg (sectionValue x z), norm_nonneg (fderiv ℝ (sectionValue x) z), hB z]

/-- The modulus defect `1 - |α|²` of a `C²` vortex on the whole plane with `|α| → 1` at infinity is
nonnegative. -/
theorem one_sub_sq_norm_sectionValue_nonneg (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (z : ℂ) :
    0 ≤ 1 - ‖sectionValue x z‖ ^ 2 :=
  sub_nonneg.2 (sq_norm_sectionValue_le_one hx hsol hlim z)

/-- The modulus defect `1 - |α|²` of a `C²` vortex on the whole plane with `|α| → 1` at infinity
is integrable. -/
theorem integrable_one_sub_sq_norm_sectionValue {μ : Measure ℂ} [μ.IsAddHaarMeasure]
    (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    Integrable (fun z ↦ 1 - ‖sectionValue x z‖ ^ 2) μ := by
  simpa only [sq_norm_sectionValue] using integrable_one_sub_normSq μ ((contDiff_piLp 2).1 hx 2)
    ((contDiff_piLp 2).1 hx 3) hsol hlim

/-- The second moment of the modulus defect about any point is finite: for a `C²` vortex on the
whole plane with `|α| → 1` at infinity, `|z - z₀|² (1 - |α|²)` is integrable. -/
theorem integrable_norm_sub_sq_mul_one_sub_sq_norm_sectionValue {μ : Measure ℂ}
    [μ.IsAddHaarMeasure] (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (z₀ : ℂ) :
    Integrable (fun z ↦ ‖z - z₀‖ ^ 2 * (1 - ‖sectionValue x z‖ ^ 2)) μ := by
  have hcont : Continuous fun z ↦ 1 - ‖sectionValue x z‖ ^ 2 := by
    have := continuous_sectionValue hx.continuous
    fun_prop
  have hf : Integrable (fun z ↦ 1 - ‖sectionValue x z‖ ^ 2) μ :=
    integrable_one_sub_sq_norm_sectionValue hx hsol hlim
  have hf2 : Integrable (fun z ↦ ‖z‖ ^ 2 * (1 - ‖sectionValue x z‖ ^ 2)) μ := by
    simp_rw [sq_norm_sectionValue, mul_comm (‖_‖ ^ 2)]
    exact integrable_one_sub_normSq_smul_of_isBigO μ ((contDiff_piLp 2).1 hx 2)
      ((contDiff_piLp 2).1 hx 3) hsol hlim (g := fun z ↦ ‖z‖ ^ 2) (by fun_prop) (k := 2)
      (isBigO_refl _ _)
  -- `|z - z₀|² ≤ 2 |z|² + 2 |z₀|²`.
  refine ((hf2.const_mul 2).add (hf.const_mul (2 * ‖z₀‖ ^ 2))).mono'
    (((continuous_norm.comp (continuous_sub_right z₀)).pow 2).mul hcont).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  have h := one_sub_sq_norm_sectionValue_nonneg hx hsol hlim z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) h)]
  have : ‖z - z₀‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖z₀‖ ^ 2 := by
    nlinarith [norm_sub_le z z₀, norm_nonneg (z - z₀), norm_nonneg z, norm_nonneg z₀,
      sq_nonneg (‖z‖ - ‖z₀‖)]
  have := mul_le_mul_of_nonneg_right this h
  simp only [Pi.add_apply]
  linarith

/-- The modulus defect `1 - |α|²` of a `C²` vortex on the whole plane with `|α| → 1` at infinity
beats every polynomial weight: `|z|ʲ (1 - |α|²) → 0` at infinity. -/
theorem tendsto_norm_pow_mul_one_sub_sq_norm_sectionValue (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (j : ℕ) :
    Tendsto (fun z ↦ ‖z‖ ^ j * (1 - ‖sectionValue x z‖ ^ 2)) (cocompact ℂ) (𝓝 0) := by
  have hexp : Tendsto (fun z : ℂ ↦ Real.exp (-(1 / 8 * ‖z‖))) (cocompact ℂ) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_norm_cocompact_atTop (E := ℂ)).const_mul_atTop (by norm_num))
  simpa only [sq_norm_sectionValue] using (isBigO_norm_pow_mul_one_sub_normSq
    ((contDiff_piLp 2).1 hx 2) ((contDiff_piLp 2).1 hx 3) hsol hlim j).trans_tendsto hexp

/-- **The flux identity in terms of `|α|`.** For a `C²` vortex on the whole plane with `|α| → 1`
at infinity and zero divisor `D`, `∫ (1 - |α|²) = 16π deg D`. -/
theorem integral_one_sub_sq_norm_sectionValue_eq_mul_card (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · D)) :
    ∫ z, (1 - ‖sectionValue x z‖ ^ 2) = 16 * π * Multiset.card D := by
  simpa only [sq_norm_sectionValue] using integral_one_sub_normSq_eq_mul_card
    ((contDiff_piLp 2).1 hx 0) ((contDiff_piLp 2).1 hx 1) ((contDiff_piLp 2).1 hx 2)
    ((contDiff_piLp 2).1 hx 3) hsol hlim hD

/-- **The flux is the degree of the zero divisor.** For a `C²` vortex on the whole plane with
`|α| → 1` at infinity and zero divisor `D`, the curvature coefficient `∂₁ b₂ - ∂₂ b₁` integrates
to `-2π deg D`; equivalently `(2π)⁻¹ ∫ iF_a = deg D`. -/
theorem integral_curvature_eq_neg_mul_card
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · D)) :
    ∫ z, curvature x z = -(2 * π * Multiset.card D) := by
  rw [integral_curvature_eq_neg_mul_finsum hb₁ hb₂ hp hq hsol hlim
    (isZeroMultiplicity_iff.1 hD), Multiset.finsum_count_eq_card]

/-- **The flux identity for a framed plane vortex, modulus form.** Let `x` be a `C²` vortex on the
whole plane whose section has the degree-`m` end framing `α(z) (z / |z|)⁻ᵐ → 1`. Then
`∫ (1 - |α|²) = 16π m`. -/
theorem integral_one_sub_normSq_eq_of_tendsto_sectionValue_mul_inv_pow
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1)) :
    ∫ z, (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) = 16 * π * m := by
  -- The zero divisor `D` of the section has degree `m`.
  obtain ⟨D, hD⟩ := exists_sym_sectionValue_eq_pow_count_mul (k := 2) (by norm_num) hb₁ hb₂
    (hp.differentiable (by norm_num)) (hq.differentiable (by norm_num))
    (fun w ↦ ⟨by simp [hsol w], by simp [hsol w]⟩) hframe
  rw [integral_one_sub_normSq_eq_mul_card hb₁ hb₂ hp hq hsol
    (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe)
    (isZeroMultiplicity_iff.2 fun z ↦ (hD z).imp fun _ hv ↦ ⟨hv.1.continuousAt, hv.2⟩),
    Sym.card_coe]

/-- **The flux of a framed plane vortex is its degree.** Let `x` be a `C²` vortex on the whole
plane whose section has the degree-`m` end framing `α(z) (z / |z|)⁻ᵐ → 1`. Then the curvature
coefficient `∂₁ b₂ - ∂₂ b₁` integrates to `-2π m`; equivalently, since
`iF_a = -(∂₁ b₂ - ∂₂ b₁) ds ∧ dt`, the flux `(2π)⁻¹ ∫ iF_a` is `m`. -/
theorem integral_curvature_eq_of_tendsto_sectionValue_mul_inv_pow
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1)) :
    ∫ z, curvature x z = -(2 * π * m) := by
  have h : (fun z ↦ curvature x z) = fun z ↦ -((1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8) :=
    funext fun z ↦ by rw [curvature_apply]; exact curvature_eq_of_equation_eq_zero (hsol z)
  rw [h, integral_neg, integral_div,
    integral_one_sub_normSq_eq_of_tendsto_sectionValue_mul_inv_pow hb₁ hb₂ hp hq hsol hframe]
  ring

/-- **The flux identity in the affine field space.** For `s > 1`, every `C²` vortex in `A_m^s` has
flux `(2π)⁻¹ ∫ iF_a = m`: its curvature coefficient `∂₁ b₂ - ∂₂ b₁` integrates to `-2π m`. -/
theorem integral_curvature_eq_of_mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)} {m : ℕ} {s : ℝ}
    (hs : 1 < s) (hx : x ∈ framedFieldSpace f m s)
    (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
    (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
    (hsol : ∀ z, equation x z = 0) :
    ∫ z, curvature x z = -(2 * π * m) := by
  have hcont : Continuous x :=
    (contDiff_euclidean.2 fun i ↦ by fin_cases i <;> assumption).continuous
  exact integral_curvature_eq_of_tendsto_sectionValue_mul_inv_pow hb₁ hb₂ hp hq hsol
    (tendsto_sectionValue_mul_inv_pow hs hx hcont)

end TauCeti.Vortex
