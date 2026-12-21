/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Calculus.ContDiff.Removable
import TauCeti.Analysis.Complex.ZeroMultiplicity
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.SpecialFunctions.Log.NormSq

/-!
# The distributional Laplacian of `log |f|²` across the zeros of `f`

Let `f : ℂ → ℂ` have finitely many zeros, and near every point `z` factor as
`f(w) = (w - z) ^ n(z) v(w)` with `v` of class `C²` at `z` and `v(z) ≠ 0`; the exponent `n(z)` is
the multiplicity of the zero `z`, and it is `0` where `f` does not vanish. Suppose that away from
the zeros the Laplacian of `log |f|²` is a continuous function `L`. Then, as distributions,

`Δ log |f|² = L + 4π ∑_z n(z) δ_z`

(`TauCeti.integral_laplacian_mul_log_norm_sq`). Indeed near a zero `z`, `log |f|²` differs from
the `C²` function `log |v|²` by `2 n(z) log |w - z|`, which is `-4π n(z)` times the planar
Newtonian kernel `G(w - z)` (`TauCeti.planarNewtonianKernel`), a fundamental solution of `-Δ`
(`TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub`). Adding `4π ∑_z n(z) G(· - z)` to
`log |f|²` therefore removes every singularity and leaves a `C²` function, whose Laplacian is `L`
away from the zeros, since the kernel terms are harmonic there, and so everywhere by continuity;
Green's second identity applies to it.

This is the argument principle in the form used for the vortex equations and for holomorphic
sections of Hermitian lines: if `α` is holomorphic for the connection `i b`, then off its zeros
`Δ log |α|² = 2 db(∂ₛ, ∂ₜ)`, and the identity counts the zeros of `α` against test functions.

## Main results

* `TauCeti.integral_laplacian_mul_log_norm_sq`: `Δ log |f|² = L + 4π ∑_z n(z) δ_z` as
  distributions.
* `TauCeti.locallyIntegrable_log_norm_sq`: `log |f|²` is locally integrable.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Filter Set MeasureTheory InnerProductSpace Laplacian
open scoped Topology Distributions ContDiff Real

namespace TauCeti

variable {f : ℂ → ℂ} {n : ℂ → ℕ}

/-- Local factorizations with `C²` factors make `n` a zero multiplicity function of `f`. -/
private theorem isZeroMultiplicity_of_contDiffAt
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContDiffAt ℝ 2 v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, f w = (w - z) ^ n z * v w) :
    IsZeroMultiplicity f n :=
  isZeroMultiplicity_iff.2 fun z ↦ (hn z).imp fun _ h ↦ ⟨h.1.continuousAt, h.2⟩

/-- A function with `C²` local factorizations at every point is `C²` at every point where it does
not vanish. -/
private theorem contDiffAt_of_ne_zero
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContDiffAt ℝ 2 v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, f w = (w - z) ^ n z * v w)
    {z : ℂ} (hz : f z ≠ 0) : ContDiffAt ℝ 2 f z := by
  obtain ⟨v, hv, -, hfac⟩ := hn z
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [hfac] with w hw
  rw [hw, (isZeroMultiplicity_of_contDiffAt hn).eq_zero_iff.2 hz, pow_zero, one_mul]

/-- Near each point `z₀`, and off `z₀`, the function `log |f|² + 4π ∑ n_z G(· - z)` agrees with a
function `C²` at `z₀`: writing `f = (w - z₀) ^ n z₀ * v` with `v` of class `C²`, the singular part
`2 n_{z₀} log |w - z₀| = -4π n_{z₀} G(w - z₀)` of `log |f|²` cancels. -/
private theorem exists_contDiffAt_eventuallyEq_log_norm_sq_add
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContDiffAt ℝ 2 v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, f w = (w - z) ^ n z * v w)
    (hfin : {z | f z = 0}.Finite) (z₀ : ℂ) :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ 2 g z₀ ∧
      (fun w ↦ Real.log (‖f w‖ ^ 2) +
        4 * π * ∑ z ∈ hfin.toFinset, (n z : ℝ) * planarNewtonianKernel (w - z)) =ᶠ[𝓝[≠] z₀] g := by
  set S := hfin.toFinset
  obtain ⟨v, hv, hv₀, hfac⟩ := hn z₀
  refine ⟨fun w ↦ Real.log (‖v w‖ ^ 2) +
    4 * π * ∑ z ∈ S.erase z₀, (n z : ℝ) * planarNewtonianKernel (w - z), ?_, ?_⟩
  · exact (hv.log_norm_sq ℂ hv₀).add
      (contDiffAt_const.mul (ContDiffAt.sum fun z hz ↦ contDiffAt_const.mul
        (contDiffAt_planarNewtonianKernel_sub (Finset.ne_of_mem_erase hz).symm)))
  -- Split off the term of the sum at `z₀`; it vanishes when `z₀` is not a zero.
  have hsplit : ∀ w, ∑ z ∈ S, (n z : ℝ) * planarNewtonianKernel (w - z) =
      (n z₀ : ℝ) * planarNewtonianKernel (w - z₀) +
        ∑ z ∈ S.erase z₀, (n z : ℝ) * planarNewtonianKernel (w - z) := by
    intro w
    by_cases h : z₀ ∈ S
    · exact (Finset.add_sum_erase S _ h).symm
    · rw [Finset.erase_eq_of_notMem h, (isZeroMultiplicity_of_contDiffAt hn).eq_zero_iff.2
        fun h' ↦ h ((Set.Finite.mem_toFinset hfin).mpr h')]
      simp
  filter_upwards [nhdsWithin_le_nhds hfac,
    nhdsWithin_le_nhds (hv.continuousAt.eventually_ne hv₀), self_mem_nhdsWithin]
    with w hw hvw hwz
  have hwz' : ‖w - z₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwz)
  have hlog : Real.log (‖f w‖ ^ 2) =
      2 * n z₀ * Real.log ‖w - z₀‖ + Real.log (‖v w‖ ^ 2) := by
    rw [hw]
    simp [norm_pow, Real.log_mul, Real.log_pow, hwz', hvw]
    ring
  rw [hsplit w, hlog, planarNewtonianKernel_def]
  field_simp
  ring

/-- The regular part of `log |f|²`: adding `4π ∑ n_z G(· - z)`, for the planar Newtonian kernel
`G`, to `log |f|²` off the zeros gives a `C²` function. -/
private theorem exists_contDiff_eq_log_norm_sq_add
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContDiffAt ℝ 2 v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, f w = (w - z) ^ n z * v w)
    (hfin : {z | f z = 0}.Finite) :
    ∃ g : ℂ → ℝ, ContDiff ℝ 2 g ∧
      ∀ w, f w ≠ 0 → g w = Real.log (‖f w‖ ^ 2) +
        4 * π * ∑ z ∈ hfin.toFinset, (n z : ℝ) * planarNewtonianKernel (w - z) := by
  -- Off the zeros, `log |f|²` and every kernel term are `C²`.
  have huc : ∀ w, f w ≠ 0 → ContDiffAt ℝ 2 (fun y ↦ Real.log (‖f y‖ ^ 2) +
      4 * π * ∑ z ∈ hfin.toFinset, (n z : ℝ) * planarNewtonianKernel (y - z)) w := fun w hw ↦
    ((contDiffAt_of_ne_zero hn hw).log_norm_sq ℂ hw).add (contDiffAt_const.mul
      (ContDiffAt.sum fun z hz ↦ contDiffAt_const.mul (contDiffAt_planarNewtonianKernel_sub
        fun h ↦ hw (h ▸ (Set.Finite.mem_toFinset hfin).mp hz))))
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_eq_of_eventuallyEq_nhdsNE
    (exists_contDiffAt_eventuallyEq_log_norm_sq_add hn hfin)
  exact ⟨g, hg, fun w hw ↦ hgu w (huc w hw).continuousAt⟩

/-- The regular part of `log |f|²`: adding `4π ∑ n_z G(· - z)`, for the planar Newtonian kernel
`G`, to `log |f|²` off the zeros gives a `C²` function whose Laplacian is `L`. -/
private theorem exists_contDiff_laplacian_eq_log_norm_sq_add
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContDiffAt ℝ 2 v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, f w = (w - z) ^ n z * v w)
    (hfin : {z | f z = 0}.Finite) {L : ℂ → ℝ} (hL : Continuous L)
    (hΔ : ∀ z, f z ≠ 0 → Δ (fun w ↦ Real.log (‖f w‖ ^ 2)) z = L z) :
    ∃ g : ℂ → ℝ, ContDiff ℝ 2 g ∧ Δ g = L ∧
      ∀ w, f w ≠ 0 → g w = Real.log (‖f w‖ ^ 2) +
        4 * π * ∑ z ∈ hfin.toFinset, (n z : ℝ) * planarNewtonianKernel (w - z) := by
  set Lg : ℂ → ℝ := fun w ↦ Real.log (‖f w‖ ^ 2)
  set K : ℂ → ℝ := fun w ↦ ∑ z ∈ hfin.toFinset, (n z : ℝ) * planarNewtonianKernel (w - z)
  -- Off the zeros every kernel term is harmonic.
  have hKh : ∀ w, f w ≠ 0 → HarmonicAt (fun y ↦ 4 * π * K y) w := fun w hw ↦
    (HarmonicAt.sum (f := fun z y ↦ (n z : ℝ) * planarNewtonianKernel (y - z))
      fun z hz ↦ (harmonicAt_planarNewtonianKernel_sub fun h ↦ hw <| by
        rw [h]; exact (Set.Finite.mem_toFinset hfin).mp hz).const_smul
          (c := (n z : ℝ))).const_smul (c := 4 * π)
  have hLg : ∀ w, f w ≠ 0 → ContDiffAt ℝ 2 Lg w := fun w hw ↦
    (contDiffAt_of_ne_zero hn hw).log_norm_sq ℂ hw
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_eq_log_norm_sq_add hn hfin
  have hgu' : ∀ w, f w ≠ 0 → g =ᶠ[𝓝 w] fun y ↦ Lg y + 4 * π * K y :=
    fun w hw ↦ Filter.eventually_of_mem (hfin.isClosed.isOpen_compl.mem_nhds hw) hgu
  -- The Laplacian of `g` is `L` everywhere: off the zeros since the kernel terms are harmonic
  -- there, and at the zeros by continuity.
  have hgΔ : Δ g = L := by
    refine Continuous.ext_on (Set.Countable.dense_compl ℝ hfin.countable) hg.continuous_laplacian
      hL fun w hw ↦ ?_
    have hw' : f w ≠ 0 := hw
    rw [(laplacian_congr_nhds (hgu' w hw')).eq_of_nhds]
    -- Write `Lg + 4π K` as a sum of functions to apply additivity of the Laplacian.
    change Δ (Lg + fun y ↦ 4 * π * K y) w = _
    rw [ContDiffAt.laplacian_add (hLg w hw') (hKh w hw').1, hΔ w hw',
      (hKh w hw').2.self_of_nhds, Pi.zero_apply, add_zero]
  exact ⟨g, hg, hgΔ, hgu⟩

/-- **The distributional Laplacian of `log |f|²`.** Let `f : ℂ → ℂ` have finitely many zeros and,
near every point `z`, factor as `f(w) = (w - z) ^ n z * v(w)` with `v` of class `C²` at `z` and
`v(z) ≠ 0`. If the Laplacian of `log |f|²` is a continuous function `L` away from the zeros, then
`Δ log |f|² = L + 4π ∑ n_z δ_z` as distributions: for every test function `φ`,
`∫ Δφ log |f|² = ∫ φ L + 4π ∑ᶠ z, n_z φ(z)`. -/
theorem integral_laplacian_mul_log_norm_sq
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContDiffAt ℝ 2 v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, f w = (w - z) ^ n z * v w)
    (hfin : {z | f z = 0}.Finite) {L : ℂ → ℝ} (hL : Continuous L)
    (hΔ : ∀ z, f z ≠ 0 → Δ (fun w ↦ Real.log (‖f w‖ ^ 2)) z = L z)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ)) :
    ∫ z, Δ (φ : ℂ → ℝ) z * Real.log (‖f z‖ ^ 2) =
      (∫ z, φ z * L z) + 4 * π * ∑ᶠ z, (n z : ℝ) * φ z := by
  obtain ⟨g, hg, hgΔ, hgu⟩ := exists_contDiff_laplacian_eq_log_norm_sq_add hn hfin hL hΔ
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
  have hLae : (fun z ↦ Φ z * Real.log (‖f z‖ ^ 2)) =ᵐ[volume]
      fun z ↦ Φ z * g z - 4 * π * (Φ z * K z) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hfin.measure_zero volume)] with z hz
    rw [hgu z hz]
    ring
  have hGreen : ∫ z, Φ z * g z = ∫ z, φ z * L z := by
    have := hg.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    simpa only [smul_eq_mul, hgΔ] using this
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
      (by_contra fun h ↦ hnz ((isZeroMultiplicity_of_contDiffAt hn).eq_zero_iff.2 h))
  rw [integral_congr_ae hLae, integral_sub hint₁ (hintK.const_mul _), integral_const_mul, hGreen,
    hKint, hsum]
  ring

/-- **`log |f|²` is locally integrable.** Let `f : ℂ → ℂ` have finitely many zeros and, near every
point `z`, factor as `f(w) = (w - z) ^ n z * v(w)` with `v` of class `C²` at `z` and `v(z) ≠ 0`.
Then `log |f|²` is locally integrable: off the zeros it is a `C²` function minus
`4π ∑ n_z G(· - z)`, for the locally integrable planar Newtonian kernel `G`. -/
theorem locallyIntegrable_log_norm_sq
    (hn : ∀ z, ∃ v : ℂ → ℂ, ContDiffAt ℝ 2 v z ∧ v z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, f w = (w - z) ^ n z * v w)
    (hfin : {z | f z = 0}.Finite) :
    LocallyIntegrable fun w ↦ Real.log (‖f w‖ ^ 2) := by
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_eq_log_norm_sq_add hn hfin
  have hK : LocallyIntegrable fun w ↦
      ∑ z ∈ hfin.toFinset, (n z : ℝ) * planarNewtonianKernel (w - z) := by
    refine locallyIntegrable_finsetSum _ fun z _ ↦ ?_
    have h := (locallyIntegrable_planarNewtonianKernel.locallyIntegrableOn univ
      ).comp_add_right_of_mapsTo (h := -z) (mapsTo_univ _ univ)
    rw [locallyIntegrableOn_univ] at h
    simp only [← sub_eq_add_neg] at h
    exact (h.smul (n z : ℝ)).congr (.of_forall fun w ↦ by simp)
  refine (hg.continuous.locallyIntegrable.sub (hK.smul (4 * π))).congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hfin.measure_zero volume)] with w hw
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgu w hw]
  ring

end TauCeti
