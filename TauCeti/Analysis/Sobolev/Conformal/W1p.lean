/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.MeasureTheory.Function.MemLpLoc
public import TauCeti.Topology.ContinuousMap.ExtendZero
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.UniformConvergence
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp
import TauCeti.MeasureTheory.Function.Lp.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The Sobolev spaces `W^{1,p}` of a conformal metric and their Sobolev embedding for `p > 2`

Let `U ⊆ ℝ × ℝ` be open and `ρ` a conformal weight on `U` (`TauCeti.ConformalSobolev.IsWeight`),
the conformal factor of the metric `ρ (ds² + dt²)`. Its area measure is `ρ ds dt`
(`TauCeti.ConformalSobolev.areaMeasure`), and the vectors `ρ^(-1/2) ∂s`, `ρ^(-1/2) ∂t` form an
orthonormal frame. The `W^{1,p}` norm of a section `ξ : U → V` in this metric is therefore the
`Lᵖ(ρ ds dt)` norm of its **orthonormal jet**
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` (`TauCeti.ConformalSobolev.orthonormalJet`). For `p = 2` the
two powers of `ρ` cancel in the derivative term, which is how `TauCeti.ConformalSobolev.H1` is set
up with Lebesgue measure; for `p ≠ 2` they do not, and the space is set up here with the area
measure. Its elements are `Lᵖ` jets whose first component is the value itself, the form taken by
the quasilinear section `TauCeti.quasilinearSection` of the nonlinear Floer operator.

* **The Sobolev space.** `TauCeti.ConformalSobolev.W1p V U ρ p` is the closure in
  `Lᵖ(U, ρ ds dt; V × V × V)` of the orthonormal jets of the test sections
  `TauCeti.ConformalSobolev.testSection`, a complete space. The jets of test sections
  (`TauCeti.ConformalSobolev.toW1p`) are dense in it (`TauCeti.ConformalSobolev.denseRange_toW1p`).
* **The area measure and Lebesgue measure.** On a compact subset of `U` the weight is bounded
  above and below by positive constants, so every function in `Lᵖ(U, ρ ds dt)` is locally `Lᵖ` on
  `U` for Lebesgue measure (`TauCeti.ConformalSobolev.memLpLoc_of_memLp_areaMeasure`), Lebesgue
  measure on `U` is absolutely continuous with respect to the area measure
  (`TauCeti.ConformalSobolev.IsWeight.volume_restrict_absolutelyContinuous`), so a function `η`
  with `√ρ η` vanishing almost everywhere on a subset of full measure in `U` vanishes almost
  everywhere for the area measure
  (`TauCeti.ConformalSobolev.IsWeight.ae_eq_zero_of_sqrt_smul_ae_restrict_eq_zero`),
  multiplication by `√ρ` carries `L²(U, ρ ds dt)` norms to `L²(U)` norms
  (`TauCeti.ConformalSobolev.eLpNorm_eq_of_eqOn_sqrt_smul`), and the Lebesgue
  integral of a function vanishing off `U` is the area integral of its product with `ρ⁻¹`
  (`TauCeti.ConformalSobolev.integral_inv_smul_areaMeasure`, with the scalar forms
  `TauCeti.ConformalSobolev.integral_inv_mul_smul_areaMeasure` and
  `TauCeti.ConformalSobolev.integral_inv_sqrt_mul_smul_areaMeasure`, and the pairing form
  `TauCeti.ConformalSobolev.integral_sqrt_smul_apply_eq_integral_areaMeasure`, in which the
  Lebesgue pairing with `√ρ η` is the area pairing with `η` of `ρ^(-1/2) h`). A function
  continuous on `U` with compact support in `U` lies in every `Lᵖ` of the area measure
  (`TauCeti.ConformalSobolev.memLp_areaMeasure_of_continuousOn`), and so does `ρ^(-1/2)` times the
  extension by zero of a continuous function on a compact subset of `U`, continuously and linearly
  in the function (`TauCeti.ConformalSobolev.invSqrtSmulExtendZeroL`). On a compact subset of `U`
  the area is finite, so `C¹` convergence there gives convergence of the orthonormal jets in
  `Lᵖ(ρ ds dt)` over it
  (`TauCeti.ConformalSobolev.IsWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub`), in particular
  along a family of maps that is jointly `C¹` in a parameter and the point (`IsWeight.`
  `tendsto_eLpNorm_indicator_orthonormalJet_sub_of_contDiffOn_uncurry`, in the same namespace).
* **Comparing two surfaces.** On a set where two weights agree, their area measures agree, even
  for different open sets `U` and `U'` containing it almost everywhere
  (`TauCeti.ConformalSobolev.restrict_areaMeasure_congr`): so `Lᵖ` norms over that set may be
  computed on either surface, as for the pair of pants and its capped surfaces off their caps.
* **Bounded geometry.** The weight has bounded geometry
  (`TauCeti.ConformalSobolev.HasBoundedGeometry`) when for some `c > 0` and `C` the ball of radius
  `c / √(ρ z)` about every point `z` of `U` lies in `U` and `ρ` stays within the factor `C` of `ρ z`
  on it. Such balls have radius about `c` in the metric, and rescaled to unit size they all carry
  uniformly comparable metrics. Surfaces with cylindrical ends, such as the pair of pants with its
  cylindrical metric, are of this kind.
* **Morrey's estimate.** For `p > 2` and a weight of bounded geometry, a map that is `C¹` on `U` is
  bounded at every point of `U` by a constant times the `Lᵖ(ρ ds dt)` norm of its orthonormal jet
  (`TauCeti.ConformalSobolev.HasBoundedGeometry.exists_enorm_le_mul_eLpNorm_orthonormalJet`). The
  proof applies Morrey's bound on the ball of radius `r = c / √(ρ z)`, with its scaling in the
  radius (`TauCeti.exists_enorm_le_rpow_mul_eLpNorm_add_rpow_mul_eLpNorm_fderiv_ball`),
  `‖ξ z‖ ≤ M (r ^ (-2 / p) ‖ξ‖_{Lᵖ(B)} + r ^ (1 - 2 / p) ‖Dξ‖_{Lᵖ(B)})`. On the ball the Lebesgue
  norms are controlled by the norm of the orthonormal jet
  (`TauCeti.ConformalSobolev.eLpNorm_volume_restrict_le_mul_eLpNorm_orthonormalJet`,
  `TauCeti.ConformalSobolev.eLpNorm_fderiv_volume_restrict_le_mul_eLpNorm_orthonormalJet`),
  and the powers of `ρ z` cancel. So the constant depends only on `p` and on the constants `c`
  and `C` of bounded geometry
  (`TauCeti.ConformalSobolev.exists_enorm_le_mul_eLpNorm_orthonormalJet_of_ball`). Hence
  maps `w_k` whose differences `w_k - v` tend to zero in the `W^{1,p}` norm converge to `v`
  uniformly on `U` (`tendstoUniformlyOn_of_tendsto_eLpNorm_orthonormalJet_sub`, in the namespace
  `TauCeti.ConformalSobolev.HasBoundedGeometry`).
* **The Sobolev embedding.** Consequently the inclusion of the test sections into the bounded
  continuous functions extends to a continuous linear map
  `TauCeti.ConformalSobolev.continuousValue p hρ : W^{1,p}_0(U, V) →L[ℝ] (ℝ × ℝ →ᵇ V)` for
  `2 < p < ∞` (`TauCeti.ConformalSobolev.continuousValue_toW1p`), and it is the continuous
  representative of the value of every element: the first component of its `Lᵖ` jet agrees with
  it almost everywhere (`TauCeti.ConformalSobolev.fst_ae_eq_continuousValue`). So convergence in
  `W^{1,p}` implies uniform convergence of the continuous representatives, also when they are added
  to maps, not in the space, whose differences converge in the `W^{1,p}` norm
  (`TauCeti.ConformalSobolev.HasBoundedGeometry.tendstoUniformlyOn_add_continuousValue`), and the
  elements near `0` have representatives of small supremum norm
  (`TauCeti.ConformalSobolev.eventually_norm_continuousValue_lt`). If the
  value of an element agrees almost everywhere with a map continuous on `U`, for instance when the
  element is the class of the orthonormal jet of that map, the representative is that map at every
  point of `U` (`TauCeti.ConformalSobolev.eqOn_continuousValue_of_ae_eq`), and if it is the class
  of the orthonormal jet of `u - w`, adding the representative to `w` gives `u` on `U`
  (`TauCeti.ConformalSobolev.eqOn_add_continuousValue`). The construction
  follows that of the cylinder, `TauCeti.CylinderSobolev.continuousValue` and
  `TauCeti.CylinderSobolev.fst_ae_eq_continuousValue`, and the passage to the continuous
  representative is `TauCeti.ae_comp_eq_of_denseRange`. The norm of the embedding is bounded by
  the constant of Morrey's estimate, hence uniformly over weights with common constants of bounded
  geometry (`TauCeti.ConformalSobolev.exists_forall_norm_continuousValue_le`), as the Newton
  iteration needs along a family of domains whose punctures move.

## References

* L. C. Evans, *Partial Differential Equations*, §5.6.2, Theorem 4 (Morrey's inequality).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on the Sobolev embedding `W^{1,p} ⊂ C⁰` for `p > 2` on surfaces, and Section 3.1, on Sobolev
  spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-! ### The area measure and the orthonormal jet -/

variable (U ρ) in
/-- The area measure `ρ ds dt` of the conformal metric `ρ (ds² + dt²)` on `U`. -/
def areaMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict U).withDensity fun z ↦ ENNReal.ofReal (ρ z)

theorem areaMeasure_def :
    areaMeasure U ρ = (volume.restrict U).withDensity fun z ↦ ENNReal.ofReal (ρ z) :=
  (rfl)

/-- The area of a measurable set is the integral of the weight over the part of the set in `U`. -/
theorem areaMeasure_apply {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    areaMeasure U ρ s = ∫⁻ z in s ∩ U, ENNReal.ofReal (ρ z) := by
  rw [areaMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- The area measure of a conformal metric is `σ`-finite, as a measure with a real density with
respect to Lebesgue measure on `U`. In particular it is `s`-finite, and with the countably generated
Borel sets of `ℝ × ℝ` this makes its `Lᵖ` spaces of a separable space of values second countable for
`p < ∞` (`MeasureTheory.Lp.SecondCountableTopology`). -/
instance : SigmaFinite (areaMeasure U ρ) := by
  rw [areaMeasure_def]
  infer_instance

/-- The area measure of a conformal metric on a measurable set `U` is carried by `U`. -/
theorem ae_areaMeasure_mem (hU : MeasurableSet U) : ∀ᵐ z ∂areaMeasure U ρ, z ∈ U :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hU)

/-- The area measure of a conformal metric on `U` is absolutely continuous with respect to
Lebesgue measure on `U`. -/
theorem areaMeasure_absolutelyContinuous : areaMeasure U ρ ≪ volume.restrict U :=
  withDensity_absolutelyContinuous _ _

/-- A set on which `|w - b|² ≤ Q` and `ρ ≤ M` has area at most `π A` in the metric `ρ |dw|²`, for
every `A ≥ M Q`. -/
theorem areaMeasure_le_of_forall_norm_sub_sq_le {S : Set (ℝ × ℝ)} {b : ℂ} {Q M A : ℝ}
    (hA : M * Q ≤ A)
    (hS : ∀ z ∈ S, ‖Complex.equivRealProdCLM.symm z - b‖ ^ 2 ≤ Q ∧ ρ z ≤ M) :
    areaMeasure U ρ S ≤ ENNReal.ofReal A * NNReal.pi := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have hQ : 0 ≤ Q := (sq_nonneg _).trans (hS z₀ hz₀).1
  have hsub : S ⊆ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall b √Q := fun z hz ↦ by
    rw [mem_preimage, mem_closedBall_iff_norm]
    exact Real.le_sqrt_of_sq_le (hS z hz).1
  rw [areaMeasure_def, withDensity_apply']
  have hρM : ∫⁻ z in S, ENNReal.ofReal (ρ z) ∂volume.restrict U ≤
      ∫⁻ _ in S, ENNReal.ofReal M ∂volume.restrict U :=
    setLIntegral_mono measurable_const fun z hz ↦ ENNReal.ofReal_le_ofReal (hS z hz).2
  -- If `M < 0` the density vanishes on `S`.
  rcases lt_or_ge M 0 with hM | hM
  · exact hρM.trans (by simp [ENNReal.ofReal_of_nonpos hM.le])
  calc _ ≤ ∫⁻ _ in S, ENNReal.ofReal M ∂volume.restrict U := hρM
    _ ≤ ENNReal.ofReal M * volume (Metric.closedBall b √Q) := by
      rw [setLIntegral_const, ← Complex.measurePreserving_equivRealProdCLM_symm.measure_preimage
        measurableSet_closedBall.nullMeasurableSet]
      gcongr
      exact Measure.restrict_le_self
    _ = ENNReal.ofReal (M * Q) * NNReal.pi := by
      rw [Complex.volume_closedBall, ← mul_assoc, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_mul hM, Real.sq_sqrt hQ]
    _ ≤ _ := by gcongr

/-- A conformal weight is almost everywhere measurable for its area measure. -/
theorem IsWeight.aemeasurable (hρ : IsWeight U ρ) : AEMeasurable ρ (areaMeasure U ρ) :=
  (hρ.continuousOn.aemeasurable hρ.isOpen.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- The derivative `ρ^(-1/2) dξ(v)` of a map `ξ` in a direction `v`, rescaled by an almost
everywhere measurable weight as in the orthonormal frame of the metric `ρ (ds² + dt²)`, is almost
everywhere strongly measurable. No differentiability is assumed. -/
theorem aestronglyMeasurable_inv_sqrt_smul_fderiv [CompleteSpace V] [SecondCountableTopology V]
    {μ : Measure (ℝ × ℝ)} (hρ : AEMeasurable ρ μ) (ξ : ℝ × ℝ → V) (v : ℝ × ℝ) :
    AEStronglyMeasurable (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ ξ z v) μ :=
  (Real.continuous_sqrt.measurable.comp_aemeasurable hρ).inv.aestronglyMeasurable.smul
    (aestronglyMeasurable_fderiv_apply_const ℝ ξ v)

/-- The **orthonormal jet** `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of a map `ξ : ℝ × ℝ → V`: its value
and the components of its differential in the orthonormal frame `ρ^(-1/2) ∂s, ρ^(-1/2) ∂t` of the
metric `ρ (ds² + dt²)`. -/
def orthonormalJet (ρ : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) : V × V × V :=
  (ξ z, (√(ρ z))⁻¹ • fderiv ℝ ξ z (1, 0), (√(ρ z))⁻¹ • fderiv ℝ ξ z (0, 1))

/-- The components of the orthonormal jet. -/
theorem orthonormalJet_apply (ρ : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    orthonormalJet ρ ξ z =
      (ξ z, (√(ρ z))⁻¹ • fderiv ℝ ξ z (1, 0), (√(ρ z))⁻¹ • fderiv ℝ ξ z (0, 1)) :=
  (rfl)

/-- Where the weight is positive, the orthonormal jet is the conformal jet
`(√ρ ξ, ∂s ξ, ∂t ξ)` (`TauCeti.ConformalSobolev.jet`) divided by `√ρ`. -/
theorem orthonormalJet_eq_inv_sqrt_smul_jet {z : ℝ × ℝ} (hz : 0 < ρ z) (ξ : ℝ × ℝ → V) :
    orthonormalJet ρ ξ z = (√(ρ z))⁻¹ • jet ρ ξ z := by
  rw [orthonormalJet_apply, jet_apply, Prod.smul_mk, Prod.smul_mk,
    inv_smul_smul₀ (Real.sqrt_pos.2 hz).ne']

/-- The orthonormal jet of the zero map vanishes. -/
@[simp]
theorem orthonormalJet_zero (ρ : ℝ × ℝ → ℝ) : orthonormalJet ρ (0 : ℝ × ℝ → V) = 0 := by
  funext z
  simp [orthonormalJet]

variable {ξ η : ℝ × ℝ → V}

/-- The orthonormal jet is additive on differentiable maps. -/
theorem orthonormalJet_add (hξ : Differentiable ℝ ξ) (hη : Differentiable ℝ η) :
    orthonormalJet ρ (ξ + η) = orthonormalJet ρ ξ + orthonormalJet ρ η := by
  funext z
  simp [orthonormalJet, fderiv_add (hξ z) (hη z)]

/-- The orthonormal jet commutes with scalar multiplication. -/
theorem orthonormalJet_smul (c : ℝ) (ξ : ℝ × ℝ → V) :
    orthonormalJet ρ (c • ξ) = c • orthonormalJet ρ ξ := by
  funext z
  simp [orthonormalJet, fderiv_const_smul_field, smul_comm c]

/-- The orthonormal jets of two maps which agree on an open set `U` agree almost everywhere for the
area measure of `U`. -/
theorem orthonormalJet_ae_eq_of_eqOn (hU : IsOpen U) (h : EqOn ξ η U) :
    orthonormalJet ρ ξ =ᵐ[areaMeasure U ρ] orthonormalJet ρ η := by
  filter_upwards [ae_areaMeasure_mem hU.measurableSet] with z hz
  rw [orthonormalJet_apply, orthonormalJet_apply, h hz,
    (eventuallyEq_of_mem (hU.mem_nhds hz) h).fderiv_eq]

/-- The orthonormal jet of a map vanishes outside its topological support. -/
theorem orthonormalJet_eq_zero_of_notMem_tsupport {z : ℝ × ℝ} (hz : z ∉ tsupport ξ) :
    orthonormalJet ρ ξ z = 0 := by
  have h : ξ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
  simp [orthonormalJet, h.fderiv_eq, h.eq_of_nhds]

/-- The support of the orthonormal jet lies in the topological support of the map. -/
theorem support_orthonormalJet_subset (ρ : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) :
    Function.support (orthonormalJet ρ ξ) ⊆ tsupport ξ := fun _ hz ↦ by
  by_contra h
  exact hz (orthonormalJet_eq_zero_of_notMem_tsupport h)

/-- The value of a map is bounded by its orthonormal jet. -/
theorem norm_le_norm_orthonormalJet (ρ : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ‖ξ z‖ ≤ ‖orthonormalJet ρ ξ z‖ :=
  norm_fst_le (orthonormalJet ρ ξ z)

/-- The orthonormal jet of a map is bounded by its value plus `ρ^(-1/2)` times its differential. -/
theorem norm_orthonormalJet_le (ρ : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ‖orthonormalJet ρ ξ z‖ ≤ ‖ξ z‖ + (√(ρ z))⁻¹ * ‖fderiv ℝ ξ z‖ := by
  have hs : 0 ≤ (√(ρ z))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) :
      ‖(√(ρ z))⁻¹ • fderiv ℝ ξ z v‖ ≤ ‖ξ z‖ + (√(ρ z))⁻¹ * ‖fderiv ℝ ξ z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left (((fderiv ℝ ξ z).le_opNorm_of_le hv).trans_eq
      (mul_one _)) hs).trans (le_add_of_nonneg_left (norm_nonneg _))
  rw [orthonormalJet_apply, Prod.norm_mk, Prod.norm_mk]
  exact max_le (le_add_of_nonneg_right (by positivity)) (max_le (h (1, 0) (by simp))
    (h (0, 1) (by simp)))

/-- The differential of a map at a point where `ρ` is positive is bounded by `2 √ρ` times its
orthonormal jet: it is bounded by twice its conformal jet, which is `√ρ` times the orthonormal
one. -/
theorem norm_fderiv_le_two_mul_sqrt_mul_norm_orthonormalJet {z : ℝ × ℝ} (hz : 0 < ρ z) :
    ‖fderiv ℝ ξ z‖ ≤ 2 * √(ρ z) * ‖orthonormalJet ρ ξ z‖ := by
  have hs : 0 < √(ρ z) := Real.sqrt_pos.2 hz
  rw [orthonormalJet_eq_inv_sqrt_smul_jet hz, norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
    mul_assoc, mul_inv_cancel_left₀ hs.ne']
  exact norm_fderiv_le_two_mul_norm_jet ρ ξ z

/-! ### Orthonormal jets of test sections -/

/-- The orthonormal jet of a map that is `C¹` on `U` is continuous on `U`. -/
theorem continuousOn_orthonormalJet (hρ : IsWeight U ρ) (hξ : ContDiffOn ℝ 1 ξ U) :
    ContinuousOn (orthonormalJet ρ ξ) U := by
  have hd := hξ.continuousOn_fderiv_of_isOpen hρ.isOpen le_rfl
  have hs : ContinuousOn (fun z ↦ (√(ρ z))⁻¹) U :=
    hρ.continuousOn.sqrt.inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hρ.pos z hz)).ne'
  exact hξ.continuousOn.prodMk ((hs.smul (hd.clm_apply continuousOn_const)).prodMk
    (hs.smul (hd.clm_apply continuousOn_const)))

/-- The orthonormal jet of a map that is `C¹` on `U` is almost everywhere strongly measurable for
the area measure. -/
theorem aestronglyMeasurable_orthonormalJet (hρ : IsWeight U ρ) (hξ : ContDiffOn ℝ 1 ξ U) :
    AEStronglyMeasurable (orthonormalJet ρ ξ) (areaMeasure U ρ) :=
  ((continuousOn_orthonormalJet hρ hξ).aestronglyMeasurable hρ.isOpen.measurableSet).mono_ac
    areaMeasure_absolutelyContinuous

/-- The orthonormal jet of a test section is continuous. -/
theorem continuous_orthonormalJet (hρ : IsWeight U ρ) (hξ : ξ ∈ testSection V U) :
    Continuous (orthonormalJet ρ ξ) := by
  obtain ⟨hξ2, -, hξU⟩ := mem_testSection_iff.1 hξ
  exact (continuousOn_orthonormalJet hρ (hξ2.of_le (by norm_num)).contDiffOn)
    |>.continuous_of_tsupport_subset hρ.isOpen
      ((closure_minimal (support_orthonormalJet_subset ρ ξ) (isClosed_tsupport ξ)).trans hξU)

/-- On a compact subset of `U` the weight lies between two constants, the lower one positive. -/
theorem IsWeight.exists_pos_forall_le_and_le (hρ : IsWeight U ρ) {L : Set (ℝ × ℝ)}
    (hL : IsCompact L) (hLU : L ⊆ U) : ∃ a b : ℝ, 0 < a ∧ ∀ y ∈ L, a ≤ ρ y ∧ ρ y ≤ b := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 0, one_pos, by simp⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hL.exists_isMinOn hne (hρ.continuousOn.mono hLU)
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn (hρ.continuousOn.mono hLU)
  refine ⟨ρ y₀, B, hρ.pos y₀ (hLU hy₀), fun y hy ↦ ⟨isMinOn_iff.1 hmin y hy, ?_⟩⟩
  have h := hB y hy
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- A compact subset of `U` has finite area. -/
theorem IsWeight.areaMeasure_lt_top (hρ : IsWeight U ρ) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) : areaMeasure U ρ K < ∞ := by
  obtain ⟨_, M, -, hM⟩ := hρ.exists_pos_forall_le_and_le hK hKU
  rw [areaMeasure_def, withDensity_apply' _ K, Measure.restrict_restrict' hρ.isOpen.measurableSet]
  exact setLIntegral_lt_top_of_le_nnreal ((measure_mono inter_subset_left).trans_lt
    hK.measure_lt_top).ne ⟨M.toNNReal, fun z hz ↦ ENNReal.ofReal_le_ofReal (hM z hz.1).2⟩

/-- **`C¹` convergence on a compact set gives `Lᵖ` convergence of orthonormal jets there.** Let
`w k → u` in `C¹` locally uniformly on `U`, with `u` and every `w k` of class `C¹` on `U`, and let
`K ⊆ U` be compact. If maps `g k` eventually agree with `u` near every point of `K`, then the
`Lᵖ(U, ρ ds dt)` norms over `K` of the orthonormal jets of `w k - g k` tend to zero. -/
theorem IsWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub (hρ : IsWeight U ρ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) {ι : Type*} {l : Filter ι}
    {w g : ι → ℝ × ℝ → V} {u : ℝ × ℝ → V} (p : ℝ≥0∞) (hu : ContDiffOn ℝ 1 u U)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) U)
    (hm : ∀ᶠ k in l, AEStronglyMeasurable (orthonormalJet ρ (w k - g k)) (areaMeasure U ρ))
    (hwu : TendstoLocallyUniformlyOn w u l U)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l U)
    (hg : ∀ᶠ k in l, ∀ z ∈ K, g k =ᶠ[𝓝 z] u) :
    Tendsto (fun k ↦ eLpNorm (K.indicator (orthonormalJet ρ (w k - g k))) p (areaMeasure U ρ))
      l (𝓝 0) := by
  set μ := areaMeasure U ρ
  obtain ⟨a, b, ha, hab⟩ := hρ.exists_pos_forall_le_and_le hK hKU
  have hA : μ K ^ (1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (hρ.areaMeasure_lt_top hK hKU).ne
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  -- Make the jets at most `δ` on `K`, where `δ μ(K) ^ (1 / p) < ε`.
  obtain ⟨c, hc, hcε⟩ := ENNReal.exists_pos_mul_lt hA hε.ne'
  have hc1 : min c 1 ≠ ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  set δ := (min c 1).toReal
  have hδ : 0 < δ := ENNReal.toReal_pos (lt_min hc one_pos).ne' hc1
  set η := δ / (1 + (√a)⁻¹)
  have hη : 0 < η := by positivity
  have hηδ : η * (1 + (√a)⁻¹) = δ := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hwu.eventually_forall_dist_lt hK hKU hη,
    hdwu.eventually_forall_dist_lt hK hKU hη, hg, hm] with k h₁ h₂ hgk hmk
  refine (eLpNorm_mono_ae (hmk.indicator hK.isClosed.measurableSet) (.of_forall fun z ↦ ?_)).trans
    ((eLpNorm_indicator_const_le δ p hK.isClosed.measurableSet.nullMeasurableSet).trans ?_)
  · by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, indicator_of_mem hz, Real.norm_of_nonneg hδ.le]
      -- Near `z` the map `g k` is `u`, so the jet is that of `w k - u`.
      have he : w k - g k =ᶠ[𝓝 z] w k - u :=
        (hgk z hz).mono fun y hy ↦ by simp only [Pi.sub_apply, hy]
      have hj : orthonormalJet ρ (w k - g k) z = orthonormalJet ρ (w k - u) z := by
        rw [orthonormalJet_apply, orthonormalJet_apply, he.eq_of_nhds, he.fderiv_eq]
      have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f U) : DifferentiableAt ℝ f z :=
        (hf.contDiffAt (hρ.isOpen.mem_nhds (hKU hz))).differentiableAt one_ne_zero
      have hv₁ := dist_eq_norm (w k z) (u z) ▸ h₁ z hz
      have hv₂ := dist_eq_norm (fderiv ℝ (w k) z) (fderiv ℝ u z) ▸ h₂ z hz
      have hρz : (√(ρ z))⁻¹ ≤ (√a)⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt (hab z hz).1)
      rw [hj]
      refine (norm_orthonormalJet_le _ _ z).trans ?_
      rw [Pi.sub_apply, fderiv_sub (hd (hw k)) (hd hu)]
      nlinarith [mul_le_mul hρz hv₂.le (norm_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg a))]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, norm_zero, norm_zero]
  · rw [Real.eNorm_of_nonneg hδ.le, ENNReal.ofReal_toReal hc1]
    exact (mul_le_mul_left (min_le_left _ _) _).trans hcε.le

/-- **A jointly `C¹` family has continuous orthonormal jets in `Lᵖ` over compact sets.** If
`(a, z) ↦ w a z` is `C¹` on `s ×ˢ U`, with `s` a neighbourhood of `a₀`, then for every compact
`K ⊆ U` the `Lᵖ(U, ρ ds dt)` norms over `K` of the orthonormal jets of `w a - w a₀` tend to zero as
`a → a₀`. -/
theorem IsWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_contDiffOn_uncurry
    (hρ : IsWeight U ρ) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {w : P → ℝ × ℝ → V} {s : Set P} {a₀ : P} (p : ℝ≥0∞)
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) (s ×ˢ U)) (hs : s ∈ 𝓝 a₀) :
    Tendsto (fun a ↦ eLpNorm (K.indicator (orthonormalJet ρ (w a - w a₀))) p (areaMeasure U ρ))
      (𝓝 a₀) (𝓝 0) := by
  classical
  obtain ⟨h₀, h₁⟩ := hw.tendstoLocallyUniformlyOn_and_fderiv_of_uncurry hs hρ.isOpen
  have hwa {a : P} (ha : a ∈ s) : ContDiffOn ℝ 1 (w a) U :=
    hw.comp (contDiff_prodMk_right a).contDiffOn fun z hz ↦ ⟨ha, hz⟩
  -- Off `s`, where the maps need not be `C¹`, replace them by `w a₀`.
  set c : P → P := fun a ↦ if a ∈ s then a else a₀
  have hca : ∀ᶠ a in 𝓝 a₀, c a = a := mem_of_superset hs fun a ha ↦ ite_eq_left ha
  have hcs (a : P) : c a ∈ s := by
    by_cases ha : a ∈ s
    · simpa only [c, ite_eq_left ha] using ha
    · simpa only [c, ite_eq_right ha] using mem_of_mem_nhds hs
  have hc : Tendsto c (𝓝 a₀) (𝓝 a₀) := tendsto_id.congr' (hca.mono fun _ h ↦ h.symm)
  refine (hρ.tendsto_eLpNorm_indicator_orthonormalJet_sub hK hKU p (hwa (mem_of_mem_nhds hs))
    (fun a ↦ hwa (hcs a)) (g := fun _ ↦ w a₀) (.of_forall fun a ↦
      aestronglyMeasurable_orthonormalJet hρ ((hwa (hcs a)).sub (hwa (mem_of_mem_nhds hs))))
    (h₀.comp_tendsto hc) (h₁.comp_tendsto hc) (.of_forall fun _ _ _ ↦ .rfl)).congr' ?_
  filter_upwards [hca] with a ha
  rw [ha]

/-- The orthonormal jet of a test section lies in `Lᵖ` of the area measure. -/
theorem memLp_orthonormalJet (hρ : IsWeight U ρ) (hξ : ξ ∈ testSection V U) (p : ℝ≥0∞) :
    MemLp (orthonormalJet ρ ξ) p (areaMeasure U ρ) := by
  obtain ⟨-, hξc, hξU⟩ := mem_testSection_iff.1 hξ
  have hc := continuous_orthonormalJet hρ hξ
  obtain ⟨M, hM⟩ :=
    hc.bounded_above_of_compact_support (hξc.mono' (support_orthonormalJet_subset ρ ξ))
  have hfin : areaMeasure U ρ (tsupport ξ) < ∞ := hρ.areaMeasure_lt_top hξc hξU
  have : IsFiniteMeasure ((areaMeasure U ρ).restrict (tsupport ξ)) :=
    isFiniteMeasure_restrict.2 hfin.ne
  rcases eq_or_ne p 0 with rfl | hp0
  · exact (memLp_exponent_zero hc.aestronglyMeasurable).2
      ((measure_mono (support_orthonormalJet_subset ρ ξ)).trans_lt hfin)
  rw [memLp_iff_eLpNorm_of_ne_zero hp0, ← eLpNorm_restrict_eq_of_support_subset
    hc.aestronglyMeasurable (support_orthonormalJet_subset ρ ξ)]
  exact (MemLp.of_bound hc.aestronglyMeasurable M (Eventually.of_forall hM)).eLpNorm_lt_top

/-! ### The area measure and Lebesgue measure -/

/-- **`Lᵖ` of the area measure is locally `Lᵖ` for Lebesgue measure.** A function in
`Lᵖ(U, ρ ds dt)` lies in `Lᵖ` of Lebesgue measure on every compact subset of `U`, on which the
weight is bounded above and below by positive constants. -/
theorem memLpLoc_of_memLp_areaMeasure (hρ : IsWeight U ρ) {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {f : ℝ × ℝ → E} (hf : MemLp f p (areaMeasure U ρ)) : MemLpLoc p U f := by
  have h := (hf.restrict U).memLpLoc
  rwa [areaMeasure_def, memLpLoc_withDensity_iff hρ.continuousOn hρ.pos,
    memLpLoc_restrict_iff] at h

/-- Lebesgue measure on `U` is absolutely continuous with respect to the area measure, whose
density is positive on `U`. -/
theorem IsWeight.volume_restrict_absolutelyContinuous (hρ : IsWeight U ρ) :
    volume.restrict U ≪ areaMeasure U ρ := by
  rw [areaMeasure_def]
  exact absolutelyContinuous_withDensity_ofReal
    (hρ.continuousOn.aemeasurable hρ.isOpen.measurableSet)
    ((ae_restrict_iff' hρ.isOpen.measurableSet).2 (Eventually.of_forall hρ.pos))

/-- **Vanishing on a set of full measure, for the area measure.** Let `ρ` be a conformal weight on
`U` and let `U \ Ω` be a null set. If `√ρ η` vanishes almost everywhere on `Ω` for Lebesgue
measure, then `η` vanishes almost everywhere for the area measure `ρ ds dt`. This is how unique
continuation on a connected open set of full measure, such as the complement of finitely many
points, gives vanishing in the `Lᵖ` spaces of the area measure. -/
theorem IsWeight.ae_eq_zero_of_sqrt_smul_ae_restrict_eq_zero (hρ : IsWeight U ρ)
    {Ω : Set (ℝ × ℝ)} (hUΩ : volume (U \ Ω) = 0) {E : Type*} [AddCommGroup E] [Module ℝ E]
    {η : ℝ × ℝ → E} (h : (fun z ↦ √(ρ z) • η z) =ᵐ[volume.restrict Ω] 0) :
    η =ᵐ[areaMeasure U ρ] 0 := by
  have hUae : volume.restrict U ≤ volume.restrict Ω :=
    Measure.restrict_mono_ae ((ae_subset (μ := volume)).2 hUΩ)
  filter_upwards [areaMeasure_absolutelyContinuous.ae_le (ae_mono hUae h),
    ae_areaMeasure_mem hρ.isOpen.measurableSet] with z hz hzU
  exact (smul_eq_zero_iff_right (Real.sqrt_pos.2 (hρ.pos z hzU)).ne').1 hz

/-- Multiplication by `√ρ` carries the `L²(U, ρ ds dt)` norm to the `L²(U)` norm. -/
theorem eLpNorm_eq_of_eqOn_sqrt_smul (hρ : IsWeight U ρ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ × ℝ → E} (hg : AEStronglyMeasurable g (areaMeasure U ρ))
    (h : ∀ z ∈ U, f z = √(ρ z) • g z) :
    eLpNorm f 2 (volume.restrict U) = eLpNorm g 2 (areaMeasure U ρ) := by
  have hU := hρ.isOpen.measurableSet
  rw [areaMeasure_def, ← eLpNorm_sqrt_smul_eq_eLpNorm_withDensity _ _
    (hρ.continuousOn.aemeasurable hU) (hg.mono_ac hρ.volume_restrict_absolutelyContinuous)]
  exact eLpNorm_congr_ae ((ae_restrict_mem hU).mono h)

/-- A map continuous on `U` whose orthonormal jet vanishes almost everywhere for the area measure
vanishes on `U`. -/
theorem eqOn_zero_of_ae_orthonormalJet_eq_zero (hρ : IsWeight U ρ) (hξ : ContinuousOn ξ U)
    (h : ∀ᵐ z ∂areaMeasure U ρ, orthonormalJet ρ ξ z = 0) : EqOn ξ 0 U :=
  Measure.eqOn_open_of_ae_eq (μ := volume) (hρ.volume_restrict_absolutelyContinuous.ae_le
    (h.mono fun z hz ↦ by simpa [orthonormalJet_apply] using congrArg Prod.fst hz))
    hρ.isOpen hξ continuousOn_const

/-- **Lebesgue integrals against the area measure.** For `h` vanishing outside `U`, the integral
of `ρ⁻¹ h` against the area measure `ρ ds dt` is the Lebesgue integral of `h`. -/
theorem integral_inv_smul_areaMeasure (hρ : IsWeight U ρ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ × ℝ → E} (hh : ∀ z ∉ U, h z = 0) :
    ∫ z, (ρ z)⁻¹ • h z ∂areaMeasure U ρ = ∫ z, h z := by
  have hU := hρ.isOpen.measurableSet
  rw [areaMeasure_def, TauCeti.MeasureTheory.integral_withDensity_ofReal
    (hρ.continuousOn.aemeasurable hU)
    ((ae_restrict_iff' hU).2 (Eventually.of_forall fun z hz ↦ (hρ.pos z hz).le)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hh]
  refine setIntegral_congr_fun hU fun z hz ↦ ?_
  rw [smul_smul, mul_inv_cancel₀ (hρ.pos z hz).ne', one_smul]

/-- For a scalar function `φ` vanishing outside `U`, the integral of `(ρ⁻¹ φ) v` against the area
measure `ρ ds dt` is the Lebesgue integral of `φ v`. -/
theorem integral_inv_mul_smul_areaMeasure (hρ : IsWeight U ρ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ × ℝ → ℝ} (hφ : ∀ z ∉ U, φ z = 0) (v : ℝ × ℝ → E) :
    ∫ z, ((ρ z)⁻¹ * φ z) • v z ∂areaMeasure U ρ = ∫ z, φ z • v z := by
  simp_rw [mul_smul]
  exact integral_inv_smul_areaMeasure hρ fun z hz ↦ by rw [hφ z hz, zero_smul]

/-- For a scalar function `φ` vanishing outside `U`, the integral of `(ρ^(-1/2) φ) v` against the
area measure `ρ ds dt` is the Lebesgue integral of `φ (√ρ v)`. -/
theorem integral_inv_sqrt_mul_smul_areaMeasure (hρ : IsWeight U ρ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ × ℝ → ℝ} (hφ : ∀ z ∉ U, φ z = 0)
    (v : ℝ × ℝ → E) :
    ∫ z, ((√(ρ z))⁻¹ * φ z) • v z ∂areaMeasure U ρ = ∫ z, φ z • (√(ρ z) • v z) := by
  rw [← integral_inv_mul_smul_areaMeasure hρ hφ]
  refine integral_congr_ae ((ae_areaMeasure_mem hρ.isOpen.measurableSet).mono fun z hz ↦ ?_)
  have hρz := hρ.pos z hz
  have hs : (ρ z)⁻¹ = (√(ρ z))⁻¹ * (√(ρ z))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hρz.le]
  dsimp only
  rw [smul_smul, hs]
  congr 1
  field_simp [(Real.sqrt_pos.2 hρz).ne']

/-- For a field `h` vanishing outside `U` and a field `η` of continuous linear maps, the Lebesgue
integral of `(√ρ η) h` is the integral of `η (ρ^(-1/2) h)` against the area measure `ρ ds dt`. -/
theorem integral_sqrt_smul_apply_eq_integral_areaMeasure (hρ : IsWeight U ρ) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (η : ℝ × ℝ → E →L[ℝ] F) {h : ℝ × ℝ → E} (hh : ∀ z ∉ U, h z = 0) :
    ∫ z, (√(ρ z) • η z) (h z) = ∫ z, η z ((√(ρ z))⁻¹ • h z) ∂areaMeasure U ρ := by
  rw [← integral_inv_smul_areaMeasure hρ (h := fun z ↦ (√(ρ z) • η z) (h z))
    fun z hz ↦ by simp [hh z hz]]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hs : (ρ z)⁻¹ * √(ρ z) = (√(ρ z))⁻¹ := by
    rw [inv_mul_eq_div, Real.sqrt_div_self', one_div]
  simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul, hs]

/-- A function continuous on `U` and vanishing outside a compact subset of `U` lies in every `Lᵖ`
of the area measure. -/
theorem memLp_areaMeasure_of_continuousOn (hρ : IsWeight U ρ) {E : Type*}
    [NormedAddCommGroup E] {g : ℝ × ℝ → E} (hg : ContinuousOn g U) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hgK : ∀ z ∉ K, g z = 0) (q : ℝ≥0∞) :
    MemLp g q (areaMeasure U ρ) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.mono hKU)
  have hsupp : Function.support g ⊆ K := fun z hz ↦ by_contra fun h ↦ hz (hgK z h)
  rw [← Set.indicator_eq_self.2 hsupp]
  exact memLp_indicator_of_continuousOn_of_norm_le hK.measurableSet.nullMeasurableSet
    (hρ.areaMeasure_lt_top hK hKU).ne (hg.mono hKU) hM

/-- The function `ρ^(-1/2)`, cut off to a compact subset of `U`, lies in every `Lᵖ` of the area
measure. -/
theorem memLp_indicator_inv_sqrt (hρ : IsWeight U ρ) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (q : ℝ≥0∞) :
    MemLp (K.indicator fun z ↦ (√(ρ z))⁻¹) q (areaMeasure U ρ) := by
  have hc : ContinuousOn (fun z ↦ (√(ρ z))⁻¹) K :=
    ((Real.continuous_sqrt.comp_continuousOn hρ.continuousOn).inv₀ fun z hz ↦
      (Real.sqrt_pos.2 (hρ.pos z hz)).ne').mono hKU
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  exact memLp_indicator_of_continuousOn_of_norm_le hK.measurableSet.nullMeasurableSet
    (hρ.areaMeasure_lt_top hK hKU).ne hc hM

/-! ### Weighted extension by zero from a compact subset -/

section ExtendZero

variable {p : ℝ≥0∞} {K : Set (ℝ × ℝ)} [CompactSpace K]

/-- The product of `ρ^(-1/2)` with the extension by zero of a continuous function on a compact
subset `K` of `ℝ × ℝ` is bounded by the sup norm times the cut-off weight `ρ^(-1/2)`. -/
theorem norm_inv_sqrt_smul_extendZero_le (f : C(K, V)) (z : ℝ × ℝ) :
    ‖(√(ρ z))⁻¹ • f.extendZero z‖ ≤ ‖f‖ * ‖K.indicator (fun z ↦ (√(ρ z))⁻¹) z‖ := by
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (f.norm_extendZero_le z) (norm_nonneg _)
  · rw [f.extendZero_of_notMem hz, smul_zero, norm_zero]
    positivity

/-- The product of `ρ^(-1/2)` with the extension by zero of a continuous function on a compact
subset of `U` lies in every `Lᵖ` of the area measure. -/
theorem memLp_inv_sqrt_smul_extendZero (hρ : IsWeight U ρ) (hKU : K ⊆ U) (f : C(K, V)) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ • f.extendZero z) p (areaMeasure U ρ) :=
  have hK : IsCompact K := isCompact_iff_compactSpace.2 ‹_›
  (memLp_indicator_inv_sqrt hρ hK hKU p).of_le_mul
    ((Real.continuous_sqrt.measurable.comp_aemeasurable
      hρ.aemeasurable).inv.aestronglyMeasurable.smul
      (f.memLp_top_extendZero hK.measurableSet.nullMeasurableSet).aestronglyMeasurable)
    (.of_forall (norm_inv_sqrt_smul_extendZero_le f))

variable [Fact (1 ≤ p)]

variable (p) in
/-- Extension by zero followed by multiplication by `ρ^(-1/2)`, from the continuous functions on a
compact subset `K` of `U` to `Lᵖ(U, ρ ds dt; V)`, as a continuous linear map. -/
def invSqrtSmulExtendZeroL (hρ : IsWeight U ρ) (hKU : K ⊆ U) :
    C(K, V) →L[ℝ] Lp V p (areaMeasure U ρ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_inv_sqrt_smul_extendZero hρ hKU f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ by
          simp only [Pi.add_apply, ContinuousMap.extendZero_add, smul_add])
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ by
          simp only [Pi.smul_apply, ContinuousMap.extendZero_smul, smul_comm c]) }
    ‖(memLp_indicator_inv_sqrt hρ (isCompact_iff_compactSpace.2 ‹_›) hKU p).toLp _‖ fun f ↦ by
      rw [mul_comm]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_inv_sqrt_smul_extendZero hρ hKU f).coeFn_toLp,
        (memLp_indicator_inv_sqrt hρ (isCompact_iff_compactSpace.2 ‹_›) hKU p).coeFn_toLp]
        with z h₁ h₂
      rw [LinearMap.coe_mk, AddHom.coe_mk, h₁, h₂]
      exact norm_inv_sqrt_smul_extendZero_le f z

/-- The weighted extension by zero of `f` is represented by `z ↦ ρ^(-1/2) f(z)` on `K` and `0` off
`K`. -/
theorem coeFn_invSqrtSmulExtendZeroL (hρ : IsWeight U ρ) (hKU : K ⊆ U) (f : C(K, V)) :
    invSqrtSmulExtendZeroL p hρ hKU f =ᵐ[areaMeasure U ρ] fun z ↦ (√(ρ z))⁻¹ • f.extendZero z :=
  (memLp_inv_sqrt_smul_extendZero hρ hKU f).coeFn_toLp

end ExtendZero

/-! ### Weights of bounded geometry and Morrey's estimate -/

/-- A conformal weight `ρ` on `U` has **bounded geometry** when there are constants `c > 0` and `C`
such that, about every point `z` of `U`, the ball of radius `c / √(ρ z)` lies in `U` and on it `ρ`
stays within the factor `C` of `ρ z`. In the metric `ρ (ds² + dt²)` these balls have radius about
`c`, and rescaled to unit size they carry metrics pinched between `C⁻¹` and `C` times the flat
one. The pair of pants with its cylindrical metric is an example
(`TauCeti.Floer.hasBoundedGeometry_cylindricalWeight`). -/
structure HasBoundedGeometry (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) : Prop where
  /-- A weight of bounded geometry is a conformal weight. -/
  isWeight : IsWeight U ρ
  /-- The balls of radius `c / √(ρ z)` lie in `U`, and on them `ρ` is comparable to `ρ z`. -/
  exists_ball : ∃ c > 0, ∃ C : ℝ, ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)),
    y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y

/-- On a measurable set `K` on which `ρ ≤ b`, the area measure is at most `b` times Lebesgue
measure. -/
theorem restrict_areaMeasure_le_smul_volume {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) {b : ℝ}
    (hb : ∀ y ∈ K, ρ y ≤ b) :
    (areaMeasure U ρ).restrict K ≤ ENNReal.ofReal b • (volume : Measure (ℝ × ℝ)) := by
  rw [areaMeasure_def, restrict_withDensity hK]
  calc ((volume.restrict U).restrict K).withDensity (fun z ↦ ENNReal.ofReal (ρ z))
      ≤ ((volume.restrict U).restrict K).withDensity (fun _ ↦ ENNReal.ofReal b) :=
        withDensity_mono ((ae_restrict_iff' hK).2
          (Eventually.of_forall fun y hy ↦ ENNReal.ofReal_le_ofReal (hb y hy)))
    _ = ENNReal.ofReal b • (volume.restrict U).restrict K := withDensity_const _
    _ ≤ ENNReal.ofReal b • (volume : Measure (ℝ × ℝ)) :=
        by gcongr; exact Measure.restrict_le_self.trans Measure.restrict_le_self

/-- On a measurable subset of `U`, the area measure is Lebesgue measure with the density `ρ`. -/
theorem restrict_areaMeasure_eq {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsU : s ⊆ U) :
    (areaMeasure U ρ).restrict s =
      (volume.restrict s).withDensity fun z ↦ ENNReal.ofReal (ρ z) := by
  rw [areaMeasure_def, restrict_withDensity hs, Measure.restrict_restrict hs, inter_eq_left.2 hsU]

omit [NormedSpace ℝ V] in
/-- On a compact subset of `U`, the `Lᵖ` norm for the area measure of a field vanishing off that
set is controlled by its `Lᵖ` norm for Lebesgue measure. -/
theorem IsWeight.exists_eLpNorm_areaMeasure_le (hρ : IsWeight U ρ) {p : ℝ≥0∞} (hpt : p ≠ ∞)
    {L : Set (ℝ × ℝ)} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ {g : ℝ × ℝ → V}, AEStronglyMeasurable g (volume.restrict U) →
      (∀ z ∉ L, g z = 0) → eLpNorm g p (areaMeasure U ρ) ≤ c * eLpNorm g p (volume.restrict L) := by
  obtain ⟨_, b, -, hb⟩ := hρ.exists_pos_forall_le_and_le hL hLU
  refine ⟨ENNReal.ofReal b ^ (1 / p).toReal,
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top, fun {g} hg hgL ↦ ?_⟩
  have hle : (areaMeasure U ρ).restrict L ≤ ENNReal.ofReal b • volume.restrict L := by
    rw [← Measure.restrict_smul, ← Measure.restrict_restrict_of_subset (subset_refl L)]
    exact Measure.restrict_mono_measure
      (restrict_areaMeasure_le_smul_volume hL.measurableSet fun y hy ↦ (hb y hy).2) L
  rw [← eLpNorm_restrict_eq_of_support_subset (hg.mono_ac areaMeasure_absolutelyContinuous)
    (s := L) fun z hz ↦ by_contra fun h ↦ hz (hgL z h)]
  refine (eLpNorm_mono_measure g hle).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_top hpt _ _ (hg.mono_measure (Measure.restrict_mono hLU le_rfl)),
    smul_eq_mul]

/-- **Area measures agree where their weights agree.** On a measurable set `E` which lies almost
everywhere in both `U` and `U'`, and on which the weights `ρ` and `ρ'` agree, the area measures of
`ρ` on `U` and of `ρ'` on `U'` agree: both are `ρ ds dt` on `E`. -/
theorem restrict_areaMeasure_congr {U' : Set (ℝ × ℝ)} {ρ' : ℝ × ℝ → ℝ} {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) (hU : ∀ᵐ z ∂volume.restrict E, z ∈ U)
    (hU' : ∀ᵐ z ∂volume.restrict E, z ∈ U') (hρ : EqOn ρ ρ' E) :
    (areaMeasure U ρ).restrict E = (areaMeasure U' ρ').restrict E := by
  have key {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (hU : ∀ᵐ z ∂volume.restrict E, z ∈ U) :
      (areaMeasure U ρ).restrict E =
        (volume.restrict E).withDensity fun z ↦ ENNReal.ofReal (ρ z) := by
    rw [areaMeasure_def, restrict_withDensity hE, Measure.restrict_comm hE,
      Measure.restrict_eq_self_of_ae_mem hU]
  rw [key hU, key hU']
  exact withDensity_congr_ae ((ae_restrict_mem hE).mono fun z hz ↦ by simp only [hρ hz])

/-- On a measurable subset `B` of `U` on which `ρ ≥ a > 0`, the `Lᵖ` norm for Lebesgue measure is
at most `a ^ (-1 / p)` times the `Lᵖ` norm for the area measure, `p < ∞`. -/
theorem eLpNorm_volume_restrict_le_mul_eLpNorm_areaMeasure (hU : MeasurableSet U)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hBU : B ⊆ U) {a : ℝ} (ha : 0 < a)
    (hρB : ∀ y ∈ B, a ≤ ρ y) {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict B)) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    eLpNorm f p (volume.restrict B) ≤
      ENNReal.ofReal a⁻¹ ^ (1 / p).toReal * eLpNorm f p (areaMeasure U ρ) := by
  have hν : volume.restrict B =
      ENNReal.ofReal a⁻¹ • (volume.restrict B).withDensity fun _ ↦ ENNReal.ofReal a := by
    rw [withDensity_const, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le),
      inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, one_smul]
  have hle : (volume.restrict B).withDensity (fun _ ↦ ENNReal.ofReal a) ≤ areaMeasure U ρ := by
    refine (withDensity_mono ((ae_restrict_iff' hB).2 (Eventually.of_forall fun y hy ↦
      ENNReal.ofReal_le_ofReal (hρB y hy)))).trans ?_
    rw [areaMeasure_def, ← restrict_withDensity hB, ← restrict_withDensity hU]
    exact Measure.restrict_mono hBU le_rfl
  rw [hν, eLpNorm_smul_measure_of_ne_top hp _ _
    (hf.mono_ac (withDensity_absolutelyContinuous _ _)), smul_eq_mul]
  gcongr

/-- On a measurable subset `B` of `U` on which `ρ ≥ a > 0`, the `Lᵖ` norm for Lebesgue measure on
`B` of a map `ξ` that is `C¹` on `U` is at most `a ^ (-1 / p)` times its `W^{1,p}` norm in the
metric `ρ (ds² + dt²)`, `p < ∞`. -/
theorem eLpNorm_volume_restrict_le_mul_eLpNorm_orthonormalJet (hρ : IsWeight U ρ)
    (hξ : ContDiffOn ℝ 1 ξ U) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hBU : B ⊆ U) {a : ℝ}
    (ha : 0 < a) (hρB : ∀ y ∈ B, a ≤ ρ y) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    eLpNorm ξ p (volume.restrict B) ≤
      ENNReal.ofReal a⁻¹ ^ (1 / p).toReal * eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ) :=
  (eLpNorm_mono (hξ.continuousOn.mono hBU |>.aestronglyMeasurable hB)
    fun y ↦ norm_le_norm_orthonormalJet ρ ξ y).trans
    (eLpNorm_volume_restrict_le_mul_eLpNorm_areaMeasure hρ.isOpen.measurableSet hB hBU ha hρB
      ((continuousOn_orthonormalJet hρ hξ).mono hBU |>.aestronglyMeasurable hB) hp)

/-- On a measurable subset `B` of `U` on which `a ≤ ρ ≤ b`, `a > 0`, the `Lᵖ` norm for Lebesgue
measure on `B` of the differential of a map `ξ` that is `C¹` on `U` is at most `2 √b a ^ (-1 / p)`
times the `W^{1,p}` norm of `ξ` in the metric `ρ (ds² + dt²)`, `p < ∞`. -/
theorem eLpNorm_fderiv_volume_restrict_le_mul_eLpNorm_orthonormalJet (hρ : IsWeight U ρ)
    (hξ : ContDiffOn ℝ 1 ξ U) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hBU : B ⊆ U) {a b : ℝ}
    (ha : 0 < a) (hab : ∀ y ∈ B, a ≤ ρ y ∧ ρ y ≤ b) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    eLpNorm (fderiv ℝ ξ) p (volume.restrict B) ≤ ENNReal.ofReal (2 * √b) *
      (ENNReal.ofReal a⁻¹ ^ (1 / p).toReal * eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ)) := by
  have hJ := eLpNorm_volume_restrict_le_mul_eLpNorm_areaMeasure hρ.isOpen.measurableSet hB hBU ha
    (fun y hy ↦ (hab y hy).1)
    ((continuousOn_orthonormalJet hρ hξ).mono hBU |>.aestronglyMeasurable hB) hp
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (((hξ.continuousOn_fderiv_of_isOpen
    hρ.isOpen le_rfl).mono hBU).aestronglyMeasurable hB)
    ((ae_restrict_iff' hB).2 (Eventually.of_forall fun y hy ↦ ?_)) _).trans (by gcongr)
  refine (norm_fderiv_le_two_mul_sqrt_mul_norm_orthonormalJet
    (ha.trans_le (hab y hy).1)).trans ?_
  gcongr
  exact (hab y hy).2

/-- The powers of `s` cancel in the coefficients of Morrey's bound on the ball of radius `c / s`
for a weight comparable to `s²`. -/
private theorem rpow_div_mul_rpow_div_sq {c C s P : ℝ} (hc : 0 < c) (hC : 0 < C) (hs : 0 < s) :
    (c / s) ^ (-(2 / P)) * (C / s ^ 2) ^ (1 / P) = c ^ (-(2 / P)) * C ^ (1 / P) ∧
      (c / s) ^ (1 - 2 / P) * (2 * (√C * s)) * (C / s ^ 2) ^ (1 / P) =
        2 * c ^ (1 - 2 / P) * √C * C ^ (1 / P) := by
  have hs2 : (C / s ^ 2) ^ (1 / P) = C ^ (1 / P) / s ^ (2 / P) := by
    rw [Real.div_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 2
    push_cast
    ring
  rw [hs2, Real.div_rpow hc.le hs.le, Real.div_rpow hc.le hs.le]
  have e₀ : s ^ (-(2 / P)) * s ^ (2 / P) = 1 := by
    rw [← Real.rpow_add hs]
    simp
  have e₁ : s ^ (1 - 2 / P) * s ^ (2 / P) = s := by
    rw [← Real.rpow_add hs]
    simp
  constructor
  · rw [div_mul_div_comm, e₀, div_one]
  · calc c ^ (1 - 2 / P) / s ^ (1 - 2 / P) * (2 * (√C * s)) * (C ^ (1 / P) / s ^ (2 / P)) =
        2 * c ^ (1 - 2 / P) * √C * C ^ (1 / P) * (s / (s ^ (1 - 2 / P) * s ^ (2 / P))) := by ring
      _ = 2 * c ^ (1 - 2 / P) * √C * C ^ (1 / P) := by rw [e₁, div_self hs.ne', mul_one]

/-- **Morrey's estimate with a constant depending only on the geometry.** For `p > 2`, `c > 0`
and `C`, there is a constant `K` with the following property. Let `ρ` be a conformal weight on an
open set `U` such that the ball of radius `c / √(ρ z)` about every point `z` of `U` lies in `U` and
`ρ` stays within the factor `C` of `ρ z` on it. Then every map `ξ` that is `C¹` on `U` satisfies,
at every point `z` of `U`,

`‖ξ z‖ ≤ K ‖(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)‖_{Lᵖ(ρ ds dt)}`,

the `W^{1,p}` norm of `ξ` in the metric `ρ (ds² + dt²)`. The constant `K` depends on `c`, `C` and
`p` only, so it is uniform over a family of weights of bounded geometry with common constants. -/
theorem exists_enorm_le_mul_eLpNorm_orthonormalJet_of_ball {p : ℝ≥0}
    (hp : 2 < p) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ K : ℝ≥0, ∀ {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}, IsWeight U ρ →
      (∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y) →
      ∀ ξ : ℝ × ℝ → V, ContDiffOn ℝ 1 ξ U → ∀ z ∈ U,
        ‖ξ z‖ₑ ≤ K * eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ) := by
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  obtain ⟨M, hM⟩ := exists_enorm_le_rpow_mul_eLpNorm_add_rpow_mul_eLpNorm_fderiv_ball
    (μ := (volume : Measure (ℝ × ℝ))) (F := V) (p := p)
    ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp.le) (by rw [h2]; exact_mod_cast hp)
  simp only [h2, Nat.cast_ofNat] at hM
  set K₀ : ℝ := c ^ (-(2 / (p : ℝ))) * C ^ (1 / (p : ℝ))
  set K₁ : ℝ := 2 * c ^ (1 - 2 / (p : ℝ)) * √C * C ^ (1 / (p : ℝ))
  refine ⟨M * (K₀ + K₁).toNNReal, ?_⟩
  intro U ρ hρ hC ξ hξ z hz
  set s := √(ρ z)
  have hs : 0 < s := Real.sqrt_pos.2 (hρ.pos z hz)
  have hss : ρ z = s ^ 2 := (Real.sq_sqrt (hρ.pos z hz).le).symm
  have hr : 0 < c / s := div_pos hc hs
  have hB := fun y (hy : y ∈ ball z (c / s)) ↦ hC z hz y hy
  -- `C ≥ 1`, comparing `ρ z` with itself.
  have hC0 : 0 < C := by nlinarith [(hB z (mem_ball_self hr)).2.1, hρ.pos z hz]
  obtain ⟨hK₀, hK₁⟩ := rpow_div_mul_rpow_div_sq (P := p) hc hC0 hs
  set q : ℝ := (C / s ^ 2) ^ (1 / (p : ℝ))
  -- On the ball, `ρ z / C ≤ ρ ≤ C ρ z`, so its Lebesgue norms are controlled by the area measure.
  have hBU : ball z (c / s) ⊆ U := fun y hy ↦ (hB y hy).1
  have ha := div_pos (hρ.pos z hz) hC0
  have hlo := fun y (hy : y ∈ ball z (c / s)) ↦ (div_le_iff₀' hC0).2 (hB y hy).2.2
  have hval := eLpNorm_volume_restrict_le_mul_eLpNorm_orthonormalJet hρ hξ
    measurableSet_ball hBU ha hlo (p := p) ENNReal.coe_ne_top
  have hder := eLpNorm_fderiv_volume_restrict_le_mul_eLpNorm_orthonormalJet hρ hξ
    measurableSet_ball hBU ha (fun y hy ↦ ⟨hlo y hy, (hB y hy).2.1⟩) (p := p) ENNReal.coe_ne_top
  have hq : ENNReal.ofReal (ρ z / C)⁻¹ ^ (1 / (p : ℝ≥0∞)).toReal = ENNReal.ofReal q := by
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 ha.le) (by positivity), inv_div, hss]
    simp [q]
  have hb : √(C * ρ z) = √C * s := Real.sqrt_mul hC0.le _
  rw [hq] at hval
  rw [hq, hb] at hder
  set J := eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ)
  refine (hM ξ z hr (hξ.mono fun y hy ↦ (hB y hy).1)).trans ?_
  calc _ ≤ M * (ENNReal.ofReal ((c / s) ^ (-(2 / (p : ℝ)))) * (ENNReal.ofReal q * J) +
        ENNReal.ofReal ((c / s) ^ (1 - 2 / (p : ℝ))) *
          (ENNReal.ofReal (2 * (√C * s)) * (ENNReal.ofReal q * J))) := by gcongr
    _ = M * (ENNReal.ofReal K₀ + ENNReal.ofReal K₁) * J := by
      -- `K₀` and `K₁` abbreviate the right-hand sides of `hK₀` and `hK₁`.
      rw [show K₀ = (c / s) ^ (-(2 / (p : ℝ))) * q from hK₀.symm,
        show K₁ = (c / s) ^ (1 - 2 / (p : ℝ)) * (2 * (√C * s)) * q from hK₁.symm,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (c / s) ^ (-(2 / (p : ℝ)))),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (c / s) ^ (1 - 2 / (p : ℝ)) * (2 * (√C * s))),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (c / s) ^ (1 - 2 / (p : ℝ)))]
      ring
    _ = ↑(M * (K₀ + K₁).toNNReal) * J := by
      rw [ENNReal.coe_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.coe_nnreal_eq (K₀ + K₁).toNNReal, Real.coe_toNNReal _ (by positivity)]

/-- **Morrey's estimate for a conformal metric of bounded geometry.** For `p > 2` there is a
constant `K` such that every map `ξ` that is `C¹` on `U` satisfies, at every point `z` of `U`,

`‖ξ z‖ ≤ K ‖(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)‖_{Lᵖ(ρ ds dt)}`,

the `W^{1,p}` norm of `ξ` in the metric `ρ (ds² + dt²)`. The constant `K` is uniform in `ξ` and
in `z`. -/
theorem HasBoundedGeometry.exists_enorm_le_mul_eLpNorm_orthonormalJet
    (hρ : HasBoundedGeometry U ρ) {p : ℝ≥0} (hp : 2 < p) :
    ∃ K : ℝ≥0, ∀ ξ : ℝ × ℝ → V, ContDiffOn ℝ 1 ξ U → ∀ z ∈ U,
      ‖ξ z‖ₑ ≤ K * eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ) := by
  obtain ⟨c, hc, C, hC⟩ := hρ.exists_ball
  obtain ⟨K, hK⟩ := exists_enorm_le_mul_eLpNorm_orthonormalJet_of_ball (V := V) hp hc C
  exact ⟨K, hK hρ.isWeight hC⟩

/-- **Convergence in `W^{1,p}` is uniform, for `p > 2`.** Let `ρ` be a weight of bounded geometry on
`U`. If the differences `w_k - v` are eventually `C¹` on `U` and their orthonormal jets tend to zero
in `Lᵖ(ρ ds dt)`, then `w_k` converges to `v` uniformly on `U`, by Morrey's estimate. -/
theorem HasBoundedGeometry.tendstoUniformlyOn_of_tendsto_eLpNorm_orthonormalJet_sub
    (hρ : HasBoundedGeometry U ρ) {p : ℝ≥0} (hp : 2 < p) {ι : Type*} {l : Filter ι}
    {w : ι → ℝ × ℝ → V} {v : ℝ × ℝ → V} (hwv : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - v) U)
    (h : Tendsto (fun k ↦ eLpNorm (orthonormalJet ρ (w k - v)) p (areaMeasure U ρ)) l (𝓝 0)) :
    TendstoUniformlyOn w v l U := by
  obtain ⟨K, hK⟩ := hρ.exists_enorm_le_mul_eLpNorm_orthonormalJet (V := V) hp
  refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  have h0 := ENNReal.Tendsto.const_mul h (.inr (ENNReal.coe_ne_top (r := K)))
  rw [mul_zero] at h0
  filter_upwards [hwv, h0.eventually (Iio_mem_nhds hε)] with k hk hlt z hz
  rw [edist_comm, eDist_eq_eNorm_sub]
  exact (hK (w k - v) hk z hz).trans_lt hlt

/-! ### The Sobolev space -/

section Space

variable (p : ℝ≥0∞)

/-- The `Lᵖ` class of the orthonormal jet of a test section. -/
def jetLp (hρ : IsWeight U ρ) : testSection V U →ₗ[ℝ] Lp (V × V × V) p (areaMeasure U ρ) where
  toFun ξ := (memLp_orthonormalJet hρ ξ.property p).toLp _
  map_add' ξ η := by
    simp only [Submodule.coe_add, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ by
      rw [orthonormalJet_add ((mem_testSection_iff.1 ξ.property).1.differentiable (by norm_num))
        ((mem_testSection_iff.1 η.property).1.differentiable (by norm_num))])
  map_smul' c ξ := by
    simp only [SetLike.val_smul, RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ by rw [orthonormalJet_smul])

/-- The `Lᵖ` class of the orthonormal jet of a test section is represented by the jet. -/
theorem coeFn_jetLp (hρ : IsWeight U ρ) (ξ : testSection V U) :
    jetLp p hρ ξ =ᵐ[areaMeasure U ρ] orthonormalJet ρ (ξ : ℝ × ℝ → V) :=
  MemLp.coeFn_toLp (memLp_orthonormalJet hρ ξ.property p)

/-- The norm of the `Lᵖ` class of the orthonormal jet of a test section. -/
theorem norm_jetLp (hρ : IsWeight U ρ) (ξ : testSection V U) :
    ‖jetLp p hρ ξ‖ = (eLpNorm (orthonormalJet ρ (ξ : ℝ × ℝ → V)) p (areaMeasure U ρ)).toReal :=
  Lp.norm_toLp _ (memLp_orthonormalJet hρ ξ.property p)

variable [Fact (1 ≤ p)]

variable (V U ρ) in
/-- The Sobolev space `W^{1,p}_0(U, V)` of the conformal metric `ρ (ds² + dt²)`: the closure in
`Lᵖ(U, ρ ds dt; V × V × V)` of the orthonormal jets `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of test
sections, that is, the completion of the test sections in the `W^{1,p}` norm of the metric,
`(∫_U ‖(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)‖ᵖ ρ ds dt)^(1/p)`. Its elements are `Lᵖ` jets whose first
component is the value; for `p > 2` and a weight of bounded geometry this value has a continuous
representative (`TauCeti.ConformalSobolev.fst_ae_eq_continuousValue`). -/
def W1p : Submodule ℝ (Lp (V × V × V) p (areaMeasure U ρ)) :=
  (Submodule.span ℝ {f : Lp (V × V × V) p (areaMeasure U ρ) |
    ∃ ξ ∈ testSection V U, f =ᵐ[areaMeasure U ρ] orthonormalJet ρ ξ}).topologicalClosure

/-- `W1p` is complete: it is a closed subspace of the complete space `Lᵖ`. -/
instance [CompleteSpace V] : CompleteSpace (W1p V U ρ p) :=
  Submodule.topologicalClosure.completeSpace _

/-- The jets of test sections lie in `W1p`. -/
theorem jetLp_mem_W1p (hρ : IsWeight U ρ) (ξ : testSection V U) : jetLp p hρ ξ ∈ W1p V U ρ p :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ξ, ξ.property, coeFn_jetLp p hρ ξ⟩)

/-- `W1p` is the closure of the jets of test sections. -/
theorem coe_W1p (hρ : IsWeight U ρ) :
    (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))) =
      closure (range (jetLp (V := V) p hρ)) := by
  -- Every class represented by the jet of a test section is the class of that jet.
  have hspan : Submodule.span ℝ {f : Lp (V × V × V) p (areaMeasure U ρ) |
      ∃ ξ ∈ testSection V U, f =ᵐ[areaMeasure U ρ] orthonormalJet ρ ξ} =
        LinearMap.range (jetLp (V := V) p hρ) := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro f ⟨ξ, hξ, hf⟩
      exact ⟨⟨ξ, hξ⟩, Lp.ext_iff.2 ((coeFn_jetLp p hρ ⟨ξ, hξ⟩).trans hf.symm)⟩
    · rintro _ ⟨ξ, rfl⟩
      exact Submodule.subset_span ⟨ξ, ξ.property, coeFn_jetLp p hρ ξ⟩
  rw [W1p, Submodule.topologicalClosure_coe, hspan, LinearMap.coe_range]

/-- The jet of a test section, as an element of `W1p`. -/
def toW1p (hρ : IsWeight U ρ) : testSection V U →ₗ[ℝ] W1p V U ρ p :=
  (jetLp p hρ).codRestrict _ (jetLp_mem_W1p p hρ)

@[simp]
theorem coe_toW1p (hρ : IsWeight U ρ) (ξ : testSection V U) :
    (toW1p p hρ ξ : Lp (V × V × V) p (areaMeasure U ρ)) = jetLp p hρ ξ :=
  (rfl)

/-- The norm of the jet of a test section in `W1p` is the `Lᵖ` norm of its orthonormal jet. -/
theorem norm_toW1p (hρ : IsWeight U ρ) (ξ : testSection V U) :
    ‖toW1p p hρ ξ‖ = (eLpNorm (orthonormalJet ρ (ξ : ℝ × ℝ → V)) p (areaMeasure U ρ)).toReal := by
  rw [← Submodule.norm_coe, coe_toW1p, norm_jetLp]

/-- The jets of test sections are dense in `W1p`. -/
theorem denseRange_toW1p (hρ : IsWeight U ρ) : DenseRange (toW1p (V := V) p hρ) := by
  rw [DenseRange, Subtype.dense_iff, ← range_comp]
  exact (coe_W1p p hρ).subset

/-- A closed subset of `W1p` containing the jets of all test sections is everything. -/
@[elab_as_elim]
theorem W1p_induction (hρ : IsWeight U ρ) {P : W1p V U ρ p → Prop} (hP : IsClosed {x | P x})
    (h : ∀ ξ : testSection V U, P (toW1p p hρ ξ)) (x : W1p V U ρ p) : P x :=
  (denseRange_toW1p p hρ).induction_on x hP h

/-- A closed relation on `W1p` holding for the jets of all pairs of test sections holds for all
pairs. -/
theorem W1p_induction₂ (hρ : IsWeight U ρ) {P : W1p V U ρ p → W1p V U ρ p → Prop}
    (hP : IsClosed {x : W1p V U ρ p × W1p V U ρ p | P x.1 x.2})
    (h : ∀ ξ η : testSection V U, P (toW1p p hρ ξ) (toW1p p hρ η)) (x y : W1p V U ρ p) :
    P x y :=
  (denseRange_toW1p p hρ).induction_on₂ hP h x y

end Space

/-! ### The Sobolev embedding for `p > 2` -/

section Embedding

/-- A test section, as a bounded continuous function on the plane. -/
def testSectionToBCF : testSection V U →ₗ[ℝ] (ℝ × ℝ →ᵇ V) where
  toFun ξ := CompactlySupportedContinuousMap.toBoundedContinuousFunction
    ⟨⟨ξ, (mem_testSection_iff.1 ξ.property).1.continuous⟩, (mem_testSection_iff.1 ξ.property).2.1⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp]
theorem coe_testSectionToBCF (ξ : testSection V U) :
    ⇑(testSectionToBCF ξ) = (ξ : ℝ × ℝ → V) :=
  (rfl)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Morrey's estimate with a constant `K` bounds the supremum norm of a test section by `K` times
its `W^{1,p}` norm. -/
private theorem norm_testSectionToBCF_le_of_forall_enorm_le (hρ : IsWeight U ρ) {K : ℝ≥0}
    (hK : ∀ ξ : ℝ × ℝ → V, ContDiffOn ℝ 1 ξ U → ∀ z ∈ U,
      ‖ξ z‖ₑ ≤ K * eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ))
    (ξ : testSection V U) :
    ‖testSectionToBCF ξ‖ ≤ K * ‖toW1p p hρ ξ‖ := by
  obtain ⟨hξ2, -, hξU⟩ := mem_testSection_iff.1 ξ.property
  have hfin := memLp_orthonormalJet hρ ξ.property p
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z ↦ ?_
  rw [coe_testSectionToBCF, norm_toW1p]
  by_cases hz : z ∈ U
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin.eLpNorm_ne_top)
      (hK _ (hξ2.of_le (by norm_num)).contDiffOn z hz)
    rwa [ENNReal.toReal_mul, toReal_eNorm, ENNReal.coe_toReal] at h
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hξU h), norm_zero]
    positivity

/-- **Morrey's estimate for test sections.** For a weight of bounded geometry and `2 < p < ∞`,
the supremum norm of a test section is at most a constant times its `W^{1,p}` norm. -/
theorem HasBoundedGeometry.exists_norm_testSectionToBCF_le (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ C : ℝ, ∀ ξ : testSection V U, ‖testSectionToBCF ξ‖ ≤ C * ‖toW1p p hρ.isWeight ξ‖ := by
  lift p to ℝ≥0 using hpt
  obtain ⟨K, hK⟩ := hρ.exists_enorm_le_mul_eLpNorm_orthonormalJet (V := V) (p := p)
    (by exact_mod_cast hp)
  exact ⟨K, norm_testSectionToBCF_le_of_forall_enorm_le hρ.isWeight hK⟩

variable [CompleteSpace V]

variable (p) in
/-- **The Sobolev embedding `W^{1,p} ⊂ C⁰_b`** of a conformal metric of bounded geometry, for
`2 < p < ∞`: the continuous linear map from `W^{1,p}_0(U, V)` to the bounded continuous functions
on the plane extending the inclusion of the test sections
(`TauCeti.ConformalSobolev.continuousValue_toW1p`). It is the continuous representative of the
value of an element (`TauCeti.ConformalSobolev.fst_ae_eq_continuousValue`). For `p ≤ 2` it is
`0`, by the convention of `LinearMap.extendOfNorm`; the results here do not cover `p = ∞`. -/
def continuousValue (hρ : HasBoundedGeometry U ρ) : W1p V U ρ p →L[ℝ] (ℝ × ℝ →ᵇ V) :=
  testSectionToBCF.extendOfNorm (toW1p p hρ.isWeight)

/-- Elements of `W^{1,p}_0(U, V)` near `0` have small continuous representatives: for every `ε > 0`,
the supremum norm of `TauCeti.ConformalSobolev.continuousValue` is less than `ε` near `0`. -/
theorem eventually_norm_continuousValue_lt (hρ : HasBoundedGeometry U ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : W1p V U ρ p in 𝓝 0, ‖continuousValue p hρ x‖ < ε :=
  ((continuousValue (V := V) p hρ).continuous.norm.tendsto' 0 0 (by simp)).eventually_lt_const hε

/-- **The Sobolev embedding is bounded uniformly in the geometry.** For `2 < p < ∞`, `c > 0` and
`C`, there is a bound `E` on the norm of the Sobolev embedding `W^{1,p}_0(U, V) → C⁰_b`
(`TauCeti.ConformalSobolev.continuousValue`) of every weight `ρ` of bounded geometry on an open set
`U` such that the ball of radius `c / √(ρ z)` about every point `z` of `U` lies in `U` and `ρ`
stays within the factor `C` of `ρ z` on it. The bound is the constant of Morrey's estimate
`TauCeti.ConformalSobolev.exists_enorm_le_mul_eLpNorm_orthonormalJet_of_ball`. -/
theorem exists_forall_norm_continuousValue_le (hp : 2 < p) (hpt : p ≠ ∞) {c : ℝ} (hc : 0 < c)
    (C : ℝ) :
    ∃ E : ℝ, ∀ {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (hρ : HasBoundedGeometry U ρ),
      (∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y) →
      ‖continuousValue (V := V) p hρ‖ ≤ E := by
  lift p to ℝ≥0 using hpt
  obtain ⟨K, hK⟩ := exists_enorm_le_mul_eLpNorm_orthonormalJet_of_ball (V := V) (p := p)
    (by exact_mod_cast hp) hc C
  refine ⟨K, fun hρ hC ↦ ?_⟩
  -- Elaborating the bound with `toW1p` fixed, before matching it against the goal, keeps the
  -- unification of the two `W1p` structures cheap, as in `continuousValue_toW1p`.
  have hd : DenseRange (toW1p (V := V) p hρ.isWeight) := denseRange_toW1p p _
  have hb := norm_testSectionToBCF_le_of_forall_enorm_le hρ.isWeight (hK hρ.isWeight hC)
  have h := LinearMap.opNorm_extendOfNorm_le (f := testSectionToBCF) (e := toW1p (p : ℝ≥0∞)
    hρ.isWeight) hd K.coe_nonneg fun ξ ↦ hb ξ
  exact h

/-- The Sobolev embedding sends the jet of a test section to the test section. -/
theorem continuousValue_toW1p (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (ξ : testSection V U) :
    continuousValue p hρ (toW1p p hρ.isWeight ξ) = testSectionToBCF ξ := by
  -- Elaborating the extension lemma with `toW1p` fixed, before matching it against the goal,
  -- keeps the unification of the two `W1p` structures cheap.
  have hd : DenseRange (toW1p (V := V) p hρ.isWeight) := denseRange_toW1p p _
  have h := LinearMap.extendOfNorm_eq (f := testSectionToBCF) (e := toW1p p hρ.isWeight) hd
    (hρ.exists_norm_testSectionToBCF_le hp hpt) ξ
  exact h

/-- The Sobolev embedding sends the jet of a test section to the test section, as a function. -/
theorem coe_continuousValue_toW1p (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (ξ : testSection V U) :
    ⇑(continuousValue p hρ (toW1p p hρ.isWeight ξ)) = (ξ : ℝ × ℝ → V) := by
  rw [continuousValue_toW1p hρ hp hpt, coe_testSectionToBCF]

/-- **The continuous representative.** For a weight of bounded geometry and `2 < p < ∞`, the
value of an element of `W^{1,p}_0(U, V)`, the first component of its `Lᵖ` jet, agrees almost
everywhere with its image under the Sobolev embedding, a bounded continuous function. -/
theorem fst_ae_eq_continuousValue (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (x : W1p V U ρ p) :
    ∀ᵐ z ∂(areaMeasure U ρ),
      ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 = continuousValue p hρ x z := by
  refine ae_comp_eq_of_denseRange (denseRange_toW1p p hρ.isWeight) continuous_subtypeVal
    (continuousValue p hρ).continuous.eval_const continuous_fst (fun ξ ↦ ?_) x
  filter_upwards [coeFn_jetLp p hρ.isWeight ξ] with z hz
  simp only [coe_toW1p, hz, orthonormalJet_apply, coe_continuousValue_toW1p hρ hp hpt]

/-- **The continuous representative of a map in `W^{1,p}_0`.** For a weight of bounded geometry
and `2 < p < ∞`, if the value of an element `x` of `W^{1,p}_0(U, V)`, the first component of its
`Lᵖ` jet, agrees almost everywhere with a map `ξ` continuous on `U`, then the Sobolev embedding
sends `x` to a function that agrees with `ξ` at every point of `U`. This applies to the class of
the orthonormal jet of `ξ`, whose first component is `ξ`
(`TauCeti.ConformalSobolev.orthonormalJet_apply`). -/
theorem eqOn_continuousValue_of_ae_eq (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) {ξ : ℝ × ℝ → V} (hξ : ContinuousOn ξ U) {x : W1p V U ρ p}
    (hx : ∀ᵐ z ∂areaMeasure U ρ, ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 = ξ z) :
    EqOn (continuousValue p hρ x) ξ U := by
  refine Measure.eqOn_open_of_ae_eq (μ := volume)
    (hρ.isWeight.volume_restrict_absolutelyContinuous.ae_le ?_) hρ.isWeight.isOpen
    (continuousValue p hρ x).continuous.continuousOn hξ
  filter_upwards [fst_ae_eq_continuousValue hρ hp hpt x, hx] with z h₁ h₂
  rw [← h₁, h₂]

/-- **The continuous representative of a difference of maps.** For a weight of bounded geometry and
`2 < p < ∞`, if `x ∈ W^{1,p}_0(U, V)` is the class of the orthonormal jet of `u - w`, a map
continuous on `U`, then `w + ξ = u` on `U`, for the continuous representative `ξ` of the value of
`x`. -/
theorem eqOn_add_continuousValue (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {u w : ℝ × ℝ → V} (huw : ContinuousOn (u - w) U) {x : W1p V U ρ p}
    (hx : (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ (u - w)) :
    EqOn (w + ⇑(continuousValue p hρ x)) u U := fun z hz ↦ by
  rw [Pi.add_apply, eqOn_continuousValue_of_ae_eq hρ hp hpt huw
    (hx.mono fun z hz ↦ by rw [hz, orthonormalJet_apply]) hz, Pi.sub_apply, add_sub_cancel]

/-- **Convergence of maps and of corrections in `W^{1,p}` gives uniform convergence of the corrected
maps.** Let `ρ` be a weight of bounded geometry on `U` and `2 < p < ∞`. If the differences `w_k - v`
are eventually `C¹` on `U`, with orthonormal jets tending to zero in `Lᵖ(ρ ds dt)`, and sections
`ξ_k` tend to `ξ` in `W^{1,p}_0(U, V)`, then the maps `w_k + ξ_k`, read through the continuous
representatives, converge to `v + ξ` uniformly on `U`. The maps `w_k` and `v` themselves need not
lie in the Sobolev space. -/
theorem HasBoundedGeometry.tendstoUniformlyOn_add_continuousValue (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {v : ℝ × ℝ → V}
    (hwv : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - v) U)
    (h : Tendsto (fun k ↦ eLpNorm (orthonormalJet ρ (w k - v)) p (areaMeasure U ρ)) l (𝓝 0))
    {ξ : ι → W1p V U ρ p} {ξ₀ : W1p V U ρ p} (hξ : Tendsto ξ l (𝓝 ξ₀)) :
    TendstoUniformlyOn (fun k z ↦ w k z + continuousValue p hρ (ξ k) z)
      (fun z ↦ v z + continuousValue p hρ ξ₀ z) l U := by
  lift p to ℝ≥0 using hpt
  exact (hρ.tendstoUniformlyOn_of_tendsto_eLpNorm_orthonormalJet_sub (mod_cast hp) hwv h).add
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      (((continuousValue (V := V) p hρ).continuous.tendsto _).comp hξ)).tendstoUniformlyOn

end Embedding

end TauCeti.ConformalSobolev
