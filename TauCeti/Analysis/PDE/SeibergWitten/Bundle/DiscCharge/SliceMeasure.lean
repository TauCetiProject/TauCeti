/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent.LowerBound
public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.SliceMeasure
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Stabilization
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Slice measures of the cutoff current of a Hermitian line

Let `(V, J, ∇)` be a Hermitian line with curvature `i F_∇ = -f` over a manifold `M`, let `α` be a
smooth section, and let `Θ` be its cutoff current (`CovariantDerivative.cutoffCurrent`) for a
smooth cutoff `χ` vanishing near `0`. Along a map `σ : ℂ → M` the pullback `σ^*Θ` has the density
`Θ(∂ₛσ, ∂ₜσ)` for the area form of the plane (`CovariantDerivative.sliceDensity`). The normalized
slice of `Θ` on a closed disc is the signed measure with density `Θ(∂ₛσ, ∂ₜσ) / 2π`; its positive
and negative parts are `TauCeti.SeibergWitten.posSliceMeasure` and
`TauCeti.SeibergWitten.negSliceMeasure` of the slice density. This file proves that a
slice by a disc which maps the boundary circle into the region where `χ = 1` near `|α|²` has
integer mass, and bounds its negative part and its moments.

**Integer mass.** Suppose that `σ` is smooth near the closed disc of radius `r` and maps the circle
`|w| = r` into the region where `χ = 1` near `|α|²`. This region is open, so `σ` maps an annulus
`r ≤ |w| < b` into it. There `α` has no zero and `Θ` vanishes, so the slice vanishes on the annulus
(`CovariantDerivative.IsHermitianLine.sliceDensity_eq_zero`), and its mass on the closed disc of
radius `r` is an integer
(`CovariantDerivative.IsHermitianLine.exists_int_measureReal_posSliceMeasure_sub`).

**Negative mass.** Let `j` be an almost complex structure on `M`, and suppose that along a
pseudoholomorphic disc `σ` one has `0 ≤ χ ≤ 1`, `0 ≤ χ' ≤ K`, `f(∂ₛσ, j ∂ₛσ) ≤ B |∂ₛσ|²` with
`B ≥ 0`, and `|∂bar_∇ α| ≤ D`. The lower bound `Θ(v, j v) ≥ -(B + 2 K D²) |v|²` on complex lines
bounds the mass of the negative part by `(B + 2 K D²) / 2π` times the energy `∫ |∂ₛσ|²`
(`CovariantDerivative.IsHermitianLine.measureReal_negSliceMeasure_le`).

**Dilated discs.** For a pseudoholomorphic disc `τ` with `|∂ₛτ| ≤ L` and a scale `a > 0`, the disc
`w ↦ τ(a w)` has `|∂ₛ| ≤ a L`, and its slice density at `w` is `a²` times that of `τ` at `a w`
(`CovariantDerivative.sliceDensity_comp_smul`). Its slice on the closed disc of radius `r` therefore
has negative mass `O(a²)`, total variation `m + O(a²)` for the integer mass `m`, and `k`-th moment
at most `(m + O(a²)) rᵏ`, with explicit constants
(`CovariantDerivative.IsHermitianLine.exists_int_sliceMeasure_comp_smul`).

The case of a connection form on a trivial line over a vector space is in
`TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.SliceMeasure`, where the slice measures are defined.

## Main definitions

* `CovariantDerivative.sliceDensity`: the density of the pullback of the cutoff current by a disc.

## Main results

* `CovariantDerivative.sliceDensity_comp_smul`: the slice density of a dilated disc.
* `CovariantDerivative.IsHermitianLine.sliceDensity_eq_zero`: the slice density vanishes where
  `χ = 1` near `|α|²`.
* `CovariantDerivative.IsHermitianLine.exists_int_measureReal_posSliceMeasure_sub`: a slice by a
  disc mapping the boundary circle into the region `χ = 1` near `|α|²` has integer mass.
* `CovariantDerivative.IsHermitianLine.measureReal_negSliceMeasure_le`,
  `CovariantDerivative.IsHermitianLine.measureReal_negSliceMeasure_le_of_norm_le`: the negative mass
  is bounded by the energy of the disc.
* `CovariantDerivative.IsHermitianLine.exists_int_sliceMeasure_comp_smul`: mass, negative mass and
  moments of the slices of a dilated pseudoholomorphic disc.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Bundle Filter MeasureTheory Metric Set TauCeti TauCeti.SeibergWitten
open scoped ContDiff Manifold Real Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

/-- The **slice density** along a disc `σ : ℂ → M` of the cutoff current `Θ` of a section `α`: the
coefficient `Θ(∂ₛσ, ∂ₜσ)` of the pullback `σ^*Θ` for the area form of the plane. -/
def sliceDensity (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (J : Π x : M, V x →L[ℝ] V x) (χ : ℝ → ℝ) (α : Π x : M, V x) (σ : ℂ → M) (w : ℂ) : ℝ :=
  cov.cutoffCurrent J χ α (σ w)
    ![mfderiv 𝓘(ℝ, ℂ) I σ w (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ w Complex.I]

variable {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x} {α : Π x : M, V x} {χ : ℝ → ℝ} {σ : ℂ → M} {r : ℝ}

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The slice density at `w` is the cutoff current at `σ w` on the pair `(∂ₛσ, ∂ₜσ)`. -/
theorem sliceDensity_def (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (J : Π x : M, V x →L[ℝ] V x) (χ : ℝ → ℝ) (α : Π x : M, V x) (σ : ℂ → M) (w : ℂ) :
    cov.sliceDensity J χ α σ w = cov.cutoffCurrent J χ α (σ w)
      ![mfderiv 𝓘(ℝ, ℂ) I σ w (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ w Complex.I] := (rfl)

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The slice density at a point depends only on the germ of the disc there. -/
theorem sliceDensity_congr {σ' : ℂ → M} {w : ℂ} (h : σ =ᶠ[𝓝 w] σ') :
    cov.sliceDensity J χ α σ w = cov.sliceDensity J χ α σ' w := by
  have hw := h.eq_of_nhds
  rw [sliceDensity_def, sliceDensity_def, h.mfderiv_eq]
  -- The two sides evaluate the form at `σ w` and at `σ' w`.
  congr! 1
  rw [hw]

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- **The slice density of a dilated disc.** The slice density along `w ↦ τ(a w)` at `w` is `a²`
times the slice density along `τ` at `a w`. No differentiability of `τ` is needed. -/
theorem sliceDensity_comp_smul (τ : ℂ → M) (a : ℝ) (w : ℂ) :
    cov.sliceDensity J χ α (fun w ↦ τ (a • w)) w =
      a ^ 2 * cov.sliceDensity J χ α τ (a • w) := by
  have h (c : ℂ) : cov.sliceDensity J χ α (fun w ↦ τ (c + a • w)) w =
      a ^ 2 * cov.sliceDensity J χ α τ (c + a • w) := by
    rw [sliceDensity_def, sliceDensity_def, mfderiv_comp_const_add_smul_apply,
      mfderiv_comp_const_add_smul_apply]
    refine (congrArg (cov.cutoffCurrent J χ α (τ (c + a • w))) (Matrix.smul_vec2 a _ _).symm).trans
      ((ContinuousAlternatingMap.map_smul_univ _ (fun _ ↦ a) _).trans ?_)
    simp
  simpa only [zero_add] using h 0

namespace IsHermitianLine

/-- **The slice density vanishes in the vacuum region**, where `α ≠ 0` and `χ = 1` near `|α|²`. -/
theorem sliceDensity_eq_zero (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α)) {w : ℂ}
    (hw : α (σ w) ≠ 0) (hχ : χ =ᶠ[𝓝 (‖α (σ w)‖ ^ 2)] 1) : cov.sliceDensity J χ α σ w = 0 := by
  rw [sliceDensity_def, hL.cutoffCurrent_eq_zero hα hw hχ]
  rfl

/-- The slice density of the cutoff current is continuous where the disc is `C¹`. -/
theorem continuousOn_sliceDensity (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α))
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {U : Set ℂ} (hU : IsOpen U)
    (hσ : ContMDiffOn 𝓘(ℝ, ℂ) I 1 σ U) : ContinuousOn (cov.sliceDensity J χ α σ) U :=
  ((hL.isSmoothForm_cutoffCurrent hα hχ hχ₀).of_le (by simp)).continuousOn_apply_mfderiv hU hσ
    1 Complex.I

/-- The slice density of the cutoff current is integrable on a closed disc near which the disc map
is `C¹`. -/
theorem integrableOn_sliceDensity (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α))
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {U : Set ℂ} (hU : IsOpen U)
    (hσ : ContMDiffOn 𝓘(ℝ, ℂ) I 1 σ U) (hrU : closedBall 0 r ⊆ U) :
    IntegrableOn (cov.sliceDensity J χ α σ) (closedBall 0 r) :=
  ((hL.continuousOn_sliceDensity hα hχ hχ₀ hU hσ).mono hrU).integrableOn_compact
    (isCompact_closedBall 0 r)

/-- The integrality of the mass of a slice by a disc which maps the whole annulus `r ≤ |w| < b` into
the region where `χ = 1` near `|α|²`. -/
private theorem exists_int_measureReal_posSliceMeasure_sub_of_annulus (hL : cov.IsHermitianLine J)
    (hα : CMDiff ∞ (T% α)) (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {b : ℝ} (hr : 0 < r)
    (hrb : r < b) (hσ : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ σ (ball 0 b))
    (hvac : ∀ w ∈ ball (0 : ℂ) b, r ≤ ‖w‖ → χ =ᶠ[𝓝 (‖α (σ w)‖ ^ 2)] 1) :
    ∃ n : ℤ, (posSliceMeasure (cov.sliceDensity J χ α σ) r).real univ -
      (negSliceMeasure (cov.sliceDensity J χ α σ) r).real univ = n := by
  obtain ⟨b₂, hrb₂, hb₂⟩ := exists_between hrb
  obtain ⟨b₁, hrb₁, hb₁⟩ := exists_between hrb₂
  -- `u` is a smooth map on the whole plane that agrees with `σ` near the disc of radius `b₂`.
  obtain ⟨u, hu, huσ⟩ := hσ.exists_contMDiff_eventuallyEq_of_starConvex isOpen_ball
    ((convex_ball 0 b).starConvex (mem_ball_self (hr.trans hrb))) isClosed_closedBall
    (closedBall_subset_ball hb₂)
  have hvac' (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) b₂) (hrw : r ≤ ‖w‖) :
      α (u w) ≠ 0 ∧ χ =ᶠ[𝓝 (‖α (u w)‖ ^ 2)] 1 := by
    rw [(huσ w hw).eq_of_nhds]
    have h := hvac w (closedBall_subset_ball hb₂ hw) hrw
    refine ⟨fun h₀ ↦ zero_ne_one (α := ℝ) ?_, h⟩
    rw [h₀, norm_zero, zero_pow two_ne_zero] at h
    exact hχ₀.eq_of_nhds.symm.trans h.eq_of_nhds
  let ψ : ContDiffBump (0 : ℂ) := ⟨r, b₁, hr, hrb₁⟩
  have hψr (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : ψ z = 1 := ψ.one_of_mem_closedBall hz
  have hψb : tsupport ψ ⊆ ball 0 b₂ := ψ.tsupport_eq.trans_subset (closedBall_subset_ball hb₁)
  obtain ⟨n, hn⟩ := hL.exists_int_integral_mul_cutoffCurrent_apply_mfderiv_eq hu hr ψ.contDiff
    hψr hψb hα hχ hχ₀ fun z hz hrz ↦ ⟨(hvac' z hz hrz).1, (hvac' z hz hrz).2.eq_of_nhds⟩
  rw [hL.integral_mul_cutoffCurrent_apply_mfderiv_eq_setIntegral hψr hψb hα
    fun z hz hrz ↦ hvac' z hz hrz.le] at hn
  refine ⟨n, ?_⟩
  rw [measureReal_posSliceMeasure_sub_measureReal_negSliceMeasure
    (hL.integrableOn_sliceDensity hα hχ hχ₀ isOpen_ball (hσ.of_le (by simp))
      (closedBall_subset_ball hrb))]
  have hint : ∫ w in closedBall 0 r, cov.sliceDensity J χ α σ w = 2 * π * n := by
    rw [← hn]
    refine setIntegral_congr_fun measurableSet_closedBall fun w hw ↦ ?_
    exact sliceDensity_congr (huσ w (closedBall_subset_closedBall hrb₂.le hw)).symm
  rw [hint]
  field_simp

/-- **The slice has integer mass.** Let `σ` be a disc in the base of a Hermitian line, smooth on
the open disc of radius `b`, which maps the circle `|w| = r`, for `0 < r < b`, into the region where
`χ = 1` near `|α|²`. Then the total mass `μ⁺(ℂ) - μ⁻(ℂ)` of the normalized slice of the cutoff
current on the closed disc of radius `r` is an integer. -/
theorem exists_int_measureReal_posSliceMeasure_sub (hL : cov.IsHermitianLine J)
    (hα : CMDiff ∞ (T% α)) (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {b : ℝ} (hr : 0 < r)
    (hrb : r < b) (hσ : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ σ (ball 0 b))
    (hvac : ∀ w ∈ sphere (0 : ℂ) r, χ =ᶠ[𝓝 (‖α (σ w)‖ ^ 2)] 1) :
    ∃ n : ℤ, (posSliceMeasure (cov.sliceDensity J χ α σ) r).real univ -
      (negSliceMeasure (cov.sliceDensity J χ α σ) r).real univ = n := by
  -- The region where `χ = 1` near `|α|²` is open, so it contains the image of an annulus.
  have hc : ContinuousOn (fun w ↦ ‖α (σ w)‖ ^ 2) (ball 0 b) :=
    ((contMDiff_norm_sq_bundle I ∞ F V).comp hα).continuous.comp_continuousOn hσ.continuousOn
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : ℂ) r).exists_thickening_subset_open
    (hc.isOpen_inter_preimage isOpen_ball (isOpen_setOfPred_eventually_nhds (p := fun t ↦ χ t = 1)))
    fun w hw ↦ ⟨sphere_subset_ball hrb hw, hvac w hw⟩
  refine hL.exists_int_measureReal_posSliceMeasure_sub_of_annulus hα hχ hχ₀ hr
    (lt_min hrb (lt_add_of_pos_right r hδ)) (hσ.mono (ball_subset_ball (min_le_left _ _)))
    fun w hw hrw ↦ (hsub (mem_thickening_iff.2 ⟨(r / ‖w‖) • w, ?_, ?_⟩)).2
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (hr.trans_le hrw).ne']
  · have hw₀ : ‖w‖ ≠ 0 := (hr.trans_le hrw).ne'
    have hwδ : ‖w‖ < r + δ := (mem_ball_zero_iff.1 hw).trans_le (min_le_right _ _)
    have h : w - (r / ‖w‖) • w = (1 - r / ‖w‖) • w := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg
      (sub_nonneg.2 ((div_le_one (hr.trans_le hrw)).2 hrw)), sub_mul, one_mul,
      div_mul_cancel₀ _ hw₀]
    linarith

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {j : SmoothAlmostComplexStructure I M} {B K D : ℝ}

/-- **Negative mass of the slice.** Let `σ` be a disc in the base of a Hermitian line,
pseudoholomorphic on the closed disc of radius `r` with `|∂ₛσ|²` integrable there (for instance `C¹`
near the closed disc, for a continuous metric), and suppose that along it the cutoff satisfies
`0 ≤ χ ≤ 1` and `0 ≤ χ' ≤ K`, the curvature `i F_∇ = -f` satisfies `f(∂ₛσ, j ∂ₛσ) ≤ B |∂ₛσ|²` with
`B ≥ 0`, and `|∂bar_∇ α| ≤ D`. Then the negative slice measure has mass at most
`(B + 2 K D²) / 2π` times the directional energy `∫_{B_r} |∂ₛσ|²`. -/
theorem measureReal_negSliceMeasure_le (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α))
    (hχ : Differentiable ℝ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hσ : IntegrableOn (fun w ↦ ‖mfderiv 𝓘(ℝ, ℂ) I σ w (1 : ℂ)‖ ^ 2) (closedBall 0 r))
    (hσj : ∀ w ∈ closedBall (0 : ℂ) r,
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) j σ w)
    (hχ₁ : ∀ w ∈ closedBall (0 : ℂ) r, χ (‖α (σ w)‖ ^ 2) ∈ Icc 0 1)
    (hχ' : ∀ w ∈ closedBall (0 : ℂ) r, deriv χ (‖α (σ w)‖ ^ 2) ∈ Icc 0 K) (hB : 0 ≤ B)
    (hf : ∀ w ∈ closedBall (0 : ℂ) r, cov.lineCurvatureForm J (σ w)
        ![mfderiv 𝓘(ℝ, ℂ) I σ w (1 : ℂ), j (σ w) (mfderiv 𝓘(ℝ, ℂ) I σ w (1 : ℂ))] ≤
      B * ‖mfderiv 𝓘(ℝ, ℂ) I σ w (1 : ℂ)‖ ^ 2)
    (hD : ∀ w ∈ closedBall (0 : ℂ) r, ‖cov.covariantDBar J j α (σ w)‖ ≤ D) :
    (negSliceMeasure (cov.sliceDensity J χ α σ) r).real univ ≤
      (B + 2 * K * D ^ 2) / (2 * π) *
        ∫ w in closedBall 0 r, ‖mfderiv 𝓘(ℝ, ℂ) I σ w (1 : ℂ)‖ ^ 2 := by
  refine (measureReal_negSliceMeasure_le_of_neg_le (hσ.const_mul (B + 2 * K * D ^ 2))
    ((ae_restrict_mem measurableSet_closedBall).mono fun w hw ↦ ?_)
    ((ae_restrict_mem measurableSet_closedBall).mono fun w hw ↦ ?_)).trans_eq ?_
  · have hK := (hχ' w hw).1.trans (hχ' w hw).2
    positivity
  · rw [← neg_mul]
    exact hL.neg_mul_le_cutoffCurrent_apply_mfderiv hα (hσj w hw) (hχ _) hχ₀ (hχ₁ w hw)
      (hχ' w hw) hB (hf w hw) (hD w hw)
  · rw [integral_const_mul]
    ring

/-- **The negative mass of a slice of bounded derivative.** Under the bounds of
`CovariantDerivative.IsHermitianLine.measureReal_negSliceMeasure_le` along a disc pseudoholomorphic
on the closed disc of radius `r ≥ 0`, with no integrability assumption, if moreover `|∂ₛσ| ≤ L` on
the closed disc, the negative slice measure has mass at most `(B + 2 K D²) L² r² / 2`. -/
theorem measureReal_negSliceMeasure_le_of_norm_le (hr : 0 ≤ r) (hL : cov.IsHermitianLine J)
    (hα : CMDiff ∞ (T% α)) (hχ : Differentiable ℝ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hσj : ∀ w ∈ closedBall (0 : ℂ) r,
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) j σ w)
    (hχ₁ : ∀ w ∈ closedBall (0 : ℂ) r, χ (‖α (σ w)‖ ^ 2) ∈ Icc 0 1)
    (hχ' : ∀ w ∈ closedBall (0 : ℂ) r, deriv χ (‖α (σ w)‖ ^ 2) ∈ Icc 0 K) (hB : 0 ≤ B)
    (hf : ∀ w ∈ closedBall (0 : ℂ) r, cov.lineCurvatureForm J (σ w)
        ![mfderiv 𝓘(ℝ, ℂ) I σ w (1 : ℂ), j (σ w) (mfderiv 𝓘(ℝ, ℂ) I σ w (1 : ℂ))] ≤
      B * ‖mfderiv 𝓘(ℝ, ℂ) I σ w (1 : ℂ)‖ ^ 2)
    (hD : ∀ w ∈ closedBall (0 : ℂ) r, ‖cov.covariantDBar J j α (σ w)‖ ≤ D) {L : ℝ}
    (hσL : ∀ w ∈ closedBall (0 : ℂ) r, ‖mfderiv 𝓘(ℝ, ℂ) I σ w (1 : ℂ)‖ ≤ L) :
    (negSliceMeasure (cov.sliceDensity J χ α σ) r).real univ ≤
      (B + 2 * K * D ^ 2) * L ^ 2 * r ^ 2 / 2 := by
  have hK : 0 ≤ K := (hχ' 0 (mem_closedBall_self hr)).1.trans (hχ' 0 (mem_closedBall_self hr)).2
  refine measureReal_negSliceMeasure_le_of_neg_const_le hr (by positivity) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
  refine le_trans ?_ (hL.neg_mul_le_cutoffCurrent_apply_mfderiv hα (hσj w hw) (hχ _) hχ₀
    (hχ₁ w hw) (hχ' w hw) hB (hf w hw) (hD w hw))
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hσL w hw) 2) (by positivity)

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- A bound `f(v, j v) ≤ B |v|²` for the curvature form is homogeneous of degree two in `v`. -/
private theorem lineCurvatureForm_smul_le (a : ℝ) {x : M} {v : TangentSpace I x}
    (hv : cov.lineCurvatureForm J x ![v, j x v] ≤ B * ‖v‖ ^ 2) :
    cov.lineCurvatureForm J x ![a • v, j x (a • v)] ≤ B * ‖a • v‖ ^ 2 := by
  have hj : j x (a • v) = a • j x v := (j.toEndomorphism x).map_smul a v
  have h : ![a • v, a • j x v] = fun i ↦ a • ![v, j x v] i :=
    (Matrix.smul_vec2 a v (j x v)).symm
  rw [hj, h, ContinuousAlternatingMap.map_smul_univ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    mul_left_comm]
  simpa using mul_le_mul_of_nonneg_left hv (sq_nonneg a)

/-- **The slices of the cutoff current by a dilated pseudoholomorphic disc.** Let `τ` be a disc in
the base of a Hermitian line, smooth on the open disc of radius `R`, and let `a > 0` and `r > 0`
satisfy `a r < R`. Suppose that on the closed disc of radius `a r` the disc `τ` is pseudoholomorphic
with `|∂ₛτ| ≤ L`, and that along it `0 ≤ χ ≤ 1`, `0 ≤ χ' ≤ K`, the curvature `i F_∇ = -f` satisfies
`f(∂ₛτ, j ∂ₛτ) ≤ B |∂ₛτ|²` with `B ≥ 0`, and `|∂bar_∇ α| ≤ D`. Let the dilated disc `w ↦ τ(a w)` map
the circle `|w| = r` into the region where `χ = 1` near `|α|²`. Then the normalized slice of the
cutoff current on the closed disc of radius `r` has integer mass `m`, negative mass at most
`(B + 2 K D²) L² (a r)² / 2`, and `k`-th moment at most `(m + (B + 2 K D²) L² (a r)²) rᵏ`. -/
theorem exists_int_sliceMeasure_comp_smul (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α))
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {τ : ℂ → M} {R L a : ℝ}
    (hτ : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ τ (ball 0 R))
    (hτj : ∀ z ∈ closedBall (0 : ℂ) (a * r),
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) j τ z)
    (hτL : ∀ z ∈ closedBall (0 : ℂ) (a * r), ‖mfderiv 𝓘(ℝ, ℂ) I τ z (1 : ℂ)‖ ≤ L)
    (hχ₁ : ∀ z ∈ closedBall (0 : ℂ) (a * r), χ (‖α (τ z)‖ ^ 2) ∈ Icc 0 1)
    (hχ' : ∀ z ∈ closedBall (0 : ℂ) (a * r), deriv χ (‖α (τ z)‖ ^ 2) ∈ Icc 0 K) (hB : 0 ≤ B)
    (hf : ∀ z ∈ closedBall (0 : ℂ) (a * r), cov.lineCurvatureForm J (τ z)
        ![mfderiv 𝓘(ℝ, ℂ) I τ z (1 : ℂ), j (τ z) (mfderiv 𝓘(ℝ, ℂ) I τ z (1 : ℂ))] ≤
      B * ‖mfderiv 𝓘(ℝ, ℂ) I τ z (1 : ℂ)‖ ^ 2)
    (hD : ∀ z ∈ closedBall (0 : ℂ) (a * r), ‖cov.covariantDBar J j α (τ z)‖ ≤ D)
    (ha : 0 < a) (hr : 0 < r) (hrR : a * r < R)
    (hvac : ∀ w ∈ sphere (0 : ℂ) r, χ =ᶠ[𝓝 (‖α (τ (a • w))‖ ^ 2)] 1) :
    ∃ m : ℤ,
      (posSliceMeasure (cov.sliceDensity J χ α fun w ↦ τ (a • w)) r).real univ -
        (negSliceMeasure (cov.sliceDensity J χ α fun w ↦ τ (a • w)) r).real univ = m ∧
      (negSliceMeasure (cov.sliceDensity J χ α fun w ↦ τ (a • w)) r).real univ ≤
        (B + 2 * K * D ^ 2) * L ^ 2 * (a * r) ^ 2 / 2 ∧
      ∀ k : ℕ, ‖∫ w, w ^ k ∂posSliceMeasure (cov.sliceDensity J χ α fun w ↦ τ (a • w)) r -
          ∫ w, w ^ k ∂negSliceMeasure (cov.sliceDensity J χ α fun w ↦ τ (a • w)) r‖ ≤
        (m + (B + 2 * K * D ^ 2) * L ^ 2 * (a * r) ^ 2) * r ^ k := by
  have hnorm (w : ℂ) : ‖a • w‖ = a * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ha.le]
  have hmem {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) r) : a • w ∈ closedBall (0 : ℂ) (a * r) := by
    rw [mem_closedBall_zero_iff] at hw ⊢
    exact (hnorm w).trans_le (mul_le_mul_of_nonneg_left hw ha.le)
  have hrb : r < R / a := (lt_div_iff₀' ha).2 hrR
  have hmaps : MapsTo (fun w : ℂ ↦ a • w) (ball 0 (R / a)) (ball 0 R) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (hnorm w).trans_lt ((lt_div_iff₀' ha).1 hw)
  have hσ : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (fun w : ℂ ↦ τ (a • w)) (ball 0 (R / a)) :=
    hτ.comp (contDiff_const_smul a).contMDiff.contMDiffOn hmaps
  have hσj (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) :
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) j
        (fun w : ℂ ↦ τ (a • w)) w :=
    IsPseudoholomorphicAt.comp (u := fun w : ℂ ↦ a • w) (hτj _ (hmem hw))
      (isPseudoholomorphicAt_ofComplexManifold_iff.2
        (differentiable_id.const_smul a).differentiableAt.mdifferentiableAt)
  have hd (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ τ (a • w)) w (1 : ℂ) =
      a • mfderiv 𝓘(ℝ, ℂ) I τ (a • w) (1 : ℂ) := by
    have h0 : (fun w : ℂ ↦ τ (0 + a • w)) = fun w ↦ τ (a • w) := by simp only [zero_add]
    -- All tangent spaces are the model space `E`, in which `0 + a • w = a • w` can be used.
    exact (congrArg (fun u ↦ (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ) : E)) h0).symm.trans
      ((mfderiv_comp_const_add_smul_apply τ 0 w a (1 : ℂ)).trans
        (congrArg (fun z ↦ a • (mfderiv 𝓘(ℝ, ℂ) I τ z (1 : ℂ) : E)) (zero_add (a • w))))
  have hσL (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) :
      ‖mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ τ (a • w)) w (1 : ℂ)‖ ≤ a * L := by
    refine (congrArg norm (hd w)).trans_le ((norm_smul_le _ _).trans ?_)
    rw [Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left (hτL _ (hmem hw)) ha.le
  have hσf (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) : cov.lineCurvatureForm J (τ (a • w))
      ![mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ τ (a • w)) w (1 : ℂ),
        j (τ (a • w)) (mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ τ (a • w)) w (1 : ℂ))] ≤
      B * ‖mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ τ (a • w)) w (1 : ℂ)‖ ^ 2 := by
    rw [hd w]
    exact lineCurvatureForm_smul_le a (hf _ (hmem hw))
  obtain ⟨m, hm⟩ := hL.exists_int_measureReal_posSliceMeasure_sub hα hχ hχ₀ hr hrb hσ hvac
  have hneg := (hL.measureReal_negSliceMeasure_le_of_norm_le hr.le hα
    (hχ.differentiable (by simp)) hχ₀ hσj (fun w hw ↦ hχ₁ _ (hmem hw))
    (fun w hw ↦ hχ' _ (hmem hw)) hB hσf (fun w hw ↦ hD _ (hmem hw)) hσL).trans_eq
    (show _ = (B + 2 * K * D ^ 2) * L ^ 2 * (a * r) ^ 2 / 2 by ring)
  refine ⟨m, hm, hneg, fun k ↦ ?_⟩
  have h := norm_integral_pow_posSliceMeasure_sub_integral_pow_negSliceMeasure_le
    (hL.integrableOn_sliceDensity hα hχ hχ₀ isOpen_ball (hσ.of_le (by simp))
      (closedBall_subset_ball hrb)) hm hneg k
  rwa [max_eq_left hr.le, mul_div_cancel₀ _ two_ne_zero] at h

end IsHermitianLine

end CovariantDerivative
