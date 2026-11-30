/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.Lifting
public import TauCeti.Analysis.PDE.Ellipticity.PrincipalFlux
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.EnergyForm.WeakDivergence
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.PDE.Regularity.Boundary.ScalarBootstrap
import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.Complex
import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.FlatTrace
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.Wkp.SmoothClosure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Topology.Instances.Matrix

/-!
# A Dirichlet harmonic height at a flat boundary

The normalized `euclideanHalfDisc` uses the second coordinate as its inward normal.
`exists_weak_harmonicHeight` solves the affine Dirichlet problem for a measurable
uniformly elliptic coefficient field. For ambient smooth coefficients,
`exists_smooth_harmonicHeight` gives a smaller patch and a height smooth across
the seam. It has zero principal-flux divergence in the open half, vanishes on the
flat segment, and has strictly positive inward normal derivative at the centre.
The flux is `principalFlux` from the ellipticity layer. These properties allow
the height to normalize flat-boundary isothermal coordinates.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix Topology

namespace TauCeti.PDE

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- The open half-disc of radius `R` with normal coordinate `x 1`. -/
def euclideanHalfDisc (R : ℝ) : Opens E₂ :=
  ⟨ball 0 R ∩ {x | 0 < x 1},
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)⟩

/-- The underlying set is the open ball intersected with the positive normal half-space. -/
@[simp]
theorem coe_euclideanHalfDisc (R : ℝ) :
    (euclideanHalfDisc R : Set E₂) = ball 0 R ∩ {x | 0 < x 1} := by
  rw [euclideanHalfDisc, Opens.coe_mk]

/-- Membership consists of the radius bound and positive second coordinate. -/
@[simp]
theorem mem_euclideanHalfDisc {R : ℝ} {x : E₂} :
    x ∈ euclideanHalfDisc R ↔ x ∈ ball 0 R ∧ 0 < x 1 := Iff.rfl

/-- The Euclidean half-disc is contained in the ball of the same radius. -/
theorem euclideanHalfDisc_subset_ball (R : ℝ) : (euclideanHalfDisc R : Set E₂) ⊆ ball 0 R :=
  fun _ hx ↦ (mem_euclideanHalfDisc.1 hx).1

/-- The closure of the Euclidean half-disc lies in the closed ball of the same radius. -/
theorem closure_euclideanHalfDisc_subset {R : ℝ} :
    closure (euclideanHalfDisc R : Set E₂) ⊆ closedBall 0 R :=
  closure_minimal ((euclideanHalfDisc_subset_ball R).trans ball_subset_closedBall)
    isClosed_closedBall

/-- Every Euclidean half-disc is bounded. -/
theorem euclideanHalfDisc_bounded (R : ℝ) : Bornology.IsBounded (euclideanHalfDisc R : Set E₂) :=
  isBounded_ball.subset (euclideanHalfDisc_subset_ball R)

/-- Increasing the radius enlarges the Euclidean half-disc. -/
theorem euclideanHalfDisc_mono {ρ R : ℝ} (h : ρ ≤ R) :
    euclideanHalfDisc ρ ≤ euclideanHalfDisc R := fun _ hx ↦
  mem_euclideanHalfDisc.2 ⟨ball_subset_ball h (mem_euclideanHalfDisc.1 hx).1,
    (mem_euclideanHalfDisc.1 hx).2⟩

/-- Intersecting a Euclidean half-disc with a smaller concentric ball restricts the radius. -/
theorem euclideanHalfDisc_inf_ball {R ρ : ℝ} (h : ρ ≤ R) :
    euclideanHalfDisc R ⊓ (⟨ball 0 ρ, isOpen_ball⟩ : Opens E₂) = euclideanHalfDisc ρ := by
  ext x
  simp only [Opens.coe_inf, Opens.coe_mk, coe_euclideanHalfDisc, mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h' ↦ ⟨h'.2, h'.1.2⟩, fun h' ↦ ⟨⟨ball_subset_ball h h'.1, h'.2⟩, h'.1⟩⟩

/-- The Euclidean half-disc is convex. -/
theorem convex_euclideanHalfDisc (R : ℝ) : Convex ℝ (euclideanHalfDisc R : Set E₂) := by
  rw [coe_euclideanHalfDisc]
  exact (convex_ball 0 R).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (1 : Fin 2)).isLinear 0)

private theorem memLp_harmonicHeight_energy {R : ℝ} (hR : 0 < R)
    {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (ball 0 (2 * R))) :
    MemLp (fun x ↦ energyIntegrand (a x) 0 0) (∞ : ℝ≥0∞)
      (volume.restrict (euclideanHalfDisc R)) := by
  have hcl := closure_euclideanHalfDisc_subset (R := R)
  have hA : ContinuousOn a (closure (euclideanHalfDisc R : Set E₂)) :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (ha i j).continuousOn.mono (hcl.trans (closedBall_subset_ball (by linarith)))
  exact memLp_energyIntegrand_of_continuousOn (euclideanHalfDisc_bounded R).isCompact_closure hA
    continuousOn_const continuousOn_const

private theorem harmonicHeight_coeff_measurable {R : ℝ} (hR : 0 < R)
    {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (ball 0 (2 * R))) :
    AEStronglyMeasurable a (volume.restrict (euclideanHalfDisc R)) := by
  have haCont : ContinuousOn a (euclideanHalfDisc R : Set E₂) :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (ha i j).continuousOn.mono ((euclideanHalfDisc_subset_ball R).trans
        (ball_subset_ball (by linarith)))
  exact haCont.aestronglyMeasurable (euclideanHalfDisc R).isOpen.measurableSet

private theorem harmonicHeight_coercive {R lam Lam : ℝ}
    {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (euclideanHalfDisc R)))
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ∞ (volume.restrict (euclideanHalfDisc R))) :
    IsCoercive (energyFormH1L0 hcoeff) :=
  hEll.isCoercive_energyFormH1L0_of_subset_ball (beta := 0) (gamma := 0)
    ha aestronglyMeasurable_const aestronglyMeasurable_const
    (by simp) (by simp) (by simp) (euclideanHalfDisc_subset_ball R)
    (by simpa using hEll.pos) hcoeff

/-- For an almost-everywhere strongly measurable uniformly elliptic coefficient field
on the Euclidean half-disc, the weak Dirichlet height has the boundary class of the
normal coordinate. -/
theorem exists_weak_harmonicHeight {R lam Lam : ℝ} {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (euclideanHalfDisc R)))
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam) :
    let Ω := euclideanHalfDisc R
    ∃ v g : W1p volume Ω 2, v - g ∈ w1p0Submodule volume Ω 2 ∧
      (W1p.value g =ᵐ[volume.restrict Ω] fun x ↦ x 1) ∧
      (W1p.gradient g =ᵐ[volume.restrict Ω] fun _ ↦ EuclideanSpace.single 1 1) ∧
      ∀ w : W1p0 volume Ω 2, energyFormH1 a 0 0 v (w : W1p volume Ω 2) = 0 := by
  intro Ω
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    hEll.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx ↦ hEll.upper_bound hx) (by simp) (by simp)
  have hCoer := harmonicHeight_coercive ha hEll hcoeff
  let e : E₂ := EuclideanSpace.single 1 1
  obtain ⟨g, hg, hg'⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := 2) (euclideanHalfDisc_bounded R) (InnerProductSpace.toDual ℝ E₂ e)
  let v := dirichletSolutionWithLiftingL hcoeff hCoer (g, 0)
  refine ⟨v, g, dirichletSolutionWithLiftingL_sub_mem hcoeff hCoer g 0, ?_, ?_, ?_⟩
  · refine hg.trans (.of_forall fun x ↦ ?_)
    simp [e, EuclideanSpace.inner_single_left]
  · simpa only [e, LinearIsometryEquiv.symm_apply_apply] using hg'
  · intro w
    simp [v]

private theorem contDiffOn_columnDivergence {R : ℝ} {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (ball 0 (2 * R))) :
    ContDiffOn ℝ ∞ (fun z ↦ LinearMap.trace ℝ E₂
      (fderiv ℝ (fun x ↦ principalFlux (a x) (EuclideanSpace.single 1 1)) z).toLinearMap)
      (ball 0 (2 * R)) :=
  contDiffOn_principalFlux_divergence isOpen_ball ha contDiffOn_const

private theorem harmonicHeight_correction_eq_forall_test {R : ℝ}
    (hR : 0 < R) {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (ball 0 (2 * R)))
    {v g : W1p volume (euclideanHalfDisc R) 2}
    (hg : W1p.gradient g =ᵐ[volume.restrict (euclideanHalfDisc R)]
      fun _ ↦ EuclideanSpace.single 1 1)
    (hv : ∀ w : W1p0 volume (euclideanHalfDisc R) 2, energyFormH1 a 0 0 v w = 0)
    (φ : 𝓓(euclideanHalfDisc R, ℝ)) :
    energyFormH1 a 0 0 (v - g) (W1p.ofTestFunctionₗ volume (euclideanHalfDisc R) 2 φ) =
      ∫ z in euclideanHalfDisc R, LinearMap.trace ℝ E₂
        (fderiv ℝ (fun x ↦ principalFlux (a x) (EuclideanSpace.single 1 1)) z).toLinearMap *
        φ z := by
  let t : W1p0 volume (euclideanHalfDisc R) 2 :=
    ⟨W1p.ofTestFunctionₗ volume (euclideanHalfDisc R) 2 φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hv₀ : energyFormH1 a 0 0 v (W1p.ofTestFunctionₗ volume (euclideanHalfDisc R) 2 φ) = 0 := by
    simpa only [t, Subtype.coe_mk] using hv t
  have hcoeff := memLp_harmonicHeight_energy hR ha
  have hsub : (euclideanHalfDisc R : Set E₂) ⊆ ball 0 (2 * R) := fun z hz ↦
    ball_subset_ball (by linarith) (mem_euclideanHalfDisc.1 hz).1
  have hf : ContDiffOn ℝ 1 (fun x ↦ principalFlux (a x) (EuclideanSpace.single 1 1))
      (euclideanHalfDisc R : Set E₂) :=
    ((contDiffOn_principalFlux ha contDiffOn_const).of_le (by simp)).mono hsub
  have hsub := energyFormH1_sub_left hcoeff v
    (W1p.ofTestFunctionₗ volume (euclideanHalfDisc R) 2 φ) g
  simp only [← Pi.zero_def] at hsub
  rw [hsub, hv₀, energyFormH1_eq_neg_setIntegral_divergence_test g hg hf φ, zero_sub, neg_neg]

private theorem exists_smooth_harmonicHeight_correction {R lam Lam : ℝ} (hR : 0 < R)
    {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (ball 0 (2 * R)))
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam)
    {v g : W1p volume (euclideanHalfDisc R) 2}
    (hw : v - g ∈ w1p0Submodule volume (euclideanHalfDisc R) 2)
    (hg : W1p.gradient g =ᵐ[volume.restrict (euclideanHalfDisc R)]
      fun _ ↦ EuclideanSpace.single 1 1)
    (hv : ∀ w : W1p0 volume (euclideanHalfDisc R) 2, energyFormH1 a 0 0 v w = 0) :
    ∃ f : E₂ → ℝ, ContDiffOn ℝ ∞ f (closure (euclideanHalfDisc (R / 2) : Set E₂)) ∧
      W1p.value (v - g) =ᵐ[volume.restrict (euclideanHalfDisc (R / 2))] f := by
  let D := euclideanHalfDisc R
  let H : Opens E₂ := ⟨{x | 0 < x 1}, isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous⟩
  let U : Opens E₂ := ⟨ball 0 R, isOpen_ball⟩
  let V : Opens E₂ := ⟨ball 0 (R / 2), isOpen_ball⟩
  let ν : E₂ := EuclideanSpace.single 1 1
  let F := fun z ↦ LinearMap.trace ℝ E₂ (fderiv ℝ (fun x ↦ principalFlux (a x) ν) z).toLinearMap
  have hH (z : E₂) : z ∈ H ↔ 0 < inner ℝ z ν := by
    simp [H, ν, EuclideanSpace.inner_single_right]
  have hDU : (D : Set E₂) ∩ U = (H : Set E₂) ∩ U := by
    simp only [D, H, U, coe_euclideanHalfDisc, Opens.coe_mk]
    rw [inter_comm (ball _ _) _, inter_assoc, inter_self]
  have hcoeff := memLp_harmonicHeight_energy hR ha
  have hF : ContDiffOn ℝ ∞ F (ball (0 : E₂) (2 * R)) := contDiffOn_columnDivergence ha
  have hDv : closure (D : Set E₂) ⊆ ball 0 (2 * R) :=
    closure_euclideanHalfDisc_subset.trans (closedBall_subset_ball (by linarith))
  have hF2 : MemLp F 2 (volume.restrict D) :=
    (hF.continuousOn.mono hDv).memLp_restrict_of_subset_isCompact
      (euclideanHalfDisc_bounded R).isCompact_closure D.isOpen.measurableSet subset_closure 2
  have hμ := Measure.restrict_mono_set (volume : Measure E₂)
    (SetLike.coe_subset_coe.mpr (inf_le_left : D ⊓ U ≤ D))
  have hD2 : (U : Set E₂) ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  have hVU : closure (V : Set E₂) ⊆ U := by
    refine (closure_minimal ball_subset_closedBall isClosed_closedBall).trans ?_
    exact closedBall_subset_ball (by linarith)
  have hQ := forall_exists_value_eq_value_restrictL_of_halfSpace hH hDU hEll.pos
    (fun z hz ξ ↦ by rw [matrixBilinearForm_self]; exact hEll.lower_bound hz.1 ξ)
    (fun i j ↦ (ha i j).mono hD2) (hF.mono hD2)
    (fun φ ↦ by
      let q : W1p0 volume (D ⊓ U) 2 := ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      have h := forall_energyFormH1_restrictL_eq_setIntegral inf_le_left
        (hcoeff.mono_measure hμ) (harmonicHeight_correction_eq_forall_test hR ha hg hv)
        (hF2.mono_measure hμ) q
      exact h.trans (integral_congr_ae <|
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono fun z hz ↦ by
          simpa only [q, Subtype.coe_mk] using congrArg (F z * ·) hz))
    (fun _ _ hψ hψc _ ↦ W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hw)
    (isBounded_ball.isCompact_closure) hVU
  have hDV : D ⊓ V = euclideanHalfDisc (R / 2) := euclideanHalfDisc_inf_ball (by linarith)
  have hcon := (convex_euclideanHalfDisc (R / 2)).exists_contDiffOn_closure_ae_eq_of_forall_wkp
    (u := W1p.value (v - g))
  refine hcon fun k ↦ ?_
  obtain ⟨Q, hQk⟩ := hQ k
  have hvQ : Wkp.value k Q =ᵐ[volume.restrict (D ⊓ V)] W1p.value (v - g) :=
    hQk ▸ W1p.value_restrictL_ae inf_le_left (v - g)
  have hwQ : ∃ W : Wkp volume (D ⊓ V) 2 k,
      Wkp.value k W =ᵐ[volume.restrict (D ⊓ V)] W1p.value (v - g) := ⟨Q, hvQ⟩
  exact hDV ▸ hwQ

private def heightCoordinates : ℂ ≃ₗᵢ[ℝ] E₂ := Complex.orthonormalBasisOneI.repr

private theorem heightCoordinates_normal (z : ℂ) : heightCoordinates z 1 = z.im := by
  simp [heightCoordinates, Complex.orthonormalBasisOneI_repr_apply]

private def heightHalfDiscChart : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] E₂ :=
  (halfDiscChart (0 : ℂ)).symm.trans heightCoordinates.toAffineIsometryEquiv

private theorem heightHalfDiscChart_normal (x : WithLp 2 (ℝ × ℝ)) :
    heightHalfDiscChart x 1 = x.fst := by
  rw [heightHalfDiscChart, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, heightCoordinates_normal,
    im_halfDiscChart_symm (by simp)]

private theorem heightHalfDiscChart_norm (x : WithLp 2 (ℝ × ℝ)) :
    ‖heightHalfDiscChart x‖ = ‖x‖ := by
  rw [heightHalfDiscChart, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, LinearIsometryEquiv.norm_map]
  simpa using norm_halfDiscChart_symm_sub 0 x

private theorem heightHalfDiscChart_preimage (r : ℝ) :
    (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) =
      heightHalfDiscChart ⁻¹' (euclideanHalfDisc r : Set E₂) := by
  ext x
  simp only [SetLike.mem_coe, mem_preimage, mem_halfDisc, mem_euclideanHalfDisc,
    mem_ball_zero_iff, heightHalfDiscChart_normal, heightHalfDiscChart_norm]

private theorem mem_halfDiscFlatTraceZeroSubmodule_of_mem_w1p0 (R : ℝ)
    {w : W1p volume (halfDisc R) 2} (hw : w ∈ w1p0Submodule volume (halfDisc R) 2) :
    w ∈ W1p.halfDiscFlatTraceZeroSubmodule (by norm_num) R := by
  obtain ⟨_, hL⟩ := exists_isLipschitzDomainWith_halfDisc R
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  apply (W1p.mem_halfDiscFlatTraceZeroSubmodule_iff hp hL).2
  have h := (W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero hp hL (isBounded_halfDisc R) w).1 hw
  rw [← restrict_frontier_restrict_halfDiscFlatSegment R, h]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 _)] with x hx
  exact hx

private theorem harmonicHeight_correction_eq_zero_on_flat {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {w : W1p volume (euclideanHalfDisc R) 2}
    (hw : w ∈ w1p0Submodule volume (euclideanHalfDisc R) 2) {f : E₂ → ℝ}
    (hf : ContinuousOn f (closure (euclideanHalfDisc r : Set E₂)))
    (hwf : W1p.value w =ᵐ[volume.restrict (euclideanHalfDisc r)] f)
    {x : E₂} (hx : x ∈ ball 0 r) (hx0 : x 1 = 0) : f x = 0 := by
  let e := heightHalfDiscChart
  let w' := W1p.compAffineIsometryEquivL e (heightHalfDiscChart_preimage R) w
  have hw' : w' ∈ w1p0Submodule volume (halfDisc R) 2 :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule e (heightHalfDiscChart_preimage R) hw
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let u := W1p.restrictL (halfDisc_mono hrR) w'
  have hu : u ∈ W1p.halfDiscFlatTraceZeroSubmodule hp r :=
    W1p.restrictL_mem_halfDiscFlatTraceZeroSubmodule hp hrR
      (mem_halfDiscFlatTraceZeroSubmodule_of_mem_w1p0 R hw')
  have hmp : MeasurePreserving e (volume.restrict (halfDisc r))
      (volume.restrict (euclideanHalfDisc r)) := by
    rw [heightHalfDiscChart_preimage r]
    exact e.measurePreserving.restrict_preimage (euclideanHalfDisc r).isOpen.measurableSet
  have hue : W1p.value u =ᵐ[volume.restrict (halfDisc r)] f ∘ e := by
    refine (W1p.value_restrictL_ae (halfDisc_mono hrR) w').trans ?_
    have hval := W1p.value_compAffineIsometryEquivL_ae e (heightHalfDiscChart_preimage R) w
    have hrest : (W1p.value w' : _ → ℝ) =ᵐ[volume.restrict (halfDisc r)]
        (W1p.value w : _ → ℝ) ∘ e :=
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (halfDisc_mono hrR)) hval
    exact hrest.trans (hmp.quasiMeasurePreserving.ae_eq_comp hwf)
  have he : MapsTo e (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) (euclideanHalfDisc r) :=
    fun _ h ↦ by rwa [heightHalfDiscChart_preimage r] at h
  have hfe : ContinuousOn (f ∘ e) (closure (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))) :=
    hf.comp e.continuous.continuousOn (he.closure e.continuous)
  have hflat := (W1p.mem_halfDiscFlatTraceZeroSubmodule_iff_of_continuousOn hp hr hfe hue).1 hu
  have hy : e.symm x ∈ halfDiscFlatSegment r := by
    rw [mem_halfDiscFlatSegment]
    have hn : ‖e (e.symm x)‖ = ‖e.symm x‖ := heightHalfDiscChart_norm (e.symm x)
    have hi : e (e.symm x) 1 = (e.symm x).fst := heightHalfDiscChart_normal (e.symm x)
    rw [e.apply_symm_apply] at hn hi
    exact ⟨hn.symm ▸ (mem_ball_zero_iff.1 hx).le, hi.symm.trans hx0⟩
  simpa only [Function.comp_apply, e.apply_symm_apply] using hflat (e.symm x) hy

private theorem exists_ambient_harmonicHeight_extension {r : ℝ} (hr : 0 < r) {f : E₂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (closure (euclideanHalfDisc r : Set E₂))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ∃ F : E₂ → ℝ, ContDiffOn ℝ ∞ F (ball 0 ρ) ∧
      EqOn F f (ball 0 ρ ∩ {x : E₂ | 0 ≤ x 1}) := by
  let e := heightCoordinates
  let U := ball (0 : ℂ) r
  have him (z : ℂ) : e z 1 = z.im := heightCoordinates_normal z
  have hpre : e ⁻¹' (euclideanHalfDisc r : Set E₂) = interior (U ∩ {z : ℂ | 0 ≤ z.im}) := by
    ext z
    rw [interior_inter_setOf_im_nonneg isOpen_ball]
    simp [him, e]
  have hm : MapsTo e (interior (U ∩ {z : ℂ | 0 ≤ z.im})) (euclideanHalfDisc r) :=
    fun _ h ↦ by rwa [← hpre] at h
  have hmaps : MapsTo e (U ∩ {z : ℂ | 0 ≤ z.im}) (closure (euclideanHalfDisc r : Set E₂)) :=
    (hm.closure e.continuous).mono_left (subset_closure_interior_inter_setOf_im_nonneg isOpen_ball)
  let c : ℂ ≃L[ℝ] ℝ × ℝ :=
    Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  let d : (ℝ × ℝ) ≃L[ℝ] E₂ := c.symm.trans e.toContinuousLinearEquiv
  have hnormal (q : ℝ × ℝ) : d q 1 = q.1 := by
    simp only [d, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, him]
    obtain ⟨z, rfl⟩ := c.surjective q
    simp [c]
  let S : Set (ℝ × ℝ) := d ⁻¹' ball 0 r
  have hS : S ∈ 𝓝 (0 : ℝ × ℝ) := (isOpen_ball.preimage d.continuous).mem_nhds (by simp [hr])
  have hfS : ContDiffOn ℝ ∞ (f ∘ d) (S ∩ HalfSpaceExtension.upperHalfSpace ℝ) := by
    apply hf.comp d.contDiff.contDiffOn
    intro q hq
    have hqBall : c.symm q ∈ U := by
      simpa only [U, S, mem_preimage, mem_ball_zero_iff, d, ContinuousLinearEquiv.trans_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using hq.1
    have hqNormal : 0 ≤ (c.symm q).im := by
      have h := HalfSpaceExtension.mem_upperHalfSpace.1 hq.2
      rw [← hnormal q] at h
      simpa only [d, ContinuousLinearEquiv.trans_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, him] using h
    simpa only [d, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hmaps ⟨hqBall, hqNormal⟩
  obtain ⟨g, δ, hδ, _, hg, hgf⟩ := HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace
    (n := ⊤) hfS hS
  have hd : d.symm ⁻¹' ball 0 δ ∈ 𝓝 (0 : E₂) :=
    (isOpen_ball.preimage d.symm.continuous).mem_nhds (by simp [hδ])
  obtain ⟨η, hη, hηδ⟩ := nhds_basis_ball.mem_iff.1 hd
  let ρ := min η (r / 2)
  have hρ : 0 < ρ := lt_min hη (by positivity)
  have hρr : ρ < r := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨ρ, hρ, hρr, g ∘ d.symm, (hg.comp d.symm.contDiff).contDiffOn, fun y hy ↦ ?_⟩
  have hn : (d.symm y).1 = y 1 := (hnormal (d.symm y)).symm.trans (by simp)
  simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using
    hgf ⟨hηδ (ball_subset_ball (min_le_left _ _) hy.1),
      HalfSpaceExtension.mem_upperHalfSpace.2 (hn.symm ▸ hy.2)⟩

private def heightNormal : E₂ := EuclideanSpace.single 1 1

private theorem norm_heightNormal : ‖heightNormal‖ = 1 := by
  simp [heightNormal, EuclideanSpace.single, PiLp.norm_single]

private theorem heightNormal_dual :
    (InnerProductSpace.toDual ℝ E₂ heightNormal) = EuclideanSpace.proj 1 := by
  ext x
  simp [heightNormal, EuclideanSpace.inner_single_left]

private theorem heightNormal_apply : heightNormal 1 = 1 := by
  simp [heightNormal]

private def heightBarrier (R k : ℝ) (x : E₂) : ℝ :=
  (R / (Real.exp (k * R) - 1)) * (Real.exp (k * x 1) - 1)

private def heightBarrierSlope (R k : ℝ) (x : E₂) : ℝ :=
  (R / (Real.exp (k * R) - 1) * k) * Real.exp (k * x 1)

private theorem contDiff_heightBarrier (R k : ℝ) : ContDiff ℝ ∞ (heightBarrier R k) := by
  unfold heightBarrier
  -- Use the bundled projection so `fun_prop` can see the smooth coordinate map.
  change ContDiff ℝ ∞ (fun x ↦ _ * (Real.exp (k * EuclideanSpace.proj 1 x) - 1))
  fun_prop

private theorem heightBarrier_le_normal {R k : ℝ} (hR : 0 < R) (hk : 0 < k)
    {x : E₂} (hx : x ∈ euclideanHalfDisc R) : heightBarrier R k x ≤ x 1 := by
  have hx0 := (mem_euclideanHalfDisc.1 hx).2.le
  have hxR : x 1 ≤ R := by
    have hnorm := PiLp.norm_apply_le (p := 2) x 1
    rw [Real.norm_eq_abs, abs_of_nonneg hx0] at hnorm
    exact hnorm.trans (mem_ball_zero_iff.1 (mem_euclideanHalfDisc.1 hx).1).le
  let t := x 1 / R
  have ht : 0 ≤ t := div_nonneg hx0 hR.le
  have ht1 : t ≤ 1 := (div_le_one hR).2 hxR
  have hconv : Real.exp ((1 - t) • (0 : ℝ) + t • (k * R)) ≤
      (1 - t) • Real.exp 0 + t • Real.exp (k * R) :=
    convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (k * R))
      (sub_nonneg.2 ht1) ht (sub_add_cancel _ _)
  have he : (1 - t) • (0 : ℝ) + t • (k * R) = k * x 1 := by
    simp only [smul_eq_mul]
    dsimp [t]
    field_simp
    ring
  rw [he, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hconv
  have hden : 0 < Real.exp (k * R) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hk hR))
  have h : Real.exp (k * x 1) - 1 ≤ t * (Real.exp (k * R) - 1) := by linarith
  calc
    heightBarrier R k x ≤ (R / (Real.exp (k * R) - 1)) * (t * (Real.exp (k * R) - 1)) :=
      mul_le_mul_of_nonneg_left h (div_nonneg hR.le hden.le)
    _ = x 1 := by
      dsimp [t]
      have hden' : Real.exp (R * k) - 1 ≠ 0 := by
        simpa only [mul_comm R k] using hden.ne'
      field_simp [hR.ne', hden.ne', hden']

private theorem heightBarrierSlope_pos {R k : ℝ} (hR : 0 < R) (hk : 0 < k) (x : E₂) :
    0 < heightBarrierSlope R k x := by
  have hden := sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hk hR))
  exact mul_pos (mul_pos (div_pos hR hden) hk) (Real.exp_pos _)

private theorem hasFDerivAt_heightBarrier (R k : ℝ) (x : E₂) :
    HasFDerivAt (heightBarrier R k)
      (heightBarrierSlope R k x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  let P : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 1
  let c := R / (Real.exp (k * R) - 1)
  have h := (P.hasFDerivAt (x := x) |>.const_smul k).exp
  have h' : HasFDerivAt (heightBarrier R k) (c • Real.exp (k * x 1) • k • P) x :=
    (h.sub_const 1).const_smul c
  have he : c • Real.exp (k * x 1) • k • P = heightBarrierSlope R k x • P := by
    simp only [heightBarrierSlope, smul_smul]
    congr 1
    dsimp [c]
    ring
  exact he ▸ h'

private theorem fderiv_heightBarrierSlope (R k : ℝ) (x : E₂) :
    fderiv ℝ (heightBarrierSlope R k) x =
      (heightBarrierSlope R k x * k) • EuclideanSpace.proj 1 := by
  let P : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 1
  let c := R / (Real.exp (k * R) - 1) * k
  have h := (P.hasFDerivAt (x := x) |>.const_smul k).exp
  have h' : HasFDerivAt (heightBarrierSlope R k) (c • Real.exp (k * x 1) • k • P) x :=
    h.const_smul c
  rw [h'.fderiv]
  simp only [heightBarrierSlope, smul_smul]
  congr 1
  dsimp [c]
  ring

private theorem gradient_heightBarrier (R k : ℝ) :
    ∇ (heightBarrier R k) = fun x ↦ heightBarrierSlope R k x • heightNormal := by
  ext x : 1
  apply (InnerProductSpace.toDual ℝ E₂).injective
  rw [toDual_gradient, (hasFDerivAt_heightBarrier R k x).fderiv, map_smul, heightNormal_dual]

private theorem heightBarrier_divergence {R k : ℝ} {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    {x : E₂} (hF : DifferentiableAt ℝ (fun z ↦ principalFlux (a z) heightNormal) x) :
    LinearMap.trace ℝ E₂ (fderiv ℝ (fun z ↦
      principalFlux (a z) (∇ (heightBarrier R k) z)) x).toLinearMap =
      heightBarrierSlope R k x *
        (LinearMap.trace ℝ E₂ (fderiv ℝ (fun z ↦ principalFlux (a z) heightNormal) x).toLinearMap +
          k * matrixBilinearForm (a x) heightNormal heightNormal) := by
  have hd : DifferentiableAt ℝ (heightBarrierSlope R k) x := by
    unfold heightBarrierSlope
    -- Use the bundled projection rather than evaluation on the PiLp carrier.
    change DifferentiableAt ℝ (fun z ↦ _ * Real.exp (k * EuclideanSpace.proj 1 z)) x
    fun_prop
  rw [gradient_heightBarrier]
  simp only [principalFlux_smul]
  rw [trace_fderiv_smul hd hF, fderiv_heightBarrierSlope]
  simp only [smul_apply, smul_eq_mul]
  rw [← heightNormal_dual, InnerProductSpace.toDual_apply_apply, real_inner_comm,
    inner_principalFlux]
  ring

private theorem exists_heightBarrier_divergence_nonneg {R lam Lam : ℝ} (hR : 0 < R)
    {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (ball 0 (2 * R)))
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam) :
    ∃ k > 0, ∀ x ∈ euclideanHalfDisc R,
      0 ≤ LinearMap.trace ℝ E₂ (fderiv ℝ (fun z ↦
        principalFlux (a z) (∇ (heightBarrier R k) z)) x).toLinearMap := by
  let F := fun z ↦ principalFlux (a z) heightNormal
  let d := fun z ↦ LinearMap.trace ℝ E₂ (fderiv ℝ F z).toLinearMap
  have hd : ContinuousOn d (closure (euclideanHalfDisc R : Set E₂)) :=
    (contDiffOn_columnDivergence ha).continuousOn.mono
      (closure_euclideanHalfDisc_subset.trans (closedBall_subset_ball (by linarith)))
  obtain ⟨m, hm⟩ := (euclideanHalfDisc_bounded R).isCompact_closure.bddBelow_image hd
  let k := (|m| + 1) / lam
  have hk : 0 < k := div_pos (by positivity) hEll.pos
  refine ⟨k, hk, fun x hx ↦ ?_⟩
  have hx' : x ∈ ball 0 (2 * R) :=
    ball_subset_ball (by linarith) (mem_euclideanHalfDisc.1 hx).1
  have hF₀ : ContDiffOn ℝ ∞ F (ball 0 (2 * R)) := contDiffOn_principalFlux ha contDiffOn_const
  have hF : DifferentiableAt ℝ F x :=
    (hF₀.differentiableOn (by simp) x hx').differentiableAt (isOpen_ball.mem_nhds hx')
  have hm' : m ≤ d x := hm (mem_image_of_mem d (subset_closure hx))
  have he : lam ≤ matrixBilinearForm (a x) heightNormal heightNormal := by
    rw [matrixBilinearForm_self]
    simpa only [norm_heightNormal, one_pow, mul_one] using hEll.lower_bound hx heightNormal
  have hk' : k * lam = |m| + 1 := div_mul_cancel₀ _ hEll.pos.ne'
  have hcomp := mul_le_mul_of_nonneg_left he hk.le
  rw [hk'] at hcomp
  rw [heightBarrier_divergence hF]
  refine mul_nonneg (heightBarrierSlope_pos hR hk x).le ?_
  have hnonneg : 0 ≤ d x + k * matrixBilinearForm (a x) heightNormal heightNormal := by
    linarith [neg_abs_le m]
  simpa only [d, F] using hnonneg

private theorem heightBarrier_le_weakHarmonicHeight {R lam Lam : ℝ} (hR : 0 < R)
    {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (ball 0 (2 * R)))
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam)
    {v g : W1p volume (euclideanHalfDisc R) 2}
    (hw : v - g ∈ w1p0Submodule volume (euclideanHalfDisc R) 2)
    (hg : W1p.value g =ᵐ[volume.restrict (euclideanHalfDisc R)] fun x ↦ x 1)
    (hv : ∀ w : W1p0 volume (euclideanHalfDisc R) 2, energyFormH1 a 0 0 v w = 0) :
    ∃ k > 0, heightBarrier R k ≤ᵐ[volume.restrict (euclideanHalfDisc R)] W1p.value v := by
  let Ω := euclideanHalfDisc R
  obtain ⟨k, hk, hd⟩ := exists_heightBarrier_divergence_nonneg hR ha hEll
  let B := heightBarrier R k
  have hΩR : (Ω : Set E₂) ⊆ closedBall 0 R := subset_closure.trans
    closure_euclideanHalfDisc_subset
  obtain ⟨b, hb, hbg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := 2) isOpen_univ ((contDiff_heightBarrier R k).of_le (by simp)).contDiffOn
    (isCompact_closedBall (0 : E₂) R) hΩR (subset_univ _)
  have hle : W1p.value b ≤ᵐ[volume.restrict Ω] W1p.value g := by
    filter_upwards [hb, hg, ae_restrict_mem Ω.isOpen.measurableSet] with x hbx hgx hx
    rw [hbx, hgx]
    exact heightBarrier_le_normal hR hk hx
  have hcoeff := memLp_harmonicHeight_energy hR ha
  obtain ⟨C, hC, hcoer⟩ := harmonicHeight_coercive
    (harmonicHeight_coeff_measurable hR ha) hEll hcoeff
  have hB : ContDiffOn ℝ ∞ B (ball 0 (2 * R)) := (contDiff_heightBarrier R k).contDiffOn
  have hgrad : ContDiffOn ℝ ∞ (∇ B) (ball 0 (2 * R)) :=
    (InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hB.fderiv_of_isOpen isOpen_ball (by simp))
  have hflux := contDiffOn_principalFlux ha hgrad
  let d := fun x ↦ LinearMap.trace ℝ E₂
    (fderiv ℝ (fun z ↦ principalFlux (a z) (∇ B z)) x).toLinearMap
  have hcl : closure (Ω : Set E₂) ⊆ ball 0 (2 * R) :=
    closure_euclideanHalfDisc_subset.trans (closedBall_subset_ball (by linarith))
  have hdC : ContinuousOn d (closure (Ω : Set E₂)) := by
    have hD := hflux.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
    simpa only [d, Function.comp_def, traceCLM_apply] using
      ((traceCLM ℝ E₂).continuous.comp_continuousOn hD).mono hcl
  have hdLp : MemLp d 2 (volume.restrict Ω) :=
    hdC.memLp_restrict_of_subset_isCompact (euclideanHalfDisc_bounded R).isCompact_closure
      Ω.isOpen.measurableSet subset_closure 2
  refine ⟨k, hk, ?_⟩
  have h := value_le_of_energyFormH1_le hcoeff
    (W1p.posPart_sub_mem_w1p0Submodule_of_le (by norm_num) hw hle) hC
    (fun w ↦ by simpa only [pow_two, ← mul_assoc, energyFormH1L0_apply] using hcoer w) ?_
  · filter_upwards [hb, h] with x hbx hx
    exact hbx ▸ hx
  · intro w hwn
    simp only [← Pi.zero_def]
    rw [hv w, energyFormH1_eq_neg_setIntegral_divergence b hbg hcoeff
      ((hflux.of_le (by simp)).mono (subset_closure.trans hcl)) hdLp w]
    apply neg_nonpos.2 (integral_nonneg_of_ae ?_)
    filter_upwards [hwn, ae_restrict_mem Ω.isOpen.measurableSet] with x hwx hx
    exact mul_nonneg (hd x hx) hwx

private theorem harmonicHeight_divergence_eq_zero {R ρ : ℝ} (hR : 0 < R) (hρR : ρ ≤ R)
    {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (ball 0 (2 * R)))
    {v : W1p volume (euclideanHalfDisc R) 2}
    (hv : ∀ w : W1p0 volume (euclideanHalfDisc R) 2, energyFormH1 a 0 0 v w = 0)
    {V : E₂ → ℝ} (hV : ContDiffOn ℝ ∞ V (ball 0 ρ))
    (hvV : W1p.value v =ᵐ[volume.restrict (euclideanHalfDisc ρ)] V) :
    ∀ x ∈ euclideanHalfDisc ρ,
      LinearMap.trace ℝ E₂ (fderiv ℝ (fun z ↦ principalFlux (a z) (∇ V z)) x).toLinearMap = 0 := by
  let Ω := euclideanHalfDisc ρ
  let hΩ := euclideanHalfDisc_mono hρR
  let u := W1p.restrictL hΩ v
  let F := fun z ↦ principalFlux (a z) (∇ V z)
  have hB : (Ω : Set E₂) ⊆ ball 0 ρ := fun _ hz ↦ (mem_euclideanHalfDisc.1 hz).1
  have hgrad : ContDiffOn ℝ ∞ (∇ V) (ball 0 ρ) :=
    (InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hV.fderiv_of_isOpen isOpen_ball (by simp))
  have hF : ContDiffOn ℝ 1 F (Ω : Set E₂) := (contDiffOn_principalFlux
    (fun i j ↦ (ha i j).mono (ball_subset_ball (by linarith))) hgrad).of_le (by simp) |>.mono hB
  refine (hF.isSolenoidalOn_iff (μ := volume)).1 ((isSolenoidalOn_iff).2 ⟨?_, ?_⟩)
  · exact hF.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  · intro φ
    have huV := (W1p.value_restrictL_ae hΩ v).trans hvV
    have hd := ((W1p.hasWeakFDerivOn u).congr_ae huV).ae_eq
      (((hV.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))).mono hB).hasWeakFDerivOn_fderiv
        (μ := volume))
    have hg : W1p.gradient u =ᵐ[volume.restrict Ω] ∇ V := by
      filter_upwards [hd] with x hx
      exact (InnerProductSpace.toDual ℝ E₂).injective (hx.trans toDual_gradient.symm)
    have hcoeff := (memLp_harmonicHeight_energy hR ha).mono_measure
      (Measure.restrict_mono_set volume hΩ)
    have hzero : energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
      let w : W1p0 volume Ω 2 := ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      have h := forall_energyFormH1_restrictL_eq_setIntegral hΩ hcoeff
        (f := (0 : E₂ → ℝ)) (fun ψ ↦ by
          simpa using hv ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩) MemLp.zero w
      simpa [w] using h
    have hφ : W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) =ᵐ[volume.restrict Ω]
        ∇ (φ : E₂ → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae 2 φ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E₂)) (f := fun z ↦
      inner ℝ (F z) (∇ (φ : E₂ → ℝ) z)) (fun z hz ↦ by
        rw [gradient_of_notMem_tsupport (fun h ↦ hz (φ.tsupport_subset h)), inner_zero_right]),
      ← hzero, energyFormH1_zero_zero_eq_setIntegral]
    apply integral_congr_ae
    filter_upwards [hg, hφ] with z hgz hφz
    rw [hgz, hφz, inner_principalFlux]

private theorem heightBarrier_slope_le_of_le {R k ρ : ℝ} (hρ : 0 < ρ) {V : E₂ → ℝ}
    (hV : DifferentiableAt ℝ V 0) (hV0 : V 0 = 0)
    (hle : ∀ x ∈ euclideanHalfDisc ρ, heightBarrier R k x ≤ V x) :
    heightBarrierSlope R k 0 ≤ fderiv ℝ V 0 heightNormal := by
  have hB := (hasFDerivAt_heightBarrier R k 0).hasLineDerivAt heightNormal
  have hD := hV.hasFDerivAt.hasLineDerivAt heightNormal
  have h₀ : heightBarrier R k (0 : E₂) = 0 := by simp [heightBarrier]
  have hbe : (heightBarrierSlope R k 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) heightNormal =
      heightBarrierSlope R k 0 := by simp [heightNormal_apply]
  rw [hbe] at hB
  apply le_of_tendsto_of_tendsto hB.tendsto_slope_zero_right hD.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
  have hx : t • heightNormal ∈ euclideanHalfDisc ρ := by
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · simpa [norm_smul, norm_heightNormal, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
    · simpa [PiLp.smul_apply, heightNormal_apply] using ht.1
  simp only [zero_add, h₀, hV0, sub_zero, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hle _ hx) (inv_nonneg.2 ht.1.le)

/-- A smooth uniformly elliptic principal coefficient field admits a local harmonic height at
an open flat boundary. The height extends smoothly across the seam, vanishes on the seam, and
has strictly positive inward normal derivative at the centre. -/
theorem exists_smooth_harmonicHeight {R lam Lam : ℝ} (hR : 0 < R)
    {a : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) (ball 0 (2 * R)))
    (hEll : UniformlyEllipticOn (euclideanHalfDisc R : Set E₂) a lam Lam) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∃ V : E₂ → ℝ, ContDiffOn ℝ ∞ V (ball 0 ρ) ∧
      (∀ x ∈ euclideanHalfDisc ρ, LinearMap.trace ℝ E₂
        (fderiv ℝ (fun z ↦ principalFlux (a z) (∇ V z)) x).toLinearMap = 0) ∧
      (∀ x ∈ ball 0 ρ, x 1 = 0 → V x = 0) ∧
      0 < fderiv ℝ V 0 (EuclideanSpace.single 1 1) := by
  obtain ⟨v, g, hw, hg, hg', hv⟩ :=
    exists_weak_harmonicHeight (harmonicHeight_coeff_measurable hR ha) hEll
  obtain ⟨f, hf, hwf⟩ := exists_smooth_harmonicHeight_correction hR ha hEll hw hg' hv
  obtain ⟨ρ, hρ, hρR, F, hF, hFf⟩ := exists_ambient_harmonicHeight_extension (by linarith) hf
  have hρR' : ρ < R := hρR.trans (by linarith)
  let Ω := euclideanHalfDisc ρ
  let V := fun x : E₂ ↦ F x + x 1
  have hV : ContDiffOn ℝ ∞ V (ball 0 ρ) :=
    hF.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hvV : W1p.value v =ᵐ[volume.restrict Ω] V := by
    have hr := euclideanHalfDisc_mono hρR.le
    have hr' := euclideanHalfDisc_mono hρR'.le
    have hval := ae_restrict_of_ae_restrict_of_subset hr' (W1p.value_sub_ae v g)
    have hg' := ae_restrict_of_ae_restrict_of_subset hr' hg
    have hfw := ae_restrict_of_ae_restrict_of_subset hr hwf
    filter_upwards [hval, hg', hfw, ae_restrict_mem Ω.isOpen.measurableSet] with x h₁ h₂ h₃ hx
    have hx' := mem_euclideanHalfDisc.1 hx
    have he := hFf ⟨hx'.1, hx'.2.le⟩
    dsimp only [V]
    rw [Pi.sub_apply, h₂] at h₁
    linarith
  have hseam (x : E₂) (hx : x ∈ ball 0 ρ) (h0 : x 1 = 0) : V x = 0 := by
    have h := harmonicHeight_correction_eq_zero_on_flat (by linarith) (by linarith)
      hw hf.continuousOn hwf (ball_subset_ball hρR.le hx) h0
    simp only [V, hFf ⟨hx, h0.ge⟩, h, h0, zero_add]
  obtain ⟨k, hk, hbar⟩ := heightBarrier_le_weakHarmonicHeight hR ha hEll hw hg hv
  have hle : ∀ x ∈ Ω, heightBarrier R k x ≤ V x :=
    ContinuousOn.le_of_ae_le (μ := volume) Ω.isOpen
      (contDiff_heightBarrier R k).continuous.continuousOn
      (hV.continuousOn.mono fun _ hx ↦ (mem_euclideanHalfDisc.1 hx).1)
      (by
        have hbar' : heightBarrier R k ≤ᵐ[volume.restrict Ω] W1p.value v :=
          ae_restrict_of_ae_restrict_of_subset (euclideanHalfDisc_mono hρR'.le) hbar
        filter_upwards [hbar', hvV] with x hx he
        exact he ▸ hx)
  have h0 : (0 : E₂) ∈ ball 0 ρ := mem_ball_self hρ
  have hV' : DifferentiableAt ℝ V 0 :=
    (hV.differentiableOn (by simp) 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
  exact ⟨ρ, hρ, hρR', V, hV, harmonicHeight_divergence_eq_zero hR hρR'.le ha hv hV hvV, hseam,
    (heightBarrierSlope_pos hR hk 0).trans_le (heightBarrier_slope_le_of_le hρ hV'
      (hseam 0 h0 (by simp)) hle)⟩

end TauCeti.PDE
