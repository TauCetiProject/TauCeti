/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart.Basic
import TauCeti.Topology.VectorBundle.FiberNorm
import TauCeti.Topology.VectorBundle.FiniteDimensional

/-!
# Rigidity of real Cauchy–Riemann operators with injective incidence operator

Let `D` be a real Cauchy–Riemann operator on a complex vector bundle `V` over a compact Riemann
surface `M`, let `x i` be finitely many points of `M`, and let `1 < p < ∞` be an exponent for which
the `W^{1,p}` sections of `V` have continuous representatives, so that they have values at points.
If the incidence operator `s ↦ (D s, (s (x i))ᵢ)` on these sections is injective, then `D` is
bounded below on the sections which vanish at the `x i`, because the incidence operator is Fredholm,
so it has closed range. Consequently a section which vanishes at the points and almost solves the
equation, in the sense that `‖D s‖ ≤ ε (‖s‖ + ‖ds‖)` pointwise in the charts of a finite atlas for a
small `ε`, must be zero: the right-hand side has `Lᵖ` norm at most a constant times `ε ‖s‖_{1,p}`.

This is the linear step in the proof that a solution of a nonlinear Cauchy–Riemann equation with
injective constrained linearization is isolated: the difference with a nearby solution solves the
linearized equation up to such an error.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.exists_pos_forall_eq_zero_of_norm_coord_le`: sections which
  vanish at the points and almost solve the equation are zero.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.4 and Appendix C.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Function TopologicalSpace
open scoped Manifold ENNReal NNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannRigidity : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On sections vanishing at the points, an injective incidence operator bounds the norm. -/
private theorem exists_norm_le_norm_sobolevL_of_injective (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} (h : Injective (sobolevLIncidence A hD hDs hc x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : SobolevSection A volume p 1,
      (∀ i, SobolevSection.toSection w (x i) = 0) → ‖w‖ ≤ C * ‖hD.sobolevL A hDs volume p w‖ := by
  have := Fintype.ofFinite ι
  -- Norm the fibres at the points compatibly with their topology.
  let _ (i : ι) : NormedAddCommGroup (V (x i)) := fiberNormedAddCommGroup F (x i)
  let _ (i : ι) : NormedSpace ℝ (V (x i)) := fiberNormedSpace F (x i)
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have : CompleteSpace (Π i, V (x i)) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨K, hK⟩ := (sobolevLIncidence A hD hDs hc x).antilipschitz_of_injective_of_isClosed_range h
    (isFredholm_sobolevLIncidence A hD hDs hp hp_top hc x).isClosed_range
  refine ⟨K, NNReal.coe_nonneg K, fun w hw ↦ ?_⟩
  have hw0 : sobolevLIncidence A hD hDs hc x w = (hD.sobolevL A hDs volume p w, 0) := by
    rw [sobolevLIncidence_apply]
    exact Prod.ext rfl (funext hw)
  have h1 := hK.le_mul_dist w 0
  rw [map_zero, dist_zero_right, dist_zero_right, hw0, Prod.norm_mk, norm_zero,
    max_eq_left (norm_nonneg _)] at h1
  exact h1

/-- If, in every chart, `D s` is bounded pointwise by `ε` times the one-jet of the `C¹` section `s`,
then the `Lᵖ` norm of `D s` is at most a constant times `ε` times the `W^{1,p}` norm of `s`, with a
constant which depends only on the atlas and on `p`. -/
private theorem exists_norm_sobolevL_ofContMDiffSection_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, 0 ≤ ε →
      ∀ σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯,
      (∀ i, ∀ y ∈ A.image i, ‖A.tangentHom.coord i (D σ) y‖ ≤
        ε * (‖A.coord i σ y‖ + ‖fderiv ℝ (A.coord i σ) y‖)) →
      ‖hD.sobolevL A hDs volume p (SobolevSection.ofContMDiffSection A volume p 1 σ)‖ ≤
        ε * c * ‖SobolevSection.ofContMDiffSection A volume p 1 σ‖ := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  -- Compare the Sobolev norms with the `W^{k,p}` norms of the chart readings.
  obtain ⟨c₁, hc₁⟩ := A.sectionChartData.exists_eLpNormWkp_le_of_chartValueL_ae_eq (p := p) 1
  obtain ⟨c₀, hc₀⟩ :=
    A.tangentHom.sectionChartData.exists_ofReal_norm_le_eLpNormWkp_of_chartValueL_ae_eq (p := p) 0
  refine ⟨c₀ * c₁, by positivity, fun ε hε σ hbd ↦ ?_⟩
  set w := SobolevSection.ofContMDiffSection A volume p 1 σ
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 (fun y ↦ TotalSpace.mk' F y (σ y)) := by
    simpa using σ.contMDiff
  have hKc : 0 ≤ ε * (c₀ * c₁) * ‖w‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hKc).2 fun (i : Fin A.n) ↦ ?_
  have hu := A.contDiffOn_coord_image hs i
  have hv := (A.contDiffOn_coord_tangentHom hD hDs (k := 0) zero_le i
    (by simpa using hs)).continuousOn
  have h₀ := hc₀ (w := (hD.sobolevL A hDs volume p w :
    SobolevSection A.tangentHom volume p 0))
    (by rwa [Nat.cast_zero, contDiffOn_zero, FiniteBundleAtlas.sectionChartData_image_tangentHom])
    ((FiniteBundleAtlas.ae_image_tangentHom_iff A volume i).2
      (chartValueL_sobolevL_ofContMDiffSection_ae A hD hDs volume p σ i))
  have h₁ := hc₁ (w := (w : A.sectionChartData.SobolevData volume p 1)) (i := i)
    (hu.of_le Nat.cast_one.le)
    (SobolevSection.chartValueL_ofContMDiffSection_ae A volume p 1 σ i)
  have hwi : ‖(w : A.sectionChartData.SobolevData volume p 1) i‖ ≤ ‖w‖ :=
    norm_le_pi_norm (w : A.sectionChartData.SobolevData volume p 1) i
  rw [eLpNormWkp_zero, FiniteBundleAtlas.sectionChartData_image_tangentHom] at h₀
  refine (ENNReal.ofReal_le_ofReal_iff hKc).1 ?_
  calc _ ≤ c₀ * (ENNReal.ofReal ε * (c₁ * ENNReal.ofReal ‖w‖)) := by
        refine h₀.trans ?_
        gcongr
        refine (eLpNorm_le_ofReal_mul_eLpNormWkp_one_of_norm_le Fact.out hu
          (hv.aestronglyMeasurable (A.image i).isOpen.measurableSet) hε (hbd i)).trans ?_
        gcongr
        exact h₁.trans (by gcongr)
    _ = ENNReal.ofReal (ε * (c₀ * c₁) * ‖w‖) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hε,
          ENNReal.ofReal_mul (NNReal.coe_nonneg c₀), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]
        ring

/-- **Rigidity of real Cauchy–Riemann operators with injective incidence operator.** Let `D` be a
real Cauchy–Riemann operator on a complex vector bundle over a compact Riemann surface, and let
`x i` be finitely many points. Let `1 < p < ∞` be such that the `W^{1,p}` sections have continuous
representatives, and suppose that no nonzero `W^{1,p}` section which vanishes at the `x i` is in the
kernel of `D`. Then there is `ε > 0` such that a `C¹` section `s` which vanishes at the points `x i`
is zero as soon as `‖D s‖ ≤ ε (‖s‖ + ‖ds‖)` holds pointwise in the charts of a finite bundle atlas.
-/
theorem exists_pos_forall_eq_zero_of_norm_coord_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} (h : Injective (sobolevLIncidence A hD hDs hc x)) :
    ∃ ε > 0, ∀ s : Π y, V y,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 (fun y ↦ TotalSpace.mk' F y (s y)) →
      (∀ i, s (x i) = 0) →
      (∀ i, ∀ y ∈ A.image i, ‖A.tangentHom.coord i (D s) y‖ ≤
        ε * (‖A.coord i s y‖ + ‖fderiv ℝ (A.coord i s) y‖)) → s = 0 := by
  obtain ⟨C, hC, hCw⟩ := exists_norm_le_norm_sobolevL_of_injective A hD hDs hp hp_top hc h
  obtain ⟨c, hc₀, hcσ⟩ := exists_norm_sobolevL_ofContMDiffSection_le A hD hDs (p := p)
  set K : ℝ := C * c + 1
  have hK : 0 < K := by positivity
  refine ⟨K⁻¹, inv_pos.2 hK, fun s hs hx hbd ↦ ?_⟩
  let σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯ := ⟨s, by simpa using hs⟩
  set w := SobolevSection.ofContMDiffSection A volume p 1 σ
  have hw : ‖w‖ ≤ C * ‖hD.sobolevL A hDs volume p w‖ := hCw w fun i ↦ by
    rw [SobolevSection.toSection_ofContMDiffSection]
    exact hx i
  have hw' : w = 0 := by
    have h1 : ‖w‖ ≤ C * c / K * ‖w‖ := by
      refine hw.trans ((mul_le_mul_of_nonneg_left
        (hcσ K⁻¹ (inv_nonneg.2 hK.le) σ hbd) hC).trans_eq ?_)
      ring
    have h2 : C * c / K < 1 := (div_lt_one hK).2 (lt_add_one _)
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg w])
  have h0 : σ = 0 :=
    SobolevSection.ofContMDiffSection_injective A volume p 1 (hw'.trans (map_zero _).symm)
  exact congrArg (⇑) h0

end IsRealCauchyRiemannOperator

end TauCeti
