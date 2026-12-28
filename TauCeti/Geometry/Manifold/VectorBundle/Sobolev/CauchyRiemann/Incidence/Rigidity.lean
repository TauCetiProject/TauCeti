/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence

/-!
# Rigidity of real Cauchy–Riemann operators with injective incidence operator

Let `D` be a real Cauchy–Riemann operator on a complex vector bundle `V` over a compact Riemann
surface `M`, and let `x i` be finitely many points of `M`. If the incidence operator
`s ↦ (D s, (s (x i))ᵢ)` on the `W^{1,p}` sections of `V` is injective, then `D` is bounded below on
the sections which vanish at the `x i`, because the incidence operator is Fredholm, so it has closed
range. Consequently a section which vanishes at the points and almost
solves the equation, in the sense that `‖D s‖ ≤ ε (‖s‖ + ‖ds‖)` pointwise in the charts of a finite
atlas for a small `ε`, must be zero: the right-hand side has `Lᵖ` norm at most a constant times
`ε ‖s‖_{1,p}`.

This is the linear step in the proof that a regular solution of a nonlinear Cauchy–Riemann equation
is isolated: the difference with a nearby solution solves the linearized equation up to such an
error.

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
  -- Read the values at the points in the preferred trivializations.
  let e (i : ι) : V (x i) ≃L[ℝ] F :=
    (trivializationAt F V (x i)).continuousLinearEquivAt ℝ (x i)
      (FiberBundle.mem_baseSet_trivializationAt' (x i))
  let L : SobolevSection A volume p 1 →L[ℝ] (ι → F) :=
    ContinuousLinearMap.pi fun i ↦ (e i : V (x i) →L[ℝ] F).comp (SobolevSection.evalL hc (x i))
  have hL (w : SobolevSection A volume p 1) (i : ι) :
      L w i = e i (SobolevSection.toSection w (x i)) := by simp [L]
  set T := (hD.sobolevL A hDs volume p).prod L
  have hT : T.IsFredholm :=
    ContinuousLinearMap.isFredholm_prod_iff.2 (isFredholm_sobolevL A hD hDs hp hp_top)
  have hinj : Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun w hw ↦ ?_
    refine (injective_iff_map_eq_zero _).1 h w
      ((mem_ker_sobolevLIncidence_iff A hD hDs hc x).2 ⟨congrArg Prod.fst hw, fun i ↦ ?_⟩)
    have := congrFun (congrArg Prod.snd hw) i
    exact (e i).map_eq_zero_iff.1 ((hL w i).symm.trans this)
  obtain ⟨K, hK⟩ := T.antilipschitz_of_injective_of_isClosed_range hinj hT.isClosed_range
  refine ⟨K, NNReal.coe_nonneg K, fun w hw ↦ ?_⟩
  have hLw : L w = 0 := funext fun i ↦ by rw [hL, hw i, map_zero]; rfl
  have hTw : ‖T w‖ = ‖hD.sobolevL A hDs volume p w‖ := by
    simp [T, Prod.norm_def, hLw]
  simpa [hTw] using hK.le_mul_dist w 0

include hD hDs in
/-- The reading of `D s` in a chart is continuous, for a `C¹` section `s`. -/
private theorem continuousOn_coord_tangentHom {s : Π y, V y}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 (fun y ↦ TotalSpace.mk' F y (s y)))
    (i : Fin A.n) : ContinuousOn (A.tangentHom.coord i (D s)) (A.image i) := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  have hu := A.contDiffOn_coord_image hs i
  refine ContinuousOn.congr
    ((ContinuousLinearMap.complexAntilinearPartL.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen (A.image i).isOpen le_rfl)).add
    ((A.contDiffOn_chartZeroOrder_image hD hDs i).continuousOn.clm_apply hu.continuousOn))
    fun z hz ↦ ?_
  exact A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
    ((hs _).mdifferentiableAt one_ne_zero)

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
/-- A pointwise bound by `ε` times the one-jet of a `C¹` function integrates to a bound of the `Lᵖ`
norm by `ε` times the `W^{1,p}` norm. -/
private theorem eLpNorm_le_eLpNormWkp_one {G : Type*} [NormedAddCommGroup G]
    {U : Opens ℂ} {u : ℂ → F} (hu : ContDiffOn ℝ 1 u U) {v : ℂ → G} (hv : ContinuousOn v U)
    {ε : ℝ} (hε : 0 ≤ ε) (hbd : ∀ y ∈ U, ‖v y‖ ≤ ε * (‖u y‖ + ‖fderiv ℝ u y‖)) :
    eLpNorm v p (volume.restrict U) ≤ ENNReal.ofReal ε * eLpNormWkp p U 1 u := by
  have hU := U.isOpen.measurableSet
  have hm₀ : AEStronglyMeasurable u (volume.restrict U) := hu.continuousOn.aestronglyMeasurable hU
  have hm₁ : AEStronglyMeasurable (fderiv ℝ u) (volume.restrict U) :=
    (hu.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).aestronglyMeasurable hU
  rw [← zero_add 1, eLpNormWkp_succ_eq_of_hasWeakFDerivOn hu.hasWeakFDerivOn_fderiv,
    eLpNormWkp_zero, ← eLpNorm_norm _ hm₀, ← eLpNorm_norm _ hm₁]
  refine (eLpNorm_mono_ae_real (g := ε • ((fun y ↦ ‖u y‖) + fun y ↦ ‖fderiv ℝ u y‖))
    (hv.aestronglyMeasurable hU) (ae_restrict_of_forall_mem hU hbd)).trans
    ((eLpNorm_const_smul_le).trans ?_)
  rw [Real.eNorm_of_nonneg hε]
  gcongr
  exact eLpNorm_add_le Fact.out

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
  have hv := continuousOn_coord_tangentHom A hD hDs hs i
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
        refine (eLpNorm_le_eLpNormWkp_one hu hv hε (hbd i)).trans ?_
        gcongr
        exact h₁.trans (by gcongr)
    _ = ENNReal.ofReal (ε * (c₀ * c₁) * ‖w‖) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hε,
          ENNReal.ofReal_mul (NNReal.coe_nonneg c₀), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]
        ring

/-- **Rigidity of real Cauchy–Riemann operators with injective incidence operator.** Let `D` be a
real Cauchy–Riemann operator on a complex vector bundle over a compact Riemann surface, and let
`x i` be finitely many points such that no nonzero `W^{1,p}` section which vanishes at the `x i` is
in the kernel of `D`. Then there is `ε > 0` such that a `C¹` section `s` which vanishes at the
points `x i` is zero as soon as `‖D s‖ ≤ ε (‖s‖ + ‖ds‖)` holds pointwise in the charts of a finite
bundle atlas. -/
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
      field_simp
      rfl
    have h2 : C * c / K < 1 := (div_lt_one hK).2 (lt_add_one _)
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg w])
  have h0 : σ = 0 :=
    SobolevSection.ofContMDiffSection_injective A volume p 1 (hw'.trans (map_zero _).symm)
  exact congrArg (⇑) h0

end IsRealCauchyRiemannOperator

end TauCeti
