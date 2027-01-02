/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Sobolev.Conformal.TestSection
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Frame
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FiberChart.ZeroSection
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Apply

/-!
# The linearized Floer operator along a map near the centre of a chart

Let `Φ` be a chart with uniform coefficients along a map `u : U → M`
(`TauCeti.SmoothTwoForm.IsFloerChart`), and let `v z = Φ z (ξ z)` be a solution of the Floer
equation with values in the chart. There are two linear operators which describe the solutions near
`v`. One is the linearization at `ξ` of the Floer equation in the chart,
`k ↦ k_s + A(z, ξ) k_t + (∂_y A(z, ξ) k) ξ_t + ∂_y G(z, ξ) k`. The transversality theorems for the
equation in a fixed chart are statements about it. The other is the covariant linearization of the
Floer operator along `v`, read in a chart `Ψ` along `v` itself. The Fredholm index, and the
nondegeneracy of `v` (`TauCeti.SmoothTwoForm.HasBijectiveFloerLinearization`), are defined with it.

On smooth sections with compact support the two operators are conjugate by the change of frame
`g z = (d_0 Ψ z)⁻¹ ∘ d_{ξ z} Φ z`, which is bounded with bounded inverse, uniformly in `z`. The
derivatives of `g` involve those of `ξ`, which are only known to be in `Lᵖ`, so that `g` need not
act on `W^{1,p}`. This file shows nevertheless that the second operator is onto if the first is
onto and the second has closed range (`surjective_jetOperator_of_forall_exists`).

**Proof.** Given `φ ∈ Lᵖ`, solve the first equation for the right side `g⁻¹ φ`, by `k ∈ W^{1,p}_0`.
Then `φ` is the value at `k` of the first operator followed by `g`. On test sections `k` the values
of the latter lie in the range of the second operator, since `g k` is again a test section, and
hence they do so for all `k` (`TauCeti.ConformalSobolev.mem_of_forall_testSection`).

## Main results

* `TauCeti.SmoothTwoForm.IsFloerChart.surjective_jetOperator_of_forall_exists`: surjectivity of the
  linearized Floer operator along `v`, from that of the linearization at `ξ` of the equation in a
  chart along `u`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1, on the linearized operator, and the proof of
  Theorem 3.1.6, on the universal moduli space.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function MeasureTheory Metric Set
  TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Manifold
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M} {U : Set (ℝ × ℝ)}
  {ρ : ℝ × ℝ → ℝ} {K₀ K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u v : ℝ × ℝ → M}
  {Φ Ψ : ℝ × ℝ → F → M} {r r' : ℝ} {ξ : ℝ × ℝ → F} {g : ℝ × ℝ → F ≃L[ℝ] F}

omit [FiniteDimensional ℂ F] in
/-- The change of frame from a chart along `u`, at the points of a map `v = Φ(·, ξ)`, to a chart
along `v` is bounded with bounded inverse, uniformly over `U`. -/
private theorem exists_frameChange [T2Space M] [SigmaCompactSpace M]
    (hΦ : IsFloerChart σ U ρ K₀ J u Φ r) (hΨ : IsFloerChart σ U ρ K J v Ψ r')
    (hξ : ∀ z ∈ U, ξ z ∈ ball 0 r ∧ Φ z (ξ z) = v z) :
    ∃ g : ℝ × ℝ → F ≃L[ℝ] F,
      (∀ z ∈ U, ∀ k, (⟨Φ z (ξ z), fiberChartFrame I Φ z (ξ z) k⟩ : TangentBundle I M) =
        ⟨Ψ z 0, fiberChartFrame I Ψ z 0 (g z k)⟩) ∧
      ∃ C ≥ 0, ∀ z ∈ U, ‖(g z : F →L[ℝ] F)‖ ≤ C ∧ ‖((g z).symm : F →L[ℝ] F)‖ ≤ C := by
  obtain ⟨m⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := (⊤ : ℕ∞)) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨m.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  obtain ⟨a, ha, b, hb, hab⟩ := hΦ.exists_pos_forall_norm_fiberChartFrame_bounds
  obtain ⟨a', ha', b', _, hab'⟩ := hΨ.exists_pos_forall_norm_fiberChartFrame_bounds
  have h0 : (0 : F) ∈ ball 0 r' := mem_ball_self hΨ.pos
  have hex (z : ℝ × ℝ) (hz : z ∈ U) :=
    (hΦ.isInvertible z hz _ (hξ z hz).1).exists_equiv_forall_mk_eq (F := E)
      (hΨ.isInvertible z hz 0 h0) ((hξ z hz).2.trans (hΨ.apply_zero z hz).symm)
  choose! g hg using hex
  have hn (z) (hz : z ∈ U) (k : F) :
      ‖fiberChartFrame I Φ z (ξ z) k‖ = ‖fiberChartFrame I Ψ z 0 (g z k)‖ :=
    congrArg (fun w : TangentBundle I M ↦ ‖w.snd‖) (hg z hz k)
  refine ⟨g, hg, max (b / a') (b' / a), by positivity, fun z hz ↦ ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg k))
    rw [div_mul_eq_mul_div, le_div_iff₀ ha', mul_comm _ a']
    exact ((hab' z hz 0 h0 _).1.trans_eq (hn z hz k).symm).trans (hab z hz _ (hξ z hz).1 k).2
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg k))
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ a]
    refine ((hab z hz _ (hξ z hz).1 _).1.trans_eq (hn z hz _)).trans ?_
    simpa using (hab' z hz 0 h0 k).2

section Regular

variable (hU : IsOpen U) (hΦ : IsFloerChart σ U ρ K₀ J u Φ r) (hΨ : IsFloerChart σ U ρ K J v Ψ r')
  (hξ : ∀ z ∈ U, ξ z ∈ ball 0 r) (hξd : ContDiffOn ℝ 2 ξ U)
  (hg : ∀ z ∈ U, ∀ k, (⟨Φ z (ξ z), fiberChartFrame I Φ z (ξ z) k⟩ : TangentBundle I M) =
    ⟨Ψ z 0, fiberChartFrame I Ψ z 0 (g z k)⟩)

include hU hΦ hΨ hξ hξd hg

/-- The change of frame maps `C²` maps into the model fibre to `C²` maps. -/
private theorem contDiffAt_frameChange_apply {κ : ℝ × ℝ → F} {z : ℝ × ℝ} (hz : z ∈ U)
    (hκ : ContDiffAt ℝ 2 κ z) : ContDiffAt ℝ 2 (fun w ↦ g w (κ w)) z := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have h0 : (0 : F) ∈ ball 0 r' := mem_ball_self hΨ.pos
  have hΦ₃ (w) (hw : w ∈ U) : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I 3 (uncurry Φ) (w, ξ w) :=
    (hΦ.contMDiffOn.contMDiffAt ((hU.prod isOpen_ball).mem_nhds ⟨hw, hξ w hw⟩)).of_le (by simp)
  have hΨ₃ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I 3 (uncurry Ψ) (z, 0) :=
    (hΨ.contMDiffOn.contMDiffAt ((hU.prod isOpen_ball).mem_nhds ⟨hz, h0⟩)).of_le (by simp)
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun w ↦ (⟨Ψ w 0, fiberChartFrame I Ψ w 0 (g w (κ w))⟩ : TangentBundle I M)) z := by
    refine (ContMDiffAt.mfderiv_apply_modelSpace (n := 2) (b := fun w ↦ (w, ξ w))
      (s := fun w ↦ ((0 : ℝ × ℝ), κ w)) (hΦ₃ z hz)
      (contDiffAt_id.prodMk (hξd.contDiffAt (hU.mem_nhds hz))) (contDiffAt_const.prodMk hκ)
      (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [← hg w hw, fiberChartFrame_apply ((hΦ₃ w hw).mdifferentiableAt (by simp))]
    rfl
  have h := ContMDiffAt.inverse_frame_apply (Φ := fun w ↦ fiberChartFrame I Ψ w 0)
    (b := fun w ↦ Ψ w 0) hs (fun k ↦ (contMDiffAt_fiberChartFrame_apply (m := 2) hΨ₃
      (by norm_num) k).comp z (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt)
    (hΨ.isInvertible z hz 0 h0)
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hz] with w hw
  obtain ⟨b, hb⟩ := hΨ.isInvertible w hw 0 h0
  simp [← hb]

/-- The change of frame maps test sections to test sections. -/
private theorem frameChange_mem_testSection {κ : ℝ × ℝ → F} (hκ : κ ∈ testSection F U) :
    (fun w ↦ g w (κ w)) ∈ testSection F U := by
  obtain ⟨hκd, hκc, hκU⟩ := mem_testSection_iff.1 hκ
  have hs : tsupport (fun w ↦ g w (κ w)) ⊆ tsupport κ :=
    closure_mono fun w hw h ↦ hw (by simp [show κ w = 0 from h])
  refine mem_testSection_iff.2 ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    hκc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hκU⟩
  by_cases hz : z ∈ tsupport κ
  · exact contDiffAt_frameChange_apply hU hΦ hΨ hξ hξd hg (hκU hz) hκd.contDiffAt
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hs h))

/-- The change of frame is continuous as a family of linear maps. -/
private theorem continuousOn_frameChange : ContinuousOn (fun z ↦ (g z : F →L[ℝ] F)) U := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  exact continuousOn_clm_apply.2 fun k z hz ↦ (contDiffAt_frameChange_apply hU hΦ hΨ hξ hξd hg hz
    (contDiffAt_const (c := k))).continuousAt.continuousWithinAt

/-- **The change of frame conjugates the two linearized operators.** On a `C²` map `κ` into the
model fibre, the covariant linearization along `v` in the chart `Ψ`, applied to `g κ`, is `g`
applied to the linearization at `ξ` of the Floer equation in the chart `Φ`. -/
private theorem floerFrameConformalJetCoeff_frameChange_apply (hρ : IsWeight U ρ)
    (hF : ∀ z ∈ U, σ.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun w ↦ Φ w (ξ w)) z = 0)
    (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ U, ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
    {κ : ℝ × ℝ → F} {z : ℝ × ℝ} (hz : z ∈ U) (hκ : ContDiffAt ℝ 2 κ z) :
    σ.floerFrameConformalJetCoeff cov ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Ψ z 0)
        (fun z ↦ fiberChartFrame I Ψ z 0) z (orthonormalJet ρ (fun w ↦ g w (κ w)) z) =
      g z (firstOrderJetCoeff
        (fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z (ξ z))
        ((fderiv ℝ (fiberChartStructure
            (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z) (ξ z)).flip
              (orthonormalJet ρ ξ z).2.2 +
          fderiv ℝ (fun y ↦ (√(ρ z))⁻¹ • σ.fiberChartZerothOrder
            (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y) (ξ z))
        (orthonormalJet ρ κ z)) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have h0 : (0 : F) ∈ ball 0 r' := mem_ball_self hΨ.pos
  have hΨ₂ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Ψ) (z, 0) :=
    (hΨ.contMDiffOn.contMDiffAt ((hU.prod isOpen_ball).mem_nhds ⟨hz, h0⟩)).of_le (by simp)
  have h₁ := σ.apply_floerFrameConformalJetCoeff_jet cov (hρ.pos z hz)
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (Ks := fun z y ↦ K (equivRealProdCLM.symm z) y 1)
    (Kt := fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I)
    (Φ := fun z ↦ fiberChartFrame I Ψ z 0) (hΨ.isInvertible z hz 0 h0)
    (fun k ↦ ((contMDiffAt_fiberChartFrame_apply (m := 1) hΨ₂ (by norm_num) k).comp z
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt).mdifferentiableAt one_ne_zero)
    (hΨ.apply_I_smul z hz)
    ((contDiffAt_frameChange_apply hU hΦ hΨ hξ hξd hg hz hκ).differentiableAt two_ne_zero)
  have h₂ := σ.floerLinearization_fiberChart
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
    (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) cov htor
    ((hΦ.contMDiffOn.contMDiffAt ((hU.prod isOpen_ball).mem_nhds ⟨hz, hξ z hz⟩)).of_le (by simp))
    (eventually_of_mem (isOpen_ball.mem_nhds (hξ z hz)) (hΦ.isInvertible z hz))
    (hξd.contDiffAt (hU.mem_nhds hz)) hκ
    ((contMDiffAt_mk_apply_of_contDiffOn_almostComplexInChartAt (n := 1)
      (hJ _) hz).mdifferentiableAt one_ne_zero)
    (hσ.mdifferentiableAt_hamiltonianVectorField_perturbation (hK z hz _ 1))
    (hσ.mdifferentiableAt_hamiltonianVectorField_perturbation (hK z hz _ Complex.I)) (hF z hz)
  have h₃ := σ.totalSpaceMk_floerLinearization_congr cov
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
    (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I)
    (eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ hg w hw (κ w))
  rw [h₂, ← h₁, hg z hz] at h₃
  have h₄ := (hΨ.isInvertible z hz 0 h0).injective (TotalSpace.mk_injective (F := E) _ h₃)
  have hs := hρ.pos z hz
  have hG : fderiv ℝ (fun y ↦ (√(ρ z))⁻¹ • σ.fiberChartZerothOrder
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y) (ξ z) =
      (√(ρ z))⁻¹ • fderiv ℝ (σ.fiberChartZerothOrder
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z) (ξ z) :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (√(ρ z))⁻¹) (ξ z)
  rw [orthonormalJet_eq_inv_sqrt_smul_jet hs, map_smul, ← h₄, ← map_smul, firstOrderJetCoeff_apply]
  congr 1
  rw [hG]
  simp only [orthonormalJet_apply, add_apply, smul_apply,
    ContinuousLinearMap.flip_apply, map_smul, smul_add, add_assoc]

end Regular

omit [FiniteDimensional ℂ F] in
/-- The coefficient of the linearization of a quasilinear equation at `ξ` is the sum of a bounded
function and a multiple of the derivative `b` of `ξ`, which acts on the value of the jet only. -/
private theorem norm_comp_firstOrderJetCoeff_flip_add_apply_le {g A S : F →L[ℝ] F}
    {T : F →L[ℝ] F →L[ℝ] F} {b : F} {Cg CA L C : ℝ} (hg : ‖g‖ ≤ Cg) (hA : ‖A‖ ≤ CA) (hT : ‖T‖ ≤ L)
    (hS : ‖S‖ ≤ C) (j : F × F × F) :
    ‖g.comp (firstOrderJetCoeff A (T.flip b + S)) j‖ ≤
      Cg * (1 + CA + C) * ‖j‖ + Cg * L * ‖b‖ * ‖j.1‖ := by
  have h₁ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have h₂ : ‖j.2.1‖ ≤ ‖j‖ := (norm_fst_le j.2).trans (norm_snd_le j)
  have h₃ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  have hTj : ‖T j.1 b‖ ≤ L * ‖j.1‖ * ‖b‖ :=
    (T.le_opNorm₂ _ _).trans (by gcongr)
  rw [ContinuousLinearMap.comp_apply, firstOrderJetCoeff_apply, add_apply,
    ContinuousLinearMap.flip_apply]
  calc _ ≤ Cg * (‖j‖ + CA * ‖j‖ + (L * ‖j.1‖ * ‖b‖ + C * ‖j‖)) :=
        g.le_of_opNorm_le_of_le hg <| norm_add_le_of_le
          (norm_add_le_of_le h₂ (A.le_of_opNorm_le_of_le hA h₃))
          (norm_add_le_of_le hTj (S.le_of_opNorm_le_of_le hS h₁))
    _ = _ := by ring

omit [FiniteDimensional ℂ F] in
/-- If a continuous family `g` of linear automorphisms has uniformly bounded inverses over `U`, then
`z ↦ (g z)⁻¹ (φ z)` is in `Lᵖ` for every `φ` in `Lᵖ`. -/
private theorem memLp_symm_apply (hU : IsOpen U) {p : ℝ≥0∞} {C : ℝ}
    (hg : ContinuousOn (fun z ↦ (g z : F →L[ℝ] F)) U)
    (hgC : ∀ z ∈ U, ‖((g z).symm : F →L[ℝ] F)‖ ≤ C) {φ : ℝ × ℝ → F}
    (hφ : MemLp φ p (areaMeasure U ρ)) :
    MemLp (fun z ↦ (g z).symm (φ z)) p (areaMeasure U ρ) := by
  have hinv : ContinuousOn (fun z ↦ ((g z).symm : F →L[ℝ] F)) U := by
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
      ContinuousLinearMap.continuousOn_inverse.comp hg fun z _ ↦ ⟨g z, rfl⟩
  exact hφ.clm_apply_of_forall (A := fun z ↦ ((g z).symm : F →L[ℝ] F)) (C := C)
    (fun x ↦ ((hinv.clm_apply continuousOn_const).aestronglyMeasurable hU.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous) fun x ↦ (ae_areaMeasure_mem hU.measurableSet).mono
        fun z hz ↦ ContinuousLinearMap.le_of_opNorm_le _ (hgC z hz) x

/-- **Surjectivity of the linearized Floer operator along a map near the centre of a chart.** Let
`M` be a σ-compact Hausdorff manifold with a nondegenerate two-form `σ`, `ρ` a weight of bounded
geometry on `U`, and `2 < p < ∞`. Let `Φ` be a chart with uniform coefficients along `u`, for the
data `(K₀, J)`, and `Ψ` one along `v`, for the data `(K, J)`, where `K` is of class `C²` and `J` of
class `C¹` over `U`. Suppose that `v` is a `C²` solution of the Floer equation of `(K, J)` on `U`
with `v z = Φ z (ξ z)` for a map `ξ` into the ball of `Φ`, whose derivative along the second vector
of the orthonormal frame of the metric `ρ (ds² + dt²)` is in `Lᵖ`, and that
the fibre derivative of the zeroth-order term of this equation in `Φ`, rescaled by the weight, is
bounded along `ξ`. If the linearization at `ξ` of the equation in `Φ` is onto, as a map from
`W^{1,p}_0(U, F)` to `Lᵖ(U, F)`, then so is the covariant linearization of the Floer operator along
`v` in the frame of `Ψ`, for every torsion-free connection for which it has closed range. -/
theorem IsFloerChart.surjective_jetOperator_of_forall_exists [T2Space M] [SigmaCompactSpace M]
    (hΦ : IsFloerChart σ U ρ K₀ J u Φ r) (hΨ : IsFloerChart σ U ρ K J v Ψ r')
    (hρ : HasBoundedGeometry U ρ) (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ U, ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 v U)
    (hvF : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hξ : ∀ z ∈ U, ξ z ∈ ball 0 r ∧ Φ z (ξ z) = v z)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hξp : MemLp (fun z ↦ (orthonormalJet ρ ξ z).2.2) p (areaMeasure U ρ)) {C : ℝ}
    (hGC : ∀ z ∈ U, ‖fderiv ℝ (fun y ↦ (√(ρ z))⁻¹ • σ.fiberChartZerothOrder
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y) (ξ z)‖ ≤ C)
    (hsurj : let A := fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ
      let G := fun z y ↦ (√(ρ z))⁻¹ • σ.fiberChartZerothOrder
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z y
      ∀ φ : Lp F p (areaMeasure U ρ), ∃ k : ConformalSobolev.W1p F U ρ p,
        ∀ᵐ z ∂areaMeasure U ρ, firstOrderJetCoeff (A z (ξ z))
          ((fderiv ℝ (A z) (ξ z)).flip (orthonormalJet ρ ξ z).2.2 + fderiv ℝ (G z) (ξ z))
            ((k : Lp (F × F × F) p (areaMeasure U ρ)) z) = φ z) :
    let D := (jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov ρ
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Ψ z 0)
          fun z ↦ fiberChartFrame I Ψ z 0)).comp (ConformalSobolev.W1p F U ρ p).subtypeL
    IsClosed (range D) → Surjective D := by
  intro D hcl φ
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hρw := hρ.isWeight
  have hU := hρw.isOpen
  have hUae : ∀ᵐ z ∂areaMeasure U ρ, z ∈ U := ae_areaMeasure_mem hU.measurableSet
  have hξr (z) (hz : z ∈ U) := (hξ z hz).1
  have hξd : ContDiffOn ℝ 2 ξ U := hΦ.contDiffOn_of_apply_eq hU one_le_two (by simp) hv hξ
  have hF (z) (hz : z ∈ U) : σ.floerOperator
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z (ξ z)) z = 0 :=
    (σ.floerOperator_eq_zero_iff_of_eventuallyEq _ _ _
      (eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ (hξ w hw).2)).2
      ((σ.floerOperator_eq_zero_iff J _ _ ((hv.contMDiffAt
        (hU.mem_nhds hz)).mdifferentiableAt two_ne_zero)).2 (hvF z hz))
  obtain ⟨g, hg, Cg, -, hgC⟩ := exists_frameChange hΦ hΨ hξ
  obtain ⟨hJd, hXs, hXt, hF₀, -⟩ := hΨ.regularity hU hvF hσ hK hJ
  have hM := memLp_top_floerFrameConformalJetCoeff_fiberChart htor hρw hΨ.pos hΨ.isInvertible hJd
    hXs hXt hF₀ (hΨ.contMDiffOn.of_le (by simp)) hΨ.isUniformlyC1On_zerothOrder
  -- Solve the equation in the chart `Φ` for the right side `g⁻¹ φ`.
  have hψ := memLp_symm_apply hU (continuousOn_frameChange hU hΦ hΨ hξr hξd hg)
    (fun z hz ↦ (hgC z hz).2) (Lp.memLp φ)
  obtain ⟨k, hk⟩ := hsurj (hψ.toLp _)
  -- The coefficients of this equation, followed by `g`, are bounded up to the derivative of `ξ`.
  obtain ⟨CA, hCA⟩ := hΦ.isUniformlyC1On_structure.exists_norm_le fun z hz ↦
    hΦ.norm_fiberChartStructure_zero_le_one hz
  obtain ⟨L, hL⟩ := hΦ.isUniformlyC1On_structure.exists_norm_fderiv_le
  have hξ₂ : MemLp (fun z ↦ Cg * L * ‖(orthonormalJet ρ ξ z).2.2‖) p (areaMeasure U ρ) :=
    hξp.norm.const_mul _
  refine mem_of_forall_testSection hρ hp hpt (x := k) hξ₂ (hUae.mono fun z hz ↦
    norm_comp_firstOrderJetCoeff_flip_add_apply_le (hgC z hz).1 (hCA z hz _ (hξr z hz))
      (hL z hz _ (hξr z hz)) (hGC z hz)) hcl (fun κ ↦ ?_) ?_
  · -- On a test section `κ` its value is that of `D` at the test section `g κ`.
    have hgκ := frameChange_mem_testSection hU hΦ hΨ hξr hξd hg κ.property
    refine ⟨_, ⟨toW1p p hρw ⟨_, hgκ⟩, rfl⟩, ?_⟩
    filter_upwards [hUae, coeFn_jetOperator hM (toW1p p hρw ⟨_, hgκ⟩ : Lp (F × F × F) p _),
      coeFn_jetLp p hρw ⟨_, hgκ⟩] with z hz h₁ h₂
    refine h₁.trans ?_
    rw [coe_toW1p, h₂]
    exact floerFrameConformalJetCoeff_frameChange_apply hU hΦ hΨ hξr hξd hg hρw hF hσ hK hJ htor hz
      (mem_testSection_iff.1 κ.property).1.contDiffAt
  · filter_upwards [hk, hψ.coeFn_toLp] with z h₁ h₂
    rw [ContinuousLinearMap.comp_apply, h₁, h₂]
    exact ((g z).apply_symm_apply _).symm

end TauCeti.SmoothTwoForm
