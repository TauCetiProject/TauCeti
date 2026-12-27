/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Schrodinger.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1
public import TauCeti.LinearAlgebra.BilinearForm.NegativeIndex
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.Rellich
import TauCeti.MeasureTheory.Function.LpSection.BundleMap
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.VectorBundle.Riemannian.OpNorm

/-!
# The quadratic form of a Schrödinger operator on a vector bundle

Let `V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a closed
Riemannian manifold `M`, let `∇` be a smooth connection on `V` and let `K` be a smooth section of
`End V`. The quadratic form of the Schrödinger operator `∇*∇ + K`
(`CovariantDerivative.smoothSchrodinger`) is

`Q_K(σ, τ) = ∫ ⟪∇σ, ∇τ⟫ + ⟪K σ, τ⟫ dV`.

This file defines it on the smooth sections (`CovariantDerivative.schrodingerForm`) and on the
Sobolev space `H¹(V)`, where it is the energy form `CovariantDerivative.SobolevH1.energyForm` plus
the form `CovariantDerivative.SobolevH1.endomorphismForm K`, the continuous extension of
`∫ ⟪K σ, τ⟫ dV`. The two agree on smooth sections
(`CovariantDerivative.SobolevH1.energyForm_add_endomorphismForm_ofSmooth`), and Green's identity
says that `Q_K(σ, τ) = ∫ ⟪(∇*∇ + K) σ, τ⟫ dV` (`CovariantDerivative.schrodingerForm_eq_integral`).

When `∇` is metric and every `K x` is symmetric, the value map `H¹(V) → L²(V)` and `Q_K` are a
compact form pair (`CovariantDerivative.SobolevH1.schrodingerFormPair`): the value map is compact by
the Rellich-Kondrachov theorem, and `Q_K(w, w) + (C + 1) ‖w‖²_{L²} ≥ ‖w‖²_{H¹}` when `‖K x‖ ≤ C` for
all `x`. So the variational spectral theory of compact form pairs applies to `∇*∇ + K`.

## Main definitions

* `CovariantDerivative.schrodingerForm`: the form `Q_K` on smooth sections.
* `CovariantDerivative.SobolevH1.endomorphismForm`: the form `(w, v) ↦ ∫ ⟪K w, v⟫ dV` on `H¹(V)`.
* `CovariantDerivative.SobolevH1.schrodingerFormPair`: the compact form pair of `∇*∇ + K`.

## Main results

* `CovariantDerivative.schrodingerForm_eq_integral`: Green's identity.
* `CovariantDerivative.isSymm_schrodingerForm`: `Q_K` is symmetric when `K` is.
* `CovariantDerivative.negativeIndex_schrodingerForm_eq_zero`: the Morse index vanishes when `K` is
  positive semidefinite.
* `CovariantDerivative.SobolevH1.mem_formEigenspace_schrodingerFormPair_iff`: the variational
  eigenvectors are the weak solutions `w ∈ H¹(V)` of `(∇*∇ + K) w = μ w`.

## References

* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §2 and §5.
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (K : Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯)

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceSchrodingerForm :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-! ### The form on `H¹(V)` -/

namespace SobolevH1

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V] in
private theorem isContinuousBundleMap : IsContinuousBundleMap ℝ F F id fun x ↦ K x :=
  isContinuousBundleMap_id_of_continuous
    ((K.contMDiff.continuous.comp (FiberBundle.continuous_proj F V)).clm_bundle_apply
      (v := fun p : TotalSpace F V ↦ p.snd) continuous_id)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] in
private theorem exists_ae_norm_le [MeasurableSpace M] (μ : Measure M) :
    ∃ C, ∀ᵐ x ∂μ, ‖K x‖ ≤ C :=
  let ⟨C, _, hC⟩ := exists_forall_opNorm_le_of_continuous_bundle K.contMDiff.continuous
  ⟨C, .of_forall hC⟩

/-- The action of a smooth endomorphism field on `L²(V)`. -/
private def endomorphismL : LpSection ℝ F V 2 (riemannianVolume I M) →L[ℝ]
    LpSection ℝ F V 2 (riemannianVolume I M) :=
  LpSection.compBundleMap 2 (.id _) (fun x ↦ K x) (isContinuousBundleMap K) (exists_ae_norm_le K _)

/-- The form `(w, v) ↦ ∫ ⟪K w, v⟫ dV` of a smooth endomorphism field `K` on `H¹(V)`: the continuous
extension of its values on smooth sections
(`CovariantDerivative.SobolevH1.endomorphismForm_ofSmooth`). -/
def endomorphismForm : cov.SobolevH1 →L[ℝ] cov.SobolevH1 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (endomorphismL K ∘L toLp cov) (toLp cov)

variable {cov K}

private theorem endomorphismForm_apply (w v : cov.SobolevH1) :
    endomorphismForm cov K w v = ⟪endomorphismL K (toLp cov w), toLp cov v⟫_ℝ := by
  simp [endomorphismForm]

private theorem endomorphismL_toLp_ofSmooth (σ : Cₛ^∞⟮I; F, V⟯) :
    endomorphismL K (toLp cov (ofSmooth cov σ)) = toLp cov (ofSmooth cov (K.clmApply σ)) := by
  refine LpSection.ext _ _ ?_
  filter_upwards [LpSection.coeFn_compBundleMap (.id _) (isContinuousBundleMap K)
      (exists_ae_norm_le K _) (toLp cov (ofSmooth cov σ)), toLp_ofSmooth_ae_eq (cov := cov) σ,
    toLp_ofSmooth_ae_eq (cov := cov) (K.clmApply σ)] with x h₁ h₂ h₃
  rw [h₃, ContMDiffSection.clmApply_apply, ← h₂]
  exact h₁

/-- Against a smooth section `σ` in the first argument, the form of `K` is the `L²` pairing with
`K σ`. -/
theorem endomorphismForm_ofSmooth_left (σ : Cₛ^∞⟮I; F, V⟯) (v : cov.SobolevH1) :
    endomorphismForm cov K (ofSmooth cov σ) v =
      ⟪toLp cov (ofSmooth cov (K.clmApply σ)), toLp cov v⟫_ℝ := by
  rw [endomorphismForm_apply, endomorphismL_toLp_ofSmooth]

/-- The form of `K` on smooth sections is `∫ ⟪K σ, τ⟫ dV`. -/
@[simp]
theorem endomorphismForm_ofSmooth (σ τ : Cₛ^∞⟮I; F, V⟯) :
    endomorphismForm cov K (ofSmooth cov σ) (ofSmooth cov τ) =
      ∫ x, ⟪K x (σ x), τ x⟫_ℝ ∂riemannianVolume I M := by
  simp [endomorphismForm_ofSmooth_left]

/-- The form of a symmetric endomorphism field is symmetric. -/
theorem endomorphismForm_comm (hK : ∀ x, (K x).toLinearMap.IsSymmetric) (w v : cov.SobolevH1) :
    endomorphismForm cov K w v = endomorphismForm cov K v w := by
  induction w using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h σ =>
  induction v using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h τ =>
    rw [endomorphismForm_ofSmooth, endomorphismForm_ofSmooth]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact (hK x (σ x) (τ x)).trans (real_inner_comm _ _)

/-- If `‖K x‖ ≤ C` for every `x`, then `|∫ ⟪K w, w⟫ dV| ≤ C ‖w‖²_{L²}`. -/
theorem abs_endomorphismForm_self_le {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, ‖K x‖ ≤ C)
    (w : cov.SobolevH1) : |endomorphismForm cov K w w| ≤ C * ‖toLp cov w‖ ^ 2 := by
  have h : ‖endomorphismL (I := I) (M := M) K‖ ≤ C :=
    LpSection.norm_compBundleMap_le (.id _) (isContinuousBundleMap K) (exists_ae_norm_le K _) hC₀
      (.of_forall hC)
  rw [endomorphismForm_apply]
  calc _ ≤ ‖endomorphismL K (toLp cov w)‖ * ‖toLp cov w‖ := abs_real_inner_le_norm _ _
    _ ≤ C * ‖toLp cov w‖ * ‖toLp cov w‖ := by
      gcongr
      exact (endomorphismL K).le_of_opNorm_le h _
    _ = _ := by ring

end SobolevH1

open SobolevH1

/-! ### The form on smooth sections -/

/-- The **Schrödinger form** `(σ, τ) ↦ ∫ ⟪∇σ, ∇τ⟫ + ⟪K σ, τ⟫ dV` on the smooth sections of `V`
(`CovariantDerivative.schrodingerForm_apply`). Its negative index is the Morse index of
`∇*∇ + K`. -/
def schrodingerForm : LinearMap.BilinForm ℝ Cₛ^∞⟮I; F, V⟯ :=
  (energyForm + endomorphismForm cov K).toLinearMap₁₂.compl₁₂ (ofSmooth cov) (ofSmooth cov)

variable {cov K}

/-- On smooth sections the form `Q_K` on `H¹(V)` is the Schrödinger form. -/
theorem SobolevH1.energyForm_add_endomorphismForm_ofSmooth (σ τ : Cₛ^∞⟮I; F, V⟯) :
    energyForm (ofSmooth cov σ) (ofSmooth cov τ) +
      endomorphismForm cov K (ofSmooth cov σ) (ofSmooth cov τ) = schrodingerForm cov K σ τ := by
  simp only [schrodingerForm, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, add_apply]

/-- The Schrödinger form is `∫ ⟪∇σ, ∇τ⟫ + ⟪K σ, τ⟫ dV`. -/
@[simp]
theorem schrodingerForm_apply (σ τ : Cₛ^∞⟮I; F, V⟯) :
    schrodingerForm cov K σ τ =
      ∫ x, cov.innerCovariantDerivative σ τ x + ⟪K x (σ x), τ x⟫_ℝ ∂riemannianVolume I M := by
  have h₁ : Continuous (cov.innerCovariantDerivative σ τ) :=
    (cov.contMDiff_innerCovariantDerivative σ.contMDiff τ.contMDiff).continuous
  have h₂ : Continuous fun x ↦ ⟪K x (σ x), τ x⟫_ℝ := by
    simpa only [ContMDiffSection.clmApply_apply] using
      (K.clmApply σ).contMDiff.continuous.inner_bundle τ.contMDiff.continuous
  rw [integral_add h₁.integrable_of_compactSpace h₂.integrable_of_compactSpace,
    ← energyForm_add_endomorphismForm_ofSmooth, energyForm_ofSmooth, endomorphismForm_ofSmooth]

/-- For a symmetric endomorphism field the Schrödinger form is symmetric. -/
theorem isSymm_schrodingerForm (hK : ∀ x, (K x).toLinearMap.IsSymmetric) :
    (schrodingerForm cov K).IsSymm :=
  ⟨fun σ τ ↦ by
    rw [← energyForm_add_endomorphismForm_ofSmooth, ← energyForm_add_endomorphismForm_ofSmooth,
      energyForm_comm, endomorphismForm_comm hK]⟩

/-- For a positive semidefinite endomorphism field the Morse index is zero. -/
theorem negativeIndex_schrodingerForm_eq_zero (hK : ∀ x (v : V x), 0 ≤ ⟪K x v, v⟫_ℝ) :
    (schrodingerForm cov K).negativeIndex = 0 :=
  (LinearMap.BilinForm.negativeIndex_eq_zero_iff _).2 fun σ ↦ by
    rw [← energyForm_add_endomorphismForm_ofSmooth, endomorphismForm_ofSmooth]
    exact add_nonneg (energyForm_self_nonneg _) (integral_nonneg fun x ↦ hK x (σ x))

variable [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I]

/-- **Green's identity on `H¹(V)`.** Against a smooth section `φ`, the form `Q_K` is the `L²`
pairing with `(∇*∇ + K) φ`. -/
theorem SobolevH1.energyForm_add_endomorphismForm_ofSmooth_left (hcov : cov.IsMetricCompatible)
    (φ : Cₛ^∞⟮I; F, V⟯) (w : cov.SobolevH1) :
    energyForm (ofSmooth cov φ) w + endomorphismForm cov K (ofSmooth cov φ) w =
      ⟪toLp cov (ofSmooth cov (cov.smoothSchrodinger K φ)), toLp cov w⟫_ℝ := by
  rw [energyForm_comm, energyForm_ofSmooth_right hcov, endomorphismForm_ofSmooth_left,
    smoothSchrodinger_apply, map_add, map_add, inner_add_left, real_inner_comm]

/-- **Green's identity.** For a metric connection the Schrödinger form is
`(σ, τ) ↦ ∫ ⟪∇*∇ σ + K σ, τ⟫ dV`. -/
theorem schrodingerForm_eq_integral (hcov : cov.IsMetricCompatible) (σ τ : Cₛ^∞⟮I; F, V⟯) :
    schrodingerForm cov K σ τ =
      ∫ x, ⟪cov.smoothSchrodinger K σ x, τ x⟫_ℝ ∂riemannianVolume I M := by
  rw [← energyForm_add_endomorphismForm_ofSmooth,
    energyForm_add_endomorphismForm_ofSmooth_left hcov, inner_toLp_ofSmooth]

namespace SobolevH1

/-! ### The compact form pair -/

variable (K) in
/-- The **compact form pair of the Schrödinger operator** `∇*∇ + K`, for a metric connection `∇` and
a symmetric endomorphism field `K` on a bundle over a closed manifold: the value map
`H¹(V) → L²(V)` and the form `Q_K(w, v) = ∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ dV`. -/
def schrodingerFormPair (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric) :
    CompactFormPair ℝ cov.SobolevH1 (LpSection ℝ F V 2 (riemannianVolume I M)) where
  inclusion := toLp cov
  injective := toLp_injective hcov
  denseRange := denseRange_toLp
  isCompactOperator := isCompactOperator_toLp hcov
  form := energyForm + endomorphismForm cov K
  hermitian w v := by
    simp only [add_apply, energyForm_comm w v, endomorphismForm_comm hK w v, star_trivial]
  exists_shifted_coercive := by
    obtain ⟨C, hC₀, hC⟩ := exists_forall_opNorm_le_of_continuous_bundle K.contMDiff.continuous
    refine ⟨1, one_pos, C + 1, fun w ↦ ?_⟩
    have h := (abs_le.1 (abs_endomorphismForm_self_le hC₀ hC w)).1
    rw [one_mul, norm_sq_eq_energyForm_add]
    simp only [add_apply, RCLike.re_to_real]
    linarith

variable {hcov : cov.IsMetricCompatible} {hK : ∀ x, (K x).toLinearMap.IsSymmetric}

@[simp]
theorem schrodingerFormPair_inclusion : (schrodingerFormPair K hcov hK).inclusion = toLp cov :=
  (rfl)

@[simp]
theorem schrodingerFormPair_form_apply (w v : cov.SobolevH1) :
    (schrodingerFormPair K hcov hK).form w v = energyForm w v + endomorphismForm cov K w v :=
  (rfl)

@[simp]
theorem schrodingerFormPair_energy (w : cov.SobolevH1) :
    (schrodingerFormPair K hcov hK).energy w = energyForm w w + endomorphismForm cov K w w := by
  simp [CompactFormPair.energy_def]

/-- The variational eigenspace of the Schrödinger form pair consists of the weak solutions
`w ∈ H¹(V)` of `(∇*∇ + K) w = μ w`. -/
theorem mem_formEigenspace_schrodingerFormPair_iff {μ : ℝ} {w : cov.SobolevH1} :
    w ∈ (schrodingerFormPair K hcov hK).formEigenspace μ ↔
      ∀ v, energyForm w v + endomorphismForm cov K w v = μ * ⟪toLp cov w, toLp cov v⟫_ℝ := by
  simp [CompactFormPair.mem_formEigenspace]

end SobolevH1

end CovariantDerivative
