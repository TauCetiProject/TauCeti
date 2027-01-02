/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Schrodinger.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1
public import TauCeti.LinearAlgebra.BilinearForm.NegativeIndex
import TauCeti.Analysis.Normed.Module.NegativeDefinite
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.Rellich
import TauCeti.MeasureTheory.Function.LpSection.ContinuousHom
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian.OpNorm

/-!
# The quadratic form of a Schrödinger operator on a vector bundle

Let `V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a closed
Riemannian manifold `M`, let `∇` be a smooth connection on `V` and let `K` be a smooth section of
`End V`. The quadratic form of the Schrödinger operator `∇*∇ + K`
(`CovariantDerivative.smoothSchrodinger`) is

`Q_K(σ, τ) = ∫ ⟪∇σ, ∇τ⟫ + ⟪K σ, τ⟫ dV`.

This file defines it on the smooth sections (`CovariantDerivative.smoothSchrodingerForm`) and on the
Sobolev space `H¹(V)`, where it is the energy form `CovariantDerivative.SobolevH1.energyForm` plus
the form `CovariantDerivative.SobolevH1.endomorphismForm K`, the continuous extension of
`∫ ⟪K σ, τ⟫ dV`. The two agree on smooth sections
(`CovariantDerivative.SobolevH1.energyForm_add_endomorphismForm_ofSmooth`), and for a metric
connection over a manifold without boundary Green's identity says that
`Q_K(σ, τ) = ∫ ⟪(∇*∇ + K) σ, τ⟫ dV` (`CovariantDerivative.smoothSchrodingerForm_eq_integral`).

When `∇` is metric and every `K x` is symmetric, the value map `H¹(V) → L²(V)` and `Q_K` are a
compact form pair (`CovariantDerivative.SobolevH1.schrodingerFormPair`): the value map is compact by
the Rellich-Kondrachov theorem, and the form `Q_K + c ⟪·, ·⟫_{L²}` of `∇*∇ + K + c`
(`CovariantDerivative.SobolevH1.shiftedSchrodingerForm`) is coercive for large `c`, namely for
`c > k₀` when `⟪K x v, v⟫ ≥ -k₀ |v|²` for all `x` and `v`. So the variational spectral theory of
compact form pairs applies to `∇*∇ + K`.

## Main definitions

* `CovariantDerivative.smoothSchrodingerForm`: the form `Q_K` on smooth sections.
* `CovariantDerivative.SobolevH1.endomorphismForm`: the form `(w, v) ↦ ∫ ⟪K w, v⟫ dV` on `H¹(V)`.
* `CovariantDerivative.SobolevH1.shiftedSchrodingerForm`: the form of `∇*∇ + K + c` on `H¹(V)`.
* `CovariantDerivative.SobolevH1.schrodingerFormPair`: the compact form pair of `∇*∇ + K`.

## Main results

* `CovariantDerivative.SobolevH1.isCoercive_shiftedSchrodingerForm`: the form of `∇*∇ + K + c` is
  coercive for `c > k₀`.
* `CovariantDerivative.smoothSchrodingerForm_eq_integral`: Green's identity, for a metric
  connection over a manifold without boundary.
* `CovariantDerivative.isSymm_smoothSchrodingerForm`: `Q_K` is symmetric when `K` is.
* `CovariantDerivative.negativeIndex_smoothSchrodingerForm_eq_zero`: the Morse index vanishes when
  `K` is positive semidefinite.
* `CovariantDerivative.negativeIndex_energyForm_add_endomorphismForm`: `Q_K` has the same negative
  index on `H¹(V)` and on the smooth sections, since these are dense.
* `CovariantDerivative.SobolevH1.mem_formEigenspace_schrodingerFormPair_iff`: the variational
  eigenvectors are the weak solutions `w ∈ H¹(V)` of `(∇*∇ + K) w = μ w`. Smooth eigensections are
  among them (`CovariantDerivative.SobolevH1.ofSmooth_mem_formEigenspace_schrodingerFormPair`).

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

-- A smooth metric on the tangent bundle is continuous.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### The form on `H¹(V)` -/

namespace SobolevH1

/-- The action of a smooth endomorphism field on `L²(V)`. -/
private def endomorphismL : LpSection ℝ F V 2 (riemannianVolume I M) →L[ℝ]
    LpSection ℝ F V 2 (riemannianVolume I M) :=
  LpSection.clmApplyL 2 _ (fun x ↦ K x) K.contMDiff.continuous

/-- The form `(w, v) ↦ ∫ ⟪K w, v⟫ dV` of a smooth endomorphism field `K` on `H¹(V)`: the continuous
extension of its values on smooth sections
(`CovariantDerivative.SobolevH1.endomorphismForm_ofSmooth`). -/
def endomorphismForm : cov.SobolevH1 →L[ℝ] cov.SobolevH1 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (endomorphismL K ∘L toLp cov) (toLp cov)

variable {cov K}

private theorem endomorphismForm_eq_inner (w v : cov.SobolevH1) :
    endomorphismForm cov K w v = ⟪endomorphismL K (toLp cov w), toLp cov v⟫_ℝ := by
  simp [endomorphismForm]

/-- The form of `K` on `H¹(V)` is `∫ ⟪K w, v⟫ dV`, where `w` and `v` stand for their values in
`L²(V)`. -/
theorem endomorphismForm_apply (w v : cov.SobolevH1) :
    endomorphismForm cov K w v =
      ∫ x, ⟪K x (toLp cov w x), toLp cov v x⟫_ℝ ∂riemannianVolume I M := by
  rw [endomorphismForm_eq_inner, LpSection.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [LpSection.coeFn_clmApplyL K.contMDiff.continuous (toLp cov w)] with x hx
  exact congrArg (⟪·, toLp cov v x⟫_ℝ) hx

private theorem endomorphismL_toLp_ofSmooth (σ : Cₛ^∞⟮I; F, V⟯) :
    endomorphismL K (toLp cov (ofSmooth cov σ)) = toLp cov (ofSmooth cov (K.clmApply σ)) := by
  refine LpSection.ext _ _ ?_
  filter_upwards [LpSection.coeFn_clmApplyL K.contMDiff.continuous (toLp cov (ofSmooth cov σ)),
    toLp_ofSmooth_ae_eq (cov := cov) σ,
    toLp_ofSmooth_ae_eq (cov := cov) (K.clmApply σ)] with x h₁ h₂ h₃
  rw [h₃, ContMDiffSection.clmApply_apply, ← h₂]
  exact h₁

/-- Against a smooth section `σ` in the first argument, the form of `K` is the `L²` pairing with
`K σ`. -/
theorem endomorphismForm_ofSmooth_left (σ : Cₛ^∞⟮I; F, V⟯) (v : cov.SobolevH1) :
    endomorphismForm cov K (ofSmooth cov σ) v =
      ⟪toLp cov (ofSmooth cov (K.clmApply σ)), toLp cov v⟫_ℝ := by
  rw [endomorphismForm_eq_inner, endomorphismL_toLp_ofSmooth]

/-- The form of `K` on smooth sections is `∫ ⟪K σ, τ⟫ dV`. -/
@[simp]
theorem endomorphismForm_ofSmooth (σ τ : Cₛ^∞⟮I; F, V⟯) :
    endomorphismForm cov K (ofSmooth cov σ) (ofSmooth cov τ) =
      ∫ x, ⟪K x (σ x), τ x⟫_ℝ ∂riemannianVolume I M := by
  simp [endomorphismForm_ofSmooth_left]

/-- The forms of fibrewise adjoint endomorphism fields `K` and `K'` are related by
`∫ ⟪K w, v⟫ dV = ∫ ⟪K' v, w⟫ dV`. -/
theorem endomorphismForm_eq_of_forall_inner_eq
    {K' : Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯}
    (hK : ∀ x v w, ⟪K x v, w⟫_ℝ = ⟪v, K' x w⟫_ℝ) (w v : cov.SobolevH1) :
    endomorphismForm cov K w v = endomorphismForm cov K' v w := by
  rw [endomorphismForm_apply, endomorphismForm_apply]
  exact integral_congr_ae (.of_forall fun x ↦ (hK x _ _).trans (real_inner_comm _ _))

/-- The form of a symmetric endomorphism field is symmetric. -/
theorem endomorphismForm_comm (hK : ∀ x, (K x).toLinearMap.IsSymmetric) (w v : cov.SobolevH1) :
    endomorphismForm cov K w v = endomorphismForm cov K v w :=
  endomorphismForm_eq_of_forall_inner_eq hK w v

/-- If `‖K x‖ ≤ C` for every `x`, then `|∫ ⟪K w, w⟫ dV| ≤ C ‖w‖²_{L²}`. -/
theorem abs_endomorphismForm_self_le {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, ‖K x‖ ≤ C)
    (w : cov.SobolevH1) : |endomorphismForm cov K w w| ≤ C * ‖toLp cov w‖ ^ 2 := by
  have h : ‖endomorphismL (I := I) (M := M) K‖ ≤ C :=
    LpSection.norm_clmApplyL_le K.contMDiff.continuous hC₀ (.of_forall hC)
  rw [endomorphismForm_eq_inner]
  calc _ ≤ ‖endomorphismL K (toLp cov w)‖ * ‖toLp cov w‖ := abs_real_inner_le_norm _ _
    _ ≤ C * ‖toLp cov w‖ * ‖toLp cov w‖ := by
      gcongr
      exact (endomorphismL K).le_of_opNorm_le h _
    _ = _ := by ring

/-! ### The shifted form -/

variable (cov K) in
/-- The form `(w, v) ↦ ∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ + c ⟪w, v⟫ dV` of `∇*∇ + K + c` on `H¹(V)`. -/
def shiftedSchrodingerForm (c : ℝ) : cov.SobolevH1 →L[ℝ] cov.SobolevH1 →L[ℝ] ℝ :=
  (toLp cov).shiftedForm (energyForm + endomorphismForm cov K) c

variable {k₀ c : ℝ}

@[simp]
theorem shiftedSchrodingerForm_apply (w v : cov.SobolevH1) :
    shiftedSchrodingerForm cov K c w v =
      (energyForm + endomorphismForm cov K : cov.SobolevH1 →L[ℝ] cov.SobolevH1 →L[ℝ] ℝ) w v +
        c * ⟪toLp cov w, toLp cov v⟫_ℝ :=
  ContinuousLinearMap.shiftedForm_apply _ _ _ _ _

/-- If `⟪K x v, v⟫ ≥ -k₀ |v|²` for every `x` and `v`, then `∫ ⟪K w, w⟫ dV ≥ -k₀ ‖w‖²_{L²}`. -/
theorem neg_mul_norm_sq_le_endomorphismForm_self
    (hK₀ : ∀ x (v : V x), -k₀ * ‖v‖ ^ 2 ≤ ⟪K x v, v⟫_ℝ) (w : cov.SobolevH1) :
    -k₀ * ‖toLp cov w‖ ^ 2 ≤ endomorphismForm cov K w w := by
  induction w using induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | h σ =>
    have h₁ : Continuous fun x ↦ ⟪σ x, σ x⟫_ℝ :=
      σ.contMDiff.continuous.inner_bundle σ.contMDiff.continuous
    have h₂ : Continuous fun x ↦ ⟪K x (σ x), σ x⟫_ℝ := by
      simpa only [ContMDiffSection.clmApply_apply] using
        (K.clmApply σ).contMDiff.continuous.inner_bundle σ.contMDiff.continuous
    rw [← real_inner_self_eq_norm_sq, inner_toLp_ofSmooth, endomorphismForm_ofSmooth,
      ← integral_const_mul]
    refine integral_mono (h₁.integrable_of_compactSpace.const_mul _)
      h₂.integrable_of_compactSpace fun x ↦ ?_
    simpa only [real_inner_self_eq_norm_sq] using hK₀ x (σ x)

/-- **The coercive shift.** If `⟪K x v, v⟫ ≥ -k₀ |v|²` for every `x` and `v`, then the form of
`∇*∇ + K + c` is coercive on `H¹(V)` for every `c > k₀`. -/
theorem isCoercive_shiftedSchrodingerForm
    (hK₀ : ∀ x (v : V x), -k₀ * ‖v‖ ^ 2 ≤ ⟪K x v, v⟫_ℝ) (hc : k₀ < c) :
    IsCoercive (shiftedSchrodingerForm cov K c) := by
  refine ⟨min 1 (c - k₀), lt_min one_pos (sub_pos.2 hc), fun w ↦ ?_⟩
  have h₁ := neg_mul_norm_sq_le_endomorphismForm_self (cov := cov) hK₀ w
  have h₂ := mul_le_mul_of_nonneg_right (min_le_left 1 (c - k₀)) (energyForm_self_nonneg w)
  have h₃ := mul_le_mul_of_nonneg_right (min_le_right 1 (c - k₀)) (sq_nonneg ‖toLp cov w‖)
  rw [mul_assoc, ← sq, norm_sq_eq_energyForm_add, shiftedSchrodingerForm_apply,
    real_inner_self_eq_norm_sq, add_apply, add_apply]
  linarith

variable (cov K) in
/-- Over a compact manifold the form of `∇*∇ + K + c` is coercive on `H¹(V)` for some `c`. -/
theorem exists_isCoercive_shiftedSchrodingerForm :
    ∃ c, IsCoercive (shiftedSchrodingerForm cov K c) := by
  obtain ⟨C, -, hC⟩ := exists_forall_opNorm_le_of_continuous_bundle K.contMDiff.continuous
  refine ⟨C + 1, isCoercive_shiftedSchrodingerForm (fun x v ↦ ?_) (lt_add_one C)⟩
  have h₁ := (abs_le.1 (abs_real_inner_le_norm (K x v) v)).1
  have h₂ := mul_le_mul_of_nonneg_right ((K x).le_of_opNorm_le (hC x) v) (norm_nonneg v)
  linarith

end SobolevH1

open SobolevH1

/-! ### The form on smooth sections -/

/-- The **Schrödinger form** `(σ, τ) ↦ ∫ ⟪∇σ, ∇τ⟫ + ⟪K σ, τ⟫ dV` on the smooth sections of `V`
(`CovariantDerivative.smoothSchrodingerForm_apply`). Its negative index is the Morse index of
`∇*∇ + K`. -/
def smoothSchrodingerForm : LinearMap.BilinForm ℝ Cₛ^∞⟮I; F, V⟯ :=
  (energyForm + endomorphismForm cov K).toLinearMap₁₂.compl₁₂ (ofSmooth cov) (ofSmooth cov)

variable {cov K}

/-- On smooth sections the form `Q_K` on `H¹(V)` is the Schrödinger form. -/
theorem SobolevH1.energyForm_add_endomorphismForm_ofSmooth (σ τ : Cₛ^∞⟮I; F, V⟯) :
    energyForm (ofSmooth cov σ) (ofSmooth cov τ) +
        endomorphismForm cov K (ofSmooth cov σ) (ofSmooth cov τ) =
      smoothSchrodingerForm cov K σ τ := by
  simp only [smoothSchrodingerForm, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, add_apply]

/-- The Schrödinger form is `∫ ⟪∇σ, ∇τ⟫ + ⟪K σ, τ⟫ dV`. -/
@[simp]
theorem smoothSchrodingerForm_apply (σ τ : Cₛ^∞⟮I; F, V⟯) :
    smoothSchrodingerForm cov K σ τ =
      ∫ x, cov.innerCovariantDerivative σ τ x + ⟪K x (σ x), τ x⟫_ℝ ∂riemannianVolume I M := by
  have h₁ : Continuous (cov.innerCovariantDerivative σ τ) :=
    (cov.contMDiff_innerCovariantDerivative σ.contMDiff τ.contMDiff).continuous
  have h₂ : Continuous fun x ↦ ⟪K x (σ x), τ x⟫_ℝ := by
    simpa only [ContMDiffSection.clmApply_apply] using
      (K.clmApply σ).contMDiff.continuous.inner_bundle τ.contMDiff.continuous
  rw [integral_add h₁.integrable_of_compactSpace h₂.integrable_of_compactSpace,
    ← energyForm_add_endomorphismForm_ofSmooth, energyForm_ofSmooth, endomorphismForm_ofSmooth]

/-- For a symmetric endomorphism field the Schrödinger form is symmetric. -/
theorem isSymm_smoothSchrodingerForm (hK : ∀ x, (K x).toLinearMap.IsSymmetric) :
    (smoothSchrodingerForm cov K).IsSymm :=
  ⟨fun σ τ ↦ by
    rw [← energyForm_add_endomorphismForm_ofSmooth, ← energyForm_add_endomorphismForm_ofSmooth,
      energyForm_comm, endomorphismForm_comm hK]⟩

/-- For a positive semidefinite endomorphism field the Morse index is zero. -/
theorem negativeIndex_smoothSchrodingerForm_eq_zero (hK : ∀ x (v : V x), 0 ≤ ⟪K x v, v⟫_ℝ) :
    (smoothSchrodingerForm cov K).negativeIndex = 0 :=
  (LinearMap.BilinForm.negativeIndex_eq_zero_iff _).2 fun σ ↦ by
    rw [← energyForm_add_endomorphismForm_ofSmooth, endomorphismForm_ofSmooth]
    exact add_nonneg (energyForm_self_nonneg _) (integral_nonneg fun x ↦ hK x (σ x))

/-- **The index on `H¹(V)` is the index on smooth sections.** The form
`Q_K(w, v) = ∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ dV` has the same negative index on `H¹(V)` and on the smooth
sections. -/
theorem negativeIndex_energyForm_add_endomorphismForm :
    LinearMap.BilinForm.negativeIndex
      (energyForm + endomorphismForm cov K :
        cov.SobolevH1 →L[ℝ] cov.SobolevH1 →L[ℝ] ℝ).toLinearMap₁₂ =
        (smoothSchrodingerForm cov K).negativeIndex :=
  (ContinuousLinearMap.negativeIndex_comp_of_denseRange _ (denseRange_ofSmooth cov)).symm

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
theorem smoothSchrodingerForm_eq_integral (hcov : cov.IsMetricCompatible) (σ τ : Cₛ^∞⟮I; F, V⟯) :
    smoothSchrodingerForm cov K σ τ =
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
    obtain ⟨c, C, hC, h⟩ := exists_isCoercive_shiftedSchrodingerForm cov K
    refine ⟨C, hC, c, fun w ↦ ?_⟩
    simpa only [mul_assoc, ← sq, shiftedSchrodingerForm_apply, real_inner_self_eq_norm_sq,
      RCLike.re_to_real] using h w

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

variable (K) in
/-- A smooth eigensection of `∇*∇ + K` is a variational eigenvector of its compact form pair. -/
theorem ofSmooth_mem_formEigenspace_schrodingerFormPair (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric) {μ : ℝ} {σ : Cₛ^∞⟮I; F, V⟯}
    (hσ : cov.smoothSchrodinger K σ = μ • σ) :
    ofSmooth cov σ ∈ (schrodingerFormPair K hcov hK).formEigenspace μ :=
  mem_formEigenspace_schrodingerFormPair_iff.2 fun v ↦ by
    rw [energyForm_add_endomorphismForm_ofSmooth_left hcov, hσ, map_smul, map_smul,
      real_inner_smul_left]

end SobolevH1

end CovariantDerivative
