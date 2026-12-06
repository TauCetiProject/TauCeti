/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Norm
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Multiplying a smooth section by an `H¹` function

Let `V` be a smooth vector bundle with a smooth fibre metric over a compact manifold `M` with a
smooth Riemannian metric, and let `∇` be a smooth connection on `V`. For a fixed smooth section
`σ` of `V`, the map `f ↦ f • σ` from smooth functions to smooth sections is bounded from the
`H¹` norm of functions (`TauCeti.Manifold.SobolevH1`) to the `H¹` norm of sections
(`CovariantDerivative.SobolevH1`), so it extends to a continuous linear map

`H¹(M) → H¹(V)`

(`CovariantDerivative.SobolevH1.smulRight σ`). The bound comes from the Leibniz rule
`∇(f σ) = f ∇σ + df ⊗ σ`, which gives the pointwise estimate

`|∇(f σ)|² ≤ 2 f² |∇σ|² + 2 ‖grad f‖² |σ|²`

(`CovariantDerivative.innerCovariantDerivative_smul_self_le`), and from uniform bounds on `|σ|` and
`|∇σ|` over the compact manifold. This is how statements about functions are transferred to
sections: a smooth section of `V` is a finite sum `∑ₖ fₖ • sₖ` over a Parseval frame `sₖ`, with
smooth coefficients `fₖ = ⟪sₖ, ·⟫`, and approximations of the `fₖ` in `H¹(M)` give approximations
of the section in `H¹(V)`.

## Main results

* `CovariantDerivative.SobolevH1.smulRight`: multiplication `f ↦ f • σ` as a continuous linear map
  `H¹(M) → H¹(V)`, with `CovariantDerivative.SobolevH1.smulRight_ofSmooth`.
* `CovariantDerivative.SobolevH1.toLp_smulRight_ae_eq`: the value of `smulRight σ w` in `L²(V)` is
  almost everywhere `x ↦ w x • σ x`.

## References

* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes 5 (1999), §2.1.
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {cov : CovariantDerivative I F V}

namespace SobolevH1

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ContMDiffCovariantDerivative cov ∞]

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceMultiplication :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- Multiplication `f ↦ f • σ` of smooth functions with a fixed smooth section, followed by the
inclusion into `H¹(V)`. -/
private def smulRightₗ (σ : Cₛ^∞⟮I; F, V⟯) : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] cov.SobolevH1 :=
  ofSmooth cov ∘ₗ (LinearMap.toSpanSingleton C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ σ).restrictScalars ℝ

/-- **The `H¹` bound for multiplication with a smooth section.** If `|σ|² ≤ C` and `|∇σ|² ≤ C`
everywhere, then `‖f σ‖²_{H¹(V)} ≤ 5 C ‖f‖²_{H¹(M)}` for every smooth function `f`. -/
private theorem norm_ofSmooth_smul_sq_le {σ : Cₛ^∞⟮I; F, V⟯} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖σ x‖ ^ 2 ≤ C ∧ cov.innerCovariantDerivative σ σ x ≤ C)
    (f : C^∞⟮I, M; ℝ⟯) :
    ‖ofSmooth cov (f • σ)‖ ^ 2 ≤ 5 * C * ‖Manifold.SobolevH1.ofSmooth f‖ ^ 2 := by
  have hf1 : ContMDiff I 𝓘(ℝ) 1 f := f.contMDiff.of_le (by simp)
  -- The pointwise bound on `f σ` and on its covariant derivative.
  have hpt (x : M) : ‖(f • σ) x‖ ^ 2 + cov.innerCovariantDerivative ⇑(f • σ) ⇑(f • σ) x ≤
      5 * C * (f x ^ 2 + ‖Manifold.mgradient I f x‖ ^ 2) := by
    have hval : ‖(f • σ) x‖ ^ 2 = f x ^ 2 * ‖σ x‖ ^ 2 := by
      rw [ContMDiffSection.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hder := innerCovariantDerivative_smul_self_le (cov := cov)
      ((f.contMDiff x).mdifferentiableAt (by simp)) (σ.contMDiff.mdifferentiableAt (by simp))
    rw [← ContMDiffSection.coe_smul_contMDiffMap] at hder
    nlinarith [mul_le_mul_of_nonneg_left (hC x).1 (sq_nonneg (f x)),
      mul_le_mul_of_nonneg_left (hC x).2 (sq_nonneg (f x)),
      mul_le_mul_of_nonneg_left (hC x).1 (sq_nonneg ‖Manifold.mgradient I f x‖),
      mul_nonneg hC0 (sq_nonneg (f x)), mul_nonneg hC0 (sq_nonneg ‖Manifold.mgradient I f x‖)]
  -- Integrate it.
  rw [norm_ofSmooth_sq, Manifold.SobolevH1.norm_ofSmooth_sq]
  exact integral_add_integral_le_mul_of_forall_le
    (((f • σ).contMDiff.continuous.inner_bundle (f • σ).contMDiff.continuous).congr
      fun x ↦ real_inner_self_eq_norm_sq _)
    (cov.contMDiff_innerCovariantDerivative (f • σ).contMDiff (f • σ).contMDiff).continuous
    ((map_continuous f).pow 2) (Manifold.continuous_norm_sq_mgradient hf1) hpt

/-- **Multiplication with a smooth section is bounded in `H¹`.** For a fixed smooth section `σ`,
the `H¹(V)` norm of `f • σ` is bounded by a multiple of the `H¹(M)` norm of `f`. -/
private theorem exists_norm_smulRightₗ_le (σ : Cₛ^∞⟮I; F, V⟯) :
    ∃ C, ∀ f : C^∞⟮I, M; ℝ⟯,
      ‖smulRightₗ (cov := cov) σ f‖ ≤ C * ‖Manifold.SobolevH1.ofSmooth f‖ := by
  obtain ⟨C, hC0, hC⟩ := cov.exists_norm_sq_le_and_innerCovariantDerivative_self_le σ.contMDiff
  refine ⟨Real.sqrt (5 * C), fun f ↦ ?_⟩
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact norm_ofSmooth_smul_sq_le hC0 hC f

/-- **Multiplication of `H¹` functions with a smooth section.** For a smooth section `σ` of `V`,
the map `f ↦ f • σ` extends from smooth functions to a continuous linear map `H¹(M) → H¹(V)`
(`CovariantDerivative.SobolevH1.smulRight_ofSmooth`). -/
def smulRight (σ : Cₛ^∞⟮I; F, V⟯) : Manifold.SobolevH1 I M →L[ℝ] cov.SobolevH1 :=
  (smulRightₗ σ).extendOfNorm Manifold.SobolevH1.ofSmooth

/-- On a smooth function `f`, `smulRight σ` is the class of the smooth section `f • σ`. -/
@[simp]
theorem smulRight_ofSmooth (σ : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    smulRight (cov := cov) σ (Manifold.SobolevH1.ofSmooth f) = ofSmooth cov (f • σ) :=
  LinearMap.extendOfNorm_eq Manifold.SobolevH1.denseRange_ofSmooth
    (exists_norm_smulRightₗ_le σ) f

variable [SecondCountableTopology M] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [FiniteDimensional ℝ F] in
/-- A smooth section of `V` is bounded on the compact manifold `M`. -/
private theorem exists_norm_apply_le (σ : Cₛ^∞⟮I; F, V⟯) : ∃ A, ∀ x, ‖σ x‖ ≤ A :=
  (isCompact_range σ.contMDiff.continuous.norm_bundle).bddAbove.imp fun _ hA x ↦
    hA (Set.mem_range_self x)

omit [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V] [CompactSpace M] in
/-- The product `g • σ` of an `L²` function with a smooth section is a measurable section. -/
private theorem aestronglyMeasurableSection_smul (σ : Cₛ^∞⟮I; F, V⟯)
    (g : Lp ℝ 2 (riemannianVolume I M)) :
    AEStronglyMeasurableSection ℝ F (riemannianVolume I M) fun x ↦ g x • σ x :=
  AEStronglyMeasurableSection.smul (Lp.aestronglyMeasurable g)
    (.of_continuous σ.contMDiff.continuous)

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The product `g • σ` of an `L²` function with a smooth section is square integrable. -/
private theorem memLp_norm_smul (σ : Cₛ^∞⟮I; F, V⟯) (g : Lp ℝ 2 (riemannianVolume I M)) :
    MemLp (fun x ↦ ‖g x • σ x‖) 2 (riemannianVolume I M) :=
  (exists_norm_apply_le σ).elim fun _ hA ↦ (Lp.memLp g).of_le_mul
    (aestronglyMeasurableSection_smul σ g).aestronglyMeasurable_norm
    (.of_forall fun x ↦ by
      rw [norm_norm, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _))

/-- **Multiplication of `L²` functions with a smooth section.** For a smooth section `σ` of `V`,
the map `g ↦ g • σ` is a continuous linear map `L²(M) → L²(V)`, since `σ` is bounded on the
compact manifold. -/
private def lpSmulRight (σ : Cₛ^∞⟮I; F, V⟯) :
    Lp ℝ 2 (riemannianVolume I M) →L[ℝ] LpSection ℝ F V 2 (riemannianVolume I M) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun g := LpSection.mk (fun x ↦ g x • σ x) (aestronglyMeasurableSection_smul σ g)
        (memLp_norm_smul σ g)
      map_add' g h := by
        rw [LpSection.mk_add]
        refine LpSection.mk_eq_mk_iff.2 ?_
        filter_upwards [Lp.coeFn_add g h] with x hx
        rw [hx, Pi.add_apply, add_smul]
      map_smul' c g := by
        rw [RingHom.id_apply, LpSection.mk_smul]
        refine LpSection.mk_eq_mk_iff.2 ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_smul] }
    ((exists_norm_apply_le σ).imp fun A hA g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, LpSection.norm_mk_eq_norm_toLp]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_norm_smul σ g).coeFn_toLp] with x hx
      rw [hx, norm_norm, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _))

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The class `lpSmulRight σ g` is represented by `x ↦ g x • σ x`. -/
private theorem coeFn_lpSmulRight (σ : Cₛ^∞⟮I; F, V⟯) (g : Lp ℝ 2 (riemannianVolume I M)) :
    ∀ᵐ x ∂riemannianVolume I M, lpSmulRight σ g x = g x • σ x :=
  LpSection.coeFn_mk _ _

/-- The value in `L²(V)` of `smulRight σ w` is the image of the value of `w` in `L²(M)` under
multiplication with `σ`. -/
private theorem toLp_smulRight (σ : Cₛ^∞⟮I; F, V⟯) (w : Manifold.SobolevH1 I M) :
    toLp cov (smulRight σ w) = lpSmulRight σ (Manifold.SobolevH1.toLp w) := by
  refine Manifold.SobolevH1.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ ?_
  rw [smulRight_ofSmooth]
  refine LpSection.ext _ _ ?_
  filter_upwards [toLp_ofSmooth_ae_eq (cov := cov) (f • σ),
    coeFn_lpSmulRight σ (Manifold.SobolevH1.toLp (Manifold.SobolevH1.ofSmooth f)),
    Manifold.SobolevH1.toLp_ofSmooth_ae_eq f] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, ContMDiffSection.smul_apply]

/-- **Compatibility of `smulRight` with `L²`.** The value of `smulRight σ w` is almost everywhere
equal to `x ↦ w x • σ x`, where `w x` is the value of `w` in `L²(M)`. -/
theorem toLp_smulRight_ae_eq (σ : Cₛ^∞⟮I; F, V⟯) (w : Manifold.SobolevH1 I M) :
    ∀ᵐ x ∂riemannianVolume I M,
      toLp cov (smulRight σ w) x = Manifold.SobolevH1.toLp w x • σ x := by
  rw [toLp_smulRight]
  exact coeFn_lpSmulRight σ _

end SobolevH1

end CovariantDerivative
