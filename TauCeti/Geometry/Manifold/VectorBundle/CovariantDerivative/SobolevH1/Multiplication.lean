/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1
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

* `CovariantDerivative.innerCovariantDerivative_smul_self_le`: the pointwise Leibniz estimate.
* `CovariantDerivative.SobolevH1.smulRight`: multiplication `f ↦ f • σ` as a continuous linear map
  `H¹(M) → H¹(V)`, with `CovariantDerivative.SobolevH1.smulRight_ofSmooth`.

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

section Pointwise

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [VectorBundle ℝ F V] in
/-- **The Leibniz estimate for `|∇(f σ)|²`.** For a function `f` and a section `σ`, both
differentiable at `x`, `|∇(f σ)|² ≤ 2 f² |∇σ|² + 2 ‖grad f‖² |σ|²` at `x`. -/
theorem innerCovariantDerivative_smul_self_le {f : M → ℝ} {σ : Π x : M, V x} {x : M}
    (hf : MDiffAt f x) (hσ : MDiffAt (T% σ) x) :
    cov.innerCovariantDerivative (f • σ) (f • σ) x ≤
      2 * f x ^ 2 * cov.innerCovariantDerivative σ σ x +
        2 * ‖Manifold.mgradient I f x‖ ^ 2 * ‖σ x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [cov.innerCovariantDerivative_eq_sum _ _ x b, cov.innerCovariantDerivative_eq_sum _ _ x b,
    ← b.sum_sq_inner_left]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  -- Along `b i`, `∇(f σ) = f ∇σ + df(b i) σ`, and `‖a + c‖² ≤ 2 ‖a‖² + 2 ‖c‖²`.
  rw [cov.isCovariantDerivativeOnUniv.leibniz_apply hσ hf, Manifold.inner_mgradient,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h := (pow_le_pow_left₀ (norm_nonneg _)
    (norm_add_le (f x • cov σ x (b i)) (mvfderiv I f x (b i) • σ x)) 2).trans add_sq_le
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs] at h
  linarith

end Pointwise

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
  ofSmooth cov ∘ₗ
    { toFun f := f • σ
      map_add' f g := add_smul f g σ
      map_smul' c f := smul_assoc c f σ }

/-- **The `H¹` bound for multiplication with a smooth section.** If `|σ|² ≤ A` and `|∇σ|² ≤ B`
everywhere, then `‖f σ‖²_{H¹(V)} ≤ (3 A + 2 B) ‖f‖²_{H¹(M)}` for every smooth function `f`. -/
private theorem norm_ofSmooth_smul_sq_le {σ : Cₛ^∞⟮I; F, V⟯} {A B : ℝ} (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (hA : ∀ x, ‖σ x‖ ^ 2 ≤ A) (hB : ∀ x, cov.innerCovariantDerivative σ σ x ≤ B)
    (f : C^∞⟮I, M; ℝ⟯) :
    ‖ofSmooth cov (f • σ)‖ ^ 2 ≤ (3 * A + 2 * B) * ‖Manifold.SobolevH1.ofSmooth f‖ ^ 2 := by
  set dV := riemannianVolume I M
  have hf1 : ContMDiff I 𝓘(ℝ) 1 f := f.contMDiff.of_le (by simp)
  have hf2 : Continuous fun x ↦ f x ^ 2 := (map_continuous f).pow 2
  have hg : Continuous fun x ↦ ‖Manifold.mgradient I f x‖ ^ 2 :=
    Manifold.continuous_norm_sq_mgradient hf1
  -- The pointwise bounds on `f σ` and on its covariant derivative.
  have hval (x : M) : ‖(f • σ) x‖ ^ 2 ≤ A * f x ^ 2 := by
    rw [ContMDiffSection.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hA x) (sq_nonneg _)
  have hder (x : M) : cov.innerCovariantDerivative ⇑(f • σ) ⇑(f • σ) x ≤
      2 * B * f x ^ 2 + 2 * A * ‖Manifold.mgradient I f x‖ ^ 2 := by
    rw [ContMDiffSection.coe_smul_contMDiffMap]
    refine (innerCovariantDerivative_smul_self_le ((f.contMDiff x).mdifferentiableAt (by simp))
      (σ.contMDiff.mdifferentiableAt (by simp))).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (hB x) (sq_nonneg (f x)),
      mul_le_mul_of_nonneg_left (hA x) (sq_nonneg ‖Manifold.mgradient I f x‖)]
  -- Integrate them.
  have hint₁ : ∫ x, ‖(f • σ) x‖ ^ 2 ∂dV ≤ ∫ x, A * f x ^ 2 ∂dV :=
    integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
      (continuous_const.mul hf2).integrable_of_compactSpace (.of_forall hval)
  have hint₂ : ∫ x, cov.innerCovariantDerivative ⇑(f • σ) ⇑(f • σ) x ∂dV ≤
      ∫ x, (2 * B * f x ^ 2 + 2 * A * ‖Manifold.mgradient I f x‖ ^ 2) ∂dV :=
    integral_mono_of_nonneg (.of_forall fun x ↦ cov.innerCovariantDerivative_self_nonneg _ x)
      ((continuous_const.mul hf2).add (continuous_const.mul hg)).integrable_of_compactSpace
      (.of_forall hder)
  rw [integral_const_mul] at hint₁
  rw [integral_add (f := fun x ↦ 2 * B * f x ^ 2)
    (g := fun x ↦ 2 * A * ‖Manifold.mgradient I f x‖ ^ 2)
    (continuous_const.mul hf2).integrable_of_compactSpace
    (continuous_const.mul hg).integrable_of_compactSpace, integral_const_mul,
    integral_const_mul] at hint₂
  have hI₁ : 0 ≤ ∫ x, f x ^ 2 ∂dV := integral_nonneg fun x ↦ sq_nonneg _
  have hI₂ : 0 ≤ ∫ x, ‖Manifold.mgradient I f x‖ ^ 2 ∂dV := integral_nonneg fun x ↦ sq_nonneg _
  rw [norm_ofSmooth_sq, Manifold.SobolevH1.norm_ofSmooth_sq]
  nlinarith

/-- **Multiplication with a smooth section is bounded in `H¹`.** For a fixed smooth section `σ`,
the `H¹(V)` norm of `f • σ` is bounded by a multiple of the `H¹(M)` norm of `f`. -/
private theorem exists_norm_smulRightₗ_le (σ : Cₛ^∞⟮I; F, V⟯) :
    ∃ C, ∀ f : C^∞⟮I, M; ℝ⟯,
      ‖smulRightₗ (cov := cov) σ f‖ ≤ C * ‖Manifold.SobolevH1.ofSmooth f‖ := by
  have hσn : Continuous fun x ↦ ‖σ x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using
      σ.contMDiff.continuous.inner_bundle σ.contMDiff.continuous
  -- Bounds on the compact manifold for `|σ|²` and `|∇σ|²`.
  obtain ⟨A₀, hA₀⟩ := (isCompact_range hσn).bddAbove
  obtain ⟨B₀, hB₀⟩ := (isCompact_range
    (cov.contMDiff_innerCovariantDerivative σ.contMDiff σ.contMDiff).continuous).bddAbove
  have hK : 0 ≤ 3 * max A₀ 0 + 2 * max B₀ 0 := by positivity
  refine ⟨Real.sqrt (3 * max A₀ 0 + 2 * max B₀ 0), fun f ↦ ?_⟩
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hK]
  exact norm_ofSmooth_smul_sq_le (le_max_right _ _) (le_max_right _ _)
    (fun x ↦ (hA₀ (Set.mem_range_self x)).trans (le_max_left _ _))
    (fun x ↦ (hB₀ (Set.mem_range_self x)).trans (le_max_left _ _)) f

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

end SobolevH1

end CovariantDerivative
