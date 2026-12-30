/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Independence.Map

/-!
# Independence of noncentral Gaussian quadratic forms

Let `C` be a real covariance matrix, `μ` a mean vector in `EuclideanSpace ℝ ι`, and `A`, `B` real
symmetric matrices. Under `multivariateGaussian μ C`, this file proves Styan's sufficient
condition for the independence of the noncentral quadratic forms `x ↦ ⟪x, A x⟫` and `x ↦ ⟪x, B x⟫`:
they are independent whenever `C * A * C * B * C = 0`, `(C * A * C * B) μ = 0`,
`(C * B * C * A) μ = 0`, and `⟪μ, A C B μ⟫ = 0`.

The same orthogonal-projection argument yields mutual independence of any family of noncentral
quadratic forms whose pairs satisfy these conditions, the `A * C * B = 0` specialization valid for
every mean, and independence of a linear map `x ↦ L x` (or linear functional `x ↦ ⟪a, x⟫`) from
`x ↦ ⟪x, A x⟫` when `L * C * A * C = 0` and `(L * C * A) μ = 0`.

For positive-semidefinite `C` with `K = CFC.sqrt C`, pulling back along `z ↦ μ + K z` expresses
each form as `⟪μ, A μ⟫ + ⟪z, (K A K) z⟫ + 2 ⟪K A μ, z⟫` under `stdGaussian`. The square-root
kernel and zero-product equivalences `CFC.sqrt C * X = 0 ↔ C * X = 0` and
`CFC.sqrt C * M * CFC.sqrt C = 0 ↔ C * M * C = 0` turn the covariance conditions into pairwise
orthogonality of the subspaces `range (K A K) ⊔ ℝ ∙ (K A μ)`, after which
`TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian` gives joint independence.
When `C` is not positive semidefinite, `multivariateGaussian μ C` is `Measure.dirac μ`, so no
positive-semidefiniteness assumption on `C` is needed in the independence statements.

## Main results

* `TauCeti.Probability.iIndepFun_inner_add_inner_stdGaussian`,
  `TauCeti.Probability.indepFun_inner_add_inner_stdGaussian`, and
  `TauCeti.Probability.indepFun_linearMap_inner_add_inner_stdGaussian` — independence under
  `stdGaussian E` on any finite-dimensional real inner product space `E`;
* `TauCeti.Probability.iIndepFun_inner_multivariateGaussian_of_mul_eq_zero`,
  `TauCeti.Probability.indepFun_inner_multivariateGaussian_of_mul_eq_zero`, and
  `TauCeti.Probability.indepFun_inner_multivariateGaussian_of_mul_mul_eq_zero` — joint and pairwise
  independence of noncentral Gaussian quadratic forms;
* `TauCeti.Probability.indepFun_toEuclideanLin_inner_multivariateGaussian_of_mul_eq_zero`,
  `TauCeti.Probability.indepFun_toEuclideanLin_inner_multivariateGaussian_of_mul_mul_eq_zero`, and
  `TauCeti.Probability.indepFun_inner_inner_toEuclideanLin_multivariateGaussian_of_mul_eq_zero` —
  independence of a linear map or linear functional and a noncentral quadratic form;
* `ProbabilityTheory.HasLaw.iIndepFun_inner_multivariateGaussian_of_mul_eq_zero`,
  `ProbabilityTheory.HasLaw.indepFun_inner_multivariateGaussian_of_mul_eq_zero`, and
  `ProbabilityTheory.HasLaw.indepFun_toEuclideanLin_inner_multivariateGaussian_of_mul_eq_zero` —
  `HasLaw` transfers to random vectors on an arbitrary probability space.

## References

* G. P. H. Styan, *Notes on the distribution of quadratic forms in singular normal variables*,
  Technical Report 122, School of Statistics, University of Minnesota, 1969, Section 3, Theorem 5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder RealInnerProductSpace Matrix MatrixOrder

/-! ### Quadratic-plus-linear forms of a standard Gaussian vector -/

namespace TauCeti.Probability

section StdGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonality of the subspaces `range T₁ ⊔ ℝ ∙ b₁` and `range T₂ ⊔ ℝ ∙ b₂` under the four
annihilation conditions. -/
private theorem isOrtho_range_sup_span_singleton {T₁ T₂ : E →ₗ[ℝ] E} (hT₁ : T₁.IsSymmetric)
    (hT₂ : T₂.IsSymmetric) {b₁ b₂ : E} (hTT : T₁ ∘ₗ T₂ = 0) (h1b : T₁ b₂ = 0) (h2b : T₂ b₁ = 0)
    (hbb : ⟪b₁, b₂⟫ = 0) :
    LinearMap.range T₁ ⊔ (ℝ ∙ b₁) ⟂ LinearMap.range T₂ ⊔ (ℝ ∙ b₂) := by
  rw [Submodule.isOrtho_sup_left, Submodule.isOrtho_sup_right, Submodule.isOrtho_sup_right]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le, hT₁.orthogonal_range]
    exact LinearMap.range_le_ker_iff.mpr hTT
  · rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le, hT₁.orthogonal_range]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr h1b
  · rw [Submodule.isOrtho_iff_le, hT₂.orthogonal_range]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr h2b
  · simpa only [Submodule.isOrtho_span, Set.mem_singleton_iff, forall_eq] using hbb

/-- A quadratic-plus-linear form `z ↦ ⟪z, T z⟫ + ⟪b, z⟫` with symmetric `T` factors through the
orthogonal projection onto any subspace containing `range T` and `b`. -/
private theorem inner_apply_add_inner_eq_orthogonalProjectionOnto {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {b : E} {U : Submodule ℝ E}
    [U.HasOrthogonalProjection] (hTU : LinearMap.range T ≤ U) (hbU : b ∈ U)
    (z : E) :
    ⟪z, T z⟫ + ⟪b, z⟫ =
      ⟪(U.orthogonalProjectionOnto z : E), T (U.orthogonalProjectionOnto z : E)⟫ +
        ⟪b, (U.orthogonalProjectionOnto z : E)⟫ := by
  have h1 (w : E) : U.starProjection (T w) = T w :=
    U.starProjection_eq_self_iff.mpr (hTU ⟨w, rfl⟩)
  have hq : ⟪z, T z⟫ = ⟪U.starProjection z, T (U.starProjection z)⟫ := by
    calc ⟪z, T z⟫
        = ⟪z, U.starProjection (T z)⟫ := by rw [h1]
      _ = ⟪U.starProjection z, T z⟫ := (U.inner_starProjection_left_eq_right z (T z)).symm
      _ = ⟪T (U.starProjection z), z⟫ := (hT (U.starProjection z) z).symm
      _ = ⟪U.starProjection (T (U.starProjection z)), z⟫ := by rw [h1]
      _ = ⟪T (U.starProjection z), U.starProjection z⟫ :=
            U.inner_starProjection_left_eq_right (T (U.starProjection z)) z
      _ = ⟪U.starProjection z, T (U.starProjection z)⟫ := hT _ _
  have hl : ⟪b, z⟫ = ⟪b, U.starProjection z⟫ := by
    rw [← U.inner_starProjection_left_eq_right b z, U.starProjection_eq_self_iff.mpr hbU]
  simp only [← Submodule.starProjection_apply, hq, hl]

variable [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

/-- Measurability of `y ↦ ⟪y, T y⟫ + ⟪b, y⟫` restricted to a subspace `U`. -/
private theorem measurable_inner_add_inner (T : E →ₗ[ℝ] E) (b : E) (U : Submodule ℝ E) :
    Measurable (fun y : U ↦ ⟪(y : E), T y⟫ + ⟪b, (y : E)⟫) :=
  ((continuous_subtypeVal.inner
    ((LinearMap.continuous_of_finiteDimensional T).comp continuous_subtypeVal)).add
    (continuous_const.inner continuous_subtypeVal)).measurable

/-- **Joint independence of quadratic-plus-linear forms of a standard Gaussian vector.** For any
family of symmetric linear maps `T i` and vectors `b i` on a finite-dimensional real inner product
space `E`, if `T i ∘ₗ T j = 0`, `T i (b j) = 0`, and `⟪b i, b j⟫ = 0` for all `i ≠ j`, then the
forms `z ↦ ⟪z, T i z⟫ + ⟪b i, z⟫` are mutually independent under `stdGaussian E`. -/
theorem iIndepFun_inner_add_inner_stdGaussian {κ : Type*} {T : κ → E →ₗ[ℝ] E}
    (hT : ∀ i, (T i).IsSymmetric) (b : κ → E) (hTT : Pairwise fun i j ↦ T i ∘ₗ T j = 0)
    (hTb : Pairwise fun i j ↦ T i (b j) = 0) (hbb : Pairwise fun i j ↦ ⟪b i, b j⟫ = 0) :
    iIndepFun (fun i z ↦ ⟪z, T i z⟫ + ⟪b i, z⟫) (stdGaussian E) := by
  let U : κ → Submodule ℝ E := fun i ↦ LinearMap.range (T i) ⊔ (ℝ ∙ b i)
  have hU : Pairwise fun i j ↦ U i ⟂ U j := fun _ _ hij ↦
    isOrtho_range_sup_span_singleton (hT _) (hT _) (hTT hij) (hTb hij) (hTb hij.symm) (hbb hij)
  have hcomp := (iIndepFun_orthogonalProjectionOnto_stdGaussian U hU).comp
    (fun i (y : U i) ↦ ⟪(y : E), T i y⟫ + ⟪b i, (y : E)⟫)
    (fun i ↦ measurable_inner_add_inner (T i) (b i) (U i))
  convert hcomp using 1
  funext i z
  exact inner_apply_add_inner_eq_orthogonalProjectionOnto (hT i) le_sup_left
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (b i))) z

/-- **Independence of two quadratic-plus-linear forms of a standard Gaussian vector.** For symmetric
`T₁`, `T₂` and vectors `b₁`, `b₂` on `E`, if `T₁ ∘ₗ T₂ = 0`, `T₁ b₂ = 0`, `T₂ b₁ = 0`, and
`⟪b₁, b₂⟫ = 0`, then `z ↦ ⟪z, T₁ z⟫ + ⟪b₁, z⟫` and `z ↦ ⟪z, T₂ z⟫ + ⟪b₂, z⟫` are independent
under `stdGaussian E`. -/
theorem indepFun_inner_add_inner_stdGaussian {T₁ T₂ : E →ₗ[ℝ] E} (hT₁ : T₁.IsSymmetric)
    (hT₂ : T₂.IsSymmetric) (b₁ b₂ : E) (hTT : T₁ ∘ₗ T₂ = 0) (h1b : T₁ b₂ = 0) (h2b : T₂ b₁ = 0)
    (hbb : ⟪b₁, b₂⟫ = 0) :
    IndepFun (fun z ↦ ⟪z, T₁ z⟫ + ⟪b₁, z⟫) (fun z ↦ ⟪z, T₂ z⟫ + ⟪b₂, z⟫) (stdGaussian E) := by
  let T := fun i : Bool ↦ if i then T₂ else T₁
  let b := fun i : Bool ↦ if i then b₂ else b₁
  have hs : ∀ i, (T i).IsSymmetric := by rintro (_ | _) <;> assumption
  have hrev : T₂ ∘ₗ T₁ = 0 := by
    have h := congrArg LinearMap.adjoint hTT
    simpa only [LinearMap.adjoint_comp, hT₁.adjoint_eq, hT₂.adjoint_eq, map_zero] using h
  have ht : Pairwise fun i j ↦ T i ∘ₗ T j = 0 := by
    rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | exact hTT | exact hrev
  have hu : Pairwise fun i j ↦ T i (b j) = 0 := by
    rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | exact h1b | exact h2b
  have hv : Pairwise fun i j ↦ ⟪b i, b j⟫ = 0 := by
    rintro (_ | _) (_ | _) h
    · exact (h rfl).elim
    · exact hbb
    · exact (real_inner_comm _ _).trans hbb
    · exact (h rfl).elim
  exact (iIndepFun_inner_add_inner_stdGaussian hs b ht hu hv).indepFun
    (i := false) (j := true) (by decide)

/-- **Independence of a linear map and a quadratic-plus-linear form of a standard Gaussian vector.**
For a linear map `L : E →ₗ[ℝ] F`, a symmetric operator `T : E →ₗ[ℝ] E`, and a vector `b : E`, if
`L ∘ₗ T = 0` and `L b = 0`, then `L` and `z ↦ ⟪z, T z⟫ + ⟪b, z⟫` are independent under
`stdGaussian E`. -/
theorem indepFun_linearMap_inner_add_inner_stdGaussian {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (b : E) (hLT : L ∘ₗ T = 0)
    (hLb : L b = 0) :
    IndepFun (fun z ↦ L z) (fun z ↦ ⟪z, T z⟫ + ⟪b, z⟫) (stdGaussian E) := by
  let U₁ := (LinearMap.ker L)ᗮ
  let U₂ : Submodule ℝ E := LinearMap.range T ⊔ (ℝ ∙ b)
  have hU : U₁ ⟂ U₂ := by
    apply Submodule.IsOrtho.symm
    rw [Submodule.isOrtho_iff_le, show U₁ᗮ = LinearMap.ker L from
      Submodule.orthogonal_orthogonal _]
    exact sup_le (LinearMap.range_le_ker_iff.mpr hLT)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hLb)
  have hLproj (z : E) : L (U₁.orthogonalProjectionOnto z : E) = L z := by
    have h := U₁.sub_starProjection_mem_orthogonal z
    rw [show U₁ᗮ = LinearMap.ker L from Submodule.orthogonal_orthogonal _,
      LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h.symm
  have hcomp := ((HasLaw.id (μ := stdGaussian E)).indepFun_orthogonalProjectionOnto_stdGaussian
    hU).comp ((LinearMap.continuous_of_finiteDimensional L).comp continuous_subtypeVal).measurable
    (measurable_inner_add_inner T b U₂)
  convert hcomp using 1 <;> funext z
  · exact (hLproj z).symm
  · exact inner_apply_add_inner_eq_orthogonalProjectionOnto hT le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)) z

end StdGaussian

/-! ### Noncentral multivariate Gaussian quadratic forms -/

section MultivariateGaussian

open scoped Classical in
/-- Combine two successive square-root factors between rectangular matrices. -/
private theorem mul_sqrt_mul_sqrt_mul {ι κ ν : Type*} [Fintype ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (X : Matrix κ ι ℝ) (Y : Matrix ι ν ℝ) :
    X * CFC.sqrt C * (CFC.sqrt C * Y) = X * C * Y := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc X, CFC.sqrt_mul_sqrt_self C hC.nonneg]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `C * A * C * B * C = 0` implies
`(√C * A * √C) ∘ₗ (√C * B * √C) = 0`. -/
private theorem toEuclideanLin_sqrt_sandwich_comp_eq_zero {C A B : Matrix ι ι ℝ}
    (h : C * A * C * B * C = 0) :
    (CFC.sqrt C * A * CFC.sqrt C).toEuclideanLin ∘ₗ
        (CFC.sqrt C * B * CFC.sqrt C).toEuclideanLin = 0 := by
  by_cases hC : 0 ≤ C
  swap
  · simp [CFC.sqrt_of_not_nonneg hC]
  have hC := Matrix.nonneg_iff_posSemidef.mp hC
  have hmul : (CFC.sqrt C * A * CFC.sqrt C) * (CFC.sqrt C * B * CFC.sqrt C) = 0 := by
    have hre : (CFC.sqrt C * A * CFC.sqrt C) * (CFC.sqrt C * B * CFC.sqrt C) =
        CFC.sqrt C * (A * C * B) * CFC.sqrt C := by
      rw [← Matrix.mul_assoc _ (CFC.sqrt C * B), mul_sqrt_mul_sqrt_mul hC]
      simp only [Matrix.mul_assoc]
    rw [hre, hC.sqrt_mul_mul_sqrt_eq_zero_iff]
    simpa only [Matrix.mul_assoc] using h
  rw [← Matrix.toLpLin_mul_same, hmul, map_zero]

/-- `(C * A * C * B) μ = 0` implies
`(√C * A * √C) (2 • (√C * B) μ) = 0`. -/
private theorem toEuclideanLin_sqrt_sandwich_apply_eq_zero {C A B : Matrix ι ι ℝ}
    {μ : EuclideanSpace ℝ ι} (h : (C * A * C * B).toEuclideanLin μ = 0) :
    (CFC.sqrt C * A * CFC.sqrt C).toEuclideanLin ((2 : ℝ) • (CFC.sqrt C * B).toEuclideanLin μ) =
      0 := by
  by_cases hC : 0 ≤ C
  swap
  · simp [CFC.sqrt_of_not_nonneg hC]
  have hC := Matrix.nonneg_iff_posSemidef.mp hC
  rw [map_smul, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hre : (CFC.sqrt C * A * CFC.sqrt C) * (CFC.sqrt C * B) = CFC.sqrt C * (A * C * B) := by
    rw [mul_sqrt_mul_sqrt_mul hC]
    simp only [Matrix.mul_assoc]
  rw [hre, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    (hC.toEuclideanLin_sqrt_eq_zero_iff _).mpr ?_, smul_zero]
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  simpa only [Matrix.mul_assoc] using h

/-- For symmetric `A`, `⟪μ, (A * C * B) μ⟫ = 0` implies
`⟪2 • (√C * A) μ, 2 • (√C * B) μ⟫ = 0`. -/
private theorem inner_two_smul_sqrt_mul_eq_zero {C A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {μ : EuclideanSpace ℝ ι} (h : ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0) :
    ⟪(2 : ℝ) • (CFC.sqrt C * A).toEuclideanLin μ, (2 : ℝ) • (CFC.sqrt C * B).toEuclideanLin μ⟫ =
      0 := by
  by_cases hC : 0 ≤ C
  swap
  · simp [CFC.sqrt_of_not_nonneg hC]
  have hC := Matrix.nonneg_iff_posSemidef.mp hC
  have hK := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  rw [real_inner_smul_left, real_inner_smul_right, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, Matrix.conjTranspose_mul, hA.eq, hK.eq]
  rw [mul_sqrt_mul_sqrt_mul hC, h, mul_zero, mul_zero]

/-- **Joint independence of a family of noncentral Gaussian quadratic forms.** Under
`multivariateGaussian μ C`, the quadratic forms `x ↦ ⟪x, (A i) x⟫` of real symmetric matrices
`A i` are mutually independent whenever, for all `i ≠ j`, `C * A i * C * A j * C = 0`,
`(C * A i * C * A j) μ = 0`, and `⟪μ, (A i * C * A j) μ⟫ = 0`.

No hypothesis on `C` is needed: when `C` is not positive semidefinite, `multivariateGaussian μ C`
is the Dirac measure at `μ`, under which any family of measurable functions is independent. -/
theorem iIndepFun_inner_multivariateGaussian_of_mul_eq_zero {κ : Type*} {C : Matrix ι ι ℝ}
    {A : κ → Matrix ι ι ℝ} (hA : ∀ i, (A i).IsHermitian) (μ : EuclideanSpace ℝ ι)
    (h₁ : Pairwise fun i j ↦ C * A i * C * A j * C = 0)
    (h₂ : Pairwise fun i j ↦ (C * A i * C * A j).toEuclideanLin μ = 0)
    (h₃ : Pairwise fun i j ↦ ⟪μ, (A i * C * A j).toEuclideanLin μ⟫ = 0) :
    iIndepFun (fun i x ↦ ⟪x, (A i).toEuclideanLin x⟫) (multivariateGaussian μ C) := by
  have hind := (iIndepFun_inner_add_inner_stdGaussian
    (fun i ↦ Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_sqrt_mul_mul_sqrt C (hA i)))
    (fun i ↦ (2 : ℝ) • (CFC.sqrt C * A i).toEuclideanLin μ)
    (fun _ _ hij ↦ toEuclideanLin_sqrt_sandwich_comp_eq_zero (h₁ hij))
    (fun _ _ hij ↦ toEuclideanLin_sqrt_sandwich_apply_eq_zero (h₂ hij))
    (fun i _ hij ↦ inner_two_smul_sqrt_mul_eq_zero (hA i) (h₃ hij))).comp
    (fun i (r : ℝ) ↦ ⟪μ, (A i).toEuclideanLin μ⟫ + r) (fun _ ↦ by fun_prop)
  rw [multivariateGaussian, iIndepFun_map_iff_comp (by fun_prop) (fun _ ↦ by fun_prop)]
  convert hind using 1
  funext i z
  simpa only [Function.comp_apply, (hA i).eq, Matrix.mul_add, map_add,
    LinearMap.add_apply, two_smul] using
    Matrix.inner_toEuclideanLin_add_toEuclideanCLM_sqrt C (A i) μ z

/-- **Independence of two noncentral Gaussian quadratic forms.** Under `multivariateGaussian μ C`,
the quadratic forms `x ↦ ⟪x, A x⟫` and `x ↦ ⟪x, B x⟫` of real symmetric matrices `A` and `B` are
independent if `C * A * C * B * C = 0`, `(C * A * C * B) μ = 0`, `(C * B * C * A) μ = 0`, and
`⟪μ, (A * C * B) μ⟫ = 0`.

No hypothesis on `C` is needed: when `C` is not positive semidefinite, `multivariateGaussian μ C`
is the Dirac measure at `μ`, under which any pair of measurable functions is independent. -/
theorem indepFun_inner_multivariateGaussian_of_mul_eq_zero {C A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (μ : EuclideanSpace ℝ ι)
    (h₁ : C * A * C * B * C = 0) (h₂ : (C * A * C * B).toEuclideanLin μ = 0)
    (h₃ : (C * B * C * A).toEuclideanLin μ = 0) (h₄ : ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0) :
    IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
      (multivariateGaussian μ C) := by
  have hind := (indepFun_inner_add_inner_stdGaussian
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_sqrt_mul_mul_sqrt C hA))
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_sqrt_mul_mul_sqrt C hB))
    ((2 : ℝ) • (CFC.sqrt C * A).toEuclideanLin μ)
    ((2 : ℝ) • (CFC.sqrt C * B).toEuclideanLin μ)
    (toEuclideanLin_sqrt_sandwich_comp_eq_zero h₁)
    (toEuclideanLin_sqrt_sandwich_apply_eq_zero h₂)
    (toEuclideanLin_sqrt_sandwich_apply_eq_zero h₃)
    (inner_two_smul_sqrt_mul_eq_zero hA h₄)).comp
    (by fun_prop : Measurable fun r ↦ ⟪μ, A.toEuclideanLin μ⟫ + r)
    (by fun_prop : Measurable fun r ↦ ⟪μ, B.toEuclideanLin μ⟫ + r)
  rw [multivariateGaussian, indepFun_map_iff_comp (by fun_prop) (by fun_prop) (by fun_prop)]
  convert hind using 1 <;> funext z
  · simpa only [Function.comp_apply, hA.eq, Matrix.mul_add, map_add,
      LinearMap.add_apply, two_smul] using
      Matrix.inner_toEuclideanLin_add_toEuclideanCLM_sqrt C A μ z
  · simpa only [Function.comp_apply, hB.eq, Matrix.mul_add, map_add,
      LinearMap.add_apply, two_smul] using
      Matrix.inner_toEuclideanLin_add_toEuclideanCLM_sqrt C B μ z

/-- If `A` and `B` are real symmetric and `A * C * B = 0`, then `x ↦ ⟪x, A x⟫` and `x ↦ ⟪x, B x⟫`
are independent under `multivariateGaussian μ C` for every mean `μ` and every matrix `C`. -/
theorem indepFun_inner_multivariateGaussian_of_mul_mul_eq_zero {C A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (μ : EuclideanSpace ℝ ι) (hACB : A * C * B = 0) :
    IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
      (multivariateGaussian μ C) := by
  by_cases hC : C.PosSemidef
  swap
  · rw [multivariateGaussian_of_not_posSemidef μ hC]
    exact (indepFun_const_left _ _).congr (ae_eq_dirac _).symm Filter.EventuallyEq.rfl
  have hBCA : B * C * A = 0 := by
    have hct := congrArg Matrix.conjTranspose hACB
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hC.isHermitian.eq, hA.eq,
      hB.eq, Matrix.mul_assoc] using hct
  refine indepFun_inner_multivariateGaussian_of_mul_eq_zero hA hB μ
    (by rw [Matrix.mul_assoc C A C, Matrix.mul_assoc C (A * C) B, hACB]; simp)
    (by rw [Matrix.mul_assoc C A C, Matrix.mul_assoc C (A * C) B, hACB]; simp)
    (by rw [Matrix.mul_assoc C B C, Matrix.mul_assoc C (B * C) A, hBCA]; simp)
    (by rw [hACB]; simp)

/-- **Independence of a linear map and a noncentral Gaussian quadratic form.** Under
`multivariateGaussian μ C`, the linear image `x ↦ L x` and the quadratic form `x ↦ ⟪x, A x⟫` of a
real symmetric matrix `A` are independent if `L * C * A * C = 0` and `(L * C * A) μ = 0`. -/
theorem indepFun_toEuclideanLin_inner_multivariateGaussian_of_mul_eq_zero {κ : Type*} [Finite κ]
    {C A : Matrix ι ι ℝ} (hA : A.IsHermitian) (L : Matrix κ ι ℝ) (μ : EuclideanSpace ℝ ι)
    (h₁ : L * C * A * C = 0) (h₂ : (L * C * A).toEuclideanLin μ = 0) :
    IndepFun (fun x ↦ L.toEuclideanLin x) (fun x ↦ ⟪x, A.toEuclideanLin x⟫)
      (multivariateGaussian μ C) := by
  classical
  let _ := Fintype.ofFinite κ
  by_cases hC : C.PosSemidef
  swap
  · rw [multivariateGaussian_of_not_posSemidef μ hC]
    exact (indepFun_const_left _ _).congr (ae_eq_dirac _).symm Filter.EventuallyEq.rfl
  have hLT : (L * CFC.sqrt C).toEuclideanLin ∘ₗ
      (CFC.sqrt C * A * CFC.sqrt C).toEuclideanLin = 0 := by
    rw [← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc _ (CFC.sqrt C * A),
      mul_sqrt_mul_sqrt_mul hC, (hC.mul_sqrt_eq_zero_iff _).mpr h₁, map_zero]
  have hLb : (L * CFC.sqrt C).toEuclideanLin
      ((2 : ℝ) • (CFC.sqrt C * A).toEuclideanLin μ) = 0 := by
    rw [map_smul, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      mul_sqrt_mul_sqrt_mul hC, h₂, smul_zero]
  have hind := (indepFun_linearMap_inner_add_inner_stdGaussian
    (L * CFC.sqrt C).toEuclideanLin
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_sqrt_mul_mul_sqrt C hA))
    ((2 : ℝ) • (CFC.sqrt C * A).toEuclideanLin μ) hLT hLb).comp
    (by fun_prop : Measurable fun y ↦ L.toEuclideanLin μ + y)
    (by fun_prop : Measurable fun r ↦ ⟪μ, A.toEuclideanLin μ⟫ + r)
  rw [multivariateGaussian, indepFun_map_iff_comp (by fun_prop) (by fun_prop) (by fun_prop)]
  convert hind using 1 <;> funext z
  · simp only [Function.comp_apply, map_add, Matrix.toEuclideanCLM_apply, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same]
  · simpa only [Function.comp_apply, hA.eq, Matrix.mul_add, map_add,
      LinearMap.add_apply, two_smul] using
      Matrix.inner_toEuclideanLin_add_toEuclideanCLM_sqrt C A μ z

/-- If `A` is real symmetric and `L * C * A = 0`, then `x ↦ L x` and `x ↦ ⟪x, A x⟫` are
independent under `multivariateGaussian μ C` for every mean `μ` and every matrix `C`. -/
theorem indepFun_toEuclideanLin_inner_multivariateGaussian_of_mul_mul_eq_zero {κ : Type*} [Finite κ]
    {C A : Matrix ι ι ℝ} (hA : A.IsHermitian) (L : Matrix κ ι ℝ) (μ : EuclideanSpace ℝ ι)
    (hLCA : L * C * A = 0) :
    IndepFun (fun x ↦ L.toEuclideanLin x) (fun x ↦ ⟪x, A.toEuclideanLin x⟫)
      (multivariateGaussian μ C) :=
  indepFun_toEuclideanLin_inner_multivariateGaussian_of_mul_eq_zero hA L μ
    (by rw [hLCA, Matrix.zero_mul]) (by rw [hLCA, map_zero, LinearMap.zero_apply])

/-- **Independence of a linear functional and a noncentral Gaussian quadratic form.** Under
`multivariateGaussian μ C`, `x ↦ ⟪a, x⟫` and `x ↦ ⟪x, A x⟫` (with `A` symmetric) are independent
if `(C * A * C) a = 0` and `⟪a, (C * A) μ⟫ = 0`. -/
theorem indepFun_inner_inner_toEuclideanLin_multivariateGaussian_of_mul_eq_zero {C A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (a μ : EuclideanSpace ℝ ι) (h₁ : (C * A * C).toEuclideanLin a = 0)
    (h₂ : ⟪a, (C * A).toEuclideanLin μ⟫ = 0) :
    IndepFun (fun x ↦ ⟪a, x⟫) (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (multivariateGaussian μ C) := by
  by_cases hC : C.PosSemidef
  swap
  · rw [multivariateGaussian_of_not_posSemidef μ hC]
    exact (indepFun_const_left _ _).congr (ae_eq_dirac _).symm Filter.EventuallyEq.rfl
  let L : Matrix (Fin 1) ι ℝ := Matrix.of fun _ j ↦ a j
  have hL (x : EuclideanSpace ℝ ι) : L.toEuclideanLin x 0 = ⟪a, x⟫ := by
    simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have hL1 : L * C * A * C = 0 := by
    have hsym : (C * A * C).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hC.isHermitian.eq, hA.eq, Matrix.mul_assoc]
    rw [Matrix.mul_assoc L C A, Matrix.mul_assoc L (C * A) C]
    ext i j
    fin_cases i
    have hj := congrArg (fun v : EuclideanSpace ℝ ι ↦ v j) h₁
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.zero_apply,
      WithLp.ofLp_toLp] at hj
    rw [Matrix.mul_apply]
    simp only [L, Matrix.of_apply, Matrix.zero_apply]
    simpa [mul_comm, ← hsym.apply j] using hj
  have hL2 : (L * C * A).toEuclideanLin μ = 0 := by
    rw [Matrix.mul_assoc L C A, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    ext i; fin_cases i
    simpa [Matrix.toEuclideanLin] using (hL ((C * A).toEuclideanLin μ)).trans h₂
  have hind := (indepFun_toEuclideanLin_inner_multivariateGaussian_of_mul_eq_zero hA L μ hL1
    hL2).comp (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) measurable_id
  convert hind using 1
  · funext x; exact (hL x).symm
  · rfl

end MultivariateGaussian

end TauCeti.Probability

/-! ### `HasLaw` transfer to random vectors -/

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
variable {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}

/-- Joint independence of a family of quadratic forms of a random vector with law
`multivariateGaussian μ C`. -/
theorem iIndepFun_inner_multivariateGaussian_of_mul_eq_zero {κ : Type*}
    (hX : HasLaw X (multivariateGaussian μ C) P) {A : κ → Matrix ι ι ℝ}
    (hA : ∀ i, (A i).IsHermitian) (h₁ : Pairwise fun i j ↦ C * A i * C * A j * C = 0)
    (h₂ : Pairwise fun i j ↦ (C * A i * C * A j).toEuclideanLin μ = 0)
    (h₃ : Pairwise fun i j ↦ ⟪μ, (A i * C * A j).toEuclideanLin μ⟫ = 0) :
    iIndepFun (fun i ω ↦ ⟪X ω, (A i).toEuclideanLin (X ω)⟫) P := by
  have hind := TauCeti.Probability.iIndepFun_inner_multivariateGaussian_of_mul_eq_zero hA μ h₁ h₂ h₃
  rw [← hX.map_eq] at hind
  exact (iIndepFun_map_iff_comp hX.aemeasurable (fun _ ↦ by fun_prop)).mp hind

/-- Independence of two quadratic forms of a random vector with law `multivariateGaussian μ C`. -/
theorem indepFun_inner_multivariateGaussian_of_mul_eq_zero
    (hX : HasLaw X (multivariateGaussian μ C) P) {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h₁ : C * A * C * B * C = 0) (h₂ : (C * A * C * B).toEuclideanLin μ = 0)
    (h₃ : (C * B * C * A).toEuclideanLin μ = 0) (h₄ : ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0) :
    IndepFun (fun ω ↦ ⟪X ω, A.toEuclideanLin (X ω)⟫) (fun ω ↦ ⟪X ω, B.toEuclideanLin (X ω)⟫) P := by
  have hind := TauCeti.Probability.indepFun_inner_multivariateGaussian_of_mul_eq_zero
    hA hB μ h₁ h₂ h₃ h₄
  rw [← hX.map_eq] at hind
  exact (indepFun_map_iff_comp hX.aemeasurable (by fun_prop) (by fun_prop)).mp hind

/-- Independence of a linear image and a quadratic form of a random vector with law
`multivariateGaussian μ C`. -/
theorem indepFun_toEuclideanLin_inner_multivariateGaussian_of_mul_eq_zero {κ : Type*} [Finite κ]
    (hX : HasLaw X (multivariateGaussian μ C) P) {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (L : Matrix κ ι ℝ) (h₁ : L * C * A * C = 0) (h₂ : (L * C * A).toEuclideanLin μ = 0) :
    IndepFun (fun ω ↦ L.toEuclideanLin (X ω)) (fun ω ↦ ⟪X ω, A.toEuclideanLin (X ω)⟫) P := by
  classical
  let _ := Fintype.ofFinite κ
  have hind := TauCeti.Probability.indepFun_toEuclideanLin_inner_multivariateGaussian_of_mul_eq_zero
    hA L μ h₁ h₂
  rw [← hX.map_eq] at hind
  exact (indepFun_map_iff_comp hX.aemeasurable (by fun_prop) (by fun_prop)).mp hind

end ProbabilityTheory.HasLaw
