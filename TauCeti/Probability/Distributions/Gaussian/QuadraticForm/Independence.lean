/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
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

* `Matrix.PosSemidef.toEuclideanLin_sqrt_eq_zero_iff`, `Matrix.PosSemidef.ker_toEuclideanLin_sqrt`,
  `Matrix.PosSemidef.sqrt_mul_eq_zero_iff`, `Matrix.PosSemidef.mul_sqrt_eq_zero_iff`, and
  `Matrix.PosSemidef.sqrt_mul_mul_sqrt_eq_zero_iff` — kernel and zero-product equivalences for
  `CFC.sqrt C`;
* `TauCeti.Probability.iIndepFun_quadratic_linear_stdGaussian`,
  `TauCeti.Probability.indepFun_quadratic_linear_stdGaussian`, and
  `TauCeti.Probability.indepFun_linear_quadratic_linear_stdGaussian` — independence under
  `stdGaussian E` on any finite-dimensional real inner product space `E`;
* `TauCeti.Probability.iIndepFun_inner_multivariateGaussian_of_mul_eq_zero`,
  `TauCeti.Probability.indepFun_inner_multivariateGaussian_of_mul_eq_zero`, and
  `TauCeti.Probability.indepFun_inner_multivariateGaussian_of_mul_mul_eq_zero` — joint and pairwise
  independence of noncentral Gaussian quadratic forms;
* `TauCeti.Probability.indepFun_toEuclideanLin_inner_multivariateGaussian_of_mul_eq_zero`,
  `TauCeti.Probability.indepFun_toEuclideanLin_inner_multivariateGaussian_of_mul_mul_eq_zero`, and
  `TauCeti.Probability.indepFun_inner_left_inner_multivariateGaussian_of_mul_eq_zero` —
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

/-! ### Square-root kernel and zero-product equivalences -/

namespace Matrix.PosSemidef

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- A vector lies in the kernel of the square root of a positive-semidefinite matrix if and only if
it lies in the kernel of the matrix itself. -/
theorem toEuclideanLin_sqrt_eq_zero_iff [DecidableEq ι] {C : Matrix ι ι 𝕜} (hC : C.PosSemidef)
    (v : EuclideanSpace 𝕜 ι) :
    (CFC.sqrt C).toEuclideanLin v = 0 ↔ C.toEuclideanLin v = 0 := by
  have hsq : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hK : (CFC.sqrt C).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← hsq, Matrix.toLpLin_mul_same, LinearMap.comp_apply, h, map_zero]
  · refine inner_self_eq_zero (𝕜 := 𝕜).mp ?_
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hK.eq,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hsq, h, inner_zero_right]

/-- The Euclidean linear map of a positive-semidefinite matrix and that of its square root have the
same kernel. -/
@[simp]
theorem ker_toEuclideanLin_sqrt [DecidableEq ι] {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) :
    LinearMap.ker (CFC.sqrt C).toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
  ext v
  exact hC.toEuclideanLin_sqrt_eq_zero_iff v

open scoped Classical in
/-- Left multiplication by the square root of a positive-semidefinite matrix vanishes if and only
if left multiplication by the matrix itself vanishes. -/
theorem sqrt_mul_eq_zero_iff {κ : Type*} {C : Matrix ι ι 𝕜} (hC : C.PosSemidef)
    (X : Matrix ι κ 𝕜) :
    CFC.sqrt C * X = 0 ↔ C * X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← CFC.sqrt_mul_sqrt_self C hC.nonneg, Matrix.mul_assoc, h, Matrix.mul_zero]
  · ext i j
    have hcol : C.toEuclideanLin (WithLp.toLp 2 (X.col j)) = 0 := by
      ext r
      have hr := congrFun (congrFun h r) j
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.col, dotProduct, Matrix.mul_apply] using hr
    have hKcol := congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v i)
      ((hC.toEuclideanLin_sqrt_eq_zero_iff (WithLp.toLp 2 (X.col j))).mpr hcol)
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.col, dotProduct, Matrix.mul_apply] using
      hKcol

open scoped Classical in
/-- Right multiplication by the square root of a positive-semidefinite matrix vanishes if and only
if right multiplication by the matrix itself vanishes. -/
theorem mul_sqrt_eq_zero_iff {κ : Type*} {C : Matrix ι ι 𝕜} (hC : C.PosSemidef)
    (X : Matrix κ ι 𝕜) :
    X * CFC.sqrt C = 0 ↔ X * C = 0 := by
  have hK : (CFC.sqrt C).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  rw [← Matrix.conjTranspose_eq_zero, ← Matrix.conjTranspose_eq_zero (M := X * C),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hK.eq, hC.isHermitian.eq,
    hC.sqrt_mul_eq_zero_iff]

open scoped Classical in
/-- Sandwiching any matrix `M` between copies of `CFC.sqrt C` vanishes if and only if sandwiching
`M` between copies of `C` vanishes, for positive-semidefinite `C`. -/
theorem sqrt_mul_mul_sqrt_eq_zero_iff {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) (M : Matrix ι ι 𝕜) :
    CFC.sqrt C * M * CFC.sqrt C = 0 ↔ C * M * C = 0 := by
  rw [Matrix.mul_assoc, hC.sqrt_mul_eq_zero_iff, ← Matrix.mul_assoc, hC.mul_sqrt_eq_zero_iff]

end Matrix.PosSemidef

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
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  obtain ⟨_, ⟨u, rfl⟩, _, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨_, ⟨v, rfl⟩, _, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
  have h1 : ⟪T₁ u, T₂ v⟫ = 0 := by
    rw [hT₁ u (T₂ v), ← LinearMap.comp_apply, hTT, LinearMap.zero_apply, inner_zero_right]
  have h2 : ⟪T₁ u, b₂⟫ = 0 := by rw [hT₁ u b₂, h1b, inner_zero_right]
  have h3 : ⟪b₁, T₂ v⟫ = 0 := by rw [← hT₂ b₁ v, h2b, inner_zero_left]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h1, h2, h3, hbb, mul_zero, add_zero]

variable [FiniteDimensional ℝ E]

/-- A quadratic-plus-linear form `z ↦ ⟪z, T z⟫ + ⟪b, z⟫` with symmetric `T` factors through the
orthogonal projection onto any subspace containing `range T` and `b`. -/
private theorem inner_apply_add_inner_eq_orthogonalProjectionOnto {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {b : E} {U : Submodule ℝ E} (hTU : LinearMap.range T ≤ U) (hbU : b ∈ U)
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

variable [MeasurableSpace E] [BorelSpace E]

/-- Continuity and measurability of `y ↦ ⟪y, T y⟫ + ⟪b, y⟫` restricted to a subspace `U`. -/
private theorem measurable_quadratic_linear (T : E →ₗ[ℝ] E) (b : E) (U : Submodule ℝ E) :
    Measurable (fun y : U ↦ ⟪(y : E), T y⟫ + ⟪b, (y : E)⟫) :=
  ((continuous_subtypeVal.inner
    ((LinearMap.continuous_of_finiteDimensional T).comp continuous_subtypeVal)).add
    (continuous_const.inner continuous_subtypeVal)).measurable

/-- **Joint independence of quadratic-plus-linear forms of a standard Gaussian vector.** For any
family of symmetric linear maps `T i` and vectors `b i` on a finite-dimensional real inner product
space `E`, if `T i ∘ₗ T j = 0`, `T i (b j) = 0`, and `⟪b i, b j⟫ = 0` for all `i ≠ j`, then the
forms `z ↦ ⟪z, T i z⟫ + ⟪b i, z⟫` are mutually independent under `stdGaussian E`. -/
theorem iIndepFun_quadratic_linear_stdGaussian {κ : Type*} {T : κ → E →ₗ[ℝ] E}
    (hT : ∀ i, (T i).IsSymmetric) (b : κ → E) (hTT : Pairwise fun i j ↦ T i ∘ₗ T j = 0)
    (hTb : Pairwise fun i j ↦ T i (b j) = 0) (hbb : Pairwise fun i j ↦ ⟪b i, b j⟫ = 0) :
    iIndepFun (fun i z ↦ ⟪z, T i z⟫ + ⟪b i, z⟫) (stdGaussian E) := by
  let U : κ → Submodule ℝ E := fun i ↦ LinearMap.range (T i) ⊔ (ℝ ∙ b i)
  have hU : Pairwise fun i j ↦ U i ⟂ U j := fun _ _ hij ↦
    isOrtho_range_sup_span_singleton (hT _) (hT _) (hTT hij) (hTb hij) (hTb hij.symm) (hbb hij)
  have hcomp := (iIndepFun_orthogonalProjectionOnto_stdGaussian U hU).comp
    (fun i (y : U i) ↦ ⟪(y : E), T i y⟫ + ⟪b i, (y : E)⟫)
    (fun i ↦ measurable_quadratic_linear (T i) (b i) (U i))
  convert hcomp using 1
  funext i z
  exact inner_apply_add_inner_eq_orthogonalProjectionOnto (hT i) le_sup_left
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (b i))) z

/-- **Independence of two quadratic-plus-linear forms of a standard Gaussian vector.** For symmetric
`T₁`, `T₂` and vectors `b₁`, `b₂` on `E`, if `T₁ ∘ₗ T₂ = 0`, `T₁ b₂ = 0`, `T₂ b₁ = 0`, and
`⟪b₁, b₂⟫ = 0`, then `z ↦ ⟪z, T₁ z⟫ + ⟪b₁, z⟫` and `z ↦ ⟪z, T₂ z⟫ + ⟪b₂, z⟫` are independent
under `stdGaussian E`. -/
theorem indepFun_quadratic_linear_stdGaussian {T₁ T₂ : E →ₗ[ℝ] E} (hT₁ : T₁.IsSymmetric)
    (hT₂ : T₂.IsSymmetric) (b₁ b₂ : E) (hTT : T₁ ∘ₗ T₂ = 0) (h1b : T₁ b₂ = 0) (h2b : T₂ b₁ = 0)
    (hbb : ⟪b₁, b₂⟫ = 0) :
    IndepFun (fun z ↦ ⟪z, T₁ z⟫ + ⟪b₁, z⟫) (fun z ↦ ⟪z, T₂ z⟫ + ⟪b₂, z⟫) (stdGaussian E) := by
  let U₁ : Submodule ℝ E := LinearMap.range T₁ ⊔ (ℝ ∙ b₁)
  let U₂ : Submodule ℝ E := LinearMap.range T₂ ⊔ (ℝ ∙ b₂)
  have hU : U₁ ⟂ U₂ := isOrtho_range_sup_span_singleton hT₁ hT₂ hTT h1b h2b hbb
  have hcomp := ((HasLaw.id (μ := stdGaussian E)).indepFun_orthogonalProjectionOnto_stdGaussian
    hU).comp (measurable_quadratic_linear T₁ b₁ U₁) (measurable_quadratic_linear T₂ b₂ U₂)
  convert hcomp using 1 <;> funext z
  · exact inner_apply_add_inner_eq_orthogonalProjectionOnto hT₁ le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b₁)) z
  · exact inner_apply_add_inner_eq_orthogonalProjectionOnto hT₂ le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b₂)) z

/-- **Independence of a linear map and a quadratic-plus-linear form of a standard Gaussian vector.**
For a linear map `L : E →ₗ[ℝ] F`, a symmetric operator `T : E →ₗ[ℝ] E`, and a vector `b : E`, if
`L ∘ₗ T = 0` and `L b = 0`, then `L` and `z ↦ ⟪z, T z⟫ + ⟪b, z⟫` are independent under
`stdGaussian E`. -/
theorem indepFun_linear_quadratic_linear_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (b : E) (hLT : L ∘ₗ T = 0)
    (hLb : L b = 0) :
    IndepFun (fun z ↦ L z) (fun z ↦ ⟪z, T z⟫ + ⟪b, z⟫) (stdGaussian E) := by
  let U₁ : Submodule ℝ E := LinearMap.range L.adjoint
  let U₂ : Submodule ℝ E := LinearMap.range T ⊔ (ℝ ∙ b)
  have hU : U₁ ⟂ U₂ := by
    rw [Submodule.isOrtho_iff_inner_eq]
    intro x hx y hy
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨_, ⟨u, rfl⟩, _, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    rw [LinearMap.adjoint_inner_left, map_add, map_smul, ← LinearMap.comp_apply, hLT,
      LinearMap.zero_apply, hLb, smul_zero, add_zero, inner_zero_right]
  have hLproj (z : E) : L (U₁.orthogonalProjectionOnto z : E) = L z := by
    refine ext_inner_left ℝ fun w ↦ ?_
    rw [← LinearMap.adjoint_inner_left, ← Submodule.starProjection_apply,
      ← U₁.inner_starProjection_left_eq_right,
      U₁.starProjection_eq_self_iff.mpr ⟨w, rfl⟩, LinearMap.adjoint_inner_left]
  have hcomp := ((HasLaw.id (μ := stdGaussian E)).indepFun_orthogonalProjectionOnto_stdGaussian
    hU).comp ((LinearMap.continuous_of_finiteDimensional L).comp continuous_subtypeVal).measurable
    (measurable_quadratic_linear T b U₂)
  convert hcomp using 1 <;> funext z
  · exact (hLproj z).symm
  · exact inner_apply_add_inner_eq_orthogonalProjectionOnto hT le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)) z

end StdGaussian

/-! ### Noncentral multivariate Gaussian quadratic forms -/

section MultivariateGaussian

/-- Under a Dirac measure, every family of measurable functions is mutually independent. -/
private theorem iIndepFun_dirac {Ω κ : Type*} {β : κ → Type*} [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (β i)] (x : Ω) {f : ∀ i, Ω → β i} (hf : ∀ i, Measurable (f i)) :
    iIndepFun f (Measure.dirac x) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre (i : κ) (hi : i ∈ S) : MeasurableSet (f i ⁻¹' sets i) := hf i (hsets i hi)
  rw [Measure.dirac_apply' x (Finset.measurableSet_biInter S hpre)]
  have hprod (i : κ) (hi : i ∈ S) :
      Measure.dirac x (f i ⁻¹' sets i) = if f i x ∈ sets i then 1 else 0 := by
    rw [Measure.dirac_apply' x (hpre i hi)]
    by_cases hxi : f i x ∈ sets i <;> simp [hxi]
  rw [Finset.prod_congr rfl hprod]
  simp only [Set.indicator_apply, Set.mem_iInter, Set.mem_preimage, Pi.one_apply]
  split_ifs with h
  · exact (Finset.prod_eq_one fun i hi ↦ by simp [h i hi]).symm
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    exact (Finset.prod_eq_zero hi (by simp [hni])).symm

/-- Under a Dirac measure, any two measurable functions are independent. -/
private theorem indepFun_dirac {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace γ] (x : Ω) {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g) :
    IndepFun f g (Measure.dirac x) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Measure.dirac_apply' x ((hf hs).inter (hg ht)), Measure.dirac_apply' x (hf hs),
    Measure.dirac_apply' x (hg ht)]
  by_cases h1 : f x ∈ s <;> by_cases h2 : g x ∈ t <;> simp [h1, h2]

/-- Mutual independence of measurable functions under a pushforward is mutual independence of their
composites. -/
private theorem iIndepFun_map_iff_comp {Ω Ω' κ : Type*} {β : κ → Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)] {ν : Measure Ω} {m : Ω → Ω'}
    (hm : AEMeasurable m ν) {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i)) :
    iIndepFun f (ν.map m) ↔ iIndepFun (fun i ↦ f i ∘ m) ν := by
  simp only [iIndepFun_iff_measure_inter_preimage_eq_mul]
  refine forall₃_congr fun S sets hsets ↦ ?_
  have hpre (i : κ) (hi : i ∈ S) : MeasurableSet (f i ⁻¹' sets i) := hf i (hsets i hi)
  have hbi : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) := Finset.measurableSet_biInter S hpre
  have hprod : ∏ i ∈ S, (ν.map m) (f i ⁻¹' sets i) = ∏ i ∈ S, ν ((f i ∘ m) ⁻¹' sets i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Measure.map_apply_of_aemeasurable hm (hpre i hi), Set.preimage_comp]
  rw [Measure.map_apply_of_aemeasurable hm hbi, Set.preimage_iInter₂, hprod]
  simp only [Set.preimage_comp]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expanding `⟪μ + √C z, A (μ + √C z)⟫` for a real symmetric matrix `A`. -/
private theorem inner_toEuclideanLin_add_toEuclideanCLM_sqrt (C : Matrix ι ι ℝ)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (μ z : EuclideanSpace ℝ ι) :
    ⟪μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z,
        A.toEuclideanLin (μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z)⟫ =
      ⟪μ, A.toEuclideanLin μ⟫ +
        (⟪z, (CFC.sqrt C * A * CFC.sqrt C).toEuclideanLin z⟫ +
          ⟪(2 : ℝ) • (CFC.sqrt C * A).toEuclideanLin μ, z⟫) := by
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymK := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  have h1 : ⟪μ, A.toEuclideanLin ((CFC.sqrt C).toEuclideanLin z)⟫ =
      ⟪(CFC.sqrt C * A).toEuclideanLin μ, z⟫ := by
    rw [← hsymA, ← hsymK, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have h2 : ⟪(CFC.sqrt C).toEuclideanLin z, A.toEuclideanLin μ⟫ =
      ⟪(CFC.sqrt C * A).toEuclideanLin μ, z⟫ := by
    rw [hsymK, real_inner_comm, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin, Matrix.toEuclideanCLM_apply,
    h1, h2, real_inner_smul_left]
  ring

/-- For positive-semidefinite `C`, `C * A * C * B * C = 0` implies
`(√C * A * √C) ∘ₗ (√C * B * √C) = 0`. -/
private theorem toEuclideanLin_sqrt_sandwich_comp_eq_zero {C A B : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (h : C * A * C * B * C = 0) :
    (CFC.sqrt C * A * CFC.sqrt C).toEuclideanLin ∘ₗ
        (CFC.sqrt C * B * CFC.sqrt C).toEuclideanLin = 0 := by
  have hmul : (CFC.sqrt C * A * CFC.sqrt C) * (CFC.sqrt C * B * CFC.sqrt C) = 0 := by
    have hre : (CFC.sqrt C * A * CFC.sqrt C) * (CFC.sqrt C * B * CFC.sqrt C) =
        CFC.sqrt C * (A * C * B) * CFC.sqrt C := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt C) (CFC.sqrt C), CFC.sqrt_mul_sqrt_self C hC.nonneg]
    rw [hre, hC.sqrt_mul_mul_sqrt_eq_zero_iff]
    simpa only [Matrix.mul_assoc] using h
  rw [← Matrix.toLpLin_mul_same, hmul, map_zero]

/-- For positive-semidefinite `C`, `(C * A * C * B) μ = 0` implies
`(√C * A * √C) (2 • (√C * B) μ) = 0`. -/
private theorem toEuclideanLin_sqrt_sandwich_apply_eq_zero {C A B : Matrix ι ι ℝ}
    (hC : C.PosSemidef) {μ : EuclideanSpace ℝ ι} (h : (C * A * C * B).toEuclideanLin μ = 0) :
    (CFC.sqrt C * A * CFC.sqrt C).toEuclideanLin ((2 : ℝ) • (CFC.sqrt C * B).toEuclideanLin μ) =
      0 := by
  rw [map_smul, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hre : (CFC.sqrt C * A * CFC.sqrt C) * (CFC.sqrt C * B) = CFC.sqrt C * (A * C * B) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt C) (CFC.sqrt C), CFC.sqrt_mul_sqrt_self C hC.nonneg]
  rw [hre, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    (hC.toEuclideanLin_sqrt_eq_zero_iff _).mpr ?_, smul_zero]
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  simpa only [Matrix.mul_assoc] using h

/-- For positive-semidefinite `C` and symmetric `A`, `⟪μ, (A * C * B) μ⟫ = 0` implies
`⟪2 • (√C * A) μ, 2 • (√C * B) μ⟫ = 0`. -/
private theorem inner_two_smul_sqrt_mul_eq_zero {C A B : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (hA : A.IsHermitian) {μ : EuclideanSpace ℝ ι} (h : ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0) :
    ⟪(2 : ℝ) • (CFC.sqrt C * A).toEuclideanLin μ, (2 : ℝ) • (CFC.sqrt C * B).toEuclideanLin μ⟫ =
      0 := by
  have hK := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  rw [real_inner_smul_left, real_inner_smul_right, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, Matrix.conjTranspose_mul, hA.eq, hK.eq]
  have hre : A * CFC.sqrt C * (CFC.sqrt C * B) = A * C * B := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt C) (CFC.sqrt C), CFC.sqrt_mul_sqrt_self C hC.nonneg]
  rw [hre, h, mul_zero, mul_zero]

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
  by_cases hC : C.PosSemidef
  swap
  · rw [multivariateGaussian_of_not_posSemidef μ hC]
    exact iIndepFun_dirac μ (fun _ ↦ by fun_prop)
  have hind := (iIndepFun_quadratic_linear_stdGaussian
    (fun i ↦ Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_sqrt_mul_mul_sqrt C (hA i)))
    (fun i ↦ (2 : ℝ) • (CFC.sqrt C * A i).toEuclideanLin μ)
    (fun _ _ hij ↦ toEuclideanLin_sqrt_sandwich_comp_eq_zero hC (h₁ hij))
    (fun _ _ hij ↦ toEuclideanLin_sqrt_sandwich_apply_eq_zero hC (h₂ hij))
    (fun i _ hij ↦ inner_two_smul_sqrt_mul_eq_zero hC (hA i) (h₃ hij))).comp
    (fun i (r : ℝ) ↦ ⟪μ, (A i).toEuclideanLin μ⟫ + r) (fun _ ↦ by fun_prop)
  rw [multivariateGaussian, iIndepFun_map_iff_comp (by fun_prop) (fun _ ↦ by fun_prop)]
  convert hind using 1
  funext i z
  exact inner_toEuclideanLin_add_toEuclideanCLM_sqrt C (hA i) μ z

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
  by_cases hC : C.PosSemidef
  swap
  · rw [multivariateGaussian_of_not_posSemidef μ hC]
    exact indepFun_dirac μ (by fun_prop) (by fun_prop)
  have h₁' : C * B * C * A * C = 0 := by
    have hct := congrArg Matrix.conjTranspose h₁
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hC.isHermitian.eq, hA.eq,
      hB.eq, Matrix.mul_assoc] using hct
  have h₄' : ⟪μ, (B * C * A).toEuclideanLin μ⟫ = 0 := by
    have hct : (A * C * B)ᴴ = B * C * A := by
      simp only [Matrix.conjTranspose_mul, hC.isHermitian.eq, hA.eq, hB.eq, Matrix.mul_assoc]
    rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm, h₄]
  let M : Bool → Matrix ι ι ℝ := fun b ↦ if b then B else A
  have hind := iIndepFun_inner_multivariateGaussian_of_mul_eq_zero (C := C) (A := M)
    (fun b ↦ by cases b <;> assumption) μ
    (fun i j hij ↦ by cases i <;> cases j <;> simp_all [M])
    (fun i j hij ↦ by cases i <;> cases j <;> simp_all [M])
    (fun i j hij ↦ by cases i <;> cases j <;> simp_all [M])
  exact hind.indepFun (i := false) (j := true) (by decide)

/-- If `A` and `B` are real symmetric and `A * C * B = 0`, then `x ↦ ⟪x, A x⟫` and `x ↦ ⟪x, B x⟫`
are independent under `multivariateGaussian μ C` for every mean `μ` and every matrix `C`. -/
theorem indepFun_inner_multivariateGaussian_of_mul_mul_eq_zero {C A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (μ : EuclideanSpace ℝ ι) (hACB : A * C * B = 0) :
    IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
      (multivariateGaussian μ C) := by
  by_cases hC : C.PosSemidef
  swap
  · rw [multivariateGaussian_of_not_posSemidef μ hC]
    exact indepFun_dirac μ (by fun_prop) (by fun_prop)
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
    exact indepFun_dirac μ (by fun_prop) (by fun_prop)
  set K := CFC.sqrt C
  have hsq : K * K = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hLT : (L * K).toEuclideanLin ∘ₗ (K * A * K).toEuclideanLin = 0 := by
    have hmul : (L * K) * (K * A * K) = 0 := by
      rw [show (L * K) * (K * A * K) = (L * C * A) * K by rw [← hsq]; simp [Matrix.mul_assoc],
        hC.mul_sqrt_eq_zero_iff]
      exact h₁
    rw [← Matrix.toLpLin_mul_same, hmul, map_zero]
  have hLb : (L * K).toEuclideanLin ((2 : ℝ) • (K * A).toEuclideanLin μ) = 0 := by
    rw [map_smul, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      show (L * K) * (K * A) = L * C * A by rw [← hsq]; simp [Matrix.mul_assoc], h₂, smul_zero]
  have hind := (indepFun_linear_quadratic_linear_stdGaussian (L * K).toEuclideanLin
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_sqrt_mul_mul_sqrt C hA))
    ((2 : ℝ) • (K * A).toEuclideanLin μ) hLT hLb).comp
    (by fun_prop : Measurable fun y ↦ L.toEuclideanLin μ + y)
    (by fun_prop : Measurable fun r ↦ ⟪μ, A.toEuclideanLin μ⟫ + r)
  rw [multivariateGaussian, indepFun_map_iff_comp (by fun_prop) (by fun_prop) (by fun_prop)]
  convert hind using 1 <;> funext z
  · simp only [Function.comp_apply, map_add, Matrix.toEuclideanCLM_apply, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same]
    rfl
  · exact inner_toEuclideanLin_add_toEuclideanCLM_sqrt C hA μ z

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
theorem indepFun_inner_left_inner_multivariateGaussian_of_mul_eq_zero {C A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (a μ : EuclideanSpace ℝ ι) (h₁ : (C * A * C).toEuclideanLin a = 0)
    (h₂ : ⟪a, (C * A).toEuclideanLin μ⟫ = 0) :
    IndepFun (fun x ↦ ⟪a, x⟫) (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (multivariateGaussian μ C) := by
  by_cases hC : C.PosSemidef
  swap
  · rw [multivariateGaussian_of_not_posSemidef μ hC]
    exact indepFun_dirac μ (by fun_prop) (by fun_prop)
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

/-! ### Checks and sharpness counterexamples -/

section Checks

open TauCeti.Probability

/-- Two nonzero multiples of a standard real Gaussian are not independent. -/
private theorem not_indepFun_smul_gaussianReal (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IndepFun (fun w : ℝ ↦ a * w) (fun w : ℝ ↦ b * w) (gaussianReal 0 1) := by
  intro hind
  have hmul := hind.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)
  have h0 (c : ℝ) : ∫ w, c * w ∂gaussianReal 0 1 = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have h12 : ∫ w, a * w * (b * w) ∂gaussianReal 0 1 = a * b := by
    rw [show (fun w : ℝ ↦ a * w * (b * w)) = fun w ↦ (a * b) * w ^ 2 from funext fun w ↦ by ring,
      integral_const_mul, integral_sq_gaussianReal]; norm_num
  rw [h12, h0, h0, mul_zero] at hmul
  exact mul_ne_zero ha hb hmul

/-- Two nonzero multiples of the square of a standard real Gaussian are not independent. -/
private theorem not_indepFun_sq_sq_gaussianReal (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IndepFun (fun w : ℝ ↦ a * w ^ 2) (fun w : ℝ ↦ b * w ^ 2) (gaussianReal 0 1) := by
  intro hind
  have hmul := hind.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)
  have h2 (c : ℝ) : ∫ w, c * w ^ 2 ∂gaussianReal 0 1 = c := by
    rw [integral_const_mul, integral_sq_gaussianReal]; norm_num
  have h12 : ∫ w, a * w ^ 2 * (b * w ^ 2) ∂gaussianReal 0 1 = 3 * (a * b) := by
    rw [show (fun w : ℝ ↦ a * w ^ 2 * (b * w ^ 2)) = fun w ↦ (a * b) * (w - 0) ^ 4 from
      funext fun w ↦ by ring, integral_const_mul, integral_sub_pow_four_gaussianReal]
    norm_num; ring
  rw [h12, h2, h2] at hmul
  exact mul_ne_zero ha hb (by linarith)

/-- Helper computing `√(diag d) y` coordinatewise when `0 ≤ d`. -/
private theorem toEuclideanCLM_sqrt_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : 0 ≤ d) (y : ι → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Matrix.diagonal d))
        ((EuclideanSpace.equiv ι ℝ).symm y) = WithLp.toLp 2 (fun i ↦ √(d i) * y i) := by
  rw [Matrix.sqrt_diagonal hd]
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Reduction to a single coordinate `i₀` for refuting independence under
`multivariateGaussian μ C`. -/
private theorem not_indepFun_multivariateGaussian_of_eq_eval {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i₀ : ι) {C : Matrix ι ι ℝ} {μ : EuclideanSpace ℝ ι}
    {f g : EuclideanSpace ℝ ι → ℝ} {φ ψ : ℝ → ℝ}
    (h1 : ∀ y : ι → ℝ, f (μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)
        ((EuclideanSpace.equiv ι ℝ).symm y)) = φ (y i₀))
    (h2 : ∀ y : ι → ℝ, g (μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)
        ((EuclideanSpace.equiv ι ℝ).symm y)) = ψ (y i₀))
    (hnot : ¬ IndepFun φ ψ (gaussianReal 0 1))
    (hf : Measurable f := by fun_prop) (hg : Measurable g := by fun_prop)
    (hφ : Measurable φ := by fun_prop) (hψ : Measurable ψ := by fun_prop) :
    ¬ IndepFun f g (multivariateGaussian μ C) := by
  intro hind
  rw [multivariateGaussian_eq_map_pi,
    indepFun_map_iff_comp (by fun_prop) hf.aemeasurable hg.aemeasurable] at hind
  rw [show (f ∘ _) = φ ∘ fun y : ι → ℝ ↦ y i₀ from funext h1,
    show (g ∘ _) = ψ ∘ fun y : ι → ℝ ↦ y i₀ from funext h2] at hind
  have h0 := (indepFun_map_iff_comp (measurable_pi_apply i₀).aemeasurable
    hφ.aemeasurable hψ.aemeasurable).mpr hind
  rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i₀).map_eq] at h0
  exact hnot h0

/-- `![1, 0]` is entrywise nonnegative. -/
private theorem finTwo_diag_one_zero_nonneg : (0 : Fin 2 → ℝ) ≤ ![1, 0] :=
  fun i ↦ by fin_cases i <;> norm_num

/-- `diag(1, 0) * !![0, 1; 1, 0] * diag(1, 0) = 0`. -/
private theorem finTwo_swap_sand_zero :
    Matrix.diagonal ![1, 0] * !![0, 1; 1, 0] * Matrix.diagonal ![1, 0] =
      (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- For `C = diag(1, 0)`, `μ = (0, 1)`, and `S = !![0, 1; 1, 0]`, the pullback quadratic form is
`y ↦ 2 * y 0`. -/
private theorem finTwo_swap_quad_eval (y : Fin 2 → ℝ) :
    ⟪WithLp.toLp 2 ![0, 1] + Matrix.toEuclideanCLM (𝕜 := ℝ)
          (CFC.sqrt (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ))
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm y),
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
          (WithLp.toLp 2 ![0, 1] + Matrix.toEuclideanCLM (𝕜 := ℝ)
            (CFC.sqrt (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ))
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm y))⟫ = 2 * y 0 := by
  rw [toEuclideanCLM_sqrt_diagonal finTwo_diag_one_zero_nonneg]
  simp [Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  ring

/-- Positive check: for `C = 1`, `μ = (1, 0)`, `A = diag(1, 0)`, `B = diag(0, 1)`, the forms
`(w₀ + 1)²` and `w₁²` are independent. -/
example :
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
      (multivariateGaussian (WithLp.toLp 2 ![1, 0]) C) := by
  intro C A B
  refine indepFun_inner_multivariateGaussian_of_mul_mul_eq_zero ?_ ?_ _ ?_ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two])

/-- Positive singular-covariance check: for `C = diag(1, 1, 0)`, `μ = (0, 0, 1)`,
`A = !![1, 0, 1; 0, 0, 0; 1, 0, 1]`, `B = !![0, 0, 0; 0, 1, 1; 0, 1, 1]`, the forms `(w₀ + 1)²`
and `(w₁ + 1)²` are independent. -/
example :
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 0, 0; 1, 0, 1]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 1; 0, 1, 1]
    IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
      (multivariateGaussian (WithLp.toLp 2 ![0, 0, 1]) C) := by
  intro C A B
  refine indepFun_inner_multivariateGaussian_of_mul_mul_eq_zero ?_ ?_ _ ?_ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, C, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three])

/-- Sharpness of `h₁ : C * A * C * B * C = 0`: for `C = 1`, `μ = 0`, `A = B = diag(1, 0)`, all
other conditions hold, yet both forms equal `w₀²` and are dependent. -/
example :
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    C.PosSemidef ∧ A.IsHermitian ∧ (C * A * C * A).toEuclideanLin 0 = 0 ∧
      ⟪(0 : EuclideanSpace ℝ (Fin 2)), (A * C * A).toEuclideanLin 0⟫ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, A.toEuclideanLin x⟫)
          (multivariateGaussian 0 C) := by
  intro C A
  refine ⟨Matrix.PosSemidef.one, by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    by simp, by simp, not_indepFun_multivariateGaussian_of_eq_eval 0 (fun y ↦ ?_) (fun y ↦ ?_)
      (not_indepFun_sq_sq_gaussianReal 1 1 one_ne_zero one_ne_zero)⟩ <;>
    simp [C, A, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, sq]

/-- Sharpness of `h₂ : (C * A * C * B) μ = 0`: for `C = diag(1, 1, 0)`, `μ = (0, 0, 1)`,
`A = diag(1, 0, 0)`, `B = !![0, 0, 1; 0, 0, 0; 1, 0, 0]`, all other conditions hold, yet the forms
are `w₀²` and `2 w₀`, which are dependent. -/
example :
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
    let μ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    C.PosSemidef ∧ A.IsHermitian ∧ B.IsHermitian ∧ C * A * C * B * C = 0 ∧
      (C * B * C * A).toEuclideanLin μ = 0 ∧ ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
          (multivariateGaussian μ C) := by
  intro C A B μ
  have hd : (0 : Fin 3 → ℝ) ≤ ![1, 1, 0] := fun i ↦ by fin_cases i <;> norm_num
  have hCBC : C * B * C = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hACB : A * C * B = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, A, B, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨Matrix.PosSemidef.diagonal hd, by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [B],
    by rw [Matrix.mul_assoc (C * A) C B, Matrix.mul_assoc (C * A) (C * B) C, hCBC, Matrix.mul_zero],
    by rw [hCBC]; simp,
    by rw [hACB]; simp [μ, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_three],
    fun hind ↦ (not_indepFun_multivariateGaussian_of_eq_eval 0 (fun y ↦ ?_) (fun y ↦ ?_)
      (not_indepFun_sq_sq_gaussianReal 1 4 one_ne_zero (by norm_num)))
      (hind.comp measurable_id (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2))⟩
  · simp only [Function.comp_apply, id_eq, C, toEuclideanCLM_sqrt_diagonal hd]
    simp [μ, A, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec_diagonal,
      Fin.sum_univ_three, Matrix.vecHead, sq]
  · simp only [Function.comp_apply, C, toEuclideanCLM_sqrt_diagonal hd]
    simp [μ, B, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_three, Matrix.vecHead,
      Matrix.vecTail]; ring

/-- Sharpness of `h₃ : (C * B * C * A) μ = 0`: for `C = diag(1, 0)`, `μ = (0, 1)`,
`A = !![0, 1; 1, 0]`, `B = diag(1, 0)`, all other conditions hold, yet the forms are `2 w₀` and
`w₀²`, which are dependent. -/
example :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    C.PosSemidef ∧ A.IsHermitian ∧ B.IsHermitian ∧ C * A * C * B * C = 0 ∧
      (C * A * C * B).toEuclideanLin μ = 0 ∧ ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
          (multivariateGaussian μ C) := by
  intro C A B μ
  have hACB : A * C * B = !![0, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, A, B, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  refine ⟨Matrix.PosSemidef.diagonal finTwo_diag_one_zero_nonneg,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [B],
    by rw [finTwo_swap_sand_zero]; simp, by rw [finTwo_swap_sand_zero]; simp,
    by rw [hACB]; simp [μ, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_two],
    fun hind ↦ (not_indepFun_multivariateGaussian_of_eq_eval 0 (fun y ↦ ?_) (fun y ↦ ?_)
      (not_indepFun_sq_sq_gaussianReal 4 1 (by norm_num) one_ne_zero))
      (hind.comp (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2) measurable_id)⟩
  · simp only [Function.comp_apply, C, μ, A, finTwo_swap_quad_eval]; ring
  · simp only [Function.comp_apply, id_eq, C,
      toEuclideanCLM_sqrt_diagonal finTwo_diag_one_zero_nonneg]
    simp [μ, B, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, Matrix.vecHead, sq]

/-- Sharpness of `h₄ : ⟪μ, (A * C * B) μ⟫ = 0`: for `C = diag(1, 0)`, `μ = (0, 1)`,
`A = B = !![0, 1; 1, 0]`, all other conditions hold, yet both forms equal `2 w₀` and are
dependent. -/
example :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    C.PosSemidef ∧ A.IsHermitian ∧ C * A * C * A * C = 0 ∧
      (C * A * C * A).toEuclideanLin μ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, A.toEuclideanLin x⟫)
          (multivariateGaussian μ C) := by
  intro C A μ
  exact ⟨Matrix.PosSemidef.diagonal finTwo_diag_one_zero_nonneg,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    by rw [finTwo_swap_sand_zero]; simp, by rw [finTwo_swap_sand_zero]; simp,
    not_indepFun_multivariateGaussian_of_eq_eval 0 finTwo_swap_quad_eval finTwo_swap_quad_eval
      (not_indepFun_smul_gaussianReal 2 2 (by norm_num) (by norm_num))⟩

/-- Sharpness of `hA : A.IsHermitian`: for `C = diag(1, 0)`, `μ = (0, 1)`, non-symmetric
`A = !![0, 1; 0, 0]`, and symmetric `B = !![0, 1; 1, 0]`, all four annihilation conditions hold,
yet the forms are `w₀` and `2 w₀`, which are dependent. -/
example :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    C.PosSemidef ∧ B.IsHermitian ∧ C * A * C * B * C = 0 ∧
      (C * A * C * B).toEuclideanLin μ = 0 ∧ (C * B * C * A).toEuclideanLin μ = 0 ∧
      ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
          (multivariateGaussian μ C) := by
  intro C A B μ
  have hAC : A * C = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨Matrix.PosSemidef.diagonal finTwo_diag_one_zero_nonneg,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [B],
    by rw [Matrix.mul_assoc C A C, hAC]; simp, by rw [Matrix.mul_assoc C A C, hAC]; simp,
    by rw [finTwo_swap_sand_zero]; simp, by rw [hAC]; simp,
    not_indepFun_multivariateGaussian_of_eq_eval 0 (fun y ↦ ?_) finTwo_swap_quad_eval
      (not_indepFun_smul_gaussianReal 1 2 one_ne_zero (by norm_num))⟩
  simp only [C, toEuclideanCLM_sqrt_diagonal finTwo_diag_one_zero_nonneg]
  simp [μ, A, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_two, Matrix.vecHead,
    Matrix.vecTail]

/-- Sharpness of `hB : B.IsHermitian`: for `C = diag(1, 0)`, `μ = (0, 1)`, symmetric
`A = !![0, 1; 1, 0]`, and non-symmetric `B = !![0, 0; 1, 0]`, all four annihilation conditions
hold, yet the forms are `2 w₀` and `w₀`, which are dependent. -/
example :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    C.PosSemidef ∧ A.IsHermitian ∧ C * A * C * B * C = 0 ∧
      (C * A * C * B).toEuclideanLin μ = 0 ∧ (C * B * C * A).toEuclideanLin μ = 0 ∧
      ⟪μ, (A * C * B).toEuclideanLin μ⟫ = 0 ∧
      ¬ IndepFun (fun x ↦ ⟪x, A.toEuclideanLin x⟫) (fun x ↦ ⟪x, B.toEuclideanLin x⟫)
          (multivariateGaussian μ C) := by
  intro C A B μ
  have hCB : C * B = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, B, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨Matrix.PosSemidef.diagonal finTwo_diag_one_zero_nonneg,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    by rw [finTwo_swap_sand_zero]; simp, by rw [finTwo_swap_sand_zero]; simp, by rw [hCB]; simp,
    by rw [Matrix.mul_assoc A C B, hCB]; simp,
    not_indepFun_multivariateGaussian_of_eq_eval 0 finTwo_swap_quad_eval (fun y ↦ ?_)
      (not_indepFun_smul_gaussianReal 2 1 (by norm_num) one_ne_zero)⟩
  simp only [C, toEuclideanCLM_sqrt_diagonal finTwo_diag_one_zero_nonneg]
  simp [μ, B, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_two, Matrix.vecHead,
    Matrix.vecTail]

/-- Sharpness of `hC : C.PosSemidef` in `Matrix.PosSemidef.sqrt_mul_mul_sqrt_eq_zero_iff`: for
`C = -1` and `M = 1` on `Fin 1`, `CFC.sqrt C = 0` so `√C * M * √C = 0`, whereas `C * M * C = 1`. -/
example :
    let C : Matrix (Fin 1) (Fin 1) ℝ := -1
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    CFC.sqrt C * M * CFC.sqrt C = 0 ∧ C * M * C ≠ 0 := by
  intro C M
  have hnot : ¬ (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ C := fun h ↦ by
    have h0 := (Matrix.nonneg_iff_posSemidef.mp h).diag_nonneg (i := 0)
    simp [C] at h0; linarith
  rw [CFC.sqrt_of_not_nonneg hnot]
  exact ⟨by simp, by simp [C, M]⟩

end Checks
