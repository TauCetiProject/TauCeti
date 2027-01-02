/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.Hermitian.Gram
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosDef.Smul
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Determinant
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Rank

/-!
# The Gaussian-Gram Wishart family

The Gaussian-Gram Wishart law `TauCeti.Probability.wishartGramMeasure ν S` is the law of the Gram
sum
`∑ r, X r * (X r)ᵀ` of `ν` independent centred multivariate Gaussian vectors with covariance
matrix `S`, carried by the symmetric-matrix subspace of
`TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic`.
It is defined for every natural degree `ν` and every square matrix `S`, with no branch on `S`:
Mathlib totalizes `multivariateGaussian 0 S` to
`Measure.dirac 0` when `S` is not positive semidefinite, and the Gram law inherits that
totalization.  That is what lets this family carry the legitimately singular Wishart laws, which
a density definition cannot.

## Main definitions

* `TauCeti.Probability.wishartGram` — the Gram sum of a finite family of Euclidean vectors, bundled
  into the
  symmetric-matrix subspace.
* `TauCeti.Probability.wishartGramMeasure` — the Gaussian-Gram Wishart law.

## Main results

* `TauCeti.Probability.trace_mul_coe_wishartGram` — the trace statistic of a Gram sum is the sum of
  the
  quadratic forms of its vectors.
* `TauCeti.Probability.det_coe_wishartGram` — for a square family the determinant of the Gram sum
  is the square of the determinant of the family.
* `TauCeti.Probability.wishartGram_comp_equiv` — reindexing a finite family leaves its Gram sum
  unchanged.
* `TauCeti.Probability.isProbabilityMeasure_wishartGramMeasure` — it is a probability measure,
  at every degree and every scale matrix.
* `TauCeti.Probability.hasLaw_wishartGram_gaussian` — the Gram sum of an independent centred
  Gaussian
  family has this law.
* `TauCeti.Probability.wishartGramMeasure_of_not_posSemidef` — outside the positive-semidefinite
  cone the law
  is the Dirac mass at zero.
* `TauCeti.Probability.map_symmetricCongruenceLinearMap_wishartGramMeasure` — a rectangular
  congruence carries
  the law of scale `S` to the law of scale `M * S * Mᵀ`, and
  `TauCeti.Probability.wishartGramMeasure_eq_map_sqrt` specializes it to the square root of the
  scale.
* `TauCeti.Probability.map_smul_wishartGramMeasure` and
  `ProbabilityTheory.HasLaw.smul_wishartGramMeasure` — nonnegative scalar multiplication scales the
  scale matrix of a Gaussian-Gram Wishart law.
* `TauCeti.Probability.wishartGramMeasure_conv_wishartGramMeasure` — the degrees add under
  convolution.
* `TauCeti.Probability.wishartGramMeasure_setOf_posSemidef` — the law is carried by the
  positive-semidefinite
  cone.
* `TauCeti.Probability.ae_posSemidef_wishartGramMeasure` — the sampled matrix is positive
  semidefinite almost
  everywhere.
* `TauCeti.Probability.wishartGramMeasure_setOf_rank_le` — the rank is at most `min ν S.rank`.
* `TauCeti.Probability.ae_rank_le_wishartGramMeasure` — the same rank bound holds almost everywhere.
* `TauCeti.Probability.mutuallySingular_wishartGramMeasure_symmetricLebesgue` — below that rank
  threshold the
  law has no density against `TauCeti.symmetricLebesgue`.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, chapter 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal RealInnerProductSpace Matrix MatrixOrder

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] {p ν : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}

/-! ### The Gram sum of a family of Euclidean vectors -/

/-- The **Gram sum** `∑ r, X r * (X r)ᵀ` of a finite family of Euclidean vectors, as an element of
the symmetric-matrix subspace.  It is the Gram matrix `Matrix.gram` of the `p` coordinate columns
`i ↦ (r ↦ X r i)` of the family, and it is the statistic whose law is the Gaussian-Gram Wishart
family. -/
def wishartGram (X : ι → EuclideanSpace ℝ (Fin p)) :
    selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  ⟨Matrix.gram ℝ fun i ↦ WithLp.toLp 2 fun r ↦ X r i,
    Matrix.isHermitian_iff_isSelfAdjoint.1 (Matrix.isHermitian_gram ℝ _)⟩

/-- The Gram sum is the Gram matrix of the coordinate columns of the family. -/
theorem coe_wishartGram_eq_gram (X : ι → EuclideanSpace ℝ (Fin p)) :
    (wishartGram X : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.gram ℝ fun i ↦ WithLp.toLp 2 fun r ↦ X r i :=
  (rfl)

@[simp]
theorem coe_wishartGram (X : ι → EuclideanSpace ℝ (Fin p)) :
    (wishartGram X : Matrix (Fin p) (Fin p) ℝ) =
      ∑ r, Matrix.vecMulVec (X r).ofLp (X r).ofLp := by
  ext i j
  simp [coe_wishartGram_eq_gram, Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.inner_apply,
    mul_comm]

/-- The Gram sum of the columns of a real matrix `X` is `X Xᵀ`, the Gram matrix of its rows. -/
theorem _root_.Matrix.wishartGram_columns_eq_rowGram (X : Matrix (Fin p) ι ℝ) :
    (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ X i j) = X.rowGram :=
  Subtype.ext <| Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- The Gram sum of the columns of `X`, as a symmetric matrix, is `X Xᵀ`. -/
theorem _root_.Matrix.coe_wishartGram_columns (X : Matrix (Fin p) ι ℝ) :
    (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ X i j : Matrix (Fin p) (Fin p) ℝ) = X * Xᵀ := by
  simp [X.wishartGram_columns_eq_rowGram]

/-- For a square family, the determinant of the Gram sum is the square of the determinant of the
matrix whose rows are the vectors of the family. -/
theorem det_coe_wishartGram (X : Fin p → EuclideanSpace ℝ (Fin p)) :
    (wishartGram X : Matrix (Fin p) (Fin p) ℝ).det = (Matrix.of fun r i ↦ X r i).det ^ 2 := by
  rw [coe_wishartGram_eq_gram, ← Matrix.det_transpose (Matrix.of fun r i ↦ X r i)]
  exact Matrix.det_gram_toLp_eq_det_sq _

/-- The trace statistic of a Gram sum is the sum of the quadratic forms of `Θ` at the vectors.
This is what turns a Wishart trace statistic into a sum of Gaussian quadratic forms, one per
sampled vector. No symmetry of `Θ` is needed. -/
theorem trace_mul_coe_wishartGram (Θ : Matrix (Fin p) (Fin p) ℝ)
    (X : ι → EuclideanSpace ℝ (Fin p)) :
    (Θ * (wishartGram X : Matrix (Fin p) (Fin p) ℝ)).trace =
      ∑ r, ⟪X r, Θ.toEuclideanLin (X r)⟫ := by
  rw [coe_wishartGram, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  simp [PiLp.inner_apply, dotProduct]

/-- The Gram sum of a family of Euclidean vectors is positive semidefinite. -/
theorem posSemidef_coe_wishartGram (X : ι → EuclideanSpace ℝ (Fin p)) :
    (wishartGram X : Matrix (Fin p) (Fin p) ℝ).PosSemidef := by
  rw [coe_wishartGram_eq_gram]
  exact Matrix.posSemidef_gram ℝ _

/-- The Gram sum of a family of vectors has rank at most the size of the family. -/
theorem rank_coe_wishartGram_le (X : ι → EuclideanSpace ℝ (Fin p)) :
    (wishartGram X : Matrix (Fin p) (Fin p) ℝ).rank ≤ Fintype.card ι := by
  rw [coe_wishartGram_eq_gram, Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun ι ℝ),
    Matrix.rank_conjTranspose_mul_self]
  exact Matrix.rank_le_card_height _

/-- Gram sums of a finite family are exactly the positive-semidefinite matrices of rank
at most the number of vectors. -/
theorem range_wishartGram {ι : Type*} [Fintype ι] :
    Set.range (wishartGram (p := p) (ι := ι)) =
      {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (A : Matrix (Fin p) (Fin p) ℝ).PosSemidef ∧
          (A : Matrix (Fin p) (Fin p) ℝ).rank ≤ Fintype.card ι} := by
  ext A
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨posSemidef_coe_wishartGram X, rank_coe_wishartGram_le X⟩
  · rintro ⟨hA, hr⟩
    obtain ⟨B, hB⟩ := hA.exists_eq_conjTranspose_mul_self_of_rank_le hr
    refine ⟨fun r ↦ WithLp.toLp 2 (B r), Subtype.ext ?_⟩
    rw [coe_wishartGram, hB]
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- A linear image of the vectors congruates their Gram sum. -/
theorem wishartGram_toEuclideanLin {q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (X : ι → EuclideanSpace ℝ (Fin p)) :
    wishartGram (fun r ↦ Matrix.toEuclideanLin M (X r)) =
      Matrix.symmetricCongruenceLinearMap M (wishartGram X) := by
  refine Subtype.ext ?_
  rw [Matrix.coe_symmetricCongruenceLinearMap_apply, coe_wishartGram, coe_wishartGram]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  simp only [Matrix.ofLp_toLpLin]

/-- Reindexing a finite family of Euclidean vectors by an equivalence leaves its Gram sum
unchanged. -/
theorem wishartGram_comp_equiv {κ : Type*} [Fintype κ] (X : κ → EuclideanSpace ℝ (Fin p))
    (e : ι ≃ κ) :
    wishartGram (fun i ↦ X (e i)) = wishartGram X := by
  refine Subtype.ext ?_
  rw [coe_wishartGram, coe_wishartGram]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- The Gram sum is continuous in the family of vectors. -/
theorem continuous_wishartGram : Continuous (wishartGram (p := p) (ι := ι)) := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_wishartGram]
  refine continuous_finsetSum _ fun r _ ↦ continuous_matrix fun i j ↦ ?_
  simp only [Matrix.vecMulVec_apply]
  refine Continuous.mul ?_ ?_ <;>
    exact (PiLp.continuous_apply 2 _ _).comp (continuous_apply r)

/-- The Gram sum is measurable in the family of vectors. -/
@[fun_prop]
theorem measurable_wishartGram : Measurable (wishartGram (p := p) (ι := ι)) :=
  continuous_wishartGram.measurable

/-! ### The Gaussian-Gram Wishart law -/

/-- The **Gaussian-Gram Wishart law** of degree `ν` and scale `S`: the law of the Gram sum of `ν`
independent centred multivariate Gaussian vectors with covariance `S`.  When `S` is not positive
semidefinite Mathlib's `multivariateGaussian 0 S` is `Measure.dirac 0`, and this law is then
`Measure.dirac 0` too. -/
def wishartGramMeasure (ν : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) :
    Measure (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  (Measure.pi fun _ : Fin ν ↦ multivariateGaussian 0 S).map wishartGram

/-- The Gaussian-Gram law is the image under the Gram sum of the product of its `ν` independent
Gaussian factors.  Transporting a statistic of the law along this identity rewrites it as a
statistic of that product measure, where the `ν` factors are handled one at a time. -/
theorem wishartGramMeasure_eq_map_pi (ν : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) :
    wishartGramMeasure ν S =
      (Measure.pi fun _ : Fin ν ↦ multivariateGaussian 0 S).map wishartGram :=
  (rfl)

instance isProbabilityMeasure_wishartGramMeasure (ν : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) :
    IsProbabilityMeasure (wishartGramMeasure ν S) := by
  rw [wishartGramMeasure]
  exact (Measure.isProbabilityMeasure_map_iff measurable_wishartGram.aemeasurable).2 inferInstance

/-- At degree zero the Gaussian-Gram law is the Dirac mass at the zero matrix. -/
@[simp]
theorem wishartGramMeasure_zero (S : Matrix (Fin p) (Fin p) ℝ) :
    wishartGramMeasure 0 S = Measure.dirac 0 := by
  rw [wishartGramMeasure]
  have h : (wishartGram (p := p) (ι := Fin 0)) = fun _ ↦ 0 :=
    funext fun _ ↦ Subtype.ext (by simp)
  rw [h, Measure.map_const]
  simp

/-- With a scale matrix outside the positive-semidefinite cone, Mathlib totalizes the Gaussian
factor to a Dirac mass, and the Gaussian-Gram law is then the Dirac mass at the zero matrix. -/
@[simp]
theorem wishartGramMeasure_of_not_posSemidef (ν : ℕ) (hS : ¬ S.PosSemidef) :
    wishartGramMeasure ν S = Measure.dirac 0 := by
  rw [wishartGramMeasure]
  simp only [multivariateGaussian_of_not_posSemidef 0 hS]
  rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac,
    Measure.map_dirac' measurable_wishartGram]
  exact congrArg _ (Subtype.ext (by simp))

/-- **The Gram sum of an independent centred Gaussian family is Gaussian-Gram Wishart.** -/
theorem hasLaw_wishartGram_gaussian {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Fin ν → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian 0 S) P) (hindep : iIndepFun X P) :
    HasLaw (fun ω ↦ wishartGram fun r ↦ X r ω) (wishartGramMeasure ν S) P :=
  (hasLaw_map measurable_wishartGram.aemeasurable).comp (hindep.hasLaw_pi hX)

/-! ### Congruence -/

/-- **Congruence by a rectangular matrix carries the Gaussian-Gram law of scale `S` to the one of
scale `M * S * Mᵀ`.**  No rank hypothesis on `M` is needed. -/
theorem map_symmetricCongruenceLinearMap_wishartGramMeasure {q : ℕ} (ν : ℕ)
    (M : Matrix (Fin q) (Fin p) ℝ) (hS : S.PosSemidef) :
    (wishartGramMeasure ν S).map (Matrix.symmetricCongruenceLinearMap M) =
      wishartGramMeasure ν (M * S * Mᵀ) := by
  have hmap : (multivariateGaussian 0 S).map (Matrix.toEuclideanLin M) =
      multivariateGaussian 0 (M * S * Mᵀ) := by
    have h := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) hS M 0
    have hfun : (fun x : EuclideanSpace ℝ (Fin p) ↦
        Matrix.toEuclideanLin M x + (0 : EuclideanSpace ℝ (Fin q))) =
        ⇑(Matrix.toEuclideanLin M) := funext fun x ↦ by rw [add_zero]
    rw [hfun] at h
    simpa using h
  have hcong : Continuous (Matrix.symmetricCongruenceLinearMap M) :=
    LinearMap.continuous_of_finiteDimensional _
  have : ∀ _ : Fin ν, SigmaFinite
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S).map
        (Matrix.toEuclideanLin M)) := fun _ ↦ by rw [hmap]; infer_instance
  rw [wishartGramMeasure, wishartGramMeasure,
    Measure.map_map hcong.measurable measurable_wishartGram]
  have hfun : (Matrix.symmetricCongruenceLinearMap M) ∘ (wishartGram (p := p) (ι := Fin ν)) =
      wishartGram ∘ fun X r ↦ Matrix.toEuclideanLin M (X r) :=
    funext fun X ↦ (wishartGram_toEuclideanLin M X).symm
  rw [hfun, ← Measure.map_map measurable_wishartGram (by fun_prop),
    Measure.pi_map_pi fun _ ↦ (by fun_prop : Measurable _).aemeasurable, hmap]

/-- Congruence by a rectangular matrix sends a Gaussian-Gram Wishart random matrix to the law
whose scale is transformed by the same congruence. The matrix need not have full row rank. -/
theorem _root_.ProbabilityTheory.HasLaw.symmetricCongruenceLinearMap_wishartGramMeasure
    {p q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    {ν : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (wishartGramMeasure ν S) P) (M : Matrix (Fin q) (Fin p) ℝ)
    (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ Matrix.symmetricCongruenceLinearMap M (W ω))
      (wishartGramMeasure ν (M * S * Mᵀ)) P := by
  have hmap : Measurable (Matrix.symmetricCongruenceLinearMap M) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hlaw := (hasLaw_map hmap.aemeasurable).comp hW
  rwa [map_symmetricCongruenceLinearMap_wishartGramMeasure ν M hS] at hlaw

/-- The Gaussian-Gram law of a positive-semidefinite scale `S` is the standard Gaussian-Gram law
pushed forward by the congruence with `CFC.sqrt S`. -/
theorem wishartGramMeasure_eq_map_sqrt (ν : ℕ) (hS : S.PosSemidef) :
    wishartGramMeasure ν S =
      (wishartGramMeasure ν 1).map (Matrix.symmetricCongruenceLinearMap (CFC.sqrt S)) := by
  rw [map_symmetricCongruenceLinearMap_wishartGramMeasure ν _ Matrix.PosSemidef.one]
  refine congrArg _ ?_
  rw [Matrix.mul_one, hS.sqrt_mul_transpose_sqrt]

/-- Scaling a Gaussian-Gram Wishart random matrix by a nonnegative real `c` scales its scale
matrix by `c`. No positive-semidefiniteness assumption on `S` is needed. -/
theorem map_smul_wishartGramMeasure (ν : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    (wishartGramMeasure ν S).map (c • ·) = wishartGramMeasure ν (c • S) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · have h0 : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦ (0 : ℝ) • A) =
        fun _ ↦ 0 := funext fun _ ↦ zero_smul ℝ _
    rw [h0, zero_smul, Measure.map_const]
    simp only [measure_univ, one_smul, wishartGramMeasure_eq_map_pi,
      multivariateGaussian_zero_right, ← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac,
      Measure.map_dirac' measurable_wishartGram]
    exact congrArg Measure.dirac (Subtype.ext (by simp))
  · by_cases hS : S.PosSemidef
    · let M : Matrix (Fin p) (Fin p) ℝ := Real.sqrt c • (1 : Matrix (Fin p) (Fin p) ℝ)
      have hcong : (c • · : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → _) =
          ⇑(Matrix.symmetricCongruenceLinearMap M) := by
        funext A
        refine Subtype.ext ?_
        rw [Matrix.coe_symmetricCongruenceLinearMap_apply]
        simp [M, smul_smul, Real.mul_self_sqrt hcpos.le]
      have hscale : M * S * Mᵀ = c • S := by
        simp [M, smul_smul, Real.mul_self_sqrt hcpos.le]
      rw [hcong, map_symmetricCongruenceLinearMap_wishartGramMeasure ν M hS, hscale]
    · have hS' : ¬ (c • S).PosSemidef := (Matrix.posSemidef_smul_iff_of_pos hcpos).not.2 hS
      rw [wishartGramMeasure_of_not_posSemidef ν hS, wishartGramMeasure_of_not_posSemidef ν hS',
        Measure.map_dirac' (by fun_prop), smul_zero]

/-- Scaling a Gaussian-Gram Wishart random matrix by a nonnegative real `c` scales its scale
matrix by `c`. -/
theorem _root_.ProbabilityTheory.HasLaw.smul_wishartGramMeasure
    {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    {ν : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (wishartGramMeasure ν S) P) {c : ℝ} (hc : 0 ≤ c) :
    HasLaw (fun ω ↦ c • W ω) (wishartGramMeasure ν (c • S)) P := by
  have hlaw := (hasLaw_map (X := (c • ·)) (by fun_prop)).comp hW
  rwa [map_smul_wishartGramMeasure ν S hc] at hlaw

/-! ### Support, rank and singularity -/

/-- **The Gaussian-Gram law is carried by the positive-semidefinite cone.** -/
theorem wishartGramMeasure_setOf_posSemidef (ν : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) :
    wishartGramMeasure ν S
      {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (A : Matrix (Fin p) (Fin p) ℝ).PosSemidef} = 1 := by
  refine le_antisymm prob_le_one ?_
  rw [wishartGramMeasure]
  calc (1 : ℝ≥0∞)
      = (Measure.pi fun _ : Fin ν ↦ multivariateGaussian 0 S) Set.univ := (measure_univ).symm
    _ = (Measure.pi fun _ : Fin ν ↦ multivariateGaussian 0 S)
          (wishartGram ⁻¹' {A | (A : Matrix (Fin p) (Fin p) ℝ).PosSemidef}) := by
        exact congrArg _ (Set.eq_univ_of_forall fun X ↦ posSemidef_coe_wishartGram X).symm
    _ ≤ _ := Measure.le_map_apply measurable_wishartGram.aemeasurable _

/-- A Gaussian-Gram Wishart matrix is positive semidefinite almost everywhere. -/
theorem ae_posSemidef_wishartGramMeasure (ν : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) :
    ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ∂wishartGramMeasure ν S,
      (A : Matrix (Fin p) (Fin p) ℝ).PosSemidef := by
  refine (ae_iff_prob_eq_one ?_).2 (wishartGramMeasure_setOf_posSemidef ν S)
  apply measurableSet_setOfPred.mp
  exact (_root_.isClosed_setOfPred_posSemidef (n := Fin p) (R := ℝ)).measurableSet.preimage
    continuous_subtypeVal.measurable

/-- Every value of the congruated Gram sum has rank at most `min ν S.rank`: the Gram sum of `ν`
vectors caps the rank at `ν`, and congruating by the square root of `S` caps it at `S.rank`. -/
private theorem rank_coe_symmetricCongruence_wishartGram_le (hS : S.PosSemidef)
    (X : Fin ν → EuclideanSpace ℝ (Fin p)) :
    ((Matrix.symmetricCongruenceLinearMap (CFC.sqrt S) (wishartGram X) :
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
        Matrix (Fin p) (Fin p) ℝ).rank ≤ min ν S.rank := by
  rw [Matrix.coe_symmetricCongruenceLinearMap_apply]
  have hstep := Matrix.rank_mul_le_left (CFC.sqrt S * (wishartGram X : Matrix (Fin p) (Fin p) ℝ))
    (CFC.sqrt S)ᵀ
  refine le_min (hstep.trans ((Matrix.rank_mul_le_right _ _).trans ?_))
    (hstep.trans ((Matrix.rank_mul_le_left _ _).trans ?_))
  · simpa using rank_coe_wishartGram_le X
  · exact hS.rank_sqrt.le

/-- **The Gaussian-Gram law of degree `ν` has rank at most `min ν S.rank`.**  With fewer Gaussian
samples than dimensions, or a singular scale matrix, the law lives on singular matrices. -/
theorem wishartGramMeasure_setOf_rank_le (ν : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) :
    wishartGramMeasure ν S
      {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (A : Matrix (Fin p) (Fin p) ℝ).rank ≤ min ν S.rank} = 1 := by
  by_cases hS : S.PosSemidef
  · refine le_antisymm prob_le_one ?_
    rw [wishartGramMeasure_eq_map_sqrt ν hS, wishartGramMeasure,
      Measure.map_map (LinearMap.continuous_of_finiteDimensional _).measurable
        measurable_wishartGram]
    calc (1 : ℝ≥0∞)
        = (Measure.pi fun _ : Fin ν ↦ multivariateGaussian 0 1) Set.univ := (measure_univ).symm
      _ = (Measure.pi fun _ : Fin ν ↦ multivariateGaussian 0 1)
            ((⇑(Matrix.symmetricCongruenceLinearMap (CFC.sqrt S)) ∘ wishartGram) ⁻¹'
              {A | (A : Matrix (Fin p) (Fin p) ℝ).rank ≤ min ν S.rank}) :=
          congrArg _ (Set.eq_univ_of_forall fun X ↦
            rank_coe_symmetricCongruence_wishartGram_le hS X).symm
      _ ≤ _ := Measure.le_map_apply
            (((LinearMap.continuous_of_finiteDimensional _).measurable.comp
              measurable_wishartGram).aemeasurable) _
  · rw [wishartGramMeasure_of_not_posSemidef ν hS]
    refine Measure.dirac_apply_of_mem ?_
    simp

/-- A Gaussian-Gram Wishart matrix has rank at most `min ν S.rank` almost everywhere. -/
theorem ae_rank_le_wishartGramMeasure (ν : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) :
    ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ∂wishartGramMeasure ν S,
      (A : Matrix (Fin p) (Fin p) ℝ).rank ≤ min ν S.rank := by
  refine (ae_iff_prob_eq_one ?_).2 (wishartGramMeasure_setOf_rank_le ν S)
  exact measurableSet_setOfPred.mp (measurableSet_setOfPred_rank_le (min ν S.rank))

/-- **Below the rank threshold the Gaussian-Gram law has no density.**  It is then carried by the
singular symmetric matrices, which are `TauCeti.symmetricLebesgue`-null. -/
theorem mutuallySingular_wishartGramMeasure_symmetricLebesgue (ν : ℕ)
    (S : Matrix (Fin p) (Fin p) ℝ) (hrank : min ν S.rank < p) :
    (wishartGramMeasure ν S).MutuallySingular (symmetricLebesgue p) := by
  refine mutuallySingular_symmetricLebesgue_of_ae_det_eq_zero
    ((ae_rank_le_wishartGramMeasure ν S).mono fun A hle ↦ ?_)
  by_contra hdet
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hle
  omega

/-! ### Convolution -/

/-- Splitting a family indexed by a sum type splits its Gram sum. -/
private theorem wishartGram_piCongrLeft {ν₁ ν₂ : ℕ}
    (Z : Fin ν₁ ⊕ Fin ν₂ → EuclideanSpace ℝ (Fin p)) :
    wishartGram (Equiv.piCongrLeft (fun _ : Fin (ν₁ + ν₂) ↦ EuclideanSpace ℝ (Fin p))
        finSumFinEquiv Z) =
      wishartGram (fun r ↦ Z (Sum.inl r)) + wishartGram (fun r ↦ Z (Sum.inr r)) := by
  refine Subtype.ext ?_
  have hsplit : ∑ i : Fin ν₁ ⊕ Fin ν₂, Matrix.vecMulVec (Z i).ofLp (Z i).ofLp =
      (∑ r : Fin ν₁, Matrix.vecMulVec (Z (Sum.inl r)).ofLp (Z (Sum.inl r)).ofLp) +
        ∑ r : Fin ν₂, Matrix.vecMulVec (Z (Sum.inr r)).ofLp (Z (Sum.inr r)).ofLp :=
    Fintype.sum_sum_type _
  rw [Submodule.coe_add, coe_wishartGram, coe_wishartGram, coe_wishartGram, ← hsplit]
  refine (Fintype.sum_equiv finSumFinEquiv _ _ fun i ↦ ?_).symm
  rw [Equiv.piCongrLeft_apply_apply]

/-- **The degrees of the Gaussian-Gram family add under convolution.** -/
theorem wishartGramMeasure_conv_wishartGramMeasure (ν₁ ν₂ : ℕ)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    wishartGramMeasure ν₁ S ∗ wishartGramMeasure ν₂ S = wishartGramMeasure (ν₁ + ν₂) S := by
  have hsum := (measurePreserving_sumPiEquivProdPi
    fun _ : Fin ν₁ ⊕ Fin ν₂ ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S).map_eq
  have hcongr := (measurePreserving_piCongrLeft
    (fun _ : Fin (ν₁ + ν₂) ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S)
    finSumFinEquiv).map_eq
  rw [Measure.conv, wishartGramMeasure, wishartGramMeasure,
    Measure.map_prod_map _ _ measurable_wishartGram measurable_wishartGram, ← hsum,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    wishartGramMeasure, ← hcongr, Measure.map_map measurable_wishartGram (by fun_prop)]
  congr 1
  funext Z
  rw [MeasurableEquiv.coe_piCongrLeft, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, wishartGram_piCongrLeft]
  rfl

/-- The sum of independent Gaussian-Gram Wishart matrices with a common scale has the sum of
their natural degrees. This includes zero degrees and invalid covariance matrices, whose laws are
Dirac masses at zero. -/
theorem _root_.ProbabilityTheory.IndepFun.hasLaw_add_wishartGramMeasure
    {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    {ν₁ ν₂ : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (wishartGramMeasure ν₁ S) P)
    (hY : HasLaw Y (wishartGramMeasure ν₂ S) P) :
    HasLaw (X + Y) (wishartGramMeasure (ν₁ + ν₂) S) P := by
  rw [← wishartGramMeasure_conv_wishartGramMeasure ν₁ ν₂ S]
  exact hXY.hasLaw_add hX hY

end TauCeti.Probability
