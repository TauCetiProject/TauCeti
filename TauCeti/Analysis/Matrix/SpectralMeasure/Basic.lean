/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
public import TauCeti.Probability.Process.EmpiricalMeasure
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.MeasureTheory.Measure.Dirac

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Empirical spectral measures of matrices

For a Hermitian matrix `A` of positive size `n`, the empirical spectral measure
`L_A = n⁻¹ ∑ᵢ δ_{λᵢ(A)}` is the probability measure on `ℝ` putting mass `1/n` at each eigenvalue,
counted with multiplicity. For a general complex square matrix, the eigenvalue measure is the
probability measure `n⁻¹ ∑ δ_z` on `ℂ`, the sum running over the roots of the characteristic
polynomial with algebraic multiplicity. These are the basic objects of random matrix theory:
global laws such as the semicircle and circular laws are limit theorems for them.

Both measures are built from `TauCeti.Probability.empiricalMeasureOfFintype`, whose evaluation,
integration and pushforward API applies to them directly. The Hermitian measure depends only on the
characteristic polynomial, not on the basis or on the eigenvector choice, and its pushforward along
`ℝ → ℂ` is the eigenvalue measure. The eigenvalue measure of a nilpotent matrix is the Dirac mass at
`0`; this records that roots are counted with algebraic, not geometric, multiplicity.

The spectral measure depends continuously on the Hermitian matrix for the weak topology and
measurably for the entrywise measurable structure. Thus a measurable random Hermitian matrix
has a measurable empirical spectral measure, including when eigenvalues collide.

The moments and the resolvent transform of the Hermitian spectral measure are normalized traces:
`∫ x ^ k dL_A = n⁻¹ Re tr (A ^ k)` and, off the spectrum, `m_{L_A}(z) = n⁻¹ tr (A - z • 1)⁻¹`.
These identities turn the moment method and the resolvent method for global laws into
computations with traces of matrices.

If `A.charpoly = X ^ k * B.charpoly`, the spectral measure of `A` is the mixture of that of `B`
and of the Dirac mass at `0`, with weights proportional to the size of `B` and to `k`. For the
Gram matrices of a `card m × card n` matrix `A` with `card m ≤ card n` this is the exact
zero-mass correction `L_{AᴴA} = (card m / card n) L_{AAᴴ} + (1 - card m / card n) δ₀`, and with
`k = card n - card m` the resolvent transforms satisfy the companion identity
`m_{L_{AᴴA}}(z) = (card m / card n) m_{L_{AAᴴ}}(z) - (k / card n) z⁻¹`. These relate the
spectral measures of a sample covariance matrix `X * Xᴴ / n` and of its companion `Xᴴ * X / n`.

## Main definitions

* `Matrix.spectralMeasure A hA` — the empirical spectral measure of a Hermitian matrix;
* `Matrix.eigenvalueMeasure A` — the empirical measure of the characteristic roots of a complex
  square matrix.

## Main results

* `Matrix.integrable_spectralMeasure` — every function is integrable against a spectral measure;
* `Matrix.spectralMeasure_eq_of_charpoly_eq` — Hermitian matrices with the same characteristic
  polynomial have the same spectral measure;
* `Matrix.spectralMeasure_units_conj`, `Matrix.eigenvalueMeasure_units_conj` — both measures are
  invariant under conjugation by an invertible matrix;
* `Matrix.IsHermitian.spectralMeasure_pos_iff` — the spectral measure charges a set if and only if
  some eigenvalue lies in it;
* `Matrix.eigenvalueMeasure_apply` — the eigenvalue measure of a set is the proportion of
  characteristic roots in it, counted with algebraic multiplicity;
* `Matrix.map_spectralMeasure_ofReal` — for a complex Hermitian matrix, the eigenvalue measure is
  the pushforward of the spectral measure along `ℝ → ℂ`;
* `Matrix.spectralMeasure_apply_singleton_zero` — the zero atom has mass equal to the normalized
  nullity;
* `Matrix.charpoly_roots_filter_ne_zero_mul_eq` — rectangular products have the same nonzero
  characteristic roots, counted with multiplicity;
* `Matrix.gram_spectralMeasure_moments_mul_card_eq` — their positive spectral moments agree after
  weighting by the matrix dimensions;
* `Matrix.PosSemidef.ae_mem_Ici_spectralMeasure` — the spectral measure of a positive-semidefinite
  matrix is concentrated on the nonnegative reals;
* `Matrix.IsHermitian.ae_norm_le_l2_opNorm_spectralMeasure` — the spectral measure is concentrated
  on the ball whose radius is the Euclidean operator norm of the matrix;
* `Matrix.eigenvalueMeasure_toMeasure_of_isNilpotent` — a nilpotent matrix has eigenvalue measure
  `δ₀`;
* `Matrix.integral_pow_spectralMeasure`, `Matrix.ofReal_integral_pow_spectralMeasure` — the `k`-th
  moment of the spectral measure is the normalized trace of `A ^ k`;
* `Matrix.resolventTransform_spectralMeasure` — the resolvent transform of the spectral measure is
  the normalized trace of the resolvent `(A - z • 1)⁻¹`;
* `Matrix.spectralMeasure_toMeasure_of_charpoly_eq_X_pow_mul`,
  `Matrix.integral_spectralMeasure_of_charpoly_eq_X_pow_mul` and
  `Matrix.resolventTransform_spectralMeasure_of_charpoly_eq_X_pow_mul` — the spectral measure, its
  integrals and its resolvent transform when `A.charpoly = X ^ k * B.charpoly`;
* `Matrix.spectralMeasure_conjTranspose_mul_self`, `Matrix.spectralMeasure_mul_conjTranspose_self`
  — the zero-mass correction between the spectral measures of `Aᴴ * A` and `A * Aᴴ`;
* `Matrix.IsHermitian.spectralMeasure_real_apply` — the spectral measure of a measurable set is the
  proportion of sorted eigenvalues in it;
* `Matrix.IsHermitian.spectralMeasure_real_Iic`, `Matrix.IsHermitian.spectralMeasure_real_Ioi` —
  the distribution function of the spectral measure is the proportion of eigenvalues at most `t`,
  and its right tail is the proportion of eigenvalues above `t`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.1.
* T. Tao, *Topics in Random Matrix Theory*, American Mathematical Society (2012), §2.4.
-/

public section

noncomputable section

open MeasureTheory Polynomial TauCeti.Probability
open scoped ComplexOrder ENNReal

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

variable [Nonempty n]

/-- The empirical spectral measure `L_A = (card n)⁻¹ ∑ᵢ δ_{λᵢ(A)}` of a Hermitian matrix of
positive size, with the eigenvalues counted with multiplicity. -/
def spectralMeasure (A : Matrix n n 𝕜) (hA : A.IsHermitian) : ProbabilityMeasure ℝ :=
  empiricalMeasureOfFintype hA.eigenvalues

/-- The spectral measure is the empirical measure of the eigenvalue family. -/
theorem spectralMeasure_def (A : Matrix n n 𝕜) (hA : A.IsHermitian) :
    A.spectralMeasure hA = empiricalMeasureOfFintype hA.eigenvalues :=
  (rfl)

/-- The spectral measure is the empirical measure of the decreasingly sorted eigenvalues. -/
theorem spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀ (A : Matrix n n 𝕜)
    (hA : A.IsHermitian) :
    A.spectralMeasure hA = empiricalMeasureOfFintype hA.eigenvalues₀ :=
  empiricalMeasureOfFintype_comp_equiv _ hA.eigenvalues₀

/-- The empirical spectral measure of a Hermitian matrix charges a set if and only if some
eigenvalue lies in it. The set need not be measurable. -/
theorem IsHermitian.spectralMeasure_pos_iff {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {s : Set ℝ} :
    0 < (A.spectralMeasure hA : Measure ℝ) s ↔ ∃ k, hA.eigenvalues₀ k ∈ s := by
  rw [spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    empiricalMeasureOfFintype_pos_iff]

open scoped Matrix.Norms.L2Operator in
/-- The spectral measure of a Hermitian matrix is concentrated on the ball whose radius is the
Euclidean operator norm. -/
theorem IsHermitian.ae_norm_le_l2_opNorm_spectralMeasure {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : ∀ᵐ x ∂(A.spectralMeasure hA : Measure ℝ), ‖x‖ ≤ ‖A‖ := by
  rw [ae_iff, ← nonpos_iff_eq_zero, ← not_lt, hA.spectralMeasure_pos_iff]
  exact fun ⟨k, hk⟩ ↦ hk (hA.norm_eigenvalues₀_le_l2_opNorm k)

/-- Applying a real star-algebra homomorphism entrywise preserves the spectral measure of a
Hermitian matrix. In particular, real symmetric matrices have the same spectral measure when
viewed as complex Hermitian matrices. -/
@[simp]
theorem spectralMeasure_map {𝕜' : Type*} [RCLike 𝕜'] (A : Matrix n n 𝕜)
    (f : 𝕜 →⋆ₐ[ℝ] 𝕜') (hAf : (A.map f).IsHermitian) :
    (A.map f).spectralMeasure hAf =
      A.spectralMeasure ((isHermitian_map_iff (map_star f) f.toRingHom.injective).mp hAf) := by
  have hA := (isHermitian_map_iff (map_star f) f.toRingHom.injective).mp hAf
  rw [spectralMeasure_def, spectralMeasure_def]
  apply empiricalMeasureOfFintype_eq_of_map_univ_val_eq
  have h := congrArg (Multiset.map RCLike.re)
    (hA.splits_charpoly.roots_map f.toRingHom)
  have hchar : (A.map f).charpoly = A.charpoly.map f.toRingHom := charpoly_map A _
  rw [← hchar, hAf.roots_charpoly_eq_eigenvalues,
    hA.roots_charpoly_eq_eigenvalues] at h
  have hf (r : ℝ) : f (r : 𝕜) = (r : 𝕜') := f.commutes r
  simpa [Multiset.map_map, Function.comp_def, hf] using h

/-- Viewing a real symmetric matrix over an `RCLike` field preserves its spectral measure. -/
@[simp]
theorem spectralMeasure_map_algebraMap (A : Matrix n n ℝ)
    (hA : (A.map (algebraMap ℝ 𝕜)).IsHermitian) :
    (A.map (algebraMap ℝ 𝕜)).spectralMeasure hA =
      A.spectralMeasure ((isHermitian_map_iff (map_star (RCLike.ofRealStarAlgHom 𝕜))
        (algebraMap ℝ 𝕜).injective).mp hA) :=
  spectralMeasure_map A (RCLike.ofRealStarAlgHom 𝕜) hA

/-- Viewing a real symmetric matrix as a complex Hermitian matrix preserves its spectral
measure. -/
@[simp]
theorem spectralMeasure_map_ofReal (A : Matrix n n ℝ)
    (hA : (A.map ((↑) : ℝ → ℂ)).IsHermitian) :
    (A.map ((↑) : ℝ → ℂ)).spectralMeasure hA =
      A.spectralMeasure ((isHermitian_map_iff (map_star (RCLike.ofRealStarAlgHom ℂ))
        Complex.ofReal_injective).mp hA) :=
  spectralMeasure_map A (RCLike.ofRealStarAlgHom ℂ) hA

/-- The empirical spectral measure depends continuously on the Hermitian matrix for the weak
topology on probability measures. -/
@[fun_prop]
theorem continuous_spectralMeasure :
    Continuous (fun A : {A : Matrix n n 𝕜 // A.IsHermitian} => A.val.spectralMeasure A.property)
        := by
  simp_rw [spectralMeasure_def]
  exact continuous_empiricalMeasureOfFintype.comp continuous_eigenvalues

/-- The empirical spectral measure is measurable for the entrywise Borel structure on Hermitian
matrices and the evaluation σ-algebra on probability measures. -/
@[fun_prop]
theorem measurable_spectralMeasure [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (fun A : {A : Matrix n n 𝕜 // A.IsHermitian} => A.val.spectralMeasure A.property)
        := by
  simp_rw [spectralMeasure_def]
  exact measurable_empiricalMeasureOfFintype.comp measurable_eigenvalues

/-- The spectral measure of a set is the proportion of eigenvalues in it, counted with
multiplicity. -/
theorem spectralMeasure_apply (A : Matrix n n 𝕜) (hA : A.IsHermitian) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (A.spectralMeasure hA : Measure ℝ) s =
      ((Fintype.card n : ℕ) : ℝ≥0∞)⁻¹ * ∑ i, s.indicator 1 (hA.eigenvalues i) :=
  empiricalMeasureOfFintype_apply hs

open Finset in
/-- The mass that the spectral measure gives to a measurable set is the proportion of sorted
eigenvalues in the set, counted with multiplicity. -/
theorem IsHermitian.spectralMeasure_real_apply {A : Matrix n n 𝕜} (hA : A.IsHermitian) {s : Set ℝ}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    (A.spectralMeasure hA : Measure ℝ).real s =
      (#{i | hA.eigenvalues₀ i ∈ s} : ℝ) / Fintype.card n := by
  rw [Measure.real, spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure,
    empiricalFiniteMeasure_apply_eq_card_filter hs, Fintype.card_fin]
  simp [div_eq_inv_mul]

open Finset in
/-- The distribution function of the spectral measure at `t` is the proportion of eigenvalues at
most `t`, counted with multiplicity. -/
theorem IsHermitian.spectralMeasure_real_Iic {A : Matrix n n 𝕜} (hA : A.IsHermitian) (t : ℝ) :
    (A.spectralMeasure hA : Measure ℝ).real (Set.Iic t) =
      (#{i | hA.eigenvalues₀ i ≤ t} : ℝ) / Fintype.card n := by
  simpa only [Set.mem_Iic] using hA.spectralMeasure_real_apply (measurableSet_Iic (a := t))

open Finset in
/-- The mass of the spectral measure above `t` is the proportion of eigenvalues above `t`, counted
with multiplicity. -/
theorem IsHermitian.spectralMeasure_real_Ioi {A : Matrix n n 𝕜} (hA : A.IsHermitian) (t : ℝ) :
    (A.spectralMeasure hA : Measure ℝ).real (Set.Ioi t) =
      (#{i | t < hA.eigenvalues₀ i} : ℝ) / Fintype.card n := by
  simpa only [Set.mem_Ioi] using hA.spectralMeasure_real_apply (measurableSet_Ioi (a := t))

/-- The spectral measure's atom at zero is the proportion of zero eigenvalues, expressed in terms
of the matrix rank. -/
theorem spectralMeasure_apply_singleton_zero (A : Matrix n n 𝕜) (hA : A.IsHermitian) :
    (A.spectralMeasure hA : Measure ℝ) {0} =
      ((Fintype.card n : ℕ) : ℝ≥0∞)⁻¹ *
        ((Fintype.card n - A.rank : ℕ) : ℝ≥0∞) := by
  have hcard : Fintype.card {i // hA.eigenvalues i = 0} = Fintype.card n - A.rank := by
    have hpartition :=
      Fintype.card_subtype_compl fun i : n => hA.eigenvalues i ≠ 0
    rw [← hA.rank_eq_card_non_zero_eigs] at hpartition
    simpa using hpartition
  have hsum :
      ∑ i, ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (hA.eigenvalues i) =
        (Fintype.card {i // hA.eigenvalues i = 0} : ℝ≥0∞) := by
    simp [Set.indicator_apply, Fintype.card_subtype]
  rw [spectralMeasure_apply A hA (measurableSet_singleton 0), hsum, hcard]

/-- The spectral measure of a positive-semidefinite matrix is concentrated on the nonnegative
reals. -/
theorem PosSemidef.ae_mem_Ici_spectralMeasure {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    ∀ᵐ x ∂(A.spectralMeasure hA.isHermitian : Measure ℝ), x ∈ Set.Ici 0 := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ x ∈ Set.Ici 0} = Set.Iio 0 := by
    ext x
    simp
  rw [hset, spectralMeasure_apply A hA.isHermitian measurableSet_Iio]
  have hsum :
      ∑ i, (Set.Iio 0).indicator (1 : ℝ → ℝ≥0∞) (hA.isHermitian.eigenvalues i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [not_lt.mpr (hA.eigenvalues_nonneg i)]
  rw [hsum]
  simp

/-- Integrating against the spectral measure is averaging over the eigenvalues. -/
theorem integral_spectralMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : Matrix n n 𝕜) (hA : A.IsHermitian) (f : ℝ → E) :
    ∫ x, f x ∂(A.spectralMeasure hA : Measure ℝ) =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ • ∑ i, f (hA.eigenvalues i) := by
  rw [spectralMeasure_def, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass]

/-- Every function is integrable against the spectral measure, a finite average of Dirac
masses. -/
theorem integrable_spectralMeasure {E : Type*} [NormedAddCommGroup E] (A : Matrix n n 𝕜)
    (hA : A.IsHermitian) (f : ℝ → E) : Integrable f (A.spectralMeasure hA : Measure ℝ) := by
  rw [spectralMeasure_def, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype]
  exact integrable_empiricalFiniteMeasure f

/-- Integrating against the spectral measure is averaging over the decreasingly sorted
eigenvalues. -/
theorem integral_spectralMeasure_eq_sum_eigenvalues₀ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : Matrix n n 𝕜) (hA : A.IsHermitian) (f : ℝ → E) :
    ∫ x, f x ∂(A.spectralMeasure hA : Measure ℝ) =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ • ∑ i, f (hA.eigenvalues₀ i) := by
  rw [spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin]

/-- Integrating a continuous function against a Hermitian spectral measure depends
continuously on the matrix. The test function need not be bounded. -/
@[fun_prop] theorem continuous_integral_spectralMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) :
    Continuous (fun A : {A : Matrix n n 𝕜 // A.IsHermitian} ↦
      ∫ x, f x ∂(A.val.spectralMeasure A.property : Measure ℝ)) := by
  simp_rw [integral_spectralMeasure_eq_sum_eigenvalues₀]
  exact (continuous_finsetSum _ fun i _ ↦
    hf.comp ((continuous_apply i).comp continuous_eigenvalues₀)).const_smul _

/-- Hermitian matrices with the same characteristic polynomial have the same spectral measure.
In particular the spectral measure does not depend on a choice of basis. -/
theorem spectralMeasure_eq_of_charpoly_eq {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) :
    A.spectralMeasure hA = B.spectralMeasure hB := by
  rw [spectralMeasure_def, spectralMeasure_def, (hA.eigenvalues_eq_eigenvalues_iff hB).2 h]

/-- The spectral measure of a real diagonal is the empirical measure of its diagonal entries,
including repetitions. -/
@[simp]
theorem spectralMeasure_diagonal (d : n → ℝ) :
    (diagonal (fun i ↦ (d i : 𝕜))).spectralMeasure
      (isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)) =
        empiricalMeasureOfFintype d := by
  rw [spectralMeasure_def]
  apply empiricalMeasureOfFintype_eq_of_map_univ_val_eq
  apply Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜))
  rw [Multiset.map_map, ← IsHermitian.roots_charpoly_eq_eigenvalues]
  rw [charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- The spectral measure of the identity matrix is the Dirac mass at one. -/
@[simp]
theorem spectralMeasure_one :
    (1 : Matrix n n 𝕜).spectralMeasure isHermitian_one =
      (Measure.dirac (1 : ℝ)).toProbabilityMeasure := by
  have h := spectralMeasure_diagonal (𝕜 := 𝕜) (n := n) fun _ ↦ 1
  simp only [RCLike.ofReal_one, diagonal_one] at h
  rw [h]
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [empiricalMeasureOfFintype_toMeasure, Measure.coe_toProbabilityMeasure, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ENNReal, smul_smul,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_smul]

/-- Conjugating a Hermitian matrix by an invertible matrix does not change its spectral measure,
provided the conjugate is again Hermitian. -/
@[simp]
theorem spectralMeasure_units_conj {A : Matrix n n 𝕜} (hA : A.IsHermitian) (M : (Matrix n n 𝕜)ˣ)
    (hMA : (M.val * A * M.val⁻¹).IsHermitian) :
    (M.val * A * M.val⁻¹).spectralMeasure hMA = A.spectralMeasure hA :=
  spectralMeasure_eq_of_charpoly_eq hMA hA (charpoly_units_conj M A)

/-- The Lebesgue integral against the spectral measure is the average over the eigenvalues. -/
theorem lintegral_spectralMeasure (A : Matrix n n 𝕜) (hA : A.IsHermitian) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(A.spectralMeasure hA : Measure ℝ) =
      ((Fintype.card n : ℕ) : ℝ≥0∞)⁻¹ * ∑ i, f (hA.eigenvalues i) := by
  simp [spectralMeasure_def, lintegral_finsetSum_measure, lintegral_dirac, Finset.mul_sum]

/-- The Lebesgue integral of `‖x ^ k‖` against the spectral measure of a Hermitian matrix `A` is
at most `((card n) * ∑ i, ∑ j, ‖A i j‖) ^ k`. -/
theorem lintegral_ofReal_norm_pow_spectralMeasure_le (A : Matrix n n 𝕜) (hA : A.IsHermitian)
    (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal ‖x ^ k‖ ∂(A.spectralMeasure hA : Measure ℝ) ≤
      ENNReal.ofReal (((Fintype.card n : ℝ) * ∑ i, ∑ j, ‖A i j‖) ^ k) := by
  set S : ℝ := ∑ i, ∑ j, ‖A i j‖
  set M : ℝ := (Fintype.card n : ℝ) * S
  have hentry (i j : n) : ‖A i j‖ ≤ S :=
    (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ i))
  have heig (r : Fin (Fintype.card n)) : ‖hA.eigenvalues₀ r ^ k‖ ≤ M ^ k := by
    have habs : |hA.eigenvalues₀ r| ≤ M := hA.abs_eigenvalues₀_le_of_entry_le hentry r
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs k
  rw [spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    lintegral_empiricalMeasureOfFintype (by fun_prop), Fintype.card_fin]
  calc ((Fintype.card n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ r : Fin (Fintype.card n), ENNReal.ofReal ‖hA.eigenvalues₀ r ^ k‖
      ≤ ((Fintype.card n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ _r : Fin (Fintype.card n), ENNReal.ofReal (M ^ k) := by
        gcongr with r
        exact heig r
    _ = ((Fintype.card n : ℕ) : ℝ≥0∞)⁻¹ *
          (((Fintype.card n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (M ^ k)) := by
        simp [Fintype.card_fin]
    _ = ENNReal.ofReal (M ^ k) :=
        ENNReal.inv_mul_cancel_left (by simp) (by simp)

/-- The empirical measure `(card n)⁻¹ ∑ δ_z` of a complex square matrix of positive size, the
sum running over the roots `z` of its characteristic polynomial with algebraic multiplicity. -/
def eigenvalueMeasure (A : Matrix n n ℂ) : ProbabilityMeasure ℂ :=
  empiricalMeasureOfFintype fun z : A.charpoly.roots => (z : ℂ)

/-- The eigenvalue measure is the empirical measure of the family of characteristic roots, indexed
by the elements of the root multiset. -/
theorem eigenvalueMeasure_def (A : Matrix n n ℂ) :
    A.eigenvalueMeasure = empiricalMeasureOfFintype fun z : A.charpoly.roots => (z : ℂ) :=
  (rfl)

/-- The measure underlying the eigenvalue measure is the normalized sum of the Dirac masses at the
characteristic roots, counted with algebraic multiplicity. -/
theorem eigenvalueMeasure_toMeasure (A : Matrix n n ℂ) :
    (A.eigenvalueMeasure : Measure ℂ) =
      ((Fintype.card n : ℕ) : ℝ≥0∞)⁻¹ • (A.charpoly.roots.map Measure.dirac).sum := by
  rw [eigenvalueMeasure_def, empiricalMeasureOfFintype_toMeasure, ← Finset.smul_sum,
    Finset.sum_eq_multiset_sum, Multiset.map_univ, Multiset.card_coe,
    IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]

/-- The eigenvalue measure of a set is the proportion of characteristic roots in it, counted with
algebraic multiplicity. -/
theorem eigenvalueMeasure_apply (A : Matrix n n ℂ) {s : Set ℂ} [DecidablePred (· ∈ s)] :
    (A.eigenvalueMeasure : Measure ℂ) s =
      ((Fintype.card n : ℕ) : ℝ≥0∞)⁻¹ * Multiset.card (A.charpoly.roots.filter (· ∈ s)) := by
  rw [eigenvalueMeasure_toMeasure, _root_.smul_apply, smul_eq_mul,
    Multiset.measure_apply_sum_map_dirac]

/-- Integrating against the eigenvalue measure is averaging over the characteristic roots,
counted with algebraic multiplicity. -/
theorem integral_eigenvalueMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : Matrix n n ℂ) (f : ℂ → E) :
    ∫ z, f z ∂(A.eigenvalueMeasure : Measure ℂ) =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ • (A.charpoly.roots.map f).sum := by
  rw [eigenvalueMeasure_def, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass, Finset.sum_eq_multiset_sum,
    Multiset.map_univ, Multiset.card_coe, IsAlgClosed.card_roots_eq_natDegree,
    charpoly_natDegree_eq_dim]

/-- The eigenvalue measure of a diagonal matrix is the empirical measure of its diagonal entries,
including repetitions. -/
@[simp]
theorem eigenvalueMeasure_diagonal (d : n → ℂ) :
    (diagonal d).eigenvalueMeasure = empiricalMeasureOfFintype d := by
  rw [eigenvalueMeasure_def]
  apply empiricalMeasureOfFintype_eq_of_map_univ_val_eq
  rw [Multiset.map_univ_coe, roots_charpoly_diagonal]

/-- The measure underlying the eigenvalue measure of a diagonal matrix is the normalized sum of the
Dirac masses at its diagonal entries. -/
theorem eigenvalueMeasure_toMeasure_diagonal (d : n → ℂ) :
    ((diagonal d).eigenvalueMeasure : Measure ℂ) =
      ((Fintype.card n : ℕ) : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (d i) := by
  rw [eigenvalueMeasure_diagonal, empiricalMeasureOfFintype_toMeasure, Finset.smul_sum]

/-- Integrating against the eigenvalue measure of a diagonal matrix is averaging over its
diagonal entries. -/
theorem integral_eigenvalueMeasure_diagonal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (d : n → ℂ) (f : ℂ → E) :
    ∫ z, f z ∂((diagonal d).eigenvalueMeasure : Measure ℂ) =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ • ∑ i, f (d i) := by
  rw [eigenvalueMeasure_diagonal, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass]

/-- The eigenvalue measure of a `1 × 1` matrix is the Dirac mass at its only entry. -/
theorem eigenvalueMeasure_of_subsingleton [Subsingleton n] (A : Matrix n n ℂ) (i : n) :
    A.eigenvalueMeasure = (Measure.dirac (A i i)).toProbabilityMeasure := by
  have hA : A = diagonal fun _ ↦ A i i := by
    ext j k
    rw [Subsingleton.elim j i, Subsingleton.elim k i, diagonal_apply_eq]
  have : Unique n := uniqueOfSubsingleton i
  apply ProbabilityMeasure.toMeasure_injective
  rw [hA, eigenvalueMeasure_toMeasure_diagonal]
  simp

/-- Conjugating a complex square matrix by an invertible matrix does not change its eigenvalue
measure. -/
@[simp]
theorem eigenvalueMeasure_units_conj (M : (Matrix n n ℂ)ˣ) (A : Matrix n n ℂ) :
    (M.val * A * M.val⁻¹).eigenvalueMeasure = A.eigenvalueMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [eigenvalueMeasure_toMeasure, eigenvalueMeasure_toMeasure, charpoly_units_conj]

/-- For a complex Hermitian matrix, the eigenvalue measure is the pushforward of the spectral
measure along `ℝ → ℂ`. -/
theorem map_spectralMeasure_ofReal (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (A.spectralMeasure hA).map Complex.ofReal = A.eigenvalueMeasure := by
  rw [spectralMeasure_def, map_empiricalMeasureOfFintype Complex.measurable_ofReal,
    eigenvalueMeasure_def]
  apply empiricalMeasureOfFintype_eq_of_map_univ_val_eq
  rw [Multiset.map_univ_coe, hA.roots_charpoly_eq_eigenvalues, RCLike.ofReal_eq_complex_ofReal]

/-- A nilpotent complex matrix of positive size has eigenvalue measure `δ₀`: its characteristic
polynomial is `X ^ n`, whose root `0` has algebraic multiplicity `n`. -/
theorem eigenvalueMeasure_toMeasure_of_isNilpotent {A : Matrix n n ℂ} (hA : IsNilpotent A) :
    (A.eigenvalueMeasure : Measure ℂ) = Measure.dirac 0 := by
  have hchar : A.charpoly = X ^ Fintype.card n :=
    sub_eq_zero.mp (isNilpotent_charpoly_sub_pow_of_isNilpotent hA).eq_zero
  rw [eigenvalueMeasure_toMeasure, hchar, roots_X_pow, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_smul]

/-- The `k`-th moment of the spectral measure of a Hermitian matrix is the normalized trace of
`A ^ k`: `∫ x ^ k dL_A = (card n)⁻¹ * Re tr (A ^ k)`. -/
theorem integral_pow_spectralMeasure (A : Matrix n n 𝕜) (hA : A.IsHermitian) (k : ℕ) :
    ∫ x, x ^ k ∂(A.spectralMeasure hA : Measure ℝ) =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ * RCLike.re (A ^ k).trace := by
  rw [integral_spectralMeasure, smul_eq_mul, hA.trace_pow_eq_sum_eigenvalues_pow, map_sum]
  simp_rw [← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Cast into `𝕜`, the `k`-th moment of the spectral measure of a Hermitian matrix is the
normalized trace of `A ^ k` without taking a real part, since `A ^ k` is Hermitian. -/
theorem ofReal_integral_pow_spectralMeasure (A : Matrix n n 𝕜) (hA : A.IsHermitian) (k : ℕ) :
    ((∫ x, x ^ k ∂(A.spectralMeasure hA : Measure ℝ) : ℝ) : 𝕜) =
      ((Fintype.card n : ℕ) : 𝕜)⁻¹ * (A ^ k).trace := by
  simp [integral_spectralMeasure, hA.trace_pow_eq_sum_eigenvalues_pow]

/-- The positive moments of the two Gram-matrix spectral measures agree after weighting by the
dimensions of their respective matrices, over any `RCLike` field and finite nonempty index types. -/
theorem gram_spectralMeasure_moments_mul_card_eq {p q : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] [Fintype q] [DecidableEq q] [Nonempty q] (X : Matrix p q 𝕜) {k : ℕ}
    (hk : k ≠ 0) :
    (Fintype.card q : ℝ) *
        ∫ x, x ^ k ∂((Xᴴ * X).spectralMeasure
          (by simpa using isHermitian_mul_conjTranspose_self Xᴴ) : Measure ℝ) =
      (Fintype.card p : ℝ) *
        ∫ x, x ^ k ∂((X * Xᴴ).spectralMeasure
          (isHermitian_mul_conjTranspose_self X) : Measure ℝ) := by
  rw [integral_pow_spectralMeasure, integral_pow_spectralMeasure,
    ← Matrix.trace_mul_pow_comm_of_ne_zero Xᴴ X hk]
  have hp : (Fintype.card p : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card p).ne'
  have hq : (Fintype.card q : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card q).ne'
  field_simp [hp, hq]

/-- Off the spectrum, the resolvent transform `m(z) = ∫ (x - z)⁻¹ dL_A(x)` of the spectral measure
of a complex Hermitian matrix is the normalized trace of its resolvent `(A - z • 1)⁻¹`. -/
theorem resolventTransform_spectralMeasure (A : Matrix n n ℂ) (hA : A.IsHermitian) {z : ℂ}
    (hz : z ∉ spectrum ℂ A) :
    resolventTransform (A.spectralMeasure hA : Measure ℝ) z = A.normalizedResolventTrace z := by
  rw [normalizedResolventTrace_def, resolventTransform_apply, integral_spectralMeasure,
    hA.trace_inv_sub_smul_one hz,
    Complex.real_smul]
  simp [resolvent, Ring.inverse_eq_inv']

section CharpolyXPowMul

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

/-- If the characteristic polynomial of a Hermitian matrix `A` of size `card n` is `X ^ k` times
that of a Hermitian matrix `B` of size `card m`, then `L_A` is the mixture of `L_B` and of the
Dirac mass at `0`, with weights `card m / card n` and `k / card n`. -/
theorem spectralMeasure_toMeasure_of_charpoly_eq_X_pow_mul {A : Matrix n n 𝕜} {B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {k : ℕ} (h : A.charpoly = X ^ k * B.charpoly) :
    (A.spectralMeasure hA : Measure ℝ) =
      ((Fintype.card m : ℝ≥0∞) / Fintype.card n) • (B.spectralMeasure hB : Measure ℝ) +
        ((k : ℝ≥0∞) / Fintype.card n) • Measure.dirac 0 := by
  have hm : ((Fintype.card m : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  simp only [spectralMeasure_def, empiricalMeasureOfFintype_toMeasure, ← Finset.smul_sum,
    hA.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hB h Measure.dirac, smul_add, smul_smul,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞ k]
  rw [add_comm]
  congr 2
  · rw [div_eq_mul_inv, mul_comm, ENNReal.inv_mul_cancel_left hm (by simp)]
  · rw [ENNReal.div_eq_inv_mul]

/-- If the characteristic polynomial of a Hermitian matrix `A` of size `card n` is `X ^ k` times
that of a Hermitian matrix `B` of size `card m`, then integrating against `L_A` is the weighted
average of integrating against `L_B` and evaluating at `0`, with weights `card m / card n` and
`k / card n`. -/
theorem integral_spectralMeasure_of_charpoly_eq_X_pow_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : Matrix n n 𝕜} {B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {k : ℕ} (h : A.charpoly = X ^ k * B.charpoly)
    (f : ℝ → E) :
    ∫ x, f x ∂(A.spectralMeasure hA : Measure ℝ) =
      ((Fintype.card m : ℝ) / Fintype.card n) • ∫ x, f x ∂(B.spectralMeasure hB : Measure ℝ) +
        ((k : ℝ) / Fintype.card n) • f 0 := by
  have hm : ((Fintype.card m : ℕ) : ℝ) ≠ 0 := by simp
  rw [integral_spectralMeasure, integral_spectralMeasure,
    hA.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hB h f]
  match_scalars <;> field_simp

/-- If the characteristic polynomial of a complex Hermitian matrix `A` of size `card n` is `X ^ k`
times that of a complex Hermitian matrix `B` of size `card m`, then the resolvent transforms of
their spectral measures satisfy
`m_{L_A}(z) = (card m / card n) m_{L_B}(z) - (k / card n) z⁻¹`. -/
theorem resolventTransform_spectralMeasure_of_charpoly_eq_X_pow_mul {A : Matrix n n ℂ}
    {B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {k : ℕ}
    (h : A.charpoly = X ^ k * B.charpoly) (z : ℂ) :
    resolventTransform (A.spectralMeasure hA : Measure ℝ) z =
      (Fintype.card m / Fintype.card n : ℂ) *
          resolventTransform (B.spectralMeasure hB : Measure ℝ) z -
        (k / Fintype.card n : ℂ) * z⁻¹ := by
  rw [resolventTransform_apply, resolventTransform_apply,
    integral_spectralMeasure_of_charpoly_eq_X_pow_mul hA hB h, Complex.real_smul,
    Complex.real_smul]
  simp [resolvent, Ring.inverse_eq_inv', sub_eq_add_neg]

/-- For a matrix `A` with `card m ≤ card n` rows and columns, the spectral measure of the
`card n × card n` Gram matrix `Aᴴ * A` is that of `A * Aᴴ` with the missing mass at `0`:
`L_{AᴴA} = (card m / card n) L_{AAᴴ} + (1 - card m / card n) δ₀`. -/
theorem spectralMeasure_conjTranspose_mul_self (A : Matrix m n 𝕜)
    (hle : Fintype.card m ≤ Fintype.card n) :
    ((Aᴴ * A).spectralMeasure (isHermitian_conjTranspose_mul_self A) : Measure ℝ) =
      ((Fintype.card m : ℝ≥0∞) / Fintype.card n) •
          ((A * Aᴴ).spectralMeasure (isHermitian_mul_conjTranspose_self A) : Measure ℝ) +
        (1 - (Fintype.card m : ℝ≥0∞) / Fintype.card n) • Measure.dirac 0 := by
  rw [spectralMeasure_toMeasure_of_charpoly_eq_X_pow_mul _ _ (charpoly_mul_comm_of_le Aᴴ A hle),
    ENNReal.natCast_sub, ENNReal.sub_div (fun _ _ => by simp), ENNReal.div_self (by simp) (by simp)]

/-- For a matrix `A` with `card m ≥ card n` rows and columns, the spectral measure of the
`card m × card m` Gram matrix `A * Aᴴ` is that of `Aᴴ * A` with the missing mass at `0`:
`L_{AAᴴ} = (card n / card m) L_{AᴴA} + (1 - card n / card m) δ₀`. -/
theorem spectralMeasure_mul_conjTranspose_self (A : Matrix m n 𝕜)
    (hle : Fintype.card n ≤ Fintype.card m) :
    ((A * Aᴴ).spectralMeasure (isHermitian_mul_conjTranspose_self A) : Measure ℝ) =
      ((Fintype.card n : ℝ≥0∞) / Fintype.card m) •
          ((Aᴴ * A).spectralMeasure (isHermitian_conjTranspose_mul_self A) : Measure ℝ) +
        (1 - (Fintype.card n : ℝ≥0∞) / Fintype.card m) • Measure.dirac 0 := by
  rw [spectralMeasure_toMeasure_of_charpoly_eq_X_pow_mul _ _ (charpoly_mul_comm_of_le A Aᴴ hle),
    ENNReal.natCast_sub, ENNReal.sub_div (fun _ _ => by simp), ENNReal.div_self (by simp) (by simp)]

end CharpolyXPowMul

end Matrix
