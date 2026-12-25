/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.Matrix.DiscreteHilbert
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Norming
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Mask constants of operator matrices

Let `Φ` be a linear map from scalar matrices to a normed space `E` whose norm is invariant under
multiplication by unimodular diagonal matrices on both sides: for instance the identification of
matrices with operators on `ℓ²_n`, normed by the operator norm or by a Schatten norm. For a matrix
`A`, consider the array `x (i, j) = Φ (Aᵢⱼ Eᵢⱼ)` of images of the scaled matrix units `Eᵢⱼ`. Its
double random sum `∑ᵢ ∑ⱼ εᵢ ε'ⱼ x (i, j)` is the image of `D_ε A D_ε'`, where `D_ε` is the
diagonal matrix of the row coefficients. For unimodular coefficients it therefore has the constant
norm `‖Φ A‖`, so that the double random norm of the array is exactly `‖Φ A‖`
(`TauCeti.TypeCotype.doubleNorm_map_single_eq`). Consequently every mask constant of `E` bounds the
corresponding entrywise multiplier on matrices measured through `Φ`
(`TauCeti.TypeCotype.enorm_map_of_mul_le_maskConst_mul`).

Applied to the finite sections `(i - j)⁻¹` of the discrete Hilbert transform, whose operator norm
is at most `π` while their lower triangles have operator norm at least `log n - 1`, this gives the
logarithmic lower bound `(log n - 1) / π ≤ Δₛ` for the triangular truncation constant of the
operators on `ℓ²_n`, both in the operator norm
(`TauCeti.TypeCotype.ofReal_log_sub_one_div_pi_le_maskConst_lower`) and in the trace norm
(`TauCeti.TypeCotype.ofReal_log_sub_one_div_pi_le_maskConst_lower_schattenClass_one`). For the
trace norm the operator norm of the lower triangle is normed by trace duality against
finite-rank operators of trace norm at most one. The trace pairing moves the lower triangle to
the upper triangle of the test operator, and reversing the order of the basis turns the upper
triangle into the lower one without changing any Schatten norm.

## References

* S. Kwapień and A. Pełczyński, *The main triangle projection in matrix spaces and its
  applications*, Studia Math. **34** (1970), 43–68.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.c, 7.5.10–7.5.14, pp. 137–140.
-/

public section

open MeasureTheory MeasureTheory.Measure Matrix
open scoped ENNReal Real Matrix.Norms.L2Operator

namespace TauCeti.TypeCotype

section MatrixUnits

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞}

/-- **Double random sums of matrix units.** Let `Φ` map matrices linearly to a normed space and
preserve norms under multiplication by unimodular diagonal matrices on both sides. For a
unimodular probability law and a nonzero moment, the double random norm of the array of images
`Φ (Aᵢⱼ Eᵢⱼ)` of the scaled matrix units is the norm of `Φ A`: the double random sum is the image
of `A` multiplied by the diagonal matrices of the row and of the column coefficients. -/
theorem doubleNorm_map_single_eq (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0)
    (Φ : Matrix ι κ 𝕜 →ₗ[𝕜] E)
    (hΦ : ∀ (u : ι → 𝕜) (v : κ → 𝕜), (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
      ∀ A, ‖Φ (diagonal u * A * diagonal v)‖ = ‖Φ A‖)
    (A : Matrix ι κ 𝕜) :
    doubleNorm ν s (fun ij ↦ Φ (single ij.1 ij.2 (A ij.1 ij.2))) = ‖Φ A‖ₑ := by
  have hsum (z : (ι → 𝕜) × (κ → 𝕜)) :
      ∑ i, ∑ j, (z.1 i * z.2 j) • Φ (single i j (A i j)) =
        Φ (diagonal z.1 * A * diagonal z.2) := by
    simp_rw [← map_smul, ← _root_.map_sum, smul_single]
    congr 1
    ext a b
    simp [Matrix.sum_apply, single_apply, diagonal_mul, mul_diagonal, ite_and]
    ring
  have hae : ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν),
      ‖∑ i, ∑ j, (z.1 i * z.2 j) • Φ (single i j (A i j))‖ₑ = ‖Φ A‖ₑ := by
    filter_upwards [quasiMeasurePreserving_fst.ae (Measure.ae_pi_of_ae fun _ : ι ↦ hν),
      quasiMeasurePreserving_snd.ae (Measure.ae_pi_of_ae fun _ : κ ↦ hν)] with z h₁ h₂
    rw [hsum, ← ofReal_norm, ← ofReal_norm, hΦ z.1 z.2 h₁ h₂]
  have hmeas := (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜)
    fun ij : ι × κ ↦ Φ (single ij.1 ij.2 (A ij.1 ij.2))).aestronglyMeasurable
    (μ := (Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν))
  rw [doubleNorm_def, eLpNorm_congr_eNorm_ae hmeas (aestronglyMeasurable_const (b := Φ A)) hae,
    eLpNorm_const _ hs (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow, mul_one]

end MatrixUnits

section Multiplier

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞} {n : ℕ}

/-- **Mask constants bound entrywise multipliers of matrices.** Let `Φ` map matrices linearly to
a normed space and preserve norms under multiplication by unimodular diagonal matrices on both
sides. For a sign-symmetric unimodular probability law, multiplying a matrix entrywise by a
multiplier of a class `M` costs at most the mask constant of the class, measured through `Φ`. For
`Mask.lower` this bounds the lower triangular part of `A`, including the diagonal, by `Δₛ`. -/
theorem enorm_map_of_mul_le_maskConst_mul [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (hs : s ≠ 0) (Φ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] E)
    (hΦ : ∀ u v : Fin n → 𝕜, (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
      ∀ A, ‖Φ (diagonal u * A * diagonal v)‖ = ‖Φ A‖)
    {M : Mask} {a : Fin n × Fin n → 𝕜} (ha : M.Allowed a) (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖Φ (of fun i j ↦ a (i, j) * A i j)‖ₑ ≤ maskConst E M ν s * ‖Φ A‖ₑ := by
  rw [← doubleNorm_map_single_eq hν hs Φ hΦ, ← doubleNorm_map_single_eq hν hs Φ hΦ]
  convert doubleNorm_smul_le_maskConst_mul (s := s) hν
    (fun ij ↦ Φ (single ij.1 ij.2 (A ij.1 ij.2))) ha using 2
  funext ij
  simp [← map_smul, smul_single]

end Multiplier

section Contraction

variable {𝕜 α : Type*} [RCLike 𝕜] [PartialOrder α] {n : ℕ}
  {f : Matrix (Fin n) (Fin n) 𝕜 → α}

/-- A function of matrices that does not increase under multiplication by contractions on both
sides is invariant under multiplication by unimodular diagonal matrices. -/
private theorem diagonal_mul_mul_diagonal_eq
    (hf : ∀ B A C : Matrix (Fin n) (Fin n) 𝕜, ‖B‖ ≤ 1 → ‖C‖ ≤ 1 → f (B * A * C) ≤ f A)
    {u v : Fin n → 𝕜} (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (A : Matrix (Fin n) (Fin n) 𝕜) : f (diagonal u * A * diagonal v) = f A := by
  have hd {w : Fin n → 𝕜} (hw : ∀ i, ‖w i‖ = 1) : ‖diagonal w‖ ≤ 1 :=
    l2_opNorm_diagonal_le zero_le_one fun i ↦ (hw i).le
  have hstar {w : Fin n → 𝕜} (hw : ∀ i, ‖w i‖ = 1) : ∀ i, ‖star w i‖ = 1 := by
    simpa using hw
  refine le_antisymm (hf _ _ _ (hd hu) (hd hv)) ?_
  have hA : A = diagonal (star u) * (diagonal u * A * diagonal v) * diagonal (star v) := by
    have h₁ : diagonal (star u) * diagonal u = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      simp [RCLike.conj_mul, hu i]
    have h₂ : diagonal v * diagonal (star v) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      simp [RCLike.mul_conj, hv i]
    simp only [← Matrix.mul_assoc, h₁, Matrix.one_mul]
    rw [Matrix.mul_assoc, h₂, Matrix.mul_one]
  conv_lhs => rw [hA]
  exact hf _ _ _ (hd (hstar hu)) (hd (hstar hv))

/-- A function of matrices that does not increase under multiplication by contractions on both
sides is invariant under a simultaneous permutation of the rows and columns. -/
private theorem submatrix_equiv_eq
    (hf : ∀ B A C : Matrix (Fin n) (Fin n) 𝕜, ‖B‖ ≤ 1 → ‖C‖ ≤ 1 → f (B * A * C) ≤ f A)
    (e : Fin n ≃ Fin n) (A : Matrix (Fin n) (Fin n) 𝕜) : f (A.submatrix e e) = f A := by
  have hle (e : Fin n ≃ Fin n) (A : Matrix (Fin n) (Fin n) 𝕜) : f (A.submatrix e e) ≤ f A := by
    -- The permuted matrix is `A` between a permutation matrix and its adjoint.
    have hA : A.submatrix e e =
        (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix e id * A *
          ((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix e id)ᴴ := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    have hP : ‖(1 : Matrix (Fin n) (Fin n) 𝕜).submatrix e id‖ ≤ 1 :=
      l2_opNorm_submatrix_one_le e.injective Function.injective_id
    rw [hA]
    exact hf _ _ _ hP (by rwa [l2_opNorm_conjTranspose])
  refine le_antisymm (hle e A) ?_
  simpa using hle e.symm (A.submatrix e e)

end Contraction

section Operator

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
  {s : ℝ≥0∞}

/-- The finite section `(i - j)⁻¹` of the discrete Hilbert transform. -/
private abbrev hilbertSection (n : ℕ) : Matrix (Fin n) (Fin n) 𝕜 :=
  of fun i j : Fin n ↦ (((i : ℕ) : 𝕜) - (j : ℕ))⁻¹

/-- The lower triangle of the finite Hilbert section has operator norm at least `log n - 1`. -/
private theorem ofReal_log_sub_one_le_enorm_lower (n : ℕ) :
    ENNReal.ofReal (Real.log n - 1) ≤ ‖toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
      (of fun i j ↦ (if (i, j).2 ≤ (i, j).1 then 1 else 0) * hilbertSection n i j)‖ₑ := by
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_
    ((harmonic_sub_one_le_norm_toEuclideanCLM_lower_inv_sub (𝕜 := 𝕜) n).trans_eq ?_))
  · gcongr
    simpa only [Nat.floor_natCast] using log_le_harmonic_floor (n : ℝ) (Nat.cast_nonneg _)
  · congr 2
    ext i j
    simp [ite_mul]

/-- From `L ≤ Δ π` conclude `L / π ≤ Δ`. -/
private theorem ofReal_div_pi_le {L : ℝ} {Δ : ℝ≥0∞} (h : ENNReal.ofReal L ≤ Δ * ENNReal.ofReal π) :
    ENNReal.ofReal (L / π) ≤ Δ := by
  rw [ENNReal.ofReal_div_of_pos Real.pi_pos]
  exact ENNReal.div_le_of_le_mul h

/-- The operator norm of `n × n` matrices does not increase under multiplication by contractions
on both sides. -/
private theorem norm_toEuclideanCLM_mul_mul_le {n : ℕ} (B A C : Matrix (Fin n) (Fin n) 𝕜)
    (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (B * A * C)‖ ≤
      ‖toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A‖ := by
  simp only [l2_opNorm_toEuclideanCLM]
  calc ‖B * A * C‖ ≤ ‖B‖ * ‖A‖ * ‖C‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

/-- **Triangular truncation of operator matrices.** For a sign-symmetric unimodular probability
law and a nonzero moment, the triangular truncation constant `Δₛ` of the operators on `ℓ²_n`, with
the operator norm, is at least `(log n - 1) / π`. -/
theorem ofReal_log_sub_one_div_pi_le_maskConst_lower (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0)
    (n : ℕ) : ENNReal.ofReal ((Real.log n - 1) / π) ≤
      maskConst (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) .lower ν s := by
  let Φ := (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)).toAlgEquiv.toLinearMap
  have hΦ : ∀ u v : Fin n → 𝕜, (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
      ∀ A, ‖Φ (diagonal u * A * diagonal v)‖ = ‖Φ A‖ := fun _ _ hu hv A ↦ by
    simpa only [Φ, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv] using
      diagonal_mul_mul_diagonal_eq (f := fun A ↦ ‖toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A‖)
        norm_toEuclideanCLM_mul_mul_le hu hv A
  have h := enorm_map_of_mul_le_maskConst_mul hν hs Φ hΦ (M := .lower)
    (a := fun ij ↦ if ij.2 ≤ ij.1 then 1 else 0) (Mask.allowed_lower_iff.2 fun _ ↦ rfl)
    (hilbertSection n)
  simp only [Φ, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv] at h
  refine ofReal_div_pi_le ((ofReal_log_sub_one_le_enorm_lower (𝕜 := 𝕜) n).trans (h.trans ?_))
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_toEuclideanCLM_inv_sub_le n)

/-- The matrices of size `n`, as trace-class operators on `ℓ²_n`. -/
private noncomputable abbrev toSchattenOne (n : ℕ) :
    Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜]
      SchattenClass 𝕜 1 (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n)) :=
  (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)).toAlgEquiv.toLinearMap.liftOperatorGaugeCarrier
    fun _ ↦ mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional 1 _

private theorem enorm_toSchattenOne {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖toSchattenOne n A‖ₑ = (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A).nuclearENorm := by
  rw [SchattenClass.enorm_eq_schattenGauge,
    LinearMap.toContinuousLinearMap_liftOperatorGaugeCarrier, schattenGauge_one,
    AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv]

/-- The trace norm of `n × n` matrices does not increase under multiplication by contractions on
both sides. -/
private theorem nuclearENorm_toEuclideanCLM_mul_mul_le {n : ℕ}
    (B A C : Matrix (Fin n) (Fin n) 𝕜) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (B * A * C)).nuclearENorm ≤
      (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A).nuclearENorm := by
  have h : toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (B * A * C) =
      toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) B ∘L toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A ∘L
        toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) C := by
    rw [map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]
  rw [h, ← schattenGauge_one, ← schattenGauge_one]
  exact schattenGauge_comp_comp_le_of_norm_le_one 1
    (A := toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) B) (B := toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) C)
    hB hC _

/-- The trace of the product of two matrices, as operators on `ℓ²_n`, is the matrix trace. -/
private theorem trace_toEuclideanCLM_comp {n : ℕ} (A B : Matrix (Fin n) (Fin n) 𝕜) :
    (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A ∘L toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) B).trace =
      (A * B).trace := by
  rw [ContinuousLinearMap.trace_eq_linearMap_trace,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) 𝕜)]
  simp [Matrix.trace, Matrix.mul_apply, EuclideanSpace.inner_single_left, mulVec, dotProduct]

/-- In the trace norm, truncating a matrix to its upper triangle, including the diagonal, costs
at most the triangular truncation constant `Δₛ` of the trace class: reversing the order of the
basis turns the upper triangle into the lower one without changing the trace norm. -/
private theorem nuclearENorm_toEuclideanCLM_upper_le (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (of fun i j ↦ if i ≤ j then A i j else 0)).nuclearENorm ≤
      maskConst (SchattenClass 𝕜 1 (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n)))
        .lower ν s * (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A).nuclearENorm := by
  set g : Matrix (Fin n) (Fin n) 𝕜 → ℝ≥0∞ :=
    fun A ↦ (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A).nuclearENorm
  have hf : ∀ B A C : Matrix (Fin n) (Fin n) 𝕜, ‖B‖ ≤ 1 → ‖C‖ ≤ 1 → g (B * A * C) ≤ g A :=
    nuclearENorm_toEuclideanCLM_mul_mul_le
  have hΦ : ∀ u v : Fin n → 𝕜, (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
      ∀ A, ‖toSchattenOne n (diagonal u * A * diagonal v)‖ = ‖toSchattenOne n A‖ :=
    fun _ _ hu hv A ↦ eNorm_eq_iff_norm_eq.mp <| by
      simpa only [enorm_toSchattenOne] using diagonal_mul_mul_diagonal_eq (f := g) hf hu hv A
  have hA : (of fun i j ↦ if i ≤ j then A i j else 0) =
      (of fun i j ↦ (if (i, j).2 ≤ (i, j).1 then 1 else 0) *
        A.submatrix Fin.revPerm Fin.revPerm i j).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp
  have hrev (X : Matrix (Fin n) (Fin n) 𝕜) :
      (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (X.submatrix Fin.revPerm Fin.revPerm)).nuclearENorm =
        (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) X).nuclearENorm :=
    submatrix_equiv_eq (f := g) hf Fin.revPerm X
  rw [hA, hrev, ← hrev A]
  simpa only [enorm_toSchattenOne] using enorm_map_of_mul_le_maskConst_mul hν hs
    (toSchattenOne n) hΦ (M := .lower) (a := fun ij ↦ if ij.2 ≤ ij.1 then 1 else 0)
    (Mask.allowed_lower_iff.2 fun _ ↦ rfl) (A.submatrix Fin.revPerm Fin.revPerm)

/-- **Triangular truncation of trace-class matrices.** For a sign-symmetric unimodular probability
law and a nonzero moment, the triangular truncation constant `Δₛ` of the operators on `ℓ²_n`, with
the trace norm, is at least `(log n - 1) / π`. -/
theorem ofReal_log_sub_one_div_pi_le_maskConst_lower_schattenClass_one
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0) (n : ℕ) :
    ENNReal.ofReal ((Real.log n - 1) / π) ≤
      maskConst (SchattenClass 𝕜 1 (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n)))
        .lower ν s := by
  -- Norm the lower triangle of the Hilbert section by trace duality.
  refine ofReal_div_pi_le ((ofReal_log_sub_one_le_enorm_lower (𝕜 := 𝕜) n).trans ?_)
  rw [ContinuousLinearMap.enorm_eq_iSup_trace_comp (𝕜 := 𝕜)]
  refine iSup₂_le fun B _ ↦ iSup_le fun hB ↦ ?_
  obtain ⟨N, rfl⟩ : ∃ N, toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) N = B :=
    (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)).surjective B
  -- The trace pairing moves the lower triangle of the Hilbert section to the upper triangle of `N`.
  calc _ = ‖(toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (hilbertSection n) ∘L
        toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
          (of fun i j ↦ if i ≤ j then N i j else 0)).trace‖ₑ := by
        simp only [trace_toEuclideanCLM_comp, Matrix.trace, Matrix.mul_apply, diag_apply, of_apply,
          ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
    _ ≤ ENNReal.ofReal π * (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
          (of fun i j ↦ if i ≤ j then N i j else 0)).nuclearENorm := by
        refine (ContinuousLinearMap.enorm_trace_comp_le_mul_nuclearENorm _ _).trans ?_
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_toEuclideanCLM_inv_sub_le n)
    _ ≤ ENNReal.ofReal π * (maskConst (SchattenClass 𝕜 1 (EuclideanSpace 𝕜 (Fin n))
          (EuclideanSpace 𝕜 (Fin n))) .lower ν s * 1) := by
        gcongr
        exact (nuclearENorm_toEuclideanCLM_upper_le hν hs N).trans (by gcongr)
    _ = _ := by rw [mul_one, mul_comm]

end Operator

end TauCeti.TypeCotype
