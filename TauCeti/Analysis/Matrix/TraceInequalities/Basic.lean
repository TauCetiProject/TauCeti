/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Convex.DoublyStochasticMatrix
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Monotone and convex trace functions

For a real function `f` and a Hermitian matrix `A` over `𝕜 = ℝ, ℂ` whose spectrum lies in a set
`I`, the trace `Tr f(A)` of the functional calculus is `∑ᵢ f(λᵢ)`, the sum over the eigenvalues
of `A`. This file proves three classical properties of `A ↦ Tr f(A)`.

* **Monotonicity** (`TauCeti.re_trace_cfc_le_of_le`): if `f` is monotone on `I` and `A ≤ B` in
  the Loewner order, then `Tr f(A) ≤ Tr f(B)`, since every sorted eigenvalue of `A` is at most
  the corresponding one of `B`.
* **Peierls's inequality** (`TauCeti.sum_le_re_trace_cfc`): if `f` is convex on `I`, then
  `∑ᵢ f(⟨uᵢ, A uᵢ⟩) ≤ Tr f(A)` for the columns `uᵢ` of every unitary matrix `U`. The diagonal
  entries `⟨uᵢ, A uᵢ⟩` of `Uᴴ A U` are the averages `∑ⱼ |wᵢⱼ|² λⱼ` of the eigenvalues, where
  `W = Uᴴ V` for the eigenvector unitary `V` of `A`, and the weights `|wᵢⱼ|²` form a doubly
  stochastic matrix (`Matrix.IsHermitian.exists_mem_doublyStochastic_re_diag_eq_mulVec`), so
  Jensen's inequality applies.
* **Convexity** (`TauCeti.convexOn_re_trace_cfc`): if `f` is convex on `I`, then `A ↦ Tr f(A)`
  is convex on the Hermitian matrices with spectrum in `I`. With `U` the eigenvector unitary of
  `C = a A + b B`, the eigenvalues of `C` are the diagonal entries `a ⟨uᵢ, A uᵢ⟩ + b ⟨uᵢ, B uᵢ⟩`;
  scalar convexity and Peierls's inequality for `A` and `B` conclude.

## Main results

* `Matrix.IsHermitian.exists_mem_doublyStochastic_re_diag_eq_mulVec`: the diagonal of `Uᴴ A U`
  is the image of the eigenvalues of `A` under a doubly stochastic matrix;
  `Matrix.IsHermitian.re_diag_conjTranspose_mul_mul_mem`: it lies in every convex set containing
  the spectrum of `A`.
* `TauCeti.re_trace_cfc_le_of_le`: monotone trace functions.
* `TauCeti.sum_le_re_trace_cfc`: Peierls's inequality.
* `TauCeti.convexOn_re_trace_cfc`: convex trace functions.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Found. Trends Mach.
  Learn. **8** (2015), Proposition 8.3.3 (p. 181).
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Problem IX.8.14 (p. 281).
* I. Bengtsson, K. Zyczkowski, *Geometry of Quantum States*, Cambridge University Press (2006),
  (13.11) (p. 358) and (13.24)–(13.25) (p. 362).
-/

public section

open Matrix
open scoped MatrixOrder

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

namespace Matrix.IsHermitian

/-- **Schur's averaging, doubly stochastic form.** For a Hermitian matrix `A` and a unitary `U`,
the real parts of the diagonal entries of `Uᴴ * A * U` are the image `P *ᵥ λ` of the eigenvalues
`λ` of `A` under a doubly stochastic matrix `P`. -/
theorem exists_mem_doublyStochastic_re_diag_eq_mulVec {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {U : Matrix ι ι 𝕜} (hU : U ∈ unitaryGroup ι 𝕜) :
    ∃ P ∈ doublyStochastic ℝ ι,
      (fun i ↦ RCLike.re ((Uᴴ * A * U) i i)) = P *ᵥ hA.eigenvalues := by
  set V : Matrix ι ι 𝕜 := (hA.eigenvectorUnitary : Matrix ι ι 𝕜)
  set W := Uᴴ * V
  have hW : W ∈ unitaryGroup ι 𝕜 :=
    Submonoid.mul_mem _ (Unitary.star_mem hU) hA.eigenvectorUnitary.property
  -- By the spectral theorem `A = V diag(λ) Vᴴ`, so `Uᴴ A U = W diag(λ) Wᴴ`.
  have hconj : Uᴴ * A * U = W * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * star W := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [W, V, Unitary.conjStarAlgAut_apply, star_mul, mul_assoc, Function.comp_def,
      star_eq_conjTranspose]
  refine ⟨of fun i j ↦ ‖W i j‖ ^ 2, of_norm_sq_mem_doublyStochastic hW, funext fun i ↦ ?_⟩
  rw [hconj, re_mul_diagonal_mul_star_apply_self]
  simp [mulVec, dotProduct]

/-- For a Hermitian matrix `A` with spectrum in a convex set `I` and a unitary `U`, the real parts
of the diagonal entries of `Uᴴ * A * U` lie in `I`. -/
theorem re_diag_conjTranspose_mul_mul_mem {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {I : Set ℝ}
    (hI : Convex ℝ I) (hAI : spectrum ℝ A ⊆ I) {U : Matrix ι ι 𝕜} (hU : U ∈ unitaryGroup ι 𝕜)
    (i : ι) : RCLike.re ((Uᴴ * A * U) i i) ∈ I := by
  obtain ⟨P, hP, h⟩ := hA.exists_mem_doublyStochastic_re_diag_eq_mulVec hU
  rw [congrFun h i]
  simpa [mulVec, dotProduct] using hI.sum_mem
    (fun j _ ↦ nonneg_of_mem_doublyStochastic hP) (sum_row_of_mem_doublyStochastic hP i)
    fun j _ ↦ hAI (hA.eigenvalues_mem_spectrum_real j)

end Matrix.IsHermitian

namespace TauCeti

open scoped ComplexOrder in
/-- **Monotone trace functions.** If `f` is monotone on `I`, `A ≤ B` in the Loewner order, and
the spectra of `A` and `B` lie in `I`, then `Tr f(A) ≤ Tr f(B)`. Since `B - A` is Hermitian, `A`
is Hermitian exactly when `B` is; otherwise both functional calculi are `0` by convention. -/
theorem re_trace_cfc_le_of_le {f : ℝ → ℝ} {I : Set ℝ} (hf : MonotoneOn f I)
    {A B : Matrix ι ι 𝕜} (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) (hAB : A ≤ B) :
    RCLike.re (cfc f A).trace ≤ RCLike.re (cfc f B).trace := by
  have hBA := (Matrix.le_iff.1 hAB).isHermitian
  by_cases hA : A.IsHermitian
  swap
  · -- Neither `A` nor `B = A + (B - A)` is Hermitian, so both sides are `0`.
    have hB : ¬B.IsHermitian := fun hB ↦ hA (by simpa using hB.sub hBA)
    rw [cfc_apply_of_not_predicate A (mt isHermitian_iff_isSelfAdjoint.2 hA),
      cfc_apply_of_not_predicate B (mt isHermitian_iff_isSelfAdjoint.2 hB)]
  have hB : B.IsHermitian := by simpa using hA.add hBA
  -- The sorted eigenvalues of `A` are at most those of `B`, by Loewner monotonicity.
  have hle (k : Fin (Fintype.card ι)) : hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
    refine LinearMap.IsSymmetric.eigenvalue_mono (isSymmetric_toEuclideanLin_iff.mpr hA)
      (isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace (fun x ↦ ?_) k
    have h := (isPositive_toEuclideanLin_iff.2 hAB).re_inner_nonneg_left x
    rwa [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] at h
  have hmem {C : Matrix ι ι 𝕜} (hC : C.IsHermitian) (hCI : spectrum ℝ C ⊆ I)
      (k : Fin (Fintype.card ι)) : hC.eigenvalues₀ k ∈ I :=
    hCI (by simpa [IsHermitian.eigenvalues] using
      hC.eigenvalues_mem_spectrum_real (Fintype.equivOfCardEq (Fintype.card_fin _) k))
  rw [hA.trace_cfc_eq_sum_eigenvalues₀, hB.trace_cfc_eq_sum_eigenvalues₀, map_sum, map_sum]
  simp only [RCLike.ofReal_re]
  exact Finset.sum_le_sum fun k _ ↦ hf (hmem hA hAI k) (hmem hB hBI k) (hle k)

/-- **Peierls's inequality.** If `f` is convex on `I` and `A` is a Hermitian matrix with
spectrum in `I`, then `∑ᵢ f(⟨uᵢ, A uᵢ⟩) ≤ Tr f(A)` for the columns `uᵢ` of every unitary matrix
`U`, the numbers `⟨uᵢ, A uᵢ⟩` being the diagonal entries of `Uᴴ * A * U`. -/
theorem sum_le_re_trace_cfc {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f)
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    {U : Matrix ι ι 𝕜} (hU : U ∈ unitaryGroup ι 𝕜) :
    ∑ i, f (RCLike.re ((Uᴴ * A * U) i i)) ≤ RCLike.re (cfc f A).trace := by
  obtain ⟨P, hP, hdiag⟩ := hA.exists_mem_doublyStochastic_re_diag_eq_mulVec hU
  rw [hA.trace_cfc, map_sum]
  simp only [RCLike.ofReal_re]
  simpa only [← hdiag] using hf.sum_map_mulVec_le_of_mem_doublyStochastic hP
    fun i ↦ hAI (hA.eigenvalues_mem_spectrum_real i)

/-- **Convex trace functions.** If `f` is convex on `I`, then `A ↦ Tr f(A)` is convex on the
Hermitian matrices with spectrum in `I`. -/
theorem convexOn_re_trace_cfc {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f) :
    ConvexOn ℝ {A : Matrix ι ι 𝕜 | A.IsHermitian ∧ spectrum ℝ A ⊆ I}
      (fun A ↦ RCLike.re (cfc f A).trace) := by
  -- In the eigenvector unitary `V` of `C = a A + b B`, the eigenvalues of `C` are the diagonal
  -- entries `a ⟨vᵢ, A vᵢ⟩ + b ⟨vᵢ, B vᵢ⟩`.
  have heig {A B : Matrix ι ι 𝕜} {a b : ℝ} (hC : (a • A + b • B).IsHermitian) (i : ι) :
      hC.eigenvalues i =
        a * RCLike.re (((hC.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * A *
          hC.eigenvectorUnitary) i i) +
        b * RCLike.re (((hC.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * B *
          hC.eigenvectorUnitary) i i) := by
    have h := congrFun₂ hC.conjStarAlgAut_star_eigenvectorUnitary i i
    simp only [Unitary.conjStarAlgAut_star_apply, diagonal_apply_eq, Function.comp_apply] at h
    rw [← RCLike.ofReal_re (K := 𝕜) (hC.eigenvalues i), ← h]
    simp [star_eq_conjTranspose, Matrix.mul_add, Matrix.add_mul, RCLike.smul_re]
  have hC {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : ℝ) :
      (a • A + b • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all a)).add (hB.smul (IsSelfAdjoint.all b))
  refine ⟨fun A ⟨hA, hAI⟩ B ⟨hB, hBI⟩ a b ha hb hab ↦ ⟨hC hA hB a b, ?_⟩,
    fun A ⟨hA, hAI⟩ B ⟨hB, hBI⟩ a b ha hb hab ↦ ?_⟩
  · rw [(hC hA hB a b).spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    rw [heig]
    exact hf.1 (hA.re_diag_conjTranspose_mul_mul_mem hf.1 hAI (Subtype.property _) i)
      (hB.re_diag_conjTranspose_mul_mul_mem hf.1 hBI (Subtype.property _) i) ha hb hab
  set V : Matrix ι ι 𝕜 := ((hC hA hB a b).eigenvectorUnitary : Matrix ι ι 𝕜)
  have hV : V ∈ unitaryGroup ι 𝕜 := Subtype.property _
  calc RCLike.re (cfc f (a • A + b • B)).trace
      = ∑ i, f (a * RCLike.re ((Vᴴ * A * V) i i) + b * RCLike.re ((Vᴴ * B * V) i i)) := by
        rw [(hC hA hB a b).trace_cfc, map_sum]
        simp only [RCLike.ofReal_re, heig]
        -- `V` abbreviates the eigenvector unitary of `a • A + b • B` produced by `heig`.
        rfl
    _ ≤ ∑ i, (a * f (RCLike.re ((Vᴴ * A * V) i i)) + b * f (RCLike.re ((Vᴴ * B * V) i i))) :=
        Finset.sum_le_sum fun i _ ↦ hf.2 (hA.re_diag_conjTranspose_mul_mul_mem hf.1 hAI hV i)
          (hB.re_diag_conjTranspose_mul_mul_mem hf.1 hBI hV i) ha hb hab
    _ = a * ∑ i, f (RCLike.re ((Vᴴ * A * V) i i)) + b * ∑ i, f (RCLike.re ((Vᴴ * B * V) i i)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * RCLike.re (cfc f A).trace + b * RCLike.re (cfc f B).trace :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_le_re_trace_cfc hf hA hAI hV) ha)
          (mul_le_mul_of_nonneg_left (sum_le_re_trace_cfc hf hB hBI hV) hb)

end TauCeti
