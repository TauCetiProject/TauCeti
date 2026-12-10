/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.ComputeDegree
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.RingTheory.AdjoinRoot.Trace

/-!
# Trace forms of small real algebras

The trace form `(α, β) ↦ Tr (α β)` of a finite-dimensional commutative `ℝ`-algebra `A` has
`r₁ + r₂` positive and `r₂` negative squares, where `r₁` and `r₂` count the maximal ideals of `A`
with residue field `ℝ` and `ℂ` (`TauCeti.sigPos_sigNeg_traceForm`). Its signature `r₁` is the
number of `ℝ`-algebra maps `A → ℝ`, which for `A = ℝ[x] ⧸ I` are the real points of `I`. For four
algebras this file computes the Gram matrix of the trace form and its indices of inertia by hand,
together with the maximal ideals or the real points that predict them.

* `ℂ`: in the basis `1, i` the trace form is `diag(2, -2)`, of type `(1, 1)`, and `ℂ` has one
  maximal ideal, with residue field `ℂ`: `r₁ = 0`, `r₂ = 1`. There are two `ℝ`-algebra maps
  `ℂ → ℂ`, so counting them does not give the positive index.
* `ℝ[x] ⧸ (x²)`: in the basis `1, x` the trace form is `diag(2, 0)`, of type `(1, 0)`, and there is
  one maximal ideal, with residue field `ℝ`.
* `ℝ[x] ⧸ (x² + 1) ≅ ℂ`: in the basis `1, x` the trace form is `diag(2, -2)`, of signature `0`,
  and there is no real point.
* `ℝ[x] ⧸ (x³ - x)`: in the basis `1, x, x²` the trace form has rows `(3, 0, 2)`, `(0, 2, 0)`,
  `(2, 0, 2)`; it is positive definite, and there are three real points `0`, `1`, `-1`.

For `ℝ[x] ⧸ (g)` with `g = ∏ (x - a)` split over `ℝ`, the trace of `f` is `∑ f(a)`
(`AdjoinRoot.trace_mk_multiset_prod_X_sub_C`), so the Gram matrix in the basis of powers of `x`
has entries the power sums `∑ a ^ (i + j)` of the roots. For `x² + 1` the roots `±i` are taken in
`ℂ` (`AdjoinRoot.map_trace_mk_eq_sum_roots_of_splits`).

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorem 5.1 and
  Corollary 5.2.
-/

public section

open Polynomial Module Matrix AdjoinRoot

namespace TauCeti.TraceFormExamples

/-! ### Generalities -/

/-- The basis `1, x, …, x ^ (n - 1)` of `ℝ[x] ⧸ (g)`, for `g` monic of degree `n`. -/
noncomputable abbrev rootPowBasis {g : ℝ[X]} (hg : g.Monic) {n : ℕ} (hn : g.natDegree = n) :
    Basis (Fin n) ℝ (AdjoinRoot g) :=
  (powerBasis' hg).basis.reindex (finCongr hn)

/-- The `i`-th member of `TauCeti.TraceFormExamples.rootPowBasis` is `x ^ i`. -/
@[simp]
theorem rootPowBasis_apply {g : ℝ[X]} (hg : g.Monic) {n : ℕ} (hn : g.natDegree = n) (i : Fin n) :
    rootPowBasis hg hn i = root g ^ (i : ℕ) := by
  rw [rootPowBasis, Basis.reindex_apply, PowerBasis.coe_basis, powerBasis'_gen]
  exact congrArg (root g ^ ·) (finCongr_symm_apply_coe hn i)

/-- The Gram matrix of the trace form of `ℝ[x] ⧸ (g)` in the basis of powers of `x` is the matrix
of traces `Tr (x ^ (i + j))`. -/
private theorem traceForm_toMatrix_rootPowBasis {g : ℝ[X]} (hg : g.Monic) {n : ℕ}
    (hn : g.natDegree = n) (i j : Fin n) :
    (Algebra.traceForm ℝ (AdjoinRoot g)).toMatrix (rootPowBasis hg hn) i j =
      Algebra.trace ℝ (AdjoinRoot g) (mk g (X ^ ((i : ℕ) + j))) := by
  rw [LinearMap.BilinForm.toMatrix_apply, rootPowBasis_apply, rootPowBasis_apply,
    Algebra.traceForm_apply, ← pow_add, map_pow (mk g), mk_X]

/-- If every member of `α` equals `a`, the members satisfying `P` are counted by whether `a`
does. -/
private theorem natCard_subtype_of_forall_eq {α : Type*} {a : α} (ha : ∀ b, b = a)
    (P : α → Prop) [Decidable (P a)] : Nat.card {b // P b} = if P a then 1 else 0 := by
  split_ifs with h
  · exact Nat.card_eq_one_iff_exists.mpr ⟨⟨a, h⟩, fun b ↦ Subtype.ext (ha b)⟩
  · have : IsEmpty {b // P b} := ⟨fun b ↦ h (ha b.val ▸ b.property)⟩
    exact Nat.card_of_isEmpty

/-! ### The complex numbers -/

/-- In the basis `1, i` of `ℂ` over `ℝ` the trace form is `diag(2, -2)`. -/
theorem traceForm_toMatrix_basisOneI :
    (Algebra.traceForm ℝ ℂ).toMatrix Complex.basisOneI = diagonal ![2, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.BilinForm.toMatrix_apply, Algebra.traceForm_apply, Algebra.trace_complex_apply]

/-- The trace form of `ℂ` over `ℝ` has one positive square. -/
theorem sigPos_traceForm_complex : sigPos (Algebra.traceForm ℝ ℂ).toQuadraticMap = 1 := by
  rw [← LinearMap.BilinForm.sigPos_toMatrix Complex.basisOneI, traceForm_toMatrix_basisOneI,
    toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares]
  exact Set.ncard_eq_one.mpr ⟨0, by ext i; fin_cases i <;> simp⟩

/-- The trace form of `ℂ` over `ℝ` has one negative square. -/
theorem sigNeg_traceForm_complex : sigNeg (Algebra.traceForm ℝ ℂ).toQuadraticMap = 1 := by
  rw [← LinearMap.BilinForm.sigNeg_toMatrix Complex.basisOneI, traceForm_toMatrix_basisOneI,
    toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares]
  exact Set.ncard_eq_one.mpr ⟨1, by ext i; fin_cases i <;> simp⟩

/-- The residue field of `ℂ` at its maximal ideal `0` is `ℂ`, of dimension `2` over `ℝ`. -/
private theorem finrank_quotient_maximalSpectrum_complex (𝔪 : MaximalSpectrum ℂ) :
    finrank ℝ (ℂ ⧸ 𝔪.asIdeal) = 2 := by
  have h𝔪 : 𝔪.asIdeal = RingHom.ker (AlgHom.id ℝ ℂ) := by
    rw [Ideal.eq_bot_of_prime 𝔪.asIdeal, eq_comm, ← RingHom.injective_iff_ker_eq_bot]
    exact (AlgHom.id ℝ ℂ : ℂ →+* ℂ).injective
  rw [h𝔪, (Ideal.quotientKerAlgEquivOfSurjective Function.surjective_id).toLinearEquiv.finrank_eq,
    Complex.finrank_real_complex]

/-- No maximal ideal of `ℂ` has residue field `ℝ`: `r₁ = 0`. -/
theorem natCard_maximalSpectrum_complex_finrank_eq_one :
    Nat.card {𝔪 : MaximalSpectrum ℂ // finrank ℝ (ℂ ⧸ 𝔪.asIdeal) = 1} = 0 := by
  rw [natCard_subtype_of_forall_eq (fun b ↦ Subsingleton.elim b default),
    finrank_quotient_maximalSpectrum_complex]
  simp

/-- `ℂ` has one maximal ideal, with residue field `ℂ`: `r₂ = 1`. -/
theorem natCard_maximalSpectrum_complex_finrank_eq_two :
    Nat.card {𝔪 : MaximalSpectrum ℂ // finrank ℝ (ℂ ⧸ 𝔪.asIdeal) = 2} = 1 := by
  rw [natCard_subtype_of_forall_eq (fun b ↦ Subsingleton.elim b default),
    finrank_quotient_maximalSpectrum_complex]
  simp

/-- There are two `ℝ`-algebra maps `ℂ → ℂ`, the identity and conjugation, although the trace form
of `ℂ` has only one positive square. -/
theorem natCard_algHom_complex : Nat.card (ℂ →ₐ[ℝ] ℂ) = 2 := by
  rw [Nat.card_eq_fintype_card, AlgHom.card, Complex.finrank_real_complex]

/-! ### The dual numbers `ℝ[x] ⧸ (x²)` -/

/-- The basis `1, x` of `ℝ[x] ⧸ (x²)`. -/
noncomputable abbrev basisXSq : Basis (Fin 2) ℝ (AdjoinRoot (X ^ 2 : ℝ[X])) :=
  rootPowBasis (monic_X_pow 2) (natDegree_X_pow 2)

/-- The trace modulo `x²` is twice the value at `0`. -/
theorem trace_mk_X_sq (f : ℝ[X]) :
    Algebra.trace ℝ (AdjoinRoot (X ^ 2 : ℝ[X])) (mk _ f) = 2 * f.eval 0 := by
  rw [show (X ^ 2 : ℝ[X]) = (({0, 0} : Multiset ℝ).map fun a ↦ X - C a).prod by simp [sq],
    trace_mk_multiset_prod_X_sub_C]
  simp [two_mul]

/-- In the basis `1, x` of `ℝ[x] ⧸ (x²)` the trace form is `diag(2, 0)`. -/
theorem traceForm_toMatrix_X_sq :
    (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 : ℝ[X]))).toMatrix basisXSq = diagonal ![2, 0] := by
  ext i j
  rw [traceForm_toMatrix_rootPowBasis, trace_mk_X_sq]
  fin_cases i <;> fin_cases j <;> simp

/-- The trace form of `ℝ[x] ⧸ (x²)` has one positive square. -/
theorem sigPos_traceForm_X_sq :
    sigPos (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 : ℝ[X]))).toQuadraticMap = 1 := by
  rw [← LinearMap.BilinForm.sigPos_toMatrix basisXSq,
    traceForm_toMatrix_X_sq, toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares]
  exact Set.ncard_eq_one.mpr ⟨0, by ext i; fin_cases i <;> simp⟩

/-- The trace form of `ℝ[x] ⧸ (x²)` has no negative square. -/
theorem sigNeg_traceForm_X_sq :
    sigNeg (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 : ℝ[X]))).toQuadraticMap = 0 := by
  rw [← LinearMap.BilinForm.sigNeg_toMatrix basisXSq,
    traceForm_toMatrix_X_sq, toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares]
  exact (Set.ncard_eq_zero).mpr (by ext i; fin_cases i <;> simp)

/-- Evaluation at the root `0` of `x²`. -/
private noncomputable abbrev evalZero : AdjoinRoot (X ^ 2 : ℝ[X]) →ₐ[ℝ] ℝ :=
  liftAlgHom (X ^ 2) (Algebra.ofId ℝ ℝ) 0 (by simp)

/-- The kernel of evaluation at `0` on `ℝ[x] ⧸ (x²)`, a maximal ideal. -/
private noncomputable abbrev maximalIdealXSq : MaximalSpectrum (AdjoinRoot (X ^ 2 : ℝ[X])) :=
  ⟨RingHom.ker evalZero,
    RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨algebraMap ℝ _ r, by simp⟩⟩

/-- `ℝ[x] ⧸ (x²)` is local: every maximal ideal is the kernel of evaluation at `0`. -/
private theorem maximalSpectrum_X_sq_eq (𝔪 : MaximalSpectrum (AdjoinRoot (X ^ 2 : ℝ[X]))) :
    𝔪 = maximalIdealXSq := by
  refine MaximalSpectrum.ext
    (maximalIdealXSq.isMaximal.eq_of_le 𝔪.isMaximal.ne_top fun x hx ↦ ?_).symm
  obtain ⟨f, rfl⟩ := mk_surjective x
  have hroot : root (X ^ 2 : ℝ[X]) ∈ 𝔪.asIdeal :=
    𝔪.isMaximal.isPrime.mem_of_pow_mem 2 (by rw [← mk_X, ← map_pow, mk_self]; exact zero_mem _)
  obtain ⟨q, rfl⟩ : X ∣ f := by
    rw [X_dvd_iff]
    simpa [evalZero] using hx
  rw [map_mul, mk_X]
  exact Ideal.mul_mem_right _ _ hroot

/-- The residue field of `ℝ[x] ⧸ (x²)` at its maximal ideal is `ℝ`. -/
private theorem finrank_quotient_maximalIdealXSq :
    finrank ℝ (_ ⧸ maximalIdealXSq.asIdeal) = 1 := by
  rw [(Ideal.quotientKerAlgEquivOfSurjective (f := evalZero)
    fun r ↦ ⟨algebraMap ℝ _ r, by simp⟩).toLinearEquiv.finrank_eq, finrank_self]

/-- `ℝ[x] ⧸ (x²)` has one maximal ideal, with residue field `ℝ`: `r₁ = 1`. -/
theorem natCard_maximalSpectrum_X_sq_finrank_eq_one :
    Nat.card {𝔪 : MaximalSpectrum (AdjoinRoot (X ^ 2 : ℝ[X])) //
      finrank ℝ (_ ⧸ 𝔪.asIdeal) = 1} = 1 := by
  rw [natCard_subtype_of_forall_eq maximalSpectrum_X_sq_eq, finrank_quotient_maximalIdealXSq]
  simp

/-- No maximal ideal of `ℝ[x] ⧸ (x²)` has residue field `ℂ`: `r₂ = 0`. -/
theorem natCard_maximalSpectrum_X_sq_finrank_eq_two :
    Nat.card {𝔪 : MaximalSpectrum (AdjoinRoot (X ^ 2 : ℝ[X])) //
      finrank ℝ (_ ⧸ 𝔪.asIdeal) = 2} = 0 := by
  rw [natCard_subtype_of_forall_eq maximalSpectrum_X_sq_eq, finrank_quotient_maximalIdealXSq]
  simp

/-! ### `ℝ[x] ⧸ (x² + 1) ≅ ℂ` -/

/-- The basis `1, x` of `ℝ[x] ⧸ (x² + 1)`. -/
noncomputable abbrev basisXSqAddOne : Basis (Fin 2) ℝ (AdjoinRoot (X ^ 2 + 1 : ℝ[X])) :=
  rootPowBasis (by monicity!) (by compute_degree!)

/-- The trace of `f` modulo `x² + 1` is the sum `f(i) + f(-i)` of its values at the complex roots
of `x² + 1`. -/
theorem ofReal_trace_mk_X_sq_add_one (f : ℝ[X]) :
    (Algebra.trace ℝ (AdjoinRoot (X ^ 2 + 1 : ℝ[X])) (mk _ f) : ℂ) =
      aeval Complex.I f + aeval (-Complex.I) f := by
  have hI : (C Complex.I) ^ 2 = -1 := by rw [← C_pow, Complex.I_sq, C_neg, C_1]
  have h : (X ^ 2 + 1 : ℝ[X]).map (algebraMap ℝ ℂ) =
      (({Complex.I, -Complex.I} : Multiset ℂ).map fun a ↦ X - C a).prod := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, Polynomial.map_add, Polynomial.map_pow, map_X,
      Polynomial.map_one, C_neg]
    linear_combination hI
  have := map_trace_mk_eq_sum_roots_of_splits (algebraMap ℝ ℂ) (g := X ^ 2 + 1) (by monicity!)
    (IsAlgClosed.splits _) f
  rw [h, roots_multiset_prod_X_sub_C] at this
  simpa [aeval_def, eval_map, add_comm] using this

/-- In the basis `1, x` of `ℝ[x] ⧸ (x² + 1)` the trace form is `diag(2, -2)`. -/
theorem traceForm_toMatrix_X_sq_add_one :
    (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 + 1 : ℝ[X]))).toMatrix basisXSqAddOne =
      diagonal ![2, -2] := by
  ext i j
  rw [traceForm_toMatrix_rootPowBasis]
  apply Complex.ofReal_injective
  rw [ofReal_trace_mk_X_sq_add_one]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The trace form of `ℝ[x] ⧸ (x² + 1)` has one positive square. -/
theorem sigPos_traceForm_X_sq_add_one :
    sigPos (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 + 1 : ℝ[X]))).toQuadraticMap = 1 := by
  rw [← LinearMap.BilinForm.sigPos_toMatrix basisXSqAddOne,
    traceForm_toMatrix_X_sq_add_one, toQuadraticForm'_diagonal,
    QuadraticForm.sigPos_weightedSumSquares]
  exact Set.ncard_eq_one.mpr ⟨0, by ext i; fin_cases i <;> simp⟩

/-- The trace form of `ℝ[x] ⧸ (x² + 1)` has one negative square, so its signature is `0`. -/
theorem sigNeg_traceForm_X_sq_add_one :
    sigNeg (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 + 1 : ℝ[X]))).toQuadraticMap = 1 := by
  rw [← LinearMap.BilinForm.sigNeg_toMatrix basisXSqAddOne,
    traceForm_toMatrix_X_sq_add_one, toQuadraticForm'_diagonal,
    QuadraticForm.sigNeg_weightedSumSquares]
  exact Set.ncard_eq_one.mpr ⟨1, by ext i; fin_cases i <;> simp⟩

/-- `x² + 1` has no real root: there is no `ℝ`-algebra map `ℝ[x] ⧸ (x² + 1) → ℝ`. -/
theorem isEmpty_algHom_X_sq_add_one : IsEmpty (AdjoinRoot (X ^ 2 + 1 : ℝ[X]) →ₐ[ℝ] ℝ) := by
  refine ⟨fun φ ↦ ?_⟩
  have h := congrArg φ (mk_self (f := (X ^ 2 + 1 : ℝ[X])))
  simp only [map_add, map_pow, mk_X, map_one, map_zero] at h
  nlinarith [sq_nonneg (φ (root _))]

/-! ### `ℝ[x] ⧸ (x³ - x)` -/

/-- `x³ - x = x (x - 1) (x + 1)` splits over `ℝ`. -/
private theorem X_pow_three_sub_X_eq_prod :
    (X ^ 3 - X : ℝ[X]) = (({0, 1, -1} : Multiset ℝ).map fun a ↦ X - C a).prod := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, map_zero, map_one, map_neg]
  ring

/-- The basis `1, x, x²` of `ℝ[x] ⧸ (x³ - x)`. -/
noncomputable abbrev basisXPowThreeSubX : Basis (Fin 3) ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X])) :=
  rootPowBasis (by monicity!) (by compute_degree!)

/-- The trace of `f` modulo `x³ - x` is `f(0) + f(1) + f(-1)`. -/
theorem trace_mk_X_pow_three_sub_X (f : ℝ[X]) :
    Algebra.trace ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X])) (mk _ f) =
      f.eval 0 + f.eval 1 + f.eval (-1) := by
  rw [X_pow_three_sub_X_eq_prod, trace_mk_multiset_prod_X_sub_C]
  simp [add_assoc]

/-- In the basis `1, x, x²` of `ℝ[x] ⧸ (x³ - x)` the trace form has rows `(3, 0, 2)`,
`(0, 2, 0)`, `(2, 0, 2)`. -/
theorem traceForm_toMatrix_X_pow_three_sub_X :
    (Algebra.traceForm ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X]))).toMatrix
        basisXPowThreeSubX = !![3, 0, 2; 0, 2, 0; 2, 0, 2] := by
  ext i j
  rw [traceForm_toMatrix_rootPowBasis, trace_mk_X_pow_three_sub_X]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The trace form of `ℝ[x] ⧸ (x³ - x)` is positive definite: in the coordinates `a + b x + c x²`
it is `3 a² + 2 b² + 2 c² + 4 a c = a² + 2 b² + 2 (a + c)²`. -/
theorem posDef_traceForm_X_pow_three_sub_X :
    (Algebra.traceForm ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X]))).toQuadraticMap.PosDef := by
  intro α hα
  have hv : ⇑(basisXPowThreeSubX.repr α) ≠ 0 := by
    rwa [ne_eq, Finsupp.coe_eq_zero, LinearEquiv.map_eq_zero_iff]
  rw [LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec basisXPowThreeSubX,
    traceForm_toMatrix_X_pow_three_sub_X]
  set v : Fin 3 → ℝ := ⇑(basisXPowThreeSubX.repr α)
  have hQ : v ⬝ᵥ !![(3 : ℝ), 0, 2; 0, 2, 0; 2, 0, 2] *ᵥ v =
      v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * (v 0 + v 2) ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three]
    ring
  rw [hQ]
  by_contra h
  have h0 : v 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp <| by
    nlinarith [sq_nonneg (v 0 + v 2), sq_nonneg (v 1), sq_nonneg (v 0)]
  have h1 : v 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp <| by
    nlinarith [sq_nonneg (v 0 + v 2), sq_nonneg (v 1), sq_nonneg (v 0)]
  have h2 : v 0 + v 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp <| by
    nlinarith [sq_nonneg (v 0 + v 2), sq_nonneg (v 1), sq_nonneg (v 0)]
  exact hv (funext fun i ↦ by fin_cases i <;> simp <;> linarith)

/-- The trace form of `ℝ[x] ⧸ (x³ - x)` has three positive squares. -/
theorem sigPos_traceForm_X_pow_three_sub_X :
    sigPos (Algebra.traceForm ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X]))).toQuadraticMap = 3 := by
  have := Module.Finite.of_basis basisXPowThreeSubX
  rw [QuadraticForm.sigPos_eq_finrank_of_posDef posDef_traceForm_X_pow_three_sub_X,
    finrank_eq_card_basis basisXPowThreeSubX, Fintype.card_fin]

/-- The trace form of `ℝ[x] ⧸ (x³ - x)` has no negative square. -/
theorem sigNeg_traceForm_X_pow_three_sub_X :
    sigNeg (Algebra.traceForm ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X]))).toQuadraticMap = 0 := by
  have := Module.Finite.of_basis basisXPowThreeSubX
  exact QuadraticForm.sigNeg_eq_zero_of_posDef posDef_traceForm_X_pow_three_sub_X

/-- `x³ - x` has the three real roots `0`, `1`, `-1`: there are three `ℝ`-algebra maps
`ℝ[x] ⧸ (x³ - x) → ℝ`. -/
theorem natCard_algHom_X_pow_three_sub_X :
    Nat.card (AdjoinRoot (X ^ 3 - X : ℝ[X]) →ₐ[ℝ] ℝ) = 3 := by
  rw [Nat.card_congr (AdjoinRoot.equiv ℝ ℝ _ (by monicity! : (X ^ 3 - X : ℝ[X]).Monic).ne_zero),
    aroots_def, Algebra.algebraMap_self, Polynomial.map_id, X_pow_three_sub_X_eq_prod,
    roots_multiset_prod_X_sub_C,
    Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ (Multiset.mem_toFinset (a := x)).symm),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  norm_num

end TauCeti.TraceFormExamples
