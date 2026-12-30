/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Finite-outcome POVMs and finite Naimark dilation

A finite-outcome POVM on `ℂⁿ` is a family `effect : Fin outcomes → Matrix (Fin n) (Fin n) ℂ` of
positive semidefinite matrices summing to `1` (`TauCeti.FinitePOVM`).

This file proves the finite-dimensional Naimark dilation theorem in its sharp minimal-dimension
form: every finite family `(E i)` of positive semidefinite matrices over an `RCLike` scalar field
`𝕜` summing to `1` dilates to a mutually orthogonal family of star projections `(Q i)` summing to
`1` on a space of dimension `∑ i, (E i).rank`, via an isometry `V` with `Vᴴ * V = 1` and
`E i = Vᴴ * Q i * V` (`TauCeti.exists_naimark_dilation_matrix`). Conversely, every matrix Naimark
dilation has ambient dimension at least `∑ i, (E i).rank`
(`TauCeti.sum_rank_le_of_naimark_dilation_matrix`), so `∑ i, (E i).rank` is the exact minimal
dilation dimension.

Specializing to `TauCeti.FinitePOVM n outcomes` and bounding each rank by `n` yields
`TauCeti.naimark_dilation_finite` with `m ≤ n * outcomes`. We also connect `FinitePOVM` to the
measurable-space carrier `TauCeti.PosOpValMeasure` via `FinitePOVM.toPosOpValMeasure`.

## Main declarations

* `TauCeti.exists_naimark_dilation_matrix`: minimal matrix Naimark dilation of dimension
  `∑ i, (E i).rank` over any `RCLike` field.
* `TauCeti.sum_rank_le_of_naimark_dilation_matrix`: lower bound `∑ i, (E i).rank ≤ |μ|` on any
  matrix Naimark dilation.
* `TauCeti.FinitePOVM`: finite-outcome POVMs on `ℂⁿ`.
* `TauCeti.FinitePOVM.isHermitian`, `le_one`, `sum_rank_le_mul`, `toPosOpValMeasure`: basic API
  for `FinitePOVM`.
* `TauCeti.naimark_dilation_finite`: finite Naimark dilation with `m ≤ n * outcomes`.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press (2002),
  Theorem 4.6.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2000), §2.2.6.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace TauCeti

section MatrixDilation

variable {𝕜 ι κ μ : Type*} [RCLike 𝕜] [Finite ι] [Fintype κ]

/-- Helper: the inner product against a diagonal matrix on Euclidean space. -/
private theorem inner_toEuclideanLin_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → 𝕜) (u v : EuclideanSpace 𝕜 m) :
    ⟪u, (Matrix.diagonal d).toEuclideanLin v⟫_𝕜 =
      ∑ p : m, d p * (starRingEnd 𝕜 (u.ofLp p) * v.ofLp p) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    Pi.star_apply, RCLike.star_def, WithLp.ofLp_toLp]
  ring

/-- Helper: block-coordinate projections `Q i` on `Fin m` are mutually orthogonal star
projections summing to `1`. -/
private theorem blockDiagProj_laws [DecidableEq κ] {m : ℕ} (tag : Fin m → κ) :
    let Q : κ → Matrix (Fin m) (Fin m) 𝕜 :=
      fun i => Matrix.diagonal fun p => if tag p = i then (1 : 𝕜) else 0
    (∀ i, IsStarProjection (Q i)) ∧ (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1 := by
  intro Q
  refine ⟨fun i => (isStarProjection_iff' (p := Q i)).mpr ⟨?_, ?_⟩,
    fun i j hij => ?_, ?_⟩
  · ext p q
    by_cases hpq : p = q
    · subst hpq; by_cases h : tag p = i <;> simp [Q, h]
    · simp [Q, hpq]
  · ext p q
    by_cases hpq : p = q
    · subst hpq; by_cases h : tag p = i <;> simp [Q, h]
    · simp [Q, Matrix.diagonal_apply_ne _ (Ne.symm hpq), Matrix.diagonal_apply_ne _ hpq]
  · ext p q
    by_cases hpq : p = q
    · subst hpq; by_cases hpi : tag p = i <;> simp [Q, hpi, hij]
    · simp [Q, hpq]
  · ext p q
    by_cases hpq : p = q
    · subst hpq; simp [Q]
    · simp [Q, hpq]

/-- Helper: a linear map `L` sending `x` to the coordinates of `A i x` in an orthonormal basis
`b i` of `range (A i)` compresses the `i`-th block projection to `E i` when `(A i)ᴴ * A i = E i`. -/
private theorem compress_blockDiagProj_eq [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (E A : κ → Matrix ι ι 𝕜) (hfac : ∀ i, (A i)ᴴ * A i = E i)
    (b : ∀ i : κ, OrthonormalBasis (Fin (E i).rank) 𝕜 (LinearMap.range (A i).toEuclideanLin))
    (e : (Σ i : κ, Fin (E i).rank) ≃ Fin (∑ i, (E i).rank))
    (i : κ) :
    let m := ∑ k, (E k).rank
    let L : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m) :=
      { toFun := fun x => WithLp.toLp 2 fun p =>
          ⟪(b (e.symm p).1 (e.symm p).2 : EuclideanSpace 𝕜 ι), (A (e.symm p).1).toEuclideanLin x⟫_𝕜
        map_add' := fun x y => by ext p; simp [inner_add_right]
        map_smul' := fun c x => by ext p; simp [inner_smul_right] }
    let V : Matrix (Fin m) ι 𝕜 := Matrix.toEuclideanLin.symm L
    let Q : Matrix (Fin m) (Fin m) 𝕜 :=
      Matrix.diagonal fun p => if (e.symm p).1 = i then (1 : 𝕜) else 0
    E i = Vᴴ * Q * V := by
  intro m L V Q
  have hVL : V.toEuclideanLin = L := Matrix.toEuclideanLin.apply_symm_apply L
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun y => ext_inner_left 𝕜 fun x => ?_)
  have hinner : ⟪x, (Vᴴ * Q * V).toEuclideanLin y⟫_𝕜 =
      ⟪L x, Q.toEuclideanLin (L y)⟫_𝕜 := by
    rw [← hVL, ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hQsum : ⟪L x, Q.toEuclideanLin (L y)⟫_𝕜 =
      ∑ j : Fin (E i).rank,
        ⟪(A i).toEuclideanLin x, (b i j : EuclideanSpace 𝕜 ι)⟫_𝕜 *
          ⟪(b i j : EuclideanSpace 𝕜 ι), (A i).toEuclideanLin y⟫_𝕜 := by
    rw [inner_toEuclideanLin_diagonal, ← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_sigma]
    refine (Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)).trans ?_
    have hL_apply (z : EuclideanSpace 𝕜 ι) (p : Fin m) :
        (L z).ofLp p =
          ⟪(b (e.symm p).1 (e.symm p).2 : EuclideanSpace 𝕜 ι),
            (A (e.symm p).1).toEuclideanLin z⟫_𝕜 := rfl
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : e.symm (e ⟨i, j⟩) = ⟨i, j⟩ := e.symm_apply_apply ⟨i, j⟩
    rw [hL_apply x, hL_apply y, he, ite_eq_left rfl, one_mul, inner_conj_symm]
  have hparseval :
      ∑ j : Fin (E i).rank,
        ⟪(A i).toEuclideanLin x, (b i j : EuclideanSpace 𝕜 ι)⟫_𝕜 *
          ⟪(b i j : EuclideanSpace 𝕜 ι), (A i).toEuclideanLin y⟫_𝕜 =
      ⟪(A i).toEuclideanLin x, (A i).toEuclideanLin y⟫_𝕜 := by
    let ax : LinearMap.range (A i).toEuclideanLin := ⟨(A i).toEuclideanLin x, ⟨x, rfl⟩⟩
    let ay : LinearMap.range (A i).toEuclideanLin := ⟨(A i).toEuclideanLin y, ⟨y, rfl⟩⟩
    simpa only [Submodule.coe_inner] using (b i).sum_inner_mul_inner ax ay
  have hA : ⟪(A i).toEuclideanLin x, (A i).toEuclideanLin y⟫_𝕜 =
      ⟪x, (E i).toEuclideanLin y⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← hfac i]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  exact (hinner.trans (hQsum.trans (hparseval.trans hA))).symm

/-- **Minimal finite-dimensional Naimark dilation**: every finite family `(E i)` of positive
semidefinite matrices summing to `1` is the compression `E i = Vᴴ * Q i * V` of a family of
pairwise orthogonal star projections summing to `1` on `Fin (∑ i, (E i).rank)` along an isometry
`V` with `Vᴴ * V = 1`. -/
theorem exists_naimark_dilation_matrix [DecidableEq ι] (E : κ → Matrix ι ι 𝕜)
    (hpos : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1) :
    ∃ (V : Matrix (Fin (∑ i, (E i).rank)) ι 𝕜)
      (Q : κ → Matrix (Fin (∑ i, (E i).rank)) (Fin (∑ i, (E i).rank)) 𝕜),
      Vᴴ * V = 1 ∧ (∀ i, IsStarProjection (Q i)) ∧ (∀ i j, i ≠ j → Q i * Q j = 0) ∧
      ∑ i, Q i = 1 ∧ ∀ i, E i = Vᴴ * Q i * V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let A : κ → Matrix ι ι 𝕜 := fun i => CFC.sqrt (E i)
  have hfac (i : κ) : (A i)ᴴ * A i = E i := by
    rw [Matrix.conjTranspose_sqrt, CFC.sqrt_mul_sqrt_self (E i) (hpos i).nonneg]
  have hfin (i : κ) : Module.finrank 𝕜 (LinearMap.range (A i).toEuclideanLin) = (E i).rank := by
    have hrank : (A i).rank = (E i).rank := (hpos i).rank_sqrt
    rw [← hrank, Matrix.rank_eq_finrank_range_toEuclideanLin]
  let b : ∀ i : κ, OrthonormalBasis (Fin (E i).rank) 𝕜 (LinearMap.range (A i).toEuclideanLin) :=
    fun i => (stdOrthonormalBasis 𝕜 _).reindex (finCongr (hfin i))
  let m : ℕ := ∑ i, (E i).rank
  let e : (Σ i : κ, Fin (E i).rank) ≃ Fin m :=
    (Fintype.equivFin (Σ i : κ, Fin (E i).rank)).trans (finCongr (by simp [m]))
  let L : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m) :=
    { toFun := fun x => WithLp.toLp 2 fun p =>
        ⟪(b (e.symm p).1 (e.symm p).2 : EuclideanSpace 𝕜 ι), (A (e.symm p).1).toEuclideanLin x⟫_𝕜
      map_add' := fun x y => by ext p; simp [inner_add_right]
      map_smul' := fun c x => by ext p; simp [inner_smul_right] }
  let V : Matrix (Fin m) ι 𝕜 := Matrix.toEuclideanLin.symm L
  let Q : κ → Matrix (Fin m) (Fin m) 𝕜 :=
    fun i => Matrix.diagonal fun p => if (e.symm p).1 = i then (1 : 𝕜) else 0
  have ⟨hQproj, hQorth, hQsum⟩ := blockDiagProj_laws (𝕜 := 𝕜) (fun p => (e.symm p).1)
  have hdil (i : κ) : E i = Vᴴ * Q i * V := compress_blockDiagProj_eq E A hfac b e i
  have hV : Vᴴ * V = 1 := by
    calc Vᴴ * V = Vᴴ * (∑ i, Q i) * V := by rw [hQsum, Matrix.mul_one]
      _ = ∑ i, Vᴴ * Q i * V := by simp [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ i, E i := Finset.sum_congr rfl fun i _ => (hdil i).symm
      _ = 1 := hsum
  exact ⟨V, Q, hV, hQproj, hQorth, hQsum, hdil⟩

/-- **Minimality lower bound**: any matrix Naimark dilation of `(E i)` on an index type `μ` has
cardinality at least `∑ i, (E i).rank`. -/
theorem sum_rank_le_of_naimark_dilation_matrix [Fintype μ] [DecidableEq μ]
    (E : κ → Matrix ι ι 𝕜) (V : Matrix μ ι 𝕜) (Q : κ → Matrix μ μ 𝕜)
    (hQ : ∀ i, IsStarProjection (Q i)) (hsum : ∑ i, Q i = 1)
    (hdil : ∀ i, E i = Vᴴ * Q i * V) :
    ∑ i, (E i).rank ≤ Fintype.card μ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hle (i : κ) : (E i).rank ≤ (Q i).rank := by
    have hfac : E i = (Q i * V)ᴴ * (Q i * V) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        show (Q i)ᴴ = Q i from by
          simpa [Matrix.star_eq_conjTranspose] using (hQ i).isSelfAdjoint.star_eq,
        ← Matrix.mul_assoc (Q i) (Q i) V, (hQ i).isIdempotentElem.eq, ← Matrix.mul_assoc, hdil i]
    rw [hfac, Matrix.rank_conjTranspose_mul_self]
    exact Matrix.rank_mul_le_left (Q i) V
  have htr : ∑ i, (Q i).rank = Fintype.card μ := by
    have hsum_eq : ∑ i, ((Q i).rank : 𝕜) = (Fintype.card μ : 𝕜) := by
      have : ∑ i, (Q i).trace = (1 : Matrix μ μ 𝕜).trace := by
        rw [← Matrix.trace_sum, hsum]
      simpa only [Matrix.IsIdempotentElem.trace_eq_rank (hQ _).isIdempotentElem,
        Matrix.trace_one] using this
    exact_mod_cast hsum_eq
  exact (Finset.sum_le_sum fun i _ => hle i).trans_eq htr

end MatrixDilation

/-! ## Finite-outcome POVMs on `ℂⁿ` -/

/-- A finite-outcome POVM on `ℂⁿ`: positive semidefinite effects summing to the identity. -/
@[ext]
structure FinitePOVM (n outcomes : ℕ) where
  /-- The effect matrix for each outcome. -/
  effect : Fin outcomes → Matrix (Fin n) (Fin n) ℂ
  /-- Every effect matrix is positive semidefinite. -/
  positive : ∀ i, (effect i).PosSemidef
  /-- The effects sum to the identity matrix. -/
  complete : ∑ i, effect i = 1

namespace FinitePOVM

/-- Every effect of a `FinitePOVM` is Hermitian. -/
theorem isHermitian {n outcomes : ℕ} (M : FinitePOVM n outcomes) (i : Fin outcomes) :
    (M.effect i).IsHermitian :=
  (M.positive i).isHermitian

/-- Every effect of a `FinitePOVM` satisfies `M.effect i ≤ 1`. -/
theorem le_one {n outcomes : ℕ} (M : FinitePOVM n outcomes) (i : Fin outcomes) :
    M.effect i ≤ 1 := by
  rw [← sub_nonneg, ← M.complete, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    add_sub_cancel_right]
  exact Finset.sum_nonneg fun j _ => (M.positive j).nonneg

/-- The sum of the ranks of the effects of a `FinitePOVM n outcomes` is at most `n * outcomes`. -/
theorem sum_rank_le_mul {n outcomes : ℕ} (M : FinitePOVM n outcomes) :
    ∑ i, (M.effect i).rank ≤ n * outcomes := by
  calc ∑ i : Fin outcomes, (M.effect i).rank
      ≤ ∑ _ : Fin outcomes, n :=
        Finset.sum_le_sum fun i _ => by
          simpa using Matrix.rank_le_card_height (M.effect i)
    _ = n * outcomes := by simp [mul_comm]

/-- Helper: diagonal matrix elements of a `FinitePOVM`'s effect sum match the weighted sum of
Dirac measures. -/
private theorem inner_toPosOpValMeasure_effect {n outcomes : ℕ} (M : FinitePOVM n outcomes)
    (B : Set (Fin outcomes)) (ξ : EuclideanSpace ℂ (Fin n)) :
    ⟪ξ, (letI := Classical.decPred (· ∈ B)
      ∑ i ∈ Finset.univ.filter (· ∈ B), (M.effect i).toEuclideanLin.toContinuousLinearMap) ξ⟫_ℂ =
      (((∑ i : Fin outcomes,
        ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re •
          MeasureTheory.Measure.dirac i) B).toReal : ℂ) := by
  classical
  have hquad (i : Fin outcomes) : 0 ≤ ⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ := by
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (M.positive i)).2 ξ.ofLp
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct_comm] using hv
  have hmeas :
      (∑ i : Fin outcomes,
        ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re •
          MeasureTheory.Measure.dirac i) B =
      ∑ i : Fin outcomes,
        ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re *
          Set.indicator B 1 i := by
    simp [sum_apply, smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [hmeas, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by by_cases hi : i ∈ B <;> simp [hi]))]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Complex.nonneg_iff.mp (hquad _)).1]
  rw [sum_apply, inner_sum, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B
  · simp only [hi, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one,
      Complex.ofReal_one, mul_one, LinearMap.coe_toContinuousLinearMap']
    exact Complex.ext rfl (Complex.nonneg_iff.mp (hquad i)).2.symm
  · simp [hi]

/-- Interpret a `FinitePOVM n outcomes` as a `PosOpValMeasure` on `Fin outcomes` with the discrete
measurable space, acting on `EuclideanSpace ℂ (Fin n)`. -/
def toPosOpValMeasure {n outcomes : ℕ} (M : FinitePOVM n outcomes) :
    PosOpValMeasure (Fin outcomes) (EuclideanSpace ℂ (Fin n)) where
  effect B _ :=
    letI := Classical.decPred (· ∈ B)
    ∑ i ∈ Finset.univ.filter (· ∈ B), (M.effect i).toEuclideanLin.toContinuousLinearMap
  diag ξ := ∑ i : Fin outcomes,
    ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re • MeasureTheory.Measure.dirac i
  diag_finite ξ := by
    have (i : Fin outcomes) : MeasureTheory.IsFiniteMeasure
        (ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re •
          MeasureTheory.Measure.dirac i) :=
      (MeasureTheory.Measure.dirac i).smul_finite ENNReal.ofReal_ne_top
    infer_instance
  inner_effect B _ ξ := M.inner_toPosOpValMeasure_effect B ξ
  effect_univ := by
    classical
    ext ξ i
    have hsum : (∑ c : Fin outcomes, M.effect c) *ᵥ ξ.ofLp = ξ.ofLp := by
      rw [M.complete, Matrix.one_mulVec]
    have hi := congrFun hsum i
    simpa [Finset.filter_true_of_mem, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.sum_mulVec] using hi

end FinitePOVM

/-- **Finite Naimark dilation**: every `FinitePOVM n outcomes` is the compression of a finite PVM
on `ℂᵐ` by an isometry `V : Matrix (Fin m) (Fin n) ℂ`, with `m ≤ n * outcomes`. -/
theorem naimark_dilation_finite {n outcomes : ℕ} (M : FinitePOVM n outcomes) :
    ∃ (m : ℕ) (V : Matrix (Fin m) (Fin n) ℂ) (Q : Fin outcomes → Matrix (Fin m) (Fin m) ℂ),
      m ≤ n * outcomes ∧ Vᴴ * V = 1 ∧ (∀ i, IsStarProjection (Q i)) ∧ ∑ i, Q i = 1 ∧
        ∀ i, M.effect i = Vᴴ * Q i * V := by
  obtain ⟨V, Q, hV, hQ, -, hsum, hdil⟩ :=
    exists_naimark_dilation_matrix M.effect M.positive M.complete
  exact ⟨∑ i, (M.effect i).rank, V, Q, M.sum_rank_le_mul, hV, hQ, hsum, hdil⟩

end TauCeti
