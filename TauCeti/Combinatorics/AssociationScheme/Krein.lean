/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
import Mathlib.Analysis.Matrix.Order
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# Krein parameters of an association scheme

The Krein parameters of a symmetric association scheme are the coefficients of the entrywise product
of two primitive idempotents in the idempotent basis: `E_i ∘ E_j = |X|⁻¹ ∑_k q^k_(ij) E_k`,
with `q^k_(ij) = (∑_l v_l Q_(li) Q_(lj) Q_(lk)) / (|X| m_k)` (`TauCeti.kreinParam`). They are
nonnegative by the Schur product theorem (`Matrix.PosSemidef.hadamard`).

## Main definitions

* `TauCeti.kreinParam`: the Krein parameter `q^k_(ij)`.

## Main results

* `TauCeti.kreinParam_def`: the defining formula of the Krein parameter.
* `TauCeti.hadamard_eq_sum_kreinParam`: the entrywise product of two primitive idempotents expands
  in the idempotent basis with the Krein parameters, and every Krein parameter is nonnegative.
* `TauCeti.trace_hadamard_mul_idempotent`: the trace identity
  `tr ((E i ⊙ E j) E k) |X|² = ∑_l v_l Q_(li) Q_(lj) Q_(lk)`.
* `TauCeti.kreinParam_nonneg`: the Krein parameters are nonnegative.
* `TauCeti.kreinParam_mul`: `q^k_(ij) (|X| m_k) = ∑_l v_l Q_(li) Q_(lj) Q_(lk)`.
* `TauCeti.kreinParam_zero_left`, `TauCeti.kreinParam_zero_right`, `TauCeti.kreinParam_comm`,
  `TauCeti.sum_kreinParam`: the boundary and symmetry identities `q^k_(0j) = δ_jk`,
  `q^0_(ij) = δ_ij m_j`, `q^k_(ij) = q^k_(ji)` and `∑_i q^k_(ij) = m_j`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §11.4, p. 166–167.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §2.4, p. 17–19.
-/

public section

noncomputable section

open Finset Matrix
open scoped Matrix

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- The Krein parameter `q^k_(ij) = (∑_l v_l Q_(li) Q_(lj) Q_(lk)) / (|X| m_k)`. -/
noncomputable def kreinParam (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ)
    (i j k : Fin (d + 1)) : ℝ :=
  (∑ l, valency rel l * dualEigenmatrix rel E l i * dualEigenmatrix rel E l j *
      dualEigenmatrix rel E l k) / (Fintype.card X * (E k).trace)

omit [DecidableEq X] in
/-- The defining formula of the Krein parameter:
`q^k_(ij) = (∑ l, v_l Q_(li) Q_(lj) Q_(lk)) / (|X| m_k)`. -/
theorem kreinParam_def (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ)
    (i j k : Fin (d + 1)) :
    kreinParam rel E i j k = (∑ l, valency rel l * dualEigenmatrix rel E l i *
      dualEigenmatrix rel E l j * dualEigenmatrix rel E l k) /
        (Fintype.card X * (E k).trace) :=
  (rfl)

variable {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}

/-- The Krein trace identity: `tr ((E i ⊙ E j) E k) |X|² = ∑_l v_l Q_li Q_lj Q_lk`. -/
theorem trace_hadamard_mul_idempotent (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i j k : Fin (d + 1)) :
    ((E i ⊙ E j) * E k).trace * (Fintype.card X : ℝ) ^ 2 = ∑ l, valency rel l *
      dualEigenmatrix rel E l i * dualEigenmatrix rel E l j * dualEigenmatrix rel E l k := by
  classical
  have hc : (Fintype.card X : ℝ) ≠ 0 := h.natCast_card_ne_zero
  rw [← Matrix.trace_transpose_mul (E i ⊙ E j) (E k)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply]
  have hsub : ∀ x z : X, E i x z * E j x z * E k z x =
      (Fintype.card X : ℝ)⁻¹ ^ 3 * (dualEigenmatrix rel E (rel x z) i *
        dualEigenmatrix rel E (rel x z) j * dualEigenmatrix rel E (rel x z) k) := by
    intro x z
    rw [hE.apply_eq_dualEigenmatrix h i x z, hE.apply_eq_dualEigenmatrix h j x z,
      hE.apply_eq_dualEigenmatrix h k z x, h.rel_comm z x]
    ring
  simp_rw [hsub, ← Finset.mul_sum]
  set g : Fin (d + 1) → ℝ := fun l => dualEigenmatrix rel E l i *
    dualEigenmatrix rel E l j * dualEigenmatrix rel E l k with hg
  rw [sum_sum_apply_eq_sum_mul_valency rel g, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (Fintype.card X : ℝ)⁻¹ ^ 3 * ((Fintype.card X : ℝ) * valency rel l * g l) *
      (Fintype.card X : ℝ) ^ 2 = valency rel l * g l := by
    field_simp [hc]
  rw [this]
  simp only [hg]
  ring

/-- Multiplying a Krein parameter by `|X| m_k` recovers the numerator
`∑_l v_l Q_(li) Q_(lj) Q_(lk)`. -/
theorem kreinParam_mul (hE : IsPrimitiveIdempotents rel E) (i j k : Fin (d + 1)) :
    kreinParam rel E i j k * (Fintype.card X * (E k).trace) =
      ∑ l, valency rel l * dualEigenmatrix rel E l i * dualEigenmatrix rel E l j *
        dualEigenmatrix rel E l k := by
  rw [kreinParam]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by
    obtain ⟨v, -, hv0⟩ := hE.exists_mulVec_eq_self_ne_zero k
    have : Nonempty X := by
      by_contra hX
      rw [not_nonempty_iff] at hX
      exact hv0 (Subsingleton.elim _ _)
    exact_mod_cast (Fintype.card_ne_zero (α := X))
  exact div_mul_cancel₀ _ (mul_ne_zero hcard (hE.trace_ne_zero k))

/-- The expansion of the entrywise product of two primitive idempotents in the idempotent basis:
`E i ⊙ E j = |X|⁻¹ ∑_k q^k_(ij) E k`. -/
theorem hadamard_eq_sum_kreinParam_expansion (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i j : Fin (d + 1)) :
    E i ⊙ E j = (Fintype.card X : ℝ)⁻¹ • ∑ k, kreinParam rel E i j k • E k := by
  classical
  have hc : (Fintype.card X : ℝ) ≠ 0 := h.natCast_card_ne_zero
  rw [hE.eq_sum_trace_div_trace_smul
    (hadamard_mem_bmAlgebra (hE.mem_bmAlgebra i) (hE.mem_bmAlgebra j))]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  congr 1
  -- the coefficient is `tr ((E i ⊙ E j) E k) / tr E k = |X|⁻¹ q^k_(ij)`
  have htr := trace_hadamard_mul_idempotent h hE i j k
  have hm : (E k).trace ≠ 0 := hE.trace_ne_zero k
  have hqval : kreinParam rel E i j k =
      ((E i ⊙ E j) * E k).trace * (Fintype.card X : ℝ) / (E k).trace := by
    rw [kreinParam, ← htr]
    field_simp [hc, hm]
  rw [hqval]
  field_simp [hc, hm]

/-- On the range of `E k`, the entrywise product `E i ⊙ E j` acts by the scalar
`|X|⁻¹ q^k_(ij)`. -/
theorem hadamard_mulVec_eq_of_mulVec_eq (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i j k : Fin (d + 1)) (v : X → ℝ)
    (hv : E k *ᵥ v = v) :
    (E i ⊙ E j) *ᵥ v = ((Fintype.card X : ℝ)⁻¹ * kreinParam rel E i j k) • v := by
  have hcoeff : (∑ l, kreinParam rel E i j l • E l) * E k = kreinParam rel E i j k • E k :=
    sum_smul_mul_eq_smul_of_pairwise_mul_eq_zero (s := Finset.univ)
      (fun a _ b _ hab => hE.complete.ortho hab) (hE.complete.idem k) (kreinParam rel E i j)
      (Finset.mem_univ k)
  rw [hadamard_eq_sum_kreinParam_expansion h hE i j, Matrix.smul_mulVec, ← hv,
    Matrix.mulVec_mulVec, hcoeff, Matrix.smul_mulVec, hv, smul_smul]

/-- The Krein parameters are nonnegative: `0 ≤ q^k_(ij)`. -/
@[simp, grind .]
theorem kreinParam_nonneg (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j k : Fin (d + 1)) : 0 ≤ kreinParam rel E i j k := by
  obtain ⟨v, hv, hv0⟩ := hE.exists_mulVec_eq_self_ne_zero k
  have hpsd : (E i ⊙ E j).PosSemidef := (hE.posSemidef h i).hadamard (hE.posSemidef h j)
  have hnn : 0 ≤ v ⬝ᵥ ((E i ⊙ E j) *ᵥ v) := by
    simpa using hpsd.dotProduct_mulVec_nonneg v
  rw [hadamard_mulVec_eq_of_mulVec_eq h hE i j k v hv] at hnn
  rw [dotProduct_smul, smul_eq_mul] at hnn
  have hvpos : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := v)).2 hv0
  have hq : 0 ≤ (Fintype.card X : ℝ)⁻¹ * kreinParam rel E i j k := by
    have h' : 0 ≤ v ⬝ᵥ v * ((Fintype.card X : ℝ)⁻¹ * kreinParam rel E i j k) := by
      rwa [mul_comm]
    exact nonneg_of_mul_nonneg_right h' hvpos
  have hcard : (0 : ℝ) < (Fintype.card X : ℝ) := by
    obtain ⟨x⟩ := h.nonempty
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hpos : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ := inv_pos.mpr hcard
  exact nonneg_of_mul_nonneg_left (by rwa [mul_comm] at hq) hpos

/-- **The Krein conditions**: the entrywise product of two primitive idempotents expands in the
idempotent basis with the Krein parameters, `E i ⊙ E j = |X|⁻¹ ∑_k q^k_(ij) E k`, and every Krein
parameter is nonnegative (Brouwer and Haemers, Theorem 11.4.2, p. 167; Godsil, Theorem 2.4.2,
p. 19). -/
theorem hadamard_eq_sum_kreinParam (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i j : Fin (d + 1)) :
    E i ⊙ E j = (Fintype.card X : ℝ)⁻¹ • ∑ k, kreinParam rel E i j k • E k ∧
      ∀ k, 0 ≤ kreinParam rel E i j k :=
  ⟨hadamard_eq_sum_kreinParam_expansion h hE i j, fun k => kreinParam_nonneg h hE i j k⟩

/-- A Krein parameter is determined by its numerator: if the numerator sum is
`c * |X| * tr (E k)`, then `q^k_(ij) = c`. -/
private lemma kreinParam_eq_of_sum_eq (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i j k : Fin (d + 1)) {c : ℝ}
    (hsum : (∑ l, valency rel l * dualEigenmatrix rel E l i * dualEigenmatrix rel E l j *
      dualEigenmatrix rel E l k) = c * (Fintype.card X * (E k).trace)) :
    kreinParam rel E i j k = c := by
  rw [kreinParam_def, hsum]
  exact mul_div_cancel_right₀ _ (mul_ne_zero h.natCast_card_ne_zero (hE.trace_ne_zero k))

/-- The numerator of `q^0_(ij)` is `|X| m_j` when `i = j` and `0` otherwise. -/
private lemma sum_valency_mul_dualEigenmatrix_apply_zero_right (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i j : Fin (d + 1)) :
    (∑ l, valency rel l * dualEigenmatrix rel E l i * dualEigenmatrix rel E l j *
      dualEigenmatrix rel E l 0) =
      if i = j then (Fintype.card X : ℝ) * (E j).trace else 0 := by
  simp_rw [dualEigenmatrix_apply_zero_right h hE, mul_one]
  exact sum_valency_mul_dualEigenmatrix_mul_dualEigenmatrix h hE i j

/-- The numerator of `q^k_(0j)` is `|X| m_k` when `j = k` and `0` otherwise. -/
private lemma sum_valency_mul_dualEigenmatrix_apply_zero_left (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (j k : Fin (d + 1)) :
    (∑ l, valency rel l * dualEigenmatrix rel E l 0 * dualEigenmatrix rel E l j *
      dualEigenmatrix rel E l k) =
      if j = k then (Fintype.card X : ℝ) * (E k).trace else 0 := by
  simp_rw [dualEigenmatrix_apply_zero_right h hE, mul_one]
  exact sum_valency_mul_dualEigenmatrix_mul_dualEigenmatrix h hE j k

/-- The Krein parameters with last index `0`: `q^0_(ij) = δ_ij m_j`. -/
@[simp]
theorem kreinParam_zero_right (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) :
    kreinParam rel E i j 0 = if i = j then (E j).trace else 0 := by
  refine kreinParam_eq_of_sum_eq h hE i j 0 (c := if i = j then (E j).trace else 0) ?_
  rw [sum_valency_mul_dualEigenmatrix_apply_zero_right h hE i j]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, hE.trace_apply_zero, mul_one, mul_comm]
  · rw [ite_eq_right hij, ite_eq_right hij, zero_mul]

/-- The Krein parameters with first index `0`: `q^k_(0j) = δ_jk`. -/
@[simp]
theorem kreinParam_zero_left (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (j k : Fin (d + 1)) :
    kreinParam rel E 0 j k = if j = k then 1 else 0 := by
  refine kreinParam_eq_of_sum_eq h hE 0 j k (c := if j = k then 1 else 0) ?_
  rw [sum_valency_mul_dualEigenmatrix_apply_zero_left h hE j k]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
  · rw [ite_eq_right hjk, ite_eq_right hjk, zero_mul]

omit [DecidableEq X] in
/-- The Krein parameters are symmetric in their first two indices: `q^k_(ij) = q^k_(ji)`. -/
theorem kreinParam_comm (i j k : Fin (d + 1)) :
    kreinParam rel E i j k = kreinParam rel E j i k := by
  simp only [kreinParam]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The Krein parameters sum in the first index: `∑_i q^k_(ij) = m_j`. -/
@[simp]
theorem sum_kreinParam (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (j k : Fin (d + 1)) : ∑ i, kreinParam rel E i j k = (E j).trace := by
  classical
  have hc : (Fintype.card X : ℝ) ≠ 0 := h.natCast_card_ne_zero
  simp_rw [kreinParam_def]
  rw [← Finset.sum_div]
  -- swap the sums of `i` and `l`
  have hswap : (∑ i, ∑ l, valency rel l * dualEigenmatrix rel E l i *
      dualEigenmatrix rel E l j * dualEigenmatrix rel E l k) =
      ∑ l, valency rel l * dualEigenmatrix rel E l j * dualEigenmatrix rel E l k *
        (∑ i, dualEigenmatrix rel E l i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hswap]
  simp_rw [sum_dualEigenmatrix h hE]
  rw [Finset.sum_eq_single 0]
  · rw [ite_eq_left rfl]
    -- `Q_0j = m_j` and `Q_0k = m_k`, so the `l = 0` term is `|X| m_j m_k |X| / (|X| m_k) = m_j`
    rw [h.valency_zero, one_mul, dualEigenmatrix_apply_zero_left h j,
      dualEigenmatrix_apply_zero_left h k]
    field_simp [hc, hE.trace_ne_zero k]
  · intro l _ hl
    simp [hl]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

end TauCeti
