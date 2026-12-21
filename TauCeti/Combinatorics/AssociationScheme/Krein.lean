/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Krein parameters of an association scheme

The Krein parameters of a symmetric association scheme are the coefficients of the entrywise product
of two primitive idempotents in the idempotent basis: `E_i ∘ E_j = |X|⁻¹ ∑_k q^k_(ij) E_k`,
with `q^k_(ij) = (∑_l v_l Q_(li) Q_(lj) Q_(lk)) / (|X| m_k)` (`TauCeti.kreinParam`). They are
nonnegative, and the entrywise product of two positive semidefinite idempotents is positive
semidefinite.

## Main definitions

* `TauCeti.kreinParam`: the Krein parameter `q^k_(ij)`.

## Main results

* `TauCeti.hadamard_eq_sum_kreinParam`: the entrywise product of two primitive idempotents expands
  in the idempotent basis with the Krein parameters, and every Krein parameter is nonnegative.
* `TauCeti.trace_hadamard_mul_idempotent`: the trace identity
  `tr ((E i ⊙ E j) E k) |X|² = ∑_l v_l Q_(li) Q_(lj) Q_(lk)`.
* `TauCeti.kreinParam_nonneg`: the Krein parameters are nonnegative.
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

variable {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}

omit [DecidableEq X] in
/-- The trace of `(E i ⊙ E j) E k` as a double sum over `z` and `x`. -/
private lemma trace_hadamard_mul_eq_double (i j k : Fin (d + 1)) :
    ((E i ⊙ E j) * E k).trace =
      ∑ z : X, ∑ x : X, E i x z * E j x z * E k z x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.hadamard_apply]
  exact Finset.sum_comm

/-- The Krein trace identity: `tr ((E i ⊙ E j) E k) |X|² = ∑_l v_l Q_li Q_lj Q_lk`. -/
theorem trace_hadamard_mul_idempotent (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i j k : Fin (d + 1)) :
    ((E i ⊙ E j) * E k).trace * (Fintype.card X : ℝ) ^ 2 = ∑ l, valency rel l *
      dualEigenmatrix rel E l i * dualEigenmatrix rel E l j * dualEigenmatrix rel E l k := by
  classical
  have hc : (Fintype.card X : ℝ) ≠ 0 := h.natCast_card_ne_zero
  rw [trace_hadamard_mul_eq_double]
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
  have hgroup : (∑ z : X, ∑ x : X, g (rel x z)) =
      ∑ l : Fin (d + 1), (Fintype.card X : ℝ) * valency rel l * g l := by
    have hprod : (∑ z : X, ∑ x : X, g (rel x z)) = ∑ p : X × X, g (rel p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hprod]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (X × X)) (fun p : X × X => rel p.1 p.2)
      (fun p => g (rel p.1 p.2))]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hconst : (∑ p ∈ (Finset.univ : Finset (X × X)).filter (fun p => rel p.1 p.2 = l),
        g (rel p.1 p.2)) =
        ∑ _p ∈ (Finset.univ : Finset (X × X)).filter (fun p => rel p.1 p.2 = l), g l := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, ← card_mul_valency]
  rw [hgroup, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (Fintype.card X : ℝ)⁻¹ ^ 3 * ((Fintype.card X : ℝ) * valency rel l * g l) *
      (Fintype.card X : ℝ) ^ 2 = valency rel l * g l := by
    field_simp [hc]
  rw [this]
  simp only [hg]
  ring

/-- Multiplying a Krein parameter by `|X| m_k` recovers the numerator
`∑_l v_l Q_(li) Q_(lj) Q_(lk)`; the trace of `E k` is nonzero. -/
theorem kreinParam_mul (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j k : Fin (d + 1)) :
    kreinParam rel E i j k * (Fintype.card X * (E k).trace) =
      ∑ l, valency rel l * dualEigenmatrix rel E l i * dualEigenmatrix rel E l j *
        dualEigenmatrix rel E l k := by
  rw [kreinParam]
  exact div_mul_cancel₀ _ (mul_ne_zero h.natCast_card_ne_zero (hE.trace_ne_zero k))

/-- The expansion of the entrywise product of two primitive idempotents in the idempotent basis:
`E i ⊙ E j = |X|⁻¹ ∑_k q^k_(ij) E k`. -/
theorem hadamard_eq_sum_kreinParam_expansion (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i j : Fin (d + 1)) :
    E i ⊙ E j = (Fintype.card X : ℝ)⁻¹ • ∑ k, kreinParam rel E i j k • E k := by
  classical
  have hc : (Fintype.card X : ℝ) ≠ 0 := h.natCast_card_ne_zero
  -- expand `M ∈ bmAlgebra rel` in the idempotent basis
  have hexp : ∀ M : Matrix X X ℝ, M ∈ bmAlgebra rel →
      M = ∑ k, ((M * E k).trace / (E k).trace) • E k := by
    intro M hM
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (by rw [hE.span_eq_bmAlgebra]; exact hM)
    have hMsum : M = ∑ k, c k • E k := by rw [← hc']
    conv_lhs => rw [hMsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hmul : (∑ l, c l • E l) * E k = c k • E k := by
      rw [Finset.sum_mul]
      simp only [Matrix.smul_mul, hE.complete.toOrthogonalIdempotents.mul_eq]
      simp
    rw [hMsum, hmul, Matrix.trace_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ (hE.trace_ne_zero k)]
  rw [hexp _ (hadamard_mem_bmAlgebra (hE.mem_bmAlgebra i) (hE.mem_bmAlgebra j))]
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
  have h1 := hadamard_eq_sum_kreinParam_expansion h hE i j
  rw [h1]
  simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec]
  rw [Finset.sum_eq_single k]
  · rw [smul_smul, hv]
  · intro l _ hlk
    have horth : E l * E k = 0 := by
      rw [hE.complete.toOrthogonalIdempotents.mul_eq l k, ite_eq_right hlk]
    have hzero : E l *ᵥ v = 0 := by
      calc E l *ᵥ v = E l *ᵥ (E k *ᵥ v) := by rw [hv]
        _ = (E l * E k) *ᵥ v := Matrix.mulVec_mulVec v (E l) (E k)
        _ = 0 := by rw [horth, Matrix.zero_mulVec]
    rw [hzero, smul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- A nonzero vector in the range of `E k`. -/
private lemma exists_mulVec_eq_self_ne_zero (hE : IsPrimitiveIdempotents rel E) (k : Fin (d + 1)) :
    ∃ v : X → ℝ, E k *ᵥ v = v ∧ v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hE.ne_zero k
  ext x y
  set e : X → ℝ := Pi.single y 1
  have hv : E k *ᵥ (E k *ᵥ e) = E k *ᵥ e := by
    rw [Matrix.mulVec_mulVec, hE.complete.idem k]
  have h0 : E k *ᵥ e = 0 := hcon _ hv
  have := congrFun h0 x
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
  rw [Finset.sum_eq_single y] at this
  · simpa [e] using this
  · intro b _ hby
    simp [e, Pi.single_eq_of_ne hby]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- The Krein parameters are nonnegative: `E i ⊙ E j` is positive semidefinite and acts by
`|X|⁻¹ q^k_(ij)` on the range of `E k`. -/
theorem kreinParam_nonneg (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j k : Fin (d + 1)) : 0 ≤ kreinParam rel E i j k := by
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_self_ne_zero hE k
  have hpsd : (E i ⊙ E j).PosSemidef := (hE.posSemidef h i).hadamard (hE.posSemidef h j)
  have hnn : 0 ≤ v ⬝ᵥ ((E i ⊙ E j) *ᵥ v) := by
    simpa using hpsd.dotProduct_mulVec_nonneg v
  rw [hadamard_mulVec_eq_of_mulVec_eq h hE i j k v hv] at hnn
  rw [dotProduct_smul, smul_eq_mul] at hnn
  have hvpos : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ => mul_self_nonneg (v x)) ?_
    intro hzero
    exact hv0 (dotProduct_self_eq_zero.mp hzero.symm)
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

/-- The Krein parameters with last index `0`: `q^0_(ij) = δ_ij m_j`. -/
theorem kreinParam_zero_right (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) :
    kreinParam rel E i j 0 = if i = j then (E j).trace else 0 := by
  classical
  have hc : (Fintype.card X : ℝ) ≠ 0 := h.natCast_card_ne_zero
  have hsum : (∑ l, valency rel l * dualEigenmatrix rel E l i * dualEigenmatrix rel E l j *
      dualEigenmatrix rel E l 0) =
      if i = j then (Fintype.card X : ℝ) * (E j).trace else 0 := by
    have hQ0 : ∀ l, dualEigenmatrix rel E l 0 = 1 :=
      fun l => dualEigenmatrix_apply_zero_right h hE l
    simp_rw [hQ0, mul_one]
    have hPQ := eigenmatrix_mul_dualEigenmatrix h hE
    have hstep : ∀ l, valency rel l * dualEigenmatrix rel E l i * dualEigenmatrix rel E l j =
        (E j).trace * (eigenmatrix rel E j l * dualEigenmatrix rel E l i) := by
      intro l
      have htr := trace_mul_eigenmatrix_apply h hE j l
      calc valency rel l * dualEigenmatrix rel E l i * dualEigenmatrix rel E l j
          = (valency rel l * dualEigenmatrix rel E l j) * dualEigenmatrix rel E l i := by ring
        _ = ((E j).trace * eigenmatrix rel E j l) * dualEigenmatrix rel E l i := by rw [htr]
        _ = (E j).trace * (eigenmatrix rel E j l * dualEigenmatrix rel E l i) := by ring
    simp_rw [hstep]
    rw [← Finset.mul_sum]
    have h2 := congrFun (congrFun hPQ.1 j) i
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h2
    rw [h2]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij, Ne.symm hij]
  rw [kreinParam, hsum]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, hE.trace_apply_zero, mul_one]
    field_simp [hc]
  · rw [ite_eq_right hij, ite_eq_right hij]
    simp

/-- The Krein parameters with first index `0`: `q^k_(0j) = δ_jk`. -/
theorem kreinParam_zero_left (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (j k : Fin (d + 1)) :
    kreinParam rel E 0 j k = if j = k then 1 else 0 := by
  classical
  have hc : (Fintype.card X : ℝ) ≠ 0 := h.natCast_card_ne_zero
  have hsum : (∑ l, valency rel l * dualEigenmatrix rel E l 0 * dualEigenmatrix rel E l j *
      dualEigenmatrix rel E l k) = if j = k then (Fintype.card X : ℝ) * (E k).trace else 0 := by
    have hQ0 : ∀ l, dualEigenmatrix rel E l 0 = 1 :=
      fun l => dualEigenmatrix_apply_zero_right h hE l
    simp_rw [hQ0, mul_one]
    have hPQ := eigenmatrix_mul_dualEigenmatrix h hE
    have hstep : ∀ l, valency rel l * dualEigenmatrix rel E l j * dualEigenmatrix rel E l k =
        (E k).trace * (eigenmatrix rel E k l * dualEigenmatrix rel E l j) := by
      intro l
      have htr := trace_mul_eigenmatrix_apply h hE k l
      calc valency rel l * dualEigenmatrix rel E l j * dualEigenmatrix rel E l k
          = (valency rel l * dualEigenmatrix rel E l k) * dualEigenmatrix rel E l j := by ring
        _ = ((E k).trace * eigenmatrix rel E k l) * dualEigenmatrix rel E l j := by rw [htr]
        _ = (E k).trace * (eigenmatrix rel E k l * dualEigenmatrix rel E l j) := by ring
    simp_rw [hstep]
    rw [← Finset.mul_sum]
    have h2 := congrFun (congrFun hPQ.1 k) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h2
    rw [h2]
    by_cases hjk : j = k
    · subst hjk; simp [mul_comm]
    · simp [hjk, Ne.symm hjk]
  rw [kreinParam, hsum]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, ite_eq_left rfl]
    field_simp [hE.trace_ne_zero j]
  · rw [ite_eq_right hjk, ite_eq_right hjk]
    simp

omit [DecidableEq X] in
/-- The Krein parameters are symmetric in their first two indices: `q^k_(ij) = q^k_(ji)`. -/
theorem kreinParam_comm (i j k : Fin (d + 1)) :
    kreinParam rel E i j k = kreinParam rel E j i k := by
  simp only [kreinParam]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The Krein parameters sum in the first index: `∑_i q^k_(ij) = m_j`. -/
theorem sum_kreinParam (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (j k : Fin (d + 1)) : ∑ i, kreinParam rel E i j k = (E j).trace := by
  classical
  have hc : (Fintype.card X : ℝ) ≠ 0 := h.natCast_card_ne_zero
  have hsum : ∀ i, kreinParam rel E i j k = (∑ l, valency rel l * dualEigenmatrix rel E l i *
      dualEigenmatrix rel E l j * dualEigenmatrix rel E l k) / (Fintype.card X * (E k).trace) :=
    fun i => rfl
  simp_rw [hsum]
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
  have hQsum : ∀ l : Fin (d + 1), (∑ i, dualEigenmatrix rel E l i) =
      if l = 0 then (Fintype.card X : ℝ) else 0 := by
    intro l
    have hQP := (eigenmatrix_mul_dualEigenmatrix h hE).2.1
    have h2 := congrFun (congrFun hQP l) 0
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h2
    have : ∀ i, dualEigenmatrix rel E l i = dualEigenmatrix rel E l i * eigenmatrix rel E i 0 := by
      intro i
      rw [eigenmatrix_apply_zero_right h hE i, mul_one]
    rw [Finset.sum_congr rfl fun i _ => this i, h2]
    by_cases hl : l = 0 <;> simp [hl]
  simp_rw [hQsum]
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
