/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Order.Monotone.FiberCard

/-!
# One-row bideterminants, Gram matrix, hook number, and multinomial span

When a Young diagram `μ` has at most one row (`μ.colLen 0 ≤ 1`), every column minor of a filling
`T` is a `1 × 1` determinant, so `bideterminant R μ hμ T` is a single monomial in the first column
of variables with exponent `rowEntryCount μ T a` at `(a, 0)`
(`TauCeti.DualWeylModule.bideterminant_of_colLen_le_one`). Its Fock (jet) pairing with another
one-row bideterminant is `∏ a, (rowEntryCount μ T a)!` when the row-multiplicity vectors agree and
`0` otherwise (`TauCeti.DualWeylModule.jetPairing_bideterminant_of_colLen_le_one`).

Expanding the one-row Weyl kernel `(∑ a, y a 0 * x a 0) ^ (μ.rowLen 0)` by the multinomial theorem
and applying `TauCeti.DualWeylModule.gramMatrix_eq_iff` shows that `gramMatrix R N μ` is diagonal
with diagonal entries `Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling U))`
(`TauCeti.DualWeylModule.gramMatrix_of_colLen_le_one`). Consequently:
* the one-row hook number equals `(μ.rowLen 0)!`
  (`TauCeti.DualWeylModule.jetPairing_bideterminant_highest_of_colLen_le_one`);
* pairing `P_μ(ξ) := ∑ U, (gramMatrix R N μ *ᵥ ξ) U • b_U` against `b_V` recovers
  `(μ.rowLen 0)! * ξ V` (`TauCeti.DualWeylModule.jetPairing_sum_gramMatrix_mulVec_bideterminant`);
* over a characteristic-zero integral domain `R` with a subring `A`, `P_μ(ξ)` lies in the `A`-span
  of the multinomial-weighted standard bideterminants iff every coordinate `ξ U` lies in `A`
  (`TauCeti.DualWeylModule.mem_span_multinomial_bideterminant_iff`).

## Main definitions

* `TauCeti.DualWeylModule.rowEntryCount`: multiplicity of row index `a : Fin N` in row `0` of `T`.

## Main results

* `TauCeti.DualWeylModule.bideterminant_of_colLen_le_one`: one-row bideterminant as a monomial.
* `TauCeti.DualWeylModule.jetPairing_bideterminant_of_colLen_le_one`: one-row Fock pairing.
* `TauCeti.DualWeylModule.jetPairing_bideterminant_highest_of_colLen_le_one`: one-row hook number.
* `TauCeti.DualWeylModule.weylKernel_of_colLen_le_one`: one-row Weyl kernel as a power of a dot
  product.
* `TauCeti.DualWeylModule.exists_boundedSSYT_rowEntryCount_eq`: every composition of `μ.rowLen 0`
  arises as the first-row multiplicities of a one-row `BoundedSSYT`.
* `TauCeti.DualWeylModule.gramMatrix_of_colLen_le_one`: one-row Gram matrix is diagonal with
  multinomial entries.
* `TauCeti.DualWeylModule.jetPairing_sum_gramMatrix_mulVec_bideterminant`: one-row Fock pairing of
  `P_μ(ξ)` against `b_V` equals `(μ.rowLen 0)! * ξ V`.
* `TauCeti.DualWeylModule.mem_span_multinomial_bideterminant_iff`: integrality of `ξ` in `A` via
  the `A`-span of the multinomial-weighted standard bideterminants.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003): the contravariant form on Weyl modules.

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), `src/Lib/GLn/SchurModule/GramMatrix.lean` (`New.prod_tableauPoly_one_row`,
`New.hookNumber_one_row`, `New.toPoly_mem_span_multinomialMonomial_iff`).
-/

public section

open MvPolynomial Finset Nat Matrix

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} {N n : ℕ}

/-- The multiplicity of row index `a : Fin N` in the first row of a filling `T` of `μ`. -/
def rowEntryCount (μ : YoungDiagram) (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (a : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin (μ.rowLen 0) ↦
    T 0 j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt) = a).card

variable (R) in
/-- For a Young diagram with at most one row (`μ.colLen 0 ≤ 1`), `bideterminant R μ hμ T` is the
first-column monomial with exponent `rowEntryCount μ T a` at `(a, 0)`. -/
theorem bideterminant_of_colLen_le_one [CommRing R] {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1)
    (hμ : μ.colLen 0 ≤ n) (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    bideterminant R μ hμ T =
      monomial (Finsupp.equivFunOnFinite.symm fun p : Fin N × Fin n ↦
        if (p.snd : ℕ) = 0 then rowEntryCount μ T p.fst else 0) 1 := by
  have hexp : (∑ j : Fin (μ.rowLen 0), Finsupp.single
      (T 0 j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt),
        ⟨0, lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt))
          ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ)⟩) 1) =
      Finsupp.equivFunOnFinite.symm fun p : Fin N × Fin n ↦
        if (p.snd : ℕ) = 0 then rowEntryCount μ T p.fst else 0 := by
    refine Finsupp.ext fun ⟨a, b⟩ ↦ ?_
    by_cases hp : (b : ℕ) = 0
    · simp [Finsupp.single_apply, Fin.ext_iff, hp, rowEntryCount]
    · simp [Fin.ext_iff, hp]
  rw [← hexp, bideterminant_eq_prod_univ, MvPolynomial.monomial_sum_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcol : μ.colLen j = 1 :=
    le_antisymm ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hrow)
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt))
  rw [columnMinor_def, Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_apply]
  have huniq : ∀ σ : Equiv.Perm (Fin (μ.colLen j)), σ = 1 := fun σ ↦ by
    ext x; have := x.isLt; have := (σ x).isLt; omega
  rw [Finset.sum_eq_single 1 (fun σ _ hσ ↦ absurd (huniq σ) hσ) (by simp)]
  have h0 : (0 : ℕ) < μ.colLen j := by omega
  rw [Equiv.Perm.sign_one, one_smul,
    Finset.prod_eq_single ⟨0, h0⟩ (fun x _ hx ↦ absurd (Fin.ext (by have := x.isLt; omega)) hx)
      (by simp)]
  simp [Matrix.mvPolynomialX_apply, MvPolynomial.X]

variable (R) in
/-- Exact Fock pairing of two one-row bideterminants: `∏ a, (rowEntryCount μ T a)!` when their
first-row multiplicities agree, and `0` otherwise. -/
theorem jetPairing_bideterminant_of_colLen_le_one [CommRing R] {μ : YoungDiagram}
    (hrow : μ.colLen 0 ≤ 1) (hμ : μ.colLen 0 ≤ n) (T T' : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    jetPairing (bideterminant R μ hμ T)
      (bideterminant R μ hμ T' : MvPowerSeries (Fin N × Fin n) R) =
      if rowEntryCount μ T = rowEntryCount μ T' then
        ∏ a : Fin N, ((rowEntryCount μ T a)! : R)
      else 0 := by
  have hrow0 (hn : ¬ 0 < n) : μ.rowLen 0 = 0 := by
    by_contra hne
    have := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))) hμ
    omega
  rw [bideterminant_of_colLen_le_one R hrow hμ T, bideterminant_of_colLen_le_one R hrow hμ T',
    jetPairing_monomial, MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial]
  by_cases hc : rowEntryCount μ T = rowEntryCount μ T'
  · simp only [hc, ↓reduceIte, one_mul, mul_one]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    by_cases hn : 0 < n
    · rw [Finset.prod_eq_single ⟨0, hn⟩ (fun b _ hb ↦ by simp [Fin.ext_iff.not.mp hb]) (by simp)]
      simp
    · have : IsEmpty (Fin n) := ⟨fun x ↦ hn (Nat.zero_le x.val |>.trans_lt x.isLt)⟩
      simp [rowEntryCount, hrow0 hn]
  · have hne : (Finsupp.equivFunOnFinite.symm fun p : Fin N × Fin n ↦
        if (p.snd : ℕ) = 0 then rowEntryCount μ T' p.fst else 0) ≠
      Finsupp.equivFunOnFinite.symm fun p : Fin N × Fin n ↦
        if (p.snd : ℕ) = 0 then rowEntryCount μ T p.fst else 0 := fun h ↦ hc <| funext fun a ↦ by
      by_cases hn : 0 < n
      · simpa using (DFunLike.congr_fun h (a, ⟨0, hn⟩)).symm
      · simp [rowEntryCount, hrow0 hn]
    simp [hne, hc]

variable (R) in
/-- **One-row hook number.** For `μ.colLen 0 ≤ 1`, the Fock self-pairing of the highest-weight
bideterminant equals `(μ.rowLen 0)!`. -/
theorem jetPairing_bideterminant_highest_of_colLen_le_one [CommRing R] {μ : YoungDiagram}
    (hrow : μ.colLen 0 ≤ 1) (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    jetPairing (bideterminant R μ hμ fun i j hij ↦
        ⟨i, (YoungDiagram.mem_iff_lt_colLen.mp hij).trans_le
          ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hN)⟩)
      ((bideterminant R μ hμ fun i j hij ↦
        ⟨i, (YoungDiagram.mem_iff_lt_colLen.mp hij).trans_le
          ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hN)⟩ : MvPolynomial (Fin N × Fin n) R) :
        MvPowerSeries (Fin N × Fin n) R) = ((μ.rowLen 0)! : R) := by
  rw [jetPairing_bideterminant_of_colLen_le_one R hrow hμ, ite_eq_left rfl]
  by_cases h0 : 0 < N
  · rw [Finset.prod_eq_single ⟨0, h0⟩ (fun a _ ha ↦ by
      have ha' : (0 : ℕ) ≠ a.val := fun h ↦ ha (Fin.ext h.symm)
      simp [rowEntryCount, Fin.ext_iff, ha']) (by simp)]
    simp [rowEntryCount]
  · have hr : μ.rowLen 0 = 0 := by
      by_contra hne
      have := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))) hN
      omega
    have : IsEmpty (Fin N) := ⟨fun x ↦ h0 (Nat.zero_le x.val |>.trans_lt x.isLt)⟩
    simp [hr]

variable (R) in
/-- For a Young diagram with at most one row (`μ.colLen 0 ≤ 1`), the Weyl kernel of two `N × 1`
matrices is the `μ.rowLen 0`-th power of the dot product of their columns. -/
theorem weylKernel_of_colLen_le_one [CommRing R] {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1)
    (x y : Matrix (Fin N) (Fin 1) R) :
    weylKernel μ hrow x y = (∑ a : Fin N, y a 0 * x a 0) ^ (μ.rowLen 0) := by
  rw [weylKernel_def, Finset.prod_eq_pow_card (b := ∑ a : Fin N, y a 0 * x a 0)]
  · simp
  · intro j _
    have hcol : μ.colLen j = 1 := le_antisymm ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hrow)
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt))
    rw [Matrix.det_apply]
    have huniq : ∀ σ : Equiv.Perm (Fin (μ.colLen j)), σ = 1 := fun σ ↦ by
      ext a; have := a.isLt; have := (σ a).isLt; omega
    rw [Finset.sum_eq_single 1 (fun σ _ hσ ↦ absurd (huniq σ) hσ) (by simp)]
    have h0 : (0 : ℕ) < μ.colLen j := by omega
    rw [Equiv.Perm.sign_one, one_smul,
      Finset.prod_eq_single ⟨0, h0⟩ (fun a _ ha ↦ absurd (Fin.ext (by have := a.isLt; omega)) ha)
        (by simp)]
    simp [Matrix.mul_apply]

/-- Every multiplicity vector `c : Fin N → ℕ` summing to `μ.rowLen 0` is realized as the first-row
entry counts of a bounded semistandard Young tableau when `μ.colLen 0 ≤ 1`. -/
theorem exists_boundedSSYT_rowEntryCount_eq {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1)
    {c : Fin N → ℕ} (hc : ∑ a : Fin N, c a = μ.rowLen 0) :
    ∃ U : BoundedSSYT N μ, rowEntryCount μ (ssytFilling U) = c := by
  have hsum : ∑ a : Fin N, c a = Fintype.card (Fin (μ.rowLen 0)) := by simpa using hc
  obtain ⟨b, hb, hfib⟩ := (TauCeti.existsUnique_monotone_card_fiber hsum).exists
  let T : _root_.SemistandardYoungTableau μ :=
    { entry := fun i j ↦ if h : i = 0 ∧ j < μ.rowLen 0 then (b ⟨j, h.right⟩ : ℕ) else 0
      row_weak' := fun {i j₁ j₂} hj hmem ↦ by
        have hi : i = 0 := by have := YoungDiagram.lt_colLen_zero_of_mem hmem; omega
        subst hi
        have h2 : j₂ < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
        simp only [true_and, hj.trans h2, h2, ↓reduceDIte]
        exact hb (Fin.mk_le_mk.mpr hj.le)
      col_strict' := fun {i₁ i₂ j} hi hmem ↦ by
        have := YoungDiagram.lt_colLen_zero_of_mem hmem; omega
      zeros' := fun {i j} hnot ↦ by
        by_cases h : i = 0 ∧ j < μ.rowLen 0
        · exact absurd (h.left ▸ YoungDiagram.mem_iff_lt_rowLen.mpr h.right) hnot
        · simp [h] }
  refine ⟨⟨T, fun i j hmem ↦ ?_⟩, funext fun a ↦ ?_⟩
  · have hi : i = 0 := by have := YoungDiagram.lt_colLen_zero_of_mem hmem; omega
    subst hi
    have hj : j < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hTe : T 0 j = (b ⟨j, hj⟩ : ℕ) := dite_eq_left ⟨rfl, hj⟩
    rw [hTe]
    exact (b ⟨j, hj⟩).isLt
  · have hTe (x : Fin (μ.rowLen 0)) : T 0 x = (b x : ℕ) := dite_eq_left ⟨rfl, x.isLt⟩
    simpa [rowEntryCount, Fin.ext_iff, hTe] using hfib a

variable (R) in
/-- **One-row Gram matrix.** For a Young diagram `μ` with at most one row (`μ.colLen 0 ≤ 1`),
`gramMatrix R N μ` is diagonal with diagonal entries given by the multinomial coefficients of the
first-row entry multiplicities. -/
theorem gramMatrix_of_colLen_le_one [CommRing R] {μ : YoungDiagram}
    [DecidableEq (BoundedSSYT N μ)] (hrow : μ.colLen 0 ≤ 1) :
    gramMatrix R N μ = Matrix.diagonal fun U : BoundedSSYT N μ ↦
      (Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling U)) : R) := by
  suffices hℤ : gramMatrix ℤ N μ = Matrix.diagonal fun U : BoundedSSYT N μ ↦
      (Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling U)) : ℤ) by
    rw [← gramMatrix_map (Int.castRingHom R), hℤ, Matrix.diagonal_map (map_zero _)]
    congr 1; ext U; simp
  rw [gramMatrix_eq_iff (R := ℤ) (n := 1) hrow]
  intro x y
  have hev (z : Matrix (Fin N) (Fin 1) ℤ) (U : BoundedSSYT N μ) :
      evalVector μ hrow z U = ∏ a : Fin N, (z a 0) ^ (rowEntryCount μ (ssytFilling U) a) := by
    rw [evalVector_apply, bideterminant_of_colLen_le_one ℤ hrow hrow, MvPolynomial.eval_monomial,
      one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ ↦ by simp
  rw [weylKernel_of_colLen_le_one ℤ hrow, Finset.sum_pow_eq_sum_piAntidiag, dotProduct]
  simp only [Matrix.mulVec_diagonal]
  refine (Finset.sum_bij (fun U _ ↦ rowEntryCount μ (ssytFilling U)) ?_ ?_ ?_ ?_).symm
  · intro U _
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    have hsum : ∑ a : Fin N, rowEntryCount μ (ssytFilling U) a = μ.rowLen 0 := by
      simpa [rowEntryCount] using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
        (t := Finset.univ) (f := fun j : Fin (μ.rowLen 0) ↦
          ssytFilling U 0 j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt))
        (fun _ _ ↦ Finset.mem_univ _)).symm
    exact hsum
  · intro U _ V _ hUV
    exact (linearIndependent_bideterminant_ssytFilling ℤ N μ hrow).injective (by
      rw [bideterminant_of_colLen_le_one ℤ hrow hrow, bideterminant_of_colLen_le_one ℤ hrow hrow,
        hUV])
  · intro c hc
    obtain ⟨U, hU⟩ := exists_boundedSSYT_rowEntryCount_eq hrow (Finset.mem_piAntidiag.mp hc).left
    exact ⟨U, Finset.mem_univ _, hU⟩
  · intro U _
    rw [hev x U, hev y U, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun a _ ↦ by rw [← mul_pow, mul_comm]

variable (R) in
/-- **One-row dual pairing.** Pairing `P_μ(ξ) := ∑ U, (gramMatrix R N μ *ᵥ ξ) U • b_U` against `b_V`
recovers `(μ.rowLen 0)! * ξ V`. -/
theorem jetPairing_sum_gramMatrix_mulVec_bideterminant [CommRing R] {μ : YoungDiagram}
    (hrow : μ.colLen 0 ≤ 1) (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R)
    (V : BoundedSSYT N μ) :
    jetPairing (∑ U : BoundedSSYT N μ,
      (gramMatrix R N μ *ᵥ ξ) U • bideterminant R μ hμ (ssytFilling U))
      (bideterminant R μ hμ (ssytFilling V) : MvPowerSeries (Fin N × Fin n) R) =
      ((μ.rowLen 0)! : R) * ξ V := by
  classical
  have hinj (U : BoundedSSYT N μ) (h : rowEntryCount μ (ssytFilling U) =
      rowEntryCount μ (ssytFilling V)) : U = V :=
    (linearIndependent_bideterminant_ssytFilling ℤ N μ hμ).injective (by
      rw [bideterminant_of_colLen_le_one ℤ hrow hμ, bideterminant_of_colLen_le_one ℤ hrow hμ, h])
  rw [gramMatrix_of_colLen_le_one R hrow, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_single V (fun U _ hUV ↦ by
      simp only [Matrix.mulVec_diagonal, map_smul, LinearMap.smul_apply, smul_eq_mul,
        jetPairing_bideterminant_of_colLen_le_one R hrow hμ]
      have hne : rowEntryCount μ (ssytFilling U) ≠ rowEntryCount μ (ssytFilling V) :=
        fun h ↦ hUV (hinj U h)
      simp [hne]) (by simp)]
  simp only [Matrix.mulVec_diagonal, map_smul, LinearMap.smul_apply, smul_eq_mul,
    jetPairing_bideterminant_of_colLen_le_one R hrow hμ, ↓reduceIte]
  have hsum : ∑ a : Fin N, rowEntryCount μ (ssytFilling V) a = μ.rowLen 0 := by
    simpa [rowEntryCount] using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (t := Finset.univ) (f := fun j : Fin (μ.rowLen 0) ↦
        ssytFilling V 0 j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt))
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have hspec := congrArg (Nat.cast (R := R))
    (Nat.multinomial_spec Finset.univ (rowEntryCount μ (ssytFilling V)))
  simp only [Nat.cast_mul, Nat.cast_prod, hsum] at hspec
  rw [mul_right_comm, mul_comm (Nat.multinomial _ _ : R), hspec]

variable (R) in
/-- **Integrality in the one-row multinomial basis.** Over a characteristic-zero integral domain `R`
with a subring `A`, `P_μ(ξ) := ∑ U, (gramMatrix R N μ *ᵥ ξ) U • b_U` lies in the `A`-span of the
multinomial-weighted standard bideterminants iff every coordinate `ξ U` lies in `A`. -/
theorem mem_span_multinomial_bideterminant_iff [CommRing R] [IsDomain R] [CharZero R]
    {μ : YoungDiagram} (hrow : μ.colLen 0 ≤ 1) (hμ : μ.colLen 0 ≤ n) (A : Subring R)
    (ξ : BoundedSSYT N μ → R) :
    (∀ U : BoundedSSYT N μ, ξ U ∈ A) ↔
      (∑ U : BoundedSSYT N μ,
        (gramMatrix R N μ *ᵥ ξ) U • bideterminant R μ hμ (ssytFilling U)) ∈
        Submodule.span A (Set.range fun U : BoundedSSYT N μ ↦
          (Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling U)) : R) •
            bideterminant R μ hμ (ssytFilling U)) := by
  classical
  simp only [gramMatrix_of_colLen_le_one R hrow, Matrix.mulVec_diagonal]
  constructor
  · intro hξ
    refine Submodule.sum_mem _ fun U _ ↦ ?_
    rw [mul_comm, mul_smul]
    exact Submodule.smul_mem _ (⟨ξ U, hξ U⟩ : A) (Submodule.subset_span ⟨U, rfl⟩)
  · intro hmem U
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have heq : (∑ V : BoundedSSYT N μ,
          ((c V : R) * (Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling V)) : R)) •
            bideterminant R μ hμ (ssytFilling V)) =
        ∑ V : BoundedSSYT N μ,
          (ξ V * (Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling V)) : R)) •
            bideterminant R μ hμ (ssytFilling V) := by
      simp only [Subring.smul_def, smul_smul] at hc
      rw [hc]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      rw [mul_comm]
    have hcoeff := congrFun
      ((linearIndependent_bideterminant_ssytFilling R N μ hμ).fintypeLinearCombination_injective
        (by simpa only [Fintype.linearCombination_apply] using heq)) U
    have hpos : (Nat.multinomial Finset.univ (rowEntryCount μ (ssytFilling U)) : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
    exact (mul_right_cancel₀ hpos hcoeff) ▸ (c U).property

end DualWeylModule

end TauCeti
