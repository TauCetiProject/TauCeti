/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span

/-!
# The finite gluing sum for two theta lifts

In a split Schrödinger model, a pole translation acts by a shift on one matrix and by a
character on the other. Summing their product over the residues leaves the character of
the corner of the matrix product, supported on the locus where clearing the indicated pole
makes both matrices integral. The choice of which matrix has the pole can vary by place.

The normalization is that of `New.IsSplitLevel.sum_translate_eq_gluedDatum` in
`New/UpperBound/Objects/Columns.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Objects/Columns.lean
-/

public section

open Matrix

namespace TauCeti.ThetaLift

open scoped Classical in
/-- If the column-scaled matrix is integral, exactly its column residue makes the pole
translation integral; if the scaled matrix is not integral, no residue works. -/
private theorem exists_translate_column_mem_iff {K b n : Type*} [Field K]
    (O : Subring K) (π : O) (hπ : (π : K) ≠ 0)
    (lift : (O ⧸ Ideal.span {π}) → O) (hlift : ∀ z, Ideal.Quotient.mk _ (lift z) = z)
    (T : Matrix n b K) (j : b) :
    ∃ z₀ : n → O ⧸ Ideal.span {π}, ∀ z : n → O ⧸ Ideal.span {π},
      (∀ r c, T.updateCol j (fun k ↦ T k j - (lift (z k) : K) / (π : K)) r c ∈ O) ↔
        (∀ r c, T.updateCol j (fun k ↦ (π : K) * T k j) r c ∈ O) ∧ z = z₀ := by
  classical
  let Tp := T.updateCol j (fun k ↦ (π : K) * T k j)
  have hclear (z : n → O ⧸ Ideal.span {π})
      (hz : ∀ r c, T.updateCol j (fun k ↦ T k j - (lift (z k) : K) / (π : K)) r c ∈ O) :
      ∀ r c, Tp r c ∈ O := by
    intro r c
    by_cases hc : c = j
    · subst c
      have hv : T r j - (lift (z r) : K) / (π : K) ∈ O := by simpa using hz r j
      simpa [Tp, mul_sub, mul_div_cancel₀ _ hπ] using
        O.add_mem (O.mul_mem π.property hv) (lift (z r)).property
    · simpa [Tp, updateCol_apply, hc] using hz r c
  by_cases h : ∀ r c, Tp r c ∈ O
  · let t (k : n) : O := ⟨(π : K) * T k j, by simpa [Tp] using h k j⟩
    let z₀ (k : n) := Ideal.Quotient.mk (Ideal.span {π}) (t k)
    have hmatch (z : n → O ⧸ Ideal.span {π}) (k : n) :
        T k j - (lift (z k) : K) / (π : K) ∈ O ↔ z₀ k = z k := by
      have hred : z₀ k = z k ↔ π ∣ t k - lift (z k) := by
        simpa only [hlift, Ideal.mem_span_singleton] using
          (Ideal.Quotient.eq (I := Ideal.span {π}) (x := t k) (y := lift (z k)))
      rw [hred]
      constructor
      · intro hk
        refine ⟨⟨_, hk⟩, Subtype.ext ?_⟩
        calc
          ↑(t k - lift (z k)) = (π : K) * T k j - (lift (z k) : K) := rfl
          _ = (π : K) * (T k j - (lift (z k) : K) / (π : K)) := by
            rw [mul_sub, mul_div_cancel₀ _ hπ]
      · rintro ⟨v, hv⟩
        have hv' : (π : K) * T k j - (lift (z k) : K) = (π : K) * (v : K) :=
          congrArg Subtype.val hv
        have he : T k j - (lift (z k) : K) / (π : K) = (v : K) :=
          mul_left_cancel₀ hπ (by rwa [mul_sub, mul_div_cancel₀ _ hπ])
        exact he ▸ v.property
    refine ⟨z₀, fun z ↦ ⟨fun hz ↦ ⟨h, funext fun k ↦
      ((hmatch z k).1 (by simpa using hz k j)).symm⟩, ?_⟩⟩
    rintro ⟨_, rfl⟩ r c
    by_cases hc : c = j
    · subst c
      simpa using (hmatch z₀ r).2 rfl
    · simpa [Tp, updateCol_apply, hc] using h r c
  · exact ⟨0, fun z ↦ ⟨fun hz ↦ (h (hclear z hz)).elim, fun hz ↦ (h hz.1).elim⟩⟩

open scoped Classical in
/-- In the local gluing sum with a pole in column `j`, the term for `z` tests the integrality
of that column after subtracting a lift of `z` divided by `π`. Its phase pairs that pole
vector with row `i` of the second matrix. The sum is supported on pairs integral after scaling
the column by `π`, and there it is the phase of the negative `(i,j)` entry of the unscaled
product. The additive character must be trivial on the integral subring `O`. -/
theorem sum_translate_column_eq_glued_datum {K C a b n : Type*} [Field K] [CommSemiring C]
    [Fintype n] (O : Subring K) (π : O) (hπ : (π : K) ≠ 0)
    [Fintype (O ⧸ Ideal.span {π})]
    (lift : (O ⧸ Ideal.span {π}) → O) (hlift : ∀ z, Ideal.Quotient.mk _ (lift z) = z)
    (ψ : AddChar K C) (hψ : ∀ x ∈ O, ψ x = 1)
    (T : Matrix n b K) (U : Matrix a n K) (j : b) (i : a) :
    (∑ z : n → O ⧸ Ideal.span {π},
      if (∀ r c, T.updateCol j (fun k ↦ T k j - (lift (z k) : K) / (π : K)) r c ∈ O) ∧
          (∀ r c, U r c ∈ O) then
        ψ (-(U.row i ⬝ᵥ fun k ↦ (lift (z k) : K) / (π : K))) else 0) =
    if (∀ r c, T.updateCol j (fun k ↦ (π : K) * T k j) r c ∈ O) ∧
        (∀ r c, U r c ∈ O) then ψ (-((U * T) i j)) else 0 := by
  classical
  obtain ⟨z₀, hz₀⟩ := exists_translate_column_mem_iff O π hπ lift hlift T j
  split_ifs with h
  · have hs (z : n → O ⧸ Ideal.span {π}) :
        ((∀ r c, T.updateCol j (fun k ↦ T k j - (lift (z k) : K) / (π : K)) r c ∈ O) ∧
          (∀ r c, U r c ∈ O)) ↔ z = z₀ :=
        (and_iff_left h.2).trans ((hz₀ z).trans (and_iff_right h.1))
    simp_rw [hs]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    have ht := (hz₀ z₀).2 ⟨h.1, rfl⟩
    have hd : U.row i ⬝ᵥ (fun k ↦ T k j - (lift (z₀ k) : K) / (π : K)) ∈ O :=
      O.sum_mem fun k _ ↦ O.mul_mem (h.2 i k) (by simpa using ht k j)
    let d := U.row i ⬝ᵥ fun k ↦ (lift (z₀ k) : K) / (π : K)
    have hd' : (U * T) i j - d ∈ O := by
      rw [Matrix.mul_apply]
      simpa only [d, dotProduct, row_apply, mul_sub, Finset.sum_sub_distrib] using hd
    calc
      ψ (-d) = ψ (((U * T) i j - d) + -(U * T) i j) := by
        rw [← sub_eq_add_neg, sub_right_comm, sub_self, zero_sub]
      _ = ψ (-((U * T) i j)) := by rw [ψ.map_add_eq_mul, hψ _ hd', one_mul]
  · exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun hz ↦ h ⟨((hz₀ z).1 hz.1).1, hz.2⟩

open scoped Classical in
/-- The gluing sum over a finite product of split local models. At the places in `S`, the pole
is in column `j` of `T`; at the complementary places it is in row `i` of `U`. In each case `π`
clears the pole. The result vanishes off the locus where the cleared matrices are integral.
On this locus it is the product of the phases of the negative `(i,j)` corner entries of `U * T`.
Equivalently, at each place the phase is the residue character `c ↦ ψ (-c/π)` evaluated on the
corner of the product of the cleared matrices: that corner is `π` times the original corner.
The residue lifts can be chosen independently at each place. -/
theorem sum_translate_eq_glued_datum {P C a b n : Type*} [Fintype P] [Fintype n]
    [CommSemiring C] {K : P → Type*} [∀ p, Field (K p)]
    (O : ∀ p, Subring (K p)) (π : ∀ p, O p) (hπ : ∀ p, (π p : K p) ≠ 0)
    [∀ p, Fintype (O p ⧸ Ideal.span {π p})]
    (lift : ∀ p, (O p ⧸ Ideal.span {π p}) → O p)
    (hlift : ∀ p z, Ideal.Quotient.mk _ (lift p z) = z)
    (ψ : ∀ p, AddChar (K p) C) (hψ : ∀ p x, x ∈ O p → ψ p x = 1)
    (S : Set P) (T : ∀ p, Matrix n b (K p)) (U : ∀ p, Matrix a n (K p)) (j : b) (i : a) :
    let v (p : P) (z : n → O p ⧸ Ideal.span {π p}) (k : n) := (lift p (z k) : K p) / (π p : K p)
    let colOK (p : P) (M : Matrix n b (K p)) := ∀ r c, M r c ∈ O p
    let rowOK (p : P) (M : Matrix a n (K p)) := ∀ r c, M r c ∈ O p
    let term (p : P) (z : n → O p ⧸ Ideal.span {π p}) :=
      if p ∈ S then
        if colOK p ((T p).updateCol j (fun k ↦ T p k j - v p z k)) ∧ rowOK p (U p)
        then ψ p (-((U p).row i ⬝ᵥ v p z)) else 0
      else
        if rowOK p ((U p).updateRow i (fun k ↦ U p i k - v p z k)) ∧ colOK p (T p)
        then ψ p (-(v p z ⬝ᵥ (T p).col j)) else 0
    let supported (p : P) :=
      if p ∈ S then
        colOK p ((T p).updateCol j (fun k ↦ (π p : K p) * T p k j)) ∧ rowOK p (U p)
      else rowOK p ((U p).updateRow i (fun k ↦ (π p : K p) * U p i k)) ∧ colOK p (T p)
    (∑ z : ∀ p, n → O p ⧸ Ideal.span {π p}, ∏ p, term p (z p)) =
      if ∀ p, supported p then ∏ p, ψ p (-((U p * T p) i j)) else 0 := by
  classical
  intro v colOK rowOK term supported
  have hlocal (p : P) : (∑ z, term p z) =
      if supported p then ψ p (-((U p * T p) i j)) else 0 := by
    by_cases hp : p ∈ S
    · simpa only [hp, ite_true, v, colOK, rowOK, term, supported] using
        sum_translate_column_eq_glued_datum (O p) (π p) (hπ p) (lift p) (hlift p) (ψ p) (hψ p)
          (T p) (U p) j i
    · have h := sum_translate_column_eq_glued_datum (O p) (π p) (hπ p) (lift p) (hlift p)
        (ψ p) (hψ p) (U p)ᵀ (T p)ᵀ i j
      rw [← transpose_mul (U p) (T p)] at h
      have hrow (M : Matrix a n (K p)) : (∀ k r, M r k ∈ O p) ↔ rowOK p M := forall_comm
      have hcol : (∀ c k, T p k c ∈ O p) ↔ colOK p (T p) := forall_comm
      simpa only [hp, ite_false, v, term, supported, updateCol_transpose,
        transpose_apply, hrow, hcol, row_transpose, dotProduct_comm] using h
  rw [← Fintype.prod_sum]
  simp_rw [hlocal]
  -- A failed local support condition gives a zero factor, with no nonemptiness assumption.
  split_ifs with h
  · exact Finset.prod_congr rfl fun p _ ↦ ite_eq_left (h p)
  · obtain ⟨p, hp⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)

end TauCeti.ThetaLift
