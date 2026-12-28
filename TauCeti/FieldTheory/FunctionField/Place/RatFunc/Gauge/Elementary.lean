/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.ElementaryGauge
public import TauCeti.FieldTheory.FunctionField.Place.Cartan.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Rescale

/-!
# Moving a local Smith type by an elementary rational gauge

For `G` diagonal with `(X - a)^m` in one position and ones elsewhere, the new matrix is
`G(qX) A G(X)⁻¹`. Suppose `A G(X)⁻¹` at `a` and `A` at the point `a/q` are integral
isomorphisms. The local Smith type at `a` moves to `a/q`. All other finite places retain
their types. The cases `m = 1` and `m = -1` move a simple zero and a simple pole, respectively.

Use `TauCeti.Place.cartanExponents_mul_diagGL_mulSingle_inv_eq_zero` to check the frame
condition from the determinant order and integrality of the divided column and the other columns.

For a list of transformations only the moves incident to a finite place affect
its Smith type. If all other moves miss the source and destination of a marked
move, both local frame tests can be checked on the original system.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954.
-/

public noncomputable section

open Matrix TauCeti Matrix.GeneralLinearGroup

namespace TauCeti.RatFunc

open _root_.Polynomial Place

variable {K : Type*} [Field K] {n : ℕ} (i : Fin n) (q : Kˣ) (a : K) (m : ℤ)
  (A : GL (Fin n) (RatFunc K))

local notation "D" => Matrix.GeneralLinearGroup.diagonal
local notation "pt(" b ")" => adicOfIrreducible (irreducible_X_sub_C b)

local notation "U" => polyUnit (_root_.Polynomial.X - _root_.Polynomial.C a)
  (_root_.Polynomial.X_sub_C_ne_zero a)

/-- The Smith type is unchanged at every finite place away from the two affected points. -/
theorem cartanExponents_elementaryGaugeTransform_of_ne (P : Place K (RatFunc K))
    (ha : P ≠ pt(a)) (hb : P ≠ pt(a / q)) (hi : P ≠ infty K) :
    (elementaryGaugeTransform i q a m A).cartanExponents P.integers =
      A.cartanExponents P.integers := by
  rw [elementaryGaugeTransform_eq_diagGL_mul_mul_inv]
  apply P.cartanExponents_diagGL_mulSingle_mul_mul_inv_of_ord_eq_zero
  · rw [ord_polyUnit_X_sub_C_zpow,
      ord_X_sub_C_eq_zero_of_ne a ha hi, mul_zero]
  · rw [ord_rescale_polyUnit_X_sub_C_zpow, ord_X_sub_C_eq_zero_of_ne _ hb hi, mul_zero]

/-- The elementary transformation moves the Smith type from `a` to `a/q` provided
`A G(X)⁻¹` at `a` and `A` at `a/q` are integral isomorphisms.
If the points coincide these conditions force the exponent to vanish. -/
theorem cartanExponents_adicOfIrreducible_elementaryGaugeTransform_eq_zero_and_eq
    (hA : (A * (D (Pi.mulSingle i (U ^ m)))⁻¹).cartanExponents
      pt(a).integers = 0)
    (hB : A.cartanExponents pt(a / q).integers = 0) :
    (elementaryGaugeTransform i q a m A).cartanExponents pt(a).integers = 0 ∧
      (elementaryGaugeTransform i q a m A).cartanExponents pt(a / q).integers =
        A.cartanExponents pt(a).integers := by
  by_cases h : pt(a) = pt(a / q)
  · rw [← h] at hB
    have hm : m = 0 := by
      have hd := pt(a).sum_cartanExponents_eq_ord_det A
      have he := pt(a).sum_cartanExponents_eq_ord_det
        (A * (D (Pi.mulSingle i (U ^ m)))⁻¹)
      simp only [hB, Pi.zero_apply, Finset.sum_const_zero] at hd
      simp only [hA, Pi.zero_apply, Finset.sum_const_zero] at he
      rw [ord_det_mul_diagGL_mulSingle_inv, ← hd, ord_polyUnit_X_sub_C_zpow,
        ord_adicOfIrreducible_X_sub_C_self] at he
      omega
    rw [← h]
    simp [hm, hB]
  rw [elementaryGaugeTransform_eq_diagGL_mul_mul_inv]
  refine ⟨cartanExponents_diagGL_mulSingle_mul_mul_inv_eq_zero i ?_ hA,
    cartanExponents_diagGL_mulSingle_mul_mul_inv_eq i ?_ ?_ hA hB⟩
  · rw [ord_rescale_polyUnit_X_sub_C_zpow, ord_X_sub_C_eq_zero_of_ne _ h
      (adicOfIrreducible_ne_infty _), mul_zero]
  · rw [ord_polyUnit_X_sub_C_zpow,
      ord_X_sub_C_eq_zero_of_ne _
      (Ne.symm h) (adicOfIrreducible_ne_infty _), mul_zero]
  · rw [ord_rescale_polyUnit_X_sub_C_zpow, ord_polyUnit_X_sub_C_zpow,
      ord_adicOfIrreducible_X_sub_C_self, ord_adicOfIrreducible_X_sub_C_self]

section List

variable {ι : Type*} (i : ι → Fin n) (q : Kˣ) (a : ι → K) (m : ι → ℤ)
  (l : List ι) (A : GL (Fin n) (RatFunc K))

/-- A finite composition preserves the Smith type at finite places outside all
the source and destination pairs. No frame condition at the moving points is needed. -/
theorem cartanExponents_elementaryGaugeTransforms_of_ne (P : Place K (RatFunc K))
    (hi : P ≠ infty K) (h : ∀ j ∈ l, P ≠ pt(a j) ∧ P ≠ pt(a j / q)) :
    (elementaryGaugeTransforms i q a m l A).cartanExponents P.integers =
      A.cartanExponents P.integers := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.forall_mem_cons.mp h
    rw [elementaryGaugeTransforms_cons,
      cartanExponents_elementaryGaugeTransform_of_ne _ _ _ _ _ P hj.1 hj.2 hi, ih hl]

/-- At a finite place it suffices to retain the transformations incident to it.
Repeated indices and chains in which a destination becomes a source are allowed. -/
theorem cartanExponents_elementaryGaugeTransforms_filter (P : Place K (RatFunc K))
    (hi : P ≠ infty K) (p : ι → Bool)
    (hp : ∀ j ∈ l, P = pt(a j) ∨ P = pt(a j / q) → p j = true) :
    (elementaryGaugeTransforms i q a m (l.filter p) A).cartanExponents P.integers =
      (elementaryGaugeTransforms i q a m l A).cartanExponents P.integers := by
  have he := (List.filter_append_perm p l).symm.trans List.perm_append_comm
  rw [elementaryGaugeTransforms_perm i q a m A he, elementaryGaugeTransforms_append]
  symm
  apply cartanExponents_elementaryGaugeTransforms_of_ne _ _ _ _ _ _ P hi
  intro j hj
  obtain ⟨hj, hn⟩ := List.mem_filter.mp hj
  exact not_or.mp fun h ↦ by simp [hp j hj h] at hn

/-- The divided-column test at a finite place is unchanged after any sequence
of modifications avoiding that place. This applies in particular to every prefix. -/
theorem cartanExponents_elementaryGaugeTransforms_mul_diagGL_inv_of_ne
    (P : Place K (RatFunc K)) (hi : P ≠ infty K)
    (h : ∀ j ∈ l, P ≠ pt(a j) ∧ P ≠ pt(a j / q)) (d : Fin n → (RatFunc K)ˣ) :
    (elementaryGaugeTransforms i q a m l A * (D d)⁻¹).cartanExponents P.integers =
      (A * (D d)⁻¹).cartanExponents P.integers := by
  rw [← elementaryGaugeTransforms_mul_diagGL_inv,
    cartanExponents_elementaryGaugeTransforms_of_ne _ _ _ _ _ _ P hi h]

/-- Suppose the remaining moves avoid both marked points. For the marked gauge `G`,
assume that `A G(X)⁻¹` at `a j` and `A` at `a j / q` are integral isomorphisms.
Then the composite has zero Smith type at `a j` and the original Smith type of `A`
at `a j` is transferred to `a j / q`. The remaining moves may meet one another. -/
theorem cartanExponents_elementaryGaugeTransforms_eq_zero_and_eq (j : ι) {rest : List ι}
    (hl : l.Perm (j :: rest))
    (hs : ∀ k ∈ rest, pt(a j) ≠ pt(a k) ∧ pt(a j) ≠ pt(a k / q))
    (ht : ∀ k ∈ rest, pt(a j / q) ≠ pt(a k) ∧ pt(a j / q) ≠ pt(a k / q))
    (hA : (A * (D (Pi.mulSingle (i j) (polyUnit
      (_root_.Polynomial.X - _root_.Polynomial.C (a j))
      (_root_.Polynomial.X_sub_C_ne_zero (a j)) ^ m j)))⁻¹).cartanExponents pt(a j).integers = 0)
    (hB : A.cartanExponents pt(a j / q).integers = 0) :
    (elementaryGaugeTransforms i q a m l A).cartanExponents pt(a j).integers = 0 ∧
      (elementaryGaugeTransforms i q a m l A).cartanExponents pt(a j / q).integers =
        A.cartanExponents pt(a j).integers := by
  have hsource := adicOfIrreducible_ne_infty (irreducible_X_sub_C (a j))
  have htarget := adicOfIrreducible_ne_infty (irreducible_X_sub_C (a j / q))
  rw [elementaryGaugeTransforms_perm i q a m A hl, elementaryGaugeTransforms_cons]
  have hmove := cartanExponents_adicOfIrreducible_elementaryGaugeTransform_eq_zero_and_eq
    (i j) q (a j) (m j) (elementaryGaugeTransforms i q a m rest A)
    ((cartanExponents_elementaryGaugeTransforms_mul_diagGL_inv_of_ne i q a m rest A _
      hsource hs _).trans hA)
    ((cartanExponents_elementaryGaugeTransforms_of_ne i q a m rest A _ htarget ht).trans hB)
  rwa [cartanExponents_elementaryGaugeTransforms_of_ne i q a m rest A _ hsource hs] at hmove

end List

end TauCeti.RatFunc
