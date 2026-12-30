/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
import TauCeti.Algebra.BigOperators.Finset.Pairs
import Mathlib.Tactic.Ring

/-!
# Unramified Asai Euler denominators

At a split place the denominator uses all products of the two Satake spectra.
At an inert place the Asai plus denominator at X has a linear factor for each
eigenvalue and a quadratic factor for each pair of distinct indices. The minus
denominator is obtained by replacing X by -X. In particular the two signs together
give the Rankin–Selberg denominator at X², reflecting the residue degree two.

These are identities before taking reciprocals, so they apply also at poles.
See Flicker, *Twisted tensors and Euler products*, for the Asai Euler product.
-/

public section

namespace TauCeti.Asai

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]

/-- Tensor product Euler denominator, giving either Asai sign at a split place. -/
def splitDenom (a : ι → R) (b : κ → R) (X : R) : R :=
  ∏ i, ∏ j, (1 - a i * b j * X)

/-- The split denominator as a product over both spectra. -/
theorem splitDenom_def (a : ι → R) (b : κ → R) (X : R) :
    splitDenom a b X = ∏ i, ∏ j, (1 - a i * b j * X) := (rfl)

/-- Exchanging the two places above a split place preserves the denominator. -/
theorem splitDenom_comm (a : ι → R) (b : κ → R) (X : R) :
    splitDenom a b X = splitDenom b a X := by
  rw [splitDenom_def, splitDenom_def, Finset.prod_comm]
  simp only [mul_comm (a _) (b _)]

/-- The split factor is independent of the enumerations at both places. -/
theorem splitDenom_comp_equiv {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (e : ι ≃ ι') (f : κ ≃ κ') (a : ι' → R) (b : κ' → R) (X : R) :
    splitDenom (a ∘ e) (b ∘ f) X = splitDenom a b X := by
  unfold splitDenom
  exact Fintype.prod_equiv e _ _ fun _ => Fintype.prod_equiv f _ _ fun _ => rfl

/-- Independent twists at a split place rescale the variable by their product. -/
theorem splitDenom_twist (a : ι → R) (b : κ → R) (X u v : R) :
    splitDenom (fun i => u * a i) (fun j => v * b j) X = splitDenom a b (u * v * X) := by
  unfold splitDenom
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring

variable [LinearOrder ι]

/-- Inert Asai plus denominator. The order selects each unordered pair once. -/
def inertDenom (a : ι → R) (X : R) : R :=
  (∏ i, (1 - a i * X)) *
    ∏ p : {p : ι × ι // p.1 < p.2}, (1 - a p.val.1 * a p.val.2 * X ^ 2)

/-- The inert denominator separates the linear factors from the increasing pairs. -/
theorem inertDenom_def (a : ι → R) (X : R) :
    inertDenom a X = (∏ i, (1 - a i * X)) *
      ∏ p : {p : ι × ι // p.1 < p.2}, (1 - a p.val.1 * a p.val.2 * X ^ 2) := (rfl)

private def mapPair [LinearOrder κ] (e : ι ≃ κ) (p : {p : ι × ι // p.1 < p.2}) :
    {p : κ × κ // p.1 < p.2} :=
  ⟨(min (e p.val.1) (e p.val.2), max (e p.val.1) (e p.val.2)),
    min_lt_max.mpr (e.injective.ne p.property.ne)⟩

omit [Fintype ι] [Fintype κ] in
private theorem mapPair_symm [LinearOrder κ] (e : ι ≃ κ) :
    Function.LeftInverse (mapPair e.symm) (mapPair e) := by
  rintro ⟨⟨i, j⟩, hij⟩
  change i < j at hij
  apply Subtype.ext
  rcases le_total (e i) (e j) with h | h <;> simp [mapPair, h, hij.le]

/-- Reindexing preserves the inert factor even for unrelated orders on the indices. -/
theorem inertDenom_comp_equiv [LinearOrder κ] (e : ι ≃ κ) (a : κ → R) (X : R) :
    inertDenom (a ∘ e) X = inertDenom a X := by
  unfold inertDenom
  refine congrArg₂ (· * ·) (Fintype.prod_equiv e _ _ fun _ => rfl) ?_
  refine Fintype.prod_equiv ⟨mapPair e, mapPair e.symm, mapPair_symm e, mapPair_symm e.symm⟩
    _ _ ?_
  rintro ⟨⟨i, j⟩, _⟩
  rcases le_total (e i) (e j) with h | h <;> simp [mapPair, h, mul_comm]

/-- An inert twist rescales the variable in both the linear and quadratic factors. -/
theorem inertDenom_twist (a : ι → R) (X c : R) :
    inertDenom (fun i => c * a i) X = inertDenom a (c * X) := by
  unfold inertDenom
  congr 1 <;> exact Finset.prod_congr rfl fun _ _ => by ring

/-- At an inert place the unramified twist taking the uniformizer to -1
interchanges the two Asai signs. -/
@[simp] theorem inertDenom_neg (a : ι → R) (X : R) :
    inertDenom (-a) X = inertDenom a (-X) := by
  change inertDenom (fun i => -a i) X = _
  simpa using inertDenom_twist a X (-1)

/-- Multiplying the two inert denominators gives the tensor product denominator
over the quadratic extension. Repeated eigenvalues retain their multiplicities. -/
theorem inertDenom_mul_neg (a : ι → R) (X : R) :
    inertDenom a X * inertDenom a (-X) = splitDenom a a (X ^ 2) := by
  have pairs := congrArg Additive.toMul (TauCeti.sum_symmetric_pairs
    (fun i j => Additive.ofMul (1 - a i * a j * X ^ 2))
    (fun i j => by rw [mul_comm (a i) (a j)]))
  simp only [toMul_sum, toMul_add, toMul_nsmul, toMul_ofMul] at pairs
  rw [splitDenom_def, pairs, inertDenom_def, inertDenom_def, mul_mul_mul_comm]
  simp only [neg_sq]
  rw [pow_two (∏ p : {p : ι × ι // p.1 < p.2}, (1 - a p.val.1 * a p.val.2 * X ^ 2))]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

end TauCeti.Asai
