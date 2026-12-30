/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.RingTheory.Valuation.Center

/-!
# Places of a function field grouped by their centres

Let `F` be a field over `k` and `B` a commutative ring with an algebra structure on `F`, for
instance the coordinate ring of an affine curve with function field `F`. A place `P` of `F ∣ k`
whose valuation ring contains the image of `B` has a centre on `B`, the prime ideal of the elements
that vanish at `P`; in the language of valuation subrings this is `ValuationSubring.IsCenteredAt`.
This file describes the centres of places and sorts the zeros of a function by their centres.

## Main results

* `TauCeti.Place.valuation_lt_one_of_ord_pos`: a function of positive order has valuation less than
  one.
* `TauCeti.Place.isCenteredAt_iff_of_isMaximal`: at a maximal ideal `p`, being centred at `p` means
  being finite on `B` and vanishing on `p`.
* `TauCeti.Place.exists_algHom_isCenteredAt_ker`: a place of degree one that is finite on `B` is
  centred at the kernel of an algebra map `B →ₐ[k] k`, that is, at a rational point.
* `TauCeti.Divisor.sum_finsum_isCenteredAt_add_finsum`: the zeros of `t ∈ B` in a function field
  `F` in which `t` is transcendental over `k`, counted with order and degree, number `[F : k(t)]`;
  those centred at the members of a finite family of distinct ideals containing `t`, and the
  remaining ones, add up to this number.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd edition, Theorem 1.4.11.
-/

public section

namespace TauCeti

/-- A function of positive order at a place has valuation less than one there. -/
theorem Place.valuation_lt_one_of_ord_pos {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) {f : F} (h : 0 < P.ord f) : P.valuation f < 1 :=
  (P.valuation_lt_one_iff_ord_pos fun h0 ↦ by simp [h0] at h).mpr h

/-- A place of degree one that is finite on a `k`-algebra `B` is centred at the kernel of an algebra
map `B →ₐ[k] k`: evaluation at the place. -/
theorem Place.exists_algHom_isCenteredAt_ker {k F B : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (hP : P.degree = 1) [CommRing B] [Algebra k B] [Algebra B F]
    [IsScalarTower k B F] (hB : ∀ b : B, algebraMap B F b ∈ P.integers) :
    ∃ χ : B →ₐ[k] k, P.integers.IsCenteredAt (RingHom.ker (χ : B →+* k)) := by
  let : Algebra B P.integers := P.integersAlgebra hB
  have : IsScalarTower B P.integers F := P.isScalarTower_integers hB
  have : IsScalarTower k B P.integers := .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    rw [P.coe_algebraMap_constants, P.coe_algebraMap_integersAlgebra hB,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨((P.residueFieldEquivOfDegreeEqOne hP).symm : P.ResidueField →ₐ[k] k).comp
    (P.eval.comp (IsScalarTower.toAlgHom k B P.integers)), hB, fun b ↦ ?_⟩
  rw [← P.coe_algebraMap_integersAlgebra hB, ValuationSubring.coe_mem_nonunits_iff,
    ← IsLocalRing.residue_eq_zero_iff]
  simp

/-- A place is centred at a maximal ideal `p` of `B` if and only if it is finite on `B` and vanishes
on `p`. -/
theorem Place.isCenteredAt_iff_of_isMaximal {k F B : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) [CommRing B] [Algebra B F] {p : Ideal B} [p.IsMaximal] :
    P.integers.IsCenteredAt p ↔ ∀ r : B, P.valuation (algebraMap B F r) ≤ 1 ∧
      (r ∈ p → P.valuation (algebraMap B F r) < 1) := by
  rw [P.integers_def]
  refine ⟨fun h r ↦ ⟨h.apply_algebraMap_le_one r, h.apply_algebraMap_lt_one_iff.mpr⟩, fun h ↦ ?_⟩
  have heq : p = P.valuation.centerIdeal B fun r ↦ (h r).1 :=
    (inferInstance : p.IsMaximal).eq_of_le (Valuation.isPrime_centerIdeal _).ne_top
      fun r hr ↦ (Valuation.mem_centerIdeal ..).mpr ((h r).2 hr)
  refine ⟨fun r ↦ (h r).1, fun r ↦ ?_⟩
  rw [ValuationSubring.mem_nonunits_iff,
    ← P.valuation.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one, heq,
    Valuation.mem_centerIdeal]

end TauCeti

namespace TauCeti.Divisor

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The zeros of a function sorted by their centres.** Let `t ∈ B` have transcendental image in
the function field `F ∣ k`, and let `p i`, for `i` in a finite set `s`, be distinct ideals of `B`
containing `t`. The zeros of `t` centred at one of the `p i`, together with the remaining zeros of
`t`, counted with order and degree, number `[F : k(t)]`. -/
theorem sum_finsum_isCenteredAt_add_finsum (hF : IsFunctionField k F) {B ι : Type*} [CommRing B]
    [Algebra B F] {t : B} (ht : Transcendental k (algebraMap B F t)) {s : Finset ι}
    {p : ι → Ideal B} (hinj : Set.InjOn p s) (hs : ∀ i ∈ s, t ∈ p i) :
    ∑ i ∈ s, ∑ᶠ (P : Place k F) (_ : P.integers.IsCenteredAt (p i)),
        P.ord (algebraMap B F t) * (P.degree : ℤ) +
      ∑ᶠ (P : Place k F)
        (_ : 0 < P.ord (algebraMap B F t) ∧ ∀ i ∈ s, ¬P.integers.IsCenteredAt (p i)),
        P.ord (algebraMap B F t) * (P.degree : ℤ) =
      Module.finrank (IntermediateField.adjoin k {algebraMap B F t}) F := by
  classical
  set z := algebraMap B F t
  have hz : z ≠ 0 := ht.ne_zero
  have hZ := Place.finite_setOf_ord_pos hF z
  -- a place centred at a member of the family is a zero of `z`
  have hpos {i : ι} (hi : i ∈ s) {P : Place k F} (hP : P.integers.IsCenteredAt (p i)) :
      0 < P.ord z := by
    rw [← P.valuation_lt_one_iff_ord_pos hz]
    rw [P.integers_def] at hP
    exact hP.apply_algebraMap_lt_one_iff.mpr (hs i hi)
  have hsum (C : Place k F → Prop) (hC : ∀ P, C P → 0 < P.ord z) :
      ∑ᶠ (P : Place k F) (_ : C P), P.ord z * (P.degree : ℤ) =
        ∑ P ∈ hZ.toFinset, if C P then P.ord z * (P.degree : ℤ) else 0 := by
    rw [← Finset.sum_filter]
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext P
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ ⟨⟨hC P h.1, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
  have hdeg := degree_zeros hF (Units.mk0 z hz) ht
  rw [Units.val_mk0] at hdeg
  have hdeg' : degree (zeros hF (Units.mk0 z hz)) =
      ∑ P ∈ hZ.toFinset, P.ord z * (P.degree : ℤ) := by
    rw [degree_eq_finsum]
    simp_rw [coeff_zeros, Units.val_mk0]
    rw [finsum_eq_sum_of_support_subset (s := hZ.toFinset) _ fun P hP ↦ ?_]
    · refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP
      rw [sup_eq_left.mpr hP.le]
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      refine lt_of_not_ge fun hneg : P.ord z ≤ 0 ↦ hP ?_
      simp only [sup_eq_right.mpr hneg, zero_mul]
  rw [← hdeg, hdeg', Finset.sum_congr rfl fun i hi ↦ hsum _ fun P ↦ hpos hi,
    hsum _ fun P h ↦ h.1, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP
  by_cases h : ∃ i ∈ s, P.integers.IsCenteredAt (p i)
  · -- the centre is unique, so exactly one term of the first sum contributes
    obtain ⟨i, hi, hPi⟩ := h
    rw [ite_eq_right fun h ↦ h.2 i hi hPi, add_zero, Finset.sum_eq_single_of_mem i hi fun j hj hne ↦
      ite_eq_right fun h ↦ hne (hinj hj hi (h.unique hPi)), ite_eq_left hPi]
  · push Not at h
    rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right (h i hi), zero_add, ite_eq_left ⟨hP, h⟩]

end TauCeti.Divisor
