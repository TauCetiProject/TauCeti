/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.ModelTheory.Interpretation.Semantics

/-!
# Fraction fields as interpreted structures

For an integral domain `R` and any fraction ring `K` of `R` (with compatible
`FirstOrder.Language.ring` structures), this file constructs the canonical parameter-free
interpretation `TauCeti.ModelTheory.Interpretation.fractionRing R K` of `K` in `R`:

* representative pairs are `(a, b) ∈ R²` with `b ≠ 0`;
* equivalence is cross-multiplication `a * d = c * b`;
* addition, multiplication, negation, `0`, and `1` are defined by the standard fraction formulas
  `(a * d + b * c, b * d)`, `(a * c, b * d)`, `(-a, b)`, `(0, 1)`, and `(1, 1)`.

The quotient carries a commutative ring structure `fractionRingQuotientCommRing R K`, compatible
with `(fractionRing R K).quotientStructure` (`fractionRingQuotientCompatibleRing R K`), and a
canonical ring isomorphism `fractionRingQuotientRingEquiv R K` to `K` sending `⟦(a, b)⟧` to
`a / b` (and `⟦(r, 1)⟧` to `algebraMap R K r`). Applying the semantic translation yields
parameter-free ring-formula and sentence transfer from `K` to `R`.

## Main definitions

* `TauCeti.ModelTheory.Interpretation.fractionRing`: the parameter-free interpretation of `K` in
  `R` on pairs with nonzero denominator.
* `TauCeti.ModelTheory.Interpretation.fractionRingQuotientCommRing`,
  `fractionRingQuotientCompatibleRing`, `fractionRingQuotientRingEquiv`: the commutative ring
  structure on the quotient, its compatibility with the interpreted ring-language structure, and
  its ring isomorphism with `K`.

## Main results

* `TauCeti.ModelTheory.Interpretation.setoid_r_fractionRing_iff`: cross-multiplication
  characterization of equivalence on representatives.
* `TauCeti.ModelTheory.Interpretation.fractionRing_mk_add`, `fractionRing_mk_mul`,
  `fractionRing_mk_neg`, `fractionRing_zero_eq_mk`, `fractionRing_one_eq_mk`,
  `fractionRing_intCast_eq_mk`: explicit quotient arithmetic on representatives.
* `TauCeti.ModelTheory.Interpretation.exists_ring_formula_fractionRing` and
  `exists_ring_sentence_fractionRing`: parameter-free translation of ring formulas and sentences
  from `K` to `R`.

## References

* W. Hodges, *Model Theory*, Cambridge University Press, 1993, §5.3 (interpretations and
  composition).
-/

public section

universe w₁ w₂

open FirstOrder FirstOrder.Language FirstOrder.Ring Set

namespace TauCeti.ModelTheory.Interpretation

section RingFormulaHelper

/-- Helper turning a parameter-free ring formula into definability over the empty parameter list. -/
private theorem definable_nil_of_ring_formula (R : Type w₁) [CommRing R] [CompatibleRing R]
    {α : Type*} (φ : Language.ring.Formula α) (S : Set (α → R))
    (h : ∀ w, w ∈ S ↔ φ.Realize w) :
    {a : R | a ∈ ([] : List R)}.Definable Language.ring S :=
  (empty_definable_iff.2 ⟨φ, Set.ext h⟩).mono (empty_subset _)

end RingFormulaHelper

section FractionRing

variable (R : Type w₁) (K : Type w₂) [CommRing R] [IsDomain R] [CommRing K]
  [Algebra R K] [IsFractionRing R K]

/-- Cross-multiplication characterization of equality of fractions in `K`. -/
private theorem mk'_eq_iff_cross_mul {a c b d : R} (hb : b ≠ 0) (hd : d ≠ 0) :
    IsLocalization.mk' K a ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩ =
      IsLocalization.mk' K c ⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩ ↔ a * d = c * b := by
  rw [IsLocalization.mk'_eq_iff_eq', (IsFractionRing.injective R K).eq_iff]

variable [CompatibleRing R]

/-- Definability of the `add` graph in the fraction-ring interpretation. -/
private theorem definable_fractionRing_add :
    {a : R | a ∈ ([] : List R)}.Definable Language.ring
      {w : (Fin 2 ⊕ Unit) × Fin 2 → R |
        ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ {v : Fin 2 → R | v 1 ≠ 0})
          (hy : (fun j => w (.inr (), j)) ∈ {v : Fin 2 → R | v 1 ≠ 0}),
          IsLocalization.mk' K (w (.inl 0, 0))
              ⟨w (.inl 0, 1), mem_nonZeroDivisors_of_ne_zero (h 0)⟩ +
            IsLocalization.mk' K (w (.inl 1, 0))
              ⟨w (.inl 1, 1), mem_nonZeroDivisors_of_ne_zero (h 1)⟩ =
            IsLocalization.mk' K (w (.inr (), 0))
              ⟨w (.inr (), 1), mem_nonZeroDivisors_of_ne_zero hy⟩} := by
  let v (p : (Fin 2 ⊕ Unit) × Fin 2) : Language.ring.Term ((Fin 2 ⊕ Unit) × Fin 2) := Term.var p
  let φ : Language.ring.Formula ((Fin 2 ⊕ Unit) × Fin 2) :=
    ((v (.inl 0, 1)).equal 0).not ⊓ ((v (.inl 1, 1)).equal 0).not ⊓
      ((v (.inr (), 1)).equal 0).not ⊓
      (((v (.inl 0, 0) * v (.inl 1, 1) + v (.inl 0, 1) * v (.inl 1, 0)) * v (.inr (), 1)).equal
        (v (.inr (), 0) * (v (.inl 0, 1) * v (.inl 1, 1))))
  refine definable_nil_of_ring_formula R φ _ fun w => ?_
  simp only [φ, v, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl,
    Term.realize_var, realize_add, realize_mul, realize_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨h, hy, heq⟩
    have hmul : w (.inl 0, 1) * w (.inl 1, 1) ≠ 0 := mul_ne_zero (h 0) (h 1)
    rw [← IsLocalization.mk'_add] at heq
    have hcross := (mk'_eq_iff_cross_mul R K hmul hy).1 heq
    exact ⟨⟨⟨h 0, h 1⟩, hy⟩, by simpa only [mul_comm (w (.inl 1, 0)) (w (.inl 0, 1))] using hcross⟩
  · rintro ⟨⟨⟨h₀, h₁⟩, hy⟩, hcross⟩
    refine ⟨Fin.forall_fin_two.2 ⟨h₀, h₁⟩, hy, ?_⟩
    rw [← IsLocalization.mk'_add]
    refine (mk'_eq_iff_cross_mul R K (mul_ne_zero h₀ h₁) hy).2 ?_
    simpa only [mul_comm (w (.inl 1, 0)) (w (.inl 0, 1))] using hcross

/-- Definability of the `mul` graph in the fraction-ring interpretation. -/
private theorem definable_fractionRing_mul :
    {a : R | a ∈ ([] : List R)}.Definable Language.ring
      {w : (Fin 2 ⊕ Unit) × Fin 2 → R |
        ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ {v : Fin 2 → R | v 1 ≠ 0})
          (hy : (fun j => w (.inr (), j)) ∈ {v : Fin 2 → R | v 1 ≠ 0}),
          IsLocalization.mk' K (w (.inl 0, 0))
              ⟨w (.inl 0, 1), mem_nonZeroDivisors_of_ne_zero (h 0)⟩ *
            IsLocalization.mk' K (w (.inl 1, 0))
              ⟨w (.inl 1, 1), mem_nonZeroDivisors_of_ne_zero (h 1)⟩ =
            IsLocalization.mk' K (w (.inr (), 0))
              ⟨w (.inr (), 1), mem_nonZeroDivisors_of_ne_zero hy⟩} := by
  let v (p : (Fin 2 ⊕ Unit) × Fin 2) : Language.ring.Term ((Fin 2 ⊕ Unit) × Fin 2) := Term.var p
  let φ : Language.ring.Formula ((Fin 2 ⊕ Unit) × Fin 2) :=
    ((v (.inl 0, 1)).equal 0).not ⊓ ((v (.inl 1, 1)).equal 0).not ⊓
      ((v (.inr (), 1)).equal 0).not ⊓
      (((v (.inl 0, 0) * v (.inl 1, 0)) * v (.inr (), 1)).equal
        (v (.inr (), 0) * (v (.inl 0, 1) * v (.inl 1, 1))))
  refine definable_nil_of_ring_formula R φ _ fun w => ?_
  simp only [φ, v, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl,
    Term.realize_var, realize_mul, realize_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨h, hy, heq⟩
    rw [← IsLocalization.mk'_mul] at heq
    exact ⟨⟨⟨h 0, h 1⟩, hy⟩, (mk'_eq_iff_cross_mul R K (mul_ne_zero (h 0) (h 1)) hy).1 heq⟩
  · rintro ⟨⟨⟨h₀, h₁⟩, hy⟩, hcross⟩
    refine ⟨Fin.forall_fin_two.2 ⟨h₀, h₁⟩, hy, ?_⟩
    rw [← IsLocalization.mk'_mul]
    exact (mk'_eq_iff_cross_mul R K (mul_ne_zero h₀ h₁) hy).2 hcross

/-- Definability of the `neg` graph in the fraction-ring interpretation. -/
private theorem definable_fractionRing_neg :
    {a : R | a ∈ ([] : List R)}.Definable Language.ring
      {w : (Fin 1 ⊕ Unit) × Fin 2 → R |
        ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ {v : Fin 2 → R | v 1 ≠ 0})
          (hy : (fun j => w (.inr (), j)) ∈ {v : Fin 2 → R | v 1 ≠ 0}),
          -IsLocalization.mk' K (w (.inl 0, 0))
              ⟨w (.inl 0, 1), mem_nonZeroDivisors_of_ne_zero (h 0)⟩ =
            IsLocalization.mk' K (w (.inr (), 0))
              ⟨w (.inr (), 1), mem_nonZeroDivisors_of_ne_zero hy⟩} := by
  let v (p : (Fin 1 ⊕ Unit) × Fin 2) : Language.ring.Term ((Fin 1 ⊕ Unit) × Fin 2) := Term.var p
  let φ : Language.ring.Formula ((Fin 1 ⊕ Unit) × Fin 2) :=
    ((v (.inl 0, 1)).equal 0).not ⊓ ((v (.inr (), 1)).equal 0).not ⊓
      ((-(v (.inl 0, 0)) * v (.inr (), 1)).equal (v (.inr (), 0) * v (.inl 0, 1)))
  refine definable_nil_of_ring_formula R φ _ fun w => ?_
  simp only [φ, v, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl,
    Term.realize_var, realize_mul, realize_neg, realize_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨h, hy, heq⟩
    rw [← IsLocalization.mk'_neg] at heq
    exact ⟨⟨h 0, hy⟩, (mk'_eq_iff_cross_mul R K (h 0) hy).1 heq⟩
  · rintro ⟨⟨h₀, hy⟩, hcross⟩
    refine ⟨Fin.forall_fin_one.2 h₀, hy, ?_⟩
    rw [← IsLocalization.mk'_neg]
    exact (mk'_eq_iff_cross_mul R K h₀ hy).2 hcross

/-- Definability of the `0` constant graph in the fraction-ring interpretation. -/
private theorem definable_fractionRing_zero :
    {a : R | a ∈ ([] : List R)}.Definable Language.ring
      {w : (Fin 0 ⊕ Unit) × Fin 2 → R |
        ∃ (_ : ∀ i : Fin 0, (fun j => w (.inl i, j)) ∈ {v : Fin 2 → R | v 1 ≠ 0})
          (hy : (fun j => w (.inr (), j)) ∈ {v : Fin 2 → R | v 1 ≠ 0}),
          (0 : K) = IsLocalization.mk' K (w (.inr (), 0))
            ⟨w (.inr (), 1), mem_nonZeroDivisors_of_ne_zero hy⟩} := by
  let v (p : (Fin 0 ⊕ Unit) × Fin 2) : Language.ring.Term ((Fin 0 ⊕ Unit) × Fin 2) := Term.var p
  let φ : Language.ring.Formula ((Fin 0 ⊕ Unit) × Fin 2) :=
    ((v (.inr (), 1)).equal 0).not ⊓ (v (.inr (), 0)).equal 0
  refine definable_nil_of_ring_formula R φ _ fun w => ?_
  simp only [φ, v, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl,
    Term.realize_var, realize_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨_, hy, heq⟩
    rw [← IsLocalization.mk'_zero (S := K) (1 : nonZeroDivisors R)] at heq
    have hcross := (mk'_eq_iff_cross_mul R K one_ne_zero hy).1 heq
    exact ⟨hy, by simpa using hcross.symm⟩
  · rintro ⟨hy, hzero⟩
    refine ⟨fun i => i.elim0, hy, ?_⟩
    rw [hzero, IsLocalization.mk'_zero]

/-- Definability of the `1` constant graph in the fraction-ring interpretation. -/
private theorem definable_fractionRing_one :
    {a : R | a ∈ ([] : List R)}.Definable Language.ring
      {w : (Fin 0 ⊕ Unit) × Fin 2 → R |
        ∃ (_ : ∀ i : Fin 0, (fun j => w (.inl i, j)) ∈ {v : Fin 2 → R | v 1 ≠ 0})
          (hy : (fun j => w (.inr (), j)) ∈ {v : Fin 2 → R | v 1 ≠ 0}),
          (1 : K) = IsLocalization.mk' K (w (.inr (), 0))
            ⟨w (.inr (), 1), mem_nonZeroDivisors_of_ne_zero hy⟩} := by
  let v (p : (Fin 0 ⊕ Unit) × Fin 2) : Language.ring.Term ((Fin 0 ⊕ Unit) × Fin 2) := Term.var p
  let φ : Language.ring.Formula ((Fin 0 ⊕ Unit) × Fin 2) :=
    ((v (.inr (), 1)).equal 0).not ⊓ (v (.inr (), 0)).equal (v (.inr (), 1))
  have hone : (1 : K) =
      IsLocalization.mk' K (1 : R) ⟨1, mem_nonZeroDivisors_of_ne_zero one_ne_zero⟩ := by
    simp
  refine definable_nil_of_ring_formula R φ _ fun w => ?_
  simp only [φ, v, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl,
    Term.realize_var, realize_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨_, hy, heq⟩
    rw [hone] at heq
    have hcross := (mk'_eq_iff_cross_mul R K one_ne_zero hy).1 heq
    exact ⟨hy, by simpa [eq_comm] using hcross⟩
  · rintro ⟨hy, heq⟩
    refine ⟨fun i => i.elim0, hy, ?_⟩
    rw [hone]
    exact (mk'_eq_iff_cross_mul R K one_ne_zero hy).2 (by simpa [eq_comm] using heq)

variable [CompatibleRing K]

/-- The canonical parameter-free interpretation of a fraction ring `K` in an integral domain `R`
in the first-order language of rings. Representatives are pairs `(a, b) ∈ R²` with `b ≠ 0`, and
equivalence is cross-multiplication `a * d = c * b`. -/
noncomputable def fractionRing : Interpretation Language.ring Language.ring R K 2 where
  params := []
  domain := {w : Fin 2 → R | w 1 ≠ 0}
  toFun x := IsLocalization.mk' K (x.val 0) ⟨x.val 1, mem_nonZeroDivisors_of_ne_zero x.property⟩
  surjective k := by
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) k
    exact ⟨⟨![a, b.val], nonZeroDivisors.ne_zero b.property⟩, by simpa using h⟩
  definable_domain :=
    definable_nil_of_ring_formula R (((Term.var 1).equal 0).not) _ fun w => by
      simp [Formula.Realize, Term.equal]
  definable_kernel := by
    let v (p : Fin 2 ⊕ Fin 2) : Language.ring.Term (Fin 2 ⊕ Fin 2) := Term.var p
    let φ : Language.ring.Formula (Fin 2 ⊕ Fin 2) :=
      ((v (Sum.inl 1)).equal 0).not ⊓ ((v (Sum.inr 1)).equal 0).not ⊓
        ((v (Sum.inl 0) * v (Sum.inr 1)).equal (v (Sum.inr 0) * v (Sum.inl 1)))
    refine definable_nil_of_ring_formula R φ _ fun w => ?_
    simp only [φ, v, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl,
      Term.realize_var, realize_mul, realize_zero, Function.comp_apply, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hy, heq⟩
      exact ⟨⟨hx, hy⟩, (mk'_eq_iff_cross_mul R K hx hy).1 heq⟩
    · rintro ⟨⟨hx, hy⟩, hcross⟩
      exact ⟨hx, hy, (mk'_eq_iff_cross_mul R K hx hy).2 hcross⟩
  definable_rel r := r.elim
  definable_fun f := by
    cases f with
    | add =>
      simpa only [CompatibleRing.funMap_add, mem_ofPred_eq] using definable_fractionRing_add R K
    | mul =>
      simpa only [CompatibleRing.funMap_mul, mem_ofPred_eq] using definable_fractionRing_mul R K
    | neg =>
      simpa only [CompatibleRing.funMap_neg, mem_ofPred_eq] using definable_fractionRing_neg R K
    | zero =>
      simpa only [CompatibleRing.funMap_zero, mem_ofPred_eq] using definable_fractionRing_zero R K
    | one =>
      simpa only [CompatibleRing.funMap_one, mem_ofPred_eq] using definable_fractionRing_one R K

@[simp]
theorem params_fractionRing : (fractionRing R K).params = [] := (rfl)

@[simp]
theorem mem_domain_fractionRing {w : Fin 2 → R} :
    w ∈ (fractionRing R K).domain ↔ w 1 ≠ 0 := Iff.rfl

theorem toFun_fractionRing (x : (fractionRing R K).domain) :
    (fractionRing R K).toFun x =
      IsLocalization.mk' K (x.val 0)
        ⟨x.val 1, mem_nonZeroDivisors_of_ne_zero ((mem_domain_fractionRing R K).1 x.property)⟩ :=
  (rfl)

/-- Two legal pairs `(a, b)` and `(c, d)` represent the same element of `K` exactly when
`a * d = c * b`. -/
theorem setoid_r_fractionRing_iff {x y : (fractionRing R K).domain} :
    (fractionRing R K).setoid.r x y ↔ x.val 0 * y.val 1 = y.val 0 * x.val 1 := by
  rw [setoid_r_iff, toFun_fractionRing, toFun_fractionRing,
    mk'_eq_iff_cross_mul R K ((mem_domain_fractionRing R K).1 x.property)
      ((mem_domain_fractionRing R K).1 y.property)]

/-- The embedded element `r ∈ R` is represented by `(r, 1)`. -/
theorem toFun_fractionRing_one (r : R) :
    (fractionRing R K).toFun ⟨![r, 1], (mem_domain_fractionRing R K).2 one_ne_zero⟩ =
      algebraMap R K r := by
  rw [toFun_fractionRing]
  exact IsLocalization.mk'_one K r

/-- The bijection `equiv` sends the class of `(r, 1)` to `algebraMap R K r`. -/
theorem equiv_mk_fractionRing_one (r : R) :
    (fractionRing R K).equiv
      (Quotient.mk _ ⟨![r, 1], (mem_domain_fractionRing R K).2 one_ne_zero⟩) =
      algebraMap R K r := by
  rw [equiv_mk, toFun_fractionRing_one]

/-- When `K` is a field, `(a, b)` represents `algebraMap R K a / algebraMap R K b`. -/
theorem toFun_fractionRing_eq_div {F : Type w₂} [Field F] [Algebra R F] [IsFractionRing R F]
    [CompatibleRing F] (x : (fractionRing R F).domain) :
    (fractionRing R F).toFun x = algebraMap R F (x.val 0) / algebraMap R F (x.val 1) := by
  rw [toFun_fractionRing, IsFractionRing.mk'_eq_div]

/-- When `K` is a field, the class of `(a, b)` maps to `algebraMap R K a / algebraMap R K b`. -/
theorem equiv_mk_fractionRing_eq_div {F : Type w₂} [Field F] [Algebra R F] [IsFractionRing R F]
    [CompatibleRing F] (a b : R) (hb : b ≠ 0) :
    (fractionRing R F).equiv
      (Quotient.mk _ ⟨![a, b], (mem_domain_fractionRing R F).2 hb⟩) =
      algebraMap R F a / algebraMap R F b := by
  rw [equiv_mk, toFun_fractionRing_eq_div]
  rfl

/-- When `R` is already a field, `(a, b)` represents `a * b⁻¹` in `R`. -/
theorem toFun_fractionRing_self {F : Type w₁} [Field F] [CompatibleRing F]
    (x : (fractionRing F F).domain) :
    (fractionRing F F).toFun x = x.val 0 * (x.val 1)⁻¹ := by
  simp [toFun_fractionRing_eq_div, div_eq_mul_inv]

/-! ### Quotient ring structure and isomorphism with `K` -/

/-- The commutative ring structure on the fraction-interpretation quotient, transported from `K`
along `(fractionRing R K).equiv`. -/
@[instance_reducible]
noncomputable def fractionRingQuotientCommRing :
    CommRing (Quotient (fractionRing R K).setoid) :=
  (fractionRing R K).equiv.commRing

/-- The canonical ring isomorphism between the fraction-interpretation quotient and `K`, sending
`⟦(a, b)⟧` to `a / b`. -/
noncomputable def fractionRingQuotientRingEquiv :
    letI := fractionRingQuotientCommRing R K
    Quotient (fractionRing R K).setoid ≃+* K :=
  letI := fractionRingQuotientCommRing R K
  (fractionRing R K).equiv.ringEquiv

/-- The quotient ring-language structure `(fractionRing R K).quotientStructure` is compatible with
the transported commutative ring structure `fractionRingQuotientCommRing R K`. -/
@[instance_reducible]
noncomputable def fractionRingQuotientCompatibleRing :
    letI := fractionRingQuotientCommRing R K
    CompatibleRing (Quotient (fractionRing R K).setoid) :=
  letI : CommRing (Quotient (fractionRing R K).setoid) := fractionRingQuotientCommRing R K
  letI : Language.ring.Structure (Quotient (fractionRing R K).setoid) :=
    (fractionRing R K).quotientStructure
  have hfun {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → _) :
      (fractionRing R K).equiv (Structure.funMap f x) =
        Structure.funMap f ((fractionRing R K).equiv ∘ x) := by
    have heq (q) : (fractionRing R K).quotientEquiv q = (fractionRing R K).equiv q :=
      congrArg (fun e : Quotient (fractionRing R K).setoid ≃ K => e q)
        (fractionRing R K).toEquiv_quotientEquiv
    have h := (fractionRing R K).quotientEquiv.map_fun f x
    simpa only [heq, Function.comp_def] using h
  { toStructure := (fractionRing R K).quotientStructure
    funMap_add := fun x => (fractionRing R K).equiv.injective <| by
      simpa [Equiv.add_def] using hfun addFunc x
    funMap_mul := fun x => (fractionRing R K).equiv.injective <| by
      simpa [Equiv.mul_def] using hfun mulFunc x
    funMap_neg := fun x => (fractionRing R K).equiv.injective <| by
      simpa [Equiv.neg_def] using hfun negFunc x
    funMap_zero := fun x => (fractionRing R K).equiv.injective <| by
      simpa [Equiv.zero_def] using hfun (zeroFunc : Language.ring.Constants) x
    funMap_one := fun x => (fractionRing R K).equiv.injective <| by
      simpa [Equiv.one_def] using hfun (oneFunc : Language.ring.Constants) x }

/-- The ring isomorphism `fractionRingQuotientRingEquiv` sends `⟦(a, b)⟧` to
`IsLocalization.mk' K a ⟨b, _⟩`. -/
theorem fractionRingQuotientRingEquiv_mk (a b : R) (hb : b ≠ 0) :
    letI := fractionRingQuotientCommRing R K
    fractionRingQuotientRingEquiv R K
      (Quotient.mk _ ⟨![a, b], (mem_domain_fractionRing R K).2 hb⟩) =
      IsLocalization.mk' K a ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := fractionRingQuotientCommRing R K
  unfold fractionRingQuotientRingEquiv
  rw [Equiv.ringEquiv_apply, equiv_mk, toFun_fractionRing]
  rfl

/-- When `K` is a field, `fractionRingQuotientRingEquiv` sends `⟦(a, b)⟧` to
`algebraMap R K a / algebraMap R K b`. -/
theorem fractionRingQuotientRingEquiv_mk_eq_div {F : Type w₂} [Field F] [Algebra R F]
    [IsFractionRing R F] [CompatibleRing F] (a b : R) (hb : b ≠ 0) :
    letI := fractionRingQuotientCommRing R F
    fractionRingQuotientRingEquiv R F
      (Quotient.mk _ ⟨![a, b], (mem_domain_fractionRing R F).2 hb⟩) =
      algebraMap R F a / algebraMap R F b := by
  let : CommRing (Quotient (fractionRing R F).setoid) := fractionRingQuotientCommRing R F
  rw [fractionRingQuotientRingEquiv_mk R F a b hb, IsFractionRing.mk'_eq_div]

/-- The ring isomorphism `fractionRingQuotientRingEquiv` sends `⟦(r, 1)⟧` to
`algebraMap R K r`. -/
theorem fractionRingQuotientRingEquiv_mk_one (r : R) :
    letI := fractionRingQuotientCommRing R K
    fractionRingQuotientRingEquiv R K
      (Quotient.mk _ ⟨![r, 1], (mem_domain_fractionRing R K).2 one_ne_zero⟩) =
      algebraMap R K r := by
  let : CommRing (Quotient (fractionRing R K).setoid) := fractionRingQuotientCommRing R K
  rw [fractionRingQuotientRingEquiv_mk R K r 1 one_ne_zero]
  exact IsLocalization.mk'_one K r

/-- Addition in the fraction-interpretation quotient:
`⟦(a, b)⟧ + ⟦(c, d)⟧ = ⟦(a * d + b * c, b * d)⟧`. -/
theorem fractionRing_mk_add (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    letI := fractionRingQuotientCommRing R K
    Quotient.mk (fractionRing R K).setoid ⟨![a, b], (mem_domain_fractionRing R K).2 hb⟩ +
      Quotient.mk (fractionRing R K).setoid ⟨![c, d], (mem_domain_fractionRing R K).2 hd⟩ =
      Quotient.mk (fractionRing R K).setoid
        ⟨![a * d + b * c, b * d], (mem_domain_fractionRing R K).2 (mul_ne_zero hb hd)⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := fractionRingQuotientCommRing R K
  apply (fractionRingQuotientRingEquiv R K).injective
  rw [map_add, fractionRingQuotientRingEquiv_mk R K a b hb,
    fractionRingQuotientRingEquiv_mk R K c d hd,
    fractionRingQuotientRingEquiv_mk R K (a * d + b * c) (b * d) (mul_ne_zero hb hd),
    ← IsLocalization.mk'_add]
  exact congrArg (fun x => IsLocalization.mk' K x _) (by ring)

/-- Multiplication in the fraction-interpretation quotient:
`⟦(a, b)⟧ * ⟦(c, d)⟧ = ⟦(a * c, b * d)⟧`. -/
theorem fractionRing_mk_mul (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    letI := fractionRingQuotientCommRing R K
    Quotient.mk (fractionRing R K).setoid ⟨![a, b], (mem_domain_fractionRing R K).2 hb⟩ *
      Quotient.mk (fractionRing R K).setoid ⟨![c, d], (mem_domain_fractionRing R K).2 hd⟩ =
      Quotient.mk (fractionRing R K).setoid
        ⟨![a * c, b * d], (mem_domain_fractionRing R K).2 (mul_ne_zero hb hd)⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := fractionRingQuotientCommRing R K
  apply (fractionRingQuotientRingEquiv R K).injective
  rw [map_mul, fractionRingQuotientRingEquiv_mk R K a b hb,
    fractionRingQuotientRingEquiv_mk R K c d hd,
    fractionRingQuotientRingEquiv_mk R K (a * c) (b * d) (mul_ne_zero hb hd),
    ← IsLocalization.mk'_mul]
  rfl

/-- Negation in the fraction-interpretation quotient: `-⟦(a, b)⟧ = ⟦(-a, b)⟧`. -/
theorem fractionRing_mk_neg (a b : R) (hb : b ≠ 0) :
    letI := fractionRingQuotientCommRing R K;
    -(Quotient.mk (fractionRing R K).setoid ⟨![a, b], (mem_domain_fractionRing R K).2 hb⟩) =
      Quotient.mk (fractionRing R K).setoid ⟨![-a, b], (mem_domain_fractionRing R K).2 hb⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := fractionRingQuotientCommRing R K
  apply (fractionRingQuotientRingEquiv R K).injective
  rw [map_neg, fractionRingQuotientRingEquiv_mk R K a b hb,
    fractionRingQuotientRingEquiv_mk R K (-a) b hb, ← IsLocalization.mk'_neg]

/-- Zero in the fraction-interpretation quotient is `⟦(0, 1)⟧`. -/
theorem fractionRing_zero_eq_mk :
    letI := fractionRingQuotientCommRing R K
    (0 : Quotient (fractionRing R K).setoid) =
      Quotient.mk (fractionRing R K).setoid
        ⟨![0, 1], (mem_domain_fractionRing R K).2 one_ne_zero⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := fractionRingQuotientCommRing R K
  apply (fractionRingQuotientRingEquiv R K).injective
  rw [map_zero, fractionRingQuotientRingEquiv_mk R K 0 1 one_ne_zero, IsLocalization.mk'_zero]

/-- One in the fraction-interpretation quotient is `⟦(1, 1)⟧`. -/
theorem fractionRing_one_eq_mk :
    letI := fractionRingQuotientCommRing R K
    (1 : Quotient (fractionRing R K).setoid) =
      Quotient.mk (fractionRing R K).setoid
        ⟨![1, 1], (mem_domain_fractionRing R K).2 one_ne_zero⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := fractionRingQuotientCommRing R K
  apply (fractionRingQuotientRingEquiv R K).injective
  rw [map_one, fractionRingQuotientRingEquiv_mk_one, map_one]

/-- Integer constants in the fraction-interpretation quotient are represented by `(n, 1)`. -/
theorem fractionRing_intCast_eq_mk (n : ℤ) :
    letI := fractionRingQuotientCommRing R K
    (n : Quotient (fractionRing R K).setoid) =
      Quotient.mk (fractionRing R K).setoid
        ⟨![(n : R), 1], (mem_domain_fractionRing R K).2 one_ne_zero⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := fractionRingQuotientCommRing R K
  apply (fractionRingQuotientRingEquiv R K).injective
  rw [map_intCast, fractionRingQuotientRingEquiv_mk_one, map_intCast]

/-! ### Translation of ring formulas and sentences -/

/-- Every ring formula translates to a parameter-free ring formula over `R` on representative
pairs with the same truth value in `K`. -/
theorem exists_ring_formula_fractionRing {α : Type*} (φ : Language.ring.Formula α) :
    ∃ ψ : Language.ring.Formula (α × Fin 2),
      ∀ v : α → (fractionRing R K).domain,
        ψ.Realize ((fractionRing R K).repTuple v) ↔
          φ.Realize (fun a => (fractionRing R K).toFun (v a)) :=
  (fractionRing R K).exists_formula_of_params_nil (params_fractionRing R K) φ

/-- Every ring sentence translates to a parameter-free ring sentence over `R` with the same truth
value as in `K`. -/
theorem exists_ring_sentence_fractionRing (φ : Language.ring.Sentence) :
    ∃ ψ : Language.ring.Sentence, ψ.Realize R ↔ φ.Realize K :=
  (fractionRing R K).exists_sentence_of_params_nil (params_fractionRing R K) φ

end FractionRing

end TauCeti.ModelTheory.Interpretation
