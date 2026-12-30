/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.ModelTheory.Interpretation.Ring
public import TauCeti.ModelTheory.Interpretation.Semantics
import TauCeti.RingTheory.Localization.Defs

/-!
# Fraction fields as interpreted structures

For an integral domain `R` and any fraction ring `K` of `R` (with compatible
`FirstOrder.Language.ring` structures), this file constructs the canonical parameter-free
interpretation `TauCeti.ModelTheory.Interpretation.fractionRing R K` of `K` in `R`:

* representative pairs are `(a, b) ∈ R²` with `b ≠ 0`;
* equivalence is cross-multiplication `a * d = c * b`;
* addition, multiplication, negation, `0`, and `1` are defined by the standard fraction formulas
  `(a * d + b * c, b * d)`, `(a * c, b * d)`, `(-a, b)`, `(0, 1)`, and `(1, 1)`.

Using the general ring transport of `TauCeti.ModelTheory.Interpretation.Ring`, the quotient carries
a commutative ring structure `(fractionRing R K).quotientCommRing`, compatible with
`(fractionRing R K).quotientStructure` via `(fractionRing R K).quotientCompatibleRing`, and a
canonical ring isomorphism `(fractionRing R K).quotientRingEquiv` to `K` sending `⟦(a, b)⟧` to
`a / b` (and `⟦(r, 1)⟧` to `algebraMap R K r`). Applying the semantic translation yields
parameter-free ring-formula and sentence transfer from `K` to `R`.

## Main definitions

* `TauCeti.ModelTheory.Interpretation.fractionRing`: the parameter-free interpretation of `K` in
  `R` on pairs with nonzero denominator.

## Main results

* `TauCeti.ModelTheory.Interpretation.setoid_r_fractionRing_iff`: cross-multiplication
  characterization of equivalence on representatives.
* `TauCeti.ModelTheory.Interpretation.quotientRingEquiv_fractionRing_mk`,
  `quotientRingEquiv_fractionRing_mk_eq_div`, `quotientRingEquiv_fractionRing_mk_one`: action of
  the transported ring isomorphism on representative pairs.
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

open FirstOrder FirstOrder.Language FirstOrder.Ring Set TauCeti.IsLocalization

namespace TauCeti.ModelTheory.Interpretation

section FractionRing

variable (R : Type w₁) (K : Type w₂) [CommRing R] [IsDomain R] [CommRing K]
  [Algebra R K] [IsFractionRing R K] [CompatibleRing R]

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
      Term.equal ((v (.inl 0, 0) * v (.inl 1, 1) + v (.inl 0, 1) * v (.inl 1, 0)) * v (.inr (), 1))
        (v (.inr (), 0) * (v (.inl 0, 1) * v (.inl 1, 1)))
  refine (empty_definable_iff.2 ⟨φ, Set.ext fun w => ?_⟩).mono (empty_subset _)
  simp only [φ, v, mem_ofPred_eq, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, realize_add, realize_mul, realize_zero]
  constructor
  · rintro ⟨h, hy, heq⟩
    rw [← IsLocalization.mk'_add] at heq
    have hcross := (mk'_eq_iff_cross_mul K fun _ => isRegular_iff_mem_nonZeroDivisors.2).1 heq
    exact ⟨⟨⟨h 0, h 1⟩, hy⟩, by
      simpa only [Submonoid.coe_mul, mul_comm (w (.inl 1, 0)) (w (.inl 0, 1))] using hcross⟩
  · rintro ⟨⟨⟨h₀, h₁⟩, hy⟩, hcross⟩
    refine ⟨Fin.forall_fin_two.2 ⟨h₀, h₁⟩, hy, ?_⟩
    rw [← IsLocalization.mk'_add]
    exact (mk'_eq_iff_cross_mul K fun _ => isRegular_iff_mem_nonZeroDivisors.2).2
      (by simpa only [Submonoid.coe_mul, mul_comm (w (.inl 1, 0)) (w (.inl 0, 1))] using hcross)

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
      Term.equal ((v (.inl 0, 0) * v (.inl 1, 0)) * v (.inr (), 1))
        (v (.inr (), 0) * (v (.inl 0, 1) * v (.inl 1, 1)))
  refine (empty_definable_iff.2 ⟨φ, Set.ext fun w => ?_⟩).mono (empty_subset _)
  simp only [φ, v, mem_ofPred_eq, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, realize_mul, realize_zero]
  constructor
  · rintro ⟨h, hy, heq⟩
    rw [← IsLocalization.mk'_mul] at heq
    exact ⟨⟨⟨h 0, h 1⟩, hy⟩,
      (mk'_eq_iff_cross_mul K fun _ => isRegular_iff_mem_nonZeroDivisors.2).1 heq⟩
  · rintro ⟨⟨⟨h₀, h₁⟩, hy⟩, hcross⟩
    refine ⟨Fin.forall_fin_two.2 ⟨h₀, h₁⟩, hy, ?_⟩
    rw [← IsLocalization.mk'_mul]
    exact (mk'_eq_iff_cross_mul K fun _ => isRegular_iff_mem_nonZeroDivisors.2).2 hcross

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
      Term.equal (-(v (.inl 0, 0)) * v (.inr (), 1)) (v (.inr (), 0) * v (.inl 0, 1))
  refine (empty_definable_iff.2 ⟨φ, Set.ext fun w => ?_⟩).mono (empty_subset _)
  simp only [φ, v, mem_ofPred_eq, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, realize_mul, realize_neg, realize_zero]
  constructor
  · rintro ⟨h, hy, heq⟩
    rw [← IsLocalization.mk'_neg] at heq
    exact ⟨⟨h 0, hy⟩, (mk'_eq_iff_cross_mul K fun _ => isRegular_iff_mem_nonZeroDivisors.2).1 heq⟩
  · rintro ⟨⟨h₀, hy⟩, hcross⟩
    refine ⟨Fin.forall_fin_one.2 h₀, hy, ?_⟩
    rw [← IsLocalization.mk'_neg]
    exact (mk'_eq_iff_cross_mul K fun _ => isRegular_iff_mem_nonZeroDivisors.2).2 hcross

/-- Definability of the `0` constant graph in the fraction-ring interpretation. -/
private theorem definable_fractionRing_zero :
    {a : R | a ∈ ([] : List R)}.Definable Language.ring
      {w : (Fin 0 ⊕ Unit) × Fin 2 → R |
        ∃ (_ : ∀ i : Fin 0, (fun j => w (.inl i, j)) ∈ {v : Fin 2 → R | v 1 ≠ 0})
          (hy : (fun j => w (.inr (), j)) ∈ {v : Fin 2 → R | v 1 ≠ 0}),
          (0 : K) = IsLocalization.mk' K (w (.inr (), 0))
            ⟨w (.inr (), 1), mem_nonZeroDivisors_of_ne_zero hy⟩} := by
  let : Field K := IsFractionRing.toField R
  let v (p : (Fin 0 ⊕ Unit) × Fin 2) : Language.ring.Term ((Fin 0 ⊕ Unit) × Fin 2) := Term.var p
  let φ : Language.ring.Formula ((Fin 0 ⊕ Unit) × Fin 2) :=
    ((v (.inr (), 1)).equal 0).not ⊓ (v (.inr (), 0)).equal 0
  refine (empty_definable_iff.2 ⟨φ, Set.ext fun w => ?_⟩).mono (empty_subset _)
  simp only [φ, v, mem_ofPred_eq, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, realize_zero]
  exact ⟨fun ⟨_, hy, heq⟩ => ⟨hy, IsFractionRing.mk'_eq_zero_iff_eq_zero.1 heq.symm⟩,
    fun ⟨hy, hzero⟩ =>
      ⟨fun i => i.elim0, hy, (IsFractionRing.mk'_eq_zero_iff_eq_zero.2 hzero).symm⟩⟩

/-- Definability of the `1` constant graph in the fraction-ring interpretation. -/
private theorem definable_fractionRing_one :
    {a : R | a ∈ ([] : List R)}.Definable Language.ring
      {w : (Fin 0 ⊕ Unit) × Fin 2 → R |
        ∃ (_ : ∀ i : Fin 0, (fun j => w (.inl i, j)) ∈ {v : Fin 2 → R | v 1 ≠ 0})
          (hy : (fun j => w (.inr (), j)) ∈ {v : Fin 2 → R | v 1 ≠ 0}),
          (1 : K) = IsLocalization.mk' K (w (.inr (), 0))
            ⟨w (.inr (), 1), mem_nonZeroDivisors_of_ne_zero hy⟩} := by
  let : Field K := IsFractionRing.toField R
  let v (p : (Fin 0 ⊕ Unit) × Fin 2) : Language.ring.Term ((Fin 0 ⊕ Unit) × Fin 2) := Term.var p
  let φ : Language.ring.Formula ((Fin 0 ⊕ Unit) × Fin 2) :=
    ((v (.inr (), 1)).equal 0).not ⊓ (v (.inr (), 0)).equal (v (.inr (), 1))
  refine (empty_definable_iff.2 ⟨φ, Set.ext fun w => ?_⟩).mono (empty_subset _)
  simp only [φ, v, mem_ofPred_eq, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, realize_zero]
  exact ⟨fun ⟨_, hy, heq⟩ => ⟨hy, IsFractionRing.mk'_eq_one_iff_eq.1 heq.symm⟩,
    fun ⟨hy, heq⟩ => ⟨fun i => i.elim0, hy, (IsFractionRing.mk'_eq_one_iff_eq.2 heq).symm⟩⟩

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
  definable_kernel := by
    let v (p : Fin 2 ⊕ Fin 2) : Language.ring.Term (Fin 2 ⊕ Fin 2) := Term.var p
    let φ : Language.ring.Formula (Fin 2 ⊕ Fin 2) :=
      ((v (Sum.inl 1)).equal 0).not ⊓ ((v (Sum.inr 1)).equal 0).not ⊓
        Term.equal (v (Sum.inl 0) * v (Sum.inr 1)) (v (Sum.inr 0) * v (Sum.inl 1))
    refine (empty_definable_iff.2 ⟨φ, Set.ext fun w => ?_⟩).mono (empty_subset _)
    simp only [φ, v, mem_ofPred_eq, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
      Term.realize_var, realize_mul, realize_zero, Function.comp_apply]
    exact ⟨fun ⟨hx, hy, heq⟩ =>
        ⟨⟨hx, hy⟩, (mk'_eq_iff_cross_mul K fun _ => isRegular_iff_mem_nonZeroDivisors.2).1 heq⟩,
      fun ⟨⟨hx, hy⟩, hcross⟩ =>
        ⟨hx, hy, (mk'_eq_iff_cross_mul K fun _ => isRegular_iff_mem_nonZeroDivisors.2).2 hcross⟩⟩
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
@[simp high]
theorem setoid_r_fractionRing_iff {x y : (fractionRing R K).domain} :
    (fractionRing R K).setoid.r x y ↔ x.val 0 * y.val 1 = y.val 0 * x.val 1 := by
  rw [setoid_r_iff, toFun_fractionRing, toFun_fractionRing,
    mk'_eq_iff_cross_mul K fun _ => isRegular_iff_mem_nonZeroDivisors.2]

/-- The embedded element `r ∈ R` is represented by `(r, 1)`. -/
@[simp]
theorem toFun_fractionRing_one (r : R) :
    (fractionRing R K).toFun ⟨![r, 1], (mem_domain_fractionRing R K).2 one_ne_zero⟩ =
      algebraMap R K r := by
  rw [toFun_fractionRing]
  exact IsLocalization.mk'_one K r

/-- When `K` is a field, `(a, b)` represents `algebraMap R K a / algebraMap R K b`. -/
theorem toFun_fractionRing_eq_div {F : Type w₂} [Field F] [Algebra R F] [IsFractionRing R F]
    [CompatibleRing F] (x : (fractionRing R F).domain) :
    (fractionRing R F).toFun x = algebraMap R F (x.val 0) / algebraMap R F (x.val 1) := by
  rw [toFun_fractionRing, IsFractionRing.mk'_eq_div]

/-- When `R` is already a field, `(a, b)` represents `a * b⁻¹` in `R`. -/
theorem toFun_fractionRing_self {F : Type w₁} [Field F] [CompatibleRing F]
    (x : (fractionRing F F).domain) :
    (fractionRing F F).toFun x = x.val 0 * (x.val 1)⁻¹ := by
  simp [toFun_fractionRing_eq_div, div_eq_mul_inv]

/-! ### Action of the transported ring isomorphism and quotient arithmetic -/

/-- The ring isomorphism `(fractionRing R K).quotientRingEquiv` sends `⟦(a, b)⟧` to
`IsLocalization.mk' K a ⟨b, _⟩`. -/
theorem quotientRingEquiv_fractionRing_mk (a b : R) (hb : b ≠ 0) :
    letI := (fractionRing R K).quotientCommRing
    (fractionRing R K).quotientRingEquiv
      (Quotient.mk _ ⟨![a, b], (mem_domain_fractionRing R K).2 hb⟩) =
      IsLocalization.mk' K a ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := (fractionRing R K).quotientCommRing
  rw [quotientRingEquiv_apply, equiv_mk, toFun_fractionRing]
  rfl

/-- When `K` is a field, `(fractionRing R K).quotientRingEquiv` sends `⟦(a, b)⟧` to
`algebraMap R K a / algebraMap R K b`. -/
theorem quotientRingEquiv_fractionRing_mk_eq_div {F : Type w₂} [Field F] [Algebra R F]
    [IsFractionRing R F] [CompatibleRing F] (a b : R) (hb : b ≠ 0) :
    letI := (fractionRing R F).quotientCommRing
    (fractionRing R F).quotientRingEquiv
      (Quotient.mk _ ⟨![a, b], (mem_domain_fractionRing R F).2 hb⟩) =
      algebraMap R F a / algebraMap R F b := by
  let : CommRing (Quotient (fractionRing R F).setoid) := (fractionRing R F).quotientCommRing
  rw [quotientRingEquiv_fractionRing_mk R F a b hb, IsFractionRing.mk'_eq_div]

/-- The ring isomorphism `(fractionRing R K).quotientRingEquiv` sends `⟦(r, 1)⟧` to
`algebraMap R K r`. -/
theorem quotientRingEquiv_fractionRing_mk_one (r : R) :
    letI := (fractionRing R K).quotientCommRing
    (fractionRing R K).quotientRingEquiv
      (Quotient.mk _ ⟨![r, 1], (mem_domain_fractionRing R K).2 one_ne_zero⟩) =
      algebraMap R K r := by
  let : CommRing (Quotient (fractionRing R K).setoid) := (fractionRing R K).quotientCommRing
  rw [quotientRingEquiv_fractionRing_mk R K r 1 one_ne_zero]
  exact IsLocalization.mk'_one K r

/-- Addition in the fraction-interpretation quotient:
`⟦(a, b)⟧ + ⟦(c, d)⟧ = ⟦(a * d + b * c, b * d)⟧`. -/
theorem fractionRing_mk_add (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    letI := (fractionRing R K).quotientCommRing
    Quotient.mk (fractionRing R K).setoid ⟨![a, b], (mem_domain_fractionRing R K).2 hb⟩ +
      Quotient.mk (fractionRing R K).setoid ⟨![c, d], (mem_domain_fractionRing R K).2 hd⟩ =
      Quotient.mk (fractionRing R K).setoid
        ⟨![a * d + b * c, b * d], (mem_domain_fractionRing R K).2 (mul_ne_zero hb hd)⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := (fractionRing R K).quotientCommRing
  apply (fractionRing R K).quotientRingEquiv.injective
  rw [map_add, quotientRingEquiv_fractionRing_mk R K a b hb,
    quotientRingEquiv_fractionRing_mk R K c d hd,
    quotientRingEquiv_fractionRing_mk R K (a * d + b * c) (b * d) (mul_ne_zero hb hd),
    ← IsLocalization.mk'_add]
  exact congrArg (fun x => IsLocalization.mk' K x _) (by ring)

/-- Multiplication in the fraction-interpretation quotient:
`⟦(a, b)⟧ * ⟦(c, d)⟧ = ⟦(a * c, b * d)⟧`. -/
theorem fractionRing_mk_mul (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    letI := (fractionRing R K).quotientCommRing
    Quotient.mk (fractionRing R K).setoid ⟨![a, b], (mem_domain_fractionRing R K).2 hb⟩ *
      Quotient.mk (fractionRing R K).setoid ⟨![c, d], (mem_domain_fractionRing R K).2 hd⟩ =
      Quotient.mk (fractionRing R K).setoid
        ⟨![a * c, b * d], (mem_domain_fractionRing R K).2 (mul_ne_zero hb hd)⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := (fractionRing R K).quotientCommRing
  apply (fractionRing R K).quotientRingEquiv.injective
  rw [map_mul, quotientRingEquiv_fractionRing_mk R K a b hb,
    quotientRingEquiv_fractionRing_mk R K c d hd,
    quotientRingEquiv_fractionRing_mk R K (a * c) (b * d) (mul_ne_zero hb hd),
    ← IsLocalization.mk'_mul]
  rfl

/-- Negation in the fraction-interpretation quotient: `-⟦(a, b)⟧ = ⟦(-a, b)⟧`. -/
theorem fractionRing_mk_neg (a b : R) (hb : b ≠ 0) :
    letI := (fractionRing R K).quotientCommRing;
    -(Quotient.mk (fractionRing R K).setoid ⟨![a, b], (mem_domain_fractionRing R K).2 hb⟩) =
      Quotient.mk (fractionRing R K).setoid ⟨![-a, b], (mem_domain_fractionRing R K).2 hb⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := (fractionRing R K).quotientCommRing
  apply (fractionRing R K).quotientRingEquiv.injective
  rw [map_neg, quotientRingEquiv_fractionRing_mk R K a b hb,
    quotientRingEquiv_fractionRing_mk R K (-a) b hb, ← IsLocalization.mk'_neg]

/-- Zero in the fraction-interpretation quotient is `⟦(0, 1)⟧`. -/
theorem fractionRing_zero_eq_mk :
    letI := (fractionRing R K).quotientCommRing
    (0 : Quotient (fractionRing R K).setoid) =
      Quotient.mk (fractionRing R K).setoid
        ⟨![0, 1], (mem_domain_fractionRing R K).2 one_ne_zero⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := (fractionRing R K).quotientCommRing
  apply (fractionRing R K).quotientRingEquiv.injective
  rw [map_zero, quotientRingEquiv_fractionRing_mk R K 0 1 one_ne_zero, IsLocalization.mk'_zero]

/-- One in the fraction-interpretation quotient is `⟦(1, 1)⟧`. -/
theorem fractionRing_one_eq_mk :
    letI := (fractionRing R K).quotientCommRing
    (1 : Quotient (fractionRing R K).setoid) =
      Quotient.mk (fractionRing R K).setoid
        ⟨![1, 1], (mem_domain_fractionRing R K).2 one_ne_zero⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := (fractionRing R K).quotientCommRing
  apply (fractionRing R K).quotientRingEquiv.injective
  rw [map_one, quotientRingEquiv_fractionRing_mk_one, map_one]

/-- Integer constants in the fraction-interpretation quotient are represented by `(n, 1)`. -/
theorem fractionRing_intCast_eq_mk (n : ℤ) :
    letI := (fractionRing R K).quotientCommRing
    (n : Quotient (fractionRing R K).setoid) =
      Quotient.mk (fractionRing R K).setoid
        ⟨![(n : R), 1], (mem_domain_fractionRing R K).2 one_ne_zero⟩ := by
  let : CommRing (Quotient (fractionRing R K).setoid) := (fractionRing R K).quotientCommRing
  apply (fractionRing R K).quotientRingEquiv.injective
  rw [map_intCast, quotientRingEquiv_fractionRing_mk_one, map_intCast]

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
