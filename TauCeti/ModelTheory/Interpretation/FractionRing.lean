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

/-- Parameter-free definability of an `n`-ary operation graph on fractions represented by a
numerator term and a denominator term that stays nonzero on nonzero input denominators. -/
private theorem definable_fractionRing_op {n : ℕ} (op : (Fin n → K) → K)
    (num den : Language.ring.Term (Fin n × Fin 2))
    (hden : ∀ u : Fin n × Fin 2 → R, (∀ i, u (i, 1) ≠ 0) → den.realize u ≠ 0)
    (hop : ∀ (u : Fin n × Fin 2 → R) (h : ∀ i, u (i, 1) ≠ 0),
      op (fun i => IsLocalization.mk' K (u (i, 0))
          ⟨u (i, 1), mem_nonZeroDivisors_of_ne_zero (h i)⟩) =
        IsLocalization.mk' K (num.realize u)
          ⟨den.realize u, mem_nonZeroDivisors_of_ne_zero (hden u h)⟩) :
    {a : R | a ∈ ([] : List R)}.Definable Language.ring
      {w : (Fin n ⊕ Unit) × Fin 2 → R |
        ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ {v : Fin 2 → R | v 1 ≠ 0})
          (hy : (fun j => w (.inr (), j)) ∈ {v : Fin 2 → R | v 1 ≠ 0}),
          op (fun i => IsLocalization.mk' K (w (.inl i, 0))
              ⟨w (.inl i, 1), mem_nonZeroDivisors_of_ne_zero (h i)⟩) =
            IsLocalization.mk' K (w (.inr (), 0))
              ⟨w (.inr (), 1), mem_nonZeroDivisors_of_ne_zero hy⟩} := by
  let ι : Fin n × Fin 2 → (Fin n ⊕ Unit) × Fin 2 := fun p => (.inl p.1, p.2)
  have hne (p : (Fin n ⊕ Unit) × Fin 2) :
      {a : R | a ∈ ([] : List R)}.Definable Language.ring
        {w : (Fin n ⊕ Unit) × Fin 2 → R | w p ≠ 0} := by
    convert ((DefinableFun.proj Language.ring (i := p)).ofPred_eq
      (0 : Language.ring.Term _).definableFun_realize.of_empty).compl using 1
    ext w
    simp [realize_zero]
  let lhs : Language.ring.Term ((Fin n ⊕ Unit) × Fin 2) := num.relabel ι * Term.var (.inr (), 1)
  let rhs : Language.ring.Term ((Fin n ⊕ Unit) × Fin 2) := Term.var (.inr (), 0) * den.relabel ι
  have heq_def : {a : R | a ∈ ([] : List R)}.Definable Language.ring
      {w : (Fin n ⊕ Unit) × Fin 2 → R | lhs.realize w = rhs.realize w} :=
    lhs.definableFun_realize.of_empty.ofPred_eq rhs.definableFun_realize.of_empty
  convert ((definable_iInter_of_finite fun i : Fin n => hne (.inl i, 1)).inter
    (hne (.inr (), 1))).inter heq_def using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, lhs, rhs, realize_mul, Term.realize_relabel,
    Term.realize_var]
  constructor
  · rintro ⟨h, hy, heq⟩
    have h' := hop (w ∘ ι) h
    dsimp only [Function.comp_apply, ι] at h'
    rw [h'] at heq
    exact ⟨⟨h, hy⟩,
      (mk'_eq_iff_cross_mul K fun _ => isRegular_iff_mem_nonZeroDivisors.2).1 heq⟩
  · rintro ⟨⟨h, hy⟩, hcross⟩
    refine ⟨h, hy, ?_⟩
    have h' := hop (w ∘ ι) h
    dsimp only [Function.comp_apply, ι] at h'
    rw [h']
    exact (mk'_eq_iff_cross_mul K fun _ => isRegular_iff_mem_nonZeroDivisors.2).2 hcross

variable [CompatibleRing K]

/-- Definability of the graph of every ring-language function symbol in the fraction-ring
interpretation. -/
private theorem definable_fractionRing_fun {n : ℕ} (f : Language.ring.Functions n) :
    {a : R | a ∈ ([] : List R)}.Definable Language.ring
      {w : (Fin n ⊕ Unit) × Fin 2 → R |
        ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ {v : Fin 2 → R | v 1 ≠ 0})
          (hy : (fun j => w (.inr (), j)) ∈ {v : Fin 2 → R | v 1 ≠ 0}),
          Structure.funMap f (fun i => IsLocalization.mk' K (w (.inl i, 0))
              ⟨w (.inl i, 1), mem_nonZeroDivisors_of_ne_zero (h i)⟩) =
            IsLocalization.mk' K (w (.inr (), 0))
              ⟨w (.inr (), 1), mem_nonZeroDivisors_of_ne_zero hy⟩} := by
  cases f with
  | add =>
    simpa only [CompatibleRing.funMap_add] using
      definable_fractionRing_op R K (fun x : Fin 2 → K => x 0 + x 1)
        (Term.var (0, 0) * Term.var (1, 1) + Term.var (1, 0) * Term.var (0, 1))
        (Term.var (0, 1) * Term.var (1, 1))
        (fun u h => by simpa [realize_mul] using mul_ne_zero (h 0) (h 1))
        (fun u h => by
          rw [← IsLocalization.mk'_add]
          congr 1 <;> simp [realize_add, realize_mul])
  | mul =>
    simpa only [CompatibleRing.funMap_mul] using
      definable_fractionRing_op R K (fun x : Fin 2 → K => x 0 * x 1)
        (Term.var (0, 0) * Term.var (1, 0))
        (Term.var (0, 1) * Term.var (1, 1))
        (fun u h => by simpa [realize_mul] using mul_ne_zero (h 0) (h 1))
        (fun u h => by
          rw [← IsLocalization.mk'_mul]
          congr 1 <;> simp [realize_mul])
  | neg =>
    simpa only [CompatibleRing.funMap_neg] using
      definable_fractionRing_op R K (fun x : Fin 1 → K => -x 0)
        (-Term.var (0, 0)) (Term.var (0, 1))
        (fun u h => h 0)
        (fun u h => by
          simpa [realize_neg] using (IsLocalization.mk'_neg (S := K) _ _).symm)
  | zero =>
    simpa only [CompatibleRing.funMap_zero] using
      definable_fractionRing_op R K (fun _ : Fin 0 → K => (0 : K)) 0 1
        (fun _ _ => by simp [realize_one])
        (fun _ _ => by simp [realize_zero, realize_one])
  | one =>
    simpa only [CompatibleRing.funMap_one] using
      definable_fractionRing_op R K (fun _ : Fin 0 → K => (1 : K)) 1 1
        (fun _ _ => by simp [realize_one])
        (fun _ _ => by simp [realize_one])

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
  definable_fun f := definable_fractionRing_fun R K f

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
