/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Hom.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import TauCeti.Combinatorics.Enumerative.LinearExtension.Basic
public import TauCeti.Combinatorics.Enumerative.PPartition
public import TauCeti.Combinatorics.Enumerative.PPartition.ComplLabel
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Combinatorics.Enumerative.PPartition.Chain
import TauCeti.RingTheory.Polynomial.HilbertPoly
import TauCeti.RingTheory.PowerSeries.InvOneSubPow

/-!
# The order polynomial of a labelled poset

Let `P` be a finite poset with `p` elements and a labelling `γ : P → L` in a linear order. The
number of `(P, γ)`-partitions `f : P → Fin m`, that is, of `(P, γ)`-partitions with values in a
chain of `m` elements, is a polynomial in `m`, the **order polynomial** `Ω_(P,γ)`
(`TauCeti.orderPolynomial`). It is defined here by its expansion in the binomial polynomials,

`Ω_(P,γ)(x) = ∑_(s ≤ p) e(s) (x choose s)`,

where `e(s)` counts the *surjective* `(P, γ)`-partitions onto a chain of `s` elements: a
`(P, γ)`-partition is determined by its set of values and a surjective one. It has degree `p` and
leading coefficient `e(P) / p!`, where `e(P)` is the number of linear extensions of `P`.

For an injective labelling, the fundamental theorem of P-partitions splits the count over the linear
extensions `w` of `P`, and the summand of `w` depends only on the number of descents `des(γ ∘ w)` of
its word of labels:

`Ω_(P,γ)(m) = ∑_w C(m + p - 1 - des(γ ∘ w), p)`.

Two theorems of Stanley follow, both for an injective labelling `γ`. If moreover `P` is nonempty,
the generating function of the values is rational, and its numerator is the
**`(P, γ)`-Eulerian polynomial** `A_(P,γ) = ∑_w x^(des(γ ∘ w) + 1)`
(`TauCeti.pPartitionEulerianPolynomial`):

`(∑_m Ω_(P,γ)(m) x^m) (1 - x)^(p + 1) = A_(P,γ)(x)`.

**Reciprocity** is the identity `Ω_(P,γ)(-x) = (-1)^p Ω_(P,γ')(x)` for an injective labelling `γ` of
any finite poset `P`, where `γ'` is the *complementary* labelling, `γ` with the order of the labels
reversed (`OrderDual.toDual ∘ γ`): the descents of its words are the ascents of those of `γ`. For a
*natural* labelling `γ`, one that is injective and monotone, the `(P, γ)`-partitions are the
monotone maps and the `(P, γ')`-partitions are the strictly monotone ones. So the polynomial that
counts the monotone maps `P → Fin m` counts, up to the sign `(-1)^p`, the strictly monotone ones at
`-m`.

## Main definitions

* `TauCeti.orderPolynomial γ`: the order polynomial of the poset `P` labelled by `γ`.
* `TauCeti.pPartitionEulerianPolynomial γ`: the `(P, γ)`-Eulerian polynomial, which counts the
  linear extensions of `P` by the number of descents of their words of labels.

## Main results

* `TauCeti.eval_card_orderPolynomial`, `TauCeti.eval_natCast_orderPolynomial`: the values of the
  order polynomial count the `(P, γ)`-partitions with values in a finite linear order.
* `TauCeti.natDegree_orderPolynomial`, `TauCeti.leadingCoeff_orderPolynomial`: its degree and
  leading coefficient.
* `TauCeti.orderPolynomial_congr`: labellings with the same `(P, γ)`-partitions `P → Fin s` for
  every `s` have the same order polynomial. Two cases are `TauCeti.orderPolynomial_congr_label`,
  for labellings in linear orders that decrease along the same covering pairs, and
  `Monotone.orderPolynomial_eq`, for monotone labellings.
* `TauCeti.natCard_isPPartition_eq_sum_choose`, `TauCeti.orderPolynomial_eq_sum_preHilbertPoly`: the
  expansion over linear extensions for an injective labelling, for the values and for the
  polynomial.
* `TauCeti.mk_natCard_isPPartition_succ_mul_one_sub_X_pow`,
  `TauCeti.mk_natCard_isPPartition_mul_one_sub_X_pow`: for an injective labelling, the generating
  functions of the values `Ω_(P,γ)(m + 1)`, with numerator `∑_w x^(des(γ ∘ w))`, and, for nonempty
  `P`, of the values `Ω_(P,γ)(m)`, with the `(P, γ)`-Eulerian polynomial as its numerator.
* `TauCeti.coe_map_pPartitionEulerianPolynomial`: the `(P, γ)`-Eulerian polynomial is
  `x ∑_w x^(des(γ ∘ w))`, as a power series.
* `TauCeti.pPartitionEulerianPolynomial_eq_of_orderPolynomial_eq`,
  `Monotone.pPartitionEulerianPolynomial_eq`: the `(P, γ)`-Eulerian polynomial depends only on the
  order polynomial, and so is the same for all natural labellings.
* `TauCeti.pPartitionEulerianPolynomial_toDual_comp`,
  `TauCeti.pPartitionEulerianPolynomial_complLabel_eq_reflect`: reversing the order of the labels,
  or passing to the complementary labelling `TauCeti.complLabel γ`, reflects the
  `(P, γ)`-Eulerian polynomial of a nonempty poset.
* `TauCeti.orderPolynomial_comp_neg_X`, `TauCeti.eval_neg_natCast_orderPolynomial`: reciprocity
  for an injective labelling.
* `Monotone.eval_natCast_orderPolynomial`, `Monotone.eval_neg_natCast_orderPolynomial`: for a
  monotone labelling, the values at `m` and, up to the sign `(-1)^p`, at `-m` count the monotone and
  the strictly monotone maps `P → Fin m`. In particular the value at `1` is `1`
  (`Monotone.eval_one_orderPolynomial`).

## References

* R. P. Stanley, *Ordered structures and partitions*, Memoirs of the AMS 119 (1972).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.15: Theorem 3.15.8 and
  Corollary 3.15.12. Stanley's P-partitions are order-reversing.
* I. M. Gessel, *A historical survey of P-partitions*, arXiv:1506.03508, §2 and §7.1.
-/

public section

namespace TauCeti

open Finset Polynomial
open Function (Injective Surjective Bijective)

variable {P L : Type*} [PartialOrder P] [Fintype P]

section Def

variable [LT L]

/-- The **order polynomial** `∑_(s ≤ p) e(s) (x choose s)` of a poset `P` with `p` elements labelled
by `γ`, where `e(s)` is the number of surjective `(P, γ)`-partitions `P → Fin s`. Its value at a
natural number `m` is the number of `(P, γ)`-partitions `P → Fin m`
(`TauCeti.eval_natCast_orderPolynomial`). -/
noncomputable def orderPolynomial (γ : P → L) : ℚ[X] :=
  ∑ s ∈ range (Fintype.card P + 1),
    (Nat.card {f : P → Fin s // IsPPartition γ f ∧ Surjective f} : ℚ[X]) *
      Ring.choose (X : ℚ[X]) s

/-- The expansion of the order polynomial in the binomial polynomials `(x choose s)`. -/
theorem orderPolynomial_def (γ : P → L) :
    orderPolynomial γ = ∑ s ∈ range (Fintype.card P + 1),
      (Nat.card {f : P → Fin s // IsPPartition γ f ∧ Surjective f} : ℚ[X]) *
        Ring.choose (X : ℚ[X]) s := by
  rw [orderPolynomial]

/-- The `(P, γ)`-partitions with set of values `T` correspond to the surjective ones onto a chain of
`#T` elements. -/
private noncomputable def isPPartitionImageEquiv (γ : P → L) {σ : Type*} [LinearOrder σ]
    (T : Finset σ) :
    {f : P → Fin #T // IsPPartition γ f ∧ Surjective f} ≃
      {f : P → σ // IsPPartition γ f ∧ Set.range f = T} where
  toFun g := ⟨T.orderEmbOfFin rfl ∘ g.val, (isPPartition_comp_iff _).mpr g.prop.1, by
    rw [g.prop.2.range_comp, range_orderEmbOfFin]⟩
  invFun f := ⟨fun s => (T.orderIsoOfFin rfl).symm ⟨f.val s,
      mem_coe.mp (f.prop.2.subset (Set.mem_range_self s))⟩, by
    refine ⟨(isPPartition_comp_iff (T.orderEmbOfFin rfl)).mp ?_, fun i => ?_⟩
    · convert f.prop.1 using 1
      ext s
      simp [← coe_orderIsoOfFin_apply]
    · obtain ⟨s, hs⟩ : (T.orderIsoOfFin rfl i : σ) ∈ Set.range f.val := by
        rw [f.prop.2]; exact (T.orderIsoOfFin rfl i).prop
      exact ⟨s, (OrderIso.symm_apply_eq _).mpr (Subtype.ext hs)⟩⟩
  left_inv g := by
    ext s
    simp [← coe_orderIsoOfFin_apply]
  right_inv f := by
    ext s
    simp [← coe_orderIsoOfFin_apply]

/-- **Counting P-partitions by their number of values**: the number of `(P, γ)`-partitions with
values in a linear order of `m` elements is `∑_(s ≤ p) C(m, s) e(s)`, where `e(s)` is the number of
surjective `(P, γ)`-partitions `P → Fin s`. -/
theorem natCard_isPPartition_eq_sum_choose_mul (γ : P → L) (σ : Type*) [LinearOrder σ]
    [Fintype σ] :
    Nat.card {f : P → σ // IsPPartition γ f} =
      ∑ s ∈ range (Fintype.card P + 1), (Fintype.card σ).choose s *
        Nat.card {f : P → Fin s // IsPPartition γ f ∧ Surjective f} := by
  classical
  have hfib : Nat.card {f : P → σ // IsPPartition γ f} =
      ∑ T : Finset σ, Nat.card {f : P → Fin #T // IsPPartition γ f ∧ Surjective f} := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv
      fun f : {f : P → σ // IsPPartition γ f} => univ.image f.val).symm, Nat.card_sigma]
    refine sum_congr rfl fun T _ => ?_
    rw [Nat.card_congr (isPPartitionImageEquiv γ T)]
    refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (IsPPartition γ)
      fun f : P → σ => univ.image f = T).trans
        (Equiv.subtypeEquivRight fun f => and_congr_right' ?_))
    rw [← coe_inj, coe_image, coe_univ, Set.image_univ]
  rw [hfib, ← powerset_univ, sum_powerset_apply_card fun s =>
    Nat.card {f : P → Fin s // IsPPartition γ f ∧ Surjective f}, card_univ]
  simp only [smul_eq_mul]
  refine sum_congr_of_eq_on_inter (fun s _ hs => ?_) (fun s _ hs => ?_) fun _ _ _ => rfl
  · have : IsEmpty {f : P → Fin s // IsPPartition γ f ∧ Surjective f} := ⟨fun f => by
      have := Fintype.card_le_of_surjective _ f.prop.2
      rw [Fintype.card_fin] at this
      exact hs (mem_range_succ_iff.mpr this)⟩
    rw [Nat.card_of_isEmpty, mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hs), zero_mul]

/-- The value of the order polynomial at the number of elements of a finite linear order `σ` is the
number of `(P, γ)`-partitions with values in `σ`. -/
theorem eval_card_orderPolynomial (γ : P → L) (σ : Type*) [LinearOrder σ] [Fintype σ] :
    (orderPolynomial γ).eval (Fintype.card σ : ℚ) = Nat.card {f : P → σ // IsPPartition γ f} := by
  rw [orderPolynomial, eval_finsetSum, natCard_isPPartition_eq_sum_choose_mul, Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [eval_mul, eval_natCast, ← coe_evalRingHom, Ring.map_choose, coe_evalRingHom, eval_X,
    Ring.choose_natCast, Nat.cast_mul, mul_comm]

/-- The value of the order polynomial at a natural number `m` is the number of `(P, γ)`-partitions
`P → Fin m`. -/
@[simp]
theorem eval_natCast_orderPolynomial (γ : P → L) (m : ℕ) :
    (orderPolynomial γ).eval (m : ℚ) = Nat.card {f : P → Fin m // IsPPartition γ f} := by
  simpa using eval_card_orderPolynomial γ (Fin m)

/-- The surjective `(P, γ)`-partitions of a poset with `n` elements onto a chain of `n` elements are
the inverses of the linear extensions of `P`, whatever the labelling. -/
theorem natCard_isPPartition_and_surjective_eq_natCard_linExt {n : ℕ} (hn : Fintype.card P = n)
    (γ : P → L) :
    Nat.card {f : P → Fin n // IsPPartition γ f ∧ Surjective f} = Nat.card (LinExt P n) := by
  have hbij {f : P → Fin n} (hf : Surjective f) : Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, by rw [hn, Fintype.card_fin]⟩
  have hstrict {f : P → Fin n} (hf : IsPPartition γ f ∧ Surjective f) : StrictMono f :=
    hf.1.monotone.strictMono_of_injective (hbij hf.2).injective
  exact Nat.card_congr
    { toFun f := ⟨(Equiv.ofBijective f.val (hbij f.prop.2)).symm, hstrict f.prop⟩
      invFun w := ⟨w.val.symm, ⟨w.prop.monotone, fun _ _ hst _ => w.prop hst⟩,
        w.val.symm.surjective⟩
      left_inv _ := rfl
      right_inv w := Subtype.ext (Equiv.ext fun i => (Equiv.symm_apply_eq _).mpr (by simp)) }

/-- The order polynomial of a poset with `p` elements has degree at most `p`. -/
private theorem natDegree_orderPolynomial_le (γ : P → L) :
    (orderPolynomial γ).natDegree ≤ Fintype.card P := by
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [← C_eq_natCast, ringChoose_X_eq_preHilbertPoly]
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_preHilbertPoly ℚ s s).trans_le (mem_range_succ_iff.mp hs))

/-- The coefficient of `x^p` in the order polynomial of a poset with `p` elements is `e(P) / p!`,
where `e(P)` is the number of linear extensions of `P`. -/
theorem coeff_card_orderPolynomial (γ : P → L) :
    (orderPolynomial γ).coeff (Fintype.card P) =
      Nat.card (LinExt P (Fintype.card P)) / (Fintype.card P).factorial := by
  simp only [orderPolynomial, ringChoose_X_eq_preHilbertPoly, ← C_eq_natCast, finsetSum_coeff,
    coeff_C_mul]
  -- only the summand of index `|P|` has degree `|P|`
  rw [sum_range_succ, sum_eq_zero, zero_add, coeff_preHilbertPoly_self,
    natCard_isPPartition_and_surjective_eq_natCard_linExt rfl, div_eq_mul_inv]
  intro s hs
  rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
  exact (natDegree_preHilbertPoly ℚ s s).trans_lt (mem_range.mp hs)

/-- The order polynomial of a poset with `p` elements has degree `p`. -/
@[simp]
theorem natDegree_orderPolynomial (γ : P → L) :
    (orderPolynomial γ).natDegree = Fintype.card P := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_orderPolynomial_le γ) ?_
  rw [coeff_card_orderPolynomial]
  exact div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The leading coefficient of the order polynomial of a poset with `p` elements is `e(P) / p!`,
where `e(P)` is the number of linear extensions of `P`. -/
theorem leadingCoeff_orderPolynomial (γ : P → L) :
    (orderPolynomial γ).leadingCoeff =
      Nat.card (LinExt P (Fintype.card P)) / (Fintype.card P).factorial := by
  rw [leadingCoeff, natDegree_orderPolynomial, coeff_card_orderPolynomial]

/-- The order polynomial depends on the labelling only through the P-partitions with values in a
finite chain: two labellings, possibly by different types of labels, with the same P-partitions
`P → Fin s` for every `s` have the same order polynomial. -/
theorem orderPolynomial_congr {L' : Type*} [LT L'] {γ : P → L} {γ' : P → L'}
    (h : ∀ (s : ℕ) (f : P → Fin s), IsPPartition γ f ↔ IsPPartition γ' f) :
    orderPolynomial γ = orderPolynomial γ' := by
  simp only [orderPolynomial, h]

end Def

/-- **The order polynomial of a poset**: all monotone labellings, and in particular all natural
ones, have the same order polynomial. -/
theorem _root_.Monotone.orderPolynomial_eq {L' : Type*} [Preorder L] [Preorder L'] {γ : P → L}
    {γ' : P → L'} (hγ : Monotone γ) (hγ' : Monotone γ') :
    orderPolynomial γ = orderPolynomial γ' :=
  orderPolynomial_congr fun _ _ =>
    (isPPartition_iff_monotone hγ).trans (isPPartition_iff_monotone hγ').symm

/-- For a monotone labelling, the value of the order polynomial at a natural number `m` is the
number of monotone maps `P → Fin m`. -/
theorem _root_.Monotone.eval_natCast_orderPolynomial [Preorder L] {γ : P → L} (hγ : Monotone γ)
    (m : ℕ) : (orderPolynomial γ).eval (m : ℚ) = Nat.card (P →o Fin m) := by
  rw [TauCeti.eval_natCast_orderPolynomial, hγ.natCard_isPPartition]

/-- For a monotone labelling, the order polynomial has the value `1` at `1`: a poset has exactly one
monotone map to a chain of one element. -/
theorem _root_.Monotone.eval_one_orderPolynomial [Preorder L] {γ : P → L} (hγ : Monotone γ) :
    (orderPolynomial γ).eval 1 = 1 := by
  have : Nonempty (P →o Fin 1) := ⟨⟨fun _ => 0, monotone_const⟩⟩
  have : Subsingleton (P →o Fin 1) := ⟨fun f g => OrderHom.ext _ _ (Subsingleton.elim _ _)⟩
  simpa using hγ.eval_natCast_orderPolynomial 1

variable [LinearOrder L] {γ : P → L}

/-- For labellings in linear orders, the order polynomial depends on the labelling only through the
covering pairs `s ⋖ t` that it labels decreasingly. -/
theorem orderPolynomial_congr_label {L' : Type*} [LinearOrder L'] {γ' : P → L'}
    (h : ∀ ⦃s t⦄, s ⋖ t → (γ t < γ s ↔ γ' t < γ' s)) :
    orderPolynomial γ = orderPolynomial γ' := by
  classical
  let := Fintype.toLocallyFiniteOrder (α := P)
  exact orderPolynomial_congr fun _ _ => isPPartition_congr_label h

section Fundamental

open Classical in
/-- **Counting P-partitions by linear extensions**: for an injective labelling of a poset with `p`
elements, the number of `(P, γ)`-partitions with values in a linear order of `m` elements is `∑_w
C(m + p - 1 - des(γ ∘ w), p)`, the sum over the linear extensions `w` of `P`, where `des` is the
number of descents of a word. -/
theorem natCard_isPPartition_eq_sum_choose (hγ : Injective γ) (σ : Type*) [LinearOrder σ]
    [Fintype σ] :
    Nat.card {f : P → σ // IsPPartition γ f} =
      ∑ w : LinExt P (Fintype.card P),
        (Fintype.card σ + Fintype.card P - 1 - #(descentSet (γ ∘ w.val))).choose
          (Fintype.card P) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_ones,
    sum_filter_isPPartition_eq_sum_comp hγ]
  refine sum_congr rfl fun w _ => ?_
  rw [← natCard_isPPartition_eq_choose, ← card_eq_sum_ones, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((w.val.arrowCongr (Equiv.refl σ)).symm.subtypeEquiv fun _ => Iff.rfl)

open Classical in
/-- **The order polynomial as a sum over linear extensions**: for an injective labelling of a poset
with `p` elements, `Ω_(P,γ)` is the sum over the linear extensions `w` of `P` of the polynomials
with value `C(m + p - 1 - des(γ ∘ w), p)` at each natural number `m ≥ 1`. -/
theorem orderPolynomial_eq_sum_preHilbertPoly (hγ : Injective γ) :
    orderPolynomial γ = ∑ w : LinExt P (Fintype.card P),
      preHilbertPoly ℚ (Fintype.card P) (#(descentSet (γ ∘ w.val)) + 1) := by
  refine eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ => ((m + 1 : ℕ) : ℚ)) (Nat.cast_injective.comp (add_left_injective 1))
    fun m => ?_
  rw [Set.mem_ofPred_eq, eval_natCast_orderPolynomial, natCard_isPPartition_eq_sum_choose hγ,
    eval_finsetSum, Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  have := card_descentSet_le (γ ∘ w.val)
  rw [preHilbertPoly_eq_choose_add_sub ℚ _ (by omega), Fintype.card_fin]
  congr 2
  omega

/-- **Reciprocity for order polynomials** (Stanley): for an injective labelling `γ` of a poset with
`p` elements, `Ω_(P,γ)(-x) = (-1)^p Ω_(P,γ')(x)`, where `γ'` is `γ` with the order of the labels
reversed. -/
theorem orderPolynomial_comp_neg_X (hγ : Injective γ) :
    (orderPolynomial γ).comp (-X) =
      (-1) ^ Fintype.card P * orderPolynomial (OrderDual.toDual ∘ γ) := by
  classical
  rw [orderPolynomial_eq_sum_preHilbertPoly hγ,
    orderPolynomial_eq_sum_preHilbertPoly (OrderDual.toDual.injective.comp hγ),
    ← coe_compRingHom_apply, map_sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [coe_compRingHom_apply, Function.comp_assoc, descentSet_toDual_comp (hγ.comp w.val.injective),
    card_sdiff_of_subset (descentSet_subset_range _), card_range]
  rcases isEmpty_or_nonempty P with hP | hP
  · simp [preHilbertPoly]
  · have := card_descentSet_le (γ ∘ w.val)
    have := Fintype.card_pos (α := P)
    exact preHilbertPoly_comp_neg_X (by omega)

/-- **Reciprocity for order polynomials**, for the values: for an injective labelling `γ` of a poset
with `p` elements, `(-1)^p Ω_(P,γ)(-m)` is the number of `(P, γ')`-partitions `P → Fin m`, where
`γ'` is `γ` with the order of the labels reversed. -/
theorem eval_neg_natCast_orderPolynomial (hγ : Injective γ) (m : ℕ) :
    (orderPolynomial γ).eval (-(m : ℚ)) = (-1) ^ Fintype.card P *
      Nat.card {f : P → Fin m // IsPPartition (OrderDual.toDual ∘ γ) f} := by
  simpa using congrArg (Polynomial.eval (m : ℚ)) (orderPolynomial_comp_neg_X hγ)

omit [LinearOrder L] in
/-- **Weakly and strictly monotone maps are reciprocal**: for a monotone labelling of a poset with
`p` elements, whose order polynomial counts the monotone maps `P → Fin m` at `m`, the value at `-m`
is `(-1)^p` times the number of strictly monotone maps `P → Fin m`. -/
theorem _root_.Monotone.eval_neg_natCast_orderPolynomial [Preorder L] (hγ : Monotone γ) (m : ℕ) :
    (orderPolynomial γ).eval (-(m : ℚ)) =
      (-1) ^ Fintype.card P * Nat.card {f : P → Fin m // StrictMono f} := by
  have w : LinExt P (Fintype.card P) := Classical.arbitrary _
  rw [hγ.orderPolynomial_eq w.prop.monotone,
    TauCeti.eval_neg_natCast_orderPolynomial w.val.symm.injective]
  simp only [isPPartition_toDual_comp_iff_strictMono w.prop]

open Classical in
/-- The **`(P, γ)`-Eulerian polynomial** `∑_w x^(des(γ ∘ w) + 1)` of a finite poset `P` labelled by
`γ`, the sum over the linear extensions `w` of `P`, where `des` is the number of descents of a word.
For nonempty `P` and injective `γ` it is the numerator of the generating function of the values of
the order polynomial (`TauCeti.mk_natCard_isPPartition_mul_one_sub_X_pow`). -/
noncomputable def pPartitionEulerianPolynomial (γ : P → L) : ℤ[X] :=
  ∑ w : LinExt P (Fintype.card P), X ^ (#(descentSet (γ ∘ w.val)) + 1)

open Classical in
/-- The `(P, γ)`-Eulerian polynomial as a sum over the linear extensions of `P`. -/
theorem pPartitionEulerianPolynomial_def (γ : P → L) :
    pPartitionEulerianPolynomial γ =
      ∑ w : LinExt P (Fintype.card P), X ^ (#(descentSet (γ ∘ w.val)) + 1) := by
  rw [pPartitionEulerianPolynomial]

open Classical in
/-- The `(P, γ)`-Eulerian polynomial as a power series is `x ∑_w x^(des(γ ∘ w))`, the sum over the
linear extensions `w` of `P`. -/
theorem coe_map_pPartitionEulerianPolynomial (R : Type*) [CommRing R] (γ : P → L) :
    ((pPartitionEulerianPolynomial γ).map (Int.castRingHom R) : PowerSeries R) =
      PowerSeries.X *
        ∑ w : LinExt P (Fintype.card P), PowerSeries.X ^ #(descentSet (γ ∘ w.val)) := by
  rw [pPartitionEulerianPolynomial_def, Polynomial.map_sum, ← coeToPowerSeries.ringHom_apply,
    map_sum, mul_sum]
  simp [coeToPowerSeries.ringHom_apply, pow_succ']

open Classical in
/-- **The descent series of a labelled poset** (Stanley): for an injective labelling of a poset with
`p` elements,

`(∑_m Ω_(P,γ)(m + 1) x^m) (1 - x)^(p + 1) = ∑_w x^(des(γ ∘ w))`,

the sum over the linear extensions `w` of `P`, where `des` is the number of descents of a word. This
includes the empty poset, for which both sides are `1`. -/
theorem mk_natCard_isPPartition_succ_mul_one_sub_X_pow (R : Type*) [CommRing R]
    (hγ : Injective γ) :
    PowerSeries.mk (fun m => (Nat.card {f : P → Fin (m + 1) // IsPPartition γ f} : R)) *
        (1 - PowerSeries.X) ^ (Fintype.card P + 1) =
      ∑ w : LinExt P (Fintype.card P), PowerSeries.X ^ #(descentSet (γ ∘ w.val)) := by
  have hle (w : LinExt P (Fintype.card P)) : #(descentSet (γ ∘ w.val)) ≤ Fintype.card P :=
    (card_descentSet_le _).trans (Nat.sub_le _ _)
  rw [← sum_congr rfl fun w _ => PowerSeries.mk_choose_add_sub_mul_one_sub_pow R (hle w),
    ← sum_mul]
  congr 1
  ext m
  simp only [PowerSeries.coeff_mk, map_sum, natCard_isPPartition_eq_sum_choose hγ, Fintype.card_fin,
    Nat.cast_sum, Nat.add_right_comm m 1, Nat.add_sub_cancel]

/-- **Reversing the order of the labels reflects the `(P, γ)`-Eulerian polynomial** (Stanley): for
an injective labelling of a nonempty poset with `p` elements, the exponents `d` become `p + 1 - d`.
For the empty poset both Eulerian polynomials are `x`, and the reflection of `x` in degree `1`
is `1`. -/
theorem pPartitionEulerianPolynomial_toDual_comp [Nonempty P] (hγ : Injective γ) :
    pPartitionEulerianPolynomial (OrderDual.toDual ∘ γ) =
      (pPartitionEulerianPolynomial γ).reflect (Fintype.card P + 1) := by
  classical
  rw [pPartitionEulerianPolynomial_def, pPartitionEulerianPolynomial_def, reflect_sum]
  refine sum_congr rfl fun w _ => ?_
  have hle := card_descentSet_le (γ ∘ w.val)
  have hpos := Fintype.card_pos (α := P)
  have hcard : #(descentSet (OrderDual.toDual ∘ γ ∘ w.val)) =
      Fintype.card P - 1 - #(descentSet (γ ∘ w.val)) := by
    simp [descentSet_toDual_comp (hγ.comp w.val.injective),
      card_sdiff_of_subset (descentSet_subset_range _)]
  rw [Function.comp_assoc, hcard, reflect_monomial, revAt_le (by omega)]
  congr 1
  omega

/-- The complementary labelling and the labelling with the order of the labels reversed have the
same Eulerian polynomial. -/
@[simp]
theorem pPartitionEulerianPolynomial_complLabel :
    pPartitionEulerianPolynomial (complLabel γ) =
      pPartitionEulerianPolynomial (OrderDual.toDual ∘ γ) := by
  simp only [pPartitionEulerianPolynomial_def, descentSet_complLabel_comp_eq_toDual_comp,
    Function.comp_assoc]

/-- **The complementary labelling reflects the `(P, γ)`-Eulerian polynomial** (Stanley): for an
injective labelling `γ` of a nonempty poset with `p` elements, the Eulerian polynomial of
`complLabel γ` is the reflection of that of `γ` in degree `p + 1`. -/
theorem pPartitionEulerianPolynomial_complLabel_eq_reflect [Nonempty P] (hγ : Injective γ) :
    pPartitionEulerianPolynomial (complLabel γ) =
      (pPartitionEulerianPolynomial γ).reflect (Fintype.card P + 1) := by
  rw [pPartitionEulerianPolynomial_complLabel, pPartitionEulerianPolynomial_toDual_comp hγ]

/-- **The generating function of the order polynomial** (Stanley): for an injective labelling of a
nonempty poset with `p` elements,

`(∑_m Ω_(P,γ)(m) x^m) (1 - x)^(p + 1) = A_(P,γ)(x)`,

where `A_(P,γ)` is the `(P, γ)`-Eulerian polynomial (`TauCeti.pPartitionEulerianPolynomial`). For
the empty poset the left side is `1` and the right side is `x`. -/
theorem mk_natCard_isPPartition_mul_one_sub_X_pow [Nonempty P] (R : Type*) [CommRing R]
    (hγ : Injective γ) :
    PowerSeries.mk (fun m => (Nat.card {f : P → Fin m // IsPPartition γ f} : R)) *
        (1 - PowerSeries.X) ^ (Fintype.card P + 1) =
      ((pPartitionEulerianPolynomial γ).map (Int.castRingHom R) : PowerSeries R) := by
  classical
  have hX : PowerSeries.mk (fun m => (Nat.card {f : P → Fin m // IsPPartition γ f} : R)) =
      PowerSeries.X *
        PowerSeries.mk fun m => (Nat.card {f : P → Fin (m + 1) // IsPPartition γ f} : R) := by
    ext (_ | m)
    · simp
    · simp [PowerSeries.coeff_succ_X_mul]
  rw [hX, mul_assoc, mk_natCard_isPPartition_succ_mul_one_sub_X_pow R hγ,
    coe_map_pPartitionEulerianPolynomial]

/-- The order polynomial determines the `(P, γ)`-Eulerian polynomial: injectively labelled posets
with the same order polynomial have equally many linear extensions with each number of descents. -/
theorem pPartitionEulerianPolynomial_eq_of_orderPolynomial_eq {Q L' : Type*} [PartialOrder Q]
    [Fintype Q] [LinearOrder L'] {γ' : Q → L'} (hγ : Injective γ) (hγ' : Injective γ')
    (h : orderPolynomial γ = orderPolynomial γ') :
    pPartitionEulerianPolynomial γ = pPartitionEulerianPolynomial γ' := by
  classical
  have hcard : Fintype.card P = Fintype.card Q := by
    rw [← natDegree_orderPolynomial γ, h, natDegree_orderPolynomial]
  have hval (m : ℕ) : Nat.card {f : P → Fin m // IsPPartition γ f} =
      Nat.card {f : Q → Fin m // IsPPartition γ' f} := by
    rw [← Nat.cast_inj (R := ℚ), ← eval_natCast_orderPolynomial, h, eval_natCast_orderPolynomial]
  have hsum : ∑ w : LinExt P (Fintype.card P), PowerSeries.X ^ #(descentSet (γ ∘ w.val)) =
      ∑ w : LinExt Q (Fintype.card Q), (PowerSeries.X : PowerSeries ℤ) ^
        #(descentSet (γ' ∘ w.val)) := by
    simp only [← mk_natCard_isPPartition_succ_mul_one_sub_X_pow ℤ hγ,
      ← mk_natCard_isPPartition_succ_mul_one_sub_X_pow ℤ hγ', hcard, hval]
  apply Polynomial.map_injective (Int.castRingHom ℤ) Int.cast_injective
  apply Polynomial.coe_injective ℤ
  rw [coe_map_pPartitionEulerianPolynomial, coe_map_pPartitionEulerianPolynomial, hsum]

/-- **The descent numbers of a poset**: all natural labellings, those that are monotone and
injective, have the same `(P, γ)`-Eulerian polynomial. -/
theorem _root_.Monotone.pPartitionEulerianPolynomial_eq {L' : Type*} [LinearOrder L'] {γ' : P → L'}
    (hγ : Monotone γ) (hγ' : Monotone γ') (hinj : Injective γ) (hinj' : Injective γ') :
    pPartitionEulerianPolynomial γ = pPartitionEulerianPolynomial γ' :=
  pPartitionEulerianPolynomial_eq_of_orderPolynomial_eq hinj hinj' (hγ.orderPolynomial_eq hγ')

end Fundamental

end TauCeti
