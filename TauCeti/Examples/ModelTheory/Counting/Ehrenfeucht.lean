/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.Counting.BoundedRank
public import TauCeti.ModelTheory.Counting.Vaught
public import TauCeti.ModelTheory.Infinitary.Theory
public import TauCeti.ModelTheory.Scott.NatPredicate
public import TauCeti.Order.CountableDenseLinearOrder
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Ehrenfeucht's example: a sentence with exactly three countable models

In the language `TauCeti.EhrenfeuchtCounting.ehrenfeuchtLanguage` of a binary relation `≤` and
unary predicates `P n` for `n : ℕ`, the sentence `TauCeti.EhrenfeuchtCounting.ehrenfeuchtSentence`
says that `≤` is a dense linear order without endpoints, that each `P n` holds of exactly one
element `c n`, and that `c n < c (n + 1)`. This is Ehrenfeucht's example of a complete first-order
theory with exactly three countable models, with its constants replaced by unary predicates so that
the language is relational.

A countable model is a countable dense linear order without endpoints together with the strictly
increasing sequence `c`. Two such models are isomorphic exactly when there is an order isomorphism
carrying one sequence to the other, and by the classification of countable dense orders with an
increasing sequence (`Order.exists_orderIso_comp_eq_iff_of_strictMono`) this happens exactly when
the two sequences are both bounded above or both unbounded, and both have a supremum or both do
not. All three combinations allowed by `IsLUB.bddAbove` occur: in `ℚ`, the sequence `n` is
unbounded and the sequence `-1 / (n + 1)` has supremum `0`, and in `ℚ ⊕ₗ ℚ` the sequence of the
`n` in the left copy is bounded by the right copy without a supremum. These three realized
combinations, together with the classification, give exactly three countable models
(`TauCeti.EhrenfeuchtCounting.countableModelCount_ehrenfeuchtSentence`). In particular every
isolating rank is bounded below `ω₁` on its models on `ℕ`.

## Main results

All in the namespace `TauCeti.EhrenfeuchtCounting`:

* `realize_ehrenfeuchtSentence_iff`: in a linear order interpreting `≤`, with `P n` holding exactly
  at `c n`, the sentence holds exactly when the order is dense without endpoints and `c` is
  strictly increasing.
* `nonempty_equiv_iff`: two such models are isomorphic exactly when an order isomorphism carries
  one sequence to the other.
* `nonempty_equiv_iff_of_countable`: two countable models are isomorphic exactly when their
  sequences are both bounded above or both unbounded, and both have a supremum or both do not.
* `countableModelCount_ehrenfeuchtSentence`: exactly three countable models up to isomorphism.
* `hasVaughtDichotomy_ehrenfeuchtSentence` and `hasVaughtCount_ehrenfeuchtSentence`: both forms
  of the Vaught dichotomy hold, through their first alternative.
* `exists_rank_bound_ehrenfeuchtSentence`: every isolating rank is bounded below `ω₁` on the models
  on `ℕ`.

## References

* R. L. Vaught, *Denumerable models of complete theories*, in Infinitistic Methods (1961),
  303–321, where Ehrenfeucht's example is given.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  Chapter 4.
-/

public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set

namespace TauCeti.EhrenfeuchtCounting

open RelationalConfiguration

/-! ### The language and the sentence -/

/-- The language of Ehrenfeucht's example: a unary predicate symbol `P n` for each natural number
`n`, and the binary relation symbol `≤` of `Language.order`. -/
abbrev ehrenfeuchtLanguage : Language := natPredicateLanguage.sum Language.order

/-- The unary predicate symbol `P n` of `ehrenfeuchtLanguage`. -/
abbrev predSymb (n : ℕ) : ehrenfeuchtLanguage.Relations 1 :=
  Sum.inl (NatPredicateRel.pred n)

/-- The first-order sentence saying that `P n` holds of exactly one element. -/
private def existsUniqueSentence (n : ℕ) : ehrenfeuchtLanguage.Sentence :=
  ∃' ((predSymb n).boundedFormula₁ &0 ⊓ ∀' ((predSymb n).boundedFormula₁ &1 ⟹ (&1).bdEqual &0))

/-- The first-order sentence saying that every element satisfying `P n` lies strictly below
every element satisfying `P (n + 1)`. -/
private def predLtSentence (n : ℕ) : ehrenfeuchtLanguage.Sentence :=
  ∀' ∀' ((predSymb n).boundedFormula₁ &0 ⟹ (predSymb (n + 1)).boundedFormula₁ &1 ⟹
    ∼((&1).le &0))

/-- The axioms of dense linear orders without endpoints form a countable theory. -/
private theorem countable_image_toOmega_dlo :
    (BoundedFormula.toOmega '' ehrenfeuchtLanguage.dlo).Countable := by
  simp only [Language.dlo, Language.linearOrderTheory, Language.partialOrderTheory,
    Language.preorderTheory]
  exact ((Set.toFinite _).image _).countable

/-- **Ehrenfeucht's sentence.** The sentence of `L_{ω₁ω}` saying that `≤` is a dense linear order
without endpoints, that each `P n` holds of exactly one element `c n`, and that `c n < c (n + 1)`
for every `n`. -/
noncomputable def ehrenfeuchtSentence : ehrenfeuchtLanguage.Sentenceω :=
  Theoryω.conjunction _ countable_image_toOmega_dlo ⊓
    (.iInf fun n => (existsUniqueSentence n).toInf) ⊓ .iInf fun n => (predLtSentence n).toInf

/-- The language of Ehrenfeucht's example has countably many relation symbols of each arity. -/
instance (n : ℕ) : Countable (ehrenfeuchtLanguage.Relations n) :=
  inferInstanceAs (Countable (natPredicateLanguage.Relations n ⊕ Language.order.Relations n))

variable {M : Type*} [ehrenfeuchtLanguage.Structure M]

/-- The sentence unfolded in an arbitrary structure: the order axioms, the uniqueness of the
element satisfying each `P n`, and the order of these elements. -/
private theorem realize_ehrenfeuchtSentence_iff_aux :
    SentenceInf.Realize ehrenfeuchtSentence M ↔ M ⊨ ehrenfeuchtLanguage.dlo ∧
      (∀ n, ∃! x : M, RelMap (predSymb n) ![x]) ∧
      ∀ n (x y : M), RelMap (predSymb n) ![x] → RelMap (predSymb (n + 1)) ![y] →
        ¬RelMap (leSymb : ehrenfeuchtLanguage.Relations 2) ![y, x] := by
  simp only [ehrenfeuchtSentence, SentenceInf.realize_inf, SentenceInf.realize_iInf,
    Sentence.realize_toInf, Theoryω.realize_conjunction_iff, Theoryω.model_image_toOmega_iff,
    and_assoc]
  refine and_congr_right' (and_congr (forall_congr' fun n => ?_) (forall_congr' fun n => ?_))
  · simp only [existsUniqueSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_rel₁, BoundedFormula.realize_bdEqual, ExistsUnique]
    -- The variables `&0` and `&1` read off the entries of the extended tuples `Fin.snoc _ _`;
    -- unfolding `Fin.snoc` evaluates them at the numerals `0` and `1`.
    simp [Fin.snoc]
  · simp only [predLtSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_rel₁, BoundedFormula.realize_not,
      Term.le, BoundedFormula.realize_rel₂]
    -- As above, `&0` and `&1` read off the entries of `Fin.snoc (Fin.snoc _ x) y`.
    simp [Fin.snoc]

/-- A model of `ehrenfeuchtSentence` is a model of the theory of dense linear orders without
endpoints. -/
theorem model_dlo_of_realize (h : SentenceInf.Realize ehrenfeuchtSentence M) :
    M ⊨ ehrenfeuchtLanguage.dlo :=
  (realize_ehrenfeuchtSentence_iff_aux.1 h).1

/-- In a model of `ehrenfeuchtSentence`, each `P n` holds at exactly one element `c n`. -/
theorem exists_forall_relMap_predSymb_iff_eq (h : SentenceInf.Realize ehrenfeuchtSentence M) :
    ∃ c : ℕ → M, ∀ n x, RelMap (predSymb n) ![x] ↔ x = c n := by
  choose c hc hu using (realize_ehrenfeuchtSentence_iff_aux.1 h).2.1
  exact ⟨c, fun n x => ⟨fun hx => hu n x hx, fun hx => hx ▸ hc n⟩⟩

/-- Every model of `ehrenfeuchtSentence` is linearly ordered by its interpretation of `≤`. -/
theorem exists_linearOrder_orderedStructure (h : SentenceInf.Realize ehrenfeuchtSentence M) :
    ∃ _ : LinearOrder M, ehrenfeuchtLanguage.OrderedStructure M := by
  have := model_dlo_of_realize h
  have := Classical.decRel fun a b : M =>
    RelMap (leSymb : ehrenfeuchtLanguage.Relations 2) ![a, b]
  exact ⟨ehrenfeuchtLanguage.linearOrderOfModels M, inferInstance⟩

section Ordered

variable [LinearOrder M] [ehrenfeuchtLanguage.OrderedStructure M] {c : ℕ → M}

/-- **The models of Ehrenfeucht's sentence.** In a linear order interpreting `≤`, where `P n`
holds exactly at `c n`, the sentence holds exactly when the order is dense without endpoints and
`c` is strictly increasing. -/
theorem realize_ehrenfeuchtSentence_iff (hc : ∀ n x, RelMap (predSymb n) ![x] ↔ x = c n) :
    SentenceInf.Realize ehrenfeuchtSentence M ↔
      DenselyOrdered M ∧ NoMinOrder M ∧ NoMaxOrder M ∧ StrictMono c := by
  have hA : ∀ n, ∃! x : M, RelMap (predSymb n) ![x] :=
    fun n => ⟨c n, (hc n _).2 rfl, fun y hy => (hc n y).1 hy⟩
  have hB : (∀ n (x y : M), RelMap (predSymb n) ![x] → RelMap (predSymb (n + 1)) ![y] →
      ¬RelMap (leSymb : ehrenfeuchtLanguage.Relations 2) ![y, x]) ↔ StrictMono c := by
    simp only [hc, relMap_leSymb, Matrix.cons_val_zero, Matrix.cons_val_one, not_le]
    exact ⟨fun h => strictMono_nat_of_lt_succ fun n => h n _ _ rfl rfl,
      fun h n x y hx hy => hx ▸ hy ▸ h n.lt_succ_self⟩
  have hdlo : M ⊨ ehrenfeuchtLanguage.dlo ↔ DenselyOrdered M ∧ NoMinOrder M ∧ NoMaxOrder M := by
    refine ⟨fun h => ⟨denselyOrdered_of_dlo ehrenfeuchtLanguage M, ?_, ?_⟩,
      fun ⟨_, _, _⟩ => inferInstance⟩
    · have := noBotOrder_of_dlo ehrenfeuchtLanguage M
      exact NoBotOrder.to_noMinOrder M
    · have := noTopOrder_of_dlo ehrenfeuchtLanguage M
      exact NoTopOrder.to_noMaxOrder M
  rw [realize_ehrenfeuchtSentence_iff_aux, hB, hdlo]
  simp only [hA, implies_true, true_and, and_assoc]

variable {N : Type*} [ehrenfeuchtLanguage.Structure N] [LinearOrder N]
  [ehrenfeuchtLanguage.OrderedStructure N] {d : ℕ → N}

/-- If `P n` holds exactly at `c n`, it holds at a tuple of length one exactly when its entry is
`c n`. -/
private theorem relMap_predSymb_iff {α : Type*} [ehrenfeuchtLanguage.Structure α] {c : ℕ → α}
    (hc : ∀ n x, RelMap (predSymb n) ![x] ↔ x = c n) (n : ℕ) (x : Fin 1 → α) :
    RelMap (predSymb n) x ↔ x 0 = c n := by
  have hx : ![x 0] = x := (Matrix.cons_fin_one _ _).trans
    (funext fun i => congrArg x (Fin.fin_one_eq_zero i).symm)
  have h := hc n (x 0)
  rwa [hx] at h

/-- **Isomorphic models.** Two linear orders interpreting `≤`, in which `P n` holds exactly at
`c n`, respectively `d n`, are isomorphic structures exactly when some order isomorphism carries
`c` to `d`. -/
theorem nonempty_equiv_iff (hc : ∀ n x, RelMap (predSymb n) ![x] ↔ x = c n)
    (hd : ∀ n x, RelMap (predSymb n) ![x] ↔ x = d n) :
    Nonempty (M ≃[ehrenfeuchtLanguage] N) ↔ ∃ f : M ≃o N, f ∘ c = d := by
  refine ⟨fun ⟨g⟩ => ?_, fun ⟨f, hf⟩ => ?_⟩
  · -- An isomorphism preserves `≤`, and sends the point satisfying `P n` to such a point.
    have := StrongHomClass.toOrderIsoClass ehrenfeuchtLanguage M N (M ≃[ehrenfeuchtLanguage] N)
    refine ⟨OrderIso.ofClass g, funext fun n => ?_⟩
    have h := g.map_rel (predSymb n) ![c n]
    rw [relMap_predSymb_iff hd, relMap_predSymb_iff hc] at h
    exact h.2 rfl
  · -- An order isomorphism carrying `c` to `d` preserves `≤` and every `P n`.
    refine ⟨{ f.toEquiv with
      map_fun' := fun {n} F => isEmptyElim F
      map_rel' := fun {n} R x => ?_ }⟩
    rcases R with R | R
    · cases R with
      | pred k =>
        refine (relMap_predSymb_iff hd k _).trans (Iff.trans ?_ (relMap_predSymb_iff hc k x).symm)
        exact ⟨fun h => f.injective (h.trans (congrFun hf k).symm),
          fun h => (congrArg f h).trans (congrFun hf k)⟩
    · cases R with
      | le =>
        exact (relMap_leSymb (L := ehrenfeuchtLanguage) _).trans
          (f.le_iff_le.trans (relMap_leSymb (L := ehrenfeuchtLanguage) x).symm)

/-- **The classification of countable models.** Two countable models of `ehrenfeuchtSentence`,
in which `P n` holds exactly at `c n`, respectively `d n`, are isomorphic exactly when `c` and `d`
are both bounded above or both unbounded, and both have a supremum or both do not. -/
theorem nonempty_equiv_iff_of_countable [Countable M] [Countable N]
    (hM : SentenceInf.Realize ehrenfeuchtSentence M)
    (hN : SentenceInf.Realize ehrenfeuchtSentence N)
    (hc : ∀ n x, RelMap (predSymb n) ![x] ↔ x = c n)
    (hd : ∀ n x, RelMap (predSymb n) ![x] ↔ x = d n) :
    Nonempty (M ≃[ehrenfeuchtLanguage] N) ↔
      (BddAbove (range c) ↔ BddAbove (range d)) ∧
        ((∃ a, IsLUB (range c) a) ↔ ∃ b, IsLUB (range d) b) := by
  obtain ⟨_, _, _, hcm⟩ := (realize_ehrenfeuchtSentence_iff hc).1 hM
  obtain ⟨_, _, _, hdm⟩ := (realize_ehrenfeuchtSentence_iff hd).1 hN
  rw [nonempty_equiv_iff hc hd, Order.exists_orderIso_comp_eq_iff_of_strictMono hcm hdm]

end Ordered

/-! ### Three models -/

section Models

variable {α : Type*} [LinearOrder α]

/-- The structure on a linear order `α` with a sequence `c`: `≤` is the order of `α`, and `P n`
holds exactly at `c n`. -/
@[instance_reducible]
def ehrenfeuchtStructure (c : ℕ → α) : ehrenfeuchtLanguage.Structure α where
  RelMap
    | .inl (.pred n) => fun x => x 0 = c n
    | .inr .le => fun x => x 0 ≤ x 1

/-- In `ehrenfeuchtStructure c`, the predicate `P n` holds exactly at `c n`. -/
theorem relMap_predSymb_ehrenfeuchtStructure (c : ℕ → α) (n : ℕ) (x : α) :
    letI := ehrenfeuchtStructure c
    RelMap (predSymb n) ![x] ↔ x = c n :=
  Iff.rfl

/-- In `ehrenfeuchtStructure c`, the symbol `≤` is interpreted as the order of `α`. -/
theorem orderedStructure_ehrenfeuchtStructure (c : ℕ → α) :
    letI := ehrenfeuchtStructure c
    ehrenfeuchtLanguage.OrderedStructure α :=
  letI := ehrenfeuchtStructure c
  ⟨fun _ => Iff.rfl⟩

/-- A dense linear order without endpoints with a strictly increasing sequence is a model of
`ehrenfeuchtSentence`. -/
theorem realize_ehrenfeuchtSentence_ehrenfeuchtStructure [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] {c : ℕ → α} (hc : StrictMono c) :
    letI := ehrenfeuchtStructure c
    SentenceInf.Realize ehrenfeuchtSentence α :=
  letI := ehrenfeuchtStructure c
  haveI := orderedStructure_ehrenfeuchtStructure c
  (realize_ehrenfeuchtSentence_iff (relMap_predSymb_ehrenfeuchtStructure c)).2
    ⟨inferInstance, inferInstance, inferInstance, hc⟩

/-- The sequence `-1 / (n + 1)` in `ℚ`. -/
private noncomputable def negInvSucc (n : ℕ) : ℚ := -((n : ℚ) + 1)⁻¹

private theorem strictMono_negInvSucc : StrictMono negInvSucc := fun m n h => by
  simp only [negInvSucc, neg_lt_neg_iff]
  exact inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.succ_lt_succ h)

/-- The sequence `-1 / (n + 1)` in `ℚ` has supremum `0`. -/
private theorem isLUB_range_negInvSucc : IsLUB (range negInvSucc) 0 := by
  refine ⟨?_, fun b hb => not_lt.1 fun hb0 => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact neg_nonpos.2 (inv_nonneg.2 (by positivity))
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hb0)
    rw [one_div] at hn
    exact (lt_neg.1 hn).not_ge (hb ⟨n, rfl⟩)

/-- The sequence of the `n` in the left copy of `ℚ ⊕ₗ ℚ`. -/
private def inlNat (n : ℕ) : ℚ ⊕ₗ ℚ := toLex (.inl n)

private theorem strictMono_inlNat : StrictMono inlNat := fun _ _ h =>
  Sum.Lex.inl_lt_inl_iff.2 (by exact_mod_cast h)

/-- The sequence of the `n` in the left copy of `ℚ ⊕ₗ ℚ` is bounded by the right copy. -/
private theorem bddAbove_range_inlNat : BddAbove (range inlNat) :=
  ⟨toLex (.inr 0), by rintro _ ⟨n, rfl⟩; exact Sum.Lex.inl_le_inr _ _⟩

/-- The sequence of the `n` in the left copy of `ℚ ⊕ₗ ℚ` has no supremum: the left copy has no
upper bound of it, and the right copy has no least element. -/
private theorem not_exists_isLUB_range_inlNat : ¬∃ a, IsLUB (range inlNat) a := by
  rintro ⟨a, ha⟩
  cases a with
  | h a =>
  cases a with
  | inl q =>
    obtain ⟨n, hn⟩ := exists_nat_gt q
    exact (Sum.Lex.inl_le_inl_iff.1 (ha.1 ⟨n, rfl⟩)).not_gt hn
  | inr q =>
    have hub : toLex (.inr (q - 1)) ∈ upperBounds (range inlNat) := by
      rintro _ ⟨n, rfl⟩
      exact Sum.Lex.inl_le_inr _ _
    exact (Sum.Lex.inr_lt_inr_iff.2 (sub_one_lt q)).not_ge (ha.2 hub)

end Models

/-! ### Counting the models -/

/-- The class of the countable model `ehrenfeuchtStructure a` of `ehrenfeuchtSentence`. -/
private noncomputable def refClass {α : Type} [LinearOrder α] [Countable α] [DenselyOrdered α]
    [NoMinOrder α] [NoMaxOrder α] (a : ℕ → α) (ha : StrictMono a) :
    CountableModelClasses ehrenfeuchtSentence :=
  letI := ehrenfeuchtStructure a
  classOf ehrenfeuchtSentence (realize_ehrenfeuchtSentence_ehrenfeuchtStructure ha)

/-- The class of `ehrenfeuchtStructure a` is that of a countable model whose sequence `c` is
bounded above exactly when `a` is, and has a supremum exactly when `a` has. -/
private theorem refClass_eq_classOf_iff {α : Type} [LinearOrder α] [Countable α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] {a : ℕ → α} (ha : StrictMono a)
    {M : Type*} [ehrenfeuchtLanguage.Structure M] [LinearOrder M]
    [ehrenfeuchtLanguage.OrderedStructure M] [Countable M]
    (hM : SentenceInf.Realize ehrenfeuchtSentence M) {c : ℕ → M}
    (hc : ∀ n x, RelMap (predSymb n) ![x] ↔ x = c n) :
    refClass a ha = classOf ehrenfeuchtSentence hM ↔
      (BddAbove (range a) ↔ BddAbove (range c)) ∧
        ((∃ x, IsLUB (range a) x) ↔ ∃ y, IsLUB (range c) y) :=
  letI := ehrenfeuchtStructure a
  haveI := orderedStructure_ehrenfeuchtStructure a
  (classOf_eq_classOf_iff (realize_ehrenfeuchtSentence_ehrenfeuchtStructure ha) hM).trans
    (nonempty_equiv_iff_of_countable (realize_ehrenfeuchtSentence_ehrenfeuchtStructure ha) hM
      (relMap_predSymb_ehrenfeuchtStructure a) hc)

/-- The classes of two models `ehrenfeuchtStructure a` and `ehrenfeuchtStructure b` agree exactly
when `a` and `b` are both bounded above or both unbounded, and both have a supremum or both do
not. -/
private theorem refClass_eq_refClass_iff {α β : Type} [LinearOrder α] [Countable α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [LinearOrder β] [Countable β]
    [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β] {a : ℕ → α} {b : ℕ → β}
    (ha : StrictMono a) (hb : StrictMono b) :
    refClass a ha = refClass b hb ↔ (BddAbove (range a) ↔ BddAbove (range b)) ∧
      ((∃ x, IsLUB (range a) x) ↔ ∃ y, IsLUB (range b) y) :=
  letI := ehrenfeuchtStructure b
  haveI := orderedStructure_ehrenfeuchtStructure b
  refClass_eq_classOf_iff ha (realize_ehrenfeuchtSentence_ehrenfeuchtStructure hb)
    (relMap_predSymb_ehrenfeuchtStructure b)

/-- **Ehrenfeucht's sentence has exactly three countable models.** Up to isomorphism, they are the
countable dense linear orders without endpoints with an unbounded increasing sequence, with a
bounded one that has a supremum, and with a bounded one that has none. -/
theorem countableModelCount_ehrenfeuchtSentence :
    countableModelCount ehrenfeuchtSentence = 3 := by
  classical
  have : Countable (ℚ ⊕ₗ ℚ) := inferInstanceAs (Countable (ℚ ⊕ ℚ))
  have h₁ : StrictMono ((↑) : ℕ → ℚ) := Nat.strictMono_cast
  have hb₁ : ¬BddAbove (range ((↑) : ℕ → ℚ)) :=
    Filter.not_bddAbove_of_tendsto_atTop tendsto_natCast_atTop_atTop
  have hl₁ : ¬∃ x, IsLUB (range ((↑) : ℕ → ℚ)) x := fun ⟨_, hx⟩ => hb₁ hx.bddAbove
  have hb₂ : BddAbove (range negInvSucc) := isLUB_range_negInvSucc.bddAbove
  have hl₂ : ∃ x, IsLUB (range negInvSucc) x := ⟨0, isLUB_range_negInvSucc⟩
  -- Every class is the class of one of the three reference models.
  have hcover (q : CountableModelClasses ehrenfeuchtSentence) :
      q = refClass _ h₁ ∨ q = refClass _ strictMono_negInvSucc ∨
        q = refClass _ strictMono_inlNat := by
    obtain ⟨M, _, _, hM, rfl⟩ : ∃ (M : Type) (_ : ehrenfeuchtLanguage.Structure M)
        (_ : Countable M) (hM : SentenceInf.Realize ehrenfeuchtSentence M),
        classOf ehrenfeuchtSentence hM = q := classOf_surjective q
    obtain ⟨_, _⟩ := exists_linearOrder_orderedStructure hM
    obtain ⟨c, hc⟩ := exists_forall_relMap_predSymb_iff_eq hM
    simp only [eq_comm (a := classOf _ hM), refClass_eq_classOf_iff _ hM hc,
      iff_false_intro hb₁, iff_false_intro hl₁, iff_true_intro hb₂,
      iff_true_intro hl₂, iff_true_intro bddAbove_range_inlNat,
      iff_false_intro not_exists_isLUB_range_inlNat, false_iff, true_iff]
    by_cases hb : BddAbove (range c)
    · by_cases hl : ∃ y, IsLUB (range c) y
      · exact .inr (.inl ⟨hb, hl⟩)
      · exact .inr (.inr ⟨hb, hl⟩)
    · exact .inl ⟨hb, fun ⟨_, hy⟩ => hb hy.bddAbove⟩
  rw [countableModelCount_def]
  refine mk_eq_nat_iff_finset.2
    ⟨{refClass _ h₁, refClass _ strictMono_negInvSucc, refClass _ strictMono_inlNat}, ?_,
      Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩⟩
  · ext q
    simpa using hcover q
  all_goals
    simp only [ne_eq, refClass_eq_refClass_iff, iff_false_intro hb₁,
      iff_true_intro hb₂, iff_true_intro bddAbove_range_inlNat, iff_false_intro hl₁,
      iff_true_intro hl₂, iff_false_intro not_exists_isLUB_range_inlNat]
    simp

/-- Ehrenfeucht's sentence has no perfect set of pairwise non-isomorphic countable models. -/
theorem not_hasPerfectlyManyCountableModels_ehrenfeuchtSentence :
    ¬HasPerfectlyManyCountableModels ehrenfeuchtSentence :=
  not_hasPerfectlyManyCountableModels_of_lt_continuum
    (countableModelCount_ehrenfeuchtSentence ▸ nat_lt_continuum 3)

/-- Ehrenfeucht's sentence satisfies the perfect-set form of the Vaught dichotomy through its
first alternative: it has at most `ℵ₀` countable models. -/
theorem hasVaughtDichotomy_ehrenfeuchtSentence : HasVaughtDichotomy ehrenfeuchtSentence :=
  hasVaughtDichotomy_iff.2 (.inl (countableModelCount_ehrenfeuchtSentence.trans_le
    natCast_lt_aleph0.le))

/-- Ehrenfeucht's sentence satisfies the cardinal form of the Vaught dichotomy through its first
alternative: it has at most `ℵ₀` countable models. -/
theorem hasVaughtCount_ehrenfeuchtSentence : HasVaughtCount ehrenfeuchtSentence :=
  hasVaughtCount_iff.2 (.inl (countableModelCount_ehrenfeuchtSentence.trans_le
    natCast_lt_aleph0.le))

/-- **Every isolating rank is bounded on Ehrenfeucht's sentence.** Having three countable models,
the sentence has every isolating rank bounded strictly below `ω₁` on its models on `ℕ`. -/
theorem exists_rank_bound_ehrenfeuchtSentence {ρ : RelationalConfiguration ehrenfeuchtLanguage ℕ →
    Ordinal.{0}} (hρ : IsIsolatingRank ρ) :
    ∃ β < Ordinal.omega 1, ∀ c ∈ modelsOf (V := ℕ) ehrenfeuchtSentence, ρ c < β :=
  exists_rank_bound_of_countableModelCount_le_aleph0 hρ.iso_invariant hρ.lt_omega_one
    (countableModelCount_ehrenfeuchtSentence.trans_le natCast_lt_aleph0.le)

end TauCeti.EhrenfeuchtCounting
