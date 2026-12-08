/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.LanguageMap
public import TauCeti.ModelTheory.Infinitary.Subst.Closed

/-!
# One step of the Skolem tower

For a set `Γ` of `Lω₁ω` formulas in bound positions, the **Skolem language** `skolemLanguage Γ` has
one `n`-ary function symbol `f_ψ` for each formula `ψ ∈ Γ` of arity `n + 1`, and no relation
symbols. The last bound position of `ψ` is the witnessed variable. When `Γ` is countable, so are the
new symbols.

In the sum `L.sum (skolemLanguage Γ)`, the **witness formula** of `ψ` is
`∃y ψ(xs, y) → ψ(xs, f_ψ(xs))` in the bound tuple `xs`, of arity `n`, and the **witness axiom** is
its universal closure. A structure satisfies the witness axiom exactly when `f_ψ` supplies a
witness at every tuple where one exists. For `n = 0`, the symbol `f_ψ` is a constant, and the
witness axiom says that the constant witnesses `∃y ψ(y)` when that holds.

Every nonempty `L`-structure expands to one satisfying all the witness axioms, by choosing a
witness for each symbol at each tuple where one exists. Different choices are legitimate, so the
expansion is not an instance.

This is one successor step `L_k ↦ L_{k+1}` of the countable Skolem tower.

## Main definitions

* `FirstOrder.Language.skolemLanguage Γ`: the Skolem symbols of a set of formulas.
* `FirstOrder.Language.skolemWitnessFormula f`: the witness formula of a Skolem symbol.
* `FirstOrder.Language.skolemWitnessAxiom f`: its universal closure, a sentence.

## Main results

* `FirstOrder.Language.countable_functions_skolemLanguage`: the Skolem symbols of a countable set of
  formulas are countable.
* `FirstOrder.Language.realize_skolemWitnessFormula` and
  `FirstOrder.Language.realize_skolemWitnessAxiom`: the witness axiom holds exactly when the Skolem
  function supplies a witness wherever one exists.
* `FirstOrder.Language.exists_skolemLanguage_structure_realize_skolemWitnessAxiom`: every nonempty
  `L`-structure expands to a model of all the witness axioms.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, Lecture Notes in Logic 46, Cambridge
  University Press, 2016, Exercise 1.24 and the proof of Theorem 5.2.
* The shape of the Skolem language follows Mathlib's `FirstOrder.Language.skolem₁`
  (`Mathlib/ModelTheory/Skolem.lean`), restricted to a set of formulas.
* Adapted from `cameronfreer/infinitary-logic` at commit
  `518a366cba97b1ae8c4dc64a297a396939bc3e0b`, `InfinitaryLogic/Methods/LocalSkolem.lean` and
  `InfinitaryLogic/Methods/LocalTower.lean`.
* Divergences from that source: the language is stated for arbitrary universes; the witness
  formula is the full implication `∃y ψ(xs, y) → ψ(xs, f(xs))`, built with `substBounds`, rather
  than its substituted body; the Hilbert-choice structure becomes an existence theorem rather than
  an instance.
-/

public section

universe u v w

namespace FirstOrder.Language

open Structure

variable {L : Language.{u, v}}

/-- The **Skolem language** of a set `Γ` of `Lω₁ω` formulas in bound positions: one `n`-ary
function symbol for each formula of `Γ` of arity `n + 1`, witnessing its last bound position, and
no relation symbols. -/
@[expose]
def skolemLanguage (Γ : Set (Σ n, L.BoundedFormulaω Empty n)) : Language.{max u v, 0} where
  Functions n :=
    {ψ : L.BoundedFormulaω Empty (n + 1) // (⟨n + 1, ψ⟩ : Σ m, L.BoundedFormulaω Empty m) ∈ Γ}
  Relations _ := Empty

variable {Γ : Set (Σ n, L.BoundedFormulaω Empty n)}

/-- The Skolem language has no relation symbols. -/
instance isAlgebraic_skolemLanguage : (skolemLanguage Γ).IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The `n`-ary Skolem symbols are the formulas of `Γ` of arity `n + 1`. -/
theorem skolemLanguage_functions (n : ℕ) :
    (skolemLanguage Γ).Functions n =
      {ψ : L.BoundedFormulaω Empty (n + 1) // (⟨n + 1, ψ⟩ : Σ m, L.BoundedFormulaω Empty m) ∈ Γ} :=
  (rfl)

/-- The Skolem language has no relation symbols. -/
theorem skolemLanguage_relations (n : ℕ) : (skolemLanguage Γ).Relations n = Empty :=
  (rfl)

/-- The **countability** of the Skolem symbols: a countable set of formulas has countably many
Skolem symbols. -/
theorem countable_functions_skolemLanguage (hΓ : Γ.Countable) :
    Countable (Σ n, (skolemLanguage Γ).Functions n) := by
  have : Countable Γ := hΓ.to_subtype
  refine Function.Injective.countable
    (f := fun f : Σ n, (skolemLanguage Γ).Functions n =>
      (⟨⟨f.1 + 1, f.2.val⟩, f.2.property⟩ : Γ)) ?_
  rintro ⟨n, f⟩ ⟨m, g⟩ h
  simp only [Subtype.mk.injEq, Sigma.mk.injEq, Nat.add_right_cancel_iff] at h
  obtain ⟨rfl, h⟩ := h
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq h)))

/-- The term `f(x₀, …, x_{n-1})` of a Skolem symbol applied to the bound variables. -/
def skolemTerm {n : ℕ} (f : (skolemLanguage Γ).Functions n) :
    (L.sum (skolemLanguage Γ)).Term (Empty ⊕ Fin n) :=
  Term.func (Sum.inr f : (L.sum (skolemLanguage Γ)).Functions n) fun i => Term.var (Sum.inr i)

/-- Unfolding lemma for `skolemTerm`. -/
theorem skolemTerm_def {n : ℕ} (f : (skolemLanguage Γ).Functions n) :
    skolemTerm f =
      Term.func (Sum.inr f : (L.sum (skolemLanguage Γ)).Functions n)
        fun i => Term.var (Sum.inr i) :=
  (rfl)

/-- The **witness formula** of a Skolem symbol `f` for `ψ ∈ Γ` of arity `n + 1`: the arity-`n`
formula `∃y ψ(xs, y) → ψ(xs, f(xs))` of `L.sum (skolemLanguage Γ)`, in the bound tuple `xs`. -/
def skolemWitnessFormula {n : ℕ} (f : (skolemLanguage Γ).Functions n) :
    (L.sum (skolemLanguage Γ)).BoundedFormulaω Empty n :=
  let ψ := LHom.sumInl.onBoundedFormulaInf f.val
  ψ.ex.imp (ψ.substBounds (Fin.lastCases (skolemTerm f) fun i => Term.var (Sum.inr i)))

/-- Unfolding lemma for `skolemWitnessFormula`. -/
theorem skolemWitnessFormula_def {n : ℕ} (f : (skolemLanguage Γ).Functions n) :
    skolemWitnessFormula f =
      (LHom.sumInl.onBoundedFormulaInf f.val).ex.imp
        ((LHom.sumInl.onBoundedFormulaInf f.val).substBounds
          (Fin.lastCases (skolemTerm f) fun i => Term.var (Sum.inr i))) :=
  (rfl)

/-- The **witness axiom** of a Skolem symbol: the universal closure of its witness formula. -/
def skolemWitnessAxiom {n : ℕ} (f : (skolemLanguage Γ).Functions n) :
    (L.sum (skolemLanguage Γ)).Sentenceω :=
  (skolemWitnessFormula f).alls

/-- Unfolding lemma for `skolemWitnessAxiom`. -/
theorem skolemWitnessAxiom_def {n : ℕ} (f : (skolemLanguage Γ).Functions n) :
    skolemWitnessAxiom f = (skolemWitnessFormula f).alls :=
  (rfl)

variable {M : Type w} [L.Structure M] [(skolemLanguage Γ).Structure M]

/-- The Skolem term `f(xs)` evaluates to the Skolem function at `xs`. -/
@[simp]
theorem realize_skolemTerm {n : ℕ} (f : (skolemLanguage Γ).Functions n) (v : Empty → M)
    (xs : Fin n → M) : (skolemTerm f).realize (Sum.elim v xs) = funMap f xs :=
  (rfl)

/-- The witness formula holds at a tuple exactly when the Skolem function supplies a witness there,
if one exists. -/
@[simp]
theorem realize_skolemWitnessFormula {n : ℕ} (f : (skolemLanguage Γ).Functions n) (v : Empty → M)
    (xs : Fin n → M) :
    (skolemWitnessFormula f).Realize v xs ↔
      ((∃ y, f.val.Realize v (Fin.snoc xs y)) → f.val.Realize v (Fin.snoc xs (funMap f xs))) := by
  have hσ : (fun i : Fin (n + 1) =>
      (Fin.lastCases (skolemTerm f) (fun i => Term.var (Sum.inr i)) i :
        (L.sum (skolemLanguage Γ)).Term (Empty ⊕ Fin n)).realize (Sum.elim v xs)) =
      Fin.snoc xs (funMap f xs) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  simp only [skolemWitnessFormula_def, BoundedFormulaInf.realize_imp, BoundedFormulaInf.realize_ex,
    BoundedFormulaInf.realize_substBounds, hσ, LHom.realize_onBoundedFormulaInf]

/-- **The witness axiom.** A structure satisfies the witness axiom of `f` exactly when, at every
tuple where the formula `ψ` of `f` has a witness, the Skolem function supplies one. -/
@[simp]
theorem realize_skolemWitnessAxiom {n : ℕ} (f : (skolemLanguage Γ).Functions n) :
    SentenceInf.Realize (skolemWitnessAxiom f) M ↔ ∀ xs : Fin n → M,
      (∃ y, f.val.Realize Empty.elim (Fin.snoc xs y)) →
        f.val.Realize Empty.elim (Fin.snoc xs (funMap f xs)) := by
  simp only [skolemWitnessAxiom_def, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_alls, realize_skolemWitnessFormula]

omit [(skolemLanguage Γ).Structure M] in
/-- **The Skolem expansion.** A nonempty `L`-structure expands to `L.sum (skolemLanguage Γ)` so that
every witness axiom holds: interpret each Skolem symbol, at each tuple, by a witness for its formula
when there is one, and arbitrarily otherwise. The expansion keeps the `L`-structure, extending it
along `LHom.sumInl`. -/
theorem exists_skolemLanguage_structure_realize_skolemWitnessAxiom [Nonempty M] :
    ∃ S : (skolemLanguage Γ).Structure M, ∀ ⦃n : ℕ⦄ (f : (skolemLanguage Γ).Functions n),
      letI := S
      SentenceInf.Realize (skolemWitnessAxiom f) M := by
  let S : (skolemLanguage Γ).Structure M :=
    ⟨fun f xs => Classical.epsilon fun y => f.val.Realize Empty.elim (Fin.snoc xs y),
      fun r => isEmptyElim r⟩
  refine ⟨S, fun n f => ?_⟩
  rw [realize_skolemWitnessAxiom]
  exact fun _ h => Classical.epsilon_spec h

/-! ### The successor family -/

variable (Γ) in
/-- The **seed** of the successor family: the images of the formulas of `Γ` along `LHom.sumInl`,
and the witness axioms of the Skolem symbols of `Γ`. -/
def skolemSuccSeed : Set (Σ n, (L.sum (skolemLanguage Γ)).BoundedFormulaω Empty n) :=
  (fun p => (⟨p.1, LHom.sumInl.onBoundedFormulaInf p.2⟩ :
      Σ n, (L.sum (skolemLanguage Γ)).BoundedFormulaω Empty n)) '' Γ ∪
    Set.range fun f : Σ n, (skolemLanguage Γ).Functions n =>
      (⟨0, skolemWitnessAxiom f.2⟩ : Σ n, (L.sum (skolemLanguage Γ)).BoundedFormulaω Empty n)

variable (Γ) in
/-- The **successor family** of `Γ` in the Skolem tower: the negation-substitution closure of the
fragment generated by the seed, that is, its closure under components, negation and substitution
of `L.sum (skolemLanguage Γ)`-terms for bound positions. -/
def skolemSuccFragment : Fragment (L.sum (skolemLanguage Γ)) :=
  Fragment.negationSubstClosure (Fragment.generated (skolemSuccSeed Γ))

/-- The seed lies in the successor family. -/
theorem skolemSuccSeed_subset_skolemSuccFragment :
    skolemSuccSeed Γ ⊆ skolemSuccFragment Γ := fun _ hp =>
  Fragment.negationSubstClosure.le_closure _ (Fragment.subset_generated _ hp)

/-- The image of each formula of `Γ` belongs to the successor family. -/
theorem onBoundedFormulaInf_mem_skolemSuccFragment {n : ℕ} {ψ : L.BoundedFormulaω Empty n}
    (hψ : (⟨n, ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ Γ) :
    (⟨n, LHom.sumInl.onBoundedFormulaInf ψ⟩ :
      Σ n, (L.sum (skolemLanguage Γ)).BoundedFormulaω Empty n) ∈ skolemSuccFragment Γ :=
  skolemSuccSeed_subset_skolemSuccFragment (Or.inl ⟨_, hψ, rfl⟩)

/-- The witness axiom of each Skolem symbol, a sentence, belongs to the successor family. -/
theorem skolemWitnessAxiom_mem_skolemSuccFragment {n : ℕ} (f : (skolemLanguage Γ).Functions n) :
    (⟨0, skolemWitnessAxiom f⟩ : Σ n, (L.sum (skolemLanguage Γ)).BoundedFormulaω Empty n) ∈
      skolemSuccFragment Γ :=
  skolemSuccSeed_subset_skolemSuccFragment (Or.inr ⟨⟨n, f⟩, rfl⟩)

/-- The witness formula of each Skolem symbol, the open body of its witness axiom, belongs to the
successor family: it is recovered from the axiom by component closure. -/
theorem skolemWitnessFormula_mem_skolemSuccFragment {n : ℕ}
    (f : (skolemLanguage Γ).Functions n) :
    (⟨n, skolemWitnessFormula f⟩ : Σ n, (L.sum (skolemLanguage Γ)).BoundedFormulaω Empty n) ∈
      skolemSuccFragment Γ :=
  Fragment.mem_of_alls_mem _ (by
    simpa only [skolemWitnessAxiom_def] using skolemWitnessAxiom_mem_skolemSuccFragment f)

variable (Γ) in
/-- The successor family is negation-closed. -/
theorem negationClosed_skolemSuccFragment : (skolemSuccFragment Γ).NegationClosed :=
  Fragment.negationClosed_negationSubstClosure _

variable (Γ) in
/-- The successor family is closed under substitution of terms for bound positions, and so under
relabelling of bound positions. -/
theorem substClosed_skolemSuccFragment : (skolemSuccFragment Γ).SubstClosed :=
  Fragment.substClosed_negationSubstClosure _

/-- **Countability of the successor family.** Over a language with countably many function symbols,
the successor family of a countable set of formulas is countable. The function symbols of `L`
enter through the terms substituted for bound positions. -/
theorem countable_skolemSuccFragment [Countable (Σ l, L.Functions l)] (hΓ : Γ.Countable) :
    ((skolemSuccFragment Γ : Fragment (L.sum (skolemLanguage Γ))) :
      Set (Σ n, (L.sum (skolemLanguage Γ)).BoundedFormulaω Empty n)).Countable := by
  have := countable_functions_skolemLanguage hΓ
  have : Countable (Σ l, (L.sum (skolemLanguage Γ)).Functions l) :=
    (Equiv.sigmaSumDistrib (fun l => L.Functions l)
      (fun l => (skolemLanguage Γ).Functions l)).injective.countable
  exact Fragment.negationSubstClosure_countable
    (Fragment.generated_countable ((hΓ.image _).union (Set.countable_range _)))

end FirstOrder.Language
