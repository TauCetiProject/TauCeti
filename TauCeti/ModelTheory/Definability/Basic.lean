/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.ModelTheory.Definability
public import Mathlib.Order.WithBot
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.MeasureTheory.SetAlgebra

/-!
# Closure properties of definable sets

Mathlib's `Set.Definable.exists_of_finite` and `Set.Definable.forall_of_finite` quantify a
definable set of tuples `Sum.elim v u` over the whole block `u` of extra variables. This file
records the forms used when a definable set is built up by hand, one quantifier at a time: a
predicate `p v x` of a tuple `v` and one more element `x` is definable as a set of tuples indexed
by `α ⊕ Unit`, and then the sets `{v | ∃ x, p v x}` and `{v | ∀ x, p v x}` are definable. A
definable predicate of this form also stays definable when its extra variable is fixed to a
parameter `a ∈ A`. Implication and equivalence of definable predicates are definable as well, as
the corresponding Boolean combinations of sets.

The definable subsets of `α → M` with parameters in `A` form an algebra of sets. If a strict order
`<` on `M` is definable, then so is the comparison `f v < g v` of two definable functions, and, with
parameters from `M`, the condition that `f v` lies in a given finite union of points and open
intervals.

## Main declarations

* `Set.isSetAlgebra_setOf_definable`: the definable sets form an algebra of sets.
* `Set.Definable.ofPred_exists`, `Set.Definable.ofPred_forall`: existential and universal
  quantification of one variable.
* `Set.Definable.ofPred_const`: fixing one variable to a parameter.
* `Set.Definable.ofPred_imp`, `Set.Definable.ofPred_iff`: implication and equivalence of
  definable predicates.
* `Set.definableFun_iff_definable_setOf_eq_tail`: a function of `n` variables is definable exactly
  when its graph, read in `n + 1` variables with the value as coordinate `0`, is definable.
* `Set.definable_withConstants_iff`, `Set.definable_withConstants_univ_iff`: adding constants
  interpreted in the parameter set (or in `M`, when all parameters are allowed) does not change
  definability.
* `Set.definableFun_term_realize`, `Set.definable_setOf_realize`: substituting definable functions
  into terms and formulas of another language whose function (and, for formulas, relation) symbols
  are interpreted by definable functions and sets yields definable functions and sets.
* `Set.Definable.of_definable_symbols`: definability transfers from any language whose function
  and relation symbols are interpreted by definable functions and sets.
* `Set.DefinableFun.ofPred_lt`: comparison of two definable functions in a definable order.
* `Set.DefinableFun.definable_setOf_mem_or_exists_lt_lt`: the preimage of a finite union of points
  and open intervals under a definable function.
* `Set.not_definable_lt_empty`: in the empty language, the strict order of an infinite linear order
  is not definable with parameters.
-/

public section

namespace Set

open FirstOrder Language

variable {M : Type*} {L : FirstOrder.Language} [L.Structure M] {A : Set M} {α : Type*}

variable (L A α) in
/-- The subsets of `α → M` definable with parameters in `A` form an algebra of sets. -/
theorem isSetAlgebra_setOf_definable :
    MeasureTheory.IsSetAlgebra {s : Set (α → M) | A.Definable L s} where
  empty_mem := definable_empty
  compl_mem _ hs := hs.compl
  union_mem _ _ hs ht := hs.union ht

/-- The set where one definable predicate implies another is definable. -/
theorem Definable.ofPred_imp {p q : (α → M) → Prop} (hp : A.Definable L {v | p v})
    (hq : A.Definable L {v | q v}) : A.Definable L {v | p v → q v} := by
  convert hp.compl.union hq using 1
  ext v
  simp [imp_iff_not_or]

/-- The set where two definable predicates are equivalent is definable. -/
theorem Definable.ofPred_iff {p q : (α → M) → Prop} (hp : A.Definable L {v | p v})
    (hq : A.Definable L {v | q v}) : A.Definable L {v | p v ↔ q v} := by
  convert (hp.ofPred_imp hq).inter (hq.ofPred_imp hp) using 1
  ext v
  simp [iff_def]

variable {p : (α → M) → M → Prop}

/-- Existential quantification of one variable preserves definability: if `p v x` is definable as
a set of tuples indexed by `α ⊕ Unit`, with `x` the last entry, then `{v | ∃ x, p v x}` is
definable. -/
theorem Definable.ofPred_exists
    (h : A.Definable L {w : α ⊕ Unit → M | p (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    A.Definable L {v | ∃ x, p v x} := by
  convert h.exists_of_finite using 1
  ext v
  simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩, fun ⟨u, hu⟩ ↦ ⟨u (), hu⟩⟩

/-- Universal quantification of one variable preserves definability: if `p v x` is definable as a
set of tuples indexed by `α ⊕ Unit`, with `x` the last entry, then `{v | ∀ x, p v x}` is
definable. -/
theorem Definable.ofPred_forall
    (h : A.Definable L {w : α ⊕ Unit → M | p (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    A.Definable L {v | ∀ x, p v x} := by
  convert h.forall_of_finite using 1
  ext v
  simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun h u ↦ h (u ()), fun h x ↦ h fun _ ↦ x⟩

/-- Fixing one variable to a parameter preserves definability: if `p v x` is definable as a set
of tuples indexed by `α ⊕ Unit`, with `x` the last entry, then `{v | p v a}` is definable for
each parameter `a ∈ A`. -/
theorem Definable.ofPred_const
    (h : A.Definable L {w : α ⊕ Unit → M | p (w ∘ Sum.inl) (w (Sum.inr ()))}) {a : M}
    (ha : a ∈ A) : A.Definable L {v | p v a} := by
  have h' : A.Definable L {w : α ⊕ Unit → M |
      w (Sum.inr ()) = a ∧ p (w ∘ Sum.inl) (w (Sum.inr ()))} :=
    ((DefinableFun.proj L (A := A) (i := Sum.inr ())).ofPred_eq_const ha).inter h
  simpa using h'.ofPred_exists (p := fun v x ↦ x = a ∧ p v x)

/-- A function `f : Mⁿ → M` is definable exactly when its graph, read as a subset of `Mⁿ⁺¹` with the
value as coordinate `0`, is definable. -/
theorem definableFun_iff_definable_setOf_eq_tail {n : ℕ} {f : (Fin n → M) → M} :
    A.DefinableFun L f ↔ A.Definable L {z : Fin (n + 1) → M | z 0 = f (Fin.tail z)} := by
  -- The two graphs differ by the identification `Fin (n + 1) ≃ Option (Fin n)`.
  rw [DefinableFun]
  constructor <;> intro h
  · convert h.preimage_comp (finSuccEquiv n).symm using 1
    ext z
    simp [Function.tupleGraph, Fin.tail_def, Function.comp_def, eq_comm]
  · convert h.preimage_comp (finSuccEquiv n) using 1
    ext z
    simp [Function.tupleGraph, Fin.tail_def, Function.comp_def, eq_comm]

/-- Adding constant symbols interpreted in `A` does not change the subsets definable with
parameters in `A`. -/
theorem definable_withConstants_iff {s : Set (α → M)} {γ : Type*} [L[[γ]].Structure M]
    [(L.lhomWithConstants γ).IsExpansionOn M] (hγ : ∀ c : γ, (L.con c : M) ∈ A) :
    A.Definable L[[γ]] s ↔ A.Definable L s := by
  refine ⟨fun h => ?_, fun h => h.map_expansion (L.lhomWithConstants γ)⟩
  rw [definable_iff_exists_formula_sum] at h ⊢
  obtain ⟨φ, rfl⟩ := h
  let rel : (γ ⊕ (A ⊕ α)) → (A ⊕ α) := Sum.elim (fun c => Sum.inl ⟨(L.con c : M), hγ c⟩) id
  refine ⟨Formula.relabel rel (BoundedFormula.constantsVarsEquiv φ), ?_⟩
  ext v
  simp only [mem_ofPred_eq, Formula.realize_relabel]
  have hcomp : Sum.elim (Subtype.val : A → M) v ∘ rel =
      Sum.elim (fun c : γ => (L.con c : M)) (Sum.elim (Subtype.val : A → M) v) := by
    ext (c | a | i) <;> rfl
  rw [hcomp, ← Formula.boundedFormula_realize_eq_realize _ _ finZeroElim,
    ← Formula.boundedFormula_realize_eq_realize _ _ finZeroElim]
  exact BoundedFormula.realize_constantsVarsEquiv.symm

/-- Adding constant symbols interpreted in `M` does not change the subsets definable with all
parameters from `M`: every added constant can be replaced by the corresponding parameter. -/
@[simp]
theorem definable_withConstants_univ_iff {s : Set (α → M)} {γ : Type*} [L[[γ]].Structure M]
    [(L.lhomWithConstants γ).IsExpansionOn M] :
    (univ : Set M).Definable L[[γ]] s ↔ (univ : Set M).Definable L s :=
  definable_withConstants_iff fun _ => mem_univ _

/-- If the function symbols of `L'` are interpreted by `L`-definable functions with parameters
in `A`, then substituting `L`-definable functions for the variables of an `L'`-term gives an
`L`-definable function. Mirrors `TauCeti.OMinimalStructure.definableFunOn_term_realize`. -/
theorem definableFun_term_realize {L' : FirstOrder.Language} [L'.Structure M]
    (hfun : ∀ {k} (f : L'.Functions k), A.DefinableFun L (Structure.funMap f))
    {β : Type*} (t : L'.Term β) {v : β → (α → M) → M}
    (hv : ∀ i, A.DefinableFun L (v i)) :
    A.DefinableFun L fun x => t.realize fun i => v i x := by
  induction t with
  | var i => exact hv i
  | func f ts ih => exact (hfun f).comp (fun i => ih i)

/-- If the symbols of `L'` are interpreted by `L`-definable sets and functions with parameters
in `A`, then substituting `L`-definable functions for the variables of an `L'`-formula gives an
`L`-definable set. Mirrors `TauCeti.OMinimalStructure.definable_setOf_realize`. -/
theorem definable_setOf_realize {L' : FirstOrder.Language} [L'.Structure M]
    (hfun : ∀ {k} (f : L'.Functions k), A.DefinableFun L (Structure.funMap f))
    (hrel : ∀ {k} (r : L'.Relations k), A.Definable L {x : Fin k → M | Structure.RelMap r x})
    {β : Type*} {k : ℕ} (φ : L'.BoundedFormula β k) {γ : Type*}
    {v : β → (γ → M) → M} (hv : ∀ i, A.DefinableFun L (v i))
    {w : Fin k → (γ → M) → M} (hw : ∀ j, A.DefinableFun L (w j)) :
    A.Definable L {x : γ → M | φ.Realize (fun i => v i x) fun j => w j x} := by
  have hterm {k : ℕ} {γ : Type _} {v : β → (γ → M) → M} (hv : ∀ i, A.DefinableFun L (v i))
      {w : Fin k → (γ → M) → M} (hw : ∀ j, A.DefinableFun L (w j))
      (t : L'.Term (β ⊕ Fin k)) :
      A.DefinableFun L fun x => t.realize (Sum.elim (fun i => v i x) fun j => w j x) := by
    convert definableFun_term_realize hfun t (v := Sum.elim v w) (Sum.forall.2 ⟨hv, hw⟩) using 3
    ext (i | j) <;> simp
  induction φ generalizing γ with
  | falsum => simp [BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simpa [BoundedFormula.Realize] using (hterm hv hw t₁).ofPred_eq (hterm hv hw t₂)
  | rel r ts =>
    simpa [BoundedFormula.Realize] using (hrel r).preimage_map (fun i => hterm hv hw (ts i))
  | imp φ ψ ihφ ihψ =>
    simpa only [BoundedFormula.realize_imp] using (ihφ hv hw).ofPred_imp (ihψ hv hw)
  | @all k φ ih =>
    have hlift {f : (γ → M) → M} (hf : A.DefinableFun L f) :
        A.DefinableFun L fun u : γ ⊕ Unit → M => f (u ∘ Sum.inl) := by
      rw [DefinableFun]
      convert hf.preimage_comp (Option.map Sum.inl) using 1
      ext z
      simp [Function.tupleGraph, Function.comp_def]
    have hw' (j : Fin (k + 1)) : A.DefinableFun L fun u : γ ⊕ Unit → M =>
        (Fin.snoc (fun j => w j (u ∘ Sum.inl)) (u (Sum.inr ())) : Fin (k + 1) → M) j := by
      induction j using Fin.lastCases with
      | last => simpa using DefinableFun.proj L
      | cast j => simpa using hlift (hw j)
    have h := (ih (fun i => hlift (hv i)) hw').ofPred_forall
      (p := fun x y => φ.Realize (fun i => v i x) (Fin.snoc (fun j => w j x) y))
    simpa only [BoundedFormula.realize_all] using h

/-- If every function symbol of `L'` is interpreted by an `L`-definable function with parameters
in `A` and every relation symbol of `L'` defines an `L`-definable set with parameters in `A`, then
every subset definable in `L'` with parameters in `A` is definable in `L` with parameters in `A`.
The analogue for `OMinimalStructure` is `TauCeti.OMinimalStructure.definable_of_setDefinable`.
-/
theorem Definable.of_definable_symbols {L' : FirstOrder.Language} [L'.Structure M]
    {s : Set (α → M)} (hs : A.Definable L' s)
    (hfun : ∀ {k} (f : L'.Functions k), A.DefinableFun L (Structure.funMap f))
    (hrel : ∀ {k} (r : L'.Relations k), A.Definable L {x : Fin k → M | Structure.RelMap r x}) :
    A.Definable L s := by
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hs
  have h := definable_setOf_realize hfun hrel φ
    (v := Sum.elim (fun a _ => (a : M)) fun i x => x i) (w := finZeroElim)
    (Sum.forall.2 ⟨fun a => definableFun_const L α a.property, fun _ => DefinableFun.proj L⟩)
    finZeroElim
  convert h using 1
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, ← Formula.boundedFormula_realize_eq_realize _ _ finZeroElim]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (funext ?_) (Subsingleton.elim _ _))
  rintro (a | i) <;> simp

section Order

variable [LT M] {f g : (α → M) → M}

/-- If `<` is definable, then so is the set where one definable function is smaller than another. -/
theorem DefinableFun.ofPred_lt (hf : A.DefinableFun L f) (hg : A.DefinableFun L g)
    (hlt : A.Definable L {x : Fin 2 → M | x 0 < x 1}) : A.Definable L {v | f v < g v} :=
  hlt.preimage_map (F := fun v ↦ ![f v, g v]) (Fin.forall_fin_two.2 ⟨hf, hg⟩)

/-- If `<` is definable with parameters, then so is the preimage under a definable function of every
finite union of points and open intervals, with endpoints that may be infinite. -/
theorem DefinableFun.definable_setOf_mem_or_exists_lt_lt (hf : (univ : Set M).DefinableFun L f)
    (hlt : (univ : Set M).Definable L {x : Fin 2 → M | x 0 < x 1})
    (F : Finset M) (J : Finset (WithBot M × WithTop M)) :
    (univ : Set M).Definable L
      {v | f v ∈ F ∨ ∃ p ∈ J, p.1 < (f v : WithBot M) ∧ (f v : WithTop M) < p.2} := by
  have hconst (a : M) : (univ : Set M).DefinableFun L fun _ : α → M ↦ a :=
    definableFun_const L α (mem_univ a)
  exact (isSetAlgebra_setOf_definable L univ α).setOf_mem_or_exists_lt_lt_mem
    (fun a ↦ hf.ofPred_eq_const (mem_univ a)) (fun a ↦ (hconst a).ofPred_lt hf hlt)
    (fun a ↦ hf.ofPred_lt (hconst a) hlt) F J

end Order

/-- In the empty language, the strict order of an infinite linear order is not definable with
parameters. -/
theorem not_definable_lt_empty [LinearOrder M] [Infinite M] [Language.empty.Structure M]
    (A : Set M) : ¬ A.Definable Language.empty {x : Fin 2 → M | x 0 < x 1} := by
  intro hlt
  obtain ⟨A₀, -, hdef⟩ := Set.definable_iff_finitely_definable.1 hlt
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hdef
  obtain ⟨x, hxA, y, hyA, hxy⟩ := A₀.finite_toSet.infinite_compl.nontrivial
  obtain ⟨a, b, hab, haA, hbA⟩ : ∃ a b : M, a < b ∧ a ∉ A₀ ∧ b ∉ A₀ :=
    (lt_or_gt_of_ne hxy).elim (fun h => ⟨x, y, h, hxA, hyA⟩) fun h => ⟨y, x, h, hyA, hxA⟩
  let e : M ≃ M := Equiv.swap a b
  have hcomp : (e ∘ Sum.elim (Subtype.val : A₀ → M) ![a, b]) =
      Sum.elim (Subtype.val : A₀ → M) ![b, a] := by
    ext (⟨c, hc⟩ | i)
    · exact Equiv.swap_apply_of_ne_of_ne (fun h => haA (h ▸ hc)) fun h => hbA (h ▸ hc)
    · fin_cases i
      · exact Equiv.swap_apply_left a b
      · exact Equiv.swap_apply_right a b
  have h1 : φ.Realize (Sum.elim (Subtype.val : A₀ → M) ![a, b]) :=
    (Set.ext_iff.1 hφ ![a, b]).1 hab
  have h2 : φ.Realize (Sum.elim (Subtype.val : A₀ → M) ![b, a]) := by
    rw [← hcomp]
    exact (StrongHomClass.realize_formula e φ).2 h1
  exact hab.asymm ((Set.ext_iff.1 hφ ![b, a]).2 h2)

end Set
