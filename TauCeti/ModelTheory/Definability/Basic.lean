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
* `Set.definable_withConstants_univ_iff`: adding constants interpreted in `M` does not change the
  subsets definable with all parameters from `M`.
* `Set.DefinableFun.ofPred_lt`: comparison of two definable functions in a definable order.
* `Set.DefinableFun.definable_setOf_mem_or_exists_lt_lt`: the preimage of a finite union of points
  and open intervals under a definable function.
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

/-- Adding constant symbols interpreted in `M` does not change the subsets definable with all
parameters from `M`: every added constant can be replaced by the corresponding parameter. -/
theorem definable_withConstants_univ_iff {γ : Type*} [L[[γ]].Structure M]
    [(L.lhomWithConstants γ).IsExpansionOn M] :
    (univ : Set M).Definable L[[γ]] s ↔ (univ : Set M).Definable L s := by
  refine ⟨fun h => ?_, fun h => h.map_expansion (L.lhomWithConstants γ)⟩
  rw [definable_iff_empty_definable_with_params] at h ⊢
  let cval : γ → (univ : Set M) := fun c =>
    ⟨Structure.funMap (L := L[[γ]]) (n := 0) (Sum.inr c) finZeroElim, mem_univ _⟩
  let ψ : L[[γ]][[univ]] →ᴸ L[[univ]] :=
    LHom.sumElim
      (LHom.sumElim (L.lhomWithConstants univ) (LHom.sumInr.comp (LHom.constantsOnMap cval)))
      LHom.sumInr
  have : ψ.IsExpansionOn M := by
    refine ⟨fun {k} f x => ?_, fun {k} r x => ?_⟩
    · rcases f with (f | c) | a
      · exact ((L.lhomWithConstants univ).map_onFunction f x).trans
          ((L.lhomWithConstants γ).map_onFunction f x).symm
      · cases k with
        | zero =>
          -- `constantsOn.Functions 0` is `γ` by definition, not under implicit transparency.
          let c' : γ := c
          exact (withConstants_funMap_sumInr (L := L) (α := (univ : Set M)) (a := cval c')
            (x := x)).trans <|
            (congrArg (Structure.funMap (L := L[[γ]]) (n := 0) (Sum.inr c'))
              (Subsingleton.elim finZeroElim x)).trans
              ((L[[γ]].lhomWithConstants (univ : Set M)).map_onFunction
                (n := 0) (Sum.inr c') x).symm
        | succ k => exact c.elim
      · rfl
    · rcases r with (r | r) | r
      · exact ((L.lhomWithConstants univ).map_onRelation r x).trans
          ((L.lhomWithConstants γ).map_onRelation r x).symm
      · exact r.elim
      · exact r.elim
  exact h.map_expansion ψ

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

end Set
