/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SequentCalculus.Herbrand

/-!
# Examples: Herbrand's theorem

These examples exercise Herbrand's theorem and the limits of its hypotheses, from a downstream
module through public statements only. Throughout, `P` is a unary relation symbol and `f` a unary
function symbol of an arbitrary language.

* For `φ(x) = P(x) → P(f(x))`, the formula `∃x φ` is valid. No single instance of `φ` is valid,
  even as a one-element disjunction, but the disjunction of the instances at `x₀` and `f(x₀)` is a
  tautology in the three atoms `P(x₀)`, `P(f(x₀))` and `P(f(f(x₀)))`, hence valid: if
  `P(x₀) → P(f(x₀))` fails then `P(f(x₀))` is false, so `P(f(x₀)) → P(f(f(x₀)))` holds.
* Quantifier-freeness is needed: the drinker formula `∃x (P(x) → ∀y P(y))` is valid, but no finite
  disjunction of its instances `P(t) → ∀y P(y)` is valid. On the carrier `{0, 1}`, with every
  function symbol and every variable sent to `0` and `P = {0}`, every term has value `0`, so every
  instance fails.
* Equality-freeness is needed for the tautological form: `∃x (x = x)` is valid, and so is its
  instance `x₀ = x₀`, but no disjunction of instances `t = t` is a tautology, since a truth
  assignment may make every equation false.

## References

* Samuel R. Buss, *An introduction to proof theory*, in *Handbook of Proof Theory*, Elsevier,
  1998, Theorem 2.5.1 and the paragraph after its proof.
-/

public section

universe u v

namespace TauCeti

open FirstOrder FirstOrder.Language BoundedFormula

variable {L : Language.{u, v}} (P : L.Relations 1)

/-! ### A Herbrand disjunction with two instances -/

section TwoInstances

variable (f : L.Functions 1)

-- `φ` is the formula `P(x) → P(f(x))` with one bound position `x`.
variable (φ : L.BoundedFormula ℕ 1)
  (hφ : φ = (P.boundedFormula₁ &0).imp (P.boundedFormula₁ (f.apply₁ &0)))

include hφ

-- The disjunction of the instances at `x₀` and `f(x₀)` is a tautology in the atoms `P(x₀)`,
-- `P(f(x₀))` and `P(f(f(x₀)))`, and so is valid. Since `P(x) → P(f(x))` is quantifier-free and
-- equality-free, Herbrand's theorem then shows that `∃x (P(x) → P(f(x)))` is valid. No disjunction
-- of at most one instance is valid, so this Herbrand disjunction has the least possible length.
example : (disjunction [φ.inst ![Term.var 0], φ.inst ![f.apply₁ (Term.var 0)] ]).IsTautology ∧
    (disjunction [φ.inst ![Term.var 0], φ.inst ![f.apply₁ (Term.var 0)] ]).IsValid ∧
    φ.exs.IsValid ∧
    ∀ l : List (Fin 1 → L.Term ℕ), l.length ≤ 1 → ¬(disjunction (l.map φ.inst)).IsValid := by
  -- The instance of `P(x) → P(f(x))` at a term `t` is `P(t) → P(f(t))`.
  have inst_eq (t : L.Term ℕ) :
      φ.inst ![t] = (P.formula₁ t).imp (P.formula₁ (f.apply₁ t)) := by
    subst hφ
    simp [Relations.boundedFormula₁, Relations.formula₁, Functions.apply₁, Term.subst,
      Matrix.vec_single_eq_const]
  have h : (disjunction [φ.inst ![Term.var 0], φ.inst ![f.apply₁ (Term.var 0)] ]).IsTautology :=
    isTautology_iff.2 fun τ => by
      simp only [propRealize_disjunction, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, inst_eq, propRealize_imp]
      tauto
  have hqf : φ.IsQF := hφ ▸ (IsAtomic.rel _ _).isQF.imp (IsAtomic.rel _ _).isQF
  have he : φ.IsEqualityFree := hφ ▸ (isEqualityFree_boundedFormula _ _).imp
    (isEqualityFree_boundedFormula _ _)
  refine ⟨h, h.isValid, (hqf.isValid_exs_iff_exists_isTautology_disjunction he).2
    ⟨[![Term.var 0], ![f.apply₁ (Term.var 0)] ], h⟩, fun l hl => ?_⟩
  match l, hl with
  | [], _ => exact disjunction_nil (L := L) ▸ not_isValid_bot
  | [ts], _ =>
    -- In the structure on the terms in which a relation holds exactly of the tuples whose entries
    -- are all `t = ts 0`, under the assignment sending each variable to itself, `P(t)` holds and
    -- `P(f(t))` fails, since `f(t)` is a longer term than `t`.
    intro hval
    have hne : f.apply₁ (ts 0) ≠ ts 0 := fun he => by
      simpa [Functions.apply₁, Term.listEncode] using
        congrArg (fun s : L.Term ℕ => s.listEncode.length) he
    let := Term.freeStructure.{u, v, v} fun _ _ us => ∀ i, us i = ts 0
    have := isValid_iff.1 hval (ULift.{v} (L.Term ℕ)) fun n => ULift.up (Term.var n)
    obtain ⟨_, hψ, hψv⟩ := Formula.realize_disjunction.1 this
    obtain ⟨us, hus, rfl⟩ := List.mem_map.1 hψ
    rw [List.mem_singleton.1 hus, show ts = ![ts 0] from funext fun i => by
      rw [Subsingleton.elim i 0]; rfl, inst_eq] at hψv
    simp only [Formula.realize_imp, Formula.realize_rel₁, Term.realize_freeStructure,
      Term.relMap_freeStructure] at hψv
    exact hne (by simpa using hψv (fun i => by simp))

end TwoInstances

/-! ### The drinker formula -/

section Drinker

-- `δ` is the drinker formula `P(x) → ∀y P(y)` with one bound position `x`.
variable (δ : L.BoundedFormula ℕ 1)
  (hδ : δ = (P.boundedFormula₁ &0).imp (P.boundedFormula₁ &1).all)

include hδ

-- The drinker formula is not quantifier-free.
example : ¬δ.IsQF := by
  subst hδ
  intro h
  exact not_all_isQF _ (isQF_imp_iff.1 h).2

-- `∃x (P(x) → ∀y P(y))` is valid: take for `x` an element outside `P` if there is one, and any
-- element otherwise.
example : δ.exs.IsValid := by
  subst hδ
  refine isValid_iff.2 fun M _ v => realize_exs.2 ?_
  by_cases hP : ∀ y : M, Structure.RelMap P ![y]
  · refine ⟨fun _ => v 0, ?_⟩
    simp only [realize_imp, realize_rel₁, realize_all]
    intro _ y
    simpa [Fin.snoc] using hP y
  · obtain ⟨y, hy⟩ := not_forall.1 hP
    refine ⟨fun _ => y, ?_⟩
    simp only [realize_imp, realize_rel₁, realize_all]
    intro h
    exact absurd (by simpa using h) hy

-- No finite disjunction of instances of the drinker formula is valid. On the carrier `{0, 1}`,
-- with every function symbol and every variable sent to `0` and every relation holding only of
-- tuples of `0`s, every term has value `0`; so `P(t)` holds and `∀y P(y)` fails.
example (l : List (Fin 1 → L.Term ℕ)) : ¬(disjunction (l.map δ.inst)).IsValid := by
  subst hδ
  intro h
  let : L.Structure (ULift.{max u v} Bool) :=
    { funMap := fun _ _ => ⟨false⟩, RelMap := fun _ xs => ∀ i, (xs i).down = false }
  -- A variable has value `0` by the choice of assignment, and an application of a function
  -- symbol by the choice of the structure.
  have ht : ∀ t : L.Term ℕ, t.realize (fun _ => (⟨false⟩ : ULift.{max u v} Bool)) = ⟨false⟩ := by
    rintro (_ | _) <;> rfl
  obtain ⟨_, hψ, hψv⟩ :=
    Formula.realize_disjunction.1 (isValid_iff.1 h (ULift.{max u v} Bool) fun _ => ⟨false⟩)
  obtain ⟨ts, -, rfl⟩ := List.mem_map.1 hψ
  simp only [realize_inst, realize_imp, realize_rel₁, realize_all] at hψv
  have := hψv (fun i => by simp [ht]) ⟨true⟩
  simpa [Fin.snoc] using this 0

end Drinker

/-! ### Equations -/

section Equation

-- `ε` is the equation `x = x` with one bound position `x`.
variable (ε : L.BoundedFormula ℕ 1) (hε : ε = (&0).bdEqual &0)

include hε

-- `x = x` is quantifier-free but not equality-free.
example : ε.IsQF ∧ ¬ε.IsEqualityFree := by
  subst hε
  exact ⟨(IsAtomic.equal _ _).isQF, not_isEqualityFree_bdEqual _ _⟩

-- `∃x (x = x)` is valid, and so is its instance `x₀ = x₀`.
example : ε.exs.IsValid ∧ (disjunction [ε.inst ![Term.var 0] ]).IsValid := by
  subst hε
  refine ⟨isValid_iff.2 fun M _ v => realize_exs.2 ⟨fun _ => v 0, by simp⟩,
    isValid_iff.2 fun M _ v => Formula.realize_disjunction.2 ⟨_, List.mem_singleton_self _, ?_⟩⟩
  simp

-- No disjunction of instances of `x = x` is a tautology: the truth assignment making every
-- formula false falsifies every equation.
example (l : List (Fin 1 → L.Term ℕ)) : ¬(disjunction (l.map ε.inst)).IsTautology := by
  subst hε
  intro h
  obtain ⟨_, hψ, hψτ⟩ := propRealize_disjunction.1 (isTautology_iff.1 h fun _ _ => False)
  obtain ⟨ts, -, rfl⟩ := List.mem_map.1 hψ
  simp at hψτ

end Equation

end TauCeti
