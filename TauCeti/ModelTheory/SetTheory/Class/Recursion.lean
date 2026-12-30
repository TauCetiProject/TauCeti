/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Axioms
public import TauCeti.ModelTheory.SetTheory.Pair
public import TauCeti.SetTheory.ZFC.Basic
import Mathlib.Tactic.FinCases

/-!
# Transfinite `∈`-recursion in transitive models of ZF

Let `M` be a transitive class of sets satisfying ZF, with the membership inherited from `ZFSet`.
This file develops transfinite `∈`-recursion defined uniformly by a first-order formula and proves
absoluteness of such recursions between transitive models of ZF.

Given a formula `φ` with parameters `α` and distinguished free variables `(x, f, y)` such that
`M ⊨ ∀ x f, ∃! y, φ(x, f, y)`, the formula `FirstOrder.Language.Formula.recursion φ` (with
distinguished variables `(x, y)`) states that some set `g` is the graph of a function on a
transitive domain `d` containing `x` satisfying `φ(z, g ↾ z, g(z))` at every `z ∈ d` and having
`⟨x, y⟩ ∈ g`. In `M`, this defines a unique function `F : M → M` with `F ↾ x ∈ M` and
`M ⊨ φ(x, F ↾ x, F x)` for every `x ∈ M` (`ZFClass.IsTransitive.existsUnique_fun_of_recursion`).
If `M ⊆ N` are transitive classes satisfying ZF and `φ` defines a total function on each with the
same truth value at all elements of `M`, then `φ.recursion` has the same truth value in `M` and in
`N` at all elements of `M`, so the recursive function computed in `N` extends the one computed in
`M` (`ZFClass.IsTransitive.realize_recursion_inclusion_iff`).

## Main declarations

* `FirstOrder.Language.Formula.recursion`: the uniform `∈`-recursion formula `φ.recursion`.
* `ZFClass.IsTransitive.realize_recursion_existsUnique`,
  `ZFClass.IsTransitive.existsUnique_fun_of_recursion`,
  `ZFClass.IsTransitive.realize_recursion_eq_iff`: existence and uniqueness of the recursive
  function in a transitive class satisfying ZF.
* `ZFClass.IsTransitive.realize_recursion_inclusion_iff`,
  `ZFClass.IsTransitive.recursion_fun_inclusion_eq`: absoluteness of recursion between transitive
  classes satisfying ZF.
* `ZFClass.realize_univ_iff`: bridge between formula realization in `ZFSet` and `Set.univ`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 13
  (absoluteness of recursion).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.4
  (definitions by transfinite recursion and absoluteness for transitive models).
-/

public section

universe u

open FirstOrder Language Structure BoundedFormula

/-! ### Helper formulas -/

namespace FirstOrder.Language.set

/-- The formula `∃ a ∈ z, ∃ b, p = ⟨a, b⟩` in variables `z = 0`, `p = 1`. -/
private def hasFirstMemFormula : Language.set.Formula (Fin 2) :=
  (∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl 1] pairFormula)).exMem
    (Term.var (Sum.inl 0))

/-- The formula `∀ p, p ∈ h ↔ p ∈ g ∧ ∃ a ∈ z, ∃ b, p = ⟨a, b⟩` in variables
`g = 0`, `z = 1`, `h = 2`. -/
private def isRestrictFormula : Language.set.Formula (Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl 2)) ⇔
    (mem.boundedFormula₂ &0 (Term.var (Sum.inl 0)) ⊓
      BoundedFormula.relabel (k := 0) ![Sum.inl 1, Sum.inr 0] hasFirstMemFormula))

/-- The formula asserting that `g` (variable `1`) is the graph of a function with domain `d`
(variable `0`). -/
private def isFuncOnFormula : Language.set.Formula (Fin 2) :=
  (BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 0] hasFirstMemFormula).allMem
      (Term.var (Sum.inl 1)) ⊓
    (∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl 1] pairMemFormula ⊓
      ∀' (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 2, Sum.inl 1] pairMemFormula ⟹
        &2 =' &1))).allMem (Term.var (Sum.inl 0))

/-- The formula asserting that `g` (variable `inr 1`) is a recursion approximation for `φ` on the
transitive domain `d` (variable `inr 0`), with parameters `α`. -/
private def isRecApproxFormula {α : Type*} (φ : Language.set.Formula (α ⊕ Fin 3)) :
    Language.set.Formula (α ⊕ Fin 2) :=
  BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0)] isTransitiveFormula ⊓
    BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1)] isFuncOnFormula ⊓
    (∃' (BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 1), Sum.inr 0, Sum.inr 1]
          isRestrictFormula ⊓
        ∃' (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 2, Sum.inl (Sum.inr 1)]
              pairMemFormula ⊓
            BoundedFormula.relabel (k := 0)
              (Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inr 0, Sum.inr 1, Sum.inr 2]) φ))).allMem
      (Term.var (Sum.inl (Sum.inr 0)))

/-- The formula asserting that `g` (variable `inr 1`) is the recursion approximation for `φ` on the
least transitive domain containing `z` (variable `inr 0`). -/
private def isMinApproxFormula {α : Type*} (φ : Language.set.Formula (α ⊕ Fin 3)) :
    Language.set.Formula (α ⊕ Fin 2) :=
  ∃' (BoundedFormula.relabel (k := 0)
        (Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inr 0, Sum.inl (Sum.inr 1)])
        (isRecApproxFormula φ) ⊓
      mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0))) &0 ⊓
      ∀' (BoundedFormula.relabel (k := 0) ![Sum.inr 1] isTransitiveFormula ⟹
        mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0))) &1 ⟹
        BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1] (subsetFormula 0 1)))

end FirstOrder.Language.set

namespace FirstOrder.Language.Formula

/-- Given a formula `φ` with parameters `α` and distinguished free variables `(x, f, y)`, the
formula `φ.recursion` with parameters `α` and distinguished free variables `(x, y)` asserts that
there exist a transitive set `d` containing `x` and a function `g` with domain `d` such that
`φ(z, g ↾ z, g(z))` holds for every `z ∈ d` and `⟨x, y⟩ ∈ g`. -/
def recursion {α : Type*} (φ : Language.set.Formula (α ⊕ Fin 3)) :
    Language.set.Formula (α ⊕ Fin 2) :=
  ∃' ∃' (BoundedFormula.relabel (k := 0)
        (Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inr 0, Sum.inr 1]) (set.isRecApproxFormula φ) ⊓
      mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0))) &0 ⊓
      BoundedFormula.relabel (k := 0)
        ![Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1), Sum.inr 1] set.pairMemFormula)

end FirstOrder.Language.Formula

/-! ### Restriction of a graph and realization of the approximation formulas -/

namespace ZFClass

variable {M N : ZFClass.{u}} {α : Type*}

/-- A formula holds in `ZFSet` at a valuation `v` exactly when it holds in the universe class
`Set.univ` at the corresponding valuation. -/
theorem realize_univ_iff (φ : Language.set.Formula α) (v : α → ZFSet.{u}) :
    φ.Realize v ↔ φ.Realize (fun a ↦ (⟨v a, Set.mem_univ _⟩ : (Set.univ : ZFClass.{u}))) := by
  let e : (Set.univ : ZFClass.{u}) ≃[Language.set] ZFSet.{u} :=
    Substructure.topEquiv (L := Language.set) (M := ZFSet.{u})
  have h := StrongHomClass.realize_formula e φ
    (v := fun a ↦ (⟨v a, Set.mem_univ _⟩ : (Set.univ : ZFClass.{u})))
  have hcomp : e ∘ (fun a ↦ (⟨v a, Set.mem_univ _⟩ : (Set.univ : ZFClass.{u}))) = v := rfl
  rwa [hcomp] at h

private noncomputable def restrictGraph (g z : ZFSet.{u}) : ZFSet.{u} :=
  g.sep fun p ↦ ∃ a ∈ z, ∃ b, p = ZFSet.pair a b

private theorem mem_restrictGraph {g z p : ZFSet.{u}} :
    p ∈ restrictGraph g z ↔ p ∈ g ∧ ∃ a ∈ z, ∃ b, p = ZFSet.pair a b :=
  ZFSet.mem_sep

private theorem pair_mem_restrictGraph {g z a b : ZFSet.{u}} :
    ZFSet.pair a b ∈ restrictGraph g z ↔ ZFSet.pair a b ∈ g ∧ a ∈ z := by
  rw [mem_restrictGraph]
  refine and_congr_right fun _ ↦ ⟨?_, fun ha ↦ ⟨a, ha, b, rfl⟩⟩
  rintro ⟨a', ha', b', he⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
  exact ha'

private theorem restrictGraph_eq_range {g z : ZFSet.{u}}
    (hdom : ∀ a ∈ z, ∃! b, ZFSet.pair a b ∈ g) {F : ZFSet.{u} → ZFSet.{u}}
    (hF : ∀ a ∈ z, ZFSet.pair a (F a) ∈ g) :
    restrictGraph g z = ZFSet.range fun a : z ↦ ZFSet.pair a.val (F a.val) := by
  ext p
  rw [mem_restrictGraph, ZFSet.mem_range]
  constructor
  · rintro ⟨hp, a, ha, b, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [(hdom a ha).unique (hF a ha) hp]⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨hF a ha, a, ha, F a, rfl⟩

private theorem restrictGraph_eq_of_notMem {g g' z x y : ZFSet.{u}}
    (hx : x ∉ z) (heq : ∀ p, p ∈ g' ↔ p = ZFSet.pair x y ∨ p ∈ g) :
    restrictGraph g' z = restrictGraph g z := by
  ext p
  rw [mem_restrictGraph, mem_restrictGraph, heq]
  refine ⟨?_, fun ⟨hp, h⟩ ↦ ⟨.inr hp, h⟩⟩
  rintro ⟨rfl | hp, a, ha, b, h⟩
  · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h
    exact (hx ha).elim
  · exact ⟨hp, a, ha, b, h⟩

private theorem IsTransitive.realize_hasFirstMemFormula (hM : M.IsTransitive) (v : Fin 2 → M) :
    set.hasFirstMemFormula.Realize v ↔
      ∃ a ∈ (v 0 : ZFSet.{u}), ∃ b : ZFSet.{u}, (v 1 : ZFSet.{u}) = ZFSet.pair a b := by
  rw [set.hasFirstMemFormula, Formula.Realize]
  simp only [realize_exMem, realize_ex, relMap_mem, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Formula.boundedFormula_realize_relabel, hM.realize_pairFormula, Function.comp_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_zero, Subtype.exists]
  constructor
  · rintro ⟨a, _, ha, b, _, hb⟩; exact ⟨a, ha, b, hb⟩
  · rintro ⟨a, ha, b, hb⟩
    exact ⟨a, hM.mem_trans ha (v 0).prop, ha, b, hM.mem_of_pair_mem_right (hb ▸ (v 1).prop), hb⟩

private theorem IsTransitive.restrictGraph_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {g z : ZFSet.{u}} (hg : g ∈ M) (hz : z ∈ M) : restrictGraph g z ∈ M := by
  refine hM.sep_mem_of_formula (α := Unit) (set.hasFirstMemFormula.relabel ![Sum.inl (), Sum.inr 0])
    (fun _ ↦ ⟨z, hz⟩) hg fun p _ ↦ ?_
  rw [Formula.realize_relabel, hM.realize_hasFirstMemFormula]
  simp

private theorem IsTransitive.realize_isRestrictFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    set.isRestrictFormula.Realize v ↔
      (v 2 : ZFSet.{u}) = restrictGraph (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) := by
  rw [set.isRestrictFormula, Formula.Realize]
  simp only [realize_all, BoundedFormula.realize_iff, realize_inf, realize_rel₂, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Formula.boundedFormula_realize_relabel,
    hM.realize_hasFirstMemFormula, relMap_mem, Function.comp_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.snoc_zero]
  constructor
  · intro h
    ext p
    rw [mem_restrictGraph]
    exact ⟨fun hp ↦ (h ⟨p, hM.mem_trans hp (v 2).prop⟩).1 hp,
      fun ⟨hp, hab⟩ ↦ (h ⟨p, hM.mem_trans hp (v 0).prop⟩).2 ⟨hp, hab⟩⟩
  · intro h p
    rw [h, mem_restrictGraph]

private theorem IsTransitive.realize_isFuncOnFormula (hM : M.IsTransitive) (v : Fin 2 → M) :
    set.isFuncOnFormula.Realize v ↔
      (∀ p ∈ (v 1 : ZFSet.{u}), ∃ a ∈ (v 0 : ZFSet.{u}), ∃ b : ZFSet.{u}, p = ZFSet.pair a b) ∧
      ∀ a ∈ (v 0 : ZFSet.{u}), ∃! b : ZFSet.{u}, ZFSet.pair a b ∈ (v 1 : ZFSet.{u}) := by
  rw [set.isFuncOnFormula, Formula.Realize, realize_inf]
  refine and_congr ?_ ?_
  · simp only [realize_allMem, relMap_mem, Term.realize_var, Sum.elim_inl,
      Formula.boundedFormula_realize_relabel, hM.realize_hasFirstMemFormula, Function.comp_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_zero, Subtype.forall]
    exact ⟨fun h p hp ↦ h p (hM.mem_trans hp (v 1).prop) hp, fun h p _ hp ↦ h p hp⟩
  · simp only [realize_allMem, realize_ex, realize_inf, realize_all, realize_imp, realize_bdEqual,
      relMap_mem, Term.realize_var, Sum.elim_inl,
      Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, Function.comp_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Fin.snoc_zero, ExistsUnique]
    constructor
    · intro h a ha
      obtain ⟨b, hb, huniq⟩ := h ⟨a, hM.mem_trans ha (v 0).prop⟩ ha
      exact ⟨b.val, hb, fun b' hb' ↦ congrArg Subtype.val
        (huniq ⟨b', hM.mem_of_pair_mem_right (hM.mem_trans hb' (v 1).prop)⟩ hb')⟩
    · intro h a ha
      obtain ⟨b, hb, huniq⟩ := h a ha
      refine ⟨⟨b, hM.mem_of_pair_mem_right (hM.mem_trans hb (v 1).prop)⟩, hb,
        fun b' hb' ↦ Subtype.ext (huniq b' hb')⟩

private structure IsRecApprox (M : ZFClass.{u}) (hM : M.IsTransitive)
    (φ : Language.set.Formula (α ⊕ Fin 3)) (v : α → M) (d g : ZFSet.{u}) : Prop where
  dom_mem : d ∈ M
  graph_mem : g ∈ M
  dom_isTransitive : d.IsTransitive
  pair_of_mem : ∀ p ∈ g, ∃ a ∈ d, ∃ b : ZFSet.{u}, p = ZFSet.pair a b
  existsUnique_of_mem : ∀ a ∈ d, ∃! b : ZFSet.{u}, ZFSet.pair a b ∈ g
  step : ∀ (z : ZFSet.{u}) (hz : z ∈ d), ∃ h : M, (h : ZFSet.{u}) = restrictGraph g z ∧
    ∃ (w : ZFSet.{u}) (hw : ZFSet.pair z w ∈ g),
      φ.Realize (Sum.elim v ![⟨z, hM.mem_trans hz dom_mem⟩, h,
        ⟨w, hM.mem_of_pair_mem_right (hM.mem_trans hw graph_mem)⟩])

private theorem IsRecApprox.realize_of_pair_mem {hM : M.IsTransitive}
    {φ : Language.set.Formula (α ⊕ Fin 3)} {v : α → M} {d g : ZFSet.{u}}
    (ha : IsRecApprox M hM φ v d g) {z w : ZFSet.{u}} (hz : z ∈ d) (hw : ZFSet.pair z w ∈ g) :
    ∃ h : M, (h : ZFSet.{u}) = restrictGraph g z ∧
      φ.Realize (Sum.elim v ![⟨z, hM.mem_trans hz ha.dom_mem⟩, h,
        ⟨w, hM.mem_of_pair_mem_right (hM.mem_trans hw ha.graph_mem)⟩]) := by
  obtain ⟨h, hh, w', hw', hφ⟩ := ha.step z hz
  obtain rfl : w' = w := (ha.existsUnique_of_mem z hz).unique hw' hw
  exact ⟨h, hh, hφ⟩

private theorem sum_elim_relabel3 {β : Type*} (v : α → β) (d g z h w : β) :
    (fun x ↦ Sum.elim (Sum.elim v ![d, g])
        (Fin.snoc (Fin.snoc (fun _ : Fin 1 ↦ z) h) w)
        (Sum.elim (fun a ↦ Sum.inl (Sum.inl a)) ![Sum.inr 0, Sum.inr 1, Sum.inr 2] x)) =
      Sum.elim v ![z, h, w] := by
  ext x; rcases x with a | i
  · rfl
  · fin_cases i <;> simp [Fin.snoc]

private theorem sum_elim_relabel2 {β : Type*} (v : α → β) (x y d g : β) :
    (fun t ↦ Sum.elim (Sum.elim v ![x, y]) (Fin.snoc (fun _ : Fin 1 ↦ d) g)
        (Sum.elim (fun a ↦ Sum.inl (Sum.inl a)) ![Sum.inr 0, Sum.inr 1] t)) =
      Sum.elim v ![d, g] := by
  ext t; rcases t with a | i
  · rfl
  · fin_cases i <;> simp [Fin.snoc]

private theorem sum_elim_relabel2_l {β : Type*} (v : α → β) (z g d : β) :
    (fun t ↦ Sum.elim (Sum.elim v ![z, g]) (fun _ : Fin 1 ↦ d)
        (Sum.elim (fun a ↦ Sum.inl (Sum.inl a)) ![Sum.inr 0, Sum.inl (Sum.inr 1)] t)) =
      Sum.elim v ![d, g] := by
  ext t; rcases t with a | i
  · rfl
  · fin_cases i <;> simp

private theorem IsTransitive.realize_isRecApproxFormula (hM : M.IsTransitive)
    (φ : Language.set.Formula (α ⊕ Fin 3)) (v : α → M) (d g : M) :
    (set.isRecApproxFormula φ).Realize (Sum.elim v ![d, g]) ↔
      IsRecApprox M hM φ v d g := by
  rw [set.isRecApproxFormula, Formula.Realize]
  simp only [realize_inf, realize_allMem, realize_ex, relMap_mem, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Formula.boundedFormula_realize_relabel,
    hM.realize_isTransitiveFormula, hM.realize_isFuncOnFormula, hM.realize_isRestrictFormula,
    hM.realize_pairMemFormula, Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.snoc_zero,
    sum_elim_relabel3]
  constructor
  · rintro ⟨⟨hd, hdom, huniq⟩, hstep⟩
    refine ⟨d.prop, g.prop, hd, hdom, huniq, fun z hz ↦ ?_⟩
    obtain ⟨h, hh, w, hw, hφ⟩ := hstep ⟨z, hM.mem_trans hz d.prop⟩ hz
    exact ⟨h, hh, w.val, hw, hφ⟩
  · intro ha
    refine ⟨⟨ha.dom_isTransitive, ha.pair_of_mem, ha.existsUnique_of_mem⟩, fun z hz ↦ ?_⟩
    obtain ⟨h, hh, w, hw, hφ⟩ := ha.step z hz
    exact ⟨h, hh, ⟨w, hM.mem_of_pair_mem_right (hM.mem_trans hw ha.graph_mem)⟩, hw, hφ⟩

private theorem IsTransitive.realize_recursion_iff_exists (hM : M.IsTransitive)
    (φ : Language.set.Formula (α ⊕ Fin 3)) (v : α → M) (x y : M) :
    φ.recursion.Realize (Sum.elim v ![x, y]) ↔
      ∃ d g, IsRecApprox M hM φ v d g ∧ (x : ZFSet.{u}) ∈ d ∧ ZFSet.pair x y ∈ g := by
  rw [Formula.recursion, Formula.Realize]
  simp only [realize_ex, realize_inf, realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, relMap_mem,
    Function.comp_def, sum_elim_relabel2, hM.realize_isRecApproxFormula, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.snoc_zero]
  exact ⟨fun ⟨d, g, ⟨hap, hxd⟩, hxy⟩ ↦ ⟨d, g, hap, hxd, hxy⟩,
    fun ⟨d, g, hap, hxd, hxy⟩ ↦ ⟨⟨d, hap.dom_mem⟩, ⟨g, hap.graph_mem⟩, ⟨hap, hxd⟩, hxy⟩⟩

/-! ### The recursion theorem in a transitive class satisfying ZF -/

section RecursionTheorem

variable {hM : M.IsTransitive} {φ : Language.set.Formula (α ⊕ Fin 3)} {v : α → M}

private theorem isRecApprox_agree
    (huniq : ∀ x f : M, ∀ y₁ y₂ : M,
      φ.Realize (Sum.elim v ![x, f, y₁]) → φ.Realize (Sum.elim v ![x, f, y₂]) → y₁ = y₂)
    {d₁ g₁ d₂ g₂ : ZFSet.{u}}
    (h₁ : IsRecApprox M hM φ v d₁ g₁) (h₂ : IsRecApprox M hM φ v d₂ g₂)
    {x w₁ w₂ : ZFSet.{u}} (hx₁ : x ∈ d₁) (hx₂ : x ∈ d₂)
    (hw₁ : ZFSet.pair x w₁ ∈ g₁) (hw₂ : ZFSet.pair x w₂ ∈ g₂) : w₁ = w₂ := by
  induction x using ZFSet.inductionOn generalizing w₁ w₂ with
  | h x ih =>
    obtain ⟨f₁, hf₁, hφ₁⟩ := h₁.realize_of_pair_mem hx₁ hw₁
    obtain ⟨f₂, hf₂, hφ₂⟩ := h₂.realize_of_pair_mem hx₂ hw₂
    have hfeq : f₁ = f₂ := Subtype.ext <| by
      rw [hf₁, hf₂]; ext p; simp only [mem_restrictGraph]
      constructor
      · rintro ⟨hp, a, ha, b, rfl⟩
        have ha₁ := h₁.dom_isTransitive.mem_trans ha hx₁
        have ha₂ := h₂.dom_isTransitive.mem_trans ha hx₂
        obtain ⟨b', hb', -⟩ := h₂.existsUnique_of_mem a ha₂
        have hb : b = b' := ih a ha ha₁ ha₂ hp hb'
        subst hb; exact ⟨hb', a, ha, b, rfl⟩
      · rintro ⟨hp, a, ha, b, rfl⟩
        have ha₁ := h₁.dom_isTransitive.mem_trans ha hx₁
        have ha₂ := h₂.dom_isTransitive.mem_trans ha hx₂
        obtain ⟨b', hb', -⟩ := h₁.existsUnique_of_mem a ha₁
        have hb : b' = b := ih a ha ha₁ ha₂ hb' hp
        subst hb; exact ⟨hb', a, ha, b', rfl⟩
    subst hfeq
    exact congrArg Subtype.val (huniq _ _ _ _ hφ₁ hφ₂)

private theorem isRecApprox_eq_of_dom_eq
    (huniq : ∀ x f : M, ∀ y₁ y₂ : M,
      φ.Realize (Sum.elim v ![x, f, y₁]) → φ.Realize (Sum.elim v ![x, f, y₂]) → y₁ = y₂)
    {d g₁ g₂ : ZFSet.{u}}
    (h₁ : IsRecApprox M hM φ v d g₁) (h₂ : IsRecApprox M hM φ v d g₂) : g₁ = g₂ := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha, b, rfl⟩ := h₁.pair_of_mem p hp
    obtain ⟨b', hb', -⟩ := h₂.existsUnique_of_mem a ha
    rwa [isRecApprox_agree huniq h₁ h₂ ha ha hp hb']
  · intro hp
    obtain ⟨a, ha, b, rfl⟩ := h₂.pair_of_mem p hp
    obtain ⟨b', hb', -⟩ := h₁.existsUnique_of_mem a ha
    rwa [isRecApprox_agree huniq h₂ h₁ ha ha hp hb']

private theorem IsRecApprox.restrict [M ⊨ Theory.zf] {d g d₀ : ZFSet.{u}}
    (h : IsRecApprox M hM φ v d g) (hd₀M : d₀ ∈ M) (hd₀T : d₀.IsTransitive) (hsub : d₀ ⊆ d) :
    IsRecApprox M hM φ v d₀ (restrictGraph g d₀) := by
  refine ⟨hd₀M, hM.restrictGraph_mem h.graph_mem hd₀M, hd₀T,
    fun p hp ↦ let ⟨_, a, ha, b, he⟩ := mem_restrictGraph.1 hp; ⟨a, ha, b, he⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, hbu⟩ := h.existsUnique_of_mem a (hsub ha)
    exact ⟨b, pair_mem_restrictGraph.2 ⟨hb, ha⟩,
      fun b' hb' ↦ hbu b' (pair_mem_restrictGraph.1 hb').1⟩
  · intro z hz
    obtain ⟨f, hf, w, hw, hφ⟩ := h.step z (hsub hz)
    have hreq : restrictGraph (restrictGraph g d₀) z = restrictGraph g z := by
      ext p; simp only [mem_restrictGraph]
      exact ⟨fun ⟨⟨hp, _⟩, h⟩ ↦ ⟨hp, h⟩,
        fun ⟨hp, a, ha, b, he⟩ ↦ ⟨⟨hp, a, hd₀T.mem_trans ha hz, b, he⟩, a, ha, b, he⟩⟩
    exact ⟨f, by rw [hf, hreq], w, pair_mem_restrictGraph.2 ⟨hw, hz⟩, hφ⟩

private theorem exists_min_isRecApprox [M ⊨ Theory.zf] {d g z : ZFSet.{u}}
    (h : IsRecApprox M hM φ v d g) (hz : z ∈ d) :
    ∃ d₀ g₀, IsRecApprox M hM φ v d₀ g₀ ∧ z ∈ d₀ ∧
      ∀ d' ∈ M, d'.IsTransitive → z ∈ d' → d₀ ⊆ d' := by
  have hP : (ZFSet.powerset d).sep (· ∈ M) ∈ M := hM.sep_powerset_mem h.dom_mem
  let d₀ := d.sep fun t ↦ ∀ d' ∈ (ZFSet.powerset d).sep (· ∈ M), d'.IsTransitive → z ∈ d' → t ∈ d'
  have hd₀M : d₀ ∈ M := by
    let ψ : Language.set.Formula (Fin 2 ⊕ Fin 1) :=
      ∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl (Sum.inl 0))) ⟹
        BoundedFormula.relabel (k := 0) ![Sum.inr 0] set.isTransitiveFormula ⟹
        mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inl 1))) &0 ⟹
        mem.boundedFormula₂ (Term.var (Sum.inl (Sum.inr 0))) &0)
    refine hM.sep_mem_of_formula ψ ![⟨_, hP⟩, ⟨z, hM.mem_trans hz h.dom_mem⟩] h.dom_mem
      fun t _ ↦ ?_
    rw [Formula.Realize]
    simp only [ψ, realize_all, realize_imp, realize_rel₂, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Formula.boundedFormula_realize_relabel, hM.realize_isTransitiveFormula,
      relMap_mem, Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.forall]
    exact ⟨fun H d' hd' hT hzd' ↦ H d' (hM.mem_trans hd' hP) hd' hT hzd',
      fun H d' _ hd' hT hzd' ↦ H d' hd' hT hzd'⟩
  have hd₀T : d₀.IsTransitive := fun t ht s hs ↦ ZFSet.mem_sep.2
    ⟨h.dom_isTransitive.mem_trans hs (ZFSet.mem_sep.1 ht).1, fun d' hd' hd'T hzd' ↦
      hd'T.mem_trans hs ((ZFSet.mem_sep.1 ht).2 d' hd' hd'T hzd')⟩
  refine ⟨d₀, restrictGraph g d₀, h.restrict hd₀M hd₀T ZFSet.sep_subset,
    ZFSet.mem_sep.2 ⟨hz, fun _ _ _ hzd' ↦ hzd'⟩, fun d' hd'M hd'T hzd' t ht ↦ ?_⟩
  have hinter : d ∩ d' ∈ (ZFSet.powerset d).sep (· ∈ M) :=
    ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 fun _ hu ↦ (ZFSet.mem_inter.1 hu).1,
      hM.inter_mem h.dom_mem hd'M⟩
  exact (ZFSet.mem_inter.1 ((ZFSet.mem_sep.1 ht).2 (d ∩ d') hinter
    (h.dom_isTransitive.inter hd'T) (ZFSet.mem_inter.2 ⟨hz, hzd'⟩))).2

private theorem IsTransitive.dom_mem_of_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    {U : ZFSet.{u}} (hUM : U ∈ M) :
    ((ZFSet.sUnion (ZFSet.sUnion U)).sep fun a ↦ ∃ b, ZFSet.pair a b ∈ U) ∈ M := by
  let ψ : Language.set.Formula (Unit ⊕ Fin 1) :=
    ∃' BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inl (Sum.inl ())]
      set.pairMemFormula
  refine hM.sep_mem_of_formula ψ (fun _ ↦ ⟨U, hUM⟩) (hM.sUnion_mem (hM.sUnion_mem hUM))
    fun a _ ↦ ?_
  rw [Formula.Realize]
  simp only [ψ, realize_ex, Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula,
    Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr, Subtype.exists]
  exact ⟨fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩,
    fun ⟨b, hb⟩ ↦ ⟨b, hM.mem_of_pair_mem_right (hM.mem_trans hb hUM), hb⟩⟩

private theorem isRecApprox_sUnion_unique
    (huniq : ∀ x f : M, ∀ y₁ y₂ : M,
      φ.Realize (Sum.elim v ![x, f, y₁]) → φ.Realize (Sum.elim v ![x, f, y₂]) → y₁ = y₂)
    {S : ZFSet.{u}} (hS : ∀ g ∈ S, ∃ d, IsRecApprox M hM φ v d g)
    {a b b' : ZFSet.{u}} (hb : ZFSet.pair a b ∈ ZFSet.sUnion S)
    (hb' : ZFSet.pair a b' ∈ ZFSet.sUnion S) : b = b' := by
  obtain ⟨g₁, hg₁, hbg₁⟩ := ZFSet.mem_sUnion.1 hb
  obtain ⟨g₂, hg₂, hbg₂⟩ := ZFSet.mem_sUnion.1 hb'
  obtain ⟨d₁, hd₁⟩ := hS g₁ hg₁
  obtain ⟨d₂, hd₂⟩ := hS g₂ hg₂
  obtain ⟨a₁, ha₁, _, he₁⟩ := hd₁.pair_of_mem _ hbg₁
  obtain ⟨a₂, ha₂, _, he₂⟩ := hd₂.pair_of_mem _ hbg₂
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he₁
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he₂
  exact isRecApprox_agree huniq hd₁ hd₂ ha₁ ha₂ hbg₁ hbg₂

private theorem isRecApprox_sUnion [M ⊨ Theory.zf]
    (huniq : ∀ x f : M, ∀ y₁ y₂ : M,
      φ.Realize (Sum.elim v ![x, f, y₁]) → φ.Realize (Sum.elim v ![x, f, y₂]) → y₁ = y₂)
    {S : ZFSet.{u}} (hSM : S ∈ M)
    (hS : ∀ g ∈ S, ∃ d, IsRecApprox M hM φ v d g) :
    let U : ZFSet.{u} := ZFSet.sUnion S
    let D : ZFSet.{u} := (ZFSet.sUnion (ZFSet.sUnion U)).sep fun a ↦ ∃ b, ZFSet.pair a b ∈ U
    IsRecApprox M hM φ v D U := by
  intro U D
  have hUM : U ∈ M := hM.sUnion_mem hSM
  have hmemD {a : ZFSet.{u}} : a ∈ D ↔ ∃ b, ZFSet.pair a b ∈ U :=
    ⟨fun ha ↦ (ZFSet.mem_sep.1 ha).2,
      fun ⟨b, hb⟩ ↦ ZFSet.mem_sep.2 ⟨ZFSet.mem_sUnion_sUnion_of_pair_mem_left hb, b, hb⟩⟩
  have hdom_of {g : ZFSet.{u}} (hg : g ∈ S) : ∃ d, IsRecApprox M hM φ v d g ∧ d ⊆ D := by
    obtain ⟨d, hd⟩ := hS g hg
    exact ⟨d, hd, fun a ha ↦ let ⟨b, hb, _⟩ := hd.existsUnique_of_mem a ha
      hmemD.2 ⟨b, ZFSet.mem_sUnion_of_mem hb hg⟩⟩
  have hDT : D.IsTransitive := fun a ha c hc ↦ by
    obtain ⟨b, hb⟩ := hmemD.1 ha
    obtain ⟨g, hgS, hbg⟩ := ZFSet.mem_sUnion.1 hb
    obtain ⟨d, hd, hdD⟩ := hdom_of hgS
    obtain ⟨a', ha', _, he⟩ := hd.pair_of_mem _ hbg
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
    exact hdD (hd.dom_isTransitive.mem_trans hc ha')
  refine ⟨hM.dom_mem_of_mem hUM, hUM, hDT, fun p hp ↦ ?_,
    fun a ha ↦ let ⟨b, hb⟩ := hmemD.1 ha
      ⟨b, hb, fun b' hb' ↦ isRecApprox_sUnion_unique huniq hS hb' hb⟩,
    fun z hz ↦ ?_⟩
  · obtain ⟨g, hgS, hpg⟩ := ZFSet.mem_sUnion.1 hp
    obtain ⟨d, hd, hdD⟩ := hdom_of hgS
    obtain ⟨a, ha, b, rfl⟩ := hd.pair_of_mem p hpg
    exact ⟨a, hdD ha, b, rfl⟩
  · obtain ⟨b, hb⟩ := hmemD.1 hz
    obtain ⟨g, hgS, hbg⟩ := ZFSet.mem_sUnion.1 hb
    obtain ⟨d, hd⟩ := hS g hgS
    obtain ⟨a, ha, _, he⟩ := hd.pair_of_mem _ hbg
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
    obtain ⟨f, hf, hφ⟩ := hd.realize_of_pair_mem ha hbg
    have hreq : restrictGraph U z = restrictGraph g z := by
      ext p; simp only [mem_restrictGraph]
      refine ⟨?_, fun ⟨hp, h⟩ ↦ ⟨ZFSet.mem_sUnion_of_mem hp hgS, h⟩⟩
      rintro ⟨hpU, a', ha', b', rfl⟩
      obtain ⟨b'', hb'', -⟩ := hd.existsUnique_of_mem a' (hd.dom_isTransitive.mem_trans ha' ha)
      obtain rfl : b' = b'' :=
        isRecApprox_sUnion_unique huniq hS hpU (ZFSet.mem_sUnion_of_mem hb'' hgS)
      exact ⟨hb'', a', ha', b', rfl⟩
    exact ⟨f, by rw [hf, hreq], b, hb, hφ⟩

private theorem isRecApprox_insert [M ⊨ Theory.zf] {d g x y : ZFSet.{u}}
    (h : IsRecApprox M hM φ v d g) (hxM : x ∈ M) (hyM : y ∈ M)
    (hxD : x ∉ d) (hsub : x ⊆ d)
    (hφ : ∃ f : M, (f : ZFSet.{u}) = restrictGraph g x ∧
      φ.Realize (Sum.elim v ![⟨x, hxM⟩, f, ⟨y, hyM⟩])) :
    IsRecApprox M hM φ v (insert x d) (insert (ZFSet.pair x y) g) := by
  have hres (z : ZFSet.{u}) (hz : z ∈ insert x d) :
      restrictGraph (insert (ZFSet.pair x y) g) z = restrictGraph g z :=
    restrictGraph_eq_of_notMem (by
      rcases ZFSet.mem_insert_iff.1 hz with rfl | hzd
      · exact ZFSet.mem_irrefl z
      · exact fun hxz ↦ hxD (h.dom_isTransitive.mem_trans hxz hzd))
      fun _ ↦ ZFSet.mem_insert_iff
  have hdT : (insert x d).IsTransitive := fun a ha c hc ↦ by
    rcases ZFSet.mem_insert_iff.1 ha with rfl | had
    · exact ZFSet.mem_insert_of_mem _ (hsub hc)
    · exact ZFSet.mem_insert_of_mem _ (h.dom_isTransitive.mem_trans hc had)
  refine ⟨hM.insert_mem hxM h.dom_mem, hM.insert_mem (hM.pair_mem hxM hyM) h.graph_mem,
    hdT, ?_, ?_, ?_⟩
  · intro p hp
    rcases ZFSet.mem_insert_iff.1 hp with rfl | hpg
    · exact ⟨x, ZFSet.mem_insert _ _, y, rfl⟩
    · obtain ⟨a, ha, b, rfl⟩ := h.pair_of_mem p hpg
      exact ⟨a, ZFSet.mem_insert_of_mem _ ha, b, rfl⟩
  · intro a ha
    rcases ZFSet.mem_insert_iff.1 ha with rfl | had
    · refine ⟨y, ZFSet.mem_insert _ _, fun b hb ↦ ?_⟩
      rcases ZFSet.mem_insert_iff.1 hb with he | hbg
      · exact (ZFSet.pair_inj.1 he).2
      · obtain ⟨a', ha', _, he⟩ := h.pair_of_mem _ hbg
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he; exact (hxD ha').elim
    · obtain ⟨b, hb, hbu⟩ := h.existsUnique_of_mem a had
      refine ⟨b, ZFSet.mem_insert_of_mem _ hb, fun b' hb' ↦ ?_⟩
      rcases ZFSet.mem_insert_iff.1 hb' with he | hbg
      · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he; exact (hxD had).elim
      · exact hbu b' hbg
  · intro z hz
    rcases ZFSet.mem_insert_iff.1 hz with rfl | hzd
    · obtain ⟨f, hf, hφ'⟩ := hφ
      exact ⟨f, by rw [hf, hres z hz], y, ZFSet.mem_insert _ _, hφ'⟩
    · obtain ⟨f, hf, w, hw, hφ'⟩ := h.step z hzd
      exact ⟨f, by rw [hf, hres z hz], w, ZFSet.mem_insert_of_mem _ hw, hφ'⟩

private theorem IsTransitive.realize_isMinApproxFormula (hM : M.IsTransitive)
    (φ : Language.set.Formula (α ⊕ Fin 3)) (v : α → M) (z g : M) :
    (set.isMinApproxFormula φ).Realize (Sum.elim v ![z, g]) ↔
      ∃ d, IsRecApprox M hM φ v d g ∧ (z : ZFSet.{u}) ∈ d ∧
        ∀ d' ∈ M, d'.IsTransitive → (z : ZFSet.{u}) ∈ d' → d ⊆ d' := by
  rw [set.isMinApproxFormula, Formula.Realize]
  simp only [realize_ex, realize_inf, realize_all, realize_imp, realize_rel₂, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Formula.boundedFormula_realize_relabel,
    hM.realize_isTransitiveFormula, hM.realize_subsetFormula, relMap_mem, Function.comp_def,
    sum_elim_relabel2_l, hM.realize_isRecApproxFormula, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.snoc_zero, Subtype.forall]
  exact ⟨fun ⟨d, ⟨hap, hzd⟩, hle⟩ ↦ ⟨d, hap, hzd, hle⟩,
    fun ⟨d, hd, hzd, hle⟩ ↦ ⟨⟨d, hd.dom_mem⟩, ⟨hd, hzd⟩, hle⟩⟩

private theorem isMinRecApprox_unique
    (huniq : ∀ x f : M, ∀ y₁ y₂ : M,
      φ.Realize (Sum.elim v ![x, f, y₁]) → φ.Realize (Sum.elim v ![x, f, y₂]) → y₁ = y₂)
    {z g₁ g₂ : ZFSet.{u}}
    (h₁ : ∃ d, IsRecApprox M hM φ v d g₁ ∧ z ∈ d ∧
      ∀ d' ∈ M, d'.IsTransitive → z ∈ d' → d ⊆ d')
    (h₂ : ∃ d, IsRecApprox M hM φ v d g₂ ∧ z ∈ d ∧
      ∀ d' ∈ M, d'.IsTransitive → z ∈ d' → d ⊆ d') : g₁ = g₂ := by
  obtain ⟨d₁, hd₁, hzd₁, hle₁⟩ := h₁
  obtain ⟨d₂, hd₂, hzd₂, hle₂⟩ := h₂
  have hd : d₁ = d₂ :=
    (hle₁ d₂ hd₂.dom_mem hd₂.dom_isTransitive hzd₂).antisymm
      (hle₂ d₁ hd₁.dom_mem hd₁.dom_isTransitive hzd₁)
  subst hd; exact isRecApprox_eq_of_dom_eq huniq hd₁ hd₂

private theorem exists_isRecApprox [M ⊨ Theory.zf] [Finite α]
    (hφ : ∀ x f : M, ∃! y : M, φ.Realize (Sum.elim v ![x, f, y])) (x : M) :
    ∃ d g, IsRecApprox M hM φ v d g ∧ (x : ZFSet.{u}) ∈ d := by
  have huniq : ∀ x f : M, ∀ y₁ y₂ : M,
      φ.Realize (Sum.elim v ![x, f, y₁]) → φ.Realize (Sum.elim v ![x, f, y₂]) → y₁ = y₂ :=
    fun x f y₁ y₂ h₁ h₂ ↦ (hφ x f).unique h₁ h₂
  obtain ⟨x, hxM⟩ := x
  induction x using ZFSet.inductionOn with
  | h x ih =>
    have hmin (z : ZFSet.{u}) (hz : z ∈ x) :
        ∃ g : ZFSet.{u}, g ∈ M ∧ (∃ d, IsRecApprox M hM φ v d g ∧ z ∈ d ∧
          ∀ d' ∈ M, d'.IsTransitive → z ∈ d' → d ⊆ d') := by
      obtain ⟨d, g, hdg, hzd⟩ := ih z hz (hM.mem_trans hz hxM)
      obtain ⟨d₀, g₀, hd₀, hzd₀, hle⟩ := exists_min_isRecApprox hdg hzd
      exact ⟨g₀, hd₀.graph_mem, d₀, hd₀, hzd₀, hle⟩
    choose F hFM hFspec using fun z : x ↦ hmin z.val z.prop
    classical
    let F' : ZFSet.{u} → ZFSet.{u} := fun z ↦ if hz : z ∈ x then F ⟨z, hz⟩ else ∅
    have hSM : (ZFSet.range fun z : x ↦ F' z) ∈ M :=
      hM.range_mem_of_formula (set.isMinApproxFormula φ) v hxM
        (fun z hz ↦ by simp only [F', dite_eq_left hz]; exact hFM ⟨z, hz⟩)
        (fun z g hz ↦ by
          rw [hM.realize_isMinApproxFormula]; simp only [F', dite_eq_left hz]
          exact ⟨fun hg ↦ isMinRecApprox_unique huniq hg (hFspec ⟨z, hz⟩),
            fun he ↦ he ▸ hFspec ⟨z, hz⟩⟩)
    have hU := isRecApprox_sUnion huniq hSM fun g hg ↦ by
      obtain ⟨⟨z, hz⟩, rfl⟩ := ZFSet.mem_range.1 hg
      simp only [F', dite_eq_left hz]
      exact let ⟨d, hd, _, _⟩ := hFspec ⟨z, hz⟩; ⟨d, hd⟩
    set U : ZFSet.{u} := ZFSet.sUnion (ZFSet.range fun z : x ↦ F' z)
    set D : ZFSet.{u} := (ZFSet.sUnion (ZFSet.sUnion U)).sep fun a ↦ ∃ b, ZFSet.pair a b ∈ U
    have hsub : x ⊆ D := fun z hz ↦ by
      obtain ⟨d, hd, hzd, -⟩ := hFspec ⟨z, hz⟩
      obtain ⟨b, hb, -⟩ := hd.existsUnique_of_mem z hzd
      have hbU : ZFSet.pair z b ∈ U :=
        ZFSet.mem_sUnion_of_mem hb (ZFSet.mem_range.2 ⟨⟨z, hz⟩, by simp [F', hz]⟩)
      exact ZFSet.mem_sep.2 ⟨ZFSet.mem_sUnion_sUnion_of_pair_mem_left hbU, b, hbU⟩
    by_cases hxD : x ∈ D
    · exact ⟨D, U, hU, hxD⟩
    · have hfM : restrictGraph U x ∈ M := hM.restrictGraph_mem hU.graph_mem hxM
      obtain ⟨y, hy, -⟩ := hφ ⟨x, hxM⟩ ⟨_, hfM⟩
      exact ⟨insert x D, insert (ZFSet.pair x y) U,
        isRecApprox_insert hU hxM y.prop hxD hsub ⟨⟨_, hfM⟩, rfl, hy⟩,
        ZFSet.mem_insert x D⟩

/-- **Existence and uniqueness of recursion in a transitive class satisfying ZF.** If `φ` defines
a total function in `M` on pairs `(x, f)`, then `φ.recursion` defines a total function in `M`. -/
theorem IsTransitive.realize_recursion_existsUnique (hM : M.IsTransitive) [M ⊨ Theory.zf]
    [Finite α] (φ : Language.set.Formula (α ⊕ Fin 3)) (v : α → M)
    (hφ : ∀ x f : M, ∃! y : M, φ.Realize (Sum.elim v ![x, f, y])) (x : M) :
    ∃! y : M, φ.recursion.Realize (Sum.elim v ![x, y]) := by
  have huniq : ∀ x f : M, ∀ y₁ y₂ : M,
      φ.Realize (Sum.elim v ![x, f, y₁]) → φ.Realize (Sum.elim v ![x, f, y₂]) → y₁ = y₂ :=
    fun x f y₁ y₂ h₁ h₂ ↦ (hφ x f).unique h₁ h₂
  obtain ⟨d, g, hdg, hxd⟩ := exists_isRecApprox hφ x
  obtain ⟨y, hy, -⟩ := hdg.existsUnique_of_mem x hxd
  refine ⟨⟨y, hM.mem_of_pair_mem_right (hM.mem_trans hy hdg.graph_mem)⟩,
    (hM.realize_recursion_iff_exists φ v x _).2 ⟨d, g, hdg, hxd, hy⟩, fun y' hy' ↦ ?_⟩
  obtain ⟨d', g', hdg', hxd', hy'g⟩ := (hM.realize_recursion_iff_exists φ v x y').1 hy'
  exact Subtype.ext (isRecApprox_agree huniq hdg' hdg hxd' hxd hy'g hy)

/-- **Transfinite `∈`-recursion in a transitive class satisfying ZF.** If `φ` defines a total
function in `M` on pairs `(x, f)`, there is a unique function `F : M → M` such that for every
`x : M`, the restricted graph `F ↾ x` lies in `M`, `M ⊨ φ(x, F ↾ x, F x)`, and
`M ⊨ φ.recursion(x, y) ↔ y = F x`. -/
theorem IsTransitive.existsUnique_fun_of_recursion (hM : M.IsTransitive) [M ⊨ Theory.zf]
    [Finite α] (φ : Language.set.Formula (α ⊕ Fin 3)) (v : α → M)
    (hφ : ∀ x f : M, ∃! y : M, φ.Realize (Sum.elim v ![x, f, y])) :
    ∃! F : M → M,
      (∀ x : M,
        ∃ hfx : (ZFSet.range fun z : (x : ZFSet.{u}) ↦
          ZFSet.pair z.val (F ⟨z.val, hM.mem_trans z.prop x.prop⟩).val) ∈ M,
        φ.Realize (Sum.elim v ![x, ⟨_, hfx⟩, F x])) ∧
      ∀ x y : M, φ.recursion.Realize (Sum.elim v ![x, y]) ↔ y = F x := by
  have heu := hM.realize_recursion_existsUnique φ v hφ
  choose F hF hFu using heu
  refine ⟨F, ⟨fun x ↦ ?_, fun x y ↦ ⟨fun hy ↦ hFu x y hy, fun hy ↦ hy ▸ hF x⟩⟩,
    fun F' hF' ↦ funext fun x ↦ ((hF'.2 x (F x)).1 (hF x)).symm⟩
  obtain ⟨d, g, hdg, hxd, hy⟩ := (hM.realize_recursion_iff_exists φ v x (F x)).1 (hF x)
  obtain ⟨f, hf, hφx⟩ := hdg.realize_of_pair_mem hxd hy
  have hfeq : (f : ZFSet.{u}) = ZFSet.range fun z : (x : ZFSet.{u}) ↦
      ZFSet.pair z.val (F ⟨z.val, hM.mem_trans z.prop x.prop⟩).val := by
    classical
    let F' : ZFSet.{u} → ZFSet.{u} := fun a ↦ if ha : a ∈ M then (F ⟨a, ha⟩).val else ∅
    have hr := restrictGraph_eq_range (F := F')
      (fun a ha ↦ hdg.existsUnique_of_mem a (hdg.dom_isTransitive.mem_trans ha hxd)) fun a ha ↦ by
      have had := hdg.dom_isTransitive.mem_trans ha hxd
      obtain ⟨b, hb, -⟩ := hdg.existsUnique_of_mem a had
      have hFb : (⟨b, hM.mem_of_pair_mem_right (hM.mem_trans hb hdg.graph_mem)⟩ : M) =
          F ⟨a, hM.mem_trans ha x.prop⟩ :=
        hFu _ _ ((hM.realize_recursion_iff_exists φ v _ _).2 ⟨d, g, hdg, had, hb⟩)
      simpa only [F', dite_eq_left (hM.mem_trans ha x.prop),
        show (F ⟨a, hM.mem_trans ha x.prop⟩).val = b from congrArg Subtype.val hFb.symm] using hb
    rw [hf, hr]
    exact congrArg ZFSet.range (funext fun z ↦ by
      simp only [F', dite_eq_left (hM.mem_trans z.prop x.prop)])
  exact ⟨hfeq ▸ f.prop, by
    have harg : (⟨_, hfeq ▸ f.prop⟩ : M) = f := Subtype.ext hfeq.symm
    simpa only [harg] using hφx⟩

/-- Any function `F : M → M` satisfying the recursion clause of `φ` is uniquely characterized by
`φ.recursion` in `M`. -/
theorem IsTransitive.realize_recursion_eq_iff (hM : M.IsTransitive) [M ⊨ Theory.zf]
    [Finite α] (φ : Language.set.Formula (α ⊕ Fin 3)) (v : α → M)
    (hφ : ∀ x f : M, ∃! y : M, φ.Realize (Sum.elim v ![x, f, y]))
    {F : M → M}
    (hF : ∀ x : M,
      ∃ hfx : (ZFSet.range fun z : (x : ZFSet.{u}) ↦
        ZFSet.pair z.val (F ⟨z.val, hM.mem_trans z.prop x.prop⟩).val) ∈ M,
      φ.Realize (Sum.elim v ![x, ⟨_, hfx⟩, F x]))
    (x y : M) :
    φ.recursion.Realize (Sum.elim v ![x, y]) ↔ y = F x := by
  obtain ⟨G, ⟨hG, hGrec⟩, -⟩ := hM.existsUnique_fun_of_recursion φ v hφ
  have hFG : F = G := funext fun z ↦ by
    obtain ⟨z, hzM⟩ := z
    induction z using ZFSet.inductionOn with
    | h z ih =>
      obtain ⟨hfF, hφF⟩ := hF ⟨z, hzM⟩; obtain ⟨hfG, hφG⟩ := hG ⟨z, hzM⟩
      have heq :
          (ZFSet.range fun w : z ↦ ZFSet.pair w.val (F ⟨w.val, hM.mem_trans w.prop hzM⟩).val) =
          ZFSet.range fun w : z ↦ ZFSet.pair w.val (G ⟨w.val, hM.mem_trans w.prop hzM⟩).val :=
        congrArg ZFSet.range (funext fun w ↦ by rw [ih w.val w.prop (hM.mem_trans w.prop hzM)])
      have harg : (⟨_, hfG⟩ : M) = ⟨_, hfF⟩ := Subtype.ext heq.symm
      exact (hφ _ _).unique (by simpa only [harg] using hφF) hφG
  rw [hFG]; exact hGrec x y

/-! ### Absoluteness of recursion -/

/-- **Absoluteness of recursion between transitive classes satisfying ZF.** If `M ⊆ N` are
transitive classes satisfying ZF and `φ` defines a total function on each with the same truth value
at all elements of `M`, then `φ.recursion` has the same truth value in `M` and in `N` at all
elements of `M`. -/
theorem IsTransitive.realize_recursion_inclusion_iff
    (hM : M.IsTransitive) (hN : N.IsTransitive) [M ⊨ Theory.zf] [N ⊨ Theory.zf]
    [Finite α] (hMN : M ⊆ N) (φ : Language.set.Formula (α ⊕ Fin 3)) (v : α → M)
    (hφM : ∀ x f : M, ∃! y : M, φ.Realize (Sum.elim v ![x, f, y]))
    (hφN : ∀ x f : N, ∃! y : N, φ.Realize (Sum.elim (Set.inclusion hMN ∘ v) ![x, f, y]))
    (habs : ∀ x f y : M,
      φ.Realize (Sum.elim (Set.inclusion hMN ∘ v)
          ![Set.inclusion hMN x, Set.inclusion hMN f, Set.inclusion hMN y]) ↔
        φ.Realize (Sum.elim v ![x, f, y]))
    (x y : M) :
    φ.recursion.Realize (Sum.elim (Set.inclusion hMN ∘ v)
        ![Set.inclusion hMN x, Set.inclusion hMN y]) ↔
      φ.recursion.Realize (Sum.elim v ![x, y]) := by
  obtain ⟨F, ⟨hF, hFrec⟩, -⟩ := hM.existsUnique_fun_of_recursion φ v hφM
  obtain ⟨G, ⟨hG, hGrec⟩, -⟩ :=
    hN.existsUnique_fun_of_recursion φ (Set.inclusion hMN ∘ v) hφN
  have hagree (z : M) : G (Set.inclusion hMN z) = Set.inclusion hMN (F z) := by
    obtain ⟨z, hzM⟩ := z
    induction z using ZFSet.inductionOn with
    | h z ih =>
      obtain ⟨hfF, hφF⟩ := hF ⟨z, hzM⟩
      obtain ⟨hfG, hφG⟩ := hG (Set.inclusion hMN ⟨z, hzM⟩)
      have heq : (ZFSet.range fun w : z ↦
            ZFSet.pair w.val (G ⟨w.val, hN.mem_trans w.prop (hMN hzM)⟩).val) =
          ZFSet.range fun w : z ↦
            ZFSet.pair w.val (F ⟨w.val, hM.mem_trans w.prop hzM⟩).val :=
        congrArg ZFSet.range (funext fun w ↦
          congrArg (ZFSet.pair w.val)
            (congrArg Subtype.val (ih w.val w.prop (hM.mem_trans w.prop hzM))))
      have harg : (⟨_, hfG⟩ : N) = Set.inclusion hMN ⟨_, hfF⟩ := Subtype.ext heq
      have h1 := (habs ⟨z, hzM⟩ ⟨_, hfF⟩ (F ⟨z, hzM⟩)).2 hφF
      exact (hφN _ _).unique hφG (by simpa only [harg] using h1)
  rw [hGrec, hFrec, hagree x]
  exact (Set.inclusion_injective hMN).eq_iff

/-- If `M ⊆ N` are transitive classes satisfying ZF and `φ` is absolute between them and defines a
total function on each, the recursive function computed in `N` extends the one computed in `M`. -/
theorem IsTransitive.recursion_fun_inclusion_eq
    (hM : M.IsTransitive) (hN : N.IsTransitive) [M ⊨ Theory.zf] [N ⊨ Theory.zf]
    [Finite α] (hMN : M ⊆ N) (φ : Language.set.Formula (α ⊕ Fin 3)) (v : α → M)
    (hφM : ∀ x f : M, ∃! y : M, φ.Realize (Sum.elim v ![x, f, y]))
    (hφN : ∀ x f : N, ∃! y : N, φ.Realize (Sum.elim (Set.inclusion hMN ∘ v) ![x, f, y]))
    (habs : ∀ x f y : M,
      φ.Realize (Sum.elim (Set.inclusion hMN ∘ v)
          ![Set.inclusion hMN x, Set.inclusion hMN f, Set.inclusion hMN y]) ↔
        φ.Realize (Sum.elim v ![x, f, y]))
    {FM : M → M} {FN : N → N}
    (hFM : ∀ x y : M, φ.recursion.Realize (Sum.elim v ![x, y]) ↔ y = FM x)
    (hFN : ∀ x y : N,
      φ.recursion.Realize (Sum.elim (Set.inclusion hMN ∘ v) ![x, y]) ↔ y = FN x)
    (x : M) :
    (FN (Set.inclusion hMN x) : ZFSet.{u}) = FM x := by
  have h := (hM.realize_recursion_inclusion_iff hN hMN φ v hφM hφN habs x (FM x)).2
    ((hFM x (FM x)).2 rfl)
  exact congrArg Subtype.val ((hFN _ _).1 h).symm

end RecursionTheorem

end ZFClass
