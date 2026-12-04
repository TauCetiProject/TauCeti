/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAlgGeom.Quadratic.Standard.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.GroupTheory.Commutator.Basic
import TauCeti.Data.List.Forall2
import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.Logic.Function.Extend

/-!
# Solutions of standard quadratic equations

The atoms of a standard quadratic equation `r₁ ⋯ r_k d = 1` are words in pairwise disjoint sets of
variables, so their values can be prescribed independently, and the values of each atom are closed
under conjugation: standard equations are *separable* and their atoms have *complete spectrum*
([VAR-I], §2).

This file proves separability and complete spectrum for standard quadratic equations, defines
degenerate, commutative and general-position points, treats solutions of the orientable commutator
equations (including the genus-two obstruction to general position), records the genus-one equation
`[x, y] = [a, b]` and its solutions, and gives concrete examples of solutions in general position.

## Main definitions

* `Standard.IsDegenerate`, `Standard.IsCommutative`, `Standard.IsGeneralPosition`: a point at
  which some atom vanishes, at which consecutive atoms commute, at which no two consecutive atoms
  commute.
* `TauCeti.GroupAlgGeom.Quadratic.oneCommutatorEquation a b`: the equation `[x, y] = [a, b]` over
  `G`.

## Main results

* `TauCeti.GroupAlgGeom.Quadratic.Standard.exists_map_eval_atoms_eq`: separability, values that
  each atom takes at some point are taken by all the atoms at one point.
* `TauCeti.GroupAlgGeom.Quadratic.Standard.exists_eval_eq_of_mem_atoms_of_isConj`: complete
  spectrum, the values of an atom are closed under conjugation. This holds for every word in the
  variables alone (`FreeGroup.exists_lift_eq_of_isConj`) and for every conjugate `z⁻¹ c z` of a
  coefficient by a variable, whose values are exactly the conjugates of the image of `c`
  (`TauCeti.GroupAlgGeom.exists_eval_inv_mul_inl_mul_eq_iff_isConj`).
* `TauCeti.GroupAlgGeom.Quadratic.Standard.isDegenerate_iff_of_genus_eq_zero`,
  `TauCeti.GroupAlgGeom.Quadratic.Standard.not_isDegenerate_of_genus_eq_zero_of_injective`: a
  point is degenerate for an equation of genus `0` exactly when a coefficient `cⱼ` is mapped to
  `1`, so never when the coefficients embed.
* `TauCeti.GroupAlgGeom.Quadratic.Standard.isCommutative_of_mem_V_genusTwo`: every solution of
  `[x₁, y₁][x₂, y₂] = 1` is commutative, so this equation has no solution in general position.
* `TauCeti.GroupAlgGeom.Quadratic.isStandard_oneCommutatorEquation`: `[x, y] = [a, b]` is a
  standard orientable quadratic equation of genus one.
* `TauCeti.GroupAlgGeom.Quadratic.isGeneralPosition_genusThree`: `[x₁, y₁][x₂, y₂][x₃, y₃] = 1`
  has a solution in general position in `F(a, b)`.

## References

* [IFT] O. Kharlampovich, A. Myasnikov, *Implicit function theorem over free groups*, J. Algebra
  290 (2005), §2.7, Definitions 3–5.
* [VAR-I] O. Kharlampovich, A. Myasnikov, *Irreducible affine varieties over a free group. I:
  Irreducibility of quadratic equations and Nullstellensatz*, J. Algebra 200 (1998), §2,
  Definitions 14–16 and the proof of Proposition 5.
-/

public section

open Monoid.Coprod
open scoped commutatorElement

namespace TauCeti.GroupAlgGeom.Quadratic

variable {G H X : Type*} [Group G] [Group H]

namespace Standard

/-! ### Separability and complete spectrum -/

section Atoms

variable {S : Standard G X} {ι : G →* H}

-- Values of the words `F i` can be prescribed independently when, along an injective `e`, each
-- `F i` depends only on the variables `e a` with `p a = i`.
private theorem exists_map_eval_ofFn_eq {k : ℕ} {K : Type*} {e : K → X} (he : e.Injective)
    (p : K → Fin k) {F : Fin k → GX G X}
    (hF : ∀ i, DependsOn (fun v : X → H => eval ι v (F i)) (e '' (p ⁻¹' {i})))
    {l : List H} (h : List.Forall₂ (fun r a => ∃ v : X → H, eval ι v r = a) (List.ofFn F) l) :
    ∃ v : X → H, (List.ofFn F).map (eval ι v) = l := by
  obtain ⟨a, ha, rfl⟩ := List.forall₂_ofFn_left_iff.1 h
  choose V hV using ha
  refine ⟨Function.extend e (fun a => V (p a) (e a)) 1, ?_⟩
  rw [List.map_ofFn, List.ofFn_inj]
  funext i
  exact ((he.factorsThrough _).apply_extend_eq_apply 1 (hF i)).trans (hV i)

/-- **Separability.** The atoms of a standard quadratic equation are words in pairwise disjoint
sets of variables, so values that each atom takes at some point are taken by all the atoms at one
point. -/
theorem exists_map_eval_atoms_eq {l : List H}
    (h : List.Forall₂ (fun r a => ∃ v : X → H, eval ι v r = a) S.atoms l) :
    ∃ v : X → H, S.atoms.map (eval ι v) = l := by
  cases S with
  | orientable n hn x y inj =>
    rw [atoms_orientable] at h ⊢
    refine exists_map_eval_ofFn_eq inj (Sum.elim id id) (fun i v w hvw => ?_) h
    simp_all [map_commutatorElement]
  | orientableCoeff n m hnm x y z inj c hc d hd =>
    rw [atoms_orientableCoeff, ← List.ofFn_fin_append] at h ⊢
    refine exists_map_eval_ofFn_eq inj
      (Sum.elim (Sum.elim (Fin.castAdd m) (Fin.castAdd m)) (Fin.natAdd n)) (fun i v w hvw => ?_) h
    induction i using Fin.addCases <;> simp_all [Sum.forall, map_commutatorElement]
  | nonorientable n hn x inj =>
    rw [atoms_nonorientable] at h ⊢
    refine exists_map_eval_ofFn_eq inj id (fun i v w hvw => ?_) h
    simp_all
  | nonorientableCoeff n m hn x z inj c hc d hd =>
    rw [atoms_nonorientableCoeff, ← List.ofFn_fin_append] at h ⊢
    refine exists_map_eval_ofFn_eq inj (Sum.elim (Fin.castAdd m) (Fin.natAdd n))
      (fun i v w hvw => ?_) h
    induction i using Fin.addCases <;> simp_all

-- Each atom is a word in the variables alone, a commutator or a square, or the conjugate
-- `z⁻¹ c z` of a coefficient.
private theorem exists_inr_eq_or_exists_conj_eq_of_mem_atoms :
    ∀ r ∈ S.atoms, (∃ w : FreeGroup X, inr w = r) ∨
      ∃ (z : X) (c : G), (inr (FreeGroup.of z))⁻¹ * inl c * inr (FreeGroup.of z) = r := by
  have hcomm (a b : X) : (inr ⁅(FreeGroup.of a)⁻¹, (FreeGroup.of b)⁻¹⁆ : GX G X) =
      ⁅(inr (FreeGroup.of a) : GX G X)⁻¹, (inr (FreeGroup.of b))⁻¹⁆ := by
    simp [map_commutatorElement]
  cases S <;> simp only [atoms_orientable, atoms_orientableCoeff, atoms_nonorientable,
    atoms_nonorientableCoeff, List.forall_mem_append, List.forall_mem_ofFn_iff]
  · exact fun i => .inl ⟨_, hcomm ..⟩
  · exact ⟨fun i => .inl ⟨_, hcomm ..⟩, fun j => .inr ⟨_, _, rfl⟩⟩
  · exact fun i => .inl ⟨_, map_pow ..⟩
  · exact ⟨fun i => .inl ⟨_, map_pow ..⟩, fun j => .inr ⟨_, _, rfl⟩⟩

/-- **Complete spectrum.** The values of an atom of a standard quadratic equation are closed under
conjugation. -/
theorem exists_eval_eq_of_mem_atoms_of_isConj {r : GX G X} (hr : r ∈ S.atoms) (v : X → H) {a : H}
    (ha : IsConj (eval ι v r) a) : ∃ w : X → H, eval ι w r = a := by
  obtain ⟨u, rfl⟩ | ⟨z, c, rfl⟩ := exists_inr_eq_or_exists_conj_eq_of_mem_atoms r hr
  · rw [eval_inr] at ha
    simpa only [eval_inr] using FreeGroup.exists_lift_eq_of_isConj v ha
  · exact exists_eval_inv_mul_inl_mul_eq_iff_isConj.2
      ((exists_eval_inv_mul_inl_mul_eq_iff_isConj.1 ⟨v, rfl⟩).trans ha)

end Atoms

/-! ### Degenerate, commutative and general-position solutions -/

section Solutions

variable (S : Standard G X) (ι : G →* H) (v : X → H)

/-- A point `v` is degenerate for a standard quadratic equation `r₁ ⋯ r_k d = 1` when some atom
`rᵢ` vanishes at `v`. -/
def IsDegenerate : Prop :=
  ∃ r ∈ S.atoms, eval ι v r = 1

/-- A point `v` is commutative for a standard quadratic equation `r₁ ⋯ r_k d = 1` when the values
of consecutive atoms `rᵢ` and `rᵢ₊₁` at `v` commute. -/
def IsCommutative : Prop :=
  (S.atoms.map (eval ι v)).IsChain Commute

/-- A point `v` is in general position for a standard quadratic equation `r₁ ⋯ r_k d = 1` when
the values of no two consecutive atoms `rᵢ` and `rᵢ₊₁` at `v` commute. -/
def IsGeneralPosition : Prop :=
  (S.atoms.map (eval ι v)).IsChain fun a b => ¬Commute a b

theorem isDegenerate_iff : S.IsDegenerate ι v ↔ ∃ r ∈ S.atoms, eval ι v r = 1 := Iff.rfl

theorem isCommutative_iff : S.IsCommutative ι v ↔ (S.atoms.map (eval ι v)).IsChain Commute :=
  Iff.rfl

theorem isGeneralPosition_iff :
    S.IsGeneralPosition ι v ↔ (S.atoms.map (eval ι v)).IsChain fun a b => ¬Commute a b :=
  Iff.rfl

variable {S ι v}

/-- A standard quadratic equation of genus `0` is `∏ⱼ zⱼ⁻¹ cⱼ zⱼ d = 1`, so a point is degenerate
for it exactly when some coefficient `cⱼ` is mapped to `1`. -/
theorem isDegenerate_iff_of_genus_eq_zero (hg : S.genus = 0) :
    S.IsDegenerate ι v ↔ ∃ c ∈ S.coeffs.tail, ι c = 1 := by
  cases S <;> simp only [genus_orientable, genus_orientableCoeff, genus_nonorientable,
    genus_nonorientableCoeff] at hg <;> subst hg <;>
    simp_all [isDegenerate_iff, List.mem_ofFn, mul_assoc, inv_mul_eq_one]

/-- When the coefficients embed into `H`, a standard quadratic equation of genus `0` has no
degenerate point, since its atoms are conjugates of the nontrivial coefficients `cⱼ`. -/
theorem not_isDegenerate_of_genus_eq_zero_of_injective (hg : S.genus = 0)
    (hι : Function.Injective ι) : ¬S.IsDegenerate ι v := by
  rw [isDegenerate_iff_of_genus_eq_zero hg]
  rintro ⟨c, hc, h⟩
  exact ne_one_of_mem_coeffs (List.mem_of_mem_tail hc) ((map_eq_one_iff ι hι).1 h)

/-- With at least two atoms, a point in general position is not commutative. -/
theorem IsGeneralPosition.not_isCommutative (h : S.IsGeneralPosition ι v)
    (hS : 2 ≤ S.atomicRank) : ¬S.IsCommutative ι v := by
  rw [isGeneralPosition_iff] at h; rw [isCommutative_iff]; rw [atomicRank_def] at hS
  obtain ⟨a, b, l, hl⟩ : ∃ a b l, S.atoms.map (eval ι v) = a :: b :: l := by
    match h' : S.atoms.map (eval ι v) with
    | [] => simp_all
    | [_] => rw [← List.length_map (eval ι v), h'] at hS; simp at hS
    | a :: b :: l => exact ⟨a, b, l, rfl⟩
  rw [hl, List.isChain_cons_cons] at h ⊢
  exact fun h' => h.1 h'.1

/-- Composing a point with an injective `G`-homomorphism neither creates nor destroys
commutativity. -/
theorem isCommutative_comp_iff {K : Type*} [Group K] {ιK : G →* K} (f : GHom ι ιK)
    (hf : Function.Injective f) : S.IsCommutative ιK (f ∘ v) ↔ S.IsCommutative ι v := by
  have h : S.atoms.map (eval ιK (f ∘ v)) = (S.atoms.map (eval ι v)).map f := by
    simp [Function.comp_def]
  rw [isCommutative_iff, isCommutative_iff, h, List.isChain_map]
  exact ⟨(·.imp fun _ _ => Commute.of_map hf), (·.imp fun _ _ h => h.map f)⟩

end Solutions

/-! ### Solutions of the commutator equations -/

section Commutators

variable {n : ℕ} {x y : Fin n → X}

/-- A point at which the two variables of each commutator take commuting values is a solution of
`∏ᵢ₌₁ⁿ [xᵢ, yᵢ] = 1`. -/
theorem mem_V_orientable_of_commute (ι : G →* H) (hn : 0 < n) (inj : (Sum.elim x y).Injective)
    {v : X → H} (hv : ∀ i, Commute (v (x i)) (v (y i))) :
    v ∈ V ι {(orientable n hn x y inj).toWord} := by
  rw [mem_V_toWord_iff, constant_orientable, map_one, mul_one]
  exact List.prod_eq_one <| by
    simp [map_commutatorElement, commutatorElement_eq_one_iff_commute, hv]

/-- The trivial point is a solution of `∏ᵢ₌₁ⁿ [xᵢ, yᵢ] = 1`. -/
theorem one_mem_V_orientable (ι : G →* H) (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    1 ∈ V ι {(orientable n hn x y inj).toWord} :=
  mem_V_orientable_of_commute ι hn inj fun _ => .one_left 1

/-- The trivial solution of `∏ᵢ₌₁ⁿ [xᵢ, yᵢ] = 1` is degenerate. -/
theorem isDegenerate_one_orientable (ι : G →* H) (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    (orientable n hn x y inj).IsDegenerate ι 1 :=
  ⟨_, (atoms_orientable (G := G) hn inj).symm ▸ List.mem_ofFn.2 ⟨⟨0, hn⟩, rfl⟩,
    by simp [map_commutatorElement]⟩

/-- The trivial solution of `∏ᵢ₌₁ⁿ [xᵢ, yᵢ] = 1` is commutative. -/
theorem isCommutative_one_orientable (ι : G →* H) (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    (orientable n hn x y inj).IsCommutative ι 1 := by
  have h : ∀ r ∈ (orientable (G := G) n hn x y inj).atoms, eval ι 1 r = 1 := by
    simp [List.mem_ofFn, map_commutatorElement]
  rw [isCommutative_iff, List.map_congr_left h, List.map_const']
  exact List.isChain_replicate_of_rel _ (Commute.refl 1)

/-- Every solution of the genus-two equation `[x₁, y₁][x₂, y₂] = 1` is commutative: the values of
its two atoms are inverse to each other. -/
theorem isCommutative_of_mem_V_genusTwo {ι : G →* H} {v : X → H} {x y : Fin 2 → X}
    (inj : (Sum.elim x y).Injective) (hv : v ∈ V ι {(orientable 2 two_pos x y inj).toWord}) :
    (orientable 2 two_pos x y inj).IsCommutative ι v := by
  rw [mem_V_toWord_iff, constant_orientable, map_one, mul_one] at hv
  rw [isCommutative_iff]
  simp only [atoms_orientable, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, List.isChain_cons_cons, List.isChain_singleton,
    and_true] at hv ⊢
  rw [mul_eq_one_iff_eq_inv.1 hv]
  exact (Commute.refl _).inv_left

/-- The genus-two equation `[x₁, y₁][x₂, y₂] = 1` has no solution in general position. -/
theorem not_isGeneralPosition_of_mem_V_genusTwo {ι : G →* H} {v : X → H} {x y : Fin 2 → X}
    (inj : (Sum.elim x y).Injective) (hv : v ∈ V ι {(orientable 2 two_pos x y inj).toWord}) :
    ¬(orientable 2 two_pos x y inj).IsGeneralPosition ι v := fun h =>
  h.not_isCommutative (by simp) (isCommutative_of_mem_V_genusTwo inj hv)

end Commutators

end Standard

/-! ### The equation `[x, y] = [a, b]` -/

section OneCommutator

variable (a b : G)

/-- The equation `[x, y] = [a, b]` over `G`, where `[x, y] = x⁻¹ y⁻¹ x y`: the element
`[x, y] [a, b]⁻¹` of `G[x, y]`. -/
def oneCommutatorEquation : GX G (Fin 2) :=
  ⁅(inr (FreeGroup.of 0) : GX G (Fin 2))⁻¹, (inr (FreeGroup.of 1))⁻¹⁆ * inl ⁅a⁻¹, b⁻¹⁆⁻¹

/-- The left side `[x, y] [a, b]⁻¹` of the equation `[x, y] = [a, b]`. -/
theorem oneCommutatorEquation_def : oneCommutatorEquation a b =
    ⁅(inr (FreeGroup.of 0) : GX G (Fin 2))⁻¹, (inr (FreeGroup.of 1))⁻¹⁆ * inl ⁅a⁻¹, b⁻¹⁆⁻¹ := (rfl)

/-- The equation `[x, y] = [a, b]` is a standard orientable quadratic equation of genus one: it
has a nontrivial constant if `a` and `b` do not commute, and is `[x, y] = 1` otherwise. -/
theorem isStandard_oneCommutatorEquation :
    ∃ S : Standard G (Fin 2),
      S.toWord = oneCommutatorEquation a b ∧ S.IsOrientable ∧ S.genus = 1 := by
  by_cases hd : ⁅a⁻¹, b⁻¹⁆⁻¹ = 1
  · exact ⟨.orientable 1 one_pos ![0] ![1] (by decide),
      by simp [Standard.toWord_def, oneCommutatorEquation_def, hd], by simp, by simp⟩
  · exact ⟨.orientableCoeff 1 0 one_pos ![0] ![1] Fin.elim0 (by decide) Fin.elim0
      (fun j => j.elim0) _ hd, by simp [Standard.toWord_def, oneCommutatorEquation_def],
      by simp, by simp⟩

variable {a b} {ι : G →* H} {v : Fin 2 → H}

/-- The value of the left side of `[x, y] = [a, b]` at a pair. -/
@[simp]
theorem eval_oneCommutatorEquation : eval ι v (oneCommutatorEquation a b) =
    ⁅(v 0)⁻¹, (v 1)⁻¹⁆ * ⁅(ι a)⁻¹, (ι b)⁻¹⁆⁻¹ := by
  simp [oneCommutatorEquation_def, map_commutatorElement]

/-- The solutions of `[x, y] = [a, b]` are the pairs with the commutator of `(a, b)`. -/
theorem mem_V_oneCommutatorEquation :
    v ∈ V ι {oneCommutatorEquation a b} ↔ ⁅(v 0)⁻¹, (v 1)⁻¹⁆ = ⁅(ι a)⁻¹, (ι b)⁻¹⁆ := by
  simp [mul_eq_one_iff_eq_inv]

end OneCommutator

/-! ### Examples -/

section Examples

/-- In `F(a, b)`, the point `x₁ = a`, `y₁ = b`, `x₂ = b`, `y₂ = a²`, `x₃ = a`, `y₃ = a⁻¹ b a` is a
solution of the genus-three equation `[x₁, y₁][x₂, y₂][x₃, y₃] = 1` in general position. -/
theorem isGeneralPosition_genusThree :
    let S : Standard (FreeGroup (Fin 2)) (Fin 3 ⊕ Fin 3) :=
      .orientable 3 (by omega) Sum.inl Sum.inr (by simp [Function.injective_id])
    let v : Fin 3 ⊕ Fin 3 → FreeGroup (Fin 2) := Sum.elim ![.of 0, .of 1, .of 0]
      ![.of 1, .of 0 ^ 2, (.of 0)⁻¹ * .of 1 * .of 0]
    v ∈ V (.id _) {S.toWord} ∧ S.IsGeneralPosition (.id _) v := by
  intro S v
  refine ⟨?_, ?_⟩
  · simp only [S, v, Standard.mem_V_toWord_iff, Standard.atoms_orientable,
      Standard.constant_orientable, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, _root_.map_one, map_commutatorElement, _root_.map_inv,
      eval_inr, FreeGroup.lift_apply_of, mul_one]
    decide
  · simp only [S, v, Standard.isGeneralPosition_iff, Standard.atoms_orientable, List.ofFn_succ,
      List.ofFn_zero, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton,
      map_commutatorElement, _root_.map_inv, eval_inr, FreeGroup.lift_apply_of, Commute,
      SemiconjBy, and_true]
    decide

/-- Over `F(a, b)`, `z₁⁻¹ a z₁ · z₂⁻¹ b z₂ · z₃⁻¹ a z₃ · (a b a)⁻¹ = 1` is a standard quadratic
equation of type (2), orientable of genus `0` with atomic rank `3` and Euler characteristic `-2`.
The trivial point is a solution in general position: the adjacent atom values are `a`, `b`,
`a`. -/
theorem isGeneralPosition_conjugates :
    let S : Standard (FreeGroup (Fin 2)) (Fin 3) :=
      .orientableCoeff 0 3 (by omega) Fin.elim0 Fin.elim0 id (by decide) ![.of 0, .of 1, .of 0]
        (by decide) (.of 0 * .of 1 * .of 0)⁻¹ (by decide)
    S.IsOrientable ∧ S.genus = 0 ∧ S.atomicRank = 3 ∧ S.eulerChar = -2 ∧
      1 ∈ V (.id _) {S.toWord} ∧ S.IsGeneralPosition (.id _) 1 := by
  intro S
  refine ⟨by simp [S], by simp [S], by simp [S], by simp [S], ?_, ?_⟩
  · simp only [S, Standard.mem_V_toWord_iff, Standard.atoms_orientableCoeff,
      Standard.constant_orientableCoeff, List.ofFn_succ, List.ofFn_zero, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, _root_.map_mul, _root_.map_inv,
      eval_inr, eval_inl, mul_one]
    decide
  · simp only [S, Standard.isGeneralPosition_iff, Standard.atoms_orientableCoeff, List.ofFn_succ,
      List.ofFn_zero, List.nil_append, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, _root_.map_mul, _root_.map_inv, eval_inr, eval_inl, Commute,
      SemiconjBy, and_true]
    decide

end Examples

end TauCeti.GroupAlgGeom.Quadratic
