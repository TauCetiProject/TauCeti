/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAlgGeom.AlgebraicSet
public import TauCeti.GroupTheory.GroupAlgGeom.ReducedWord
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Quadratic words, cyclic reduction, and quadratic atoms

An equation over a group `G` in the variables `X` is an element of `G[X] = G ∗ F(X)`. It is
quadratic when every variable occurs in it at most twice, as `x` or as `x⁻¹`, and strictly
quadratic when every variable occurring in it occurs exactly twice. Quadratic equations are the
equations whose solution theory is governed by surfaces: an automorphism of `G[X]` fixing `G`
followed by a conjugation in `G[X]` brings every strictly quadratic word either to a coefficient
or to a standard quadratic word (`TauCeti.GroupTheory.GroupAlgGeom.Quadratic.Standard.Basic`);
see `TauCeti.GroupTheory.GroupAlgGeom.Quadratic.Reduction` for the precise statement. For instance
the coefficients themselves and their conjugates `x c x⁻¹` are strictly quadratic but are not
standard. This file does not prove that reduction; it proves its first step, cyclic reduction
relative to `G`: every strictly quadratic word is conjugate to a cyclically reduced strictly
quadratic word, from which the variables of the conjugator have disappeared.

This file defines quadratic and strictly quadratic finite systems using `GX.occurrences`, proves
cyclic reduction relative to `G`, and defines the three quadratic atoms `commWord`
(`[x, y] = x⁻¹ y⁻¹ x y`), `sqWord` (`x²`) and `conjWord` (`z⁻¹ c z`).

## Main definitions

* `TauCeti.GroupAlgGeom.Quadratic.IsQuadratic`,
  `TauCeti.GroupAlgGeom.Quadratic.IsStrictlyQuadratic`: every variable occurs in a finite system
  at most twice, respectively zero times or exactly twice.
* `TauCeti.GroupAlgGeom.Quadratic.commWord`, `TauCeti.GroupAlgGeom.Quadratic.sqWord`,
  `TauCeti.GroupAlgGeom.Quadratic.conjWord`: the commutator, square and conjugate atoms of a
  standard quadratic equation.

## Main results

* `TauCeti.GroupAlgGeom.Quadratic.isQuadratic_map_iff`,
  `TauCeti.GroupAlgGeom.Quadratic.isStrictlyQuadratic_map_iff`: an injective map transporting
  occurrence counts along a bijection of the variables preserves (strictly) quadratic systems.
* `TauCeti.GroupAlgGeom.Quadratic.IsQuadratic.image_map`: every change of coefficients
  `G →* H`, injective or not, keeps a system quadratic.
* `TauCeti.GroupAlgGeom.Quadratic.exists_isCyclicallyReduced_conj`,
  `TauCeti.GroupAlgGeom.Quadratic.IsStrictlyQuadratic.exists_isCyclicallyReduced_conj`: cyclic
  reduction relative to `G`, and of strictly quadratic words.
* `TauCeti.GroupAlgGeom.Quadratic.not_isQuadratic_cubic`: `x y x⁻¹ y⁻¹ x` is not quadratic.

## References

* [IFT] O. Kharlampovich, A. Myasnikov, *Implicit function theorem over free groups*, J. Algebra
  290 (2005), §2.2 and §2.7, Definitions 2–6 and Lemma 1.
* [VAR-I] O. Kharlampovich, A. Myasnikov, *Irreducible affine varieties over a free group. I:
  Irreducibility of quadratic equations and Nullstellensatz*, J. Algebra 200 (1998), §1 and §2,
  Definitions 14–16.
-/

public section

open Monoid.Coprod
open scoped commutatorElement

namespace TauCeti.GroupAlgGeom.Quadratic

variable {G H X : Type*} [Group G] [Group H]

/-! ### Quadratic systems -/

section IsQuadratic

/-- A finite system `S ⊆ G[X]` is quadratic when every variable occurs in `S`, counted over all
its elements, at most twice. -/
def IsQuadratic (S : Finset (GX G X)) : Prop := ∀ x, ∑ w ∈ S, GX.occurrences x w ≤ 2

/-- A finite system `S ⊆ G[X]` is strictly quadratic when every variable occurring in `S` occurs
in it, counted over all its elements, exactly twice. -/
def IsStrictlyQuadratic (S : Finset (GX G X)) : Prop :=
  ∀ x, ∑ w ∈ S, GX.occurrences x w = 0 ∨ ∑ w ∈ S, GX.occurrences x w = 2

theorem isQuadratic_iff {S : Finset (GX G X)} :
    IsQuadratic S ↔ ∀ x, ∑ w ∈ S, GX.occurrences x w ≤ 2 := Iff.rfl

theorem isStrictlyQuadratic_iff {S : Finset (GX G X)} :
    IsStrictlyQuadratic S ↔
      ∀ x, ∑ w ∈ S, GX.occurrences x w = 0 ∨ ∑ w ∈ S, GX.occurrences x w = 2 :=
  Iff.rfl

@[simp] theorem isQuadratic_singleton {w : GX G X} :
    IsQuadratic {w} ↔ ∀ x, GX.occurrences x w ≤ 2 := by simp [isQuadratic_iff]

@[simp] theorem isStrictlyQuadratic_singleton {w : GX G X} :
    IsStrictlyQuadratic {w} ↔ ∀ x, GX.occurrences x w = 0 ∨ GX.occurrences x w = 2 := by
  simp [isStrictlyQuadratic_iff]

/-- Every coefficient word is strictly quadratic. -/
theorem isStrictlyQuadratic_inl (c : G) : IsStrictlyQuadratic {(inl c : GX G X)} := by simp

theorem IsStrictlyQuadratic.isQuadratic {S : Finset (GX G X)} (h : IsStrictlyQuadratic S) :
    IsQuadratic S := fun x => by rcases h x with h | h <;> omega

theorem IsQuadratic.mono {S T : Finset (GX G X)} (hT : IsQuadratic T) (h : S ⊆ T) :
    IsQuadratic S := fun x => (Finset.sum_le_sum_of_subset h).trans (hT x)

/-- A change of coefficients `f : G →* H` keeps a system quadratic: it does not increase the
number of occurrences of a variable in a word, and identifying words only lowers the counts. -/
theorem IsQuadratic.image_map [DecidableEq (GX H X)] {S : Finset (GX G X)} (hS : IsQuadratic S)
    (f : G →* H) : IsQuadratic (S.image (Monoid.Coprod.map f (FreeGroup.map id))) := fun x =>
  calc ∑ w ∈ S.image (Monoid.Coprod.map f (FreeGroup.map id)), GX.occurrences x w
      ≤ ∑ w ∈ S, GX.occurrences x (Monoid.Coprod.map f (FreeGroup.map id) w) :=
        Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    _ ≤ ∑ w ∈ S, GX.occurrences x w := Finset.sum_le_sum fun w _ =>
        GX.occurrences_map_le _ x x (by simp [GX.occurrences_inl])
          (by simp [GX.occurrences_inr_of_self])
          (fun z hz => by simp [GX.occurrences_inr_of_of_ne hz]) w
    _ ≤ 2 := hS x

section Map

variable {Y : Type*} {S : Finset (GX G X)} (φ : GX G X ↪ GX H Y) (σ : X ≃ Y)

private theorem sum_occurrences_map
    (h : ∀ x, ∀ w ∈ S, GX.occurrences (σ x) (φ w) = GX.occurrences x w) (y : Y) :
    ∑ w ∈ S.map φ, GX.occurrences y w = ∑ w ∈ S, GX.occurrences (σ.symm y) w := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun w hw => by simpa using h (σ.symm y) w hw

/-- An injective map `G[X] → H[Y]` transporting the occurrence counts in the words of a system
along a bijection of the variables preserves quadratic systems. -/
theorem isQuadratic_map_iff
    (h : ∀ x, ∀ w ∈ S, GX.occurrences (σ x) (φ w) = GX.occurrences x w) :
    IsQuadratic (S.map φ) ↔ IsQuadratic S := by
  simp only [isQuadratic_iff, sum_occurrences_map φ σ h]
  exact σ.symm.forall_congr_right (q := fun x => ∑ w ∈ S, GX.occurrences x w ≤ 2)

/-- An injective map `G[X] → H[Y]` transporting the occurrence counts in the words of a system
along a bijection of the variables preserves strictly quadratic systems. -/
theorem isStrictlyQuadratic_map_iff
    (h : ∀ x, ∀ w ∈ S, GX.occurrences (σ x) (φ w) = GX.occurrences x w) :
    IsStrictlyQuadratic (S.map φ) ↔ IsStrictlyQuadratic S := by
  simp only [isStrictlyQuadratic_iff, sum_occurrences_map φ σ h]
  exact σ.symm.forall_congr_right
    (q := fun x => ∑ w ∈ S, GX.occurrences x w = 0 ∨ ∑ w ∈ S, GX.occurrences x w = 2)

end Map

end IsQuadratic

/-! ### Cyclic reduction -/

section CyclicReduction

open GX

/-- Cyclic reduction relative to `G`: every `w ∈ G[X]` is a conjugate `u l u⁻¹` of the product of
a cyclically reduced word `l`, and every variable occurs in `w` as often as in `l` plus twice as
often as in `u`. -/
theorem exists_isCyclicallyReduced_conj (w : GX G X) :
    ∃ (u : GX G X) (l : List (G ⊕ X × Bool)), IsCyclicallyReduced l ∧
      u * (l.map letter).prod * u⁻¹ = w ∧
      ∀ x, occurrences x w = occurrences x (l.map letter).prod + 2 * occurrences x u := by
  obtain ⟨u, l, hu, hl, hprod, hcount⟩ := (isReduced_reducedWord w).exists_isCyclicallyReduced
  refine ⟨(u.map letter).prod, l, hl, by rw [hprod, prod_reducedWord], fun x => ?_⟩
  rw [occurrences_eq_countVar_reducedWord, hcount, hl.isReduced.occurrences_prod,
    ((isReduced_reducedWord w).infix hu.isInfix).occurrences_prod]

/-- Cyclic reduction of a strictly quadratic word `w`: it is a conjugate `u l u⁻¹` of the product
of a cyclically reduced word `l` which is again strictly quadratic. Every variable either occurs in
`l` as often as in `w` and not in the conjugator `u`, or occurs twice in `w`, once in `u` and not
in `l`. -/
theorem IsStrictlyQuadratic.exists_isCyclicallyReduced_conj {w : GX G X}
    (hw : IsStrictlyQuadratic {w}) :
    ∃ (u : GX G X) (l : List (G ⊕ X × Bool)), IsCyclicallyReduced l ∧
      u * (l.map letter).prod * u⁻¹ = w ∧ IsStrictlyQuadratic {(l.map letter).prod} ∧
      ∀ x, occurrences x (l.map letter).prod = occurrences x w ∧ occurrences x u = 0 ∨
        occurrences x w = 2 ∧ occurrences x (l.map letter).prod = 0 ∧ occurrences x u = 1 := by
  obtain ⟨u, l, hl, hprod, hocc⟩ := Quadratic.exists_isCyclicallyReduced_conj w
  rw [isStrictlyQuadratic_singleton] at hw
  refine ⟨u, l, hl, hprod, isStrictlyQuadratic_singleton.2 fun x => ?_, fun x => ?_⟩ <;>
    have := hocc x <;> rcases hw x with h | h <;> omega

/-- For a nontrivial coefficient `a`, the variable `z` occurs exactly twice in the conjugate
`z⁻¹ a z`. -/
theorem occurrences_inv_mul_inl_mul_self {a : G} (ha : a ≠ 1) (z : X) :
    occurrences z ((inr (FreeGroup.of z))⁻¹ * inl a * inr (FreeGroup.of z) : GX G X) = 2 := by
  simp [occurrences_eq_countVar_reducedWord, reducedWord_inv_mul_inl_mul ha]

/-- The conjugate `z⁻¹ c z` of a coefficient by a variable is strictly quadratic. -/
theorem isStrictlyQuadratic_inv_mul_inl_mul_self (c : G) (z : X) :
    IsStrictlyQuadratic {((inr (FreeGroup.of z) : GX G X)⁻¹ * inl c * inr (FreeGroup.of z))} := by
  by_cases hc : c = 1
  · simp [hc]
  · refine isStrictlyQuadratic_singleton.2 fun x => ?_
    rw [occurrences_eq_countVar_reducedWord, reducedWord_inv_mul_inl_mul hc]
    by_cases hx : x = z
    · subst hx; exact .inr (by simp)
    · exact .inl (by simp [Ne.symm hx])

end CyclicReduction

/-! ### Quadratic atoms -/

section Atoms

private def commLetters (x y : X) : List (G ⊕ X × Bool) :=
  [.inr (x, false), .inr (y, false), .inr (x, true), .inr (y, true)]
private def sqLetters (x : X) : List (G ⊕ X × Bool) := [.inr (x, true), .inr (x, true)]

private theorem isReduced_commLetters {x y : X} (h : x ≠ y) :
    GX.IsReduced (commLetters (G := G) x y) := by simp [commLetters, h, h.symm]
private theorem isReduced_sqLetters (x : X) :
    GX.IsReduced (sqLetters (G := G) x) := by simp [sqLetters]

/-- The commutator atom `x⁻¹ y⁻¹ x y` (Mathlib's `⁅x⁻¹, y⁻¹⁆`) associated to a pair `(x, y)`. -/
def commWord (p : X × X) : GX G X :=
  ⁅(inr (FreeGroup.of p.1) : GX G X)⁻¹, (inr (FreeGroup.of p.2))⁻¹⁆

theorem commWord_def (p : X × X) :
    commWord (G := G) p = ⁅(inr (FreeGroup.of p.1) : GX G X)⁻¹, (inr (FreeGroup.of p.2))⁻¹⁆ := (rfl)

@[simp] theorem occVars_commWord [DecidableEq X] (p : X × X) :
    GX.occVars (commWord (G := G) p) = if p.1 = p.2 then ∅ else {p.1, p.2} := by
  by_cases hp : p.1 = p.2
  · simp [commWord_def, hp]
  · have hprod : ((commLetters (G := G) p.1 p.2).map GX.letter).prod = commWord p := by
      simp [commLetters, commWord_def, commutatorElement_def, mul_assoc]
    ext v; simp only [hp, ite_false, Finset.mem_insert, Finset.mem_singleton, GX.mem_occVars_iff]
    rw [← hprod, (isReduced_commLetters hp).occurrences_prod]
    by_cases h1 : p.1 = v <;> by_cases h2 : p.2 = v <;> simp [commLetters, h1, h2, Ne.symm]

/-- The square atom `x²` associated to a variable `x`. -/
def sqWord (x : X) : GX G X := (inr (FreeGroup.of x) : GX G X) ^ 2

theorem sqWord_def (x : X) : sqWord (G := G) x = (inr (FreeGroup.of x) : GX G X) ^ 2 := (rfl)

@[simp] theorem occVars_sqWord (x : X) : GX.occVars (sqWord (G := G) x) = {x} := by
  have hprod : ((sqLetters (G := G) x).map GX.letter).prod = sqWord x := by
    simp [sqLetters, sqWord_def, pow_two]
  ext v; simp only [Finset.mem_singleton, GX.mem_occVars_iff]
  rw [← hprod, (isReduced_sqLetters x).occurrences_prod]
  by_cases hv : x = v <;> simp [sqLetters, hv, Ne.symm]

/-- The conjugate atom `z⁻¹ c z` associated to a pair `(z, c)`. -/
def conjWord (p : X × G) : GX G X :=
  (inr (FreeGroup.of p.1) : GX G X)⁻¹ * inl p.2 * inr (FreeGroup.of p.1)

theorem conjWord_def (p : X × G) :
    conjWord p = (inr (FreeGroup.of p.1) : GX G X)⁻¹ * inl p.2 * inr (FreeGroup.of p.1) := (rfl)

@[simp] theorem conjWord_one (z : X) : conjWord (z, (1 : G)) = 1 := by simp [conjWord_def]

@[simp] theorem occVars_conjWord [DecidableEq G] (p : X × G) :
    GX.occVars (conjWord p) = if p.2 = 1 then ∅ else {p.1} := by
  classical
  by_cases hp : p.2 = 1
  · simp [conjWord_def, hp]
  · ext v; simp only [hp, ite_false, Finset.mem_singleton, GX.mem_occVars_iff,
      GX.occurrences_eq_countVar_reducedWord, conjWord_def, GX.reducedWord_inv_mul_inl_mul hp]
    by_cases hv : p.1 = v <;> simp [hv, Ne.symm]

/-- A commutator atom `commWord p` avoids a variable `v` when neither `p.1` nor `p.2` is `v`. -/
theorem commWord_mem_avoiding [DecidableEq X] {p : X × X} {v : X}
    (h₁ : p.1 ≠ v) (h₂ : p.2 ≠ v) : commWord (G := G) p ∈ GX.avoiding v := by
  have ha : (inr (FreeGroup.of p.1) : GX G X) ∈ GX.avoiding v := GX.inr_of_mem_avoiding h₁
  have hb : (inr (FreeGroup.of p.2) : GX G X) ∈ GX.avoiding v := GX.inr_of_mem_avoiding h₂
  rw [commWord_def, commutatorElement_def, inv_inv, inv_inv]
  exact mul_mem (mul_mem (mul_mem (inv_mem ha) (inv_mem hb)) ha) hb

/-- A square atom `sqWord x` avoids a variable `v` when `x ≠ v`. -/
theorem sqWord_mem_avoiding [DecidableEq X] {x v : X} (hx : x ≠ v) :
    sqWord (G := G) x ∈ GX.avoiding v := by
  rw [sqWord_def]; exact pow_mem (GX.inr_of_mem_avoiding hx) 2

/-- A conjugate atom `conjWord p` avoids a variable `v` when `p.1 ≠ v`. -/
theorem conjWord_mem_avoiding [DecidableEq X] {p : X × G} {v : X} (hp : p.1 ≠ v) :
    conjWord p ∈ GX.avoiding v := by
  rw [conjWord_def]
  exact mul_mem (mul_mem (inv_mem (GX.inr_of_mem_avoiding hp)) (GX.inl_mem_avoiding _ _))
    (GX.inr_of_mem_avoiding hp)

@[simp] theorem eval_commWord (ι : G →* H) (v : X → H) (p : X × X) :
    eval ι v (commWord p) = ⁅(v p.1)⁻¹, (v p.2)⁻¹⁆ := by
  simp [commWord_def, map_commutatorElement]

@[simp] theorem eval_sqWord (ι : G →* H) (v : X → H) (x : X) :
    eval ι v (sqWord x) = v x ^ 2 := by simp [sqWord_def]

@[simp] theorem eval_conjWord (ι : G →* H) (v : X → H) (p : X × G) :
    eval ι v (conjWord p) = (v p.1)⁻¹ * ι p.2 * v p.1 := by simp [conjWord_def]

@[simp] theorem map_commWord {ι : G →* H} (φ : GHom (inl : G →* GX G X) ι) (p : X × X) :
    φ (commWord p) = ⁅(φ (inr (FreeGroup.of p.1)))⁻¹, (φ (inr (FreeGroup.of p.2)))⁻¹⁆ := by
  simp [commWord_def, map_commutatorElement]

@[simp] theorem map_sqWord {ι : G →* H} (φ : GHom (inl : G →* GX G X) ι) (x : X) :
    φ (sqWord x) = φ (inr (FreeGroup.of x)) ^ 2 := by simp [sqWord_def]

@[simp] theorem map_conjWord {ι : G →* H} (φ : GHom (inl : G →* GX G X) ι) (p : X × G) :
    φ (conjWord p) = (φ (inr (FreeGroup.of p.1)))⁻¹ * ι p.2 * φ (inr (FreeGroup.of p.1)) := by
  simp [conjWord_def]

end Atoms

/-! ### Examples -/

section Examples

/-- `x y x⁻¹ y⁻¹ x` is not quadratic: the variable `x` occurs three times. -/
theorem not_isQuadratic_cubic :
    ¬IsQuadratic {(inr (.of 0) * inr (.of 1) * (inr (.of 0))⁻¹ * (inr (.of 1))⁻¹ * inr (.of 0) :
      GX G (Fin 2))} := by
  rw [isQuadratic_singleton]
  intro h
  have := (GX.countP_toWord_snd_le_occurrences 0 _).trans (h 0)
  simp only [_root_.map_mul, _root_.map_inv, snd_apply_inr] at this
  revert this
  decide

end Examples

end TauCeti.GroupAlgGeom.Quadratic
