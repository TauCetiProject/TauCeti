/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAlgGeom.Quadratic.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Range

/-!
# Standard quadratic equations

Following [IFT], the standard quadratic equations over a group `G` in the variables `X` are, with
`[x, y] = x⁻¹ y⁻¹ x y` (Mathlib's `⁅x⁻¹, y⁻¹⁆`) and `z⁻¹ c z` the conjugate of a coefficient,
1. `∏ᵢ₌₁ⁿ [xᵢ, yᵢ] = 1` with `n > 0`;
2. `∏ᵢ₌₁ⁿ [xᵢ, yᵢ] ∏ⱼ₌₁ᵐ zⱼ⁻¹ cⱼ zⱼ d = 1` with `n + m ≥ 1`;
3. `∏ᵢ₌₁ⁿ xᵢ² = 1` with `n > 0`;
4. `∏ᵢ₌₁ⁿ xᵢ² ∏ⱼ₌₁ᵐ zⱼ⁻¹ cⱼ zⱼ d = 1` with `n > 0`,

where the variables are pairwise distinct and the coefficients `cⱼ` and `d` are nontrivial.
Equations without commutators or squares are of type (2), so the non-orientable types have
positive genus. The factors `[xᵢ, yᵢ]`, `xᵢ²` and `zⱼ⁻¹ cⱼ zⱼ` are the atoms.

This file defines the four types of standard quadratic equations together with their atoms,
variables, coefficients, atomic rank, genus, Euler characteristic, the invariant `κ(S)` of [IFT],
Definition 6, evaluation formulas, cyclic reducedness, variable occurrence counts, and strict
quadraticity.

## Main definitions

* `TauCeti.GroupAlgGeom.Quadratic.Standard G X`: the standard quadratic equations of types
  (1)–(4), with `Standard.toWord`, `Standard.atoms`, `Standard.vars`, `Standard.coeffs`,
  `Standard.atomicRank`, `Standard.genus`, `Standard.IsOrientable`, `Standard.eulerChar` and
  `Standard.kappa`.

## Main results

* `TauCeti.GroupAlgGeom.Quadratic.Standard.kappa_eq_ncard_vars`,
  `TauCeti.GroupAlgGeom.Quadratic.Standard.kappa_eq_ncard_vars_add_one`: `κ(S)` is the number of
  variables of `S`, plus one when the coefficient `d` occurs; it equals `2 - χ(S)`
  (`TauCeti.GroupAlgGeom.Quadratic.Standard.eulerChar_eq_two_sub_kappa`). When every variable of
  `X` occurs in `S`, this is the count `κ(S) = |X| + ε(S)` of [IFT], Definition 6
  (`TauCeti.GroupAlgGeom.Quadratic.Standard.kappa_eq_card_of_vars_eq_univ`,
  `TauCeti.GroupAlgGeom.Quadratic.Standard.kappa_eq_card_add_one_of_vars_eq_univ`).
* `TauCeti.GroupAlgGeom.Quadratic.Standard.isCyclicallyReduced_reducedWord`: the reduced word of
  a standard equation is cyclically reduced.
* `TauCeti.GroupAlgGeom.Quadratic.Standard.isQuadratic`,
  `TauCeti.GroupAlgGeom.Quadratic.Standard.isStrictlyQuadratic`: standard equations are strictly
  quadratic, with every variable of `S.vars` occurring twice
  (`TauCeti.GroupAlgGeom.Quadratic.Standard.occurrences_toWord_of_mem_vars`).
* `TauCeti.GroupAlgGeom.Quadratic.exists_standard_toWord_eq_commutator`: the commutator
  `x⁻¹ y⁻¹ x y` is a standard quadratic word.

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

/-! ### Standard quadratic equations -/

/-- The standard quadratic equations over `G` in the variables `X`, of types (1)–(4). The
variables `xᵢ`, `yᵢ`, `zⱼ` are pairwise distinct and the coefficients `cⱼ` and `d` are
nontrivial; equations without commutators or squares are of type (2), so the non-orientable types
have positive genus. -/
inductive Standard (G X : Type*) [Group G] where
  /-- Type (1): `∏ᵢ₌₁ⁿ [xᵢ, yᵢ] = 1` with `n > 0`. -/
  | orientable (n : ℕ) (hn : 0 < n) (x y : Fin n → X) (inj : (Sum.elim x y).Injective)
  /-- Type (2): `∏ᵢ₌₁ⁿ [xᵢ, yᵢ] ∏ⱼ₌₁ᵐ zⱼ⁻¹ cⱼ zⱼ d = 1` with `n + m ≥ 1`. -/
  | orientableCoeff (n m : ℕ) (hnm : 0 < n + m) (x y : Fin n → X) (z : Fin m → X)
      (inj : (Sum.elim (Sum.elim x y) z).Injective) (c : Fin m → G) (hc : ∀ j, c j ≠ 1) (d : G)
      (hd : d ≠ 1)
  /-- Type (3): `∏ᵢ₌₁ⁿ xᵢ² = 1` with `n > 0`. -/
  | nonorientable (n : ℕ) (hn : 0 < n) (x : Fin n → X) (inj : x.Injective)
  /-- Type (4): `∏ᵢ₌₁ⁿ xᵢ² ∏ⱼ₌₁ᵐ zⱼ⁻¹ cⱼ zⱼ d = 1` with `n > 0`. -/
  | nonorientableCoeff (n m : ℕ) (hn : 0 < n) (x : Fin n → X) (z : Fin m → X)
      (inj : (Sum.elim x z).Injective) (c : Fin m → G) (hc : ∀ j, c j ≠ 1) (d : G) (hd : d ≠ 1)

namespace Standard

private inductive AtomSpec (G X : Type*) where
  | comm (x y : X)
  | sq (x : X)
  | conj (z : X) (c : G)

private def AtomSpec.toWord : AtomSpec G X → GX G X
  | .comm x y => commWord (x, y)
  | .sq x => sqWord x
  | .conj z c => conjWord (z, c)

private def atomSpecs : Standard G X → List (AtomSpec G X)
  | orientable _ _ x y _ => List.ofFn fun i => .comm (x i) (y i)
  | orientableCoeff _ _ _ x y z _ c _ _ _ =>
    List.ofFn (fun i => .comm (x i) (y i)) ++ List.ofFn fun j => .conj (z j) (c j)
  | nonorientable _ _ x _ => List.ofFn fun i => .sq (x i)
  | nonorientableCoeff _ _ _ x z _ c _ _ _ =>
    List.ofFn (fun i => .sq (x i)) ++ List.ofFn fun j => .conj (z j) (c j)

/-- The atoms of a standard quadratic equation, in order: the commutators `[xᵢ, yᵢ]` or the
squares `xᵢ²`, followed by the conjugates `zⱼ⁻¹ cⱼ zⱼ`. -/
def atoms (S : Standard G X) : List (GX G X) :=
  S.atomSpecs.map AtomSpec.toWord

/-- The constant coefficient `d` of a standard quadratic equation of type (2) or (4), and `1` for
the types (1) and (3), which have no constant. -/
def constant : Standard G X → G
  | orientable .. => 1
  | orientableCoeff _ _ _ _ _ _ _ _ _ d _ => d
  | nonorientable .. => 1
  | nonorientableCoeff _ _ _ _ _ _ _ _ d _ => d

/-- The left side `r₁ ⋯ r_k d` of a standard quadratic equation `r₁ ⋯ r_k d = 1`, as an element of
`G[X]`. -/
def toWord (S : Standard G X) : GX G X :=
  S.atoms.prod * inl S.constant

/-- The atomic rank `r(S)` of a standard quadratic equation: the number of its atoms. -/
def atomicRank (S : Standard G X) : ℕ :=
  S.atoms.length

/-- The genus `n` of a standard quadratic equation: its number of commutators or squares. -/
def genus : Standard G X → ℕ
  | orientable n .. => n
  | orientableCoeff n .. => n
  | nonorientable n .. => n
  | nonorientableCoeff n .. => n

/-- A standard quadratic equation is orientable when it is of type (1) or (2). -/
def IsOrientable : Standard G X → Prop
  | orientable .. => True
  | orientableCoeff .. => True
  | nonorientable .. => False
  | nonorientableCoeff .. => False

/-- The Euler characteristic `χ(S)` of the surface of a standard quadratic equation: of genus `n`,
orientable or not, with one boundary component for each coefficient `cⱼ` and one for `d` when it
occurs. -/
def eulerChar : Standard G X → ℤ
  | orientable n .. => 2 - 2 * n
  | orientableCoeff n m .. => 2 - 2 * n - (m + 1)
  | nonorientable n .. => 2 - n
  | nonorientableCoeff n m .. => 2 - n - (m + 1)

/-- The set of variables occurring in a standard quadratic equation. -/
def vars : Standard G X → Set X
  | orientable _ _ x y _ => Set.range (Sum.elim x y)
  | orientableCoeff _ _ _ x y z _ _ _ _ _ => Set.range (Sum.elim (Sum.elim x y) z)
  | nonorientable _ _ x _ => Set.range x
  | nonorientableCoeff _ _ _ x z _ _ _ _ _ => Set.range (Sum.elim x z)

/-- The coefficients `d, c₁, …, c_m` of a standard quadratic equation. -/
def coeffs : Standard G X → List G
  | orientable .. => []
  | orientableCoeff _ _ _ _ _ _ _ c _ d _ => d :: List.ofFn c
  | nonorientable .. => []
  | nonorientableCoeff _ _ _ _ _ _ c _ d _ => d :: List.ofFn c

/-- The invariant `κ(S)` of a standard quadratic equation: the number of its variables, plus one
when the coefficient `d` occurs. -/
def kappa : Standard G X → ℕ
  | orientable n .. => 2 * n
  | orientableCoeff n m .. => 2 * n + m + 1
  | nonorientable n .. => n
  | nonorientableCoeff n m .. => n + m + 1

section Accessors

variable {n m : ℕ} {x y : Fin n → X} {z : Fin m → X} {c : Fin m → G} {d : G}

@[simp]
theorem atoms_orientable (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    (orientable n hn x y inj).atoms =
      List.ofFn fun i => ⁅(inr (FreeGroup.of (x i)) : GX G X)⁻¹,
        (inr (FreeGroup.of (y i)) : GX G X)⁻¹⁆ := by
  simp [atoms, atomSpecs, AtomSpec.toWord, Function.comp_def, commWord_def]

@[simp]
theorem atoms_orientableCoeff (hnm : 0 < n + m) (inj : (Sum.elim (Sum.elim x y) z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (orientableCoeff n m hnm x y z inj c hc d hd).atoms =
      List.ofFn (fun i => ⁅(inr (FreeGroup.of (x i)) : GX G X)⁻¹,
          (inr (FreeGroup.of (y i)) : GX G X)⁻¹⁆) ++
        List.ofFn fun j => (inr (FreeGroup.of (z j)) : GX G X)⁻¹ * inl (c j) *
          inr (FreeGroup.of (z j)) := by
  simp [atoms, atomSpecs, AtomSpec.toWord, Function.comp_def, commWord_def, conjWord_def]

@[simp]
theorem atoms_nonorientable {x : Fin n → X} (hn : 0 < n) (inj : x.Injective) :
    (nonorientable (G := G) n hn x inj).atoms =
      List.ofFn fun i => (inr (FreeGroup.of (x i)) : GX G X) ^ 2 := by
  simp [atoms, atomSpecs, AtomSpec.toWord, Function.comp_def, sqWord_def]

@[simp]
theorem atoms_nonorientableCoeff {x : Fin n → X} (hn : 0 < n) (inj : (Sum.elim x z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (nonorientableCoeff n m hn x z inj c hc d hd).atoms =
      List.ofFn (fun i => (inr (FreeGroup.of (x i)) : GX G X) ^ 2) ++
        List.ofFn fun j => (inr (FreeGroup.of (z j)) : GX G X)⁻¹ * inl (c j) *
          inr (FreeGroup.of (z j)) := by
  simp [atoms, atomSpecs, AtomSpec.toWord, Function.comp_def, sqWord_def, conjWord_def]

@[simp]
theorem constant_orientable (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    (orientable (G := G) n hn x y inj).constant = 1 := (rfl)

@[simp]
theorem constant_orientableCoeff (hnm : 0 < n + m) (inj : (Sum.elim (Sum.elim x y) z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (orientableCoeff n m hnm x y z inj c hc d hd).constant = d := (rfl)

@[simp]
theorem constant_nonorientable {x : Fin n → X} (hn : 0 < n) (inj : x.Injective) :
    (nonorientable (G := G) n hn x inj).constant = 1 := (rfl)

@[simp]
theorem constant_nonorientableCoeff {x : Fin n → X} (hn : 0 < n)
    (inj : (Sum.elim x z).Injective) (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (nonorientableCoeff n m hn x z inj c hc d hd).constant = d := (rfl)

theorem toWord_def (S : Standard G X) : S.toWord = S.atoms.prod * inl S.constant := (rfl)

/-- The standard quadratic equation of type (4) with one square and no conjugated coefficient is
`x² d = 1`. -/
@[simp]
theorem toWord_nonorientableCoeff_one_zero {x : Fin 1 → X} {z : Fin 0 → X} {c : Fin 0 → G}
    (inj : (Sum.elim x z).Injective) (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (nonorientableCoeff 1 0 one_pos x z inj c hc d hd).toWord =
      inr (FreeGroup.of (x 0)) ^ 2 * inl d := by
  simp [toWord_def]

theorem atomicRank_def (S : Standard G X) : S.atomicRank = S.atoms.length := (rfl)

@[simp]
theorem atomicRank_orientable (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    (orientable (G := G) n hn x y inj).atomicRank = n := by
  simp [atomicRank_def]

@[simp]
theorem atomicRank_orientableCoeff (hnm : 0 < n + m)
    (inj : (Sum.elim (Sum.elim x y) z).Injective) (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (orientableCoeff n m hnm x y z inj c hc d hd).atomicRank = n + m := by
  simp [atomicRank_def]

@[simp]
theorem atomicRank_nonorientable {x : Fin n → X} (hn : 0 < n) (inj : x.Injective) :
    (nonorientable (G := G) n hn x inj).atomicRank = n := by
  simp [atomicRank_def]

@[simp]
theorem atomicRank_nonorientableCoeff {x : Fin n → X} (hn : 0 < n)
    (inj : (Sum.elim x z).Injective) (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (nonorientableCoeff n m hn x z inj c hc d hd).atomicRank = n + m := by
  simp [atomicRank_def]

@[simp]
theorem genus_orientable (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    (orientable (G := G) n hn x y inj).genus = n := (rfl)

@[simp]
theorem genus_orientableCoeff (hnm : 0 < n + m) (inj : (Sum.elim (Sum.elim x y) z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (orientableCoeff n m hnm x y z inj c hc d hd).genus = n := (rfl)

@[simp]
theorem genus_nonorientable {x : Fin n → X} (hn : 0 < n) (inj : x.Injective) :
    (nonorientable (G := G) n hn x inj).genus = n := (rfl)

@[simp]
theorem genus_nonorientableCoeff {x : Fin n → X} (hn : 0 < n) (inj : (Sum.elim x z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (nonorientableCoeff n m hn x z inj c hc d hd).genus = n := (rfl)

@[simp]
theorem isOrientable_orientable (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    (orientable (G := G) n hn x y inj).IsOrientable := trivial

@[simp]
theorem isOrientable_orientableCoeff (hnm : 0 < n + m)
    (inj : (Sum.elim (Sum.elim x y) z).Injective) (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (orientableCoeff n m hnm x y z inj c hc d hd).IsOrientable := trivial

@[simp]
theorem not_isOrientable_nonorientable {x : Fin n → X} (hn : 0 < n) (inj : x.Injective) :
    ¬(nonorientable (G := G) n hn x inj).IsOrientable := not_false

@[simp]
theorem not_isOrientable_nonorientableCoeff {x : Fin n → X} (hn : 0 < n)
    (inj : (Sum.elim x z).Injective) (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    ¬(nonorientableCoeff n m hn x z inj c hc d hd).IsOrientable := not_false

@[simp]
theorem eulerChar_orientable (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    (orientable (G := G) n hn x y inj).eulerChar = 2 - 2 * n := (rfl)

@[simp]
theorem eulerChar_orientableCoeff (hnm : 0 < n + m)
    (inj : (Sum.elim (Sum.elim x y) z).Injective) (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (orientableCoeff n m hnm x y z inj c hc d hd).eulerChar = 2 - 2 * n - (m + 1) := (rfl)

@[simp]
theorem eulerChar_nonorientable {x : Fin n → X} (hn : 0 < n) (inj : x.Injective) :
    (nonorientable (G := G) n hn x inj).eulerChar = 2 - n := (rfl)

@[simp]
theorem eulerChar_nonorientableCoeff {x : Fin n → X} (hn : 0 < n)
    (inj : (Sum.elim x z).Injective) (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (nonorientableCoeff n m hn x z inj c hc d hd).eulerChar = 2 - n - (m + 1) := (rfl)

@[simp]
theorem vars_orientable (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    (orientable (G := G) n hn x y inj).vars = Set.range (Sum.elim x y) := (rfl)

@[simp]
theorem vars_orientableCoeff (hnm : 0 < n + m) (inj : (Sum.elim (Sum.elim x y) z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (orientableCoeff n m hnm x y z inj c hc d hd).vars =
      Set.range (Sum.elim (Sum.elim x y) z) := (rfl)

@[simp]
theorem vars_nonorientable {x : Fin n → X} (hn : 0 < n) (inj : x.Injective) :
    (nonorientable (G := G) n hn x inj).vars = Set.range x := (rfl)

@[simp]
theorem vars_nonorientableCoeff {x : Fin n → X} (hn : 0 < n) (inj : (Sum.elim x z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (nonorientableCoeff n m hn x z inj c hc d hd).vars = Set.range (Sum.elim x z) := (rfl)

@[simp]
theorem coeffs_orientable (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    (orientable (G := G) n hn x y inj).coeffs = [] := (rfl)

@[simp]
theorem coeffs_orientableCoeff (hnm : 0 < n + m) (inj : (Sum.elim (Sum.elim x y) z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (orientableCoeff n m hnm x y z inj c hc d hd).coeffs = d :: List.ofFn c := (rfl)

@[simp]
theorem coeffs_nonorientable {x : Fin n → X} (hn : 0 < n) (inj : x.Injective) :
    (nonorientable (G := G) n hn x inj).coeffs = [] := (rfl)

@[simp]
theorem coeffs_nonorientableCoeff {x : Fin n → X} (hn : 0 < n) (inj : (Sum.elim x z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (nonorientableCoeff n m hn x z inj c hc d hd).coeffs = d :: List.ofFn c := (rfl)

@[simp]
theorem kappa_orientable (hn : 0 < n) (inj : (Sum.elim x y).Injective) :
    (orientable (G := G) n hn x y inj).kappa = 2 * n := (rfl)

@[simp]
theorem kappa_orientableCoeff (hnm : 0 < n + m) (inj : (Sum.elim (Sum.elim x y) z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (orientableCoeff n m hnm x y z inj c hc d hd).kappa = 2 * n + m + 1 := (rfl)

@[simp]
theorem kappa_nonorientable {x : Fin n → X} (hn : 0 < n) (inj : x.Injective) :
    (nonorientable (G := G) n hn x inj).kappa = n := (rfl)

@[simp]
theorem kappa_nonorientableCoeff {x : Fin n → X} (hn : 0 < n) (inj : (Sum.elim x z).Injective)
    (hc : ∀ j, c j ≠ 1) (hd : d ≠ 1) :
    (nonorientableCoeff n m hn x z inj c hc d hd).kappa = n + m + 1 := (rfl)

end Accessors

/-- A standard quadratic equation has positive atomic rank. -/
theorem atomicRank_pos (S : Standard G X) : 0 < S.atomicRank := by
  cases S <;> simp <;> lia

/-! ### Variables, coefficients and `κ` -/

section Kappa

variable {S : Standard G X}

/-- The coefficients of a standard quadratic equation are nontrivial. -/
theorem ne_one_of_mem_coeffs {g : G} (hg : g ∈ S.coeffs) : g ≠ 1 := by
  cases S <;> simp_all [List.mem_ofFn] <;> grind

@[simp]
theorem one_notMem_coeffs (S : Standard G X) : (1 : G) ∉ S.coeffs :=
  fun h => ne_one_of_mem_coeffs h rfl

@[simp]
theorem coeffs_eq_nil_iff : S.coeffs = [] ↔ S.constant = 1 := by
  cases S <;> simp_all

@[simp]
theorem constant_mem_coeffs_iff : S.constant ∈ S.coeffs ↔ S.constant ≠ 1 := by
  cases S <;> simp_all

theorem finite_vars (S : Standard G X) : S.vars.Finite := by
  cases S <;> exact Set.finite_range _

instance instFiniteVars (S : Standard G X) : Finite S.vars :=
  S.finite_vars.to_subtype

/-- A standard quadratic equation without the coefficient `d` has `κ(S)` variables. -/
theorem kappa_eq_ncard_vars (h : S.constant = 1) : S.kappa = S.vars.ncard := by
  cases S <;> simp_all [-Set.Sum.elim_range, Set.ncard_range_of_injective, two_mul]

/-- A standard quadratic equation with the coefficient `d` has `κ(S) - 1` variables. -/
theorem kappa_eq_ncard_vars_add_one (h : S.constant ≠ 1) : S.kappa = S.vars.ncard + 1 := by
  cases S <;> simp_all [-Set.Sum.elim_range, Set.ncard_range_of_injective, two_mul]

/-- A standard quadratic equation without the coefficient `d` in which every variable of `X`
occurs has `κ(S) = |X|`. -/
theorem kappa_eq_card_of_vars_eq_univ (hX : S.vars = Set.univ) (h : S.constant = 1) :
    S.kappa = Nat.card X := by
  rw [kappa_eq_ncard_vars h, hX, Set.ncard_univ]

/-- A standard quadratic equation with the coefficient `d` in which every variable of `X` occurs
has `κ(S) = |X| + 1`. -/
theorem kappa_eq_card_add_one_of_vars_eq_univ (hX : S.vars = Set.univ) (h : S.constant ≠ 1) :
    S.kappa = Nat.card X + 1 := by
  rw [kappa_eq_ncard_vars_add_one h, hX, Set.ncard_univ]

/-- An orientable standard quadratic equation of genus `n` with `r` atoms has `n + r`
variables. -/
theorem ncard_vars_of_isOrientable (h : S.IsOrientable) :
    S.vars.ncard = S.genus + S.atomicRank := by
  cases S <;> simp_all [-Set.Sum.elim_range, Set.ncard_range_of_injective, add_assoc]

/-- A non-orientable standard quadratic equation has one variable for each atom. -/
theorem ncard_vars_of_not_isOrientable (h : ¬S.IsOrientable) : S.vars.ncard = S.atomicRank := by
  cases S <;> simp_all [-Set.Sum.elim_range, Set.ncard_range_of_injective]

/-- An orientable standard quadratic equation without the constant `d` is of type (1),
`∏ᵢ₌₁ⁿ [xᵢ, yᵢ] = 1`. -/
theorem exists_eq_orientable_of_isOrientable (ho : S.IsOrientable) (hc : S.constant = 1) :
    ∃ n hn x y inj, S = orientable n hn x y inj := by
  cases S with
  | orientable n hn x y inj => exact ⟨n, hn, x, y, inj, rfl⟩
  | _ => simp_all [IsOrientable]

/-- A non-orientable standard quadratic equation without the constant `d` is of type (3),
`∏ᵢ₌₁ⁿ xᵢ² = 1`. -/
theorem exists_eq_nonorientable_of_not_isOrientable (ho : ¬S.IsOrientable)
    (hc : S.constant = 1) : ∃ n hn x inj, S = nonorientable n hn x inj := by
  cases S with
  | nonorientable n hn x inj => exact ⟨n, hn, x, inj, rfl⟩
  | _ => simp_all [IsOrientable]

/-- The Euler characteristic of a standard quadratic equation is `2 - κ(S)`. -/
theorem eulerChar_eq_two_sub_kappa (S : Standard G X) : S.eulerChar = 2 - S.kappa := by
  cases S <;> simp <;> lia

/-- A standard quadratic equation with `κ(S) ≥ 4` has at least two atoms. -/
theorem two_le_atomicRank_of_four_le_kappa (h : 4 ≤ S.kappa) : 2 ≤ S.atomicRank := by
  cases S <;> simp_all <;> lia

/-- The value of `r₁ ⋯ r_k d` at a point is the product of the values of the atoms `rᵢ` and of the
constant `d` (which is `1` for the types without coefficients). -/
-- Low priority: the closed forms of the four types of equation (`eval_toWord_orientable` and its
-- analogues in `Quadratic/Surface.lean`) and of restrictions are tried first.
@[simp low]
theorem eval_toWord (S : Standard G X) (ι : G →* H) (v : X → H) :
    eval ι v S.toWord = (S.atoms.map (eval ι v)).prod * ι S.constant := by
  simp [toWord_def, map_list_prod]

/-- A point is a solution of `r₁ ⋯ r_k d = 1` exactly when the product of the values of the atoms
is the inverse of the value of `d`. -/
theorem mem_V_toWord_iff {ι : G →* H} {v : X → H} :
    v ∈ V ι {S.toWord} ↔ (S.atoms.map (eval ι v)).prod * ι S.constant = 1 := by
  rw [mem_V, Set.forall_mem_singleton, eval_toWord]

/-- The values of the atoms of a standard quadratic equation depend only on the values of its
coefficients and of its variables. -/
theorem map_eval_atoms_congr {ι ι' : G →* H} {v v' : X → H} (hι : ∀ g ∈ S.coeffs, ι g = ι' g)
    (hv : ∀ x ∈ S.vars, v x = v' x) : S.atoms.map (eval ι v) = S.atoms.map (eval ι' v') := by
  refine List.map_congr_left ?_
  cases S <;> simp_all [or_imp, forall_and, map_commutatorElement]

/-- The value of a standard quadratic equation depends only on the values of its coefficients
and of its variables. -/
theorem eval_toWord_congr {ι ι' : G →* H} {v v' : X → H} (hι : ∀ g ∈ S.coeffs, ι g = ι' g)
    (hv : ∀ x ∈ S.vars, v x = v' x) : eval ι v S.toWord = eval ι' v' S.toWord := by
  rw [eval_toWord, eval_toWord, map_eval_atoms_congr hι hv]
  by_cases h : S.constant = 1
  · simp [h]
  · rw [hι _ (constant_mem_coeffs_iff.2 h)]

/- The priority `high` makes this formula fire before the evaluation formulas at a general point,
`eval_toWord_orientable` and its analogues in `Quadratic.Surface`, which would rewrite the value at
the trivial point into a surface word. -/

/-- The value of a standard quadratic equation `r₁ ⋯ r_k d = 1` at the trivial point is the product
`(∏ⱼ₌₁ᵐ cⱼ) d` of its coefficients, mapped to `H`, where `c₁, …, c_m` are the coefficients of its
conjugate atoms `zⱼ⁻¹ cⱼ zⱼ`. It is `1` for the types (1) and (3), which have no coefficients. -/
@[simp high]
theorem eval_one_toWord (ι : G →* H) (S : Standard G X) :
    eval ι 1 S.toWord = ι (S.coeffs.tail.prod * S.constant) := by
  cases S <;>
    simp [toWord_def, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement]

end Kappa

/-! ### Standard equations are quadratic -/

section IsQuadratic

private def AtomSpec.letters : AtomSpec G X → List (G ⊕ X × Bool)
  | .comm x y => [.inr (x, false), .inr (y, false), .inr (x, true), .inr (y, true)]
  | .sq x => [.inr (x, true), .inr (x, true)]
  | .conj z c => [.inr (z, false), .inl c, .inr (z, true)]

private def AtomSpec.vars : AtomSpec G X → List X
  | .comm x y => [x, y]
  | .sq x => [x]
  | .conj z _ => [z]

private def AtomSpec.headVar : AtomSpec G X → X
  | .comm x _ | .sq x | .conj x _ => x

private def AtomSpec.lastVar : AtomSpec G X → X
  | .comm _ y | .sq y | .conj y _ => y

omit [Group G] in
private theorem AtomSpec.letters_ne_nil (a : AtomSpec G X) : a.letters ≠ [] := by
  cases a <;> simp [AtomSpec.letters]

omit [Group G] in
private theorem AtomSpec.mem_head? {a : AtomSpec G X} {l : G ⊕ X × Bool}
    (hl : l ∈ a.letters.head?) : ∃ b, l = .inr (a.headVar, b) := by
  cases a <;> simp_all [AtomSpec.letters, AtomSpec.headVar]

omit [Group G] in
private theorem AtomSpec.mem_getLast? {a : AtomSpec G X} {l : G ⊕ X × Bool}
    (hl : l ∈ a.letters.getLast?) : l = .inr (a.lastVar, true) := by
  cases a <;> simp_all [AtomSpec.letters, AtomSpec.lastVar]

omit [Group G] in
private theorem AtomSpec.not_combines_of_ne {a₁ a₂ : AtomSpec G X}
    (hne : a₁.lastVar ≠ a₂.headVar) :
    ∀ x ∈ a₁.letters.getLast?, ∀ y ∈ a₂.letters.head?, ¬GX.Combines x y := by
  intro x hx y hy
  obtain rfl := a₁.mem_getLast? hx
  obtain ⟨b, rfl⟩ := a₂.mem_head? hy
  simp [hne]

omit [Group G] in
private theorem AtomSpec.not_combines_sq (a₁ : AtomSpec G X) (x : X) :
    ∀ u ∈ a₁.letters.getLast?, ∀ v ∈ (AtomSpec.sq x : AtomSpec G X).letters.head?,
      ¬GX.Combines u v := by
  intro u hu v hv
  obtain rfl := a₁.mem_getLast? hu
  simp only [AtomSpec.letters, List.head?_cons, Option.mem_def, Option.some.injEq] at hv
  subst hv
  simp

omit [Group G] in
private theorem AtomSpec.not_combines_inl_head (d : G) (a : AtomSpec G X) :
    ∀ b ∈ a.letters.head?, ¬GX.Combines (.inl d) b := by
  intro b hb
  obtain ⟨e, rfl⟩ := a.mem_head? hb
  simp

omit [Group G] in
private theorem AtomSpec.not_combines_getLast_inl (a : AtomSpec G X) (d : G) :
    ∀ c ∈ a.letters.getLast?, ¬GX.Combines c (.inl d) := by
  intro c hc
  obtain rfl := a.mem_getLast? hc
  simp

private def wordLetters : Standard G X → List (G ⊕ X × Bool)
  | S@(orientable ..) | S@(nonorientable ..) => (S.atomSpecs.map AtomSpec.letters).flatten
  | S@(orientableCoeff _ _ _ _ _ _ _ _ _ d _) | S@(nonorientableCoeff _ _ _ _ _ _ _ _ d _) =>
    (S.atomSpecs.map AtomSpec.letters).flatten ++ [.inl d]

private theorem AtomSpec.prod_letters (a : AtomSpec G X) :
    (a.letters.map GX.letter).prod = a.toWord := by
  cases a with
  | comm a b => simp [AtomSpec.letters, AtomSpec.toWord, commWord_def,
      commutatorElement_def, mul_assoc]
  | sq a => simp [AtomSpec.letters, AtomSpec.toWord, sqWord_def, pow_two]
  | conj a c => simp [AtomSpec.letters, AtomSpec.toWord, conjWord_def, mul_assoc]

private theorem prod_wordLetters (S : Standard G X) :
    ((wordLetters S).map GX.letter).prod = S.toWord := by
  have hprod : ((S.atomSpecs.map AtomSpec.letters).flatten.map GX.letter).prod = S.atoms.prod := by
    simp [atoms, List.map_flatten, List.prod_flatten, List.map_map, Function.comp_def,
      AtomSpec.prod_letters]
  cases S <;>
    simp only [wordLetters, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, GX.letter_inl, mul_one, hprod, toWord_def, constant_orientable,
      constant_orientableCoeff, constant_nonorientable, constant_nonorientableCoeff, map_one]

/-- Flattening the reduced letter blocks of a list of `AtomSpec`s whose adjacent and wraparound
pairs do not combine across boundaries yields a cyclically reduced word. -/
private theorem isCyclicallyReduced_flatten_atomSpecs (as : List (AtomSpec G X))
    (hred : ∀ a ∈ as, GX.IsReduced a.letters)
    (hadj : as.IsChain fun a₁ a₂ =>
      ∀ x ∈ a₁.letters.getLast?, ∀ y ∈ a₂.letters.head?, ¬GX.Combines x y)
    (hwrap : ∀ a₁ ∈ as.getLast?, ∀ a₂ ∈ as.head?,
      ∀ x ∈ a₁.letters.getLast?, ∀ y ∈ a₂.letters.head?, ¬GX.Combines x y) :
    GX.IsCyclicallyReduced (as.map AtomSpec.letters).flatten := by
  refine (GX.isCyclicallyReduced_flatten_iff (fun _ hl => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl; exact AtomSpec.letters_ne_nil _)).2 ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    exact hred a ha
  · rwa [List.isChain_map]
  · intro _ l₁ hl₁ l₂ hl₂
    rw [List.getLast?_map, Option.mem_map] at hl₁
    rw [List.head?_map, Option.mem_map] at hl₂
    obtain ⟨a₁, ha₁, rfl⟩ := hl₁
    obtain ⟨a₂, ha₂, rfl⟩ := hl₂
    exact hwrap a₁ ha₁ a₂ ha₂

/-- Appending a nontrivial constant `.inl d` to the flattened letter blocks of a nodup-indexed
family of reduced `AtomSpec`s whose distinct indices have `lastVar ≠ headVar` yields a cyclically
reduced word. -/
private theorem isCyclicallyReduced_flatten_atomSpecs_append_inl {n m : ℕ}
    (g : Fin n ⊕ Fin m → AtomSpec G X) {d : G}
    (hred : ∀ s, GX.IsReduced (g s).letters)
    (hne : ∀ s₁ s₂, s₁ ≠ s₂ → (g s₁).lastVar ≠ (g s₂).headVar)
    (hd : d ≠ 1) :
    GX.IsCyclicallyReduced
      (((((List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr).map g).map
        AtomSpec.letters).flatten ++ [.inl d]) := by
  have hnd : ((List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr :
      List (Fin n ⊕ Fin m)).Nodup :=
    ((List.nodup_finRange n).map Sum.inl_injective).append
      ((List.nodup_finRange m).map Sum.inr_injective) (by simp [List.Disjoint])
  refine GX.isCyclicallyReduced_flatten_append_singleton
    (fun _ hl => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl; exact AtomSpec.letters_ne_nil _)
    (fun l hl => by
      obtain ⟨_, ha, rfl⟩ := List.mem_map.1 hl
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 ha
      exact hred s)
    ?_ (fun l hl => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 (List.mem_of_head? hl)
      exact AtomSpec.not_combines_inl_head d a)
    (fun l hl => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hl)
      exact AtomSpec.not_combines_getLast_inl a d)
    (by simpa using hd)
  rw [List.map_map, List.isChain_map]
  exact hnd.isChain.imp fun s₁ s₂ hs => AtomSpec.not_combines_of_ne (hne s₁ s₂ hs)

-- Types (1) and (3) flatten `atomSpecs` via `isCyclicallyReduced_flatten_atomSpecs`;
-- types (2) and (4) append `.inl d` via `isCyclicallyReduced_flatten_atomSpecs_append_inl`.
private theorem isCyclicallyReduced_wordLetters (S : Standard G X) :
    GX.IsCyclicallyReduced (wordLetters S) := by
  cases S with
  | orientable n hn x y inj =>
    have hxy (i j : Fin n) : y i ≠ x j := ((Sum.elim_injective.1 inj).2.2 j i).symm
    refine isCyclicallyReduced_flatten_atomSpecs _
      (fun a ha => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (by simpa [atomSpecs] using ha)
        simp [AtomSpec.letters, hxy i i, (hxy i i).symm])
      (by
        rw [atomSpecs, List.ofFn_eq_map, List.isChain_map]
        exact (List.nodup_finRange n).isChain.imp fun _ _ _ =>
          AtomSpec.not_combines_of_ne (hxy _ _))
      (fun _ ha₁ _ ha₂ => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (by simpa [atomSpecs] using List.mem_of_getLast? ha₁)
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (by simpa [atomSpecs] using List.mem_of_head? ha₂)
        exact AtomSpec.not_combines_of_ne (hxy i j))
  | nonorientable n hn x inj =>
    refine isCyclicallyReduced_flatten_atomSpecs _
      (fun a ha => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (by simpa [atomSpecs] using ha)
        simp [AtomSpec.letters])
      (by
        rw [atomSpecs, List.ofFn_eq_map, List.isChain_map]
        exact (List.nodup_finRange n).isChain.imp fun _ _ _ => AtomSpec.not_combines_sq _ _)
      (fun _ ha₁ _ ha₂ => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (by simpa [atomSpecs] using List.mem_of_getLast? ha₁)
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (by simpa [atomSpecs] using List.mem_of_head? ha₂)
        exact AtomSpec.not_combines_sq _ _)
  | orientableCoeff n m hnm x y z inj c hc d hd =>
    have hinj₁ := (Sum.elim_injective.1 inj).1
    let g : Fin n ⊕ Fin m → AtomSpec G X :=
      Sum.elim (fun i => .comm (x i) (y i)) (fun j => .conj (z j) (c j))
    have hatoms : (orientableCoeff n m hnm x y z inj c hc d hd).atomSpecs =
        ((List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr).map g := by
      simp [atomSpecs, g, List.map_append, List.map_map, Function.comp_def, List.ofFn_eq_map]
    rw [wordLetters, hatoms]
    refine isCyclicallyReduced_flatten_atomSpecs_append_inl g (fun s => by
      rcases s with i | j
      · have hxy := (Sum.elim_injective.1 hinj₁).2.2 i i
        simp [g, AtomSpec.letters, hxy, hxy.symm]
      · simp [g, AtomSpec.letters, hc j]) (fun s₁ s₂ hs => ?_) hd
    rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂
    · exact ((Sum.elim_injective.1 hinj₁).2.2 i₂ i₁).symm
    · exact (Sum.elim_injective.1 inj).2.2 (.inr i₁) j₂
    · exact ((Sum.elim_injective.1 inj).2.2 (.inl i₂) j₁).symm
    · exact fun h => hs (congrArg Sum.inr ((Sum.elim_injective.1 inj).2.1 h))
  | nonorientableCoeff n m hn x z inj c hc d hd =>
    let g : Fin n ⊕ Fin m → AtomSpec G X :=
      Sum.elim (fun i => .sq (x i)) (fun j => .conj (z j) (c j))
    have hatoms : (nonorientableCoeff n m hn x z inj c hc d hd).atomSpecs =
        ((List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr).map g := by
      simp [atomSpecs, g, List.map_append, List.map_map, Function.comp_def, List.ofFn_eq_map]
    rw [wordLetters, hatoms]
    refine isCyclicallyReduced_flatten_atomSpecs_append_inl g (fun s => by
      rcases s with i | j
      · simp [g, AtomSpec.letters]
      · simp [g, AtomSpec.letters, hc j]) (fun s₁ s₂ hs => ?_) hd
    have hne_v : Sum.elim x z s₁ ≠ Sum.elim x z s₂ := inj.ne hs
    rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂ <;> exact hne_v

/-- The reduced word of the left side of a standard quadratic equation is cyclically reduced. -/
@[simp] theorem isCyclicallyReduced_reducedWord (S : Standard G X) :
    GX.IsCyclicallyReduced (GX.reducedWord S.toWord) := by
  have hc := isCyclicallyReduced_wordLetters S
  rwa [(GX.reducedWord_eq_iff hc.isReduced).2 (prod_wordLetters S)]

omit [Group G] in
private theorem AtomSpec.countVar_letters [DecidableEq X] (x : X) (a : AtomSpec G X) :
    GX.countVar x a.letters = 2 * a.vars.count x := by
  cases a with
  | comm u v =>
    by_cases hu : u = x <;> by_cases hv : v = x <;>
      simp [AtomSpec.letters, AtomSpec.vars, hu, hv]
  | sq u =>
    by_cases hu : u = x <;> simp [AtomSpec.letters, AtomSpec.vars, hu]
  | conj u c =>
    by_cases hu : u = x <;> simp [AtomSpec.letters, AtomSpec.vars, hu]

private theorem countVar_wordLetters [DecidableEq X] (x : X) (S : Standard G X) :
    GX.countVar x (wordLetters S) = 2 * (S.atomSpecs.flatMap AtomSpec.vars).count x := by
  have hfl (as : List (AtomSpec G X)) :
      GX.countVar x (as.map AtomSpec.letters).flatten = 2 * (as.flatMap AtomSpec.vars).count x := by
    induction as with
    | nil => simp
    | cons a as ih =>
      simp [GX.countVar_append, AtomSpec.countVar_letters, List.count_append, ih, mul_add]
  cases S <;> simp [wordLetters, GX.countVar_append, hfl]

private theorem nodup_flatMap_atomSpecs_vars (S : Standard G X) :
    (S.atomSpecs.flatMap AtomSpec.vars).Nodup := by
  have hcomm {n : ℕ} {x y : Fin n → X} (h : (Sum.elim x y).Injective) :
      ((List.ofFn fun i => AtomSpec.comm (G := G) (x i) (y i)).flatMap AtomSpec.vars).Nodup := by
    have ⟨hx, hy, hxy⟩ := Sum.elim_injective.1 h
    rw [List.ofFn_eq_map, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun i _ => ?_, (List.nodup_finRange n).imp fun {i j} hij v hv₁ hv₂ => ?_⟩
    · simp only [AtomSpec.vars, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      exact hxy i i
    · simp only [AtomSpec.vars, List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h' | h'
      · exact hij (hx h')
      · exact hxy i j h'
      · exact hxy j i h'.symm
      · exact hij (hy h')
  have hsingle {n : ℕ} (f : Fin n → AtomSpec G X) (u : Fin n → X) (hu : u.Injective)
      (hvars : ∀ i, (f i).vars = [u i]) : ((List.ofFn f).flatMap AtomSpec.vars).Nodup := by
    rw [List.ofFn_eq_map, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun i _ => by simp [hvars], (List.nodup_finRange n).imp fun {i j} hij v hv₁ hv₂ => ?_⟩
    simp only [hvars, List.mem_singleton] at hv₁ hv₂
    exact hij (hu (hv₁.symm.trans hv₂))
  cases S with
  | orientable _ _ _ _ inj => exact hcomm inj
  | nonorientable _ _ _ inj => exact hsingle _ _ inj fun _ => rfl
  | orientableCoeff _ _ _ x y z inj _ _ _ _ =>
    have hinj := Sum.elim_injective.1 inj
    rw [atomSpecs, List.flatMap_append]
    refine (hcomm hinj.1).append (hsingle _ _ hinj.2.1 fun _ => rfl) fun v hv₁ hv₂ => ?_
    simp only [List.mem_flatMap, List.mem_ofFn] at hv₁ hv₂
    obtain ⟨_, ⟨i, rfl⟩, h₁⟩ := hv₁
    obtain ⟨_, ⟨j, rfl⟩, h₂⟩ := hv₂
    simp only [AtomSpec.vars, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl
    · exact hinj.2.2 (.inl i) j h₂
    · exact hinj.2.2 (.inr i) j h₂
  | nonorientableCoeff _ _ _ x z inj _ _ _ _ =>
    have hinj := Sum.elim_injective.1 inj
    rw [atomSpecs, List.flatMap_append]
    refine (hsingle _ _ hinj.1 fun _ => rfl).append (hsingle _ _ hinj.2.1 fun _ => rfl)
      fun v hv₁ hv₂ => ?_
    simp only [List.mem_flatMap, List.mem_ofFn] at hv₁ hv₂
    obtain ⟨_, ⟨i, rfl⟩, h₁⟩ := hv₁
    obtain ⟨_, ⟨j, rfl⟩, h₂⟩ := hv₂
    simp only [AtomSpec.vars, List.mem_singleton] at h₁ h₂
    subst h₁
    exact hinj.2.2 i j h₂

private theorem mem_flatMap_atomSpecs_vars {S : Standard G X} {v : X} :
    v ∈ S.atomSpecs.flatMap AtomSpec.vars ↔ v ∈ S.vars := by
  cases S <;> simp [atomSpecs, AtomSpec.vars, List.mem_flatMap, List.mem_ofFn, exists_or, eq_comm]

/-- Each variable occurs twice in a standard quadratic equation if it belongs to `S.vars`, and
zero times otherwise. -/
theorem occurrences_toWord (S : Standard G X) (x : X) [Decidable (x ∈ S.vars)] :
    GX.occurrences x S.toWord = if x ∈ S.vars then 2 else 0 := by
  classical
  rw [← prod_wordLetters S, (isCyclicallyReduced_wordLetters S).isReduced.occurrences_prod,
    countVar_wordLetters]
  simp only [List.Nodup.count (nodup_flatMap_atomSpecs_vars S), mem_flatMap_atomSpecs_vars,
    mul_ite, mul_one, mul_zero]

/-- Every variable in `S.vars` occurs twice in the standard quadratic equation `S`. -/
theorem occurrences_toWord_of_mem_vars {S : Standard G X} {x : X} (hx : x ∈ S.vars) :
    GX.occurrences x S.toWord = 2 := by classical simp [occurrences_toWord, hx]

/-- A variable outside `S.vars` does not occur in the standard quadratic equation `S`. -/
theorem occurrences_toWord_of_notMem_vars {S : Standard G X} {x : X} (hx : x ∉ S.vars) :
    GX.occurrences x S.toWord = 0 := by classical simp [occurrences_toWord, hx]

/-- Every standard quadratic equation is strictly quadratic (see `occurrences_toWord` for the
per-variable occurrence counts). -/
theorem isStrictlyQuadratic (S : Standard G X) : IsStrictlyQuadratic {S.toWord} := by
  classical
  exact isStrictlyQuadratic_singleton.2 fun x => by rw [occurrences_toWord]; split_ifs <;> simp

/-- Every standard quadratic equation is quadratic: each of its variables occurs at most twice. -/
theorem isQuadratic (S : Standard G X) : IsQuadratic {S.toWord} := S.isStrictlyQuadratic.isQuadratic

/-- A variable belongs to `S.vars` if and only if it occurs in `S.toWord`. -/
theorem mem_vars_iff_occurrences_toWord_ne_zero {S : Standard G X} {x : X} :
    x ∈ S.vars ↔ GX.occurrences x S.toWord ≠ 0 := by
  classical rw [occurrences_toWord]; split_ifs with hx <;> simp [hx]

/-- The finite support of `S.toWord` coerces to `S.vars`. -/
theorem coe_occVars_toWord (S : Standard G X) : (GX.occVars S.toWord : Set X) = S.vars := by
  ext x; simp [mem_vars_iff_occurrences_toWord_ne_zero]

@[simp] theorem occurrences_toWord_eq_zero_iff {S : Standard G X} {x : X} :
    GX.occurrences x S.toWord = 0 ↔ x ∉ S.vars := by
  rw [← not_iff_not, not_not, mem_vars_iff_occurrences_toWord_ne_zero]

@[simp] theorem occurrences_toWord_eq_two_iff {S : Standard G X} {x : X} :
    GX.occurrences x S.toWord = 2 ↔ x ∈ S.vars :=
  ⟨fun h => mem_vars_iff_occurrences_toWord_ne_zero.2 (by omega), occurrences_toWord_of_mem_vars⟩

/-- A variable is avoided by the left side of a standard quadratic equation if and only if it is
outside `S.vars`. -/
@[simp]
theorem toWord_mem_avoiding_iff [DecidableEq X] {S : Standard G X} {x : X} :
    S.toWord ∈ GX.avoiding x ↔ x ∉ S.vars := by
  rw [GX.mem_avoiding_iff_occurrences_eq_zero, ← not_iff_not, not_not,
    S.mem_vars_iff_occurrences_toWord_ne_zero]

/-- Every standard quadratic equation involves at least one variable. -/
theorem vars_nonempty (S : Standard G X) : S.vars.Nonempty := by
  cases S with
  | orientable n hn x _ _ => rw [vars_orientable]; exact ⟨_, ⟨.inl ⟨0, hn⟩, rfl⟩⟩
  | orientableCoeff n m hnm x _ z _ _ _ _ _ =>
    rw [vars_orientableCoeff]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨_, ⟨.inr ⟨0, by omega⟩, rfl⟩⟩
    · exact ⟨_, ⟨.inl (.inl ⟨0, hn⟩), rfl⟩⟩
  | nonorientable n hn x _ => rw [vars_nonorientable]; exact ⟨_, ⟨⟨0, hn⟩, rfl⟩⟩
  | nonorientableCoeff n _ hn x _ _ _ _ _ _ =>
    rw [vars_nonorientableCoeff]; exact ⟨_, ⟨.inl ⟨0, hn⟩, rfl⟩⟩

end IsQuadratic

end Standard

/-! ### Examples -/

section Examples

/-- The commutator `x⁻¹ y⁻¹ x y` is a standard quadratic word. -/
theorem exists_standard_toWord_eq_commutator : ∃ S : Standard G (Fin 2),
    S.toWord = (inr (.of 0))⁻¹ * (inr (.of 1))⁻¹ * inr (.of 0) * inr (.of 1) :=
  ⟨.orientable 1 one_pos ![0] ![1] ((Function.injective_of_subsingleton _).sumElim
      (Function.injective_of_subsingleton _) (by simp)), by
    simp [Standard.toWord_def, commutatorElement_def, mul_assoc]⟩

/-- `x₁² x₂² x₃² = 1` is a standard quadratic equation of type (3), non-orientable of genus `3`,
with atomic rank `3` and Euler characteristic `-1`. -/
theorem isStandard_x2y2z2 : ∃ S : Standard G (Fin 3),
    S.toWord = inr (.of 0) ^ 2 * inr (.of 1) ^ 2 * inr (.of 2) ^ 2 ∧ ¬S.IsOrientable ∧
      S.genus = 3 ∧ S.atomicRank = 3 ∧ S.eulerChar = -1 :=
  ⟨.nonorientable 3 (by omega) id Function.injective_id, by
    simp [Standard.toWord_def, List.ofFn_succ, mul_assoc], by simp, by simp, by simp,
    by simp⟩

/-- `x₁² x₂² x₃²` is strictly quadratic. -/
theorem isStrictlyQuadratic_x2y2z2 :
    IsStrictlyQuadratic {(inr (.of 0) ^ 2 * inr (.of 1) ^ 2 * inr (.of 2) ^ 2 : GX G (Fin 3))} := by
  obtain ⟨S, hS, -⟩ := isStandard_x2y2z2 (G := G)
  exact hS ▸ S.isStrictlyQuadratic

end Examples

end TauCeti.GroupAlgGeom.Quadratic
