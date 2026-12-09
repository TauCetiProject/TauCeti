/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Contracting two adjacent entries of a tuple of objects, as a functor

For a monoidal category `C` and `i : Fin n`, `TauCeti.piContractNth C i` is the functor
`(Fin (n + 1) → C) ⥤ (Fin n → C)` that tensors the entries `i` and `i + 1` of a tuple together.
On objects it is Mathlib's `Fin.contractNth` for the operation `⊗` (`TauCeti.piContractNth_obj`).
It is the companion of `TauCeti.piInsertNth`; the tensor powers of a monoidal functor are
compatible with it (`CategoryTheory.Functor.tensorPowContractNthIso`).

The functor is defined by recursion on `i`. Contracting at `0` tensors the first two entries, and
contracting at `i.succ` keeps the first entry and contracts the remaining ones at `i`
(`TauCeti.piContractNth_zero_obj`, `TauCeti.piContractNth_succ_obj`). The entries of the result
are described by `TauCeti.piContractNth_obj_of_lt`, `TauCeti.piContractNth_obj_self` and
`TauCeti.piContractNth_obj_of_gt`.

Finally, `TauCeti.piContractNthContractNthHom` compares contracting twice in the two possible
orders, and `TauCeti.piContractNthInitHom`, `TauCeti.piContractNthLastHom`,
`TauCeti.piContractNthLastInitHom` and `TauCeti.piContractNthLastLastHom` compare contracting with
dropping the last entry. These are the coherences behind the cosimplicial identities of the
Davydov–Yetter complex.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

-- Exposed: tensor powers compute on the image of this functor without rewriting its objects.
/-- The functor `(Fin (n + 1) → C) ⥤ (Fin n → C)` tensoring the entries `i` and `i + 1` of a
tuple together: `(X₀, …, Xₙ) ↦ (X₀, …, X_{i-1}, X_i ⊗ X_{i+1}, X_{i+2}, …, Xₙ)`. On objects it
is Mathlib's `Fin.contractNth` for the operation `⊗` (`TauCeti.piContractNth_obj`). -/
def piContractNth {n : ℕ} (i : Fin n) : (Fin (n + 1) → C) ⥤ (Fin n → C) :=
  go i.val i.isLt
where
  /-- The recursion behind `piContractNth`, on the value of the position. -/
  go : (k : ℕ) → {n : ℕ} → k < n → (Fin (n + 1) → C) ⥤ (Fin n → C)
    | _, 0, h => absurd h (by omega)
    | 0, _ + 1, _ => Functor.pi' (Fin.cons
        ((Pi.eval _ 0).prod' (Pi.eval _ 1) ⋙ tensor C) fun j ↦ Pi.eval _ j.succ.succ)
    | k + 1, _ + 1, h => Functor.pi' (Fin.cons (Pi.eval _ 0)
        fun j ↦ Pi.comap _ Fin.succ ⋙ go k (by omega) ⋙ Pi.eval _ j)
  termination_by structural k => k

variable {C}

/-- Contracting at position `0` tensors the first two entries. -/
theorem piContractNth_zero_obj {n : ℕ} (X : Fin (n + 2) → C) :
    (piContractNth C 0).obj X = Fin.cons (X 0 ⊗ X 1) fun j ↦ X j.succ.succ := by
  funext j
  cases j using Fin.cases <;> rfl

/-- Contracting at position `i.succ` keeps the first entry and contracts the others at
position `i`. -/
theorem piContractNth_succ_obj {n : ℕ} (i : Fin (n + 1)) (X : Fin (n + 3) → C) :
    (piContractNth C i.succ).obj X = Fin.cons (X 0) ((piContractNth C i).obj fun j ↦ X j.succ) := by
  funext j
  cases j using Fin.cases <;> rfl

/-- Before the contracted position, contracting keeps the entries of the tuple. -/
@[simp]
theorem piContractNth_obj_of_lt {n : ℕ} {i j : Fin n} (h : j < i) (X : Fin (n + 1) → C) :
    (piContractNth C i).obj X j = X j.castSucc := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact absurd h (Fin.not_lt_zero j)
    | succ i =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact ih (Fin.succ_lt_succ_iff.mp h) _

/-- At the contracted position, contracting tensors the two entries `i` and `i + 1` together. -/
@[simp]
theorem piContractNth_obj_self {n : ℕ} (i : Fin n) (X : Fin (n + 1) → C) :
    (piContractNth C i).obj X i = X i.castSucc ⊗ X i.succ := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i _

/-- After the contracted position, contracting shifts the entries of the tuple down by one. -/
@[simp]
theorem piContractNth_obj_of_gt {n : ℕ} {i j : Fin n} (h : i < j) (X : Fin (n + 1) → C) :
    (piContractNth C i).obj X j = X j.succ := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact absurd h (Fin.not_lt_zero i)
    | succ j =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact ih (Fin.succ_lt_succ_iff.mp h) _

-- Not `@[simp]`: rewriting the tuple first would block the entry lemmas above.
/-- On objects, `piContractNth C i` is Mathlib's `Fin.contractNth i.castSucc` for the operation
`⊗`. -/
theorem piContractNth_obj {n : ℕ} (i : Fin n) (X : Fin (n + 1) → C) :
    (piContractNth C i).obj X = Fin.contractNth i.castSucc (· ⊗ ·) X := by
  funext j
  rcases lt_trichotomy j i with h | rfl | h
  · exact (piContractNth_obj_of_lt h X).trans (Fin.contractNth_apply_of_lt _ _ _ _ h).symm
  · exact (piContractNth_obj_self j X).trans (Fin.contractNth_apply_of_eq _ _ _ _ rfl).symm
  · exact (piContractNth_obj_of_gt h X).trans (Fin.contractNth_apply_of_gt _ _ _ _ h).symm

/-- Contracting at position `0`, the first entry of the morphism is the tensor product of the first
two. -/
@[simp]
theorem piContractNth_zero_map_zero {n : ℕ} {X Y : Fin (n + 2) → C} (f : X ⟶ Y) :
    (piContractNth C 0).map f 0 = f 0 ⊗ₘ f 1 :=
  (rfl)

/-- Contracting at position `0`, the later entries of the morphism are shifted down by one. -/
@[simp]
theorem piContractNth_zero_map_succ {n : ℕ} {X Y : Fin (n + 2) → C} (f : X ⟶ Y) (j : Fin n) :
    (piContractNth C 0).map f j.succ = f j.succ.succ :=
  (rfl)

/-- Contracting at position `i.succ`, the first entry of the morphism is kept. -/
@[simp]
theorem piContractNth_succ_map_zero {n : ℕ} (i : Fin (n + 1)) {X Y : Fin (n + 3) → C} (f : X ⟶ Y) :
    (piContractNth C i.succ).map f 0 = f 0 :=
  (rfl)

/-- Contracting at position `i.succ`, the later entries of the morphism are those of the
contraction at position `i` of the remaining entries. -/
@[simp]
theorem piContractNth_succ_map_succ {n : ℕ} (i : Fin (n + 1)) {X Y : Fin (n + 3) → C} (f : X ⟶ Y)
    (j : Fin (n + 1)) :
    (piContractNth C i.succ).map f j.succ = (piContractNth C i).map (fun k ↦ f k.succ) j :=
  (rfl)

/-!
### Comparing two contractions

Contracting a tuple twice, at positions `a` and `b + 1` or at positions `a` and `b` in the other
order, gives tuples which agree up to the associator of `C` at the contracted position when
`a = b`, and coincide when `a < b`. Contracting at a position other than the last commutes with
dropping the last entry, and contracting at the last position replaces the last two entries by
their tensor product. The following morphisms record these comparisons. Their components are
identities, except for one associator. They are defined by recursion on the position, like
`TauCeti.piContractNth`, so that they compute on its recursive description; this is what the
tensor powers of a monoidal functor need (`CategoryTheory.Functor.tensorPowContractNthIso`).
-/

/-- For `a ≤ b`, the comparison from contracting at `b + 1` and then at `a` to contracting at
`a` and then at `b`. Its components are identities, except at position `a` when `a = b`, where it
is the inverse associator `X_a ⊗ (X_{a+1} ⊗ X_{a+2}) ⟶ (X_a ⊗ X_{a+1}) ⊗ X_{a+2}`. -/
def piContractNthContractNthHom : {n : ℕ} → (a b : Fin n) → a ≤ b → (X : Fin (n + 2) → C) →
    ((piContractNth C a).obj ((piContractNth C b.succ).obj X) ⟶
      (piContractNth C b).obj ((piContractNth C a.castSucc).obj X))
  | _ + 1, ⟨0, _⟩, ⟨0, _⟩, _, X =>
    Fin.cases (motive := fun j ↦ (piContractNth C 0).obj ((piContractNth C 1).obj X) j ⟶
        (piContractNth C 0).obj ((piContractNth C 0).obj X) j)
      (α_ (X 0) (X 1) (X 2)).inv fun _ ↦ 𝟙 _
  | _ + 1, ⟨0, _⟩, ⟨b + 1, hb⟩, _, X =>
    Fin.cases (motive := fun j ↦
        (piContractNth C 0).obj ((piContractNth C (⟨b + 1, hb⟩ : Fin _).succ).obj X) j ⟶
        (piContractNth C ⟨b + 1, hb⟩).obj ((piContractNth C 0).obj X) j)
      (𝟙 _) fun _ ↦ 𝟙 _
  | _ + 1, ⟨a + 1, ha⟩, ⟨b + 1, hb⟩, h, X =>
    Fin.cases (motive := fun j ↦
        (piContractNth C ⟨a + 1, ha⟩).obj ((piContractNth C (⟨b + 1, hb⟩ : Fin _).succ).obj X) j ⟶
        (piContractNth C ⟨b + 1, hb⟩).obj
          ((piContractNth C (⟨a + 1, ha⟩ : Fin _).castSucc).obj X) j)
      (𝟙 (X 0)) (piContractNthContractNthHom ⟨a, by omega⟩ ⟨b, by omega⟩
        (by simpa [Fin.le_def] using h) fun j ↦ X j.succ)
  | _ + 1, ⟨_ + 1, _⟩, ⟨0, _⟩, h, _ => absurd h (by simp)

theorem piContractNthContractNthHom_zero_zero {n : ℕ} (X : Fin (n + 3) → C) :
    piContractNthContractNthHom (0 : Fin (n + 1)) 0 le_rfl X =
      Fin.cases (motive := fun j ↦ (piContractNth C 0).obj ((piContractNth C 1).obj X) j ⟶
        (piContractNth C 0).obj ((piContractNth C 0).obj X) j)
      (α_ (X 0) (X 1) (X 2)).inv fun _ ↦ 𝟙 _ :=
  (rfl)

theorem piContractNthContractNthHom_zero_succ {n : ℕ} (b : Fin n) (X : Fin (n + 3) → C) :
    piContractNthContractNthHom (0 : Fin (n + 1)) b.succ (Fin.zero_le _) X =
      Fin.cases (motive := fun j ↦
        (piContractNth C 0).obj ((piContractNth C b.succ.succ).obj X) j ⟶
        (piContractNth C b.succ).obj ((piContractNth C 0).obj X) j)
      (𝟙 _) fun _ ↦ 𝟙 _ :=
  (rfl)

theorem piContractNthContractNthHom_succ_succ {n : ℕ} (a b : Fin n) (h : a ≤ b)
    (X : Fin (n + 3) → C) :
    piContractNthContractNthHom a.succ b.succ (Fin.succ_le_succ_iff.mpr h) X =
      Fin.cases (motive := fun j ↦
        (piContractNth C a.succ).obj ((piContractNth C b.succ.succ).obj X) j ⟶
        (piContractNth C b.succ).obj ((piContractNth C a.succ.castSucc).obj X) j)
      (𝟙 (X 0)) (piContractNthContractNthHom a b h fun j ↦ X j.succ) :=
  (rfl)

/-- Contracting at a position `a` other than the last commutes with dropping the last entry:
the comparison, with identity components, from contracting the first `n + 1` entries at `a` to
dropping the last entry of the tuple contracted at `a`. -/
def piContractNthInitHom : {n : ℕ} → (a : Fin n) → (X : Fin (n + 2) → C) →
    ((piContractNth C a).obj (fun j ↦ X j.castSucc) ⟶
      fun j ↦ (piContractNth C a.castSucc).obj X j.castSucc)
  | _ + 1, ⟨0, _⟩, X =>
    Fin.cases (motive := fun j ↦ (piContractNth C 0).obj (fun j ↦ X j.castSucc) j ⟶
        (piContractNth C 0).obj X j.castSucc) (𝟙 _) fun _ ↦ 𝟙 _
  | _ + 1, ⟨a + 1, ha⟩, X =>
    Fin.cases (motive := fun j ↦ (piContractNth C ⟨a + 1, ha⟩).obj (fun j ↦ X j.castSucc) j ⟶
        (piContractNth C (⟨a + 1, ha⟩ : Fin _).castSucc).obj X j.castSucc)
      (𝟙 (X 0)) (piContractNthInitHom ⟨a, by omega⟩ fun j ↦ X j.succ)

/-- Contracting at a position `a` other than the last keeps the last entry: the identity
morphism from the last entry of the tuple to the last entry of the tuple contracted at `a`. -/
def piContractNthLastHom : {n : ℕ} → (a : Fin n) → (X : Fin (n + 2) → C) →
    (X (Fin.last (n + 1)) ⟶ (piContractNth C a.castSucc).obj X (Fin.last n))
  | _ + 1, ⟨0, _⟩, _ => 𝟙 _
  | _ + 1, ⟨a + 1, _⟩, X => piContractNthLastHom ⟨a, by omega⟩ fun j ↦ X j.succ

theorem piContractNthInitHom_zero {n : ℕ} (X : Fin (n + 3) → C) :
    piContractNthInitHom (0 : Fin (n + 1)) X =
      Fin.cases (motive := fun j ↦ (piContractNth C 0).obj (fun j ↦ X j.castSucc) j ⟶
        (piContractNth C 0).obj X j.castSucc) (𝟙 _) fun _ ↦ 𝟙 _ :=
  (rfl)

theorem piContractNthInitHom_succ {n : ℕ} (a : Fin n) (X : Fin (n + 3) → C) :
    piContractNthInitHom a.succ X =
      Fin.cases (motive := fun j ↦ (piContractNth C a.succ).obj (fun j ↦ X j.castSucc) j ⟶
        (piContractNth C a.succ.castSucc).obj X j.castSucc)
      (𝟙 (X 0)) (piContractNthInitHom a fun j ↦ X j.succ) :=
  (rfl)

theorem piContractNthLastHom_zero {n : ℕ} (X : Fin (n + 3) → C) :
    piContractNthLastHom (0 : Fin (n + 1)) X = 𝟙 _ :=
  (rfl)

theorem piContractNthLastHom_succ {n : ℕ} (a : Fin n) (X : Fin (n + 3) → C) :
    piContractNthLastHom a.succ X = piContractNthLastHom a fun j ↦ X j.succ :=
  (rfl)

/-- Contracting at the last position and then dropping the last entry is dropping the last two
entries: the comparison with identity components. -/
def piContractNthLastInitHom : (n : ℕ) → (X : Fin (n + 2) → C) →
    ((fun j : Fin n ↦ (piContractNth C (Fin.last n)).obj X j.castSucc) ⟶
      fun j : Fin n ↦ X j.castSucc.castSucc)
  | 0, _ => fun j ↦ j.elim0
  | n + 1, X =>
    Fin.cases (motive := fun j ↦ (piContractNth C (Fin.last (n + 1))).obj X j.castSucc ⟶
        X j.castSucc.castSucc) (𝟙 (X 0)) (piContractNthLastInitHom n fun j ↦ X j.succ)

/-- The last entry of the tuple contracted at the last position is the tensor product of the
last two entries: the identity morphism between them. -/
def piContractNthLastLastHom : (n : ℕ) → (X : Fin (n + 2) → C) →
    ((piContractNth C (Fin.last n)).obj X (Fin.last n) ⟶
      X (Fin.last n).castSucc ⊗ X (Fin.last (n + 1)))
  | 0, _ => 𝟙 _
  | n + 1, X => piContractNthLastLastHom n fun j ↦ X j.succ

theorem piContractNthLastInitHom_zero (X : Fin 2 → C) :
    piContractNthLastInitHom 0 X = fun j ↦ j.elim0 :=
  (rfl)

theorem piContractNthLastInitHom_succ {n : ℕ} (X : Fin (n + 3) → C) :
    piContractNthLastInitHom (n + 1) X =
      Fin.cases (motive := fun j ↦ (piContractNth C (Fin.last (n + 1))).obj X j.castSucc ⟶
        X j.castSucc.castSucc) (𝟙 (X 0)) (piContractNthLastInitHom n fun j ↦ X j.succ) :=
  (rfl)

theorem piContractNthLastLastHom_zero (X : Fin 2 → C) :
    piContractNthLastLastHom 0 X = 𝟙 _ :=
  (rfl)

theorem piContractNthLastLastHom_succ {n : ℕ} (X : Fin (n + 3) → C) :
    piContractNthLastLastHom (n + 1) X = piContractNthLastLastHom n fun j ↦ X j.succ :=
  (rfl)

end TauCeti
