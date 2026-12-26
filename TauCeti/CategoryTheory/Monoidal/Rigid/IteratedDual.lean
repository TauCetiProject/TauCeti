/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Iterated duals in a rigid monoidal category

For an object `X` of a right (resp. left) rigid monoidal category, `TauCeti.iteratedRightDual n X`
(resp. `TauCeti.iteratedLeftDual n X`) is the `n`-fold right dual `Xᘁ⋯ᘁ` (resp. left dual
`ᘁ⋯ᘁX`), using the duals chosen by the rigid structure. In a rigid monoidal category these
combine into the iterated dual at an integer level, `TauCeti.iteratedDual n X`: the `n`-fold right
dual for `n ≥ 0` and the `-n`-fold left dual for `n < 0`.

Taking one more dual shifts the level by one (`TauCeti.iteratedDualRightDualIso`,
`TauCeti.iteratedDualLeftDualIso`). Where this cancels a dual of the opposite handedness, the
identification `(ᘁY)ᘁ ≅ Y` or `ᘁ(Yᘁ) ≅ Y` is Mathlib's comparison `rightDualIso` or `leftDualIso`
between two duals of the same object. Two duals of the same handedness are never identified, so
no pivotal structure is used.

Consecutive levels are paired: `TauCeti.iteratedDualExactPairing n X` is an exact pairing between
the iterated duals at levels `n` and `n + 1`, the chosen right dual pairing for `n ≥ 0` and the
chosen left dual pairing for `n < 0`, and `TauCeti.iteratedDualLeftExactPairing n X` is the same
pairing indexed by its right member, between the levels `n - 1` and `n`. These are the cup and cap
of a strand whose endpoints have consecutive levels. The level shifts are exactly the comparisons
between duals that these pairings determine (`TauCeti.iteratedDualRightDualIso_eq_rightDualIso`,
`TauCeti.iteratedDualLeftDualIso_eq_leftDualIso`). The two indexings pair the same objects: the
mate of the identity between them is a transport
(`TauCeti.rightMate_iteratedDualLeftExactPairing_id`).

An isomorphism `e : X ≅ Y` induces isomorphisms of the iterated duals at every level
(`TauCeti.iteratedRightDualMapIso`, `TauCeti.iteratedLeftDualMapIso` and
`TauCeti.iteratedDualMapIso`): each dual acts by the adjoint mate of the inverse, so the
isomorphisms are covariant at every level. They are functorial in `e`, and at consecutive levels
they are mates of each other's inverses with respect to the pairings above
(`TauCeti.rightMate_iteratedDualMapIso_inv`, `TauCeti.leftMate_iteratedDualMapIso_inv`), so
the level shifts are natural (`TauCeti.iteratedDualRightDualIso_hom_naturality`,
`TauCeti.iteratedDualLeftDualIso_hom_naturality`).

The integer-level convention is that of Joyal and Street, *Planar diagrams and tensor
algebra*, §2: the right dual of an object at level `n` is at level `n + 1`.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Right

variable [RightRigidCategory C]

/-- The `n`-fold iterated right dual `X ↦ Xᘁ` of an object of a right rigid monoidal category. -/
@[expose]
def iteratedRightDual : ℕ → C → C
  | 0, X => X
  | n + 1, X => (iteratedRightDual n X)ᘁ

@[simp] theorem iteratedRightDual_zero (X : C) : iteratedRightDual 0 X = X := rfl

@[simp] theorem iteratedRightDual_succ (n : ℕ) (X : C) :
    iteratedRightDual (n + 1) X = (iteratedRightDual n X)ᘁ := rfl

/-- The `n`-fold iterated right dual of an isomorphism `e : X ≅ Y`: at each step, the right
adjoint mate of the inverse. -/
def iteratedRightDualMapIso : (n : ℕ) → {X Y : C} → (X ≅ Y) →
    (iteratedRightDual n X ≅ iteratedRightDual n Y)
  | 0, _, _, e => e
  | n + 1, _, _, e => (iteratedRightDualMapIso n e).symm.rightAdjointMate

@[simp] theorem iteratedRightDualMapIso_zero {X Y : C} (e : X ≅ Y) :
    iteratedRightDualMapIso 0 e = e := (rfl)

@[simp] theorem iteratedRightDualMapIso_succ (n : ℕ) {X Y : C} (e : X ≅ Y) :
    iteratedRightDualMapIso (n + 1) e = (iteratedRightDualMapIso n e).symm.rightAdjointMate :=
  (rfl)

@[simp] theorem iteratedRightDualMapIso_refl (n : ℕ) (X : C) :
    iteratedRightDualMapIso n (Iso.refl X) = Iso.refl _ := by
  induction n with
  | zero => rfl
  | succ n ih => ext; simp [ih]

@[simp] theorem iteratedRightDualMapIso_trans (n : ℕ) {X Y Z : C} (e : X ≅ Y) (e' : Y ≅ Z) :
    iteratedRightDualMapIso n (e ≪≫ e') =
      iteratedRightDualMapIso n e ≪≫ iteratedRightDualMapIso n e' := by
  induction n with
  | zero => rfl
  | succ n ih => ext; simp [ih, comp_rightAdjointMate]

@[simp] theorem iteratedRightDualMapIso_symm (n : ℕ) {X Y : C} (e : X ≅ Y) :
    iteratedRightDualMapIso n e.symm = (iteratedRightDualMapIso n e).symm := by
  induction n with
  | zero => rfl
  | succ n ih => ext; simp [ih]

end Right

section Left

variable [LeftRigidCategory C]

/-- The `n`-fold iterated left dual `X ↦ ᘁX` of an object of a left rigid monoidal category. -/
@[expose]
def iteratedLeftDual : ℕ → C → C
  | 0, X => X
  | n + 1, X => (ᘁ(iteratedLeftDual n X) : C)

@[simp] theorem iteratedLeftDual_zero (X : C) : iteratedLeftDual 0 X = X := rfl

@[simp] theorem iteratedLeftDual_succ (n : ℕ) (X : C) :
    iteratedLeftDual (n + 1) X = (ᘁ(iteratedLeftDual n X) : C) := rfl

/-- The `n`-fold iterated left dual of an isomorphism `e : X ≅ Y`: at each step, the left adjoint
mate of the inverse. -/
def iteratedLeftDualMapIso : (n : ℕ) → {X Y : C} → (X ≅ Y) →
    (iteratedLeftDual n X ≅ iteratedLeftDual n Y)
  | 0, _, _, e => e
  | n + 1, _, _, e => (iteratedLeftDualMapIso n e).symm.leftAdjointMate

@[simp] theorem iteratedLeftDualMapIso_zero {X Y : C} (e : X ≅ Y) :
    iteratedLeftDualMapIso 0 e = e := (rfl)

@[simp] theorem iteratedLeftDualMapIso_succ (n : ℕ) {X Y : C} (e : X ≅ Y) :
    iteratedLeftDualMapIso (n + 1) e = (iteratedLeftDualMapIso n e).symm.leftAdjointMate :=
  (rfl)

@[simp] theorem iteratedLeftDualMapIso_refl (n : ℕ) (X : C) :
    iteratedLeftDualMapIso n (Iso.refl X) = Iso.refl _ := by
  induction n with
  | zero => rfl
  | succ n ih => ext; simp [ih]

@[simp] theorem iteratedLeftDualMapIso_trans (n : ℕ) {X Y Z : C} (e : X ≅ Y) (e' : Y ≅ Z) :
    iteratedLeftDualMapIso n (e ≪≫ e') =
      iteratedLeftDualMapIso n e ≪≫ iteratedLeftDualMapIso n e' := by
  induction n with
  | zero => rfl
  | succ n ih => ext; simp [ih, comp_leftAdjointMate]

@[simp] theorem iteratedLeftDualMapIso_symm (n : ℕ) {X Y : C} (e : X ≅ Y) :
    iteratedLeftDualMapIso n e.symm = (iteratedLeftDualMapIso n e).symm := by
  induction n with
  | zero => rfl
  | succ n ih => ext; simp [ih]

end Left

variable [RigidCategory C]

/-- The iterated dual of `X` at integer level `n`: the `n`-fold right dual for `n ≥ 0` and the
`-n`-fold left dual for `n < 0`. This is the object assigned to a letter at level `n` of a
winding word. -/
@[expose]
def iteratedDual : ℤ → C → C
  | .ofNat n, X => iteratedRightDual n X
  | .negSucc n, X => iteratedLeftDual (n + 1) X

@[simp] theorem iteratedDual_natCast (n : ℕ) (X : C) :
    iteratedDual (n : ℤ) X = iteratedRightDual n X := rfl

/-- At level `(n : ℤ) + 1` the iterated dual is the right dual of the `n`-fold iterated right
dual. -/
@[simp] theorem iteratedDual_natCast_add_one (n : ℕ) (X : C) :
    iteratedDual ((n : ℤ) + 1) X = (iteratedRightDual n X)ᘁ :=
  -- `(n : ℤ) + 1` reduces by definition to `.ofNat (n + 1)`, so this holds by `rfl`.
  rfl

@[simp] theorem iteratedDual_negSucc (n : ℕ) (X : C) :
    iteratedDual (.negSucc n) X = iteratedLeftDual (n + 1) X := rfl

@[simp] theorem iteratedDual_zero (X : C) : iteratedDual 0 X = X := rfl

@[simp] theorem iteratedDual_neg_natCast (n : ℕ) (X : C) :
    iteratedDual (-(n : ℤ)) X = iteratedLeftDual n X := by
  cases n with
  | zero => rfl
  | succ n => rfl

/-- Raising the level by one takes a right dual. For negative levels this cancels a left dual,
through the comparison `(ᘁY)ᘁ ≅ Y` between two right duals of `ᘁY`. -/
noncomputable def iteratedDualRightDualIso :
    (n : ℤ) → (X : C) → (iteratedDual n X)ᘁ ≅ iteratedDual (n + 1) X
  -- `Int.add` computes on constructors: `.ofNat n + 1`, `.negSucc 0 + 1` and
  -- `.negSucc (n + 1) + 1` reduce by definition to `.ofNat (n + 1)`, `.ofNat 0` and
  -- `.negSucc n`, so each case's target is definitionally the stated iterated dual.
  | .ofNat _, _ => Iso.refl _
  | .negSucc 0, X => rightDualIso (RightRigidCategory.rightDual (ᘁX)).exact HasLeftDual.exact
  | .negSucc (n + 1), X =>
    rightDualIso (RightRigidCategory.rightDual (ᘁ(iteratedLeftDual (n + 1) X))).exact
      HasLeftDual.exact

/-- Lowering the level by one takes a left dual. For positive levels this cancels a right dual,
through the comparison `ᘁ(Yᘁ) ≅ Y` between two left duals of `Yᘁ`. -/
noncomputable def iteratedDualLeftDualIso :
    (n : ℤ) → (X : C) → (ᘁ(iteratedDual n X) : C) ≅ iteratedDual (n - 1) X
  -- `Int.sub` computes on constructors: `.ofNat 0 - 1` and `.negSucc n - 1` reduce by definition
  -- to `.negSucc 0` and `.negSucc (n + 1)`, so those cases are `Iso.refl`. For `.ofNat (n + 1)`
  -- the level `n` is reached only through `Int.subNatNat`, so that case uses `eqToIso`.
  | .ofNat 0, _ => Iso.refl _
  | .ofNat (n + 1), X =>
    leftDualIso (LeftRigidCategory.leftDual (iteratedRightDual n X)ᘁ).exact HasRightDual.exact ≪≫
      eqToIso (by simp)
  | .negSucc _, _ => Iso.refl _

/-! The following equation lemmas hold by `rfl`: the cast `(n : ℤ)` is `.ofNat n` by definition,
and `(n : ℤ) + 1` reduces to `.ofNat (n + 1)`, so the defining pattern match fires. -/

@[simp] theorem iteratedDualRightDualIso_natCast (n : ℕ) (X : C) :
    iteratedDualRightDualIso (n : ℤ) X = Iso.refl _ := (rfl)

@[simp] theorem iteratedDualRightDualIso_negSucc_zero (X : C) :
    iteratedDualRightDualIso (.negSucc 0) X =
      rightDualIso (RightRigidCategory.rightDual (ᘁX)).exact HasLeftDual.exact := (rfl)

@[simp] theorem iteratedDualRightDualIso_negSucc_succ (n : ℕ) (X : C) :
    iteratedDualRightDualIso (.negSucc (n + 1)) X =
      rightDualIso (RightRigidCategory.rightDual (ᘁ(iteratedLeftDual (n + 1) X))).exact
        HasLeftDual.exact := (rfl)

@[simp] theorem iteratedDualLeftDualIso_zero (X : C) :
    iteratedDualLeftDualIso 0 X = Iso.refl _ := (rfl)

@[simp] theorem iteratedDualLeftDualIso_natCast_add_one (n : ℕ) (X : C) :
    iteratedDualLeftDualIso ((n : ℤ) + 1) X =
      leftDualIso (LeftRigidCategory.leftDual (iteratedRightDual n X)ᘁ).exact HasRightDual.exact ≪≫
        eqToIso (by simp) := (rfl)

@[simp] theorem iteratedDualLeftDualIso_negSucc (n : ℕ) (X : C) :
    iteratedDualLeftDualIso (.negSucc n) X = Iso.refl _ := (rfl)

/-- The exact pairing between the iterated duals at consecutive levels `n` and `n + 1`: the chosen
right dual pairing of the `n`-fold iterated right dual for `n ≥ 0`, and the chosen left dual
pairing of the `-(n + 1)`-fold iterated left dual for `n < 0`. It is the cup and cap of a strand
whose left endpoint has level `n` and whose right endpoint has level `n + 1`. -/
@[instance_reducible]
noncomputable def iteratedDualExactPairing :
    (n : ℤ) → (X : C) → ExactPairing (iteratedDual n X) (iteratedDual (n + 1) X)
  -- As in `iteratedDualRightDualIso`, `Int.add` computes on constructors, so each case's right
  -- member is definitionally the dual named by the chosen pairing.
  | .ofNat n, X => HasRightDual.exact (X := iteratedRightDual n X)
  | .negSucc 0, X => HasLeftDual.exact (Y := X)
  | .negSucc (n + 1), X => HasLeftDual.exact (Y := iteratedLeftDual (n + 1) X)

/-- The exact pairing between the iterated duals at consecutive levels `n - 1` and `n`, indexed
by its right member: the chosen left dual pairing of the iterated dual at level `n` for `n ≤ 0`,
and the chosen right dual pairing of the `(n - 1)`-fold iterated right dual for `n > 0`. -/
@[instance_reducible]
noncomputable def iteratedDualLeftExactPairing :
    (n : ℤ) → (X : C) → ExactPairing (iteratedDual (n - 1) X) (iteratedDual n X)
  -- As in `iteratedDualLeftDualIso`, `.ofNat 0 - 1` and `.negSucc n - 1` reduce by definition to
  -- `.negSucc 0` and `.negSucc (n + 1)`; for `.ofNat (n + 1)` the left member is identified with
  -- the `n`-fold iterated right dual by `eqToIso`.
  | .ofNat 0, X => HasLeftDual.exact (Y := X)
  | .ofNat (n + 1), X =>
    @exactPairingCongrLeft C _ _ _ (iteratedRightDual n X) _ HasRightDual.exact (eqToIso (by simp))
  | .negSucc n, X => HasLeftDual.exact (Y := iteratedLeftDual (n + 1) X)

/-! As for the level shifts, the following equation lemmas hold by `rfl`, since the defining
pattern matches fire on `(n : ℤ)`, `.negSucc n` and `(n : ℤ) + 1`. -/

@[simp] theorem iteratedDualExactPairing_natCast (n : ℕ) (X : C) :
    iteratedDualExactPairing (n : ℤ) X = HasRightDual.exact (X := iteratedRightDual n X) := (rfl)

@[simp] theorem iteratedDualExactPairing_negSucc_zero (X : C) :
    iteratedDualExactPairing (.negSucc 0) X = HasLeftDual.exact (Y := X) := (rfl)

@[simp] theorem iteratedDualExactPairing_negSucc_succ (n : ℕ) (X : C) :
    iteratedDualExactPairing (.negSucc (n + 1)) X =
      HasLeftDual.exact (Y := iteratedLeftDual (n + 1) X) := (rfl)

@[simp] theorem iteratedDualLeftExactPairing_zero (X : C) :
    iteratedDualLeftExactPairing 0 X = HasLeftDual.exact (Y := X) := (rfl)

@[simp] theorem iteratedDualLeftExactPairing_natCast_add_one (n : ℕ) (X : C) :
    iteratedDualLeftExactPairing ((n : ℤ) + 1) X =
      @exactPairingCongrLeft C _ _ _ (iteratedRightDual n X) _ HasRightDual.exact
        (eqToIso (by simp)) := (rfl)

@[simp] theorem iteratedDualLeftExactPairing_negSucc (n : ℕ) (X : C) :
    iteratedDualLeftExactPairing (.negSucc n) X =
      HasLeftDual.exact (Y := iteratedLeftDual (n + 1) X) := (rfl)

/-- Raising the level by one is the comparison between the chosen right dual of the iterated dual
at level `n` and the iterated dual at level `n + 1`, paired by `iteratedDualExactPairing`. -/
theorem iteratedDualRightDualIso_eq_rightDualIso :
    (n : ℤ) → (X : C) →
      iteratedDualRightDualIso n X = rightDualIso HasRightDual.exact (iteratedDualExactPairing n X)
  -- For `n ≥ 0` both pairings are the chosen right dual pairing; for `n < 0` the two sides agree
  -- by definition.
  | .ofNat _, _ => (rightDualIso_id _).symm
  | .negSucc 0, _ => rfl
  | .negSucc (_ + 1), _ => rfl

/-- Lowering the level by one is the comparison between the chosen left dual of the iterated dual
at level `n` and the iterated dual at level `n - 1`, paired by `iteratedDualLeftExactPairing`. -/
theorem iteratedDualLeftDualIso_eq_leftDualIso :
    (n : ℤ) → (X : C) →
      iteratedDualLeftDualIso n X = leftDualIso HasLeftDual.exact (iteratedDualLeftExactPairing n X)
  | .ofNat 0, _ => (leftDualIso_id _).symm
  | .ofNat (n + 1), X => by
    -- The transported pairing is stated up to the definitional unfolding of
    -- `iteratedDual (.ofNat (n + 1)) X` to `(iteratedRightDual n X)ᘁ`, which `rw` cannot match, so
    -- the comparison lemma is applied as a term. What remains holds by definition of
    -- `iteratedDualLeftDualIso`, since `(eqToIso h).symm` has components `eqToHom h.symm` and
    -- `eqToHom h`.
    refine Eq.trans ?_ (ExactPairing.leftDualIso_exactPairingCongrLeft _ _ _).symm
    ext
    rfl
  | .negSucc _, _ => (leftDualIso_id _).symm

/-- The iterated dual at integer level `n` of an isomorphism `e : X ≅ Y`: the `n`-fold iterated
right dual for `n ≥ 0` and the `-n`-fold iterated left dual for `n < 0`. -/
def iteratedDualMapIso : (n : ℤ) → {X Y : C} → (X ≅ Y) → (iteratedDual n X ≅ iteratedDual n Y)
  | .ofNat n, _, _, e => iteratedRightDualMapIso n e
  | .negSucc n, _, _, e => iteratedLeftDualMapIso (n + 1) e

@[simp] theorem iteratedDualMapIso_natCast (n : ℕ) {X Y : C} (e : X ≅ Y) :
    iteratedDualMapIso (n : ℤ) e = iteratedRightDualMapIso n e := (rfl)

@[simp] theorem iteratedDualMapIso_negSucc (n : ℕ) {X Y : C} (e : X ≅ Y) :
    iteratedDualMapIso (.negSucc n) e = iteratedLeftDualMapIso (n + 1) e := (rfl)

@[simp] theorem iteratedDualMapIso_zero {X Y : C} (e : X ≅ Y) : iteratedDualMapIso 0 e = e :=
  (rfl)

@[simp] theorem iteratedDualMapIso_refl (n : ℤ) (X : C) :
    iteratedDualMapIso n (Iso.refl X) = Iso.refl _ := by
  cases n with
  | ofNat n => exact iteratedRightDualMapIso_refl n X
  | negSucc n => exact iteratedLeftDualMapIso_refl (n + 1) X

@[simp] theorem iteratedDualMapIso_trans (n : ℤ) {X Y Z : C} (e : X ≅ Y) (e' : Y ≅ Z) :
    iteratedDualMapIso n (e ≪≫ e') = iteratedDualMapIso n e ≪≫ iteratedDualMapIso n e' := by
  cases n with
  | ofNat n => exact iteratedRightDualMapIso_trans n e e'
  | negSucc n => exact iteratedLeftDualMapIso_trans (n + 1) e e'

@[simp] theorem iteratedDualMapIso_symm (n : ℤ) {X Y : C} (e : X ≅ Y) :
    iteratedDualMapIso n e.symm = (iteratedDualMapIso n e).symm := by
  cases n with
  | ofNat n => exact iteratedRightDualMapIso_symm n e
  | negSucc n => exact iteratedLeftDualMapIso_symm (n + 1) e

/-- At level `n + 1` for a natural number `n`, the iterated dual isomorphism is the right adjoint
mate of the inverse of the `n`-fold iterated right dual isomorphism. -/
@[simp] theorem iteratedDualMapIso_natCast_add_one (n : ℕ) {X Y : C} (e : X ≅ Y) :
    iteratedDualMapIso ((n : ℤ) + 1) e = (iteratedRightDualMapIso n e).symm.rightAdjointMate :=
  (rfl)

/-- At level `0 - 1`, which reduces by definition to `.negSucc 0`, the iterated dual isomorphism is
the left adjoint mate of the inverse. -/
theorem iteratedDualMapIso_zero_sub_one {X Y : C} (e : X ≅ Y) :
    iteratedDualMapIso (0 - 1) e = e.symm.leftAdjointMate :=
  (rfl)

/-- At level `.negSucc n - 1`, which reduces by definition to `.negSucc (n + 1)`, the iterated
dual isomorphism is the left adjoint mate of the inverse of the `(n + 1)`-fold iterated left dual
isomorphism. -/
theorem iteratedDualMapIso_negSucc_sub_one (n : ℕ) {X Y : C} (e : X ≅ Y) :
    iteratedDualMapIso (.negSucc n - 1) e =
      (iteratedLeftDualMapIso (n + 1) e).symm.leftAdjointMate :=
  (rfl)

/-- Equal levels give the same iterated dual isomorphism, up to the identifications of the
iterated duals. -/
theorem iteratedDualMapIso_hom_congr {m n : ℤ} (h : m = n) {X Y : C} (e : X ≅ Y) :
    (iteratedDualMapIso m e).hom =
      eqToHom (by rw [h]) ≫ (iteratedDualMapIso n e).hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The iterated dual isomorphism at level `n + 1` is the mate of the inverse of the one at
level `n`, with respect to the pairings of consecutive levels. -/
theorem rightMate_iteratedDualMapIso_inv (n : ℤ) {X Y : C} (e : X ≅ Y) :
    ExactPairing.rightMate (iteratedDualExactPairing n Y) (iteratedDualExactPairing n X)
      (iteratedDualMapIso n e).inv = (iteratedDualMapIso (n + 1) e).hom := by
  match n with
  | (n : ℕ) =>
    rw [iteratedDualExactPairing_natCast, iteratedDualExactPairing_natCast,
      iteratedDualMapIso_natCast_add_one, Iso.rightAdjointMate_hom, Iso.symm_hom]
    exact (rightAdjointMate_eq_rightMate _).symm
  | .negSucc 0 =>
    rw [iteratedDualExactPairing_negSucc_zero, iteratedDualExactPairing_negSucc_zero,
      iteratedDualMapIso_negSucc, iteratedLeftDualMapIso_succ, Iso.leftAdjointMate_inv,
      Iso.symm_inv, leftAdjointMate_eq_leftMate]
    -- The level `.negSucc 0 + 1` reduces by definition to `0`, so the right-hand side is
    -- definitionally `(iteratedLeftDualMapIso 0 e).hom`, the argument of the left mate.
    exact ExactPairing.rightMate_leftMate _ _ _
  | .negSucc (n + 1) =>
    rw [iteratedDualExactPairing_negSucc_succ, iteratedDualExactPairing_negSucc_succ,
      iteratedDualMapIso_negSucc, iteratedLeftDualMapIso_succ, Iso.leftAdjointMate_inv,
      Iso.symm_inv, leftAdjointMate_eq_leftMate]
    -- The level `.negSucc (n + 1) + 1` reduces by definition to `.negSucc n`, so the right-hand
    -- side is definitionally `(iteratedLeftDualMapIso (n + 1) e).hom`, the argument of the left
    -- mate.
    exact ExactPairing.rightMate_leftMate _ _ _

/-- The iterated dual isomorphism at level `n - 1` is the left mate of the inverse of the one at
level `n`, with respect to the pairings of consecutive levels. -/
theorem leftMate_iteratedDualMapIso_inv (n : ℤ) {X Y : C} (e : X ≅ Y) :
    ExactPairing.leftMate (iteratedDualLeftExactPairing n Y) (iteratedDualLeftExactPairing n X)
      (iteratedDualMapIso n e).inv = (iteratedDualMapIso (n - 1) e).hom := by
  match n with
  | 0 =>
    rw [iteratedDualLeftExactPairing_zero, iteratedDualLeftExactPairing_zero,
      iteratedDualMapIso_zero, iteratedDualMapIso_zero_sub_one, Iso.leftAdjointMate_hom,
      Iso.symm_hom]
    -- The two sides differ only in their implicit objects: `iteratedDual (0 - 1) Y` is `ᘁY` by
    -- definition.
    exact (leftAdjointMate_eq_leftMate e.inv).symm
  | (n + 1 : ℕ) =>
    rw [Int.natCast_succ,
      iteratedDualMapIso_hom_congr (show (n : ℤ) + 1 - 1 = n by omega),
      iteratedDualLeftExactPairing_natCast_add_one, iteratedDualLeftExactPairing_natCast_add_one]
    refine (ExactPairing.leftMate_exactPairingCongrLeft _ _ _ _ _).trans ?_
    -- The cancellation of mates is stated with the objects `iteratedDual ((n : ℤ) + 1) _` of the
    -- goal rather than their definitional unfoldings `(iteratedRightDual n _)ᘁ`, so that `rw` can
    -- match it.
    have h : ExactPairing.leftMate (X := iteratedDual ((n : ℤ) + 1) Y)
        (Y := iteratedDual ((n : ℤ) + 1) X) HasRightDual.exact HasRightDual.exact
        (iteratedDualMapIso ((n : ℤ) + 1) e).inv = (iteratedRightDualMapIso n e).hom := by
      rw [iteratedDualMapIso_natCast_add_one, Iso.rightAdjointMate_inv, Iso.symm_inv,
        rightAdjointMate_eq_rightMate]
      exact ExactPairing.leftMate_rightMate HasRightDual.exact HasRightDual.exact _
    rw [h]
    simp
  | .negSucc n =>
    rw [iteratedDualLeftExactPairing_negSucc, iteratedDualLeftExactPairing_negSucc,
      iteratedDualMapIso_negSucc, iteratedDualMapIso_negSucc_sub_one, Iso.leftAdjointMate_hom,
      Iso.symm_hom]
    -- As in the case `0`, the two sides differ only in their implicit objects, which agree by
    -- definition of `iteratedDual` at `.negSucc n - 1`.
    exact (leftAdjointMate_eq_leftMate _).symm

/-- Raising the level by one is natural: on the chosen right dual of the iterated dual at level
`n`, an isomorphism acts by the right adjoint mate of the inverse of its iterated dual at level
`n`. -/
@[reassoc]
theorem iteratedDualRightDualIso_hom_naturality (n : ℤ) {X Y : C} (e : X ≅ Y) :
    (iteratedDualRightDualIso n X).hom ≫ (iteratedDualMapIso (n + 1) e).hom =
      (iteratedDualMapIso n e).invᘁ ≫ (iteratedDualRightDualIso n Y).hom := by
  rw [iteratedDualRightDualIso_eq_rightDualIso, iteratedDualRightDualIso_eq_rightDualIso,
    ← rightMate_iteratedDualMapIso_inv, rightAdjointMate_eq_rightMate]
  exact ExactPairing.rightDualIso_hom_comp_rightMate _ _ _ _ _

/-- Lowering the level by one is natural: on the chosen left dual of the iterated dual at level
`n`, an isomorphism acts by the left adjoint mate of the inverse of its iterated dual at level
`n`. -/
@[reassoc]
theorem iteratedDualLeftDualIso_hom_naturality (n : ℤ) {X Y : C} (e : X ≅ Y) :
    (iteratedDualLeftDualIso n X).hom ≫ (iteratedDualMapIso (n - 1) e).hom =
      (ᘁ(iteratedDualMapIso n e).inv) ≫ (iteratedDualLeftDualIso n Y).hom := by
  rw [iteratedDualLeftDualIso_eq_leftDualIso, iteratedDualLeftDualIso_eq_leftDualIso,
    ← leftMate_iteratedDualMapIso_inv, leftAdjointMate_eq_leftMate]
  exact ExactPairing.leftDualIso_hom_comp_leftMate _ _ _ _ _

open ExactPairing in
/-- The mate into the pairing of the iterated duals at levels `m` and `m + 1` only depends on the
level `m` up to transport. -/
theorem rightMate_iteratedDualExactPairing_congr {X X' : C} (p : ExactPairing X X') {m m' : ℤ}
    (h : m = m') (Y : C) (φ : X ⟶ iteratedDual m Y) :
    rightMate p (iteratedDualExactPairing m Y) φ =
      eqToHom (congrArg (fun k ↦ iteratedDual (k + 1) Y) h) ≫
        rightMate p (iteratedDualExactPairing m' Y)
          (φ ≫ eqToHom (congrArg (fun k ↦ iteratedDual k Y) h)) := by
  subst h
  simp

open ExactPairing in
/-- The pairing `iteratedDualLeftExactPairing n X`, indexed by its right member, and the pairing
`iteratedDualExactPairing (n - 1) X`, indexed by its left member, pair the same iterated duals:
the mate of the identity between them is a transport. -/
theorem rightMate_iteratedDualLeftExactPairing_id (n : ℤ) (X : C) :
    rightMate (iteratedDualLeftExactPairing n X) (iteratedDualExactPairing (n - 1) X)
      (𝟙 _) = eqToHom (congrArg (fun k ↦ iteratedDual k X) (Int.sub_add_cancel n 1)) := by
  -- The cases are those of the definitions of the two pairings. In each, the pairing at level
  -- `n - 1` is first moved to the level spelled as in the definition; the unfolded pairings pair
  -- `iteratedDual` objects that agree with the chosen duals only up to unfolding `iteratedDual`,
  -- so the mate lemmas are rewritten with `erw`.
  match n with
  | .ofNat 0 =>
    have h0 : (Int.ofNat 0 : ℤ) - 1 = Int.negSucc 0 := by rw [Int.ofNat_eq_natCast]; omega
    have h0' : Int.ofNat 0 = 0 := by omega
    rw [h0', iteratedDualLeftExactPairing_zero]
    erw [rightMate_iteratedDualExactPairing_congr _ h0]
    rw [iteratedDualExactPairing_negSucc_zero, Category.id_comp]
    erw [eqToHom_refl, rightMate_id, Category.comp_id]
  | .ofNat (k + 1) =>
    have hk : Int.ofNat (k + 1) = (k : ℤ) + 1 := by rw [Int.ofNat_eq_natCast]; omega
    rw [hk, iteratedDualLeftExactPairing_natCast_add_one]
    erw [rightMate_iteratedDualExactPairing_congr _ (show (k : ℤ) + 1 - 1 = k by omega)]
    rw [iteratedDualExactPairing_natCast]
    erw [rightMate_exactPairingCongrLeft_left]
    simp
  | .negSucc j =>
    have hj : Int.negSucc j - 1 = Int.negSucc (j + 1) := by omega
    rw [iteratedDualLeftExactPairing_negSucc]
    erw [rightMate_iteratedDualExactPairing_congr _ hj]
    rw [iteratedDualExactPairing_negSucc_succ, Category.id_comp]
    erw [eqToHom_refl, rightMate_id, Category.comp_id]

end TauCeti
