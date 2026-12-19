/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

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
`TauCeti.iteratedDualLeftDualIso_eq_leftDualIso`).

A natural double-dual comparison induces a natural fourth-dual comparison by composing it
with the mate of its inverse at the right dual. The resulting comparison commutes with
right duality and with taking the double right dual, without a monoidality hypothesis.
The concrete double-dual preimage formula identifies the fully faithful functor's preimage
with its iterated right-adjoint mate, so trace arguments can reuse the same identification.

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

end TauCeti

/-! A natural double-dual comparison induces a natural fourth-dual comparison by composing
with inverse right-adjoint mates. Only right rigidity is required; monoidality is not asserted. -/

namespace TauCeti

/-- Taking two right-adjoint mates of a full double-dual preimage recovers the original map. -/
theorem doubleRightDualFunctor_map_preimage
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    {X Y : C} (f : (Xᘁ : C)ᘁ ⟶ (Yᘁ : C)ᘁ) :
    ((doubleRightDualFunctor C).preimage (X := X) (Y := Y) f)ᘁᘁ = f := by
  have h := (doubleRightDualFunctor C).map_preimage (X := X) (Y := Y) f
  rw [doubleRightDualFunctor_map] at h
  -- The full functor's object aliases reduce to the two iterated right duals in f.
  exact h

/-- A natural double-dual comparison induces a natural fourth-dual comparison by taking
inverse right-adjoint mates at right duals. No monoidality hypothesis is used. -/
noncomputable def fourthDualNatIsoOfDoubleDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) :
    𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C :=
  NatIso.ofComponents
    (fun X ↦ (a.app X : X ≅ (Xᘁ : C)ᘁ) ≪≫
      Iso.rightAdjointMate (X := (((Xᘁ : C)ᘁ : C)ᘁ)) (Y := (Xᘁ : C))
        (a.app (Xᘁ : C)).symm)
    (fun {X Y} (f : X ⟶ Y) ↦ by
      -- `rw` and `simp` cannot identify the opaque dual-functor objects with iterated
      -- right duals at implicit transparency; `erw` unfolds these object aliases.
      erw [Iso.trans_hom, Iso.trans_hom, Iso.rightAdjointMate_hom,
        Iso.rightAdjointMate_hom, Iso.symm_hom, Iso.symm_hom]
      let ax : X ⟶ (Xᘁ : C)ᘁ := a.hom.app X
      let ay : Y ⟶ (Yᘁ : C)ᘁ := a.hom.app Y
      let ux : (((Xᘁ : C)ᘁ : C)ᘁ) ⟶ (Xᘁ : C) := a.inv.app (Xᘁ : C)
      let uy : (((Yᘁ : C)ᘁ : C)ᘁ) ⟶ (Yᘁ : C) := a.inv.app (Yᘁ : C)
      have h0 : fᘁᘁᘁ ≫ ux = uy ≫ fᘁ := a.inv.naturality (rightAdjointMate f)
      have h := congrArg
        (fun g : (((Yᘁ : C)ᘁ : C)ᘁ) ⟶ (Xᘁ : C) ↦ rightAdjointMate g) h0
      simp only [comp_rightAdjointMate] at h
      have ha : f ≫ ay = ax ≫ fᘁᘁ := a.hom.naturality f
      -- The dual functor objects and iterated right duals agree by unfolding; the typed
      -- local components make that identification explicit before using naturality.
      change f ≫ ay ≫ uyᘁ = (ax ≫ uxᘁ) ≫ fᘁᘁᘁᘁ
      rw [← Category.assoc, ha, Category.assoc, ← h, ← Category.assoc])

/-- The fourth-dual construction has the prescribed component isomorphisms. -/
theorem fourthDualNatIsoOfDoubleDual_app
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).app X =
      (a.app X : X ≅ (Xᘁ : C)ᘁ) ≪≫
        Iso.rightAdjointMate (X := (((Xᘁ : C)ᘁ : C)ᘁ)) (Y := (Xᘁ : C))
        (a.app (Xᘁ : C)).symm := by
  -- NatIso.ofComponents returns the displayed component isomorphism by definition.
  rfl

/-- The forward component is the double-dual component followed by the inverse dual mate. -/
@[simp] theorem fourthDualNatIsoOfDoubleDual_hom_app
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).hom.app X =
      a.hom.app X ≫ (a.inv.app (Xᘁ : C))ᘁ := by
  rw [← Iso.app_hom, fourthDualNatIsoOfDoubleDual_app]
  -- The mate's object arguments use dual-functor aliases, so implicit rewriting fails.
  erw [Iso.trans_hom, Iso.rightAdjointMate_hom, Iso.symm_hom]
  -- The residual equality only unfolds the double-dual functor component carriers.
  rfl

/-- The inverse component reverses the two comparisons. -/
@[simp] theorem fourthDualNatIsoOfDoubleDual_inv_app
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).inv.app X =
      (a.hom.app (Xᘁ : C))ᘁ ≫ a.inv.app X := by
  rw [← Iso.app_inv, fourthDualNatIsoOfDoubleDual_app]
  -- As in the forward component, explicitly unfold the dual-functor object aliases.
  erw [Iso.trans_inv, Iso.rightAdjointMate_inv, Iso.symm_inv]
  -- The residual equality only unfolds the same component carriers in the inverse direction.
  rfl

/-- Naturality of a double-dual comparison makes its component at the double dual
agree with the double right-adjoint mate of its original component. -/
theorem doubleRightDualComparison_hom_app_doubleRightDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    a.hom.app ((Xᘁ : C)ᘁ) = (a.hom.app X)ᘁᘁ := by
  let x : X ⟶ (Xᘁ : C)ᘁ := a.hom.app X
  have hx : IsIso x := by
    -- Unfold x to recover the isomorphism instance of the natural component.
    change IsIso (a.hom.app X)
    infer_instance
  have h := a.hom.naturality x
  -- Identify the double-dual functor objects before cancelling the comparison.
  change x ≫ a.hom.app ((Xᘁ : C)ᘁ) = x ≫ xᘁᘁ at h
  exact (cancel_epi x).1 h

/-- The inverse comparison is compatible with taking the double right-adjoint mate. -/
theorem doubleRightDualComparison_inv_app_doubleRightDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    a.inv.app ((Xᘁ : C)ᘁ) = (a.inv.app X)ᘁᘁ := by
  let x : X ⟶ (Xᘁ : C)ᘁ := a.hom.app X
  let z : (Xᘁ : C)ᘁ ⟶ X := a.inv.app X
  have hzx : z ≫ x = 𝟙 ((Xᘁ : C)ᘁ) := a.inv_hom_id_app X
  apply (cancel_mono (a.hom.app ((Xᘁ : C)ᘁ))).1
  rw [Iso.inv_hom_id_app, doubleRightDualComparison_hom_app_doubleRightDual]
  -- Unfold the functor-object aliases after rewriting its component.
  change 𝟙 _ = rightAdjointMate (rightAdjointMate z) ≫
    rightAdjointMate (rightAdjointMate x)
  rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, hzx,
    rightAdjointMate_id, rightAdjointMate_id]

/-- The induced fourth-dual comparison at a right dual is the mate of its inverse.
No monoidality or trace normalization is needed for this duality compatibility. -/
theorem fourthDualNatIsoOfDoubleDual_hom_app_rightDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).hom.app (Xᘁ : C) =
      ((fourthDualNatIsoOfDoubleDual a).inv.app X)ᘁ := by
  let y : (Xᘁ : C) ⟶ (((Xᘁ : C)ᘁ : C)ᘁ) := a.hom.app (Xᘁ : C)
  let z : (Xᘁ : C)ᘁ ⟶ X := a.inv.app X
  have hy : a.hom.app ((((Xᘁ : C)ᘁ : C)ᘁ)) = yᘁᘁ :=
    doubleRightDualComparison_hom_app_doubleRightDual a (Xᘁ : C)
  let w : (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ ⟶ (Xᘁ : C)ᘁ :=
    a.inv.app ((Xᘁ : C)ᘁ)
  have hz : w = zᘁᘁ :=
    doubleRightDualComparison_inv_app_doubleRightDual a X
  have hn := a.hom.naturality (rightAdjointMate z)
  -- Naturality at the typed map z has these concrete triple-dual endpoints.
  change rightAdjointMate z ≫ a.hom.app ((((Xᘁ : C)ᘁ : C)ᘁ)) =
    y ≫ rightAdjointMate (rightAdjointMate (rightAdjointMate z)) at hn
  rw [hy] at hn
  rw [fourthDualNatIsoOfDoubleDual_hom_app, fourthDualNatIsoOfDoubleDual_inv_app]
  -- The components use composite-functor objects rather than concrete iterated duals.
  change y ≫ wᘁ = (yᘁ ≫ z)ᘁ
  rw [comp_rightAdjointMate, hz]
  exact hn.symm

/-- The induced fourth-dual comparison commutes with taking the double right dual. -/
theorem fourthDualNatIsoOfDoubleDual_hom_app_doubleRightDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).hom.app ((Xᘁ : C)ᘁ) =
      ((fourthDualNatIsoOfDoubleDual a).hom.app X)ᘁᘁ := by
  let x : X ⟶ (Xᘁ : C)ᘁ := a.hom.app X
  let y : (((Xᘁ : C)ᘁ : C)ᘁ) ⟶ (Xᘁ : C) := a.inv.app (Xᘁ : C)
  have hx : a.hom.app ((Xᘁ : C)ᘁ) = xᘁᘁ :=
    doubleRightDualComparison_hom_app_doubleRightDual a X
  have hy : a.inv.app ((((Xᘁ : C)ᘁ : C)ᘁ)) = yᘁᘁ :=
    doubleRightDualComparison_inv_app_doubleRightDual a (Xᘁ : C)
  rw [fourthDualNatIsoOfDoubleDual_hom_app, fourthDualNatIsoOfDoubleDual_hom_app]
  -- Identify the iterated functor objects before rewriting the components.
  change a.hom.app ((Xᘁ : C)ᘁ) ≫ (a.inv.app ((((Xᘁ : C)ᘁ : C)ᘁ)))ᘁ = (x ≫ yᘁ)ᘁᘁ
  rw [hx, hy]
  simp only [comp_rightAdjointMate]
  -- Expand the typed local maps x and y after distributing the right-adjoint mates.
  rfl

end TauCeti
