/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rescale
public import TauCeti.CategoryTheory.Monoidal.Rigid.Retract
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.CategoryTheory.Monoidal.Category

/-!
# Standard solutions of the conjugate equations in dagger categories

For an exact pairing of objects `X` and `Y`, the two conjugate cups are its coevaluation
and the dagger of its evaluation. The pairing is standard if closing any endomorphism
of `X` with these two cups gives the same endomorphism of the tensor unit.

When `X` has scalar endomorphisms, it suffices to compare the two closures of its identity.

Moving an arrow `f : X ⟶ Z` around the closures of standard solutions for `X` and `Z` replaces it by
another arrow `t : X ⟶ Z`, the same for both directions of travel
(`CategoryTheory.ExactPairing.IsStandard.exists_forall_coevaluation_comp_whiskerRight_eq`).

In a dagger monoidal category, the daggers of the coevaluation and evaluation of an exact pairing
of `X` with `Y` are the evaluation and coevaluation of an exact pairing of `Y` with `X`
(`CategoryTheory.ExactPairing.dagger`).

Standard pairings are compatible with these operations, with no condition on the endomorphisms of
the unit:

* a pairing is standard exactly when its dagger is
  (`CategoryTheory.ExactPairing.isStandard_dagger_iff`);
* the tensor product of two standard pairings is standard
  (`CategoryTheory.ExactPairing.IsStandard.tensor`);
* the compression of a standard pairing of `X` with `Y` along isometries into `X` and `Y` whose
  range projections are mates of each other is standard
  (`CategoryTheory.ExactPairing.IsStandard.ofRetract`).

Let `P` and `Q` be standard pairings of `X` with `Y` and of `Z` with `W`, and suppose that arrows
from the unit to `X ⊗ W` are equal as soon as their mutual pairings are. Then the mate of
`f : X ⟶ Z` commutes with the dagger exactly when the closure of `f ≫ dagger f` with `P` equals
that of `dagger f ≫ f` with `Q` (`CategoryTheory.ExactPairing.IsStandard.dagger_rightMate_eq_iff`).

Standardness is invariant under unitary transport: if the
comparison `rightDualIso P Q` between the right duals of two exact pairings `P` and `Q` of `X`
is unitary and `P` is standard, then so is `Q`.

Mates and tensor products are compatible with the dagger of exact pairings: the mate of `(hᘁ)†`
with respect to the dagger pairings is `h†`
(`CategoryTheory.ExactPairing.rightMate_dagger_rightMate`), and the dagger of a tensor product
pairing is the reversed tensor product of the daggers
(`CategoryTheory.ExactPairing.dagger_tensor`).

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, §2.2.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] {X Y : C}

/-- Standardness of a solution of the conjugate equations, expressed by equality of its
two induced forms on endomorphisms of the left object. -/
def IsStandard (_P : ExactPairing X Y) : Prop :=
  ∀ f : X ⟶ X, η_ X Y ≫ f ▷ Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ Y ◁ f ≫ ε_ X Y

/-- The endomorphism test for standardness, with both traces valued in the endomorphisms
of the unit. -/
theorem isStandard_iff (P : ExactPairing X Y) :
    P.IsStandard ↔ ∀ f : X ⟶ X,
      η_ X Y ≫ f ▷ Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ Y ◁ f ≫ ε_ X Y := Iff.rfl

/-- The two closed loops of a standard solution agree. -/
theorem IsStandard.coevaluation_comp_dagger {P : ExactPairing X Y} (h : P.IsStandard) :
    η_ X Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ ε_ X Y := by
  simpa using h (𝟙 X)

/-- Standardness, stated for endomorphisms of the right object: closing an endomorphism of `Y`
with the two cups of a standard pairing of `X` with `Y` gives the same endomorphism of the unit. -/
theorem IsStandard.whiskerRight_eq_whiskerLeft {P : ExactPairing X Y} (hP : P.IsStandard)
    (g : Y ⟶ Y) :
    dagger (ε_ X Y) ≫ g ▷ X ≫ ε_ X Y = η_ X Y ≫ X ◁ g ≫ dagger (η_ X Y) := by
  -- Both closures of `g` are closures of its left mate `X ⟶ X`.
  rw [← leftMate_comp_evaluation P P g, ← hP, coevaluation_comp_leftMate_assoc P P g]

section DaggerPairing

variable [DaggerMonoidalCategory C]

/-- The dagger of an exact pairing of `X` with `Y` is the exact pairing of `Y` with `X` whose
coevaluation is the dagger of the evaluation and whose evaluation is the dagger of the
coevaluation; its zigzag identities are the daggers of those of the original pairing. For a
solution `(R, S)` of the conjugate equations for `X` it is the solution `(S, R)` for the
conjugate object.

Not an instance: it would compete with any given pairing of `Y` with `X`. -/
@[instance_reducible]
protected def dagger (P : ExactPairing X Y) : ExactPairing Y X where
  coevaluation' := dagger (ε_ X Y)
  evaluation' := dagger (η_ X Y)
  coevaluation_evaluation' := by
    simpa only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_hom,
      dagger_leftUnitor_hom, dagger_rightUnitor_inv, Category.assoc] using
      congrArg dagger (ExactPairing.evaluation_coevaluation X Y)
  evaluation_coevaluation' := by
    simpa only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_inv,
      dagger_leftUnitor_inv, dagger_rightUnitor_hom, Category.assoc] using
      congrArg dagger (ExactPairing.coevaluation_evaluation X Y)

/-- The coevaluation of the dagger pairing is the dagger of the evaluation. -/
@[simp] theorem dagger_coevaluation (P : ExactPairing X Y) :
    @coevaluation C _ _ Y X P.dagger = dagger (ε_ X Y) := (rfl)

/-- The evaluation of the dagger pairing is the dagger of the coevaluation. -/
@[simp] theorem dagger_evaluation (P : ExactPairing X Y) :
    @evaluation C _ _ Y X P.dagger = dagger (η_ X Y) := (rfl)

/-- The dagger of a standard pairing is standard; no traciality of the closures is assumed. -/
protected theorem IsStandard.dagger {P : ExactPairing X Y} (hP : P.IsStandard) :
    P.dagger.IsStandard := by
  intro g
  -- An endomorphism of `Y` and its mate on `X` have the same closures on each side.
  simpa using hP.whiskerRight_eq_whiskerLeft g

/-- An exact pairing is standard exactly when its dagger is. -/
@[simp] theorem isStandard_dagger_iff (P : ExactPairing X Y) :
    P.dagger.IsStandard ↔ P.IsStandard :=
  ⟨fun h f ↦ by simpa using h.dagger f, IsStandard.dagger⟩

end DaggerPairing

section Tensor

variable [DaggerMonoidalCategory C] {X₁ X₂ Y₁ Y₂ : C}

/-- The tensor product of two standard pairings is standard. No condition on the endomorphisms of
the unit is needed. -/
theorem IsStandard.tensor {P : ExactPairing X₁ Y₁} {Q : ExactPairing X₂ Y₂}
    (hP : P.IsStandard) (hQ : Q.IsStandard) :
    (ExactPairing.tensor : ExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)).IsStandard := by
  intro f
  rw [tensor_coevaluation_eq_comp, tensor_evaluation_eq_comp]
  simp only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_hom,
    dagger_associator_inv, dagger_leftUnitor_hom, dagger_rightUnitor_inv, Category.assoc]
  -- Close `f` one factor at a time. Standardness of `P` moves the closure of `X₁` from the right to
  -- the left, where it commutes with the closure of `X₂` on the right; standardness of `Q` then
  -- moves the latter to the left.
  calc
    _ = η_ X₁ Y₁ ≫ ((ρ_ X₁).inv ≫ X₁ ◁ η_ X₂ Y₂ ≫ (α_ X₁ X₂ Y₂).inv ≫ f ▷ Y₂ ≫
          (α_ X₁ X₂ Y₂).hom ≫ X₁ ◁ dagger (η_ X₂ Y₂) ≫ (ρ_ X₁).hom) ▷ Y₁ ≫
          dagger (η_ X₁ Y₁) := by monoidal
    _ = dagger (ε_ X₂ Y₂) ≫ Y₂ ◁ ((λ_ X₂).inv ≫ dagger (ε_ X₁ Y₁) ▷ X₂ ≫ (α_ Y₁ X₁ X₂).hom ≫
          Y₁ ◁ f ≫ (α_ Y₁ X₁ X₂).inv ≫ ε_ X₁ Y₁ ▷ X₂ ≫ (λ_ X₂).hom) ≫ ε_ X₂ Y₂ := by
      rw [hP, MonoidalCategory.partialClosure_comm, hQ]
    _ = _ := by monoidal

end Tensor

section Retract

variable [DaggerMonoidalCategory C] {Z W : C}

/-- The compression of a standard pairing of `X` with `Y` to subobjects `Z` of `X` and `W` of `Y`,
embedded by isometries whose range projections are mates of each other, is standard. -/
theorem IsStandard.ofRetract {P : ExactPairing X Y} (hP : P.IsStandard) (h : Retract Z X)
    (k : Retract W Y) (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) (hi : dagger h.i = h.r)
    (hj : dagger k.i = k.r) : (P.ofRetract h k hk).IsStandard := by
  have hi' : dagger h.r = h.i := by rw [← hi, dagger_dagger]
  have hj' : dagger k.r = k.i := by rw [← hj, dagger_dagger]
  intro f
  rw [ofRetract_coevaluation, ofRetract_evaluation]
  simp only [dagger_comp, dagger_tensorHom, hi, hi', hj, hj', Category.assoc]
  calc
    _ = (η_ X Y ≫ X ◁ (k.r ≫ k.i)) ≫ (h.r ≫ f ≫ h.i) ▷ Y ≫ dagger (η_ X Y) := by
      simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
        Category.assoc, whisker_exchange_assoc]
    _ = η_ X Y ≫ (h.r ≫ f ≫ h.i) ▷ Y ≫ dagger (η_ X Y) := by
      rw [← hk, coevaluation_comp_rightMate P P]
      simp only [Category.assoc, ← comp_whiskerRight_assoc, h.retract_assoc]
    _ = dagger (ε_ X Y) ≫ Y ◁ (h.r ≫ f ≫ h.i) ≫ (k.r ≫ k.i) ▷ X ≫ ε_ X Y := by
      rw [hP, ← hk, rightMate_comp_evaluation P P]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h.retract_assoc]
    _ = _ := by
      simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
        Category.assoc, whisker_exchange_assoc]

end Retract

section Mate

variable [DaggerMonoidalCategory C] {Z W : C}

/-- With respect to standard pairings `P` and `Q`, taking the mate of `f : X ⟶ Z` commutes with the
dagger exactly when the closure of `f ≫ dagger f` with `P` equals that of `dagger f ≫ f` with `Q`.
The hypothesis `hsep` says that arrows `c d : 𝟙_ C ⟶ X ⊗ W` are equal when their mutual pairings
are. It holds in an additive dagger category in which `c ≫ dagger c = 0` forces `c = 0`. -/
theorem IsStandard.dagger_rightMate_eq_iff {P : ExactPairing X Y} {Q : ExactPairing Z W}
    (hP : P.IsStandard) (hQ : Q.IsStandard)
    (hsep : ∀ c d : 𝟙_ C ⟶ X ⊗ W,
      c ≫ dagger c = c ≫ dagger d → d ≫ dagger c = d ≫ dagger d → c = d) (f : X ⟶ Z) :
    dagger (rightMate P Q f) = rightMate Q P (dagger f) ↔
      η_ X Y ≫ (f ≫ dagger f) ▷ Y ≫ dagger (η_ X Y) =
        η_ Z W ≫ (dagger f ≫ f) ▷ W ≫ dagger (η_ Z W) := by
  have hm := coevaluation_comp_rightMate P Q f
  have hn := coevaluation_comp_rightMate Q P (dagger f)
  have hmε := rightMate_comp_evaluation P Q f
  have hm' := congrArg dagger hm
  have hn' := congrArg dagger hn
  have hmε' := congrArg dagger hmε
  simp only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_dagger] at hm' hn' hmε'
  generalize rightMate P Q f = m at *
  generalize rightMate Q P (dagger f) = n at *
  -- The pairings of the two cups `η ≫ X ◁ m†` and `η ≫ X ◁ n` are closures with `P` or `Q`.
  have nn : η_ X Y ≫ X ◁ n ≫ X ◁ dagger n ≫ dagger (η_ X Y) =
      η_ Z W ≫ (dagger f ≫ f) ▷ W ≫ dagger (η_ Z W) := by
    rw [hn', reassoc_of% hn, comp_whiskerRight, Category.assoc]
  have nm : η_ X Y ≫ X ◁ n ≫ X ◁ m ≫ dagger (η_ X Y) =
      η_ X Y ≫ (f ≫ dagger f) ▷ Y ≫ dagger (η_ X Y) := by
    rw [reassoc_of% hn, ← whisker_exchange_assoc, reassoc_of% hm, comp_whiskerRight,
      Category.assoc]
  refine ⟨fun h ↦ by rw [← nm, ← nn, ← h, dagger_dagger], fun h ↦ ?_⟩
  have mn : η_ X Y ≫ X ◁ dagger m ≫ X ◁ dagger n ≫ dagger (η_ X Y) =
      η_ X Y ≫ (f ≫ dagger f) ▷ Y ≫ dagger (η_ X Y) := by
    simpa only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_dagger,
      Category.assoc] using congrArg dagger nm
  have mm : η_ X Y ≫ X ◁ dagger m ≫ X ◁ m ≫ dagger (η_ X Y) =
      η_ Z W ≫ (dagger f ≫ f) ▷ W ≫ dagger (η_ Z W) := by
    calc
      _ = dagger (ε_ X Y) ≫ (dagger m ≫ m) ▷ X ≫ ε_ X Y := by
        rw [hP.whiskerRight_eq_whiskerLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = dagger (ε_ Z W) ≫ W ◁ (dagger f ≫ f) ≫ ε_ Z W := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, hmε,
          reassoc_of% hmε']
      _ = _ := (hQ _).symm
  refine rightDualHom_ext (X := X) (hsep _ _ ?_ ?_) <;>
    simp only [dagger_comp, dagger_whiskerLeft, dagger_dagger, Category.assoc, mm, mn, nm, nn, h]

end Mate

section Transport

variable [DaggerMonoidalCategory C] {Y' : C}

/-- Closing `f` with the coevaluation of `Q` is closing it with the coevaluation of `P`, weighted by
`T ≫ dagger T` for the comparison `T = rightDualIso P Q` of right duals. -/
theorem coevaluation_comp_whiskerRight_comp_dagger_eq_rightDualIso (P : ExactPairing X Y)
    (Q : ExactPairing X Y') (f : X ⟶ X) :
    η_ X Y' ≫ f ▷ Y' ≫ dagger (η_ X Y') = η_ X Y ≫ f ▷ Y ≫
      X ◁ ((rightDualIso P Q).hom ≫ dagger (rightDualIso P Q).hom) ≫ dagger (η_ X Y) := by
  rw [← coevaluation_comp_whiskerLeft_rightDualIso_hom P Q]
  simp only [dagger_comp, dagger_whiskerLeft, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]

/-- Closing `f` with the evaluation of `Q` is closing it with the evaluation of `P`, weighted by
`dagger T⁻¹ ≫ T⁻¹` for the comparison `T = rightDualIso P Q` of right duals. -/
theorem dagger_evaluation_comp_whiskerLeft_comp_evaluation_eq_rightDualIso (P : ExactPairing X Y)
    (Q : ExactPairing X Y') (f : X ⟶ X) :
    dagger (ε_ X Y') ≫ Y' ◁ f ≫ ε_ X Y' = dagger (ε_ X Y) ≫ Y ◁ f ≫
      (dagger (rightDualIso P Q).inv ≫ (rightDualIso P Q).inv) ▷ X ≫ ε_ X Y := by
  rw [← rightDualIso_inv_whiskerRight_evaluation P Q]
  simp only [dagger_comp, dagger_whiskerRight, Category.assoc, comp_whiskerRight,
    whisker_exchange_assoc]

/-- Let `P` and `Q` be standard solutions for `X` and `Z`. Moving an arrow `f : X ⟶ Z` around the
closures formed with the coevaluations of `P` and `Q` turns it into some arrow `t : X ⟶ Z` on the
other side. Moving `f` around the closures formed with the evaluations, in the opposite direction,
gives the same `t`. -/
theorem IsStandard.exists_forall_coevaluation_comp_whiskerRight_eq {Z W : C}
    {P : ExactPairing X Y} {Q : ExactPairing Z W} (hP : P.IsStandard) (hQ : Q.IsStandard)
    (f : X ⟶ Z) : ∃ t : X ⟶ Z,
      (∀ g : Z ⟶ X, η_ X Y ≫ (f ≫ g) ▷ Y ≫ dagger (η_ X Y) =
        η_ Z W ≫ (g ≫ t) ▷ W ≫ dagger (η_ Z W)) ∧
      ∀ g : Z ⟶ X, η_ Z W ≫ (g ≫ f) ▷ W ≫ dagger (η_ Z W) =
        η_ X Y ≫ (t ≫ g) ▷ Y ≫ dagger (η_ X Y) := by
  -- `m` is the mate of `f`, and `t` is the mate of `m` for the dagger pairings.
  let m : W ⟶ Y := rightMate P Q f
  let t : X ⟶ Z := rightMate Q.dagger P.dagger m
  have hη : X ◁ m ≫ dagger (η_ X Y) = t ▷ W ≫ dagger (η_ Z W) :=
    (rightMate_comp_evaluation Q.dagger P.dagger m).symm
  have hε : dagger (ε_ Z W) ≫ m ▷ Z = dagger (ε_ X Y) ≫ Y ◁ t :=
    (coevaluation_comp_rightMate Q.dagger P.dagger m).symm
  refine ⟨t, fun g ↦ ?_, fun g ↦ ?_⟩
  · simp only [comp_whiskerRight, Category.assoc]
    rw [← coevaluation_comp_rightMate_assoc P Q f, whisker_exchange_assoc, hη]
  · rw [P.isStandard_iff.1 hP, Q.isStandard_iff.1 hQ]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← rightMate_comp_evaluation P Q f, whisker_exchange_assoc, reassoc_of% hε]

/-- Standardness transports along a unitary comparison of right duals: if `P` is standard and
the canonical isomorphism `rightDualIso P Q` from the right dual of `P` to that of `Q` is
unitary, then `Q` is standard. -/
theorem IsStandard.of_isUnitary_rightDualIso_hom {P : ExactPairing X Y} (hP : P.IsStandard)
    (Q : ExactPairing X Y') (hT : IsUnitary (rightDualIso P Q).hom) : Q.IsStandard := by
  intro f
  rw [coevaluation_comp_whiskerRight_comp_dagger_eq_rightDualIso P Q,
    dagger_evaluation_comp_whiskerLeft_comp_evaluation_eq_rightDualIso P Q]
  simpa [← (rightDualIso P Q).dagger_hom_eq_inv_of_isUnitary hT, hT.hom_dagger_id] using hP f

end Transport

section DaggerMate

variable [DaggerMonoidalCategory C]

/-- With respect to the dagger pairings, the mate of the dagger of the mate of `h` is the dagger
of `h`. -/
@[simp]
theorem rightMate_dagger_rightMate {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (h : Y ⟶ X) :
    rightMate pY.dagger pX.dagger (dagger (rightMate pY pX h)) = dagger h := by
  refine @rightHom_ext C _ _ Y' Y X pY.dagger _ _ ?_
  rw [rightMate_comp_evaluation, dagger_evaluation, dagger_evaluation, ← dagger_whiskerLeft,
    ← TauCeti.dagger_comp, coevaluation_comp_rightMate, TauCeti.dagger_comp, dagger_whiskerRight]

/-- If the comparison between two right duals of `X` is unitary, then its mate with respect to the
dagger pairings is the identity. -/
theorem rightMate_rightDualIso_hom_eq_id_of_isUnitary {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) (h : IsUnitary (rightDualIso p₁ p₂).hom) :
    rightMate p₁.dagger p₂.dagger (rightDualIso p₁ p₂).hom = 𝟙 X := by
  have h' : (rightDualIso p₁ p₂).hom = dagger (rightMate p₁ p₂ (𝟙 X)) := by
    rw [← rightDualIso_inv, ← (rightDualIso p₁ p₂).dagger_hom_eq_inv_of_isUnitary h,
      dagger_dagger]
  rw [h', rightMate_dagger_rightMate, dagger_id]

/-- The dagger of the self-pairing of the unit is the self-pairing of the unit. -/
@[simp]
theorem dagger_exactPairingUnit :
    (exactPairingUnit : ExactPairing (𝟙_ C) (𝟙_ C)).dagger = exactPairingUnit := by
  refine ext_of_evaluation_eq _ _ ?_
  rw [dagger_evaluation, TauCeti.ExactPairing.unit_coevaluation,
    TauCeti.ExactPairing.unit_evaluation, dagger_rightUnitor_inv]

/-- The dagger of a tensor product pairing is the tensor product, in the reverse order, of the
dagger pairings. -/
@[simp]
theorem dagger_tensor {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y') :
    (tensor : ExactPairing (X ⊗ Y) (Y' ⊗ X')).dagger =
      @tensor C _ _ Y' X' Y X pY.dagger pX.dagger := by
  refine ext_of_evaluation_eq _ _ ?_
  rw [dagger_evaluation, tensor_coevaluation_eq_comp,
    @tensor_evaluation_eq_comp C _ _ Y' X' Y X pY.dagger pX.dagger, dagger_evaluation,
    dagger_evaluation]
  simp only [TauCeti.dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_hom,
    dagger_associator_inv, dagger_rightUnitor_inv]
  monoidal

end DaggerMate

variable [Preadditive C] [MonoidalPreadditive C]

/-- For an object with scalar endomorphisms it suffices to compare the two closed loops. -/
theorem isStandard_iff_of_surjective (P : ExactPairing X Y) {R : Type*} [CommSemiring R]
    [Linear R C] [MonoidalLinear R C] (hX : Function.Surjective (algebraMap R (End X))) :
    P.IsStandard ↔ η_ X Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ ε_ X Y := by
  refine ⟨fun h ↦ h.coevaluation_comp_dagger, fun h f ↦ ?_⟩
  obtain ⟨c, rfl⟩ := End.exists_smul_id_eq_of_surjective hX f
  simp [h]

end CategoryTheory.ExactPairing
