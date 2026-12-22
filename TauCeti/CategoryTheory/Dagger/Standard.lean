/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rescale
public import TauCeti.CategoryTheory.Monoidal.Rigid.Retract
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Standard solutions of the conjugate equations in dagger categories

For an exact pairing of objects `X` and `Y`, the two conjugate cups are its coevaluation
and the dagger of its evaluation. The pairing is standard if closing any endomorphism
of `X` with these two cups gives the same endomorphism of the tensor unit.

When `X` has scalar endomorphisms, it suffices to compare the two closures of its identity.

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

When the dagger is definite, the mate of `f` with respect to a standard pairing commutes with the
dagger exactly when `f ≫ dagger f` and `dagger f ≫ f` have the same closure
(`CategoryTheory.ExactPairing.IsStandard.dagger_rightMate_eq_iff`).

Standardness is invariant under unitary transport: if the
comparison `rightDualIso P Q` between the right duals of two exact pairings `P` and `Q` of `X`
is unitary and `P` is standard, then so is `Q`.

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

/-- The dagger of a standard pairing is standard. No traciality of the closures is needed: an
endomorphism of `Y` and its mate on `X` have the same closures on each side. -/
protected theorem IsStandard.dagger {P : ExactPairing X Y} (hP : P.IsStandard) :
    P.dagger.IsStandard := by
  intro g
  simpa using hP.whiskerRight_eq_whiskerLeft g

/-- An exact pairing is standard exactly when its dagger is. -/
@[simp] theorem isStandard_dagger_iff (P : ExactPairing X Y) :
    P.dagger.IsStandard ↔ P.IsStandard :=
  ⟨fun h f ↦ by simpa using h.dagger f, IsStandard.dagger⟩

end DaggerPairing

section Tensor

variable [DaggerMonoidalCategory C] {X₁ X₂ Y₁ Y₂ : C}

omit [DaggerCategory C] [DaggerMonoidalCategory C] in
/-- Closing the left factor `X₁` on the left commutes with closing the right factor `X₂` on the
right, for arbitrary cups `a`, `c` and caps `b`, `d`. -/
private theorem partialClosure_comm (a : 𝟙_ C ⟶ Y₁ ⊗ X₁) (b : Y₁ ⊗ X₁ ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ X₂ ⊗ Y₂) (d : X₂ ⊗ Y₂ ⟶ 𝟙_ C) (f : X₁ ⊗ X₂ ⟶ X₁ ⊗ X₂) :
    a ≫ Y₁ ◁ ((ρ_ X₁).inv ≫ X₁ ◁ c ≫ (α_ X₁ X₂ Y₂).inv ≫ f ▷ Y₂ ≫ (α_ X₁ X₂ Y₂).hom ≫
        X₁ ◁ d ≫ (ρ_ X₁).hom) ≫ b =
      c ≫ ((λ_ X₂).inv ≫ a ▷ X₂ ≫ (α_ Y₁ X₁ X₂).hom ≫ Y₁ ◁ f ≫ (α_ Y₁ X₁ X₂).inv ≫
        b ▷ X₂ ≫ (λ_ X₂).hom) ▷ Y₂ ≫ d := by
  calc
    _ = 𝟙 _ ⊗≫ (a ▷ 𝟙_ C ≫ (Y₁ ⊗ X₁) ◁ c) ⊗≫ Y₁ ◁ f ▷ Y₂ ⊗≫
          ((Y₁ ⊗ X₁) ◁ d ≫ b ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c ≫ a ▷ (X₂ ⊗ Y₂)) ⊗≫ Y₁ ◁ f ▷ Y₂ ⊗≫
          (b ▷ (X₂ ⊗ Y₂) ≫ 𝟙_ C ◁ d) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange a c, whisker_exchange b d]
    _ = _ := by monoidal

/-- The tensor product of two standard pairings is standard.

The closure of an endomorphism of `X₁ ⊗ X₂` is computed one factor at a time: standardness of
the first pairing moves the closure of `X₁` from the right to the left, where it commutes with
the closure of `X₂` on the right, and standardness of the second pairing then moves the latter
to the left. No condition on the endomorphisms of the unit is needed. -/
theorem IsStandard.tensor {P : ExactPairing X₁ Y₁} {Q : ExactPairing X₂ Y₂}
    (hP : P.IsStandard) (hQ : Q.IsStandard) :
    (ExactPairing.tensor : ExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)).IsStandard := by
  intro f
  rw [tensor_coevaluation_eq_comp, tensor_evaluation_eq_comp]
  simp only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_hom,
    dagger_associator_inv, dagger_leftUnitor_hom, dagger_rightUnitor_inv, Category.assoc]
  calc
    _ = η_ X₁ Y₁ ≫ ((ρ_ X₁).inv ≫ X₁ ◁ η_ X₂ Y₂ ≫ (α_ X₁ X₂ Y₂).inv ≫ f ▷ Y₂ ≫
          (α_ X₁ X₂ Y₂).hom ≫ X₁ ◁ dagger (η_ X₂ Y₂) ≫ (ρ_ X₁).hom) ▷ Y₁ ≫
          dagger (η_ X₁ Y₁) := by monoidal
    _ = dagger (ε_ X₂ Y₂) ≫ Y₂ ◁ ((λ_ X₂).inv ≫ dagger (ε_ X₁ Y₁) ▷ X₂ ≫ (α_ Y₁ X₁ X₂).hom ≫
          Y₁ ◁ f ≫ (α_ Y₁ X₁ X₂).inv ≫ ε_ X₁ Y₁ ▷ X₂ ≫ (λ_ X₂).hom) ≫ ε_ X₂ Y₂ := by
      rw [hP, partialClosure_comm, hQ]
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
  simp only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, hi, hi', hj, hj',
    Category.assoc]
  calc
    _ = (η_ X Y ≫ X ◁ (k.r ≫ k.i)) ≫ (h.r ≫ f ≫ h.i) ▷ Y ≫ dagger (η_ X Y) := by
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
        whisker_exchange_assoc]
    _ = η_ X Y ≫ (h.r ≫ f ≫ h.i) ▷ Y ≫ dagger (η_ X Y) := by
      rw [← hk, coevaluation_comp_rightMate P P]
      simp only [Category.assoc, ← comp_whiskerRight_assoc, h.retract_assoc]
    _ = dagger (ε_ X Y) ≫ Y ◁ (h.r ≫ f ≫ h.i) ≫ (k.r ≫ k.i) ▷ X ≫ ε_ X Y := by
      rw [hP, ← hk, rightMate_comp_evaluation P P]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h.retract_assoc]
    _ = _ := by
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
        whisker_exchange_assoc]

end Retract

section Mate

variable [DaggerMonoidalCategory C]

/-- For a standard pairing, taking the mate of `f : X ⟶ X` commutes with the dagger exactly when
the closures of `f ≫ dagger f` and `dagger f ≫ f` agree. The hypothesis `hsep` says that arrows
`c d : 𝟙_ C ⟶ X ⊗ Y` are equal when their mutual pairings are; it holds as soon as Hom groups
are additive and `c ≫ dagger c = 0` forces `c = 0`. -/
theorem IsStandard.dagger_rightMate_eq_iff {P : ExactPairing X Y} (hP : P.IsStandard)
    (hsep : ∀ c d : 𝟙_ C ⟶ X ⊗ Y,
      c ≫ dagger c = c ≫ dagger d → d ≫ dagger c = d ≫ dagger d → c = d) (f : X ⟶ X) :
    dagger (rightMate P P f) = rightMate P P (dagger f) ↔
      η_ X Y ≫ (f ≫ dagger f) ▷ Y ≫ dagger (η_ X Y) =
        η_ X Y ≫ (dagger f ≫ f) ▷ Y ≫ dagger (η_ X Y) := by
  have hm := coevaluation_comp_rightMate P P f
  have hn := coevaluation_comp_rightMate P P (dagger f)
  have hmε := rightMate_comp_evaluation P P f
  have hm' := congrArg dagger hm
  have hn' := congrArg dagger hn
  have hmε' := congrArg dagger hmε
  simp only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_dagger] at hm' hn' hmε'
  generalize rightMate P P f = m at *
  generalize rightMate P P (dagger f) = n at *
  have nn : η_ X Y ≫ X ◁ n ≫ X ◁ dagger n ≫ dagger (η_ X Y) =
      η_ X Y ≫ (dagger f ≫ f) ▷ Y ≫ dagger (η_ X Y) := by
    rw [hn', reassoc_of% hn, comp_whiskerRight, Category.assoc]
  have nm : η_ X Y ≫ X ◁ n ≫ X ◁ m ≫ dagger (η_ X Y) =
      η_ X Y ≫ (f ≫ dagger f) ▷ Y ≫ dagger (η_ X Y) := by
    rw [reassoc_of% hn, ← whisker_exchange_assoc, reassoc_of% hm, comp_whiskerRight,
      Category.assoc]
  refine ⟨fun h ↦ by rw [← nm, ← nn, ← h, dagger_dagger], fun h ↦ ?_⟩
  have mn : η_ X Y ≫ X ◁ dagger m ≫ X ◁ dagger n ≫ dagger (η_ X Y) =
      η_ X Y ≫ (f ≫ dagger f) ▷ Y ≫ dagger (η_ X Y) := by
    rw [hn', whisker_exchange_assoc, hm', comp_whiskerRight, Category.assoc]
  have mm : η_ X Y ≫ X ◁ dagger m ≫ X ◁ m ≫ dagger (η_ X Y) =
      η_ X Y ≫ (dagger f ≫ f) ▷ Y ≫ dagger (η_ X Y) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← hP.whiskerRight_eq_whiskerLeft,
      comp_whiskerRight, Category.assoc, hmε, reassoc_of% hmε', hP,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine rightDualHom_ext (X := X) (hsep _ _ ?_ ?_) <;>
    simp only [dagger_comp, dagger_whiskerLeft, dagger_dagger, Category.assoc, mm, mn, nm, nn, h]

end Mate

section Transport

variable [DaggerMonoidalCategory C] {Y' : C}

/-- Standardness transports along a unitary comparison of right duals: if `P` is standard and
the canonical isomorphism `rightDualIso P Q` from the right dual of `P` to that of `Q` is
unitary, then `Q` is standard. -/
theorem IsStandard.of_isUnitary_rightDualIso_hom {P : ExactPairing X Y} (hP : P.IsStandard)
    (Q : ExactPairing X Y') (hT : IsUnitary (rightDualIso P Q).hom) : Q.IsStandard := by
  -- The evaluation of `Q` is that of `P` after the dagger of the comparison.
  have hε : dagger (rightDualIso P Q).hom ▷ X ≫ ε_ X Y = ε_ X Y' := by
    rw [(rightDualIso P Q).dagger_hom_eq_inv_of_isUnitary hT,
      rightDualIso_inv_whiskerRight_evaluation P Q]
  intro f
  rw [← coevaluation_comp_whiskerLeft_rightDualIso_hom P Q, ← hε]
  generalize (rightDualIso P Q).hom = T at hT ⊢
  calc
    _ = η_ X Y ≫ f ▷ Y ≫ X ◁ (T ≫ dagger T) ≫ dagger (η_ X Y) := by
      simp only [dagger_comp, dagger_whiskerLeft, Category.assoc,
        MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
    _ = dagger (ε_ X Y) ≫ Y ◁ f ≫ (T ≫ dagger T) ▷ X ≫ ε_ X Y := by
      rw [hT.hom_dagger_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
        Category.id_comp, hP f]
    _ = _ := by
      simp only [dagger_comp, dagger_whiskerRight, dagger_dagger, Category.assoc,
        comp_whiskerRight, whisker_exchange_assoc]

end Transport

variable [Preadditive C] [MonoidalPreadditive C]

/-- For an object with scalar endomorphisms it suffices to compare the two closed loops. -/
theorem isStandard_iff_of_surjective (P : ExactPairing X Y) {R : Type*} [CommSemiring R]
    [Linear R C] [MonoidalLinear R C] (hX : Function.Surjective (algebraMap R (End X))) :
    P.IsStandard ↔ η_ X Y ≫ dagger (η_ X Y) = dagger (ε_ X Y) ≫ ε_ X Y := by
  refine ⟨fun h ↦ h.coevaluation_comp_dagger, fun h f ↦ ?_⟩
  obtain ⟨c, rfl⟩ := End.exists_smul_id_eq_of_surjective hX f
  simp [h]

end CategoryTheory.ExactPairing
