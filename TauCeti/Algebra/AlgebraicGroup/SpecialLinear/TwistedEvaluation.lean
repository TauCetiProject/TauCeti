/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.EvaluationFunctor
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.TwistedPairing
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.TemperleyLieb
public import TauCeti.Algebra.TemperleyLieb.Category.LoopReversal
public import TauCeti.Algebra.TemperleyLieb.LoopTwo
public import TauCeti.CategoryTheory.Monoidal.Rigid.CrossingTwist

/-!
# The evaluation functor from the Temperley–Lieb category at loop value `2`

Let `R` be a commutative ring in which `2` is invertible, and let `V` be the standard representation
of `SL₂` over `R`. The central element `-1` of `SL₂` gives a twist of the associator of the category
of representations (`TauCeti.SpecialLinear.centralTwist`): the associator is multiplied by `-1`
where `-1` acts by `-1` on all three factors. In the twist, `V` is self-dual with the coevaluation
of `TauCeti.SpecialLinear.standardPairing` and the negative of its evaluation, and the circle is `2`
(`TauCeti.SpecialLinear.twistedStandardPairing`).

The *twisted evaluation functor* is the `R`-linear monoidal functor from `TLCat R 2` to the twist
which is the composite of the sign functor to the parity twist of `TLCat R (-2)` and of the
evaluation functor. On each diagram it is the evaluation functor up to a sign.

If `s ^ 2 = -1` in `R`, then the twist has a braiding, which is the flip multiplied by `s` where
`-1` acts by `-1` on both factors. The twisted evaluation functor is braided from the Kauffman
braiding at `s` to this braiding. Neither braiding is symmetric if `R` is nontrivial:
see `Units.kauffmanBraiding_symmetry_iff` and
`TauCeti.AssociatorTwist.ofInvolutionBraidedCategory_braiding_comp_braiding_of_odd`.

## Main definitions

* `TauCeti.SpecialLinear.twistedEvaluationFunctor`: the twisted evaluation functor.
* `TauCeti.SpecialLinear.twistedBraidedOfSendsSelfDuality`: a functor like the twisted evaluation
  functor is braided, and `TauCeti.SpecialLinear.twistedEvaluationFunctorBraided` for this functor.

## Main results

* `TauCeti.SpecialLinear.ofTwisted_map_twistedEvaluationFunctor_map_linearize_map`: the values on
  diagrams.
* `TauCeti.SpecialLinear.ofTwisted_map_μ_twistedEvaluationFunctor`: its tensor comparisons are those
  of the evaluation functor up to the sign `TauCeti.TLDiagram.tensorSign`.
* `TauCeti.SpecialLinear.twistedEvaluationFunctor_sendsSelfDuality`: it sends the self-duality of
  one strand to that of `V` in the twist.
* `CategoryTheory.Functor.twistedEvaluationFunctor_unique`: it is the only additive `R`-linear
  monoidal functor with this property, up to a monoidal isomorphism.

## References

* P. Tingley, *A minus sign that used to annoy me but now I know why it is there*,
  [arXiv:1002.0555](https://arxiv.org/abs/1002.0555), for the sign of the circle.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.SpecialLinear

open TemperleyLieb AssociatorTwist

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] standardComodule standardPairing

/-- The standard representation of `SL₂`. -/
local notation "V₂" => FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R 2) (Fin 2 → R)

variable [Invertible (2 : R)]

/-- The standard representation of `SL₂` in the twist. -/
local notation "V₂ᶻ" => Functor.obj (toTwisted (centralTwist R)) V₂

attribute [local instance] twistedStandardPairing

/-! ### The twisted evaluation functor -/

/-- **The twisted evaluation functor** from the Temperley–Lieb category at loop value `2` to the
twist of the representations of `SL₂`: the sign functor to the parity twist of the Temperley–Lieb
category at loop value `-2`, followed by the evaluation functor.

Marked `@[expose]` so that its value at an object reduces to that of the evaluation functor. The
values on morphisms and on diagrams are stated below with this identification. -/
@[expose]
noncomputable def twistedEvaluationFunctor : TLCat R (2 : R) ⥤ (centralTwist R).Twisted :=
  TLCat.signTwistFunctorOfAddEqZero (add_neg_cancel 2) ⋙
    mapTwisted (TLCat.parityTwist R (-2)) (centralTwist R) (evaluationFunctor R)

-- `twistedEvaluationFunctor R` is this composite by definition. The instances and the values below
-- are those of the composite.

@[no_expose]
noncomputable instance : (twistedEvaluationFunctor R).Monoidal :=
  letI := (evaluationFunctor R).monoidalMapParityTwist (centralInvolution_hom_comp_hom R)
    (evaluationFunctor_map_parity_app R)
  inferInstanceAs (TLCat.signTwistFunctorOfAddEqZero (add_neg_cancel (2 : R)) ⋙
    mapTwisted (TLCat.parityTwist R (-2)) (centralTwist R) (evaluationFunctor R)).Monoidal

instance : (twistedEvaluationFunctor R).Additive :=
  inferInstanceAs (TLCat.signTwistFunctorOfAddEqZero (add_neg_cancel (2 : R)) ⋙
    mapTwisted (TLCat.parityTwist R (-2)) (centralTwist R) (evaluationFunctor R)).Additive

instance : (twistedEvaluationFunctor R).Linear R :=
  inferInstanceAs ((TLCat.signTwistFunctorOfAddEqZero (add_neg_cancel (2 : R)) ⋙
    mapTwisted (TLCat.parityTwist R (-2)) (centralTwist R) (evaluationFunctor R)).Linear R)

/-! The structure morphisms of the twisted evaluation functor, seen in the category of
representations: the unit comparisons are those of the evaluation functor, and the tensor
comparisons are those of the evaluation functor multiplied by the sign
`TLDiagram.tensorSign n k = (-1) ^ (n * k.choose 2)` on `of n ⊗ of k`. In the proofs, the composite
functor has the structure morphisms of `Functor.LaxMonoidal.comp_μ` and its analogues, and the sign
functor is the identity on objects, by definition. -/

section Comparison

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The sign functor from loop value `2` to loop value `-2`. -/
local notation "S" => TLCat.signFunctorOfAddEqZero (add_neg_cancel (2 : R))

/-- The evaluation functor at loop value `-2`. -/
local notation "Γ" => evaluationFunctor R

/-- The Temperley–Lieb category at loop value `-2`. -/
local notation "TL" => TLCat R (-2 : R)

/-- The representations of `SL₂`. -/
local notation "Rep" => FGComoduleCat R (coordinateHopfAlgebra R 2)

/-- The unit comparison of the twisted evaluation functor is that of the evaluation functor. -/
@[simp]
theorem ofTwisted_map_ε_twistedEvaluationFunctor :
    (centralTwist R).ofTwisted.map (ε (twistedEvaluationFunctor R)) = ε Γ := by
  let := (Γ).monoidalMapParityTwist (centralInvolution_hom_comp_hom R)
    (evaluationFunctor_map_parity_app R)
  have hΓ : ε (mapTwisted (TLCat.parityTwist R (-2)) (centralTwist R) Γ) =
      (ε Γ : 𝟙_ Rep ⟶ (Γ).obj (𝟙_ TL)) :=
    (Γ).monoidalMapParityTwist_ε (centralInvolution_hom_comp_hom R)
      (evaluationFunctor_map_parity_app R)
  have hS : ε (TLCat.signTwistFunctorOfAddEqZero (add_neg_cancel (2 : R))) = 𝟙 (𝟙_ TL) :=
    TLCat.signTwistFunctorOfAddEqZero_ε _
  have key : ε Γ ≫ (Γ).map (𝟙 (𝟙_ TL)) = ε Γ := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact (congrArg₂ (fun a b ↦ a ≫ (Γ).map b) hΓ hS).trans key

/-- The inverse unit comparison of the twisted evaluation functor is that of the evaluation
functor. -/
@[simp]
theorem ofTwisted_map_η_twistedEvaluationFunctor :
    (centralTwist R).ofTwisted.map (η (twistedEvaluationFunctor R)) = η Γ := by
  let := (Γ).monoidalMapParityTwist (centralInvolution_hom_comp_hom R)
    (evaluationFunctor_map_parity_app R)
  have hΓ : η (mapTwisted (TLCat.parityTwist R (-2)) (centralTwist R) Γ) =
      (η Γ : (Γ).obj (𝟙_ TL) ⟶ 𝟙_ Rep) :=
    (Γ).monoidalMapParityTwist_η (centralInvolution_hom_comp_hom R)
      (evaluationFunctor_map_parity_app R)
  have hS : η (TLCat.signTwistFunctorOfAddEqZero (add_neg_cancel (2 : R))) = 𝟙 (𝟙_ TL) :=
    TLCat.signTwistFunctorOfAddEqZero_η _
  have key : (Γ).map (𝟙 (𝟙_ TL)) ≫ η Γ = η Γ := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact (congrArg₂ (fun a b ↦ (Γ).map a ≫ b) hS hΓ).trans key

/-- **The tensor comparison of the twisted evaluation functor** is that of the evaluation functor
multiplied by the sign `(-1) ^ (n * k.choose 2)` on `of n ⊗ of k`. -/
@[simp]
theorem ofTwisted_map_μ_twistedEvaluationFunctor (X Y : TLCat R (2 : R)) :
    (centralTwist R).ofTwisted.map (μ (twistedEvaluationFunctor R) X Y) =
      TLDiagram.tensorSign X.as Y.as • μ Γ ((S).obj X) ((S).obj Y) := by
  let := (Γ).monoidalMapParityTwist (centralInvolution_hom_comp_hom R)
    (evaluationFunctor_map_parity_app R)
  have hΓ : μ (mapTwisted (TLCat.parityTwist R (-2)) (centralTwist R) Γ)
      ((TLCat.parityTwist R (-2)).toTwisted.obj ((S).obj X))
      ((TLCat.parityTwist R (-2)).toTwisted.obj ((S).obj Y)) =
        (μ Γ ((S).obj X) ((S).obj Y) :
          (Γ).obj ((S).obj X) ⊗ (Γ).obj ((S).obj Y) ⟶ (Γ).obj ((S).obj X ⊗ (S).obj Y)) :=
    (Γ).monoidalMapParityTwist_μ (centralInvolution_hom_comp_hom R)
      (evaluationFunctor_map_parity_app R) _ _
  have hS : μ (TLCat.signTwistFunctorOfAddEqZero (add_neg_cancel (2 : R))) X Y =
      TLDiagram.tensorSign X.as Y.as • 𝟙 ((S).obj X ⊗ (S).obj Y) :=
    TLCat.signTwistFunctorOfAddEqZero_μ _ X Y
  have key : μ Γ ((S).obj X) ((S).obj Y) ≫
          (Γ).map (TLDiagram.tensorSign X.as Y.as • 𝟙 ((S).obj X ⊗ (S).obj Y)) =
      TLDiagram.tensorSign X.as Y.as • μ Γ ((S).obj X) ((S).obj Y) := by
    rw [Functor.map_units_smul, CategoryTheory.Functor.map_id, Linear.comp_units_smul,
      Category.comp_id]
  exact (congrArg₂ (fun a b ↦ a ≫ (Γ).map b) hΓ hS).trans key

/-- The inverse tensor comparison of the twisted evaluation functor is that of the evaluation
functor multiplied by the sign `(-1) ^ (n * k.choose 2)` on `of n ⊗ of k`. -/
@[simp]
theorem ofTwisted_map_δ_twistedEvaluationFunctor (X Y : TLCat R (2 : R)) :
    (centralTwist R).ofTwisted.map (δ (twistedEvaluationFunctor R) X Y) =
      TLDiagram.tensorSign X.as Y.as • δ Γ ((S).obj X) ((S).obj Y) := by
  let := (Γ).monoidalMapParityTwist (centralInvolution_hom_comp_hom R)
    (evaluationFunctor_map_parity_app R)
  have hΓ : δ (mapTwisted (TLCat.parityTwist R (-2)) (centralTwist R) Γ)
      ((TLCat.parityTwist R (-2)).toTwisted.obj ((S).obj X))
      ((TLCat.parityTwist R (-2)).toTwisted.obj ((S).obj Y)) =
        (δ Γ ((S).obj X) ((S).obj Y) :
          (Γ).obj ((S).obj X ⊗ (S).obj Y) ⟶ (Γ).obj ((S).obj X) ⊗ (Γ).obj ((S).obj Y)) :=
    (Γ).monoidalMapParityTwist_δ (centralInvolution_hom_comp_hom R)
      (evaluationFunctor_map_parity_app R) _ _
  have hS : δ (TLCat.signTwistFunctorOfAddEqZero (add_neg_cancel (2 : R))) X Y =
      TLDiagram.tensorSign X.as Y.as • 𝟙 ((S).obj X ⊗ (S).obj Y) :=
    TLCat.signTwistFunctorOfAddEqZero_δ _ X Y
  have key : (Γ).map (TLDiagram.tensorSign X.as Y.as • 𝟙 ((S).obj X ⊗ (S).obj Y)) ≫
          δ Γ ((S).obj X) ((S).obj Y) =
      TLDiagram.tensorSign X.as Y.as • δ Γ ((S).obj X) ((S).obj Y) := by
    rw [Functor.map_units_smul, CategoryTheory.Functor.map_id, Linear.units_smul_comp,
      Category.id_comp]
  exact (congrArg₂ (fun a b ↦ (Γ).map a ≫ b) hS hΓ).trans key

end Comparison

/-- **The twisted evaluation functor without the twist**: as a functor to the representations of
`SL₂` it is the sign functor followed by the evaluation functor. -/
theorem twistedEvaluationFunctor_comp_ofTwisted :
    twistedEvaluationFunctor R ⋙ (centralTwist R).ofTwisted =
      TLCat.signFunctorOfAddEqZero (add_neg_cancel 2) ⋙ evaluationFunctor R := (rfl)

/-- On objects the twisted evaluation functor is the evaluation functor at loop value `-2`. -/
@[simp]
theorem ofTwisted_obj_twistedEvaluationFunctor_obj (X : TLCat R (2 : R)) :
    (centralTwist R).ofTwisted.obj ((twistedEvaluationFunctor R).obj X) =
      (evaluationFunctor R).obj ((TLCat.signFunctorOfAddEqZero (add_neg_cancel 2)).obj X) := (rfl)

/-- On morphisms the twisted evaluation functor is the sign functor followed by the evaluation
functor at loop value `-2`. -/
@[simp]
theorem ofTwisted_map_twistedEvaluationFunctor_map {X Y : TLCat R (2 : R)} (f : X ⟶ Y) :
    (centralTwist R).ofTwisted.map ((twistedEvaluationFunctor R).map f) =
      (evaluationFunctor R).map ((TLCat.signFunctorOfAddEqZero (add_neg_cancel 2)).map f) := (rfl)

/-- **On a diagram the twisted evaluation functor is the evaluation functor up to the sign** of the
diagram. -/
theorem ofTwisted_map_twistedEvaluationFunctor_map_linearize_map {X Y : TLDiagCat} (f : X ⟶ Y) :
    (centralTwist R).ofTwisted.map
        ((twistedEvaluationFunctor R).map ((TLCat.linearize R 2).map f)) =
      f.diagram.sign • (evaluationFunctor R).map ((TLCat.linearize R (-2)).map f) := by
  rw [ofTwisted_map_twistedEvaluationFunctor_map, TLCat.signFunctorOfAddEqZero_map_linearize_map,
    Functor.map_units_smul]

/-- The value of the twisted evaluation functor at one strand is the standard representation. -/
noncomputable def twistedEvaluationFunctorObjIso :
    (twistedEvaluationFunctor R).obj (TLCat.of 1) ≅ V₂ᶻ :=
  (centralTwist R).toTwisted.mapIso (evaluationFunctorObjIso R)

/-- The value at one strand is identified with the standard representation as for the evaluation
functor at loop value `-2`. -/
@[simp]
theorem ofTwisted_mapIso_twistedEvaluationFunctorObjIso :
    (centralTwist R).ofTwisted.mapIso (twistedEvaluationFunctorObjIso R) =
      evaluationFunctorObjIso R := (rfl)

/-- **The twisted evaluation functor sends the self-duality of one strand**, by the cup and the cap,
to the self-duality of the standard representation in the twist. -/
theorem twistedEvaluationFunctor_sendsSelfDuality :
    SendsSelfDuality (twistedEvaluationFunctor R) V₂ᶻ (twistedEvaluationFunctorObjIso R) := by
  let := (evaluationFunctor R).monoidalMapParityTwist (centralInvolution_hom_comp_hom R)
    (evaluationFunctor_map_parity_app R)
  have h := (TLCat.signTwistFunctorOfAddEqZero_sendsSelfDuality (add_neg_cancel (2 : R))).comp
    ((evaluationFunctor_sendsSelfDuality R).mapParityTwist (centralInvolution_hom_comp_hom R)
      (evaluationFunctor_map_parity_app R))
  have he : (mapTwisted (TLCat.parityTwist R (-2)) (centralTwist R) (evaluationFunctor R)).mapIso
      (Iso.refl ((TLCat.parityTwist R (-2)).toTwisted.obj (TLCat.of 1))) ≪≫
        (centralTwist R).toTwisted.mapIso (evaluationFunctorObjIso R) =
      twistedEvaluationFunctorObjIso R := by
    rw [Functor.mapIso_refl]
    exact Iso.refl_trans _
  exact he ▸ h

variable {R}

/-- **Uniqueness of the twisted evaluation functor**: an additive `R`-linear monoidal functor that
sends the self-duality of one strand to that of the standard representation in the twist is
monoidally isomorphic to the twisted evaluation functor, compatibly with the identifications of the
images of one strand with the standard representation. -/
theorem _root_.CategoryTheory.Functor.twistedEvaluationFunctor_unique
    (G : TLCat R (2 : R) ⥤ (centralTwist R).Twisted) [G.Monoidal] [G.Additive] [G.Linear R]
    (e : G.obj (TLCat.of 1) ≅ V₂ᶻ)
    (he : SendsSelfDuality G V₂ᶻ e) :
    ∃ i : G ≅ twistedEvaluationFunctor R, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (TLCat.of 1) = e.hom ≫ (twistedEvaluationFunctorObjIso R).inv :=
  he.exists_iso (twistedEvaluationFunctor_sendsSelfDuality R)

/-! ### The braiding -/

/-- The braiding of the standard representation with itself in the twist, for `s ^ 2 = -1`, is the
Kauffman crossing at `s`. -/
theorem twisted_braiding_standard_hom {s : Rˣ} (hs : (s : R) ^ 2 = -1) :
    ((ofInvolutionBraidedCategory R (centralInvolution R).hom (centralInvolution_hom_comp_hom R)
      hs).braiding V₂ᶻ V₂ᶻ).hom = kauffmanCrossing V₂ᶻ s := by
  have h := ofInvolution_braiding_hom_eq_kauffmanCrossing (centralInvolution_hom_comp_hom R)
    (centralInvolution_hom_app_standard_eq_neg_id R) hs (braiding_standard_hom R)
  rw [mul_one] at h
  exact h

/-- **An additive `R`-linear monoidal functor to the twist is braided from the Kauffman braiding at
`s`**, for `s ^ 2 = -1`, if it sends the self-duality of one strand to that of the standard
representation in the twist. -/
noncomputable abbrev twistedBraidedOfSendsSelfDuality
    {G : TLCat R (2 : R) ⥤ (centralTwist R).Twisted} [G.Monoidal] [G.Additive] [G.Linear R]
    {e : G.obj (TLCat.of 1) ≅ V₂ᶻ} (he : SendsSelfDuality G V₂ᶻ e) {s : Rˣ}
    (hs : (s : R) ^ 2 = -1) :
    letI := s.kauffmanBraiding (δ := 2) (two_eq_jonesDelta_of_sq_eq_neg_one hs)
    letI := ofInvolutionBraidedCategory R (centralInvolution R).hom
      (centralInvolution_hom_comp_hom R) hs
    G.Braided :=
  letI := ofInvolutionBraidedCategory R (centralInvolution R).hom
    (centralInvolution_hom_comp_hom R) hs
  TLCat.kauffmanBraidedOfSendsSelfDuality _ he (twisted_braiding_standard_hom hs)

variable (R) in
/-- **The twisted evaluation functor is braided** from the Kauffman braiding at `s` to the braiding
of the twist given by `s`, for `s ^ 2 = -1`. -/
noncomputable abbrev twistedEvaluationFunctorBraided {s : Rˣ} (hs : (s : R) ^ 2 = -1) :
    letI := s.kauffmanBraiding (δ := 2) (two_eq_jonesDelta_of_sq_eq_neg_one hs)
    letI := ofInvolutionBraidedCategory R (centralInvolution R).hom
      (centralInvolution_hom_comp_hom R) hs
    (twistedEvaluationFunctor R).Braided :=
  twistedBraidedOfSendsSelfDuality (twistedEvaluationFunctor_sendsSelfDuality R) hs

end TauCeti.SpecialLinear
