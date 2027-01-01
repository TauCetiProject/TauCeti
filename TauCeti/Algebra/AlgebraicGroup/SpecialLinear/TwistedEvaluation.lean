/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.EvaluationFunctor
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.TemperleyLieb
public import TauCeti.Algebra.TemperleyLieb.Category.LoopReversal
public import TauCeti.CategoryTheory.Monoidal.Rigid.CrossingTwist

/-!
# The evaluation functor from the Temperley–Lieb category at loop value `2`

Let `R` be a commutative ring in which `2` is invertible, and let `V` be the standard representation
of `SL₂` over `R`. The central element `-1` of `SL₂` gives a twist of the associator of the category
of representations (`TauCeti.SpecialLinear.centralTwist`): the associator is multiplied by `-1`
where `-1` acts by `-1` on all three factors. In the twist, `V` is self-dual with the coevaluation
of `TauCeti.SpecialLinear.standardPairing` and the negative of its evaluation, and the circle is
`2`. The *twisted evaluation functor* is the `R`-linear monoidal functor from `TLCat R 2` to the
twist which is the composite of the sign functor to the parity twist of `TLCat R (-2)` and of the
evaluation functor. On each diagram it is the evaluation functor up to a sign.

If `s ^ 2 = -1` in `R`, then the twist has a braiding, which is the flip multiplied by `s` where
`-1` acts by `-1` on both factors. The twisted evaluation functor is braided from the Kauffman
braiding at `s` to this braiding. Neither braiding is symmetric if `R` is nontrivial:
see `Units.kauffmanBraiding_symmetry_iff` and
`TauCeti.AssociatorTwist.ofInvolutionBraidedCategory_braiding_comp_braiding_of_odd`.

## Main definitions

* `TauCeti.SpecialLinear.centralTwist`: the twist by the central element `-1`.
* `TauCeti.SpecialLinear.twistedStandardPairing`: the self-duality of `V` in the twist.
* `TauCeti.SpecialLinear.twistedEvaluationFunctor`: the twisted evaluation functor.
* `TauCeti.SpecialLinear.twistedBraidedOfSendsSelfDuality`: a functor like the twisted evaluation
  functor is braided, and `TauCeti.SpecialLinear.twistedEvaluationFunctorBraided` for this functor.

## Main results

* `TauCeti.SpecialLinear.ofTwisted_map_twistedEvaluationFunctor_map_linearize_map`: the values on
  diagrams.
* `TauCeti.SpecialLinear.twistedEvaluationFunctor_sendsSelfDuality`: it sends the self-duality of
  one strand to that of `V` in the twist.
* `TauCeti.SpecialLinear.twistedEvaluationFunctor_unique`: it is the only such functor, up to a
  monoidal isomorphism.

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

/-- The central element `-1` acts on the standard representation by `-1`. -/
private theorem centralInvolution_standard : (centralInvolution R).hom.app V₂ = -𝟙 V₂ := by
  rw [centralInvolution_hom_app_standard, neg_smul, one_smul]

variable {R} in
/-- The loop value of the Kauffman braiding at `s` is `2` if `s ^ 2 = -1`. -/
private theorem two_eq_jonesDelta {s : Rˣ} (hs : (s : R) ^ 2 = -1) : (2 : R) = jonesDelta s := by
  rw [← mul_one s]
  exact eq_jonesDelta_mul_of_add_eq_zero hs jonesDelta_one.symm (add_neg_cancel 2)

variable [Invertible (2 : R)]

/-- **The twist of the representations of `SL₂` by the central element `-1`**: the associator is
multiplied by `-1` where `-1` acts by `-1` on all three factors. -/
noncomputable abbrev centralTwist :
    AssociatorTwist (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) :=
  .ofInvolution R (centralInvolution R).hom (centralInvolution_hom_comp_hom R)

/-- The standard representation of `SL₂` in the twist. -/
local notation "V₂ᶻ" => Functor.obj (toTwisted (centralTwist R)) V₂

/-- **The self-duality of the standard representation in the twist**: the coevaluation of
`standardPairing` and the negative of its evaluation. -/
@[implicit_reducible]
noncomputable def twistedStandardPairing : ExactPairing V₂ᶻ V₂ᶻ :=
  ofInvolutionExactPairing R (centralInvolution_hom_comp_hom R) V₂ V₂

attribute [local instance] twistedStandardPairing

/-- The coevaluation in the twist is that of `standardPairing`. -/
theorem twistedStandardPairing_coevaluation : η_ V₂ᶻ V₂ᶻ = η_ V₂ V₂ :=
  ofInvolutionExactPairing_coevaluation R (centralInvolution_hom_comp_hom R) V₂ V₂

/-- The evaluation in the twist is the negative of that of `standardPairing`. -/
theorem twistedStandardPairing_evaluation : ε_ V₂ᶻ V₂ᶻ = (-ε_ V₂ V₂ : V₂ ⊗ V₂ ⟶ 𝟙_ _) :=
  ofInvolutionExactPairing_evaluation_of_odd R (centralInvolution_hom_comp_hom R) V₂ V₂
    (centralInvolution_standard R)

/-- The closed circle of the standard representation in the twist is `2`. -/
theorem twistedStandardPairing_circle :
    η_ V₂ᶻ V₂ᶻ ≫ ε_ V₂ᶻ V₂ᶻ = (2 : R) • 𝟙 (𝟙_ (centralTwist R).Twisted) := by
  have h : η_ V₂ V₂ ≫ (-ε_ V₂ V₂) =
      (2 : R) • 𝟙 (𝟙_ (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))) := by
    rw [Preadditive.comp_neg, standardPairing_circle, neg_smul, neg_neg]
  rw [twistedStandardPairing_coevaluation, twistedStandardPairing_evaluation]
  -- The composition, the unit and the linear structure of the twist are those of the category of
  -- representations.
  exact h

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
theorem twistedEvaluationFunctor_unique (G : TLCat R (2 : R) ⥤ (centralTwist R).Twisted)
    [G.Monoidal] [G.Additive] [G.Linear R] (e : G.obj (TLCat.of 1) ≅ V₂ᶻ)
    (he : SendsSelfDuality G V₂ᶻ e) :
    ∃ i : G ≅ twistedEvaluationFunctor R, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (TLCat.of 1) = e.hom ≫ (twistedEvaluationFunctorObjIso R).inv :=
  TLCat.exists_iso_of_sendsSelfDuality he (twistedEvaluationFunctor_sendsSelfDuality R)

/-! ### The braiding -/

/-- The braiding of the standard representation with itself in the twist, for `s ^ 2 = -1`, is the
Kauffman crossing at `s`. -/
theorem twisted_braiding_standard_hom {s : Rˣ} (hs : (s : R) ^ 2 = -1) :
    ((ofInvolutionBraidedCategory R (centralInvolution R).hom (centralInvolution_hom_comp_hom R)
      hs).braiding V₂ᶻ V₂ᶻ).hom = kauffmanCrossing V₂ᶻ s := by
  have h := ofInvolution_braiding_hom_eq_kauffmanCrossing (centralInvolution_hom_comp_hom R)
    (centralInvolution_standard R) hs (braiding_standard_hom R)
  rw [mul_one] at h
  exact h

/-- **An additive `R`-linear monoidal functor to the twist is braided from the Kauffman braiding at
`s`**, for `s ^ 2 = -1`, if it sends the self-duality of one strand to that of the standard
representation in the twist. -/
noncomputable abbrev twistedBraidedOfSendsSelfDuality
    {G : TLCat R (2 : R) ⥤ (centralTwist R).Twisted} [G.Monoidal] [G.Additive] [G.Linear R]
    {e : G.obj (TLCat.of 1) ≅ V₂ᶻ} (he : SendsSelfDuality G V₂ᶻ e) {s : Rˣ}
    (hs : (s : R) ^ 2 = -1) :
    letI := s.kauffmanBraiding (δ := 2) (by exact two_eq_jonesDelta hs)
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
    letI := s.kauffmanBraiding (δ := 2) (by exact two_eq_jonesDelta hs)
    letI := ofInvolutionBraidedCategory R (centralInvolution R).hom
      (centralInvolution_hom_comp_hom R) hs
    (twistedEvaluationFunctor R).Braided :=
  twistedBraidedOfSendsSelfDuality (twistedEvaluationFunctor_sendsSelfDuality R) hs

end TauCeti.SpecialLinear
