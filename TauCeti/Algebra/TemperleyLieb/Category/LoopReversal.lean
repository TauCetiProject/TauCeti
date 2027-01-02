/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Lift
public import TauCeti.Algebra.TemperleyLieb.Category.SkewDuality

/-!
# Functors from the Temperley–Lieb category at the opposite loop value

Let `δ + δ' = 0`. The sign functor `TauCeti.TLCat.signTwistFunctorOfAddEqZero` goes from `TLCat R δ`
to the parity twist of `TLCat R δ'`. It sends the self-duality of one strand, by the cup and the
cap, to the self-duality of the twist by the cup and the negative of the cap
(`TauCeti.TLCat.signTwistFunctorOfAddEqZero_sendsSelfDuality`). Among the additive `R`-linear
monoidal functors it is the only one with this property, up to a monoidal isomorphism
(`TauCeti.TLCat.signTwistFunctorOfAddEqZero_unique`).

Let `F` be an additive monoidal functor from `TLCat R δ'` to an `R`-linear monoidal category `C`
with a monoidal involution `z` of its identity functor, where `2` is invertible in `R`. If `z` acts
by `-1` on the image of one strand, then `F` sends the parity to `z`
(`CategoryTheory.Functor.map_parity_app_eq_app_obj`), and so it is monoidal between the twists of
the associators (`CategoryTheory.Functor.monoidalMapParityTwist`). If `F` sends the self-duality of
one strand to that of `V`, then between the twists it sends the twisted self-duality to the twisted
one (`TauCeti.SendsSelfDuality.mapParityTwist`). The composite with the sign functor is then a
monoidal functor from `TLCat R δ` to the twist of `C`.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

/-! ### The sign functor and self-dualities -/

namespace TauCeti.TLCat

variable {R : Type u} [CommRing R] {δ δ' : R} (h : δ + δ' = 0)

/-- **The sign functor sends the self-duality of one strand to that of the parity twist**, which is
given by the cup and the negative of the cap. -/
theorem signTwistFunctorOfAddEqZero_sendsSelfDuality :
    SendsSelfDuality (signTwistFunctorOfAddEqZero h) ((parityTwist R δ').toTwisted.obj (of 1))
      (Iso.refl _) := by
  have hμ : μ (signTwistFunctorOfAddEqZero h) (of 1) (of 1) =
      𝟙 ((parityTwist R δ').toTwisted.obj (of 1) ⊗ (parityTwist R δ').toTwisted.obj (of 1)) :=
    signTwistFunctorOfAddEqZero_μ_one_one h
  have hε : ε (signTwistFunctorOfAddEqZero h) = 𝟙 (𝟙_ (parityTwist R δ').Twisted) :=
    signTwistFunctorOfAddEqZero_ε h
  have hη : η (signTwistFunctorOfAddEqZero h) = 𝟙 (𝟙_ (parityTwist R δ').Twisted) :=
    signTwistFunctorOfAddEqZero_η h
  -- The equations in `TLCat R δ'`: the cup goes to the cup, the cap to its negative, and the
  -- comparisons are identities.
  have hcup : (signFunctorOfAddEqZero h).map (η_ (of 1) (of 1)) =
      η_ (of 1 : TLCat R δ') (of 1) := by
    rw [coevaluation_one, coevaluation_one]
    exact signFunctorOfAddEqZero_map_cup h
  have hcap : (signFunctorOfAddEqZero h).map (ε_ (of 1) (of 1)) =
      (-cap : (of 2 : TLCat R δ') ⟶ of 0) := by
    rw [evaluation_one]
    exact signFunctorOfAddEqZero_map_cap h
  have hη₁ (f : 𝟙_ (TLCat R δ') ⟶ of 1 ⊗ of 1) :
      𝟙 _ ≫ f = f ≫ (𝟙 (of 1) ⊗ₘ 𝟙 (of 1)) ≫ 𝟙 _ := by
    simp only [Category.id_comp, Category.comp_id, id_tensorHom_id]
  have hε₁ (f : of 1 ⊗ of 1 ⟶ 𝟙_ (TLCat R δ')) :
      (𝟙 (of 1) ⊗ₘ 𝟙 (of 1)) ≫ 𝟙 _ ≫ f ≫ 𝟙 _ = f := by
    simp only [Category.id_comp, Category.comp_id, id_tensorHom_id]
  -- The composition, the tensor products and the identities of the twist are those of `TLCat R δ'`,
  -- and the sign functor is the identity on objects, by definition.
  constructor
  · rw [parityTwist_coevaluation, hε, hμ]
    exact (congrArg (𝟙 _ ≫ ·) hcup).trans (hη₁ _)
  · rw [parityTwist_evaluation_one, hη, hμ]
    exact (hε₁ _).trans hcap

/-- **Uniqueness of the sign functor**: an additive `R`-linear monoidal functor to the parity twist
that sends the self-duality of one strand to that of the twist is monoidally isomorphic to the sign
functor, compatibly with the identifications of the images of one strand. -/
theorem signTwistFunctorOfAddEqZero_unique (G : TLCat R δ ⥤ (parityTwist R δ').Twisted)
    [G.Monoidal] [G.Additive] [G.Linear R]
    (e : G.obj (of 1) ≅ (parityTwist R δ').toTwisted.obj (of 1))
    (he : SendsSelfDuality G ((parityTwist R δ').toTwisted.obj (of 1)) e) :
    ∃ i : G ≅ signTwistFunctorOfAddEqZero h, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (of 1) = e.hom := by
  obtain ⟨i, hi, hi'⟩ := he.exists_iso (signTwistFunctorOfAddEqZero_sendsSelfDuality h)
  exact ⟨i, hi, hi'.trans (Category.comp_id _)⟩

end TauCeti.TLCat

/-! ### Functors between the twists -/

namespace TauCeti

open TLCat AssociatorTwist

variable {R : Type w} [CommRing R] [Invertible (2 : R)] {δ : R} {C : Type u} [Category.{v} C]
  [Preadditive C] [CategoryTheory.Linear R C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear R C] {z : 𝟭 C ⟶ 𝟭 C} [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _)

/-- **A functor between the twists sends the twisted self-duality to the twisted one.** If `F` sends
the self-duality of one strand to that of `V`, and the parity to `z`, then between the twists of the
associators it sends the self-duality by the cup and the negative of the cap to the twisted
self-duality of `V`. -/
theorem SendsSelfDuality.mapParityTwist {F : TLCat R δ ⥤ C} [F.Monoidal] [F.Additive]
    {V : C} [ExactPairing V V] {e : F.obj (of 1) ≅ V} (he : SendsSelfDuality F V e)
    (hF : ∀ X : TLCat R δ, F.map ((parity R δ).app X) = z.app (F.obj X)) :
    letI := F.monoidalMapParityTwist hz hF
    letI := ofInvolutionExactPairing R hz V V
    SendsSelfDuality (g := (parityTwist R δ).toTwisted.obj (of 1))
      (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) ((ofInvolution R z hz).toTwisted.obj V)
      ((ofInvolution R z hz).toTwisted.mapIso e) := by
  have hV : z.app V = -𝟙 V := by
    have h₁ : z.app (F.obj (of 1)) = -𝟙 (F.obj (of 1)) := by
      rw [← hF, parity_app_of_odd (by simp), F.map_neg]
      exact congrArg Neg.neg (F.map_id _)
    have h₂ (f : V ⟶ V) (g : F.obj (of 1) ⟶ F.obj (of 1)) (hfg : e.hom ≫ f = g ≫ e.hom)
        (hg : g = -𝟙 _) : f = -𝟙 V := by
      rw [← cancel_epi e.hom, hfg, hg]
      simp
    exact h₂ _ _ (z.naturality e.hom) h₁
  let := F.monoidalMapParityTwist hz hF
  let := ofInvolutionExactPairing R hz V V
  have hε : ε (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) = ε F :=
    F.monoidalMapParityTwist_ε hz hF
  have hη : η (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) = η F :=
    F.monoidalMapParityTwist_η hz hF
  have hμ : μ (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F)
      ((parityTwist R δ).toTwisted.obj (of 1)) ((parityTwist R δ).toTwisted.obj (of 1)) =
        μ F (of 1) (of 1) := F.monoidalMapParityTwist_μ hz hF _ _
  have hev : ε_ ((parityTwist R δ).toTwisted.obj (of 1)) ((parityTwist R δ).toTwisted.obj (of 1)) =
      (-ε_ (of 1) (of 1) : (of 1 ⊗ of 1 : TLCat R δ) ⟶ 𝟙_ _) :=
    parityTwist_evaluation_one.trans (congrArg Neg.neg evaluation_one.symm)
  have hcap : (e.inv ⊗ₘ e.inv) ≫ μ F (of 1) (of 1) ≫ F.map (-ε_ (of 1) (of 1)) ≫ η F =
      -ε_ V V := by
    rw [← he.evaluation, F.map_neg, Preadditive.neg_comp, Preadditive.comp_neg,
      Preadditive.comp_neg]
  -- The composition and the tensor products of the twists are those of `TLCat R δ` and `C`, by
  -- definition.
  constructor
  · rw [parityTwist_coevaluation, hε, hμ, ofInvolutionExactPairing_coevaluation R hz V V]
    exact he.coevaluation
  · rw [hev, hη, hμ, ofInvolutionExactPairing_evaluation_of_odd R hz V V hV]
    exact hcap

end TauCeti
