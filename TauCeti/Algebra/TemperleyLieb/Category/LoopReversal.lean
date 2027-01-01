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
(`TauCeti.TLCat.signTwistFunctorOfAddEqZero_sendsSelfDuality`), and it is the only such functor, up
to a monoidal isomorphism (`TauCeti.TLCat.signTwistFunctorOfAddEqZero_unique`).

Let `F` be an additive monoidal functor from `TLCat R δ'` to an `R`-linear monoidal category `C`
with a monoidal involution `z` of its identity functor, where `2` is invertible in `R`. If `z` acts
by `-1` on the image of one strand, then `F` sends the parity to `z`
(`TauCeti.TLCat.map_parity_app_eq_app_obj`), and so it is monoidal between the twists of the
associators (`CategoryTheory.Functor.monoidalMapParityTwist`). If `F` sends the self-duality of one
strand to that of `V`, then between the twists it sends the twisted self-duality to the twisted one
(`TauCeti.SendsSelfDuality.mapParityTwist`). The composite with the sign functor is then a monoidal
functor from `TLCat R δ` to the twist of `C`.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

/-! ### The sign functor and self-dualities -/

namespace TauCeti.TLCat

section Sign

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
  have hi : ((Iso.refl ((parityTwist R δ').toTwisted.obj (of 1))).inv ⊗ₘ
      (Iso.refl ((parityTwist R δ').toTwisted.obj (of 1))).inv) ≫
        μ (signTwistFunctorOfAddEqZero h) (of 1) (of 1) =
      𝟙 ((parityTwist R δ').toTwisted.obj (of 1) ⊗ (parityTwist R δ').toTwisted.obj (of 1)) :=
    (congrArg₂ (· ≫ ·) (id_tensorHom_id _ _) hμ).trans (Category.id_comp _)
  -- The composition and the identities of the twist are those of `TLCat R δ'`, and the sign functor
  -- to the twist has the values of `signFunctorOfAddEqZero h`, by definition.
  constructor
  · exact ((congrArg (· ≫ (signTwistFunctorOfAddEqZero h).map _) hε).trans
      (Category.id_comp _)).trans ((congrArg (signTwistFunctorOfAddEqZero h).map
        coevaluation_one).trans ((signFunctorOfAddEqZero_map_cup h).trans
          ((congrArg (η_ _ _ ≫ ·) hi).trans ((Category.comp_id _).trans
            parityTwist_coevaluation_one)).symm))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans
      ((Category.id_comp _).trans ((congrArg (_ ≫ ·) hη).trans ((Category.comp_id _).trans
        ((congrArg (signTwistFunctorOfAddEqZero h).map evaluation_one).trans
          ((signFunctorOfAddEqZero_map_cap h).trans
            parityTwist_evaluation_one.symm))))))

include h in
/-- The circle of the self-duality of one strand in the parity twist of `TLCat R δ'` is `δ`, for
`δ + δ' = 0`. -/
theorem parityTwist_coevaluation_comp_evaluation_one_of_add_eq_zero :
    η_ ((parityTwist R δ').toTwisted.obj (of 1)) ((parityTwist R δ').toTwisted.obj (of 1)) ≫
        ε_ ((parityTwist R δ').toTwisted.obj (of 1)) ((parityTwist R δ').toTwisted.obj (of 1)) =
      δ • 𝟙 (𝟙_ (parityTwist R δ').Twisted) := by
  rw [parityTwist_coevaluation_comp_evaluation_one, eq_neg_of_add_eq_zero_left h]

/-- **Uniqueness of the sign functor**: an additive `R`-linear monoidal functor to the parity twist
that sends the self-duality of one strand to that of the twist is monoidally isomorphic to the sign
functor, compatibly with the identifications of the images of one strand. -/
theorem signTwistFunctorOfAddEqZero_unique (G : TLCat R δ ⥤ (parityTwist R δ').Twisted)
    [G.Monoidal] [G.Additive] [G.Linear R]
    (e : G.obj (of 1) ≅ (parityTwist R δ').toTwisted.obj (of 1))
    (he : SendsSelfDuality G ((parityTwist R δ').toTwisted.obj (of 1)) e) :
    ∃ i : G ≅ signTwistFunctorOfAddEqZero h, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (of 1) = e.hom := by
  obtain ⟨i, hi, hi'⟩ := exists_iso_of_sendsSelfDuality he
    (signTwistFunctorOfAddEqZero_sendsSelfDuality h)
  exact ⟨i, hi, hi'.trans (Category.comp_id _)⟩

end Sign

/-! ### The parity and an involution of the target -/

/-- **A monoidal functor sends the parity to an involution** `z` of the identity functor of the
target if `z` acts by `-1` on the image of one strand. Here `z` is any monoidal endomorphism of the
identity functor, and the functor is additive. -/
theorem map_parity_app_eq_app_obj {R : Type w} [CommRing R] {δ : R} {C : Type u} [Category.{v} C]
    [Preadditive C] [MonoidalCategory C] {z : 𝟭 C ⟶ 𝟭 C} [NatTrans.IsMonoidal z]
    (F : TLCat R δ ⥤ C) [F.Monoidal] [F.Additive]
    (hz : z.app (F.obj (of 1)) = -𝟙 (F.obj (of 1))) (X : TLCat R δ) :
    F.map ((parity R δ).app X) = z.app (F.obj X) := by
  let σ : F ⟶ F :=
    { app X := F.map ((parity R δ).app X)
      naturality X Y f := by
        rw [← F.map_comp, ← F.map_comp]
        exact congrArg F.map ((parity R δ).naturality f) }
  let τ : F ⟶ F :=
    { app X := z.app (F.obj X)
      naturality X Y f := z.naturality (F.map f) }
  have : NatTrans.IsMonoidal σ :=
    { unit := by
        have h₁ : (parity R δ).app (𝟙_ (TLCat R δ)) = 𝟙 _ := parity_app_of_even (by simp)
        exact (congrArg (ε F ≫ F.map ·) h₁).trans
          ((congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _))
      tensor X Y := by
        have h₁ := NatTrans.IsMonoidal.tensor (τ := parity R δ) X Y
        simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, Category.comp_id] at h₁
        exact (congrArg (μ F X Y ≫ F.map ·) h₁).trans (μ_natural F _ _).symm }
  have : NatTrans.IsMonoidal τ :=
    { unit := by
        have h₁ := NatTrans.IsMonoidal.unit (τ := z)
        simp only [Functor.LaxMonoidal.id_ε, Category.id_comp] at h₁
        exact (z.naturality (ε F)).trans ((congrArg (· ≫ ε F) h₁).trans (Category.id_comp _))
      tensor X Y := by
        have h₁ := NatTrans.IsMonoidal.tensor (τ := z) (F.obj X) (F.obj Y)
        simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, Category.comp_id] at h₁
        exact (z.naturality (μ F X Y)).trans (congrArg (· ≫ μ F X Y) h₁) }
  have h : σ.app (of 1) = τ.app (of 1) := by
    refine Eq.trans ?_ hz.symm
    exact (congrArg F.map (parity_app_of_odd (by simp))).trans
      (F.map_neg.trans (congrArg Neg.neg (F.map_id _)))
  exact congrArg (fun t : F ⟶ F ↦ t.app X) (natTrans_ext h)

end TauCeti.TLCat

/-! ### Functors between the twists -/

section Involution

open TauCeti TauCeti.TLCat TauCeti.AssociatorTwist

variable {R : Type w} [CommRing R] [Invertible (2 : R)] {δ : R} {C : Type u} [Category.{v} C]
  [Preadditive C] [CategoryTheory.Linear R C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear R C] {z : 𝟭 C ⟶ 𝟭 C} [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _)

namespace CategoryTheory.Functor

variable (F : TLCat R δ ⥤ C)

section Lax

variable [F.LaxMonoidal] [F.Additive]
  (hF : ∀ X : TLCat R δ, F.map ((parity R δ).app X) = z.app (F.obj X))

include hF in
private theorem parityTwist_app_hom_comp_μ (X Y Z : TLCat R δ) :
    ((ofInvolution R z hz).app (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) =
      F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) ≫ F.map ((parityTwist R δ).app X Y Z).hom := by
  rw [parityTwist_eq_ofInvolution]
  exact ofInvolution_app_hom_comp_μ R parity_comp_parity hz F hF X Y Z

end Lax

variable [F.Monoidal] [F.Additive]
  (hF : ∀ X : TLCat R δ, F.map ((parity R δ).app X) = z.app (F.obj X))

/-- **An additive monoidal functor that sends the parity to an involution `z` is monoidal from the
parity twist to the twist by `z`**, with the same structure morphisms. -/
@[implicit_reducible]
noncomputable def monoidalMapParityTwist :
    (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F).Monoidal :=
  F.monoidalMapTwisted (parityTwist_app_hom_comp_μ hz F hF)

/-- The unit comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapParityTwist_ε :
    letI := F.monoidalMapParityTwist hz hF
    ε (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) = ε F :=
  F.monoidalMapTwisted_ε (parityTwist_app_hom_comp_μ hz F hF)

/-- The tensor comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapParityTwist_μ (X Y : TLCat R δ) :
    letI := F.monoidalMapParityTwist hz hF
    μ (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) X Y = μ F X Y :=
  F.monoidalMapTwisted_μ (parityTwist_app_hom_comp_μ hz F hF) X Y

/-- The inverse unit comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapParityTwist_η :
    letI := F.monoidalMapParityTwist hz hF
    η (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) = η F :=
  F.monoidalMapTwisted_η (parityTwist_app_hom_comp_μ hz F hF)

/-- The inverse tensor comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapParityTwist_δ (X Y : TLCat R δ) :
    letI := F.monoidalMapParityTwist hz hF
    Functor.OplaxMonoidal.δ (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) X Y =
      Functor.OplaxMonoidal.δ F X Y :=
  F.monoidalMapTwisted_δ (parityTwist_app_hom_comp_μ hz F hF) X Y

end CategoryTheory.Functor

/-- **A functor between the twists sends the twisted self-duality to the twisted one.** If `F` sends
the self-duality of one strand to that of `V`, and the parity to `z`, then between the twists of the
associators it sends the self-duality by the cup and the negative of the cap to the twisted
self-duality of `V`. -/
theorem TauCeti.SendsSelfDuality.mapParityTwist {F : TLCat R δ ⥤ C} [F.Monoidal] [F.Additive]
    {V : C} [ExactPairing V V] {e : F.obj (of 1) ≅ V} (he : SendsSelfDuality F V e)
    (hF : ∀ X : TLCat R δ, F.map ((parity R δ).app X) = z.app (F.obj X)) :
    letI := F.monoidalMapParityTwist hz hF
    letI := ofInvolutionExactPairing R hz V V
    SendsSelfDuality (g := (parityTwist R δ).toTwisted.obj (of 1))
      (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) ((ofInvolution R z hz).toTwisted.obj V)
      ((ofInvolution R z hz).toTwisted.mapIso e) := by
  have hV : z.app V = -𝟙 V := by
    have h₁ : z.app (F.obj (of 1)) = -𝟙 (F.obj (of 1)) :=
      (hF _).symm.trans ((congrArg F.map (parity_app_of_odd (by simp))).trans
        (F.map_neg.trans (congrArg Neg.neg (F.map_id _))))
    have h₂ (f : V ⟶ V) (g : F.obj (of 1) ⟶ F.obj (of 1)) (hfg : e.hom ≫ f = g ≫ e.hom)
        (hg : g = -𝟙 _) : f = -𝟙 V := by
      rw [← cancel_epi e.hom, hfg, hg]
      simp
    exact h₂ _ _ (z.naturality e.hom) h₁
  let := F.monoidalMapParityTwist hz hF
  let := ofInvolutionExactPairing R hz V V
  -- The composition and the tensor products of the twists are those of `TLCat R δ` and `C`, by
  -- definition. So both equations are equations in `C`.
  constructor
  · exact (congrArg₂ (fun (a : 𝟙_ C ⟶ F.obj (𝟙_ (TLCat R δ)))
        (b : 𝟙_ (TLCat R δ) ⟶ of 1 ⊗ of 1) ↦ a ≫ F.map b)
      (F.monoidalMapParityTwist_ε hz hF)
      (parityTwist_coevaluation_one.trans coevaluation_one.symm)).trans
        (he.coevaluation.trans (congrArg₂
          (fun (a : 𝟙_ C ⟶ V ⊗ V) (b : F.obj (of 1) ⊗ F.obj (of 1) ⟶ F.obj (of 1 ⊗ of 1)) ↦
            a ≫ (e.inv ⊗ₘ e.inv) ≫ b)
          (ofInvolutionExactPairing_coevaluation R hz V V)
          (F.monoidalMapParityTwist_μ hz hF _ _)).symm)
  · have h₁ : (e.inv ⊗ₘ e.inv) ≫ μ F (of 1) (of 1) ≫ F.map (-ε_ (of 1) (of 1)) ≫ η F =
        -ε_ V V := by
      rw [← he.evaluation, F.map_neg, Preadditive.neg_comp, Preadditive.comp_neg,
        Preadditive.comp_neg]
    exact (congr (congrArg₂ (fun (a : F.obj (of 1) ⊗ F.obj (of 1) ⟶ F.obj (of 1 ⊗ of 1))
        (b : of 1 ⊗ of 1 ⟶ 𝟙_ (TLCat R δ)) (c : F.obj (𝟙_ (TLCat R δ)) ⟶ 𝟙_ C) ↦
          (e.inv ⊗ₘ e.inv) ≫ a ≫ F.map b ≫ c)
      (F.monoidalMapParityTwist_μ hz hF _ _)
      (parityTwist_evaluation_one.trans (congrArg Neg.neg evaluation_one.symm)))
      (F.monoidalMapParityTwist_η hz hF)).trans (h₁.trans
        (ofInvolutionExactPairing_evaluation_of_odd R hz V V hV).symm)

end Involution
