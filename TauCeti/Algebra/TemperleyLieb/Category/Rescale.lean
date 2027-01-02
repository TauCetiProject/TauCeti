/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Algebra.Action
public import TauCeti.Algebra.TemperleyLieb.Category.Lift
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rescale

/-!
# Rescaling the cup and the cap of the Temperley–Lieb category

Let `c` be a unit of `R`. Multiplying the cup by `c` and the cap by `c⁻¹` preserves the zigzag
identities and the value `δ` of a closed circle. So it extends to an `R`-linear strong monoidal
functor `Units.temperleyLiebRescale c` from the Temperley–Lieb category `TauCeti.TLCat R δ` to
itself. It is the identity on objects and multiplies the morphisms from `of n` to `of m` by
`c ^ ((m - n) / 2)`. If `n + m` is odd, then the only such morphism is zero. In particular the
functor is the identity on endomorphisms.

Rescaling the self-duality of an object `V` by `c` (`CategoryTheory.ExactPairing.rescale`)
corresponds to precomposition with this functor. So the two functors out of `TLCat R δ` given by a
self-duality of `V` and by its rescaling agree up to these factors, and they give the same action
of the Temperley–Lieb algebras on the tensor powers of `V`.

## Main definitions

* `Units.temperleyLiebRescale`: the functor multiplying the cup by `c` and the cap by `c⁻¹`.

## Main results

* `TauCeti.SendsSelfDuality.exists_temperleyLiebRescale_comp_iso`: functors sending the self-duality
  of one boundary point to a self-duality of `V` and to its rescaling by `c` differ by
  `c.temperleyLiebRescale`.
* `TauCeti.SendsSelfDuality.temperleyLiebObjIso_conj_map_of_rescale`: the resulting factor on each
  morphism.
* `TauCeti.SendsSelfDuality.temperleyLiebAlgHom_eq_of_rescale`: the two functors give the same
  action of the diagram algebra on the tensor powers of `V`.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open TauCeti TauCeti.TLCat

namespace Units

universe u

variable {R : Type u} [CommRing R] {δ : R}

/-- **The rescaling functor**: the identity on objects, and multiplication by `c ^ ((m - n) / 2)` on
the morphisms from `of n` to `of m`. The division is exact whenever there is a nonzero morphism.

Marked `@[expose, implicit_reducible]`, like `TauCeti.TLCat.linearize`, so that its values on
objects reduce in the types of morphisms. -/
@[expose, implicit_reducible]
noncomputable def temperleyLiebRescale (c : Rˣ) : TLCat R δ ⥤ TLCat R δ where
  obj X := X
  map {X Y} f := ((c ^ (((Y.as : ℤ) - X.as) / 2) : Rˣ) : R) • f
  map_id X := by simp
  map_comp {X Y Z} f g := by
    by_cases h₁ : Even (X.as + Y.as)
    · by_cases h₂ : Even (Y.as + Z.as)
      · have h : ((Z.as : ℤ) - X.as) / 2 = ((Y.as : ℤ) - X.as) / 2 + ((Z.as : ℤ) - Y.as) / 2 := by
          rw [Nat.even_iff] at h₁ h₂
          omega
        simp only [h, zpow_add, Units.val_mul, Linear.smul_comp, Linear.comp_smul, smul_smul,
          mul_comm]
      · simp [hom_eq_zero_of_not_even h₂ g]
    · simp [hom_eq_zero_of_not_even h₁ f]

variable (c : Rˣ)

@[simp]
theorem temperleyLiebRescale_obj (X : TLCat R δ) : c.temperleyLiebRescale.obj X = X := (rfl)

theorem temperleyLiebRescale_map {X Y : TLCat R δ} (f : X ⟶ Y) :
    c.temperleyLiebRescale.map f = ((c ^ (((Y.as : ℤ) - X.as) / 2) : Rˣ) : R) • f := (rfl)

/-- The rescaling functor fixes the morphisms between objects with the same number of points, such
as endomorphisms and transports. -/
theorem temperleyLiebRescale_map_of_as_eq {X Y : TLCat R δ} (h : X.as = Y.as) (f : X ⟶ Y) :
    c.temperleyLiebRescale.map f = f := by
  simp only [temperleyLiebRescale_map, h, sub_self, Int.zero_ediv, zpow_zero, Units.val_one,
    one_smul]

@[simp]
theorem temperleyLiebRescale_map_cup :
    c.temperleyLiebRescale.map (cup : (of 0 : TLCat R δ) ⟶ of 2) = (c : R) • cup := by
  rw [temperleyLiebRescale_map, show (((2 : ℕ) : ℤ) - (0 : ℕ)) / 2 = 1 by norm_num, zpow_one]

@[simp]
theorem temperleyLiebRescale_map_cap :
    c.temperleyLiebRescale.map (cap : (of 2 : TLCat R δ) ⟶ of 0) = ((c⁻¹ : Rˣ) : R) • cap := by
  rw [temperleyLiebRescale_map, show (((0 : ℕ) : ℤ) - (2 : ℕ)) / 2 = -1 by norm_num, zpow_neg_one]

-- The functor multiplies a morphism by a scalar by definition, see `temperleyLiebRescale_map`. So
-- the next two instances are laws of the scalar multiplication on morphisms.

instance : (c.temperleyLiebRescale (δ := δ)).Additive where
  map_add {_ _ f g} := smul_add _ f g

instance : (c.temperleyLiebRescale (δ := δ)).Linear R where
  map_smul f r := smul_comm _ r f

@[simp]
theorem temperleyLiebRescale_map_whiskerRight {X Y : TLCat R δ} (f : X ⟶ Y) (Z : TLCat R δ) :
    c.temperleyLiebRescale.map (f ▷ Z) = c.temperleyLiebRescale.map f ▷ Z := by
  simp only [temperleyLiebRescale_map, MonoidalLinear.smul_whiskerRight, tensorObj_as,
    Nat.cast_add, add_sub_add_right_eq_sub]

@[simp]
theorem temperleyLiebRescale_map_whiskerLeft (Z : TLCat R δ) {X Y : TLCat R δ} (f : X ⟶ Y) :
    c.temperleyLiebRescale.map (Z ◁ f) = Z ◁ c.temperleyLiebRescale.map f := by
  simp only [temperleyLiebRescale_map, MonoidalLinear.whiskerLeft_smul, tensorObj_as,
    Nat.cast_add, add_sub_add_left_eq_sub]

/-- The rescaling functor is strong monoidal. Its unit and tensor comparisons are identities. -/
@[no_expose]
noncomputable instance : (c.temperleyLiebRescale (δ := δ)).Monoidal :=
  -- The functor is the identity on objects by definition, so the comparisons are typed, and the
  -- equations are stated, in the objects themselves.
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (TLCat R δ))
      μIso := fun X Y => Iso.refl (X ⊗ Y)
      μIso_hom_natural_left := fun f Z => (Category.comp_id _).trans
        ((temperleyLiebRescale_map_whiskerRight c f Z).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun Z f => (Category.comp_id _).trans
        ((temperleyLiebRescale_map_whiskerLeft c Z f).symm.trans (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ c.temperleyLiebRescale.map (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z)
        rw [temperleyLiebRescale_map_of_as_eq c (Nat.add_assoc X.as Y.as Z.as)]
        simp
      left_unitality := fun X => by
        change (λ_ X).hom = 𝟙 (𝟙_ (TLCat R δ)) ▷ X ≫ 𝟙 (𝟙_ (TLCat R δ) ⊗ X) ≫
          c.temperleyLiebRescale.map (λ_ X).hom
        rw [temperleyLiebRescale_map_of_as_eq c (Nat.zero_add X.as)]
        simp
      right_unitality := fun X => by
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ (TLCat R δ)) ≫ 𝟙 (X ⊗ 𝟙_ (TLCat R δ)) ≫
          c.temperleyLiebRescale.map (ρ_ X).hom
        rw [temperleyLiebRescale_map_of_as_eq c (Nat.add_zero X.as)]
        simp }

-- The four comparisons are the identities given in the monoidal structure, by definition.

@[simp]
theorem temperleyLiebRescale_ε : ε (c.temperleyLiebRescale (δ := δ)) = 𝟙 (𝟙_ (TLCat R δ)) := (rfl)

@[simp]
theorem temperleyLiebRescale_η : η (c.temperleyLiebRescale (δ := δ)) = 𝟙 (𝟙_ (TLCat R δ)) := (rfl)

@[simp]
theorem temperleyLiebRescale_μ (X Y : TLCat R δ) : μ c.temperleyLiebRescale X Y = 𝟙 (X ⊗ Y) := (rfl)

@[simp]
theorem temperleyLiebRescale_δ (X Y : TLCat R δ) :
    Functor.OplaxMonoidal.δ c.temperleyLiebRescale X Y = 𝟙 (X ⊗ Y) := (rfl)

/-- The rescaling functor preserves tensor powers, and the comparison is the identity. -/
@[simp]
theorem temperleyLiebRescale_mapTensorPowIso_hom (X : TLCat R δ) (n : ℕ) :
    (c.temperleyLiebRescale.mapTensorPowIso X n).hom = 𝟙 (tensorPow X n) := by
  induction n with
  | zero =>
    rw [Functor.mapTensorPowIso_zero]
    -- `tensorPow X 0` is `𝟙_` by definition.
    exact temperleyLiebRescale_η c
  | succ n ih =>
    rw [Functor.mapTensorPowIso_succ_hom, ih, temperleyLiebRescale_δ]
    -- `tensorPow X (n + 1)` is `X ⊗ tensorPow X n` by definition, and the functor is the identity
    -- on objects by definition.
    exact (Category.id_comp _).trans (whiskerLeft_id X (tensorPow X n))

/-- The inverse of the comparison of the rescaling functor with tensor powers is the identity. -/
@[simp]
theorem temperleyLiebRescale_mapTensorPowIso_inv (X : TLCat R δ) (n : ℕ) :
    (c.temperleyLiebRescale.mapTensorPowIso X n).inv = 𝟙 (tensorPow X n) :=
  -- The comparison and `Iso.refl (tensorPow X n)` have the same source and target, since the
  -- functor is the identity on objects by definition.
  (Iso.inv_eq_inv _ (Iso.refl (tensorPow X n))).mpr
    (temperleyLiebRescale_mapTensorPowIso_hom c X n)

/-! ### Comparison of functors out of the Temperley–Lieb category -/

section Comparison

variable {C : Type*} [Category* C]

-- `c.temperleyLiebRescale` is the identity on objects by definition. So `F` and
-- `c.temperleyLiebRescale ⋙ F` have the same values on objects, and an isomorphism
-- `e : F.obj (of 1) ≅ V` is used for both functors.

/-- Postcomposition with the image of an identity morphism `X ⟶ c.temperleyLiebRescale.obj X`. -/
private theorem comp_map_id_temperleyLiebRescale_obj (F : TLCat R δ ⥤ C) (X : TLCat R δ) {Y : C}
    (g : Y ⟶ F.obj X) : g ≫ F.map (Y := c.temperleyLiebRescale.obj X) (𝟙 X) = g := by
  -- The functor `c.temperleyLiebRescale` is the identity on objects by definition, so the morphism
  -- is the identity of `X`.
  rw [F.map_id, Category.comp_id]

/-- Precomposition with the image of an identity morphism `c.temperleyLiebRescale.obj X ⟶ X`. -/
private theorem map_id_temperleyLiebRescale_obj_comp (F : TLCat R δ ⥤ C) (X : TLCat R δ) {Y : C}
    (g : F.obj X ⟶ Y) : F.map (X := c.temperleyLiebRescale.obj X) (𝟙 X) ≫ g = g :=
  -- The functor `c.temperleyLiebRescale` is the identity on objects by definition, so the morphism
  -- is the identity of `X`. Its source is written `c.temperleyLiebRescale.obj X`, and
  -- `rw [F.map_id]` does not find it in this form.
  (congrArg (· ≫ g) (F.map_id X)).trans (Category.id_comp g)

variable [MonoidalCategory C]

/-- Precomposition with the rescaling functor does not change the identification of the value on
`of n` with a tensor power. -/
@[simp]
theorem temperleyLiebObjIso_temperleyLiebRescale_comp_hom (F : TLCat R δ ⥤ C) [F.Monoidal] {V : C}
    (e : F.obj (of 1) ≅ V) (n : ℕ) :
    ((c.temperleyLiebRescale ⋙ F).temperleyLiebObjIso e n).hom =
      (F.temperleyLiebObjIso e n).hom := by
  have h : (mapObjIso (c.temperleyLiebRescale ⋙ F) n).hom = (mapObjIso F n).hom := by
    simp only [mapObjIso_hom, Functor.mapTensorPowIso_comp, Iso.trans_hom, Functor.mapIso_hom,
      temperleyLiebRescale_mapTensorPowIso_hom, Functor.comp_map,
      temperleyLiebRescale_map_of_as_eq c (congrArg TLCat.as (tensorPow_of_one n).symm)]
    exact congrArg (F.map _ ≫ ·) (map_id_temperleyLiebRescale_obj_comp c F _ _)
  simp only [Functor.temperleyLiebObjIso_hom, h]

/-- The form of `temperleyLiebObjIso_temperleyLiebRescale_comp_hom` for the inverse
isomorphisms. -/
@[simp]
theorem temperleyLiebObjIso_temperleyLiebRescale_comp_inv (F : TLCat R δ ⥤ C) [F.Monoidal] {V : C}
    (e : F.obj (of 1) ≅ V) (n : ℕ) :
    ((c.temperleyLiebRescale ⋙ F).temperleyLiebObjIso e n).inv =
      (F.temperleyLiebObjIso e n).inv :=
  (Iso.inv_eq_inv _ _).mpr (temperleyLiebObjIso_temperleyLiebRescale_comp_hom c F e n)

variable [Preadditive C] [CategoryTheory.Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C]
  {V : C} [P : ExactPairing V V] {F : TLCat R δ ⥤ C} [F.Monoidal] [F.Linear R]
  {e : F.obj (of 1) ≅ V}

/-- If `F` sends the self-duality of one boundary point to that of `V`, then its precomposition with
the rescaling functor sends it to the rescaled self-duality of `V`. -/
theorem temperleyLiebRescale_comp_sendsSelfDuality (h : SendsSelfDuality F V e) :
    @SendsSelfDuality _ _ _ _ _ _ (of 1) _ (c.temperleyLiebRescale ⋙ F) _ V (P.rescale c) e := by
  have hε : ε (c.temperleyLiebRescale ⋙ F) = ε F := by
    rw [Functor.LaxMonoidal.comp_ε, temperleyLiebRescale_ε]
    exact comp_map_id_temperleyLiebRescale_obj c F _ (ε F)
  have hη : η (c.temperleyLiebRescale ⋙ F) = η F := by
    rw [Functor.OplaxMonoidal.comp_η, temperleyLiebRescale_η]
    exact map_id_temperleyLiebRescale_obj_comp c F _ (η F)
  have hμ : μ (c.temperleyLiebRescale ⋙ F) (of 1) (of 1) = μ F (of 1) (of 1) := by
    rw [Functor.LaxMonoidal.comp_μ, temperleyLiebRescale_μ]
    exact comp_map_id_temperleyLiebRescale_obj c F _ (μ F (of 1) (of 1))
  -- `of 0` is `𝟙_` and `of 2` is `of 1 ⊗ of 1` by definition, and the lemmas on the cup and the cap
  -- are stated with `of 0` and `of 2`.
  have hcup : c.temperleyLiebRescale.map (η_ (of 1 : TLCat R δ) (of 1)) = (c : R) • η_ _ _ := by
    rw [coevaluation_one]
    exact temperleyLiebRescale_map_cup c
  have hcap : c.temperleyLiebRescale.map (ε_ (of 1 : TLCat R δ) (of 1)) =
      ((c⁻¹ : Rˣ) : R) • ε_ _ _ := by
    rw [evaluation_one]
    exact temperleyLiebRescale_map_cap c
  refine @SendsSelfDuality.mk _ _ _ _ _ _ _ _ _ _ _ (P.rescale c) _ ?_ ?_
  · rw [hε, hμ, ExactPairing.rescale_coevaluation]
    simp only [Functor.comp_map, hcup, F.map_smul, Linear.smul_comp, Linear.comp_smul,
      h.coevaluation]
  · rw [hη, hμ, ExactPairing.rescale_evaluation]
    simp only [Functor.comp_map, hcap, F.map_smul, Linear.smul_comp, Linear.comp_smul,
      h.evaluation]

end Comparison

end Units

namespace TauCeti.SendsSelfDuality

universe u

variable {R : Type u} [CommRing R] {δ : R} {c : Rˣ} {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [CategoryTheory.Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C]
  {V : C} [P : ExactPairing V V] {F : TLCat R δ ⥤ C} [F.Monoidal] [F.Linear R]
  {e : F.obj (of 1) ≅ V} [F.Additive] {G : TLCat R δ ⥤ C} [G.Monoidal] [G.Additive] [G.Linear R]
  {e' : G.obj (of 1) ≅ V}

/-- **Rescaling a self-duality is precomposition with the rescaling functor**: if `F` sends the
self-duality of one boundary point to that of `V` and `G` sends it to the self-duality of `V`
rescaled by `c`, then `c.temperleyLiebRescale ⋙ F` is monoidally isomorphic to `G`, compatibly with
the identifications of the images of the boundary point with `V`. -/
theorem exists_temperleyLiebRescale_comp_iso (hF : SendsSelfDuality F V e)
    (hG : @SendsSelfDuality _ _ _ _ _ _ (of 1) _ G _ V (P.rescale c) e') :
    ∃ i : c.temperleyLiebRescale ⋙ F ≅ G, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (of 1) = e.hom ≫ e'.inv := by
  -- The rescaling functor is the identity on objects by definition, so `e` also identifies the
  -- value of `c.temperleyLiebRescale ⋙ F` on `of 1` with `V`.
  have hF' := c.temperleyLiebRescale_comp_sendsSelfDuality hF
  let := P.rescale c
  have hδ := TLCat.coevaluation_comp_evaluation_of_sendsSelfDuality G hG
  obtain ⟨i, hi, hi'⟩ := TLCat.lift_unique R δ V hδ (c.temperleyLiebRescale ⋙ F) e hF'
  obtain ⟨j, hj, hj'⟩ := TLCat.lift_unique R δ V hδ G e' hG
  refine ⟨i ≪≫ j.symm, by dsimp only [Iso.trans_hom, Iso.symm_hom]; infer_instance, ?_⟩
  have hinv : j.inv.app (of 1) = (TLCat.liftObjIso R δ V hδ).hom ≫ e'.inv := by
    rw [← cancel_epi (j.hom.app (of 1)), Iso.hom_inv_id_app, hj']
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, hi', hinv, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- **The factor between the functors given by a self-duality and by its rescaling.** After the
identification of the values on `of n` and `of m` with tensor powers of `V`, a morphism from `of n`
to `of m` is sent by `G` to `c ^ ((m - n) / 2)` times its image under `F`. -/
theorem temperleyLiebObjIso_conj_map_of_rescale (hF : SendsSelfDuality F V e)
    (hG : @SendsSelfDuality _ _ _ _ _ _ (of 1) _ G _ V (P.rescale c) e') {n m : ℕ}
    (f : (of n : TLCat R δ) ⟶ of m) :
    (G.temperleyLiebObjIso e' n).inv ≫ G.map f ≫ (G.temperleyLiebObjIso e' m).hom =
      ((c ^ (((m : ℤ) - n) / 2) : Rˣ) : R) •
        ((F.temperleyLiebObjIso e n).inv ≫ F.map f ≫ (F.temperleyLiebObjIso e m).hom) := by
  obtain ⟨i, hi, hi'⟩ := hF.exists_temperleyLiebRescale_comp_iso hG
  -- `i.hom.app (of k)` starts at `F.obj (of k)`, since the rescaling functor is the identity on
  -- objects by definition.
  have key (k : ℕ) : i.hom.app (of k) ≫ (G.temperleyLiebObjIso e' k).hom =
      (F.temperleyLiebObjIso e k).hom :=
    (i.hom.app_comp_temperleyLiebObjIso_hom (by simp [hi']) k).trans
      (c.temperleyLiebObjIso_temperleyLiebRescale_comp_hom F e k)
  rw [Iso.inv_comp_eq, ← cancel_epi (i.hom.app (of n)), ← i.hom.naturality_assoc, key,
    reassoc_of% key n]
  simp only [Functor.comp_map, Units.temperleyLiebRescale_map, F.map_smul, Linear.smul_comp,
    Linear.comp_smul, Iso.hom_inv_id_assoc]

/-- **A self-duality and its rescaling give the same action of the diagram algebra** on the tensor
powers of `V`. -/
theorem temperleyLiebAlgHom_eq_of_rescale (hF : SendsSelfDuality F V e)
    (hG : @SendsSelfDuality _ _ _ _ _ _ (of 1) _ G _ V (P.rescale c) e') (n : ℕ) :
    G.temperleyLiebAlgHom e' n = F.temperleyLiebAlgHom e n := by
  refine AlgHom.ext fun x => End.ext ?_
  rw [Functor.temperleyLiebAlgHom_asHom, Functor.temperleyLiebAlgHom_asHom,
    hF.temperleyLiebObjIso_conj_map_of_rescale hG]
  simp only [sub_self, Int.zero_ediv, zpow_zero, Units.val_one, one_smul]

end TauCeti.SendsSelfDuality
