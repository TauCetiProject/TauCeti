/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Action
public import TauCeti.Algebra.TemperleyLieb.Category.Lift
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rescale

/-!
# Rescaling the cup and the cap of the Temperley–Lieb category

Let `c` be a unit of `R`. Multiplying the cup by `c` and the cap by `c⁻¹` preserves the zigzag
identities and the value `δ` of a closed circle. So it extends to an `R`-linear strong monoidal
functor `TauCeti.TLCat.rescaleFunctor c` from the Temperley–Lieb category `TauCeti.TLCat R δ` to
itself. It is the identity on objects and multiplies the morphisms from `of n` to `of m` by
`c ^ ((m - n) / 2)`. If `n + m` is odd, then the only such morphism is zero. In particular the
functor is the identity on endomorphisms.

Rescaling the self-duality of an object `V` by `c` (`CategoryTheory.ExactPairing.rescale`)
corresponds to precomposition with this functor. So the two functors out of `TLCat R δ` given by a
self-duality of `V` and by its rescaling agree up to these factors, and they give the same action
of the Temperley–Lieb algebras on the tensor powers of `V`.

## Main definitions

* `TauCeti.TLCat.rescaleFunctor`: the functor multiplying the cup by `c` and the cap by `c⁻¹`.

## Main results

* `TauCeti.TLCat.exists_rescaleFunctor_comp_iso`: functors sending the self-duality of one boundary
  point to a self-duality of `V` and to its rescaling by `c` differ by `rescaleFunctor c`.
* `TauCeti.TLCat.objIsoTensorPow_conj_map_of_rescale`: the resulting factor on each morphism.
* `TauCeti.TLCat.tensorPowAlgHom_eq_of_rescale`: the two functors give the same action of the
  diagram algebra on the tensor powers of `V`.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R}

/-- **The rescaling functor**: the identity on objects, and multiplication by `c ^ ((m - n) / 2)` on
the morphisms from `of n` to `of m`. The division is exact whenever there is a nonzero morphism.

Marked `@[expose, implicit_reducible]`, like `TauCeti.TLCat.linearize`, so that its values on
objects reduce in the types of morphisms. -/
@[expose, implicit_reducible]
noncomputable def rescaleFunctor (c : Rˣ) : TLCat R δ ⥤ TLCat R δ where
  obj X := X
  map {X Y} f := ((c ^ (((Y.as : ℤ) - X.as) / 2) : Rˣ) : R) • f
  map_id X := by simp
  map_comp {X Y Z} f g := by
    by_cases h₁ : Even (X.as + Y.as)
    · by_cases h₂ : Even (Y.as + Z.as)
      · have h : ((Z.as : ℤ) - X.as) / 2 = ((Y.as : ℤ) - X.as) / 2 + ((Z.as : ℤ) - Y.as) / 2 := by
          rw [Nat.even_iff] at h₁ h₂
          omega
        rw [h, zpow_add, Units.val_mul, Linear.smul_comp, Linear.comp_smul, smul_smul]
      · simp [hom_eq_zero_of_not_even h₂ g]
    · simp [hom_eq_zero_of_not_even h₁ f]

variable (c : Rˣ)

@[simp]
theorem rescaleFunctor_obj (X : TLCat R δ) : (rescaleFunctor c).obj X = X := (rfl)

theorem rescaleFunctor_map {X Y : TLCat R δ} (f : X ⟶ Y) :
    (rescaleFunctor c).map f = ((c ^ (((Y.as : ℤ) - X.as) / 2) : Rˣ) : R) • f := (rfl)

/-- The rescaling functor fixes the morphisms between objects with the same number of points, such
as endomorphisms and transports. -/
theorem rescaleFunctor_map_of_as_eq {X Y : TLCat R δ} (h : X.as = Y.as) (f : X ⟶ Y) :
    (rescaleFunctor c).map f = f := by
  rw [rescaleFunctor_map, h, sub_self, Int.zero_ediv, zpow_zero, Units.val_one, one_smul]

@[simp]
theorem rescaleFunctor_map_cup :
    (rescaleFunctor c).map (cup : (of 0 : TLCat R δ) ⟶ of 2) = (c : R) • cup := by
  rw [rescaleFunctor_map, show (((2 : ℕ) : ℤ) - (0 : ℕ)) / 2 = 1 from rfl, zpow_one]

@[simp]
theorem rescaleFunctor_map_cap :
    (rescaleFunctor c).map (cap : (of 2 : TLCat R δ) ⟶ of 0) = ((c⁻¹ : Rˣ) : R) • cap := by
  rw [rescaleFunctor_map, show (((0 : ℕ) : ℤ) - (2 : ℕ)) / 2 = -1 from rfl, zpow_neg_one]

instance : (rescaleFunctor (δ := δ) c).Additive where
  map_add {_ _ f g} := smul_add _ f g

instance : (rescaleFunctor (δ := δ) c).Linear R where
  map_smul f r := smul_comm _ r f

@[simp]
theorem rescaleFunctor_map_whiskerRight {X Y : TLCat R δ} (f : X ⟶ Y) (Z : TLCat R δ) :
    (rescaleFunctor c).map (f ▷ Z) = (rescaleFunctor c).map f ▷ Z := by
  rw [rescaleFunctor_map, rescaleFunctor_map, MonoidalLinear.smul_whiskerRight, tensorObj_as,
    tensorObj_as, Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub]

@[simp]
theorem rescaleFunctor_map_whiskerLeft (Z : TLCat R δ) {X Y : TLCat R δ} (f : X ⟶ Y) :
    (rescaleFunctor c).map (Z ◁ f) = Z ◁ (rescaleFunctor c).map f := by
  rw [rescaleFunctor_map, rescaleFunctor_map, MonoidalLinear.whiskerLeft_smul, tensorObj_as,
    tensorObj_as, Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub]

/-- The rescaling functor is strong monoidal. Its unit and tensor comparisons are identities. -/
@[no_expose]
noncomputable instance : (rescaleFunctor (δ := δ) c).Monoidal :=
  -- The functor is the identity on objects by definition, so the comparisons are typed, and the
  -- equations are stated, in the objects themselves.
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (TLCat R δ))
      μIso := fun X Y => Iso.refl (X ⊗ Y)
      μIso_hom_natural_left := fun f Z => (Category.comp_id _).trans
        ((rescaleFunctor_map_whiskerRight c f Z).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun Z f => (Category.comp_id _).trans
        ((rescaleFunctor_map_whiskerLeft c Z f).symm.trans (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (rescaleFunctor c).map (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z)
        rw [rescaleFunctor_map_of_as_eq c (Nat.add_assoc X.as Y.as Z.as)]
        simp
      left_unitality := fun X => by
        change (λ_ X).hom = 𝟙 (𝟙_ (TLCat R δ)) ▷ X ≫ 𝟙 (𝟙_ (TLCat R δ) ⊗ X) ≫
          (rescaleFunctor c).map (λ_ X).hom
        rw [rescaleFunctor_map_of_as_eq c (Nat.zero_add X.as)]
        simp
      right_unitality := fun X => by
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ (TLCat R δ)) ≫ 𝟙 (X ⊗ 𝟙_ (TLCat R δ)) ≫
          (rescaleFunctor c).map (ρ_ X).hom
        rw [rescaleFunctor_map_of_as_eq c (Nat.add_zero X.as)]
        simp }

@[simp]
theorem rescaleFunctor_ε : ε (rescaleFunctor (δ := δ) c) = 𝟙 (𝟙_ (TLCat R δ)) := (rfl)

@[simp]
theorem rescaleFunctor_η : η (rescaleFunctor (δ := δ) c) = 𝟙 (𝟙_ (TLCat R δ)) := (rfl)

@[simp]
theorem rescaleFunctor_μ (X Y : TLCat R δ) : μ (rescaleFunctor c) X Y = 𝟙 (X ⊗ Y) := (rfl)

@[simp]
theorem rescaleFunctor_δ (X Y : TLCat R δ) :
    Functor.OplaxMonoidal.δ (rescaleFunctor c) X Y = 𝟙 (X ⊗ Y) := (rfl)

/-- The rescaling functor preserves tensor powers, and the comparison is the identity. -/
@[simp]
theorem rescaleFunctor_mapTensorPowIso_hom (X : TLCat R δ) (n : ℕ) :
    ((rescaleFunctor c).mapTensorPowIso X n).hom = 𝟙 (tensorPow X n) := by
  induction n with
  | zero => rw [Functor.mapTensorPowIso_zero]; exact rescaleFunctor_η c
  | succ n ih =>
    rw [Functor.mapTensorPowIso_succ_hom, ih, rescaleFunctor_δ]
    -- `tensorPow X (n + 1)` is `X ⊗ tensorPow X n` by definition.
    exact (Category.id_comp _).trans (whiskerLeft_id X (tensorPow X n))

/-! ### Comparison of functors out of the Temperley–Lieb category -/

section Comparison

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Precomposition with the rescaling functor does not change the identification of the value on
`of n` with a tensor power. -/
@[simp]
theorem objIsoTensorPow_rescaleFunctor_comp_hom (F : TLCat R δ ⥤ C) [F.Monoidal] {V : C}
    (e : F.obj (of 1) ≅ V) (n : ℕ) :
    (objIsoTensorPow (rescaleFunctor c ⋙ F) e n).hom = (objIsoTensorPow F e n).hom := by
  have h : (mapObjIso (rescaleFunctor c ⋙ F) n).hom = (mapObjIso F n).hom := by
    rw [mapObjIso_hom, mapObjIso_hom, Functor.mapTensorPowIso_comp, Iso.trans_hom,
      Functor.mapIso_hom, rescaleFunctor_mapTensorPowIso_hom, Functor.comp_map,
      rescaleFunctor_map_of_as_eq c (congrArg TLCat.as (tensorPow_of_one n).symm)]
    exact congrArg (F.map _ ≫ ·) ((congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _))
  rw [objIsoTensorPow_hom, objIsoTensorPow_hom, h]

variable [Preadditive C] [CategoryTheory.Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C]
  {V : C} [P : ExactPairing V V] {F : TLCat R δ ⥤ C} [F.Monoidal] [F.Linear R]
  {e : F.obj (of 1) ≅ V}

/-- If `F` sends the self-duality of one boundary point to that of `V`, then its precomposition with
the rescaling functor sends it to the rescaled self-duality of `V`. -/
theorem rescaleFunctor_comp_sendsSelfDuality (h : SendsSelfDuality F V e) :
    @SendsSelfDuality _ _ _ _ _ _ (of 1) _ (rescaleFunctor c ⋙ F) _ V (P.rescale c) e := by
  have hε : ε (rescaleFunctor c ⋙ F) = ε F := by
    rw [Functor.LaxMonoidal.comp_ε, rescaleFunctor_ε]
    exact (congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  have hη : η (rescaleFunctor c ⋙ F) = η F := by
    rw [Functor.OplaxMonoidal.comp_η, rescaleFunctor_η]
    exact (congrArg (· ≫ η F) (F.map_id _)).trans (Category.id_comp _)
  have hμ : μ (rescaleFunctor c ⋙ F) (of 1) (of 1) = μ F (of 1) (of 1) := by
    rw [Functor.LaxMonoidal.comp_μ, rescaleFunctor_μ]
    exact (congrArg (μ F _ _ ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  have hcup : (rescaleFunctor c).map (η_ (of 1 : TLCat R δ) (of 1)) = (c : R) • η_ _ _ := by
    rw [coevaluation_one]
    exact rescaleFunctor_map_cup c
  have hcap : (rescaleFunctor c).map (ε_ (of 1 : TLCat R δ) (of 1)) =
      ((c⁻¹ : Rˣ) : R) • ε_ _ _ := by
    rw [evaluation_one]
    exact rescaleFunctor_map_cap c
  refine @SendsSelfDuality.mk _ _ _ _ _ _ _ _ _ _ _ (P.rescale c) _ ?_ ?_
  · rw [ExactPairing.rescale_coevaluation, Linear.smul_comp, hε, hμ, Functor.comp_map, hcup,
      F.map_smul, Linear.comp_smul, h.coevaluation]
  · rw [ExactPairing.rescale_evaluation, hη, hμ, Functor.comp_map, hcap, F.map_smul,
      Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, h.evaluation]

variable [F.Additive] {G : TLCat R δ ⥤ C} [G.Monoidal] [G.Additive] [G.Linear R]
  {e' : G.obj (of 1) ≅ V} {c}

/-- **Rescaling a self-duality is precomposition with the rescaling functor**: if `F` sends the
self-duality of one boundary point to that of `V` and `G` sends it to the self-duality of `V`
rescaled by `c`, then `rescaleFunctor c ⋙ F` is monoidally isomorphic to `G`, compatibly with the
identifications of the images of the boundary point with `V`. -/
theorem exists_rescaleFunctor_comp_iso (hF : SendsSelfDuality F V e)
    (hG : @SendsSelfDuality _ _ _ _ _ _ (of 1) _ G _ V (P.rescale c) e') :
    ∃ i : rescaleFunctor c ⋙ F ≅ G, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (of 1) = e.hom ≫ e'.inv := by
  have hF' := rescaleFunctor_comp_sendsSelfDuality c hF
  let := P.rescale c
  have hδ := coevaluation_comp_evaluation_of_sendsSelfDuality G hG
  obtain ⟨i, hi, hi'⟩ := lift_unique R δ V hδ (rescaleFunctor c ⋙ F) e hF'
  obtain ⟨j, hj, hj'⟩ := lift_unique R δ V hδ G e' hG
  refine ⟨i ≪≫ j.symm, by dsimp only [Iso.trans_hom, Iso.symm_hom]; infer_instance, ?_⟩
  have hinv : j.inv.app (of 1) = (liftObjIso R δ V hδ).hom ≫ e'.inv := by
    rw [← cancel_epi (j.hom.app (of 1)), Iso.hom_inv_id_app, hj']
    simp
  rw [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, hi', hinv, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- **The factor between the functors given by a self-duality and by its rescaling.** After the
identification of the values on `of n` and `of m` with tensor powers of `V`, a morphism from `of n`
to `of m` is sent by `G` to `c ^ ((m - n) / 2)` times its image under `F`. -/
theorem objIsoTensorPow_conj_map_of_rescale (hF : SendsSelfDuality F V e)
    (hG : @SendsSelfDuality _ _ _ _ _ _ (of 1) _ G _ V (P.rescale c) e') {n m : ℕ}
    (f : (of n : TLCat R δ) ⟶ of m) :
    (objIsoTensorPow G e' n).inv ≫ G.map f ≫ (objIsoTensorPow G e' m).hom =
      ((c ^ (((m : ℤ) - n) / 2) : Rˣ) : R) •
        ((objIsoTensorPow F e n).inv ≫ F.map f ≫ (objIsoTensorPow F e m).hom) := by
  obtain ⟨i, hi, hi'⟩ := exists_rescaleFunctor_comp_iso hF hG
  have key (k : ℕ) : i.hom.app (of k) ≫ (objIsoTensorPow G e' k).hom =
      (objIsoTensorPow F e k).hom :=
    (app_comp_objIsoTensorPow_hom i.hom (by simp [hi']) k).trans
      (objIsoTensorPow_rescaleFunctor_comp_hom c F e k)
  rw [Iso.inv_comp_eq, ← cancel_epi (i.hom.app (of n)), ← i.hom.naturality_assoc, key,
    reassoc_of% key n, Functor.comp_map, rescaleFunctor_map, F.map_smul, Linear.smul_comp,
    Linear.comp_smul, Iso.hom_inv_id_assoc]

/-- **A self-duality and its rescaling give the same action of the diagram algebra** on the tensor
powers of `V`. -/
theorem tensorPowAlgHom_eq_of_rescale (hF : SendsSelfDuality F V e)
    (hG : @SendsSelfDuality _ _ _ _ _ _ (of 1) _ G _ V (P.rescale c) e') (n : ℕ) :
    tensorPowAlgHom G e' n = tensorPowAlgHom F e n := by
  refine AlgHom.ext fun x => End.ext ?_
  rw [tensorPowAlgHom_asHom, tensorPowAlgHom_asHom, objIsoTensorPow_conj_map_of_rescale hF hG,
    sub_self, Int.zero_ediv, zpow_zero, Units.val_one, one_smul]

end Comparison

end TauCeti.TLCat
