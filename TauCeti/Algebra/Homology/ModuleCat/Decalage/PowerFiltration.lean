/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.FiltrationHomology

/-!
# Filtration by the integer powers of an autoequivalence

Given an autoequivalence `T` of modules and a natural map `s : T ⟶ 𝟭`, form the
filtration with levels `T^n C` and transitions `T^n s` on complexes where `s` is
termwise monic. In the application to invertible ideals, `T` tensors on the right
with the ideal and `s` is multiplication.
-/

public section

open CategoryTheory CategoryTheory.Functor

universe v u

namespace CochainComplex.DecalageFiltration

variable {R : Type u} [CommRing R] (T : ModuleCat.{v} R ≌ ModuleCat.{v} R)

/-- Decompose the next integer power, cancelling with the inverse in negative degrees. -/
noncomputable def powerSuccIso (n : ℤ) :
    (T ^ (n + 1)).functor ≅ T.functor ⋙ (T ^ n).functor := by
  match n with
  | .ofNat 0 => exact T.functor.rightUnitor.symm
  | .ofNat (k + 1) => exact Iso.refl _
  | .negSucc 0 => exact T.unitIso
  | .negSucc (k + 1) =>
    let G := (T.symm.powNat (k + 1)).functor
    exact G.leftUnitor.symm ≪≫ isoWhiskerRight T.unitIso G ≪≫ T.functor.associator T.inverse G

variable (s : T.functor ⟶ 𝟭 _) {C D : CochainComplex (ModuleCat.{v} R) ℤ}
  (hC : ∀ i, Mono (s.app (C.X i))) (hD : ∀ i, Mono (s.app (D.X i)))

/-- The map between consecutive twists, obtained by tensoring the section. -/
noncomputable def powerStep (n : ℤ) : (T ^ (n + 1)).functor ⟶ (T ^ n).functor :=
  (powerSuccIso T n).hom ≫ whiskerRight s (T ^ n).functor ≫ ((T ^ n).functor.leftUnitor).hom

lemma powerStep_app (n : ℤ) (X : ModuleCat.{v} R) :
    (powerStep T s n).app X =
      (powerSuccIso T n).hom.app X ≫ (T ^ n).functor.map (s.app X) := by
  simp [powerStep]

/-- The descending filtration by twists, in all integer degrees. -/
@[expose]
noncomputable def powers : DecalageFiltration.{v} R where
  level n := ((T ^ n).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  step n := ((powerStep T s n).mapHomologicalComplex (ComplexShape.up ℤ)).app C
  injective n i := by
    rw [← ModuleCat.mono_iff_injective, NatTrans.mapHomologicalComplex_app_f, powerStep_app]
    have := hC i
    infer_instance

/-- Functoriality of décalage for the power filtration. -/
@[expose]
noncomputable def powersMap (φ : C ⟶ D) :
    (powers T s hC).decalage ⟶ (powers T s hD).decalage :=
  map (fun n ↦ ((T ^ n).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
    (fun n ↦ ((powerStep T s n).mapHomologicalComplex (ComplexShape.up ℤ)).naturality φ)

lemma quasiIso_powersMap (φ : C ⟶ D) [QuasiIso φ] :
    QuasiIso (powersMap T s hC hD φ) := by
  unfold powersMap
  have h (n : ℤ) :
      QuasiIso (((T ^ n).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
    have : (T ^ n).functor.Additive := (T ^ n).functor.additive_of_preserves_binary_products
    infer_instance
  exact @quasiIso_map R _ (powers T s hC) (powers T s hD) _ _ h

lemma powersMap_f_apply (φ : C ⟶ D) (n : ℤ) (x : (powers T s hC).term n) :
    ((powersMap T s hC hD φ).f n x).val = (T ^ n).functor.map (φ.f n) x.val := by
  unfold powersMap
  erw [map_f_apply]
  rfl

@[simp]
lemma powersMap_id : powersMap T s hC hC (𝟙 C) = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
  erw [powersMap_f_apply, HomologicalComplex.id_f, CategoryTheory.Functor.map_id]
  rfl

lemma powersMap_comp {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (hK : ∀ i, Mono (s.app (K.X i))) (φ : C ⟶ D) (ψ : D ⟶ K) :
    powersMap T s hC hK (φ ≫ ψ) = powersMap T s hC hD φ ≫ powersMap T s hD hK ψ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
  erw [HomologicalComplex.comp_f, ModuleCat.comp_apply, powersMap_f_apply, powersMap_f_apply,
    powersMap_f_apply, HomologicalComplex.comp_f, Functor.map_comp]
  rfl

end CochainComplex.DecalageFiltration
