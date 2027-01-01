/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.Algebra.Homology.ModuleCat.PseudoCoherent
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
import TauCeti.Algebra.Homology.LinearHomComplex.KProjective
import TauCeti.Algebra.Homology.LinearHomComplex.Localization
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.RestrictScalars

/-!
# Morphisms out of pseudo-coherent objects commute with localization

Let `A` be a commutative ring, `U` a submonoid of `A`, and `u : J ⟶ J'` a chain map of cochain
complexes of `A`-modules which is a localization at `U` in every degree, with `J` bounded below;
for instance the map from a bounded below complex to its localization at `U`. For every
pseudo-coherent object `K` of `D(A)`, composition with `u` is a localization at `U` on morphisms
in the derived category, `Hom_{D(A)}(K, J) ⟶ Hom_{D(A)}(K, J')`
(`TauCeti.DerivedDeRham.IsPseudoCoherent.isLocalizedModule_rightComp_Q_map`). In other words
`Hom_{D(A)}(K, J)_U = Hom_{D(A)}(K, J_U)`. This is the derived form of the fact that `Hom` out of a
finitely presented module commutes with localization; it is the computation behind the
localization of a dualizing complex (Stacks, Lemma 47.15.6 (0A7G)).

Represent `K` by a bounded above complex `P` of finite free modules. Since `P` is K-projective,
morphisms `K ⟶ J` in `D(A)` are the cohomology in degree `0` of the linear Hom complex
`Hom^•(P, J)` (`TauCeti.linearHomComplexHomologyZeroLinearEquivQ`), and this cohomology commutes
with localization by `TauCeti.isLocalizedModule_homologyMap_linearHomComplexPostcomp`.

Let `B` be a localization of `A` at `U` and `J` a bounded below complex which is pseudo-coherent in
`D(A)`, with localization `J_U = B ⊗_A J`. By the adjunction between extension and restriction of
scalars, morphisms `J_U ⟶ J_U⟦n⟧` in `D(B)` are the morphisms `J ⟶ J_U⟦n⟧` in `D(A)`, the
localization of the morphisms `J ⟶ J⟦n⟧`. Hence if `J` has no nonzero morphisms to `J⟦n⟧`, neither
has `J_U` to `J_U⟦n⟧`
(`TauCeti.DerivedDeRham.IsPseudoCoherent.subsingleton_hom_shift_localization`), and if the
homothety `A ⟶ End_{D(A)}(J)` is bijective, so is the homothety `B ⟶ End_{D(B)}(J_U)`
(`TauCeti.DerivedDeRham.IsPseudoCoherent.bijective_smul_id_localization`).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory HomotopyCategory

universe w v u

namespace TauCeti.DerivedDeRham.IsPseudoCoherent

section

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{v} A)] (U : Submonoid A)

/-- **Morphisms out of a pseudo-coherent object commute with localization.** Let `K` be a
pseudo-coherent object of `D(A)` and `u : J ⟶ J'` a chain map which is a localization at `U` in
every degree, with `J` in degrees `≥ a`. Then composition with `u` is a localization at `U`,
from morphisms `K ⟶ J` to morphisms `K ⟶ J'` in the derived category. -/
theorem isLocalizedModule_rightComp_Q_map {K : DerivedCategory (ModuleCat.{v} A)}
    (hK : IsPseudoCoherent A K) {J J' : CochainComplex (ModuleCat.{v} A) ℤ} (u : J ⟶ J')
    (hu : ∀ q, IsLocalizedModule U (u.f q).hom) (a : ℤ) [J.IsStrictlyGE a] :
    IsLocalizedModule U (Linear.rightComp A K (Q.map u)) := by
  obtain ⟨P, b, hP, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff K).1 hK
  have (i : ℤ) : Projective (P.X i) := by
    have := (hterms i).1
    infer_instance
  have (i : ℤ) : Module.FinitePresentation A (P.X i) := by
    have := (hterms i).1
    have := (hterms i).2
    exact Module.finitePresentation_of_projective _ _
  have := CochainComplex.isKProjective_of_projective P b
  -- Morphisms `Q.obj P ⟶ Q.obj X` are the cohomology in degree `0` of `Hom^•(P, X)`.
  let E := linearHomComplexHomologyZeroLinearEquivQ A P
  have key : Linear.rightComp A (Q.obj P) (Q.map u) =
      (E J').toLinearMap ∘ₗ
        (HomologicalComplex.homologyMap (linearHomComplexPostcomp A P u) 0).hom ∘ₗ
          (E J).symm.toLinearMap := by
    ext f
    obtain ⟨c, rfl⟩ := (E J).surjective f
    simp [E, linearHomComplexHomologyZeroLinearEquivQ_homologyMap_postcomp]
  have := isLocalizedModule_homologyMap_linearHomComplexPostcomp (P := P) U u hu a b 0
  -- Transport along the isomorphism `Q.obj P ≅ K`.
  have hP' : IsLocalizedModule U (Linear.rightComp A (Q.obj P) (Q.map u)) := by
    rw [key]
    infer_instance
  have key' : Linear.rightComp A K (Q.map u) =
      (Linear.homCongr A e (Iso.refl _)).toLinearMap ∘ₗ Linear.rightComp A (Q.obj P) (Q.map u) ∘ₗ
        (Linear.homCongr A e (Iso.refl _)).symm.toLinearMap := by
    ext f
    simp [Linear.homCongr_apply, Linear.homCongr_symm_apply]
  rw [key']
  infer_instance

end

section Localization

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (U : Submonoid A)
  [IsLocalization U B] [HasDerivedCategory.{v} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w} (ModuleCat.{u} B)]

include U

/-- Let `J` be a bounded below complex which is pseudo-coherent in `D(A)`, and `B` a localization
of `A` at `U`. If `J` has no nonzero morphisms to `J⟦n⟧` in `D(A)`, then neither has its
localization `J_U = B ⊗_A J` to `J_U⟦n⟧` in `D(B)`. -/
theorem subsingleton_hom_shift_localization (J : CochainComplex (ModuleCat.{u} A) ℤ) (a : ℤ)
    [J.IsStrictlyGE a] (hK : IsPseudoCoherent A (Q.obj J)) {n : ℤ}
    (hsub : Subsingleton (Q.obj J ⟶ (Q.obj J)⟦n⟧)) :
    Subsingleton (Q.obj (((ModuleCat.extendScalars.{u, u, u}
        (algebraMap A B)).mapHomologicalComplex (.up ℤ)).obj J) ⟶
      (Q.obj (((ModuleCat.extendScalars.{u, u, u}
        (algebraMap A B)).mapHomologicalComplex (.up ℤ)).obj J))⟦n⟧) := by
  have := IsLocalization.flat B U
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap A B)
  let G := ModuleCat.restrictScalars.{u} (algebraMap A B)
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)
  let JU : CochainComplex (ModuleCat.{u} B) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj J
  let JU' : CochainComplex (ModuleCat.{u} A) ℤ := (G.mapHomologicalComplex (.up ℤ)).obj JU
  let u : J ⟶ JU' := (adj.mapHomologicalComplex (.up ℤ)).unit.app J
  -- Morphisms `J ⟶ J_U⟦n⟧` in `D(A)` are the localization of the morphisms `J ⟶ J⟦n⟧`.
  have : J⟦n⟧.IsStrictlyGE (a - n) := J.isStrictlyGE_shift a n (a - n) (by lia)
  have : Subsingleton (Q.obj J ⟶ Q.obj (J⟦n⟧)) :=
    (Iso.homCongr (Iso.refl _) ((Q.commShiftIso n).app J)).subsingleton_congr.2 hsub
  have := hK.isLocalizedModule_rightComp_Q_map U (u⟦n⟧') (fun q ↦ by
      rw [CochainComplex.shiftFunctor_map_f']
      exact HomologicalComplex.isLocalizedModule_extendRestrictScalarsAdj_unit_app_f U J _)
    (a - n)
  have := IsLocalizedModule.subsingleton_of_subsingleton U
    (Linear.rightComp A (Q.obj J) (Q.map (u⟦n⟧')))
  -- By the adjunction, these are the morphisms `J_U ⟶ J_U⟦n⟧` in `D(B)`.
  let ι : G.mapDerivedCategory.obj ((Q.obj JU)⟦n⟧) ≅ Q.obj (JU'⟦n⟧) :=
    (G.mapDerivedCategory.commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (G.mapDerivedCategoryFactors.app JU) ≪≫
      ((Q.commShiftIso n).app JU').symm
  exact ((Iso.homCongr (F.mapDerivedCategoryFactors.app J).symm (Iso.refl _)).trans
    ((adj.mapDerivedCategory.homEquiv _ _).trans (Iso.homCongr (Iso.refl _) ι))).subsingleton

/-- Let `J` be a bounded below complex which is pseudo-coherent in `D(A)`, and `B` a localization
of `A` at `U`. If the homothety `A ⟶ End_{D(A)}(J)` is bijective, then so is the homothety
`B ⟶ End_{D(B)}(J_U)` of its localization `J_U = B ⊗_A J`. -/
theorem bijective_smul_id_localization (J : CochainComplex (ModuleCat.{u} A) ℤ) (a : ℤ)
    [J.IsStrictlyGE a] (hK : IsPseudoCoherent A (Q.obj J))
    (hA : Function.Bijective fun x : A ↦ x • 𝟙 (Q.obj J)) :
    Function.Bijective fun c : B ↦ c • 𝟙 (Q.obj (((ModuleCat.extendScalars.{u, u, u}
      (algebraMap A B)).mapHomologicalComplex (.up ℤ)).obj J)) := by
  have := IsLocalization.flat B U
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap A B)
  let G := ModuleCat.restrictScalars.{u} (algebraMap A B)
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)
  let JU : CochainComplex (ModuleCat.{u} B) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj J
  let JU' : CochainComplex (ModuleCat.{u} A) ℤ := (G.mapHomologicalComplex (.up ℤ)).obj JU
  let u : J ⟶ JU' := (adj.mapHomologicalComplex (.up ℤ)).unit.app J
  let γ : Q.obj JU' ≅ G.mapDerivedCategory.obj (Q.obj JU) :=
    (G.mapDerivedCategoryFactors.app JU).symm
  let θ : Q.obj J ⟶ Q.obj JU' := Q.map u
  have hθ := hK.isLocalizedModule_rightComp_Q_map U u
    (HomologicalComplex.isLocalizedModule_extendRestrictScalarsAdj_unit_app_f U J) a
  -- Under the adjunction, endomorphisms of `J_U` are morphisms `J ⟶ J_U` in `D(A)`.
  let Ψ : (Q.obj JU ⟶ Q.obj JU) → (Q.obj J ⟶ Q.obj JU') :=
    fun g ↦ θ ≫ γ.hom ≫ G.mapDerivedCategory.map g ≫ γ.inv
  have hΨ_apply (g : Q.obj JU ⟶ Q.obj JU) :
      Ψ g = θ ≫ γ.hom ≫ G.mapDerivedCategory.map g ≫ γ.inv := rfl
  let eU : F.mapDerivedCategory.obj (Q.obj J) ≅ Q.obj JU := F.mapDerivedCategoryFactors.app J
  have hΨ : Function.Bijective Ψ := by
    convert ((Iso.homCongr eU.symm (Iso.refl _)).trans
      ((adj.mapDerivedCategory.homEquiv _ _).trans
        (Iso.homCongr (Iso.refl _) γ.symm))).bijective using 1
    funext g
    simp only [Ψ, θ, γ, eU, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_inv,
      Iso.refl_hom, Iso.symm_hom, Category.id_comp, Category.comp_id,
      Adjunction.homEquiv_unit, Adjunction.mapDerivedCategory_unit_app_Q_obj, Iso.app_inv,
      Iso.app_hom, Functor.map_comp, Category.assoc, u, Functor.comp_obj]
    simp only [F, G, JU, ← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]
  have hS (x : A) : G.mapDerivedCategory.map (algebraMap A B x • 𝟙 (Q.obj JU)) = x • 𝟙 _ :=
    (algebraMap A B).restrictScalars_mapDerivedCategory_map_smul_id (Q.obj JU) x
  -- The map `c ↦ Ψ (c • 𝟙)` is `A`-linear, and on `A` it is the localization `θ ∘ -` composed
  -- with the homothety of `J`; so it is the unique isomorphism of localizations.
  let Φ : B →ₗ[A] (Q.obj J ⟶ Q.obj JU') :=
    { toFun c := Ψ (c • 𝟙 _)
      map_add' c c' := by
        simp only [hΨ_apply, add_smul, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' x c := by
        have : (x • c) • 𝟙 (Q.obj JU) = (c • 𝟙 _) ≫ (algebraMap A B x • 𝟙 _) := by
          rw [Algebra.smul_def, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm]
        rw [RingHom.id_apply, hΨ_apply, hΨ_apply, this, Functor.map_comp, hS]
        simp only [Linear.smul_comp, Linear.comp_smul, Category.comp_id] }
  have hΦ : Φ ∘ₗ Algebra.linearMap A B =
      Linear.rightComp A (Q.obj J) θ ∘ₗ LinearMap.toSpanSingleton A _ (𝟙 _) :=
    LinearMap.ext fun x ↦ by simp [Φ, Ψ, hS]
  have : IsLocalizedModule U (Φ ∘ₗ Algebra.linearMap A B) :=
    hΦ ▸ (IsLocalizedModule.comp_iff_of_bijective_right U _ hA).2 hθ
  rw [← hΨ.of_comp_iff']
  exact (IsLocalizedModule.linearEquiv_of_isLocalizedModule_comp U
    (Algebra.linearMap A B) Φ ▸ LinearEquiv.bijective _ : Function.Bijective Φ)

end Localization

end TauCeti.DerivedDeRham.IsPseudoCoherent
