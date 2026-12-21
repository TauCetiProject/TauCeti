/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The composition and unit isomorphisms of extension of scalars are monoidal

For morphisms of commutative rings `f₁₂ : R₁ →+* R₂` and `f₂₃ : R₂ →+* R₃`, Mathlib's
`ModuleCat.extendScalarsComp f₁₂ f₂₃` identifies extension of scalars along `f₂₃.comp f₁₂` with
the composite of the two extensions of scalars. This file shows that it is a monoidal natural
isomorphism for the monoidal structures of `ModuleCat.extendScalars`
(`Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction`). Its conjugate along the
extension–restriction adjunctions is the composition isomorphism of restriction of scalars
(`ModuleCat.conjugateEquiv_extendScalarsComp_hom`), which is monoidal for the induced lax
monoidal structures; the oplax tensor comparisons, inverse to the tensor comparisons, transfer
along conjugation (`CategoryTheory.Adjunction.app_tensor_comp_δ_of_conjugateEquiv`).

The same holds for the variant `ModuleCat.extendScalarsComp'` along a ring morphism only
propositionally equal to a composite, and hence for the comparison isomorphisms
`CategoryTheory.Functor.scalarExtensionCompIso` and
`CategoryTheory.Functor.scalarExtensionIsoOfIso` of scalar extensions of lax monoidal
module-valued functors (`TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp`). In terms of the
comonoidal maps `δ`, this is `ModuleCat.δ_extendScalarsComp'_hom_app`.

The unitor `ModuleCat.extendScalarsId'`, identifying extension of scalars along a ring morphism
propositionally equal to the identity with the identity functor, is also a monoidal natural
isomorphism, with the `δ`-form `ModuleCat.δ_extendScalarsId'_hom_app`.

A natural endomorphism of a composite `J ⋙ extendScalars f` that respects the unit maps is the
identity, when `J` is a full lax monoidal functor to `R`-modules whose unit map is an isomorphism
(`ModuleCat.natTrans_comp_extendScalars_eq_id`). Hence a full fibre functor `ω` to `K`-modules
with invertible unit map, extended to a commutative `K`-algebra `B`, has exactly one monoidal
natural transformation between its base changes along two `K`-algebra maps `p₁ p₂ : B →ₐ[K] A`
(`CategoryTheory.Functor.existsUnique_isMonoidal_scalarExtension`). For the inclusion of finitely
generated modules this is the trivial groupoid `Spec B × Spec B` of Tannaka reconstruction over
the base `B` (`FGModuleCat.existsUnique_isMonoidal_scalarExtension`).

## Main results

* `ModuleCat.natTrans_comp_extendScalars_eq_id`: a natural endomorphism of `J ⋙ extendScalars f`
  that respects the unit maps is the identity, for `J` full with invertible unit map.
* `CategoryTheory.Functor.eq_scalarExtensionCompIso_hom_comp_inv`: a natural transformation
  between the base changes of `ω.scalarExtension B` along `p₁` and `p₂` that respects the unit
  maps is the composite of the two comparison isomorphisms with `ω.scalarExtension A`.
* `CategoryTheory.Functor.existsUnique_isMonoidal_scalarExtension`: there is exactly one monoidal
  natural transformation between these two base changes.
* `FGModuleCat.existsUnique_isMonoidal_scalarExtension`: the case of the inclusion of finitely
  generated `K`-modules into all `K`-modules.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u u₁ u₂ v₁ v₂

namespace ModuleCat

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
  (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (f₁₃ : R₁ →+* R₃) (h : f₁₃ = f₂₃.comp f₁₂)

/-- The comparison of restriction of scalars along a composite with the composite of restrictions
of scalars is compatible with their lax monoidal structures. -/
instance : NatTrans.IsMonoidal (restrictScalarsComp'.{u} f₁₂ f₂₃ f₁₃ h).inv where
  unit := by
    ext
    subst h
    simp only [restrictScalarsComp'_inv_app, Functor.comp_obj]
    -- `restrictScalars_η` is stated in `dsimp%` normal form, which `rw` cannot match here.
    erw [restrictScalars_η, restrictScalars_η, restrictScalars_η]
    rw [RingHom.comp_apply]
  tensor M N := by
    refine MonoidalCategory.tensor_ext fun m n ↦ ?_
    subst h
    have h₁ := restrictScalars_μ_tmul f₁₂ _ _ m n
    have h₂ := restrictScalars_μ_tmul f₂₃ M N m n
    have h₃ := restrictScalars_μ_tmul (f₂₃.comp f₁₂) M N m n
    dsimp at h₁ h₂ h₃ ⊢
    rw [h₁]
    exact h₂.trans h₃.symm

/-- The composition isomorphism of extension of scalars is a monoidal natural isomorphism. -/
instance : NatTrans.IsMonoidal (extendScalarsComp.{u} f₁₂ f₂₃).hom :=
  NatTrans.IsMonoidal.of_tensor _ fun M N ↦ by
    rw [← cancel_mono (δ (extendScalars f₁₂ ⋙ extendScalars f₂₃) M N), Category.assoc,
      Category.assoc, Adjunction.app_tensor_comp_δ_of_conjugateEquiv _ _
        (conjugateEquiv_extendScalarsComp_hom f₁₂ f₂₃),
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- `extendScalarsComp'` is a monoidal natural isomorphism. -/
instance : NatTrans.IsMonoidal (extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom := by
  subst h
  rw [extendScalarsComp'_rfl]
  infer_instance

/-- `extendScalarsComp'` commutes with the comonoidal structure maps `δ` of extension of scalars:
this is its monoidality, in terms of `δ`. -/
@[reassoc]
theorem δ_extendScalarsComp'_hom_app (M N : ModuleCat.{u} R₁) :
    δ (extendScalars.{u, u, u} f₁₃) M N ≫
        ((extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom.app M ⊗ₘ
          (extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom.app N) =
      (extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom.app (M ⊗ N) ≫
        (extendScalars f₂₃).map (δ (extendScalars f₁₂) M N) ≫
          δ (extendScalars f₂₃) ((extendScalars f₁₂).obj M) ((extendScalars f₁₂).obj N) := by
  rw [NatTrans.IsMonoidal.δ_comp_tensorHom_app, Functor.OplaxMonoidal.comp_δ]

/-- The unitor `extendScalarsId'` is a monoidal natural isomorphism. -/
instance {R : Type u} [CommRing R] {f : R →+* R} (hf : f = RingHom.id R) :
    NatTrans.IsMonoidal (extendScalarsId'.{u} hf).hom := by
  subst hf
  simp only [extendScalarsId'_rfl]
  refine NatTrans.IsMonoidal.of_oplax _ ?_ fun M N ↦ ?_
  · ext r
    -- `erw`: the element `1 ⊗ₜ r` is typed in extension of scalars along `RingHom.id R`, while
    -- the evaluation lemmas are stated through `f.toAlgebra`; the two agree up to unfolding.
    erw [ConcreteCategory.comp_apply, extendScalarsId_hom_app_one_tmul]
    let := (RingHom.id R).toAlgebra
    exact ((ConcreteCategory.congr_hom (extendScalars_η (RingHom.id R)) _).trans
      ((TensorProduct.AlgebraTensorModule.rid_tmul R r (1 : R)).trans (mul_one r))).symm
  · ext t
    induction t using TensorProduct.inductionOn with
    | tmul m n =>
      -- `erw` for the same reason as above.
      erw [ConcreteCategory.comp_apply, extendScalarsId_hom_app_one_tmul,
        ConcreteCategory.comp_apply, extendScalars_δ_tmul, MonoidalCategory.tensorHom_tmul,
        extendScalarsId_hom_app_one_tmul, extendScalarsId_hom_app_one_tmul]
    | add t t' ht ht' =>
      erw [TensorProduct.tmul_add, map_add, map_add, ht, ht']

/-- The unitor `extendScalarsId'` commutes with the comonoidal structure maps `δ` of extension of
scalars. -/
@[reassoc]
theorem δ_extendScalarsId'_hom_app {R : Type u} [CommRing R] {f : R →+* R}
    (hf : f = RingHom.id R) (M N : ModuleCat.{u} R) :
    δ (extendScalars.{u, u, u} f) M N ≫
        ((extendScalarsId' hf).hom.app M ⊗ₘ (extendScalarsId' hf).hom.app N) =
      (extendScalarsId' hf).hom.app (M ⊗ N) := by
  rw [NatTrans.IsMonoidal.δ_comp_tensorHom_app]
  exact Category.comp_id _

end ModuleCat

namespace CategoryTheory.Functor

variable {K : Type u} [CommRing K] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- `scalarExtensionCompIso` is a monoidal natural isomorphism. -/
instance (ω : C ⥤ ModuleCat.{u} K) [ω.LaxMonoidal] {R S : Type u} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (f : R →ₐ[K] S) :
    NatTrans.IsMonoidal (ω.scalarExtensionCompIso f).hom := by
  rw [scalarExtensionCompIso_hom]
  infer_instance

/-- `scalarExtensionIsoOfIso` is a monoidal natural isomorphism. -/
instance {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    {ω : C ⥤ ModuleCat.{u} K} [ω.LaxMonoidal] {ω' : D ⥤ ModuleCat.{u} K} [ω'.LaxMonoidal]
    (ι : F ⋙ ω' ≅ ω) [NatTrans.IsMonoidal ι.hom] (R : Type u) [CommRing R] [Algebra K R] :
    NatTrans.IsMonoidal (scalarExtensionIsoOfIso F ι R).hom := by
  rw [scalarExtensionIsoOfIso_hom]
  infer_instance

end CategoryTheory.Functor

namespace ModuleCat

open scoped ChangeOfRings

variable {R S : Type u} [CommRing R] [CommRing S]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The unit map of a composite `J ⋙ extendScalars f` sends `1` to `1 ⊗ ε J 1`. -/
private lemma ε_comp_extendScalars_apply_one (J : C ⥤ ModuleCat.{u} R) [J.LaxMonoidal]
    (f : R →+* S) :
    ε (J ⋙ extendScalars.{u, u, u} f) (1 : S) = (1 : S) ⊗ₜ[R, f] (ε J (1 : R)) :=
  (ConcreteCategory.congr_hom (comp_ε J (extendScalars.{u, u, u} f)) (1 : S)).trans
    ((congrArg (fun x ↦ (extendScalars.{u, u, u} f).map (ε J) x)
      (extendScalars_ε_apply f 1)).trans
      (ExtendScalars.map_tmul f (ε J) 1 (1 : R)))

/-- Let `J` be a full lax monoidal functor to `R`-modules whose unit map `ε J` is an isomorphism,
and let `f : R →+* S` be a morphism of commutative rings. A natural endomorphism `τ` of
`J ⋙ extendScalars f` with `ε ≫ τ = ε` on the tensor unit is the identity. This holds for a
monoidal natural transformation, by `NatTrans.IsMonoidal.unit`. -/
theorem natTrans_comp_extendScalars_eq_id {J : C ⥤ ModuleCat.{u} R} [J.LaxMonoidal]
    [IsIso (ε J)] [J.Full] {f : R →+* S}
    (τ : J ⋙ extendScalars.{u, u, u} f ⟶ J ⋙ extendScalars.{u, u, u} f)
    (hτ : ε (J ⋙ extendScalars.{u, u, u} f) ≫ τ.app (𝟙_ C) =
      ε (J ⋙ extendScalars.{u, u, u} f)) :
    τ = 𝟙 _ := by
  refine NatTrans.ext (funext fun X ↦ ExtendScalars.hom_ext fun m ↦ ?_)
  -- `g` is a morphism from the tensor unit whose image sends the unit element `ε J 1` to `m`.
  obtain ⟨g, hg⟩ := J.map_surjective
    (inv (ε J) ≫ ofHom (LinearMap.toSpanSingleton R (J.obj X) m))
  have hg' : ε J ≫ J.map g = ofHom (LinearMap.toSpanSingleton R (J.obj X) m) := by
    rw [hg, IsIso.hom_inv_id_assoc]
  have hgm : J.map g (ε J (1 : R)) = m :=
    (ConcreteCategory.congr_hom hg' (1 : R)).trans (LinearMap.toSpanSingleton_apply_one R _ m)
  have he : (extendScalars.{u, u, u} f).map (J.map g)
      (ε (J ⋙ extendScalars.{u, u, u} f) (1 : S)) = (1 : S) ⊗ₜ[R, f] m :=
    (congrArg (fun x ↦ (extendScalars.{u, u, u} f).map (J.map g) x)
      (ε_comp_extendScalars_apply_one J f)).trans
      ((ExtendScalars.map_tmul f (J.map g) 1 (ε J (1 : R))).trans
        (congrArg (fun y : J.obj X ↦ (1 : S) ⊗ₜ[R, f] y) hgm))
  have hu : τ.app (𝟙_ C) (ε (J ⋙ extendScalars.{u, u, u} f) (1 : S)) =
      ε (J ⋙ extendScalars.{u, u, u} f) (1 : S) := ConcreteCategory.congr_hom hτ (1 : S)
  have hn := ConcreteCategory.congr_hom (τ.naturality g)
    (ε (J ⋙ extendScalars.{u, u, u} f) (1 : S))
  -- Write `1 ⊗ m` as the image of the unit element and apply naturality. The last `rfl`
  -- evaluates the identity transformation at `1 ⊗ m`.
  exact (congrArg (fun x ↦ τ.app X x) he).symm.trans
    (hn.trans ((congrArg (fun x ↦ (extendScalars.{u, u, u} f).map (J.map g) x) hu).trans
      (he.trans rfl)))

end ModuleCat

namespace CategoryTheory.Functor

variable {K : Type u} [CommRing K] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (ω : C ⥤ ModuleCat.{u} K) [ω.LaxMonoidal] [IsIso (ε ω)] [ω.Full]
  {B A : Type u} [CommRing B] [Algebra K B] [CommRing A] [Algebra K A] (p₁ p₂ : B →ₐ[K] A)

/-- Let `ω` be a full lax monoidal functor to `K`-modules whose unit map `ε ω` is an isomorphism,
and let `p₁ p₂ : B →ₐ[K] A` be morphisms of commutative `K`-algebras. A natural transformation
`τ` from the base change of `ω.scalarExtension B` along `p₁` to its base change along `p₂` with
`ε ≫ τ = ε` on the tensor unit is the composite of the comparison isomorphisms
`scalarExtensionCompIso` with `ω.scalarExtension A`. -/
theorem eq_scalarExtensionCompIso_hom_comp_inv
    (τ : ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₁ : B →+* A) ⟶
      ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₂ : B →+* A))
    (hτ : ε (ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₁ : B →+* A)) ≫
        τ.app (𝟙_ C) =
      ε (ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₂ : B →+* A))) :
    τ = (ω.scalarExtensionCompIso p₁).hom ≫ (ω.scalarExtensionCompIso p₂).inv := by
  have h₁ := NatTrans.IsMonoidal.unit (τ := (ω.scalarExtensionCompIso p₁).inv)
  have h₂ := NatTrans.IsMonoidal.unit (τ := (ω.scalarExtensionCompIso p₂).hom)
  have h : (ω.scalarExtensionCompIso p₁).inv ≫ τ ≫ (ω.scalarExtensionCompIso p₂).hom = 𝟙 _ :=
    ModuleCat.natTrans_comp_extendScalars_eq_id (J := ω) (f := algebraMap K A) _ (by
      rw [NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, h₁, ← Category.assoc, hτ, h₂])
  exact (Iso.eq_comp_inv _).mpr (((Iso.inv_comp_eq _).mp h).trans (Category.comp_id _))

/-- Let `ω` be a full lax monoidal functor to `K`-modules whose unit map `ε ω` is an isomorphism,
and let `p₁ p₂ : B →ₐ[K] A` be morphisms of commutative `K`-algebras. There is exactly one
monoidal natural transformation from the base change of `ω.scalarExtension B` along `p₁` to its
base change along `p₂`. -/
theorem existsUnique_isMonoidal_scalarExtension :
    ∃! τ : ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₁ : B →+* A) ⟶
      ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₂ : B →+* A),
      NatTrans.IsMonoidal τ :=
  ⟨(ω.scalarExtensionCompIso p₁).hom ≫ (ω.scalarExtensionCompIso p₂).inv, inferInstance,
    fun τ _ ↦ ω.eq_scalarExtensionCompIso_hom_comp_inv p₁ p₂ τ NatTrans.IsMonoidal.unit⟩

end CategoryTheory.Functor

namespace FGModuleCat

/-- Let `p₁ p₂ : B →ₐ[K] A` be morphisms of commutative algebras over a commutative ring `K`.
The functor `M ↦ B ⊗[K] M` on finitely generated `K`-modules has exactly one monoidal natural
transformation from its base change along `p₁` to its base change along `p₂`. -/
theorem existsUnique_isMonoidal_scalarExtension {K : Type u} [CommRing K] {B A : Type u}
    [CommRing B] [Algebra K B] [CommRing A] [Algebra K A] (p₁ p₂ : B →ₐ[K] A) :
    ∃! τ : (ModuleCat.isFG.{u} K).ι.scalarExtension B ⋙
        ModuleCat.extendScalars.{u, u, u} (p₁ : B →+* A) ⟶
      (ModuleCat.isFG.{u} K).ι.scalarExtension B ⋙
        ModuleCat.extendScalars.{u, u, u} (p₂ : B →+* A),
      NatTrans.IsMonoidal τ :=
  (ModuleCat.isFG.{u} K).ι.existsUnique_isMonoidal_scalarExtension p₁ p₂

end FGModuleCat
