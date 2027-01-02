/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidality of the comparisons of extension of scalars, and uniqueness of tensor transformations

This file has three topics: the comparison isomorphisms of extension of scalars are monoidal, the
monoidal structure is computed on the modules `S ⊗[R] M`, and there is exactly one
monoidal transformation between two base changes of a full fibre functor.

## The comparison isomorphisms are monoidal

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

## The monoidal structure on the modules `S ⊗[R] M`

For a commutative `R`-algebra `S`, the isomorphism `ModuleCat.extendScalarsAlgebraMapIso M`
identifies the extension of scalars of `M` along `algebraMap R S` with `S ⊗[R] M`. Read through it,
the unit comparison `ε` is `s ↦ s ⊗ 1` and the tensor comparison `μ` is
`(s ⊗ m) ⊗ (t ⊗ n) ↦ st ⊗ (m ⊗ n)`.

## Transformations between base changes are unique

Let `J` be a full lax monoidal functor to `R`-modules. A natural transformation from
`J ⋙ extendScalars f` to a functor to `S`-modules is determined by its component at the tensor
unit, composed with the unit map `ε`. Hence a full lax monoidal functor `ω` to `K`-modules,
extended to a commutative `K`-algebra `B`, has exactly one monoidal natural transformation between
its base changes along two `K`-algebra maps `p₁ p₂ : B →ₐ[K] A`. For the inclusion of finitely
generated modules this is the trivial groupoid `Spec B × Spec B` of Tannaka reconstruction over
the base `B`.

## Main results

* Instances of `CategoryTheory.NatTrans.IsMonoidal` for the inverse of
  `ModuleCat.restrictScalarsComp'` and for the forward maps of `ModuleCat.extendScalarsComp`,
  `ModuleCat.extendScalarsComp'`, `ModuleCat.extendScalarsId`, `ModuleCat.extendScalarsId'` and
  `CategoryTheory.Functor.scalarExtensionCompIso`. The forward map of
  `CategoryTheory.Functor.scalarExtensionIsoOfIso F ι R` is monoidal if `ι.hom` is.
* `ModuleCat.δ_extendScalarsComp'_hom_app`, `ModuleCat.δ_extendScalarsId'_hom_app`: the
  comparisons `extendScalarsComp'` and `extendScalarsId'` commute with the comonoidal maps `δ`.
* `ModuleCat.extendScalarsAlgebraMapIso_ε_apply`, `ModuleCat.extendScalarsAlgebraMapIso_μ_tmul`:
  the unit and tensor comparisons of `ModuleCat.extendScalars`, read on the modules `S ⊗[R] M`.
* `CategoryTheory.NatTrans.ext_of_ε_comp_app`: two natural transformations from
  `J ⋙ extendScalars f` to a functor `G` are equal if their components at the tensor unit agree
  after composition with `ε`, for `J` full and lax monoidal.
* `CategoryTheory.Functor.eq_scalarExtensionCompIso_hom_comp_inv`: a natural transformation
  between the base changes of `ω.scalarExtension B` along `p₁` and `p₂` that respects the unit
  maps is the composite of the two comparison isomorphisms with `ω.scalarExtension A`.
* `CategoryTheory.Functor.existsUnique_isMonoidal_scalarExtension`: there is exactly one monoidal
  natural transformation between these two base changes.
* `AlgHom.existsUnique_isMonoidal_scalarExtension_fgModuleCat`: the case of the inclusion of
  finitely generated `K`-modules into all `K`-modules.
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
        (conjugateEquiv_extendScalarsComp_hom f₁₂ f₂₃) _ _ (NatTrans.IsMonoidal.tensor _ _),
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

/-- The unitor `extendScalarsId`, for extension of scalars along the identity, is a monoidal natural
isomorphism. -/
instance {R : Type u} [CommRing R] : NatTrans.IsMonoidal (extendScalarsId.{u} R).hom := by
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

/-- The unitor `extendScalarsId'` is a monoidal natural isomorphism. -/
instance {R : Type u} [CommRing R] {f : R →+* R} (hf : f = RingHom.id R) :
    NatTrans.IsMonoidal (extendScalarsId'.{u} hf).hom := by
  subst hf
  rw [extendScalarsId'_rfl]
  infer_instance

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

section AlgebraMap

open scoped TensorProduct

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The unit comparison of extension of scalars along `algebraMap R S`, read on `S ⊗[R] R`, sends
`s` to `s ⊗ 1`. -/
@[simp↓]
theorem extendScalarsAlgebraMapIso_ε_apply (s : S) :
    (ε (extendScalars (algebraMap R S)) ≫
      (extendScalarsAlgebraMapIso (𝟙_ (ModuleCat.{u} R))).hom) s = s ⊗ₜ[R] (1 : R) := by
  rw [ModuleCat.comp_apply, extendScalars_ε_apply]
  exact extendScalarsAlgebraMapIso_hom_tmul _ s 1

/-- The tensor comparison of extension of scalars along `algebraMap R S`, read on the modules
`S ⊗[R] M`, sends `(s ⊗ m) ⊗ (t ⊗ n)` to `st ⊗ (m ⊗ n)`. -/
@[simp↓]
theorem extendScalarsAlgebraMapIso_μ_tmul (M N : ModuleCat.{u} R) (s t : S) (m : M) (n : N) :
    (((extendScalarsAlgebraMapIso M).inv ⊗ₘ (extendScalarsAlgebraMapIso N).inv) ≫
      μ (extendScalars (algebraMap R S)) M N ≫ (extendScalarsAlgebraMapIso (M ⊗ N)).hom)
        ((s ⊗ₜ[R] m) ⊗ₜ[S] (t ⊗ₜ[R] n)) = (s * t) ⊗ₜ[R] (m ⊗ₜ[R] n) := by
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
  -- The value of `(extendScalars _).obj M` is `S ⊗[R] M` only by unfolding `extendScalars`, which
  -- `rw` does not do when it matches the lemmas below.
  erw [extendScalarsAlgebraMapIso_inv_tmul, extendScalarsAlgebraMapIso_inv_tmul,
    extendScalars_μ_tmul]
  exact extendScalarsAlgebraMapIso_hom_tmul _ _ _

end AlgebraMap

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

namespace CategoryTheory.NatTrans

open ModuleCat
open scoped ChangeOfRings

variable {R S : Type u} [CommRing R] [CommRing S]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Let `J` be a full lax monoidal functor to `R`-modules, let `f : R →+* S` be a morphism of
commutative rings, and let `G` be a functor to `S`-modules. Two natural transformations from
`J ⋙ extendScalars f` to `G` are equal if their components at the tensor unit agree after
composition with the unit map `ε` of `J ⋙ extendScalars f`. -/
theorem ext_of_ε_comp_app {J : C ⥤ ModuleCat.{u} R} [J.LaxMonoidal] [J.Full] {f : R →+* S}
    {G : C ⥤ ModuleCat.{u} S} {τ₁ τ₂ : J ⋙ extendScalars.{u, u, u} f ⟶ G}
    (h : ε (J ⋙ extendScalars.{u, u, u} f) ≫ τ₁.app (𝟙_ C) =
      ε (J ⋙ extendScalars.{u, u, u} f) ≫ τ₂.app (𝟙_ C)) :
    τ₁ = τ₂ := by
  refine NatTrans.ext (funext fun X ↦ ExtendScalars.hom_ext fun m ↦ ?_)
  -- `J.map g` is `a ↦ a ⊗ m` followed by the tensorator and the left unitor. By left unitality
  -- it sends the unit element `ε J 1` to `m`.
  obtain ⟨g, hg⟩ := J.map_surjective
    (ofHom ((TensorProduct.mk R (J.obj (𝟙_ C)) (J.obj X)).flip m) ≫ μ J (𝟙_ C) X ≫
      J.map (λ_ X).hom)
  have hgm : J.map g (ε J (1 : R)) = m := by
    have hl := ConcreteCategory.congr_hom (left_unitality J X)
      (TensorProduct.tmul R (M := 𝟙_ (ModuleCat.{u} R)) (N := J.obj X) (1 : R) m)
    rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul, ModuleCat.comp_apply,
      ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply] at hl
    rw [hg, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.ofHom_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    exact hl.symm
  have he : (J ⋙ extendScalars.{u, u, u} f).map g
      (ε (J ⋙ extendScalars.{u, u, u} f) (1 : S)) = (1 : S) ⊗ₜ[R, f] m := by
    rw [Functor.comp_map, comp_ε, ModuleCat.comp_apply, extendScalars_ε_apply, ← hgm]
    -- `rw` does not find `map_tmul` here: the carrier of `(extendScalars f).obj M` is the tensor
    -- product `S ⊗[R] M` only after unfolding `extendScalars`.
    exact (congrArg _ (ExtendScalars.map_tmul f (ε J) 1 (1 : R))).trans
      (ExtendScalars.map_tmul f (J.map g) 1 (ε J (1 : R)))
  have hu := ConcreteCategory.congr_hom h (1 : S)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hu
  have h₁ := τ₁.naturality_apply g (ε (J ⋙ extendScalars.{u, u, u} f) (1 : S))
  have h₂ := τ₂.naturality_apply g (ε (J ⋙ extendScalars.{u, u, u} f) (1 : S))
  rw [he] at h₁ h₂
  exact h₁.trans ((congrArg (G.map g) hu).trans h₂.symm)

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

variable {K : Type u} [CommRing K] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (ω : C ⥤ ModuleCat.{u} K) [ω.LaxMonoidal] [ω.Full]
  {B A : Type u} [CommRing B] [Algebra K B] [CommRing A] [Algebra K A] (p₁ p₂ : B →ₐ[K] A)

/-- Let `ω` be a full lax monoidal functor to `K`-modules, and let `p₁ p₂ : B →ₐ[K] A` be
morphisms of commutative `K`-algebras. A natural transformation `τ` from the base change of
`ω.scalarExtension B` along `p₁` to its base change along `p₂` with `ε ≫ τ = ε` on the tensor unit
is the comparison isomorphism `scalarExtensionCompIso p₁` to `ω.scalarExtension A`, followed by the
inverse of `scalarExtensionCompIso p₂`. -/
theorem eq_scalarExtensionCompIso_hom_comp_inv
    (τ : ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₁ : B →+* A) ⟶
      ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₂ : B →+* A))
    (hτ : ε (ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₁ : B →+* A)) ≫
        τ.app (𝟙_ C) =
      ε (ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₂ : B →+* A))) :
    τ = (ω.scalarExtensionCompIso p₁).hom ≫ (ω.scalarExtensionCompIso p₂).inv := by
  rw [← Iso.inv_comp_eq]
  refine NatTrans.ext_of_ε_comp_app (J := ω) (f := algebraMap K A) ?_
  have h₁ := NatTrans.IsMonoidal.unit (τ := (ω.scalarExtensionCompIso p₁).inv)
  have h₂ := NatTrans.IsMonoidal.unit (τ := (ω.scalarExtensionCompIso p₂).inv)
  rw [NatTrans.comp_app, ← Category.assoc, h₁, hτ, h₂]

/-- Let `ω` be a full lax monoidal functor to `K`-modules, and let `p₁ p₂ : B →ₐ[K] A` be
morphisms of commutative `K`-algebras. There is exactly one monoidal natural transformation from
the base change of `ω.scalarExtension B` along `p₁` to its base change along `p₂`. -/
theorem existsUnique_isMonoidal_scalarExtension :
    ∃! τ : ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₁ : B →+* A) ⟶
      ω.scalarExtension B ⋙ ModuleCat.extendScalars.{u, u, u} (p₂ : B →+* A),
      NatTrans.IsMonoidal τ :=
  ⟨(ω.scalarExtensionCompIso p₁).hom ≫ (ω.scalarExtensionCompIso p₂).inv, inferInstance,
    fun τ _ ↦ ω.eq_scalarExtensionCompIso_hom_comp_inv p₁ p₂ τ NatTrans.IsMonoidal.unit⟩

end CategoryTheory.Functor

namespace AlgHom

/-- Let `p₁ p₂ : B →ₐ[K] A` be morphisms of commutative algebras over a commutative ring `K`.
The functor `M ↦ B ⊗[K] M` on finitely generated `K`-modules has exactly one monoidal natural
transformation from its base change along `p₁` to its base change along `p₂`. -/
theorem existsUnique_isMonoidal_scalarExtension_fgModuleCat {K : Type u} [CommRing K] {B A : Type u}
    [CommRing B] [Algebra K B] [CommRing A] [Algebra K A] (p₁ p₂ : B →ₐ[K] A) :
    ∃! τ : (ModuleCat.isFG.{u} K).ι.scalarExtension B ⋙
        ModuleCat.extendScalars.{u, u, u} (p₁ : B →+* A) ⟶
      (ModuleCat.isFG.{u} K).ι.scalarExtension B ⋙
        ModuleCat.extendScalars.{u, u, u} (p₂ : B →+* A),
      NatTrans.IsMonoidal τ :=
  (ModuleCat.isFG.{u} K).ι.existsUnique_isMonoidal_scalarExtension p₁ p₂

end AlgHom
