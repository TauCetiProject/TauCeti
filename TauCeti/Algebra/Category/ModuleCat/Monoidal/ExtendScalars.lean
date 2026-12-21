/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

Natural transformations between extension-of-scalars functors that respect the unit maps are
rigid. Let `α β : R →+* S` be morphisms of commutative rings, and let
`τ : extendScalars α ⟶ extendScalars β` be a natural transformation with `ε ≫ τ = ε` on the
tensor unit, for example a monoidal natural transformation (`NatTrans.IsMonoidal.unit`). Then
`τ` fixes every element `1 ⊗ m` (`ModuleCat.extendScalars_natTrans_app_one_tmul`). It exists
only if `α = β` (`ModuleCat.ringHom_eq_of_ε_comp_app`), and then it is the identification of the
two equal functors (`ModuleCat.extendScalars_natTrans_eq_eqToHom`). So ring maps `R →+* S`, as
a discrete category, embed fully faithfully into monoidal functors
`ModuleCat R ⥤ ModuleCat S` with monoidal natural transformations.

## Main results

* `ModuleCat.extendScalars_natTrans_app_one_tmul`: a natural transformation between
  extension-of-scalars functors that respects the unit maps sends `1 ⊗ m` to `1 ⊗ m`.
* `ModuleCat.ringHom_eq_of_ε_comp_app`: a natural transformation from extension of scalars
  along `α` to extension of scalars along `β` that respects the unit maps forces `α = β`.
* `ModuleCat.extendScalars_natTrans_eq_eqToHom`: when `α = β`, it is the canonical
  identification of the two functors.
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

/-- In extension of scalars along `f`, `1 ⊗ (r • m) = f r ⊗ m`. -/
private lemma one_tmul_smul (f : R →+* S) {M : ModuleCat.{u} R} (r : R) (m : M) :
    (1 : S) ⊗ₜ[R, f] (r • m) = f r ⊗ₜ[R, f] m := by
  -- The unit `m ↦ 1 ⊗ m` of the adjunction is `R`-linear.
  have h := ((extendRestrictScalarsAdj.{u, u, u} f).unit.app M).hom.map_smul r m
  exact h.trans ((ExtendScalars.smul_tmul f (f r) 1 m).trans
    (congrArg (fun a : S ↦ a ⊗ₜ[R, f] m) (mul_one (f r))))

/-- The extension of scalars of the map `1 ↦ m` from the tensor unit sends the image `1 ⊗ 1` of
the unit to `1 ⊗ m`. -/
private lemma map_toSpanSingleton_ε (f : R →+* S) (M : ModuleCat.{u} R) (m : M) :
    (extendScalars.{u, u, u} f).map
        (ofHom (LinearMap.toSpanSingleton R M m) : 𝟙_ (ModuleCat.{u} R) ⟶ M)
        (ε (extendScalars.{u, u, u} f) (1 : S)) =
      (1 : S) ⊗ₜ[R, f] m :=
  (congrArg (fun x ↦ (extendScalars.{u, u, u} f).map
      (ofHom (LinearMap.toSpanSingleton R M m) : 𝟙_ (ModuleCat.{u} R) ⟶ M) x)
      (extendScalars_ε_apply f 1)).trans
    ((ExtendScalars.map_tmul f
        (ofHom (LinearMap.toSpanSingleton R M m) : 𝟙_ (ModuleCat.{u} R) ⟶ M) 1 (1 : R)).trans
      (congrArg (fun y : M ↦ (1 : S) ⊗ₜ[R, f] y) (LinearMap.toSpanSingleton_apply_one R _ m)))

/-- A natural transformation between extension-of-scalars functors that respects the unit maps
fixes the elements `1 ⊗ m`. -/
theorem extendScalars_natTrans_app_one_tmul {α β : R →+* S}
    (τ : extendScalars.{u, u, u} α ⟶ extendScalars.{u, u, u} β)
    (hτ : ε (extendScalars.{u, u, u} α) ≫ τ.app (𝟙_ (ModuleCat.{u} R)) =
      ε (extendScalars.{u, u, u} β))
    {M : ModuleCat.{u} R} (m : M) :
    τ.app M ((1 : S) ⊗ₜ[R, α] m) = (1 : S) ⊗ₜ[R, β] m := by
  have hu : τ.app (𝟙_ (ModuleCat.{u} R)) (ε (extendScalars.{u, u, u} α) (1 : S)) =
      ε (extendScalars.{u, u, u} β) (1 : S) :=
    ConcreteCategory.congr_hom hτ (1 : S)
  have hn := ConcreteCategory.congr_hom
    (τ.naturality (ofHom (LinearMap.toSpanSingleton R M m) : 𝟙_ (ModuleCat.{u} R) ⟶ M))
    (ε (extendScalars.{u, u, u} α) (1 : S))
  -- Write `1 ⊗ m` as the image of the unit, apply naturality, and go back on the side of `β`.
  exact (congrArg (fun x ↦ τ.app M x) (map_toSpanSingleton_ε α M m)).symm.trans
    (hn.trans ((congrArg (fun x ↦ (extendScalars.{u, u, u} β).map
      (ofHom (LinearMap.toSpanSingleton R M m) : 𝟙_ (ModuleCat.{u} R) ⟶ M) x) hu).trans
      (map_toSpanSingleton_ε β M m)))

/-- If a natural transformation from extension of scalars along `α` to extension of scalars along
`β` respects the unit maps, then `α = β`. This holds for a monoidal natural transformation, by
`NatTrans.IsMonoidal.unit`. -/
theorem ringHom_eq_of_ε_comp_app {α β : R →+* S}
    (τ : extendScalars.{u, u, u} α ⟶ extendScalars.{u, u, u} β)
    (hτ : ε (extendScalars.{u, u, u} α) ≫ τ.app (𝟙_ (ModuleCat.{u} R)) =
      ε (extendScalars.{u, u, u} β)) : α = β := by
  refine RingHom.ext fun r ↦ ?_
  have hu : ∀ s : S, τ.app (𝟙_ (ModuleCat.{u} R)) (ε (extendScalars.{u, u, u} α) s) =
      ε (extendScalars.{u, u, u} β) s := fun s ↦ ConcreteCategory.congr_hom hτ s
  -- `g` is the endomorphism `1 ↦ r` of the tensor unit, that is multiplication by `r`.
  let g : 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ (ModuleCat.{u} R) :=
    ofHom (LinearMap.toSpanSingleton R (𝟙_ (ModuleCat.{u} R)) (r • (1 : R)))
  have hε : ∀ f : R →+* S, (extendScalars.{u, u, u} f).map g
      (ε (extendScalars.{u, u, u} f) (1 : S)) = ε (extendScalars.{u, u, u} f) (f r) := fun f ↦
    (map_toSpanSingleton_ε f _ _).trans
      ((one_tmul_smul f (M := 𝟙_ (ModuleCat.{u} R)) r (1 : R)).trans
        (extendScalars_ε_apply f (f r)).symm)
  have hn := ConcreteCategory.congr_hom (τ.naturality g)
    (ε (extendScalars.{u, u, u} α) (1 : S))
  have h : ε (extendScalars.{u, u, u} β) (α r) = ε (extendScalars.{u, u, u} β) (β r) :=
    calc ε (extendScalars.{u, u, u} β) (α r)
        = τ.app (𝟙_ (ModuleCat.{u} R)) (ε (extendScalars.{u, u, u} α) (α r)) :=
          (hu (α r)).symm
      _ = τ.app (𝟙_ (ModuleCat.{u} R)) ((extendScalars.{u, u, u} α).map g
            (ε (extendScalars.{u, u, u} α) (1 : S))) := by rw [hε α]
      _ = (extendScalars.{u, u, u} β).map g (τ.app (𝟙_ (ModuleCat.{u} R))
            (ε (extendScalars.{u, u, u} α) (1 : S))) := hn
      _ = (extendScalars.{u, u, u} β).map g (ε (extendScalars.{u, u, u} β) (1 : S)) := by
          rw [hu 1]
      _ = ε (extendScalars.{u, u, u} β) (β r) := hε β
  exact (ConcreteCategory.bijective_of_isIso (ε (extendScalars.{u, u, u} β))).1 h

/-- If `α = β`, a natural transformation from extension of scalars along `α` to extension of
scalars along `β` that respects the unit maps is the identification of the two equal functors. -/
theorem extendScalars_natTrans_eq_eqToHom {α β : R →+* S} (h : α = β)
    (τ : extendScalars.{u, u, u} α ⟶ extendScalars.{u, u, u} β)
    (hτ : ε (extendScalars.{u, u, u} α) ≫ τ.app (𝟙_ (ModuleCat.{u} R)) =
      ε (extendScalars.{u, u, u} β)) :
    τ = eqToHom (congrArg extendScalars.{u, u, u} h) := by
  subst h
  rw [eqToHom_refl]
  refine NatTrans.ext (funext fun M ↦ ExtendScalars.hom_ext fun m ↦ ?_)
  exact (extendScalars_natTrans_app_one_tmul τ hτ m).trans rfl

end ModuleCat
