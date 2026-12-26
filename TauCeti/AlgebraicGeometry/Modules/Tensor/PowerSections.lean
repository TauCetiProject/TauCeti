/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor

/-!
# Functoriality of tensor powers of sections

Sections `e₁, …, eₙ` of a sheaf of modules `L` on a scheme have a product `e₁ ⊗ ⋯ ⊗ eₙ`, a section
of `L^{⊗n}` (`AlgebraicGeometry.Scheme.Modules.tensorPowProdSection`), and a section `e` has the
tensor powers `eⁿ = e ⊗ ⋯ ⊗ e` (`AlgebraicGeometry.Scheme.Modules.tensorPowSection`). This file
shows that they are functorial: for a morphism `φ : L ⟶ M`, the map `φ^{⊗n}` sends `e₁ ⊗ ⋯ ⊗ eₙ` to
`φ e₁ ⊗ ⋯ ⊗ φ eₙ`, and for a morphism of schemes `g`, the canonical comparison
`g^* (L^{⊗n}) ≅ (g^* L)^{⊗n}` sends the pull-back of `e₁ ⊗ ⋯ ⊗ eₙ` to `g^* e₁ ⊗ ⋯ ⊗ g^* eₙ`. The
statements for `eⁿ` are the case of a constant family. On pull-backs of arbitrary sections of
`L^{⊗n}`, this comparison is compatible with composition of morphisms of schemes.

## Main results

* `AlgebraicGeometry.Scheme.Modules.tensorPowMap_app_tensorPowProdSection` and
  `AlgebraicGeometry.Scheme.Modules.tensorPowMap_app_tensorPowSection`:
  `φ^{⊗n} (e₁ ⊗ ⋯ ⊗ eₙ) = φ e₁ ⊗ ⋯ ⊗ φ eₙ` and `φ^{⊗n} (eⁿ) = (φ e)ⁿ`.
* `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowProdSection`,
  `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowSection` and
  `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_hom_app_pullbackSections_tensorPowSection`: the
  comparison `g^* (L^{⊗n}) ≅ (g^* L)^{⊗n}` sends the pull-back of `e₁ ⊗ ⋯ ⊗ eₙ` to
  `g^* e₁ ⊗ ⋯ ⊗ g^* eₙ`, and that of `eⁿ` to `(g^* e)ⁿ`.
* `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_comp_hom_app_pullbackSections`: the comparison for
  a composite `g ≫ f`, on the pull-back of a section, is composed of those for `f` and for `g`.

## References

* R. Hartshorne, *Algebraic Geometry*, II.5, for inverse images and tensor products of sheaves of
  modules.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L M : X.Modules} {U : X.Opens}

/-- **Products of sections are functorial.** The `n`-th tensor power of a morphism `φ : L ⟶ M` of
modules sends the product `e₁ ⊗ ⋯ ⊗ eₙ` of `n` sections to `φ e₁ ⊗ ⋯ ⊗ φ eₙ`. -/
@[simp]
theorem tensorPowMap_app_tensorPowProdSection (φ : L ⟶ M) {n : ℕ} (e : Fin n → Γ(L, U)) :
    Hom.app (TauCeti.tensorPowMap φ n) U (tensorPowProdSection e) =
      tensorPowProdSection fun i ↦ φ.app U (e i) := by
  -- This is the functoriality of pure tensors for the lax monoidal functor of sections over `U`.
  let F := sectionsFunctor U ⋙ ModuleCat.equivalenceSemimoduleCat.functor
  rw [tensorPowProdSection_eq_mapTensorPowMk, tensorPowProdSection_eq_mapTensorPowMk]
  refine (sectionsFunctor_comp_equivalenceSemimoduleCat_map_apply _ _).symm.trans
    ((F.map_tensorPowMap_mapTensorPowMk φ n e).trans (congrArg (F.mapTensorPowMk M n) ?_))
  exact funext fun i ↦ sectionsFunctor_comp_equivalenceSemimoduleCat_map_apply φ (e i)

/-- **Tensor powers of sections are functorial.** The `n`-th tensor power of a morphism `φ : L ⟶ M`
of modules sends the `n`-th tensor power of a section `e` to the `n`-th tensor power of `φ e`: the
case of a constant family of `tensorPowMap_app_tensorPowProdSection`. -/
@[simp]
theorem tensorPowMap_app_tensorPowSection (φ : L ⟶ M) (e : Γ(L, U)) (n : ℕ) :
    Hom.app (TauCeti.tensorPowMap φ n) U (tensorPowSection e n) =
      tensorPowSection (φ.app U e) n := by
  simpa only [tensorPowProdSection_const] using
    tensorPowMap_app_tensorPowProdSection φ fun _ : Fin n ↦ e

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y Z : Scheme.{u}}

/-- **Pull-back of sections commutes with products.** The comparison
`g^* (L^{⊗n}) ≅ (g^* L)^{⊗n}` sends the pull-back of the product `e₁ ⊗ ⋯ ⊗ eₙ` of `n` sections of
`L` over `U`, restricted to an open `V ≤ g ⁻¹ᵁ U`, to the product of the pull-backs of the `eᵢ`
restricted to `V`. -/
theorem mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowProdSection (g : Y ⟶ X)
    (L : X.Modules) {U : X.Opens} (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) {n : ℕ} (e : Fin n → Γ(L, U)) :
    ((pullback g).mapTensorPowIso L n).hom.app V
        (g.pullbackSectionsLE (TauCeti.tensorPow L n) U V hV (tensorPowProdSection e)) =
      tensorPowProdSection fun i ↦ g.pullbackSectionsLE L U V hV (e i) := by
  induction n with
  | zero =>
    -- The empty product is the section `1` of the structure sheaf, whose pull-back is `1`.
    have h := g.pullbackObjUnitIso_hom_app_pullbackSections U (1 : Γ(X, U))
    rw [map_one] at h
    have hn := (pullbackObjUnitIso g).hom.naturality_apply (homOfLE hV)
      (g.pullbackSections (𝟙_ X.Modules) U (1 : Γ(X, U)))
    rw [Functor.mapTensorPowIso_zero, Iso.symm_hom, Functor.Monoidal.εIso_inv, pullback_η,
      tensorPowProdSection_zero, tensorPowProdSection_zero]
    refine (congrArg _ (g.pullbackSectionsLE_apply _ _ _ _ _)).trans (hn.trans ?_)
    rw [h]
    exact map_one (Y.presheaf.map (homOfLE hV).op).hom
  | succ n ih =>
    rw [Functor.mapTensorPowIso_succ_hom, tensorPowProdSection_succ, tensorPowProdSection_succ]
    refine Eq.trans ?_ (congrArg (fun z ↦ tmulRight _ z _) (ih (Fin.tail e)))
    rw [← whiskerLeft_app_tmulRight, ← δ_app_pullbackSectionsLE_tmulRight]
    -- `tensorPow L (n + 1)` is `L ⊗ tensorPow L n` by definition, and the value of a composite of
    -- morphisms of modules on a section is the iterated value.
    rfl

/-- **Pull-back of sections commutes with tensor powers.** The comparison
`g^* (L^{⊗n}) ≅ (g^* L)^{⊗n}` sends the pull-back of the `n`-th tensor power of a section `e` of `L`
over `U`, restricted to an open `V ≤ g ⁻¹ᵁ U`, to the `n`-th tensor power of the pull-back of `e`
restricted to `V`. -/
theorem mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowSection (g : Y ⟶ X) (L : X.Modules)
    {U : X.Opens} (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) (e : Γ(L, U)) (n : ℕ) :
    ((pullback g).mapTensorPowIso L n).hom.app V
        (g.pullbackSectionsLE (TauCeti.tensorPow L n) U V hV (tensorPowSection e n)) =
      tensorPowSection (g.pullbackSectionsLE L U V hV e) n := by
  simpa only [tensorPowProdSection_const] using
    g.mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowProdSection L V hV fun _ : Fin n ↦ e

/-- The comparison `g^* (L^{⊗n}) ≅ (g^* L)^{⊗n}` sends the pull-back of the `n`-th tensor power of a
section `e` of `L` to the `n`-th tensor power of the pull-back of `e`. -/
theorem mapTensorPowIso_hom_app_pullbackSections_tensorPowSection (g : Y ⟶ X) (L : X.Modules)
    {U : X.Opens} (e : Γ(L, U)) (n : ℕ) :
    ((pullback g).mapTensorPowIso L n).hom.app (g ⁻¹ᵁ U)
        (g.pullbackSections _ U (tensorPowSection e n)) =
      tensorPowSection (g.pullbackSections L U e) n := by
  rw [← pullbackSectionsLE_self, mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowSection,
    pullbackSectionsLE_self]

/-- The comparison `(g ≫ f)^* (L^{⊗n}) ≅ ((g ≫ f)^* L)^{⊗n}` on the pull-back of a section `t` of
`L^{⊗n}` is computed by pulling back `t` and applying the comparison first along `f` and then along
`g`, and identifying `g^* f^* L` with `(g ≫ f)^* L`. -/
theorem mapTensorPowIso_comp_hom_app_pullbackSections (g : Z ⟶ Y) (f : Y ⟶ X) (L : X.Modules)
    (n : ℕ) {U : X.Opens} (t : Γ(TauCeti.tensorPow L n, U)) :
    ((pullback (g ≫ f)).mapTensorPowIso L n).hom.app ((g ≫ f) ⁻¹ᵁ U)
        ((g ≫ f).pullbackSections _ U t) =
      (TauCeti.tensorPowMap ((pullbackComp g f).hom.app L) n).app ((g ≫ f) ⁻¹ᵁ U)
        (((pullback g).mapTensorPowIso _ n).hom.app (g ⁻¹ᵁ f ⁻¹ᵁ U)
          (g.pullbackSections _ (f ⁻¹ᵁ U) (((pullback f).mapTensorPowIso L n).hom.app (f ⁻¹ᵁ U)
            (f.pullbackSections _ U t)))) := by
  have h := NatTrans.app_tensorPow_comp_mapTensorPowIso_hom (pullbackComp g f).hom L n
  rw [Functor.mapTensorPowIso_comp, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] at h
  -- The pull-back of `t` along `g ≫ f` is the iterated one, and pull-back along `g` is natural.
  have h₂ : ((pullbackComp g f).hom.app _).app ((g ≫ f) ⁻¹ᵁ U) (g.pullbackSections _ (f ⁻¹ᵁ U)
      (f.pullbackSections _ U t)) = (g ≫ f).pullbackSections (TauCeti.tensorPow L n) U t :=
    (congrArg _ (pullbackSections_comp f _ U g t).symm).trans
      (Iso.modules_inv_hom_id_app_apply ((pullbackComp g f).app _) _ _)
  rw [← h₂, ← pullbackSections_naturality]
  exact congr(($h).app (g ⁻¹ᵁ f ⁻¹ᵁ U) (g.pullbackSections _ _ (f.pullbackSections _ U t)))

end AlgebraicGeometry.Scheme.Hom
