/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections

/-!
# Pullback of tensor powers of sections

The tensor power comparison sends the pullback of a tensor power of a section to
the corresponding power of its pullback. On arbitrary sections of tensor powers,
the comparison is compatible with composition of morphisms of schemes.

## References

* R. Hartshorne, *Algebraic Geometry*, II.5, for inverse images and tensor products of sheaves of
  modules.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y Z : Scheme.{u}}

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
