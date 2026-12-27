/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.DegreeOne
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Exterior powers of morphisms to finite locally free sheaves

For a morphism `p : E ⟶ Q` from an `𝒪_X`-module to a finite locally free sheaf, the exterior power
`⋀ᵏ p : ⋀ᵏ E ⟶ ⋀ᵏ Q` has as target the `k`-th exterior power of `Q` as a finite locally free sheaf
(`AlgebraicGeometry.Scheme.Modules.Hom.exteriorPowerFiniteLocallyFree`). It is an epimorphism when
`p` is one and `E` is quasi-coherent, and over an affine open its kernel is computed on sections
(`AlgebraicGeometry.Scheme.Modules.Hom.ker_appₗ_exteriorPowerFiniteLocallyFree`). For `k = 1` it
is `p`, through `⋀¹ E ≅ E` and `⋀¹ Q ≅ Q`
(`exteriorPowerFiniteLocallyFree_one_comp_exteriorPowerOneIso_hom`).
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {E : X.Modules} {Q : FiniteLocallyFreeSheaf X} (p : E ⟶ Q.obj)

variable (k : ℕ) in
/-- The exterior power `⋀ᵏ E ⟶ ⋀ᵏ Q` of a morphism `E ⟶ Q` to a finite locally free sheaf, with
target the `k`-th exterior power of `Q` as a finite locally free sheaf. -/
def exteriorPowerFiniteLocallyFree :
    (exteriorPower k).obj E ⟶ ((FiniteLocallyFreeSheaf.exteriorPower X k).obj Q).obj :=
  (exteriorPower k).map p ≫
    eqToHom (FiniteLocallyFreeSheaf.exteriorPower_obj_obj k Q).symm

theorem exteriorPowerFiniteLocallyFree_def (k : ℕ) :
    p.exteriorPowerFiniteLocallyFree k =
      (exteriorPower k).map p ≫
        eqToHom (FiniteLocallyFreeSheaf.exteriorPower_obj_obj k Q).symm :=
  (rfl)

/-- The exterior power of a morphism to a finite locally free sheaf is natural in the target: for
`g : Q ⟶ Q'`, the composite of `⋀ᵏ p` with `⋀ᵏ g` is `⋀ᵏ (p ≫ g)`. -/
@[reassoc]
theorem exteriorPowerFiniteLocallyFree_comp_exteriorPower_map_hom {Q' : FiniteLocallyFreeSheaf X}
    (g : Q ⟶ Q') (k : ℕ) :
    p.exteriorPowerFiniteLocallyFree k ≫ ((FiniteLocallyFreeSheaf.exteriorPower X k).map g).hom =
      (p ≫ g.hom).exteriorPowerFiniteLocallyFree k := by
  rw [exteriorPowerFiniteLocallyFree_def, exteriorPowerFiniteLocallyFree_def,
    FiniteLocallyFreeSheaf.exteriorPower_map_hom, Functor.map_comp, Category.assoc, Category.assoc]
  -- `X.Modules` is the category of modules over `X.sheaf` only after unfolding `Scheme.sheaf`, so
  -- the transports are cancelled by a term rather than by `simp`.
  exact congrArg (_ ≫ ·) ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _))

private theorem comp_eqToHom_comp_eqToIso_trans_hom {C : Type*} [Category* C] {A B B' D : C}
    (f : A ⟶ B) (h : B' = B) (i : B ≅ D) :
    (f ≫ eqToHom h.symm) ≫ (eqToIso h ≪≫ i).hom = f ≫ i.hom := by
  subst h
  simp

/-- For a morphism `p : E ⟶ Q` to a finite locally free sheaf, `⋀¹ p` is `p`, through
`⋀¹ E ≅ E` and `⋀¹ Q ≅ Q`. -/
@[reassoc]
theorem exteriorPowerFiniteLocallyFree_one_comp_exteriorPowerOneIso_hom :
    p.exteriorPowerFiniteLocallyFree 1 ≫
        (eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj 1 Q) ≪≫
          Q.obj.exteriorPowerOneIso).hom =
      E.exteriorPowerOneIso.hom ≫ p := by
  rw [exteriorPowerFiniteLocallyFree_def]
  exact (comp_eqToHom_comp_eqToIso_trans_hom _ _ _).trans (exteriorPowerOneIso_hom_naturality p)

variable [E.IsQuasicoherent]

instance epi_exteriorPowerFiniteLocallyFree [Epi p] (k : ℕ) :
    Epi (p.exteriorPowerFiniteLocallyFree k) := by
  rw [exteriorPowerFiniteLocallyFree_def]
  infer_instance

/-- Over an affine open `U`, the kernel of `⋀ᵏ p` is the kernel of the exterior power of `p` on
sections. -/
theorem ker_appₗ_exteriorPowerFiniteLocallyFree (k : ℕ) (U : X.affineOpens) :
    LinearMap.ker ((p.exteriorPowerFiniteLocallyFree k).appₗ U.val) =
      (LinearMap.ker (exteriorPower.map k (p.appₗ U.val))).map
        (E.exteriorPowerSectionsEquiv U.property k).toLinearMap := by
  let e : (exteriorPower k).obj Q.obj ≅ ((FiniteLocallyFreeSheaf.exteriorPower X k).obj Q).obj :=
    eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj k Q).symm
  have hdef : p.exteriorPowerFiniteLocallyFree k = (exteriorPower k).map p ≫ e.hom :=
    p.exteriorPowerFiniteLocallyFree_def k
  have he : LinearMap.ker (e.hom.appₗ U.val) = ⊥ := LinearMap.ker_eq_bot.2 fun x y hxy ↦
    (sectionsLinearEquiv e U.val).injective <| by
      simpa only [appₗ_apply, sectionsLinearEquiv_apply] using hxy
  rw [hdef, appₗ_comp, LinearMap.ker_comp_of_ker_eq_bot _ he,
    ← Submodule.map_comap_eq_of_surjective (E.exteriorPowerSectionsEquiv U.property k).surjective
      (LinearMap.ker (((exteriorPower k).map p).appₗ U.val))]
  -- both sides are now images under the identification of `⋀ᵏ Γ(E, U)` with `Γ(⋀ᵏ E, U)`
  refine congrArg _ ?_
  rw [← LinearEquiv.ker_comp (Q.obj.exteriorPowerSectionsEquiv U.property k),
    ← E.appₗ_exteriorPower_map_comp p U.property k, LinearMap.ker_comp]

end AlgebraicGeometry.Scheme.Modules.Hom
