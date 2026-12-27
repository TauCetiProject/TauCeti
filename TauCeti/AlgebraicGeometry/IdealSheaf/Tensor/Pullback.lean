/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# Pullback of the multiplication by an ideal sheaf

Let `I` be an ideal sheaf on a scheme `Y`, `M` an `𝒪_Y`-module and `g : X ⟶ Y` a morphism. The
pullback of the multiplication `M ⊗ I ⟶ M` is the multiplication `g^* M ⊗ g⁻¹I·𝒪_X ⟶ g^* M`, up to
the comparison of `g^* I` with the inverse image ideal sheaf. For flat `g` the comparison is an
isomorphism, so if `M ⊗ I ⟶ M` is a monomorphism, the same holds for `g^* M` and the inverse image
ideal sheaf.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.μ_pullback_map_tensorSheafι`: the compatibility.
* `AlgebraicGeometry.Scheme.IdealSheafData.mono_tensorSheafι_pullback_of_flat`: injectivity of the
  multiplication is stable under flat pullback.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Functor.LaxMonoidal

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (I : Y.IdealSheafData) (g : X ⟶ Y)

/-- The pullback of `M ⊗ I ⟶ M` is `g^* M ⊗ I.comap g ⟶ g^* M`, up to the comparison
`g^* I ⟶ I.comap g`. -/
@[reassoc]
theorem μ_pullback_map_tensorSheafι (M : Y.Modules) :
    μ (Scheme.Modules.pullback g) M I.sheaf ≫ (Scheme.Modules.pullback g).map (I.tensorSheafι M) =
      (Scheme.Modules.pullback g).obj M ◁ I.pullbackSheafHom g ≫
        (I.comap g).tensorSheafι ((Scheme.Modules.pullback g).obj M) := by
  have h : I.pullbackSheafHom g ≫ (I.comap g).sheafιUnit =
      (Scheme.Modules.pullback g).map I.sheafιUnit ≫
        Functor.OplaxMonoidal.η (Scheme.Modules.pullback g) := by
    rw [Scheme.Modules.pullback_η, sheafιUnit_def, sheafιUnit_def]
    exact I.pullbackSheafHom_sheafι g
  rw [tensorSheafι_eq_whiskerLeft_sheafιUnit, tensorSheafι_eq_whiskerLeft_sheafιUnit,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h, Functor.map_comp,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.Monoidal.map_rightUnitor]
  simp

/-- If the multiplication `M ⊗ I ⟶ M` is a monomorphism, then so is the multiplication by the
inverse image ideal sheaf on the pullback of `M` along a flat morphism. -/
theorem mono_tensorSheafι_pullback_of_flat [Flat g] (M : Y.Modules) [Mono (I.tensorSheafι M)] :
    Mono ((I.comap g).tensorSheafι ((Scheme.Modules.pullback g).obj M)) := by
  have : Mono ((Scheme.Modules.pullback g).obj M ◁ I.pullbackSheafHom g ≫
      (I.comap g).tensorSheafι ((Scheme.Modules.pullback g).obj M)) := by
    rw [← μ_pullback_map_tensorSheafι]
    infer_instance
  exact (mono_comp_iff_of_isIso _ _).1 this

end AlgebraicGeometry.Scheme.IdealSheafData
