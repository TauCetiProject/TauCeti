/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle

/-!
# Triviality of a unit cocycle on one morphism

When global functions on the source come from the base, a twist of the trivial descent
datum is isomorphic to the original only if the cocycle is trivial. This applies to
unit cocycles obtained from kernel characters.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Pseudofunctor Scheme.Modules

namespace TauCeti.AlgebraicGeometry.UnitCocycle

open Descent Pseudofunctor.LocallyDiscreteOpToCat

universe u

variable {S : Scheme.{u}}

section SingleMorphism

variable {Y Z : Scheme.{u}} {g : Z ⟶ Y}

/-- A cocycle on a single morphism is trivial if its twist of the trivial descent datum is
isomorphic to the original datum and all global functions on the source come from the base. -/
theorem val_eq_one_of_iso_twist (c : UnitCocycle (fun _ : Unit ↦ g))
    (p : Y ⟶ S) (hp : Function.Surjective (g ≫ p).appTop)
    (e : c.twist ((qcohPseudofunctor.toDescentData (fun _ : Unit ↦ g)).obj
        (𝟙_ (QuasicoherentSheaf Y))) ≅
      (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ g)).obj (𝟙_ (QuasicoherentSheaf Y)))
    {W : Scheme.{u}} (a b : W ⟶ Z) (h : a ≫ g = b ≫ g) :
    c.val (i₁ := ()) (i₂ := ()) a b h = 1 := by
  let M := (pullback g).obj (𝟙_ Y.Modules)
  have : SheafOfModules.isInvertible Z M :=
    SheafOfModules.isInvertible_pullback g (𝟙_ Y.Modules)
  let i : M ≅ M := qcohDescentDataIsoApp e ()
  obtain ⟨u, hu⟩ := (unitsGlobalSectionsMulEquivAut M).surjective (Aut.of i)
  have hcomp : globalSectionsSmul M u.val = (e.hom.hom ()).hom := by
    rw [← unitsGlobalSectionsMulEquivAut_apply_hom, hu]
    exact qcohDescentDataIsoApp_hom e ()
  obtain ⟨r, hr⟩ := hp u.val
  have hsame : a.appTop u.val = b.appTop u.val := by
    rw [← hr, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Category.assoc,
      ← Category.assoc, h]
  have heq := c.pullHom_hom_eq_globalSectionsSmul_comp
    (𝟙_ (QuasicoherentSheaf Y)) (𝟙_ (QuasicoherentSheaf Y)) e.hom
    (a ≫ g) (i₁ := ()) (i₂ := ()) a b rfl h.symm
  rw [← hcomp] at heq
  -- The underlying module of the quasi-coherent unit is the unit in `Y.Modules`.
  change pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ Y.Modules) (M₂ := 𝟙_ Y.Modules)
      (f₁ := g) (f₂ := g) (globalSectionsSmul ((pullback g).obj (𝟙_ Y.Modules)) u.val)
      a (a ≫ g) (a ≫ g) rfl rfl =
    globalSectionsSmul _ (c.val (i₁ := ()) (i₂ := ()) a b h) ≫
      pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ Y.Modules) (M₂ := 𝟙_ Y.Modules)
        (f₁ := g) (f₂ := g) (globalSectionsSmul ((pullback g).obj (𝟙_ Y.Modules)) u.val)
        b (a ≫ g) (a ≫ g) h.symm h.symm at heq
  rw [pullHom_globalSectionsSmul (M := 𝟙_ Y.Modules) g u.val a (a ≫ g) rfl,
    pullHom_globalSectionsSmul (M := 𝟙_ Y.Modules) g u.val b (a ≫ g) h.symm] at heq
  let N := (pullback (a ≫ g)).obj (𝟙_ Y.Modules)
  -- The twisted comparison is scalar multiplication by the transported cocycle value.
  change globalSectionsSmul N (a.appTop u.val) =
    globalSectionsSmul N (c.val (i₁ := ()) (i₂ := ()) a b h) ≫
      globalSectionsSmul N (b.appTop u.val) at heq
  rw [hsame, ← globalSectionsSmul_mul, mul_comm] at heq
  have : SheafOfModules.isInvertible W N :=
    SheafOfModules.isInvertible_pullback _ _
  have heq' := globalSectionsSmul_injective _ heq
  have hv : IsUnit (b.appTop u.val) := u.isUnit.map b.appTop.hom
  apply hv.mul_right_cancel
  simpa only [one_mul] using heq'.symm

end SingleMorphism

end TauCeti.AlgebraicGeometry.UnitCocycle
