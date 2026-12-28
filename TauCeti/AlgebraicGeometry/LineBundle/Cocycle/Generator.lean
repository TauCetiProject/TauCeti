/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
public import TauCeti.AlgebraicGeometry.Sites.Big.Module

/-!
# Generators of the line bundle of a unit cocycle

Let `f i : X i ⟶ S` be a family of morphisms, `c` a unit cocycle on it, and `M` a quasi-coherent
module on `S` with an isomorphism `e` from its descent datum along `f` to the twist by `c` of the
descent datum of `𝒪_S`; such an `M` is glued from the free lines `𝒪_{X i}` along `c`. Then every
pullback `(f i)^* M` has a canonical free generator `UnitCocycle.generator e i`, the image of `1`,
and over a scheme `Y` with maps `a₁ : Y ⟶ X i₁` and `a₂ : Y ⟶ X i₂` that agree over `S` the
generators restrict to sections related by `s i₁ = c(a₁, a₂) s i₂`.

## Main declarations

* `TauCeti.AlgebraicGeometry.UnitCocycle.generator`: the free generator of `(f i)^* M`.
* `TauCeti.AlgebraicGeometry.UnitCocycle.isIso_unitHomEquivTop_symm_generator`: it is a free
  generator.
* `TauCeti.AlgebraicGeometry.UnitCocycle.bigSectionsRestrictLE_generator`: the transition formula.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Pseudofunctor MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.UnitCocycle

open Descent Scheme.Modules LocallyDiscreteOpToCat

noncomputable section

variable {ι : Type*} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S} {c : UnitCocycle f}

section Inv

variable {M N : QuasicoherentSheaf S}
  (e : (qcohPseudofunctor.toDescentData f).obj M ≅
    c.twist ((qcohPseudofunctor.toDescentData f).obj N))

private theorem modulesPullHom_inv_hom {Y : Scheme.{u}} (q : Y ⟶ S) {i₁ i₂ : ι} (a₁ : Y ⟶ X i₁)
    (a₂ : Y ⟶ X i₂) (h₁ : a₁ ≫ f i₁ = q) (h₂ : a₂ ≫ f i₂ = q) :
    modulesPullHom (e.inv.hom i₁).hom a₁ q q h₁ h₁ =
      globalSectionsSmul _ (c.val a₁ a₂ (h₁.trans h₂.symm)) ≫
        modulesPullHom (e.inv.hom i₂).hom a₂ q q h₂ h₂ :=
  ((modulesPullHom_eq_pullHom ..).trans
    (c.pullHom_hom_eq_globalSectionsSmul_comp N M e.inv q a₁ a₂ h₁ h₂)).trans
      (congrArg (globalSectionsSmul _ _ ≫ ·) (modulesPullHom_eq_pullHom ..).symm)

end Inv

variable {M : QuasicoherentSheaf S}
  (e : (qcohPseudofunctor.toDescentData f).obj M ≅
    c.twist ((qcohPseudofunctor.toDescentData f).obj (𝟙_ (QuasicoherentSheaf S))))

/-- **The generator of a line glued by a unit cocycle.** If the descent datum of `M` along `f` is
the twist by `c` of the descent datum of `𝒪_S`, through `e`, this is the global section of
`(f i)^* M` corresponding to `1` under the component of `e` at `i`. -/
def generator (i : ι) : Γ((pullback (f i)).obj M.obj, ⊤) :=
  -- The tensor unit `𝟙_ S.Modules` is by definition `SheafOfModules.unit S.ringCatSheaf`, whose
  -- global sections are `Γ(S, ⊤)`.
  (e.inv.hom i).hom.app ⊤
    ((f i).pullbackSectionsLE (𝟙_ S.Modules) ⊤ ⊤ (f i).preimage_top.ge
      (show Γ(𝟙_ S.Modules, ⊤) from (1 : Γ(S, ⊤))))

/-- The generator `generator e i` is the image under the component of `e⁻¹` at `i` of the pullback
along `f i` of the global section `1` of `𝒪_S`. -/
lemma generator_def (i : ι) :
    generator e i =
      (e.inv.hom i).hom.app ⊤
        ((f i).pullbackSectionsLE (𝟙_ S.Modules) ⊤ ⊤ (f i).preimage_top.ge
          (show Γ(𝟙_ S.Modules, ⊤) from (1 : Γ(S, ⊤)))) :=
  (rfl)

/-- The section `generator e i` generates `(f i)^* M` freely. -/
theorem isIso_unitHomEquivTop_symm_generator (i : ι) :
    IsIso (C := (X i).Modules)
      (((pullback (f i)).obj M.obj).unitHomEquivTop.symm (generator e i)) := by
  let φ : (pullback (f i)).obj (𝟙_ S.Modules) ⟶ (pullback (f i)).obj M.obj := (e.inv.hom i).hom
  have : IsIso φ := by
    dsimp only [φ]
    rw [← DescentData.isoApp_inv]
    exact ((CategoryTheory.ObjectProperty.ι _).mapIso (DescentData.isoApp e i)).isIso_inv
  rw [generator_def]
  -- `isIso_unitHomEquivTop_symm_one` is about `SheafOfModules.unit S.ringCatSheaf`, which is
  -- `𝟙_ S.Modules` by definition.
  exact isIso_unitHomEquivTop_symm_app φ _
    (isIso_unitHomEquivTop_symm_pullbackSectionsLE (f i) (M := 𝟙_ S.Modules) _
      isIso_unitHomEquivTop_symm_one)

/-- **The transition formula.** Over a scheme `Y` with maps `a₁ : Y ⟶ X i₁` and `a₂ : Y ⟶ X i₂`
agreeing over `S`, the restrictions of the generators satisfy `s i₁ = c(a₁, a₂) s i₂`. -/
theorem bigSectionsRestrictLE_generator {Y : Scheme.{u}} {q : Y ⟶ S} {i₁ i₂ : ι} (a₁ : Y ⟶ X i₁)
    (a₂ : Y ⟶ X i₂) (h₁ : a₁ ≫ f i₁ = q) (h₂ : a₂ ≫ f i₂ = q) :
    bigSectionsRestrictLE M.obj a₁ h₁ ⊤ ⊤ a₁.preimage_top.ge (generator e i₁) =
      c.val a₁ a₂ (h₁.trans h₂.symm) •
        bigSectionsRestrictLE M.obj a₂ h₂ ⊤ ⊤ a₂.preimage_top.ge (generator e i₂) := by
  rw [generator_def, generator_def]
  -- The module underlying `𝟙_ (QuasicoherentSheaf S)` is `𝟙_ S.Modules` by definition.
  exact bigSectionsRestrictLE_app_of_modulesPullHom_eq _ _ a₁ a₂ h₁ h₂ _
    (modulesPullHom_inv_hom e q a₁ a₂ h₁ h₂) _

end

end TauCeti.AlgebraicGeometry.UnitCocycle
