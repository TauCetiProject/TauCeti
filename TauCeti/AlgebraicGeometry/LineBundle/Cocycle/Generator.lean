/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
public import TauCeti.AlgebraicGeometry.LineBundle.GeneratingSection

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

section Component

variable {M N : QuasicoherentSheaf S}
  (e : (qcohPseudofunctor.toDescentData f).obj M ≅
    c.twist ((qcohPseudofunctor.toDescentData f).obj N))

-- The component at `i` of the inverse of `e`, as an isomorphism of modules.
private def component (i : ι) : (pullback (f i)).obj N.obj ≅ (pullback (f i)).obj M.obj where
  hom := (e.inv.hom i).hom
  inv := (e.hom.hom i).hom
  hom_inv_id := congrArg (fun φ ↦ (φ.hom i).hom) e.inv_hom_id
  inv_hom_id := congrArg (fun φ ↦ (φ.hom i).hom) e.hom_inv_id

private theorem modulesPullHom_component {Y : Scheme.{u}} (q : Y ⟶ S) {i₁ i₂ : ι} (a₁ : Y ⟶ X i₁)
    (a₂ : Y ⟶ X i₂) (h₁ : a₁ ≫ f i₁ = q) (h₂ : a₂ ≫ f i₂ = q) :
    modulesPullHom (component e i₁).hom a₁ q q h₁ h₁ =
      globalSectionsSmul _ (c.val a₁ a₂ (h₁.trans h₂.symm)) ≫
        modulesPullHom (component e i₂).hom a₂ q q h₂ h₂ :=
  ((modulesPullHom_eq_pullHom ..).trans
    (c.pullHom_hom_eq_globalSectionsSmul_comp N M e.inv q a₁ a₂ h₁ h₂)).trans
      (congrArg (globalSectionsSmul _ _ ≫ ·) (modulesPullHom_eq_pullHom ..).symm)

end Component

-- Restrictions of values of two morphisms of modules differing by a function after restriction.
private theorem bigSectionsRestrictLE_app_of_modulesPullHom_eq {U₁ U₂ Y : Scheme.{u}}
    {g₁ : U₁ ⟶ S} {g₂ : U₂ ⟶ S} {M N : S.Modules} (ψ₁ : (pullback g₁).obj N ⟶ (pullback g₁).obj M)
    (ψ₂ : (pullback g₂).obj N ⟶ (pullback g₂).obj M) {q : Y ⟶ S} (a₁ : Y ⟶ U₁) (a₂ : Y ⟶ U₂)
    (h₁ : a₁ ≫ g₁ = q) (h₂ : a₂ ≫ g₂ = q) (r : Γ(Y, ⊤))
    (h : modulesPullHom ψ₁ a₁ q q h₁ h₁ =
      globalSectionsSmul _ r ≫ modulesPullHom ψ₂ a₂ q q h₂ h₂) (s : Γ(N, ⊤)) :
    M.bigSectionsRestrictLE a₁ h₁ ⊤ ⊤ a₁.preimage_top.ge
        (ψ₁.app ⊤ (g₁.pullbackSectionsLE N ⊤ ⊤ g₁.preimage_top.ge s)) =
      r • M.bigSectionsRestrictLE a₂ h₂ ⊤ ⊤ a₂.preimage_top.ge
        (ψ₂.app ⊤ (g₂.pullbackSectionsLE N ⊤ ⊤ g₂.preimage_top.ge s)) := by
  rw [bigSectionsRestrictLE_app_pullbackSectionsLE, bigSectionsRestrictLE_app_pullbackSectionsLE,
    h, Hom.comp_app, ConcreteCategory.comp_apply, globalSectionsSmul_app_top_apply, Hom.app_smul]

variable {M : QuasicoherentSheaf S}
  (e : (qcohPseudofunctor.toDescentData f).obj M ≅
    c.twist ((qcohPseudofunctor.toDescentData f).obj (𝟙_ (QuasicoherentSheaf S))))

/-- **The generator of a line glued by a unit cocycle.** If the descent datum of `M` along `f` is
the twist by `c` of the descent datum of `𝒪_S`, through `e`, this is the global section of
`(f i)^* M` corresponding to `1` under the component of `e` at `i`. -/
def generator (i : ι) : Γ((pullback (f i)).obj M.obj, ⊤) :=
  (component e i).hom.app ⊤
    ((f i).pullbackSectionsLE (𝟙_ S.Modules) ⊤ ⊤ (f i).preimage_top.ge
      (show Γ(𝟙_ S.Modules, ⊤) from (1 : Γ(S, ⊤))))

/-- The section `generator e i` generates `(f i)^* M` freely. -/
theorem isIso_unitHomEquivTop_symm_generator (i : ι) :
    IsIso (C := (X i).Modules)
      (((pullback (f i)).obj M.obj).unitHomEquivTop.symm (generator e i)) := by
  have := isIso_unitHomEquivTop_symm_pullbackSectionsLE (f i) (M := 𝟙_ S.Modules) _
    (hs := isIso_unitHomEquivTop_symm_one)
  exact isIso_unitHomEquivTop_symm_app (component e i).hom _

/-- **The transition formula.** Over a scheme `Y` with maps `a₁ : Y ⟶ X i₁` and `a₂ : Y ⟶ X i₂`
agreeing over `S`, the restrictions of the generators satisfy `s i₁ = c(a₁, a₂) s i₂`. -/
theorem bigSectionsRestrictLE_generator {Y : Scheme.{u}} {q : Y ⟶ S} {i₁ i₂ : ι} (a₁ : Y ⟶ X i₁)
    (a₂ : Y ⟶ X i₂) (h₁ : a₁ ≫ f i₁ = q) (h₂ : a₂ ≫ f i₂ = q) :
    bigSectionsRestrictLE M.obj a₁ h₁ ⊤ ⊤ a₁.preimage_top.ge (generator e i₁) =
      c.val a₁ a₂ (h₁.trans h₂.symm) •
        bigSectionsRestrictLE M.obj a₂ h₂ ⊤ ⊤ a₂.preimage_top.ge (generator e i₂) :=
  bigSectionsRestrictLE_app_of_modulesPullHom_eq _ _ a₁ a₂ h₁ h₂ _
    (modulesPullHom_component e q a₁ a₂ h₁ h₂) _

end

end TauCeti.AlgebraicGeometry.UnitCocycle
