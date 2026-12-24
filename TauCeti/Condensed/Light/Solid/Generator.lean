/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.Projective

/-!
# The countable solid product detects maps between locally constant objects

The countable product of discrete coefficients is the compact projective object used in the
light-solid generator construction.  This file records the discrete-source part of its detection
property.  It is the finite-support step needed before handling arbitrary solid sources.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits LightCondensed

namespace TauCeti

variable {R : Type u} [CommRing R]

/-- Maps from the countable solid product detect morphisms between locally constant light modules.

The coordinate projection at `0`, followed by the map sending `1` to a chosen element, supplies a
map from the product for every element of the source module.  Thus the product detects equality of
locally constant morphisms.  This is the discrete-source part of the solid generator argument.
-/
theorem lightSolidPi_hom_ext_locallyConstant {A B : ModuleCat.{u} R}
    {f g : (LightCondMod.LocallyConstant.functor R).obj A ⟶
      (LightCondMod.LocallyConstant.functor R).obj B}
    (h : ∀ k : (lightSolidPi R).obj ⟶
      (LightCondMod.LocallyConstant.functor R).obj A, k ≫ f = k ≫ g) :
    f = g := by
  let F := LightCondMod.LocallyConstant.fullyFaithfulFunctor R
  let f' := F.preimage f
  let g' := F.preimage g
  have hfg : f' = g' := by
    apply ModuleCat.hom_ext
    ext a
    let e : ModuleCat.of R R ⟶ A := ModuleCat.ofHom (LinearMap.toSpanSingleton R A a)
    let k := Pi.π (fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj
      (ModuleCat.of R R)) 0 ≫ (LightCondMod.LocallyConstant.functor R).map e
    let v : (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R) ⟶
        (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) :=
      Pi.lift (fun n ↦ if n = 0 then 𝟙 _ else 0)
    have hf : (LightCondMod.LocallyConstant.functor R).map f' = f := F.map_preimage f
    have hg : (LightCondMod.LocallyConstant.functor R).map g' = g := F.map_preimage g
    let S₀ := LightProfinite.of PUnit.{u + 1}
    let r₀ := ((ModuleCat.of R R).lightLocallyConstantSectionsEquiv S₀).symm
      (LocallyConstant.const _ 1)
    let x₀ := v.hom.app (Opposite.op S₀) r₀
    have hvπ : v ≫ Pi.π (fun _ : ℕ ↦
        (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) 0 = 𝟙 _ := by
      simp [v]
    have hπ : ((Pi.π (fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj
        (ModuleCat.of R R)) 0).hom.app (Opposite.op S₀)).hom x₀ = r₀ := by
      have hx := congrArg (fun q ↦ q.hom.app (Opposite.op S₀) r₀) hvπ
      simpa [x₀] using hx
    let E_B := B.lightLocallyConstantSectionsEquiv S₀
    have hk := congrArg (fun q ↦ E_B (q.hom.app (Opposite.op S₀) x₀)) (h k)
    have hkv := congrArg (fun z ↦ z PUnit.unit) hk
    rw [← hf, ← hg] at hkv
    simpa [k, hπ, e, r₀, E_B, LinearMap.toSpanSingleton_apply,
      ModuleCat.lightLocallyConstantSectionsEquiv_map_apply] using hkv
  simpa only [f', g', F.map_preimage] using
    congrArg (fun z ↦ (LightCondMod.LocallyConstant.functor R).map z) hfg

end TauCeti
