/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre

/-!
# Flatness of the twisted ideal sheaf of a flat closed subscheme

Let `X` be flat over a ring `R` and `V(I)` a closed subscheme of `X` flat over `R`. For a line
bundle `E` on `X`, the sheaf `E ⊗ I` of sections of `E` vanishing on `V(I)` is flat over `R`
(`AlgebraicGeometry.Scheme.IdealSheafData.flat_stalk_tensor_sheaf`): it is the kernel of the
surjection of `E` onto its restriction to `V(I)`, and both of these are flat over `R`. This makes
cohomology and base change available for `E ⊗ I`.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Scheme.Modules

variable {X : Scheme.{u}} (I : X.IdealSheafData) (E : X.Modules)
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E] {R : Type u} [CommRing R]
  [X.Over (Spec (.of R))]

/-- If `X` and its closed subscheme `V(I)` are flat over `R`, then the stalks of `E ⊗ I` are flat
over `R` for every line bundle `E` on `X`. -/
theorem flat_stalk_tensor_sheaf [Flat (X ↘ Spec (.of R))]
    [Flat (I.subschemeι ≫ X ↘ Spec (.of R))] (x : X) :
    Module.Flat R ((E ⊗ I.sheaf).presheaf.stalk x) := by
  let : I.subscheme.Over (Spec (.of R)) := ⟨I.subschemeι ≫ X ↘ Spec (.of R)⟩
  have : I.subschemeι.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : Flat (I.subscheme ↘ Spec (.of R)) := ‹Flat (I.subschemeι ≫ _)›
  have hS := I.shortExact_tensor_toPushforwardSubscheme E
  have : IsIso (I.tensorPushforwardSubschemeHom E) :=
    I.isIso_tensorPushforwardSubschemeHom ⟨E, inferInstance, inferInstance⟩
  let e := asIso (I.tensorPushforwardSubschemeHom E)
  have h₁ : (E ⊗ I.sheaf).IsQuasicoherent := inferInstance
  have h₃ : (E ⊗ I.pushforwardSubscheme).IsQuasicoherent :=
    (isQuasicoherent X).prop_of_iso e.symm inferInstance
  -- The outer terms of `hS` are `E ⊗ I` and `E ⊗ i_* 𝒪` only after unfolding `ShortComplex.map`,
  -- which instance search does not do, so their quasi-coherence is passed explicitly.
  refine @flat_stalk_left_of_shortExact _ R _ _ _ hS h₁ h₃ (fun x ↦ ?_) (fun x ↦ ?_) x
  · exact flat_stalk_over_base R (E ⊗ 𝟙_ X.Modules) x
  · have := flat_stalk_pushforward_of_isAffineHom R I.subschemeι
      ((Scheme.Modules.pullback I.subschemeι).obj E) (fun x ↦ flat_stalk_over_base R _ x) x
    -- Stated at the stalks of `X.Modules`, where the base-ring actions are instances.
    let eₓ : (E ⊗ I.pushforwardSubscheme).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
        ((pushforward I.subschemeι).obj ((pullback I.subschemeι).obj E)).presheaf.stalk x :=
      PresheafOfModules.stalkLinearEquivCommRing x ((toPresheafOfModules X).mapIso e)
    exact Module.Flat.of_linearEquiv (eₓ.restrictScalars R)

end AlgebraicGeometry.Scheme.IdealSheafData
