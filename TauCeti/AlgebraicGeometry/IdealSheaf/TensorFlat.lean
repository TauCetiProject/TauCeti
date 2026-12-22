/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FlatExact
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
  let N := (Scheme.Modules.pullback I.subschemeι).obj E
  have hS := I.shortExact_tensor_toPushforwardSubscheme E
  let F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨E, inferInstance, inferInstance⟩
  have : IsIso (I.tensorPushforwardSubschemeHom E) :=
    I.isIso_tensorPushforwardSubschemeHom F
  let e := asIso (I.tensorPushforwardSubschemeHom E)
  have h₁ : (E ⊗ I.sheaf).IsQuasicoherent := inferInstance
  have hN (y) := flat_stalk_pushforward_of_isAffineHom R I.subschemeι N
    (fun x ↦ flat_stalk_over_base R N x) y
  have h₃ : (E ⊗ I.pushforwardSubscheme).IsQuasicoherent :=
    (isQuasicoherent X).prop_of_iso e.symm inferInstance
  refine @flat_stalk_left_of_shortExact _ R _ _ _ hS h₁ h₃ (fun x ↦ ?_) (fun x ↦ ?_) x
  · exact flat_stalk_over_base R (E ⊗ 𝟙_ X.Modules) x
  · have := hN x
    exact flat_stalk_of_iso R e.symm x

end AlgebraicGeometry.Scheme.IdealSheafData
