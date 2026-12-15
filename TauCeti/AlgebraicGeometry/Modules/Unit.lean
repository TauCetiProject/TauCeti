/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The structure sheaf as an `𝒪_X`-module

Mathlib's structure sheaf of modules `SheafOfModules.unit X.ringCatSheaf` is an object of
`SheafOfModules X.ringCatSheaf`, whose category structure is not reducibly that of the category
`X.Modules` of `𝒪_X`-modules on a scheme `X`. This file names it as an object of `X.Modules`, so
that morphisms of `X.Modules` out of or into `𝒪_X` compose, and are rewritten, in `X.Modules`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.unit X`: the structure sheaf `𝒪_X` as an object of
  `X.Modules`.
* `AlgebraicGeometry.Scheme.Modules.not_isZero_unit`: on a nonempty scheme, `unit X` is not zero.

Takes up the definition part of the closed [#43025](https://github.com/TauCetiProject/TauCeti/pull/43025).
Credit to its author chrisflav for the earlier work.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The structure sheaf `𝒪_X` as an object of `X.Modules`. Since `X.Modules` is not reducibly
`SheafOfModules X.ringCatSheaf`, morphisms of `X.Modules` out of `𝒪_X`, such as the restriction
`Scheme.IdealSheafData.toPushforwardSubscheme`, are stated with this object to stay well-typed at
reducible transparency, where `rw` and `simp` work. -/
noncomputable abbrev unit (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

open CategoryTheory Limits in
/-- On a nonempty scheme, the structure sheaf `𝒪_X` (the monoidal unit of `X.Modules`) is not a
zero object. -/
theorem not_isZero_unit (X : Scheme.{u}) [Nonempty X] : ¬ IsZero (unit X) := by
  intro h0
  obtain ⟨x⟩ := ‹Nonempty X›
  have heq : (𝟙 (unit X) : unit X ⟶ unit X) = 0 := h0.eq_of_src _ _
  have h10 : (1 : Γ(X, ⊤)) = 0 :=
    congrArg (fun f : unit X ⟶ unit X ↦ f.app ⊤ (1 : Γ(X, ⊤))) heq
  have htop : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  have : Nontrivial Γ(X, ⊤) :=
    @LocallyRingedSpace.component_nontrivial X.toLocallyRingedSpace ⊤ htop
  exact one_ne_zero h10

/-- The restriction maps of `𝒪_X`, viewed as a module over itself, are those of the structure
sheaf. -/
@[simp]
lemma presheaf_unit_map_apply {X : Scheme.{u}} {U U' : X.Opens} (i : U ⟶ U') (s : Γ(X, U')) :
    (unit X).presheaf.map i.op s = X.presheaf.map i.op s :=
  rfl

end AlgebraicGeometry.Scheme.Modules
