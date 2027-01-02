/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Stalk
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Pullback of associated sheaves with flat quotient

A flat module over `R` gives a sheaf on `Spec R` with flat stalks. Consequently a short exact
sequence of modules with flat last term gives a short exact sequence of sheaves after pullback
to any scheme over `Spec R`.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {R : CommRingCat.{u}}

/-- A short exact sequence of modules with flat last term gives a short exact sequence of
associated sheaves after pullback along any morphism to the affine scheme. -/
theorem shortExact_map_tilde_comp_pullback_of_flat_X₃ {S : Scheme.{u}} (s : S ⟶ Spec R)
    {K : ShortComplex (ModuleCat.{u} R)} (hK : K.ShortExact) [Module.Flat R K.X₃] :
    (K.map (tilde.functor R ⋙ Scheme.Modules.pullback s)).ShortExact := by
  rw [ShortComplex.map_comp]
  apply Scheme.Modules.shortExact_map_pullback_of_flat_X₃ s (hK.map_of_exact (tilde.functor R))
  intro x
  rw [ShortComplex.map_X₃, tilde.functor_obj]
  exact K.X₃.flat_tilde_stalk (s x)

end AlgebraicGeometry.Scheme.Hom
