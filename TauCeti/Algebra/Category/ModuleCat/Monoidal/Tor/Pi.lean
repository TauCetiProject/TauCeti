/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import TauCeti.CategoryTheory.Monoidal.Tor.Basic

/-!
# `Tor` of a finite product of modules

For a finite family of modules `M i` over a commutative ring `A`, the module `Torₙ(∏ M i, N)`
vanishes exactly when every `Torₙ(M i, N)` does (`ModuleCat.isZero_Tor_pi_iff`): the product is a
finite coproduct, and `Torₙ(-, N)` preserves coproducts.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace ModuleCat

variable {A : Type u} [CommRing A]

/-- **`Tor` of a finite product**: `Torₙ(∏ M i, N)` vanishes exactly when every `Torₙ(M i, N)`
does. -/
theorem isZero_Tor_pi_iff {ι : Type} [Finite ι] {M : ι → ModuleCat.{u} A} {N : ModuleCat.{u} A}
    {n : ℕ} : IsZero (((Tor (ModuleCat.{u} A) n).obj (of A (∀ i, M i))).obj N) ↔
      ∀ i, IsZero (((Tor (ModuleCat.{u} A) n).obj (M i)).obj N) := by
  classical
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · -- `Torₙ(M i, N)` is a retract of `Torₙ(∏ M i, N)`.
    let F := (Tor (ModuleCat.{u} A) n).flip.obj N
    let r : Retract (M i) (of A (∀ i, M i)) :=
      ⟨ofHom (LinearMap.single A (fun i ↦ M i) i), ofHom (LinearMap.proj i), by ext x; simp⟩
    exact IsZero.of_epi (r.map F).r h
  · -- The product is also the coproduct of the `M i`, which `Torₙ(-, N)` preserves.
    exact (isZero_Tor_of_isColimit (biproduct.isColimit M) N fun i ↦ h i.as).of_iso
      (((Tor (ModuleCat.{u} A) n).mapIso (biproductIsoPi M)).app N).symm

end ModuleCat
