/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.CategoryTheory.Monoidal.Tor.Basic

/-!
# `Tor` of a finite product of modules

For a finite family of modules `M i` over a commutative ring `A`, the module `Torₙ(∏ M i, N)`
vanishes exactly when every `Torₙ(M i, N)` does (`ModuleCat.isZero_Tor_pi_iff`). The product of two
modules is `ModuleCat.isZero_Tor_prod`.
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
    have hid : ofHom (LinearMap.single A (fun i ↦ M i) i) ≫ ofHom (LinearMap.proj i) = 𝟙 (M i) := by
      ext x
      simp
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 (F.obj (M i))
        = F.map (ofHom (LinearMap.single A (fun i ↦ M i) i)) ≫
            F.map (ofHom (LinearMap.proj i)) := by
          rw [← F.map_comp, hid, F.map_id]
      _ = 0 := by rw [IsZero.eq_zero_of_tgt h (F.map _), zero_comp]
  · induction ι using Finite.induction_empty_option with
    | @of_equiv α β e ih =>
      exact (ih fun i ↦ h (e i)).of_iso
        (((Tor (ModuleCat.{u} A) n).mapIso
          (LinearEquiv.piCongrLeft A (fun i ↦ M i) e).toModuleIso).app N).symm
    | h_empty =>
      have : Subsingleton (ModuleCat.of A (∀ i, M i)) := inferInstanceAs (Subsingleton (∀ i, M i))
      exact isZero_Tor_of_isZero_left (isZero_of_subsingleton _) N n
    | @h_option α _ ih =>
      exact (isZero_Tor_prod N (h none) (ih fun i ↦ h (some i))).of_iso
        (((Tor (ModuleCat.{u} A) n).mapIso
          (LinearEquiv.piOptionEquivProd A (M := fun i ↦ M i)).toModuleIso).app N)

end ModuleCat
