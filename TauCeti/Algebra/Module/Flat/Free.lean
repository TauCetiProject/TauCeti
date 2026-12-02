/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.LocalCriterion
import Mathlib.RingTheory.LocalRing.Module

/-!
# Freeness from the closed fibre

`Module.Free.of_free_closed_fibre` combines `Module.Flat.of_flat_quotient_map` with
`Module.free_of_flat_of_isLocalRing` to lift freeness from the closed fibre.
-/

public section

open IsLocalRing

/-- For a local homomorphism `A → B` with `B` Noetherian, a finite `B`-module `N` flat over `A`
is free over `B` if `N ⧸ 𝔪_A N` is free over `B ⧸ 𝔪_A B`. -/
theorem Module.Free.of_free_closed_fibre {A B N : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] [Module.Finite B N] [Module.Flat A N]
    [Module.Free (B ⧸ (maximalIdeal A).map (algebraMap A B))
      (N ⧸ (maximalIdeal A).map (algebraMap A B) • (⊤ : Submodule B N))] :
    Module.Free B N := by
  have hJ : ((maximalIdeal A).map (algebraMap A B)).map (algebraMap B B) ≤
      Ring.jacobson B := by
    simpa only [Algebra.algebraMap_self, Ideal.map_id, ringJacobson_eq_maximalIdeal] using
      map_maximalIdeal_le (algebraMap A B)
  have : Module.Flat B N := Module.Flat.of_flat_quotient_map (R := A) (T := B) hJ
  exact Module.free_of_flat_of_isLocalRing
