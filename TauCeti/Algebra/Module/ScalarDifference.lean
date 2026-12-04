/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Scalar differences acting on modules

The commutation equation `u + Φ • v = v + Γ • u` gives an equality of scalar differences.
When the actions on `v` have compatible slopes, the same equality annihilates `u - s • v`.

`TauCeti.LinearMap.commutes_with_semilinearMap_iff_linearization_square` compares
intertwining semilinear operators with commuting with their linearizations under
`ModuleCat.extendScalarsHomEquivSemilinearMap`.

## Provenance

Adapted from `src/New/Congruences/Selmer/Untied.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.Selmer.sub_one_smul_eq_of_commute` and
`New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine`.
-/

public section

namespace TauCeti

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]

/-- From the cocycle commutation identity `u + Φ • v = v + Γ • u`, deduce
`(Φ - 1) • v = (Γ - 1) • u`. -/
theorem sub_one_smul_eq_of_cocycle_comm {Φ Γ : A} {u v : V} (h : u + Φ • v = v + Γ • u) :
    (Φ - 1) • v = (Γ - 1) • u := by
  rw [sub_smul, sub_smul, one_smul, one_smul]
  exact sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm _ u, h, add_comm])

/-- If `(Φ - 1) • u = (Γ - 1) • v`, `Γ • v = (1 + s * y) • v`, and either `s = 0` or
`Φ • v = (1 + y) • v`, then `(Φ - 1) • (u - s • v) = 0`. -/
theorem sub_one_smul_sub_smul_eq_zero {O : Type*} [CommSemiring O] [Algebra O A] [Module O V]
    [IsScalarTower O A V] {Φ Γ : A} {u v : V} {s y : O}
    (hrel : (Φ - 1) • u = (Γ - 1) • v) (hΓ : Γ • v = (1 + s * y) • v)
    (hΦ : s = 0 ∨ Φ • v = (1 + y) • v) :
    (Φ - 1) • (u - s • v) = 0 := by
  have hcomm : (Φ - 1) • u = (s * y) • v := by simp [hrel, hΓ, sub_smul, add_smul]
  have hslope : (s * y) • v = s • ((Φ - 1) • v) := by
    rcases hΦ with rfl | hΦ
    · simp
    · simp [hΦ, sub_smul, add_smul, mul_smul]
  rw [smul_sub, hcomm, smul_algebra_smul_comm, hslope, sub_self]


namespace LinearMap

open CategoryTheory
open scoped ChangeOfRings

/-- Linear maps intertwine two `σ`-semilinear maps exactly when the square between their
linearizations under `ModuleCat.extendScalarsHomEquivSemilinearMap` commutes. -/
theorem commutes_with_semilinearMap_iff_linearization_square
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] {σ : R →+* S}
    {M N : ModuleCat.{max w v} R} {P Q : ModuleCat.{max w v} S}
    (f : M →ₗ[R] N) (g : P →ₗ[S] Q) (F : M →ₛₗ[σ] P) (G : N →ₛₗ[σ] Q) :
    (∀ m, g (F m) = G (f m)) ↔
      (ModuleCat.extendScalars σ).map (ModuleCat.ofHom f) ≫
          (ModuleCat.extendScalarsHomEquivSemilinearMap σ N Q).symm G =
        (ModuleCat.extendScalarsHomEquivSemilinearMap σ M P).symm F ≫ ModuleCat.ofHom g := by
  have eval (m : M) :
      ((ModuleCat.extendScalars σ).map (ModuleCat.ofHom f) ≫
          (ModuleCat.extendScalarsHomEquivSemilinearMap σ N Q).symm G) ((1 : S) ⊗ₜ[R,σ] m) =
          G (f m) ∧
        ((ModuleCat.extendScalarsHomEquivSemilinearMap σ M P).symm F ≫
          ModuleCat.ofHom g) ((1 : S) ⊗ₜ[R,σ] m) = g (F m) := by
    have evalLinearization {X : ModuleCat.{max w v} R} {Y : ModuleCat.{max w v} S}
        (H : X →ₛₗ[σ] Y) (x : X) :
        (ModuleCat.extendScalarsHomEquivSemilinearMap σ X Y).symm H ((1 : S) ⊗ₜ[R,σ] x) =
          H x :=
      (ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_tmul σ H 1 x).trans (one_smul S _)
    -- The composites evaluate by `ModuleCat.comp_apply` and `ModuleCat.ExtendScalars.map_tmul`.
    -- These computations are definitional for the displayed tensors.
    exact ⟨evalLinearization G (f m), congrArg g (evalLinearization F m)⟩
  refine ⟨fun h ↦ ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_, fun h m ↦ ?_⟩
  · exact (eval m).1.trans ((h m).symm.trans (eval m).2.symm)
  · have hm := congrArg (fun k : (ModuleCat.extendScalars σ).obj M ⟶ Q ↦ k ((1 : S) ⊗ₜ[R,σ] m)) h
    exact (eval m).2.symm.trans (hm.symm.trans (eval m).1)

end LinearMap

end TauCeti
