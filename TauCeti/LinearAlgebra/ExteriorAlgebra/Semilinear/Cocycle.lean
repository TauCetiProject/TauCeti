/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Contraction
public import TauCeti.LinearAlgebra.SemilinearPair
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality

/-!
# Cocycle composition and scaling laws for semilinear exterior contraction

This module establishes the 1-cocycle identity for `ExteriorAlgebra.semilinearContraction` under
the twisted pair-map composition `LinearMap.pairComp`, its vanishing on `LinearMap.inr`, the
naturality of `ExteriorAlgebra.semilinearMap` under scalar multiplication, and the weight-1
equivariance of `semilinearContraction` under `ExteriorAlgebra.map (r • LinearMap.id)`.

## Main results

* `ExteriorAlgebra.semilinearContraction_inr`: contraction along `LinearMap.inr R R M` vanishes.
* `ExteriorAlgebra.semilinearMap_snd_pairComp`: functoriality of `semilinearMap` on the module
  component of `LinearMap.pairComp`.
* `ExteriorAlgebra.semilinearContraction_pairComp`: the 1-cocycle chain rule
  `semilinearContraction (ψ.pairComp φ) x =
    semilinearMap (snd ∘ₛₗ ψ) (semilinearContraction φ x) +
      semilinearContraction ψ (semilinearMap (snd ∘ₛₗ φ) x)`.
* `ExteriorAlgebra.semilinearMap_map_smul`: for any `f : M →ₛₗ[a] M'`, `semilinearMap f`
  intertwines `ExteriorAlgebra.map (r • LinearMap.id)` with
  `ExteriorAlgebra.map (a r • LinearMap.id)`.
* `ExteriorAlgebra.semilinearContraction_map_smul`: weight-1 scaling equivariance
  `semilinearContraction φ (ExteriorAlgebra.map (r • LinearMap.id) x) =
    a r • ExteriorAlgebra.map (a r • LinearMap.id) (semilinearContraction φ x)`.

## Provenance

Adapted and generalized from `New.Variety.HodgeTatePair.contractionCocycle` and
`New.Variety.HodgeTatePair.scaleModule_comp_contractionPow` in
`src/Lib/PadicComparison/HodgeTate/Map.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace ExteriorAlgebra

variable {R R' R'' M M' M'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']
  [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [Module R M] [Module R' M'] [Module R'' M'']

/-- Semilinear contraction along `LinearMap.inr R R M` (`m ↦ (0, m)`) vanishes identically. -/
@[simp]
theorem semilinearContraction_inr (x : ExteriorAlgebra R M) :
    semilinearContraction (LinearMap.inr R R M) x = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [semilinearContraction_mul, hx, hy]

/-- Functoriality of `semilinearMap` on the module component of `LinearMap.pairComp`. -/
theorem semilinearMap_snd_pairComp {a : R →+* R'} {b : R' →+* R''} {c : R →+* R''}
    [RingHomCompTriple a b c] (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M')
    (x : ExteriorAlgebra R M) :
    semilinearMap (LinearMap.snd R'' R'' M'' ∘ₛₗ ψ.pairComp (c := c) φ) x =
      semilinearMap (LinearMap.snd R'' R'' M'' ∘ₛₗ ψ)
        (semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x) := by
  rw [LinearMap.snd_comp_pairComp, semilinearMap_comp_apply]

/-- **1-cocycle chain rule for semilinear exterior contraction.** For pair maps
`φ : M →ₛₗ[a] R' × M'` and `ψ : M' →ₛₗ[b] R'' × M''`, contraction along `ψ.pairComp φ`
splits as `semilinearMap (snd ∘ₛₗ ψ) ∘ semilinearContraction φ +
semilinearContraction ψ ∘ semilinearMap (snd ∘ₛₗ φ)`. -/
theorem semilinearContraction_pairComp {a : R →+* R'} {b : R' →+* R''} {c : R →+* R''}
    [RingHomCompTriple a b c] (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M')
    (x : ExteriorAlgebra R M) :
    semilinearContraction (ψ.pairComp (c := c) φ) x =
      semilinearMap (LinearMap.snd R'' R'' M'' ∘ₛₗ ψ) (semilinearContraction φ x) +
        semilinearContraction ψ (semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [map_add]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | mul x y hx hy =>
    simp only [semilinearContraction_mul, semilinearMap_snd_pairComp, map_mul,
      semilinearMap_involute, map_add, hx, hy, mul_add, add_mul]
    abel

/-- For any semilinear map `f : M →ₛₗ[a] M'`, `semilinearMap f` intertwines module scaling
`ExteriorAlgebra.map (r • LinearMap.id)` with `ExteriorAlgebra.map (a r • LinearMap.id)`. -/
@[simp]
theorem semilinearMap_map_smul {a : R →+* R'} (f : M →ₛₗ[a] M') (r : R)
    (x : ExteriorAlgebra R M) :
    semilinearMap f (ExteriorAlgebra.map (r • LinearMap.id) x) =
      ExteriorAlgebra.map (a r • LinearMap.id) (semilinearMap f x) := by
  have h1 : ExteriorAlgebra.map (r • LinearMap.id) x = semilinearMap (r • LinearMap.id) x :=
    congrArg (fun g ↦ g x) (semilinearMap_linearMap (r • LinearMap.id)).symm
  rw [h1, ← semilinearMap_comp_apply, map_semilinearMap]
  congr 2
  ext m
  simp

/-- **Weight-1 scaling equivariance for semilinear exterior contraction.** Precomposing
`semilinearContraction φ` with the exterior algebra endomorphism induced by `m ↦ r • m` equals
postcomposing with `a r • ExteriorAlgebra.map (a r • LinearMap.id)`. -/
@[simp]
theorem semilinearContraction_map_smul {a : R →+* R'} (φ : M →ₛₗ[a] R' × M') (r : R)
    (x : ExteriorAlgebra R M) :
    semilinearContraction φ (ExteriorAlgebra.map (r • LinearMap.id) x) =
      a r • ExteriorAlgebra.map (a r • LinearMap.id) (semilinearContraction φ x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s => simp
  | ι m => simp [Algebra.algebraMap_eq_smul_one]
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂, smul_add]
  | mul x y hx hy =>
    simp only [map_mul, semilinearContraction_mul, semilinearMap_map_smul, hx, hy, map_add,
      ExteriorAlgebra.map_involute, smul_add, mul_smul_comm, smul_mul_assoc]

end ExteriorAlgebra
