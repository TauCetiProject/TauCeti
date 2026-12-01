/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality

/-!
# Cocycle composition and scaling laws for semilinear exterior contraction

Given ring homomorphisms `a : R →+* R'` and `b : R' →+* R''` between commutative rings and
semilinear pair maps `φ : M →ₛₗ[a] R' × M'` and `ψ : M' →ₛₗ[b] R'' × M''`, their twisted
composition `ExteriorAlgebra.semilinearPairComp ψ φ : M →ₛₗ[b.comp a] R'' × M''` sends `m` to
`(b (φ m).fst + (ψ (φ m).snd).fst, (ψ (φ m).snd).snd)`, with identity
`ExteriorAlgebra.semilinearPairId R M : M →ₛₗ[RingHom.id R] R × M` sending `m ↦ (0, m)`.

This module establishes the 1-cocycle identity for `ExteriorAlgebra.semilinearContraction` under
`semilinearPairComp`, its vanishing on `semilinearPairId`, and its weight-1 equivariance under
module scaling `ExteriorAlgebra.map (r • LinearMap.id)`.

## Main definitions

* `ExteriorAlgebra.semilinearPairId`, `ExteriorAlgebra.semilinearPairId_apply`: the identity pair
  map `m ↦ (0, m)`.
* `ExteriorAlgebra.semilinearPairComp`, `ExteriorAlgebra.semilinearPairComp_apply_fst`,
  `ExteriorAlgebra.semilinearPairComp_apply_snd`, `ExteriorAlgebra.semilinearPairComp_id`,
  `ExteriorAlgebra.id_semilinearPairComp`, `ExteriorAlgebra.semilinearPairComp_assoc`: twisted
  composition of pair maps `M →ₛₗ[a] R' × M'` and `M' →ₛₗ[b] R'' × M''`, with unit and
  associativity laws.

## Main results

* `ExteriorAlgebra.semilinearContraction_pairId`: contraction along `semilinearPairId` vanishes.
* `ExteriorAlgebra.semilinearMap_snd_pairComp`: functoriality of `semilinearMap` on the module
  component of `semilinearPairComp`.
* `ExteriorAlgebra.semilinearContraction_pairComp`: the 1-cocycle chain rule
  `semilinearContraction (semilinearPairComp ψ φ) x =
    semilinearMap (snd ∘ₛₗ ψ) (semilinearContraction φ x) +
      semilinearContraction ψ (semilinearMap (snd ∘ₛₗ φ) x)`.
* `ExteriorAlgebra.semilinearContraction_comp_map_smul`: weight-1 scaling equivariance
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

section PairComp

variable {R R' R'' R''' M M' M'' M''' : Type*}
  [Semiring R] [Semiring R'] [Semiring R''] [Semiring R''']
  [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid M''] [AddCommMonoid M''']
  [Module R M] [Module R' M'] [Module R'' M''] [Module R''' M''']

/-- The identity pair map `m ↦ (0, m)` from `M` to `R × M`. -/
def semilinearPairId (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    M →ₛₗ[RingHom.id R] R × M :=
  LinearMap.inr R R M

@[simp]
theorem semilinearPairId_apply (m : M) : semilinearPairId R M m = (0, m) := by
  simp [semilinearPairId]

/-- Twisted composition of pair maps `φ : M →ₛₗ[a] R' × M'` and `ψ : M' →ₛₗ[b] R'' × M''`,
sending `m` to `(b (φ m).fst + (ψ (φ m).snd).fst, (ψ (φ m).snd).snd)`. -/
def semilinearPairComp {a : R →+* R'} {b : R' →+* R''}
    (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M') :
    M →ₛₗ[b.comp a] R'' × M'' where
  toFun m := (b (φ m).fst + (ψ (φ m).snd).fst, (ψ (φ m).snd).snd)
  map_add' x y := by
    ext <;> simp only [map_add, Prod.fst_add, Prod.snd_add]
    · abel
  map_smul' r x := by
    ext <;> simp [mul_add]

@[simp]
theorem semilinearPairComp_apply_fst {a : R →+* R'} {b : R' →+* R''}
    (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M') (m : M) :
    (semilinearPairComp ψ φ m).fst = b (φ m).fst + (ψ (φ m).snd).fst := by
  simp [semilinearPairComp]

@[simp]
theorem semilinearPairComp_apply_snd {a : R →+* R'} {b : R' →+* R''}
    (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M') (m : M) :
    (semilinearPairComp ψ φ m).snd = (ψ (φ m).snd).snd := by
  simp [semilinearPairComp]

@[simp]
theorem semilinearPairComp_id {a : R →+* R'} (φ : M →ₛₗ[a] R' × M') :
    semilinearPairComp φ (semilinearPairId R M) = φ := by
  ext m <;> simp

@[simp]
theorem id_semilinearPairComp {a : R →+* R'} (φ : M →ₛₗ[a] R' × M') :
    semilinearPairComp (semilinearPairId R' M') φ = φ := by
  ext m <;> simp

theorem semilinearPairComp_assoc {a : R →+* R'} {b : R' →+* R''} {c : R'' →+* R'''}
    (χ : M'' →ₛₗ[c] R''' × M''') (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M') :
    semilinearPairComp (semilinearPairComp χ ψ) φ =
      semilinearPairComp χ (semilinearPairComp ψ φ) := by
  ext m <;> simp [map_add, add_assoc]

end PairComp

section Cocycle

variable {R R' R'' M M' M'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']
  [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [Module R M] [Module R' M'] [Module R'' M'']

/-- Semilinear contraction along the identity pair map `m ↦ (0, m)` vanishes identically. -/
@[simp]
theorem semilinearContraction_pairId (x : ExteriorAlgebra R M) :
    semilinearContraction (semilinearPairId R M) x = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [semilinearContraction_mul, hx, hy]

/-- Functoriality of `semilinearMap` on the module component of `semilinearPairComp`. -/
theorem semilinearMap_snd_pairComp {a : R →+* R'} {b : R' →+* R''}
    (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M') (x : ExteriorAlgebra R M) :
    semilinearMap (LinearMap.snd R'' R'' M'' ∘ₛₗ semilinearPairComp ψ φ) x =
      semilinearMap (LinearMap.snd R'' R'' M'' ∘ₛₗ ψ)
        (semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

/-- **1-cocycle chain rule for semilinear exterior contraction.** For pair maps
`φ : M →ₛₗ[a] R' × M'` and `ψ : M' →ₛₗ[b] R'' × M''`, contraction along `semilinearPairComp ψ φ`
splits as `semilinearMap (snd ∘ₛₗ ψ) ∘ semilinearContraction φ +
semilinearContraction ψ ∘ semilinearMap (snd ∘ₛₗ φ)`. -/
theorem semilinearContraction_pairComp {a : R →+* R'} {b : R' →+* R''}
    (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M') (x : ExteriorAlgebra R M) :
    semilinearContraction (semilinearPairComp ψ φ) x =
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

/-- **Weight-1 scaling equivariance for semilinear exterior contraction.** Precomposing
`semilinearContraction φ` with the exterior algebra endomorphism induced by `m ↦ r • m` equals
postcomposing with `a r • ExteriorAlgebra.map (a r • LinearMap.id)`. -/
theorem semilinearContraction_comp_map_smul {a : R →+* R'} (φ : M →ₛₗ[a] R' × M') (r : R)
    (x : ExteriorAlgebra R M) :
    semilinearContraction φ (ExteriorAlgebra.map (r • LinearMap.id) x) =
      a r • ExteriorAlgebra.map (a r • LinearMap.id) (semilinearContraction φ x) := by
  have hmap (y : ExteriorAlgebra R M) :
      semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) (ExteriorAlgebra.map (r • LinearMap.id) y) =
        ExteriorAlgebra.map (a r • LinearMap.id)
          (semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ) y) := by
    induction y using ExteriorAlgebra.induction with
    | algebraMap s => simp
    | ι m => simp
    | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
    | mul y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
  induction x using ExteriorAlgebra.induction with
  | algebraMap s => simp
  | ι m => simp [Algebra.algebraMap_eq_smul_one]
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂, smul_add]
  | mul x y hx hy =>
    simp only [map_mul, semilinearContraction_mul, hmap, hx, hy, map_add,
      ExteriorAlgebra.map_involute, smul_add, mul_smul_comm, smul_mul_assoc]

end Cocycle

end ExteriorAlgebra
