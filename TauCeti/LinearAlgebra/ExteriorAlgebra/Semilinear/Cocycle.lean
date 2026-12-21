/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Contraction
public import TauCeti.LinearAlgebra.LinearMap.SemilinearPair
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Cocycle composition law for semilinear exterior contraction

This module establishes the 1-cocycle identity for `ExteriorAlgebra.semilinearContraction` under
the twisted pair-map composition `LinearMap.pairComp`.

## Main results

* `ExteriorAlgebra.semilinearMap_snd_pairComp`: functoriality of `semilinearMap` on the module
  component of `LinearMap.pairComp`.
* `ExteriorAlgebra.semilinearContraction_pairComp`: the 1-cocycle chain rule
  `semilinearContraction (ψ.pairComp φ) x =
    semilinearMap (snd ∘ₛₗ ψ) (semilinearContraction φ x) +
      semilinearContraction ψ (semilinearMap (snd ∘ₛₗ φ) x)`.

## Provenance

Adapted and generalized from `New.Variety.HodgeTatePair.contractionCocycle` in
`src/Lib/PadicComparison/HodgeTate/Map.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace ExteriorAlgebra

variable {R R' R'' M M' M'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']
  [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [Module R M] [Module R' M'] [Module R'' M'']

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

variable {a : R →+* R'}

/-- If the scalar component is the image of a functional on the source, contract
by this functional before applying the semilinear map on the vector component. -/
theorem semilinearContraction_eq_semilinearMap_contractLeft (φ : M →ₛₗ[a] R' × M')
    (d : Module.Dual R M) (h : ∀ m, (φ m).1 = a (d m)) (x : ExteriorAlgebra R M) :
    semilinearContraction φ x =
      semilinearMap (LinearMap.snd R' R' M' ∘ₛₗ φ)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d x) := by
  let f := LinearMap.snd R' R' M' ∘ₛₗ φ
  let ψ := LinearMap.inr R' R' M' ∘ₛₗ f
  let g := d.prod LinearMap.id
  have he : ψ.pairComp (c := a) g = φ := by
    ext m <;> simp [ψ, f, g, h]
  have hg : semilinearContraction g x =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d x := by
    rw [semilinearContraction_apply, semilinearMap_linearMap, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, contractLeft_map, ← AlgHom.comp_apply, map_comp_map]
    change ExteriorAlgebra.map (LinearMap.id (R := R) (M := M)) _ = _
    rw [map_id]
    rfl
  rw [← he, semilinearContraction_pairComp, hg, semilinearContraction_inr_comp,
    add_zero, he]
  rfl

end ExteriorAlgebra
