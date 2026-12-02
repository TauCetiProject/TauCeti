/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-!
# Twisted composition of semilinear pair maps

Given ring homomorphisms `a : R →+* R'`, `b : R' →+* R''`, and `c : R →+* R''` with
`[RingHomCompTriple a b c]` and semilinear maps `φ : M →ₛₗ[a] R' × M'` and
`ψ : M' →ₛₗ[b] R'' × M''`, their twisted composition
`LinearMap.pairComp ψ φ : M →ₛₗ[c] R'' × M''` sends `m` to
`(b (φ m).fst + (ψ (φ m).snd).fst, (ψ (φ m).snd).snd)`, with identity `LinearMap.inr R R M`
sending `m ↦ (0, m)`.

This composition is the module-map component of morphisms of Hodge–Tate pairs `(S, M)` and
underlies the 1-cocycle law for semilinear contraction on exterior algebras.

## Main definitions

* `LinearMap.pairComp`: twisted composition of pair maps `M →ₛₗ[a] R' × M'` and
  `M' →ₛₗ[b] R'' × M''`.

## Main results

* `LinearMap.pairComp_apply_fst`, `LinearMap.pairComp_apply_snd`: scalar and module components
  of `ψ.pairComp φ`.
* `LinearMap.snd_comp_pairComp`: the module component of `ψ.pairComp φ` is
  `(LinearMap.snd ∘ₛₗ ψ) ∘ₛₗ (LinearMap.snd ∘ₛₗ φ)`.
* `LinearMap.pairComp_inr`, `LinearMap.inr_pairComp`, `LinearMap.pairComp_assoc`: unit and
  associativity laws for `LinearMap.pairComp` with unit `LinearMap.inr`.

## Provenance

Adapted and generalized from the morphism composition law of `New.Variety.HodgeTatePair` in
`src/Lib/PadicComparison/HodgeTate/Map.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace LinearMap

variable {R R' R'' R''' M M' M'' M''' : Type*}
  [Semiring R] [Semiring R'] [Semiring R''] [Semiring R''']
  [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid M''] [AddCommMonoid M''']
  [Module R M] [Module R' M'] [Module R'' M''] [Module R''' M''']

/-- Twisted composition of pair maps `φ : M →ₛₗ[a] R' × M'` and `ψ : M' →ₛₗ[b] R'' × M''`
along `[RingHomCompTriple a b c]`, sending `m` to
`(b (φ m).fst + (ψ (φ m).snd).fst, (ψ (φ m).snd).snd)`. -/
def pairComp {a : R →+* R'} {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c]
    (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M') :
    M →ₛₗ[c] R'' × M'' where
  toFun m := (b (φ m).fst + (ψ (φ m).snd).fst, (ψ (φ m).snd).snd)
  map_add' x y := by
    ext <;> simp only [map_add, Prod.fst_add, Prod.snd_add]
    · ac_rfl
  map_smul' r x := by
    ext <;> simp [RingHomCompTriple.comp_apply, mul_add]

@[simp]
theorem pairComp_apply_fst {a : R →+* R'} {b : R' →+* R''} {c : R →+* R''}
    [RingHomCompTriple a b c] (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M') (m : M) :
    ((ψ.pairComp (c := c) φ) m).fst = b (φ m).fst + (ψ (φ m).snd).fst := by
  simp [pairComp]

@[simp]
theorem pairComp_apply_snd {a : R →+* R'} {b : R' →+* R''} {c : R →+* R''}
    [RingHomCompTriple a b c] (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M') (m : M) :
    ((ψ.pairComp (c := c) φ) m).snd = (ψ (φ m).snd).snd := by
  simp [pairComp]

/-- The module component of `ψ.pairComp φ` is the composition of the module components of `ψ` and
`φ`. -/
@[simp]
theorem snd_comp_pairComp {a : R →+* R'} {b : R' →+* R''} {c : R →+* R''}
    [RingHomCompTriple a b c] (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M') :
    LinearMap.snd R'' R'' M'' ∘ₛₗ ψ.pairComp (c := c) φ =
      (LinearMap.snd R'' R'' M'' ∘ₛₗ ψ) ∘ₛₗ (LinearMap.snd R' R' M' ∘ₛₗ φ) := by
  ext m
  simp

/-- `LinearMap.inr R R M` is a right unit for `LinearMap.pairComp`. -/
@[simp]
theorem pairComp_inr {a : R →+* R'} (φ : M →ₛₗ[a] R' × M') :
    φ.pairComp (LinearMap.inr R R M) = φ := by
  ext m <;> simp

/-- `LinearMap.inr R' R' M'` is a left unit for `LinearMap.pairComp`. -/
@[simp]
theorem inr_pairComp {a : R →+* R'} (φ : M →ₛₗ[a] R' × M') :
    (LinearMap.inr R' R' M').pairComp φ = φ := by
  ext m <;> simp

/-- `LinearMap.pairComp` is associative for compatible `RingHomCompTriple` instances. -/
@[simp]
theorem pairComp_assoc {a : R →+* R'} {b : R' →+* R''} {c : R'' →+* R'''}
    {ab : R →+* R''} {bc : R' →+* R'''} {abc : R →+* R'''}
    [RingHomCompTriple a b ab] [RingHomCompTriple b c bc]
    [RingHomCompTriple ab c abc] [RingHomCompTriple a bc abc]
    (χ : M'' →ₛₗ[c] R''' × M''') (ψ : M' →ₛₗ[b] R'' × M'') (φ : M →ₛₗ[a] R' × M') :
    (χ.pairComp (c := bc) ψ).pairComp (c := abc) φ =
      χ.pairComp (c := abc) (ψ.pairComp (c := ab) φ) := by
  ext m <;> simp [map_add, add_assoc]

end LinearMap
