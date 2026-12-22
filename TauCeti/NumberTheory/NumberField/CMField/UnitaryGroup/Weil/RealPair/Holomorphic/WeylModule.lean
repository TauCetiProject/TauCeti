/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair.Holomorphic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Highest.Cyclic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight

/-!
# Holomorphic coefficients on the image of a Weyl module

Let `E` be a CM field with a CM type `Φ`, let `s` be a sign vector on `n`, and let the second group
of the real Weil action `ω_∞` be the definite group `G_∞(1) = U(N)^Φ`. Let `f` be a linear map from
a Weyl module of `U(N)^Φ` to Fock vectors that intertwines the action `z ↦ ρ_{μ,e}(z)` with
`ω_∞(1, ·)`. The Weyl module is irreducible, so if `f v` has holomorphic coefficients of weight `u`
(`TauCeti.holomorphicVectors`) for one nonzero `v`, then so has every `f ξ`. In applications `v` is
a highest vector, whose image is often the only one known explicitly.

## Main results

* `TauCeti.apply_mem_holomorphicVectors_of_ne_zero`: holomorphy propagates from any nonzero vector
  to the whole Weyl module.
* `TauCeti.apply_mem_holomorphicVectors_of_highestVector`: the case of a highest vector.

## Attribution

Adapted from `New.Rows.mem_holomorphicData_of_highestVector` in
`src/Lib/Weil/DualPair/HolomorphicData.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
intertwining property is stated through complex conjugation of coordinate vectors and the
representation `z ↦ ρ_{μ,e}(conj z)`, and only the highest vector is considered; here it is stated
directly for `z ↦ ρ_{μ,e}(z)`, and the vector is any nonzero vector.
-/

public section
noncomputable section

open NumberField Matrix

namespace TauCeti

open Fock DualWeylModule

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n : Type*} [Fintype n] [DecidableEq n] {Φ : CMType E} {s : n → ℤˣ}
  {γ γ' : InfinitePlace E → ℤ} {o : n → ℤ} {u : InfinitePlace E → n → ℤ}

/-- **Propagation from a nonzero vector.** Let `f` be a linear map from the Weyl module of
`U(N)^Φ` with diagrams `μ` to Fock vectors, intertwining `z ↦ ρ_{μ,e}(z)`, the dual of the weight
representation `z ↦ ρ_{μ,e}(conj z)`, with `ω_∞(1, ·)`. If `f v` has holomorphic coefficients of
weight `u` for one nonzero `v`, so has every `f ξ`. -/
theorem apply_mem_holomorphicVectors_of_ne_zero {N : ℕ}
    {μ : InfinitePlace E → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT N (μ τ))]
    {e : InfinitePlace E → ℤ}
    (f : ((∀ τ, BoundedSSYT N (μ τ)) → ℂ) →ₗ[ℂ]
      FockSpace (blockSign (InfinitePlace E) (pairSigns (1 : Fin N → ℤˣ) s)))
    (hf : ∀ (y : infiniteAdelicUnitaryGroup E (1 : Fin N → ℤˣ)) (ξ),
      f ((prodSchurRep (N := fun _ ↦ N) μ e fun τ ↦ (Φ.unitaryAt τ 1 y : GL (Fin N) ℂ)).val *ᵥ ξ) =
        realPairWeil Φ s 1 γ γ' (1, y) (f ξ))
    {v : (∀ τ, BoundedSSYT N (μ τ)) → ℂ} (hv : v ≠ 0)
    (h₀ : f v ∈ holomorphicVectors Φ s 1 γ' o u) (ξ : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
    f ξ ∈ holomorphicVectors Φ s 1 γ' o u :=
  apply_mem_holomorphicVectors_of_span_eq_top _ f hf
    (Φ.span_range_prodSchurRep_unitaryAt_mulVec_eq_top e hv) h₀ ξ

/-- **Propagation from a highest vector.** Let `f` be as in
`TauCeti.apply_mem_holomorphicVectors_of_ne_zero`, and let the entries of each `l τ` be distinct.
If `f` of the highest vector of `l` has holomorphic coefficients of weight `u`, so has every
`f ξ`. -/
theorem apply_mem_holomorphicVectors_of_highestVector {N : ℕ}
    {μ : InfinitePlace E → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT N (μ τ))]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N) {e : InfinitePlace E → ℤ}
    {α : Type*} [LinearOrder α] {l : InfinitePlace E → Fin N → α}
    (hl : ∀ τ, Function.Injective (l τ))
    (f : ((∀ τ, BoundedSSYT N (μ τ)) → ℂ) →ₗ[ℂ]
      FockSpace (blockSign (InfinitePlace E) (pairSigns (1 : Fin N → ℤˣ) s)))
    (hf : ∀ (y : infiniteAdelicUnitaryGroup E (1 : Fin N → ℤˣ)) (ξ),
      f ((prodSchurRep (N := fun _ ↦ N) μ e fun τ ↦ (Φ.unitaryAt τ 1 y : GL (Fin N) ℂ)).val *ᵥ ξ) =
        realPairWeil Φ s 1 γ γ' (1, y) (f ξ))
    (h₀ : f (highestVector ℂ hμ l) ∈ holomorphicVectors Φ s 1 γ' o u)
    (ξ : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
    f ξ ∈ holomorphicVectors Φ s 1 γ' o u :=
  apply_mem_holomorphicVectors_of_ne_zero f hf (highestVector_ne_zero ℂ hμ hl) h₀ ξ

end TauCeti
