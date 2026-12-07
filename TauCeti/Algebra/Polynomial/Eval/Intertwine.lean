/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Reflection of polynomial annihilation along intertwining maps

This file proves that a family of semilinear maps with trivial common kernel that intertwines
module endomorphisms and their coefficient actions reflects polynomial annihilation:

* `Polynomial.eval₂_eq_zero_of_trivial_common_kernel`: if a family of semilinear maps
  `ψ i : M →ₛₗ[σ i] N i` has trivial common kernel, intertwines `(c', β)` with `(c i ∘ φ, β' i)`,
  and `Q.map φ` annihilates `(c i, β' i)` for every `i`, then `Q` annihilates `(c', β)`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII.
* Adapted and generalized from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/Crystalline/Regularity.lean`
  (`New.Period.IsKilledBy.of_jointly_injective`).
-/

public section

section PolynomialIntertwine

variable {R' R B M : Type*} [Semiring R'] [Semiring R] [Semiring B] [AddCommMonoid M] [Module B M]

/-- If a family of semilinear maps `ψ i : M →ₛₗ[σ i] N i` has trivial common kernel, intertwines
`(c', β)` with `(c i ∘ φ, β' i)`, and `Q.map φ` annihilates `(c i, β' i)` for every `i`, then
`Q` annihilates `(c', β)`. -/
theorem Polynomial.eval₂_eq_zero_of_trivial_common_kernel {κ : Sort*} {B' N : κ → Type*}
    [∀ i, Semiring (B' i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module (B' i) (N i)]
    {σ : ∀ i, B →+* B' i} {φ : R' →+* R} {c' : R' →+* Module.End B M}
    {c : ∀ i, R →+* Module.End (B' i) (N i)} {β : Module.End B M}
    {β' : ∀ i, Module.End (B' i) (N i)} (Q : Polynomial R')
    (ψ : ∀ i, M →ₛₗ[σ i] N i) (hker : ∀ x : M, (∀ i, ψ i x = 0) → x = 0)
    (hβ : ∀ i, (ψ i).comp β = (β' i).comp (ψ i))
    (hc : ∀ i a, (ψ i).comp (c' a) = (c i (φ a)).comp (ψ i))
    (hQ : ∀ i, Polynomial.eval₂ (c i) (β' i) (Q.map φ) = 0) :
    Polynomial.eval₂ c' β Q = 0 :=
  LinearMap.ext fun x ↦ hker _ fun i ↦ by
    have hcomm := (ψ i).comp_eval₂_eq_eval₂_map_comp (hβ i) (hc i) Q
    simpa only [LinearMap.comp_apply, hQ i, LinearMap.zero_apply] using
      LinearMap.congr_fun hcomm x

end PolynomialIntertwine
