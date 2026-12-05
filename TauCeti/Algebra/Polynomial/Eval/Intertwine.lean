/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Intertwining of polynomial evaluation on endomorphisms

This file proves that an additive map intertwining two module endomorphisms and their coefficient
actions intertwines polynomial evaluation (`Polynomial.eval₂`), and that a jointly injective family
of such intertwining maps reflects polynomial annihilation:

* `AddMonoidHom.map_eval₂_apply`: an additive map intertwining endomorphisms `β`, `β'` and
  coefficient actions `c'`, `c ∘ φ` intertwines `Polynomial.eval₂ c' β Q` with
  `Polynomial.eval₂ c β' (Q.map φ)`.
* `Polynomial.eval₂_eq_zero_of_jointly_injective`: a jointly injective family of such additive
  maps reflects `Polynomial.eval₂ c' β Q = 0`.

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

/-- An additive map intertwining two endomorphisms `β`, `β'` and their coefficient actions `c'`,
`c ∘ φ` intertwines `Polynomial.eval₂ c' β Q` with `Polynomial.eval₂ c β' (Q.map φ)`. -/
theorem AddMonoidHom.map_eval₂_apply {B' N : Type*} [Semiring B'] [AddCommMonoid N] [Module B' N]
    {φ : R' →+* R} {c' : R' →+* Module.End B M} {c : R →+* Module.End B' N}
    {β : Module.End B M} {β' : Module.End B' N} (ψ : M →+ N)
    (hβ : ∀ x : M, ψ (β x) = β' (ψ x)) (hc : ∀ a x, ψ (c' a x) = c (φ a) (ψ x))
    (Q : Polynomial R') (x : M) :
    ψ (Polynomial.eval₂ c' β Q x) = Polynomial.eval₂ c β' (Q.map φ) (ψ x) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, Polynomial.map_add, LinearMap.add_apply, map_add, hp, hq]
  | monomial n a =>
    have hpow (k : ℕ) : ∀ y : M, ψ ((β ^ k) y) = (β' ^ k) (ψ y) := by
      induction k with
      | zero => intro y; simp
      | succ k ih => intro y; simp only [pow_succ', mul_apply_eq_comp, hβ, ih]
    simp only [Polynomial.eval₂_monomial, Polynomial.map_monomial, mul_apply_eq_comp, hc, hpow]

/-- If a jointly injective family of additive maps `ψ i : M →+ N i` intertwines `(c', β)` with
`(c i ∘ φ, β' i)` and `Q.map φ` annihilates `(c i, β' i)` for every `i`, then `Q` annihilates
`(c', β)`. -/
theorem Polynomial.eval₂_eq_zero_of_jointly_injective {κ : Sort*} {B' N : κ → Type*}
    [∀ i, Semiring (B' i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module (B' i) (N i)]
    {φ : R' →+* R} {c' : R' →+* Module.End B M} {c : ∀ i, R →+* Module.End (B' i) (N i)}
    {β : Module.End B M} {β' : ∀ i, Module.End (B' i) (N i)}
    (ψ : ∀ i, M →+ N i) (hinj : ∀ x : M, (∀ i, ψ i x = 0) → x = 0)
    (hβ : ∀ i x, ψ i (β x) = β' i (ψ i x)) (hc : ∀ i a x, ψ i (c' a x) = c i (φ a) (ψ i x))
    {Q : Polynomial R'} (hQ : ∀ i, Polynomial.eval₂ (c i) (β' i) (Q.map φ) = 0) :
    Polynomial.eval₂ c' β Q = 0 :=
  LinearMap.ext fun x ↦ hinj _ fun i ↦ by
    rw [AddMonoidHom.map_eval₂_apply (ψ i) (hβ i) (hc i), hQ i, LinearMap.zero_apply]

end PolynomialIntertwine
