/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Map

import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Map

/-!
# Galois equivariance of Green's class functions `Ξ_c`

Let `k` be a finite field, `K` a field containing `k`, and `T : MulChar K ℂ`. Lifting
`TauCeti.HallAlgebra.map_symm_greenTau` along the monoid homomorphism
`TauCeti.HallAlgebra.labelChar T : k[X] →* HallAlgebra k`, for `c ∈ k[X]` with
`c.coeff 0 ≠ 0` such that every irreducible factor of `c` has a root in `K` (for instance when `K`
is algebraically closed, or a splitting field of `c`):

* `TauCeti.HallAlgebra.map_symm_labelChar`: for a field automorphism `σ` of `k`,
  `map σ.symm Ξ_c = Ξ_{c.map σ}`.
* `TauCeti.HallAlgebra.map_labelChar_map_algebraMap`: if `c` has coefficients in a subfield
  `k₀`, then `Ξ_c` is fixed by `map σ` for every `σ ∈ Gal(k/k₀)`.
* `TauCeti.HallAlgebra.toClassFunction_labelChar_map_algebraMap_apply_map`: on `GL_n(k)` this
  says `Ξ_c (σ(g)) = Ξ_c (g)`, where `σ` acts entrywise.

The last statement is the Galois invariance that Clifford-style extension of `Ξ_c` from `GL_n(k)`
to the semidirect product `GL_n(k) ⋊ Gal(k/k₀)` requires. It applies to irreducible characters
when `Ξ_c` is one, for instance under the squarefreeness, injectivity and rank hypotheses of
`TauCeti.HallAlgebra.toClassFunction_labelChar_mem_irreducibleCharacters`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.

## Provenance

* Adapted from `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.evalGL_labelChar_map`, proved here by extending `σ` to an iterated Frobenius endomorphism
  of `K`.
-/

public section

open Polynomial

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ)

/-- A field automorphism `σ` of `k` carries Green's class function `Ξ_c` to `Ξ_{σ(c)}`: for
`c ∈ k[X]` with nonzero constant coefficient whose irreducible factors have roots in `K`,
transporting `Ξ_c` along `σ⁻¹` gives `Ξ_{c.map σ}`. -/
theorem map_symm_labelChar (σ : k ≃+* k) {c : k[X]} (hc0 : c.coeff 0 ≠ 0)
    (hc : ∀ P : k[X], Irreducible P → P ∣ c → ∃ x : K, aeval x P = 0) :
    map σ.symm (labelChar T c) = labelChar T (c.map (σ : k →+* k)) := by
  induction c using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at hc0
  | h₂ u hu =>
    obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [map_C, labelChar_C T (by simpa using ha.ne_zero), labelChar_C T (by simpa using ha.ne_zero),
      map_one]
  | h₃ a P _ hP ih =>
    rw [mul_coeff_zero] at hc0
    have hP' : Irreducible P := hP.irreducible
    obtain ⟨x, hx⟩ := hc P hP' (dvd_mul_right P a)
    have hPσ : Irreducible (P.map (σ : k →+* k)) := by simpa using hP'.map (mapEquiv σ)
    rw [map_mul, map_mul,
      ih (right_ne_zero_of_mul hc0) fun Q hQ hQa ↦ hc Q hQ (dvd_mul_of_dvd_right hQa P),
      Polynomial.map_mul, map_mul, labelChar_eq_greenTau T hP', labelChar_eq_greenTau T hPσ,
      map_symm_greenTau T σ hP' (left_ne_zero_of_mul hc0) hx]

/-- Green's class function `Ξ_c` of a polynomial `c` with coefficients in a subfield `k₀` and
nonzero constant coefficient, whose irreducible factors over `k` have roots in `K`, is fixed by
every `σ ∈ Gal(k/k₀)`. -/
theorem map_labelChar_map_algebraMap {k₀ : Type*} [Field k₀] [Algebra k₀ k] (σ : k ≃ₐ[k₀] k)
    {c : k₀[X]} (hc0 : c.coeff 0 ≠ 0)
    (hc : ∀ P : k[X], Irreducible P → P ∣ c.map (algebraMap k₀ k) → ∃ x : K, aeval x P = 0) :
    map (σ : k ≃+* k) (labelChar T (c.map (algebraMap k₀ k))) =
      labelChar T (c.map (algebraMap k₀ k)) := by
  have h := map_symm_labelChar T (σ.symm : k ≃+* k) (c := c.map (algebraMap k₀ k))
    (by simpa using hc0) hc
  have h_comp : ((σ.symm : k ≃+* k) : k →+* k).comp (algebraMap k₀ k) = algebraMap k₀ k :=
    RingHom.ext σ.symm.commutes
  rwa [map_map, h_comp, ← AlgEquiv.toRingEquiv_symm, RingEquiv.symm_symm] at h

/-- On `GL_n(k)`, Green's class function `Ξ_c` of a polynomial `c` with coefficients in a subfield
`k₀` and nonzero constant coefficient, whose irreducible factors over `k` have roots in `K`, takes
the same value at `g` and at its entrywise image under any `σ ∈ Gal(k/k₀)`. -/
theorem toClassFunction_labelChar_map_algebraMap_apply_map {k₀ : Type*} [Field k₀]
    [Algebra k₀ k] (σ : k ≃ₐ[k₀] k) {c : k₀[X]} (hc0 : c.coeff 0 ≠ 0)
    (hc : ∀ P : k[X], Irreducible P → P ∣ c.map (algebraMap k₀ k) → ∃ x : K, aeval x P = 0)
    {n : Type*} [Fintype n]
    [DecidableEq n] (g : Matrix.GeneralLinearGroup n k) :
    ((labelChar T (c.map (algebraMap k₀ k))).toClassFunction n).val
        (g.map ((σ : k ≃+* k) : k →+* k)) =
      ((labelChar T (c.map (algebraMap k₀ k))).toClassFunction n).val g := by
  conv_lhs => rw [← map_labelChar_map_algebraMap T σ hc0 hc]
  exact toClassFunction_map _ _ g

end TauCeti.HallAlgebra
