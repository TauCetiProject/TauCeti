/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Map

import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.NumberTheory.MulChar.ThetaChar.Basic

/-!
# Galois transport of Green's cuspidal functions `τ_P`

Let `k` be a finite field, `K` a field extension of `k`, and `T : MulChar K ℂ`. A field
automorphism `σ` of `k` transports class functions on similarity classes over `k` through
`TauCeti.HallAlgebra.map`. This file shows that `τ_P` is carried to `τ_{σ(P)}`, the function
attached to the polynomial with `σ` applied to its coefficients:

* `TauCeti.HallAlgebra.map_symm_greenTau`: if `P` is irreducible with `P.coeff 0 ≠ 0` and a root
  in `K`, then `map σ.symm τ_P = τ_{P.map σ}`.

The proof writes `σ` as a power `a ↦ a ^ p ^ n` of the Frobenius, extends it to the iterated
Frobenius endomorphism `φ` of `K`, transports the Green cuspidal function along `φ`
(`TauCeti.HallAlgebra.map_greenCuspidal`), and moves `φ` across the root pairing
(`MulChar.thetaChar_map_apply_eq_apply_map`). No automorphism of `K` is needed. The hypothesis
`P.coeff 0 ≠ 0` excludes `P = X`, whose root `0` is no root of unity.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.

## Provenance

* Adapted from `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  the irreducible-factor step of `New.evalGL_labelChar_map`, proved here by extending `σ` to an
  iterated Frobenius endomorphism of `K` instead of lifting through `k` regarded as an algebra
  over itself.
-/

public section

open Polynomial

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ)

/-- A field automorphism `σ` of `k` carries Green's cuspidal function `τ_P` to `τ_{σ(P)}`: if `P`
is irreducible with nonzero constant coefficient and a root in `K`, then transporting `τ_P` along
`σ⁻¹` gives `τ_{P.map σ}`. -/
theorem map_symm_greenTau (σ : k ≃+* k) {P : k[X]} (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) {x : K} (hx : aeval x P = 0) :
    map σ.symm (greenTau T P) = greenTau T (P.map (σ : k →+* k)) := by
  -- Every automorphism `τ` of `k` is a Frobenius power `a ↦ a ^ p ^ n`, so the iterated
  -- Frobenius endomorphism of `K` extends it.
  have h_ext (τ : k ≃+* k) : ∃ ψ : K →+* K, ∀ a, ψ (algebraMap k K a) = algebraMap k K (τ a) := by
    have := Fintype.ofFinite k
    obtain ⟨p, _⟩ := CharP.exists k
    have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    let := ZMod.algebra k p
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    let τ' : k ≃ₐ[ZMod p] k :=
      AlgEquiv.ofCommutes τ fun r ↦ RingHom.congr_fun
        (Subsingleton.elim ((τ : k →+* k).comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) k)) r
    obtain ⟨n, hn⟩ := (_root_.FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) k).2 τ'.toAlgHom
    refine ⟨iterateFrobenius K p n, fun a ↦ ?_⟩
    have h := congr($hn a)
    simp only [AlgHom.coe_pow, _root_.FiniteField.coe_frobeniusAlgHom, pow_iterate,
      ZMod.card] at h
    simp [iterateFrobenius_def, ← map_pow, h, τ']
  obtain ⟨φ, hφ⟩ := h_ext σ
  obtain ⟨ψ, hψ⟩ := h_ext σ.symm
  have hPσ : Irreducible (P.map (σ : k →+* k)) := by simpa using hP.map (mapEquiv σ)
  have hφx : aeval (φ x) (P.map (σ : k →+* k)) = 0 := by
    have h_comp : (algebraMap k K).comp (σ : k →+* k) = φ.comp (algebraMap k K) :=
      RingHom.ext fun a ↦ (hφ a).symm
    have h := hom_eval₂ P (algebraMap k K) φ x
    rw [← aeval_def, hx, map_zero] at h
    rw [aeval_def, eval₂_map, h_comp]
    exact h.symm
  have hN : Nat.card k ^ P.natDegree - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hP.natDegree_pos.ne' Finite.one_lt_card)
  have hx1 := hP.pow_card_pow_natDegree_sub_one_eq_one hx hP0
  rw [greenTau_eq T hP hx, greenTau_eq T hPσ hφx, natDegree_map, map_smul, map_rankPart,
    map_greenCuspidal σ.symm (φ := φ) (by simpa using hφ) hψ]
  congr 1
  refine rankPart_greenCuspidal_congr (by simp [MulChar.map_zero]) fun z _ hz ↦ ?_
  simpa using (T.thetaChar_map_apply_eq_apply_map φ hN hx1 hz).symm

end TauCeti.HallAlgebra
