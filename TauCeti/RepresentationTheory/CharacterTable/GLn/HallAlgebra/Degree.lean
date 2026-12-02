/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau

import TauCeti.Data.Nat.Choose.Basic
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus

/-!
# Degree formulas for parabolic products of Green's cuspidal functions

For a finite field `k` with `q = |k|`, a field extension `K / k`, and `T : MulChar K ℂ`, Green's
cuspidal function `τ_P = TauCeti.HallAlgebra.greenTau T P` of an irreducible `P ∈ k[X]` of degree
`d` with a root in `K` satisfies `τ_P(1_d) · (q^d - 1) · q^(d.choose 2) = |GL_d(k)|`. Inducting
via parabolic index scaling (`TauCeti.HallAlgebra.mul_ofEnd_one_mul_natCard_GL`) over any multiset
`s` of irreducible polynomials with roots in `K` gives Green's degree formula for `∏_{P ∈ s} τ_P`.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
  Anthropic PBC), `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.mulMoebius_greenCuspidal_one_mul`,
  `New.rankInner_greenTau_mul_mulMoebius`, `New.labelChar_degree_bounds`), generalized from
  squarefree label polynomials to arbitrary multisets of irreducible polynomials with roots in `K`.
-/

public section

open scoped Polynomial
open Finset LinearMap Matrix

namespace TauCeti.HallAlgebra

open TauCeti.SimilarityClass

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]

/-- Green's cuspidal function `τ_P` of an irreducible polynomial `P ∈ k[X]` of degree `d` with a
root in `K` satisfies `τ_P(1_d) · (|k| ^ d - 1) · |k| ^ d.choose 2 = |GL_d(k)|`. -/
theorem greenTau_ofEnd_one_mul (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : Polynomial.aeval x P = 0) :
    greenTau T P (ofEnd (1 : Module.End k (Fin P.natDegree → k))) *
        ((Nat.card k : ℂ) ^ P.natDegree - 1) * (Nat.card k : ℂ) ^ P.natDegree.choose 2 =
      Nat.card (GL (Fin P.natDegree) k) := by
  have : Nonempty (Fin P.natDegree) := Fin.pos_iff_nonempty.mp hP.natDegree_pos
  let θ := T.thetaChar (Nat.card k ^ P.natDegree - 1) x
  have h1 := greenCuspidal_mul_moebius_ofEnd_lsmul (k := k) (F := k) (z := (1 : k))
    (V := Fin P.natDegree → k) θ
  have hcent : Nat.card {h : (Fin P.natDegree → k) ≃ₗ[k] (Fin P.natDegree → k) //
      ∀ v, h ((1 : k) • v) = (1 : k) • h v} = Nat.card (GL (Fin P.natDegree) k) :=
    Nat.card_congr ((Equiv.subtypeUnivEquiv fun _ _ ↦ by simp).trans
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin P.natDegree → k)).symm.trans
        Matrix.GeneralLinearGroup.toLin.symm).toEquiv)
  rw [map_one, minpoly.eq_X_sub_C' (1 : k), hcent, Nat.card_pi, prod_const, card_fin,
    Polynomial.aroots_X_sub_C, Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow,
    Nat.cast_one] at h1
  simp only [Multiset.map_singleton, Multiset.sum_singleton, map_one, one_mul] at h1
  have hμ := moebius_ofEnd_lsmul (V := Fin P.natDegree → k)
    (eq_top_iff.mpr fun (_ : k) _ ↦ by simp : Algebra.adjoin k ({(1 : k)} : Set k) = ⊤)
  rw [map_one, Module.finrank_fin_fun, Lagrange.eval_nodal_range_pow_at_zero] at hμ
  rw [greenTau_eq T hP hx, smul_apply, rankPart_apply, dim_ofEnd, Module.finrank_fin_fun,
    ite_eq_left rfl]
  calc (-1) ^ P.natDegree * greenCuspidal K θ (ofEnd 1) * ((Nat.card k : ℂ) ^ P.natDegree - 1) *
        (Nat.card k : ℂ) ^ P.natDegree.choose 2
      = greenCuspidal K θ (ofEnd 1) * moebius (ofEnd 1) * ((Nat.card k : ℂ) ^ P.natDegree - 1) := by
        rw [hμ]; ring
    _ = Nat.card (GL (Fin P.natDegree) k) := h1

/-- Green's degree formula for a parabolic induction product of Green's cuspidal functions `τ_P`:
for any multiset `s` of irreducible polynomials in `k[X]` with roots in `K` and total degree
`r = ∑_{P ∈ s} deg P`,
`(∏_{P ∈ s} τ_P)(1_r) · |k| ^ r.choose 2 · ∏_{P ∈ s} (|k| ^ deg P - 1) = |GL_r(k)|`. -/
theorem prod_greenTau_ofEnd_one (T : MulChar K ℂ) (s : Multiset k[X])
    (hs : ∀ P ∈ s, Irreducible P ∧ ∃ x : K, Polynomial.aeval x P = 0) :
    (s.map (greenTau T)).prod
        (ofEnd (1 : Module.End k (Fin (s.map Polynomial.natDegree).sum → k))) *
        (Nat.card k : ℂ) ^ (s.map Polynomial.natDegree).sum.choose 2 *
        (s.map fun P ↦ ((Nat.card k : ℂ) ^ P.natDegree - 1)).prod =
      Nat.card (GL (Fin (s.map Polynomial.natDegree).sum) k) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, one_apply, dim_ofEnd, Module.finrank_fin_fun]; simp
  | cons P s ih =>
    obtain ⟨hP, x, hx⟩ := hs P (Multiset.mem_cons_self P s)
    set m := (s.map Polynomial.natDegree).sum
    have hsum : ((P ::ₘ s).map Polynomial.natDegree).sum = P.natDegree + m := by simp [m]
    generalize ((P ::ₘ s).map Polynomial.natDegree).sum = r at hsum ⊢
    subst hsum
    have hstep := mul_ofEnd_one_mul_natCard_GL (f := greenTau T P)
      (fun _ hc ↦ greenTau_eq_zero_of_dim_ne T P hc) m (s.map (greenTau T)).prod
    have hGL_ne (n : ℕ) : (Nat.card (GL (Fin n) k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    simp only [Multiset.map_cons, Multiset.prod_cons]
    apply mul_right_cancel₀ (mul_ne_zero (hGL_ne P.natDegree) (hGL_ne m))
    rw [Nat.add_choose_two, pow_add, pow_add]
    set q : ℂ := (Nat.card k : ℂ)
    set D : ℂ := (s.map fun Q ↦ (q ^ Q.natDegree - 1)).prod
    linear_combination
      q ^ P.natDegree.choose 2 * q ^ m.choose 2 * (q ^ P.natDegree - 1) * D * hstep +
      (s.map (greenTau T)).prod (ofEnd (1 : Module.End k (Fin m → k))) * q ^ m.choose 2 * D *
        Nat.card (GL (Fin (P.natDegree + m)) k) * greenTau_ofEnd_one_mul T hP hx +
      Nat.card (GL (Fin P.natDegree) k) * Nat.card (GL (Fin (P.natDegree + m)) k) *
        ih fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)

end TauCeti.HallAlgebra
