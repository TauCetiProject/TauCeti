/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau

import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus

/-!
# Degree formulas for parabolic products of Green's cuspidal functions

For a finite field `k` with `q = |k|`, a field extension `K / k`, and `T : MulChar K ℂ`, Green's
cuspidal function `τ_P = TauCeti.HallAlgebra.greenTau T P` of an irreducible `P ∈ k[X]` of degree
`d` with a root in `K` satisfies `τ_P(1_d) · (q^d - 1) · q^(d.choose 2) = |GL_d(k)|`. More
generally, parabolic induction scales the identity value by `[GL_{d+m}(k) : P_{d,m}(k)]`, and
inducting over a multiset `s` of irreducible polynomials with roots in `K` gives Green's degree
formula for `∏_{P ∈ s} τ_P`.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
  Anthropic PBC), `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.mulMoebius_greenCuspidal_one_mul`,
  `New.rankInner_greenTau_mul_mulMoebius`, `New.labelChar_degree_bounds`), generalized from
  squarefree label polynomials to arbitrary multisets of irreducible polynomials with roots in `K`.
-/

public section

open scoped Polynomial ComplexConjugate
open Finset LinearMap Matrix

namespace TauCeti.HallAlgebra

open TauCeti.SimilarityClass

variable {k : Type*} [Field k]

/-- A similarity class `ofEnd g` equals the identity class of the same dimension iff `g = 1`. -/
theorem ofEnd_eq_ofEnd_one_iff {V : Type _} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (g : Module.End k V) :
    ofEnd g = ofEnd (1 : Module.End k (Fin (ofEnd g).dim → k)) ↔ g = 1 :=
  ⟨fun h ↦ let ⟨e, he⟩ := ofEnd_eq_iff.mp h; LinearMap.ext fun v ↦
      e.injective (by simpa using he v),
    fun h ↦ h ▸ ofEnd_eq_of_apply_eq ((Module.finBasis k V).equivFun.trans
      (LinearEquiv.funCongrLeft k k (finCongr (dim_ofEnd (1 : Module.End k V))))) fun _ ↦ rfl⟩

variable [Finite k] {K : Type*} [Field K] [Algebra k K]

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

/-- If `f : HallAlgebra k` vanishes off dimension `d`, then for any `F : HallAlgebra k`,
`(f * F)(1_{d+m}) · |GL_d(k)| · |GL_m(k)| · |k| ^ (d * m) = f(1_d) · F(1_m) · |GL_{d+m}(k)|`. -/
theorem mul_ofEnd_one_mul_natCard_GL {d : ℕ} {f : HallAlgebra k}
    (hf : ∀ c : SimilarityClass k, c.dim ≠ d → f c = 0) (m : ℕ) (F : HallAlgebra k) :
    (f * F) (ofEnd (1 : Module.End k (Fin (d + m) → k))) *
        (Nat.card (GL (Fin d) k) * Nat.card (GL (Fin m) k) * (Nat.card k : ℂ) ^ (d * m)) =
      f (ofEnd (1 : Module.End k (Fin d → k))) * F (ofEnd (1 : Module.End k (Fin m → k))) *
        Nat.card (GL (Fin (d + m)) k) := by
  classical
  have : Fintype k := Fintype.ofFinite k
  have : Finite ((Fin d → k) →ₗ[k] Fin m → k) := Module.finite_of_finite k
  have : Fintype ((Fin d → k) →ₗ[k] Fin m → k) := Fintype.ofFinite _
  let δ : HallAlgebra k := fun c ↦ if c = ofEnd (1 : Module.End k (Fin c.dim → k)) then 1 else 0
  have h_exp {α : Type _} [Fintype α] (a₀ : α) (φ : α → ℂ) (hφ : ∀ a ≠ a₀, φ a = 0) :
      Finset.expect Finset.univ φ = (Nat.card α : ℂ)⁻¹ * φ a₀ := by
    rw [Finset.expect_univ, Finset.sum_eq_single a₀ (fun a _ ha ↦ hφ a ha) (by simp),
      NNRat.smul_def, Nat.card_eq_fintype_card]; simp
  have hbt (a : GL (Fin m) k) (b : GL (Fin d) k) (x : (Fin d → k) →ₗ[k] Fin m → k) :
      Module.End.blockTriangular (Matrix.toLin' (a : Matrix (Fin m) (Fin m) k))
        (Matrix.toLin' (b : Matrix (Fin d) (Fin d) k)) x = 1 ↔ a = 1 ∧ b = 1 ∧ x = 0 :=
    ⟨fun h ↦ ⟨Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v ↦ by
        simpa using congrArg (fun u ↦ (u (v, 0)).fst) h)),
      Units.ext (Matrix.toLin'.injective (LinearMap.ext fun w ↦ by
        simpa using congrArg (fun u ↦ (u (0, w)).snd) h)),
      LinearMap.ext fun w ↦ by simpa using congrArg (fun u ↦ (u (0, w)).fst) h⟩,
      fun ⟨ha, hb, hx⟩ ↦ by subst ha hb hx; ext ⟨v, w⟩ <;> simp [Matrix.toLin'_one]⟩
  have h_blk (a : GL (Fin m) k) (b : GL (Fin d) k) :
      blockAverage δ (ofEnd (Matrix.toLin' (a : Matrix (Fin m) (Fin m) k)))
        (ofEnd (Matrix.toLin' (b : Matrix (Fin d) (Fin d) k))) =
        if a = 1 ∧ b = 1 then ((Nat.card k : ℂ) ^ (d * m))⁻¹ else 0 := by
    rw [blockAverage_ofEnd, h_exp (0 : (Fin d → k) →ₗ[k] Fin m → k) _ fun x hx ↦ by
        simp [δ, ofEnd_eq_ofEnd_one_iff, hbt, hx], Module.natCard_eq_pow_finrank (K := k),
      Module.finrank_linearMap, Module.finrank_fin_fun, Module.finrank_fin_fun, Nat.cast_pow]
    simp only [δ, ofEnd_eq_ofEnd_one_iff, hbt, and_true]
    by_cases hab : a = 1 ∧ b = 1 <;> simp [hab]
  have h_adj := rankInner_mul_eq_rankInner_mulAdjoint m hf F δ
  rw [rankInner_def, h_exp (1 : GL (Fin (d + m)) k) _ fun g hg ↦ by
      simp only [δ, ofEnd_eq_ofEnd_one_iff]
      rw [ite_eq_right fun h ↦ hg (Units.ext (Matrix.toLin'.injective
        (by simpa [Module.End.one_eq_id] using h))), mul_zero],
    rankInner_def, h_exp (1 : GL (Fin m) k) _ fun a ha ↦ by
      rw [mulAdjoint_apply, rankInner_def, Finset.expect_eq_zero fun b _ ↦ by
        rw [h_blk, ite_eq_right (fun h ↦ ha h.left), mul_zero], mul_zero],
    mulAdjoint_apply, rankInner_def, h_exp (1 : GL (Fin d) k) _ fun b hb ↦ by
      rw [h_blk, ite_eq_right (fun h ↦ hb h.right), mul_zero], h_blk] at h_adj
  simp only [δ, ofEnd_eq_ofEnd_one_iff, Units.val_one, Matrix.toLin'_one, ← Module.End.one_eq_id,
    and_self, ↓reduceIte, mul_one] at h_adj
  have h_eq := congrArg conj h_adj
  simp only [map_mul, map_inv₀, map_pow, Complex.conj_natCast, RingHomCompTriple.comp_apply,
    RingHom.id_apply] at h_eq
  have hne (n : ℕ) : (Nat.card (GL (Fin n) k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp [hne, Nat.cast_ne_zero.mpr (Nat.card_pos (α := k)).ne'] at h_eq
  linear_combination h_eq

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
    have hchoose : ∀ a b : ℕ, (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := fun a b ↦ by
      induction a with | zero => simp | succ a iha =>
        rw [Nat.succ_add, Nat.choose_succ_succ', Nat.choose_succ_succ', iha]; simp; ring
    have hstep := mul_ofEnd_one_mul_natCard_GL (f := greenTau T P)
      (fun _ hc ↦ greenTau_eq_zero_of_dim_ne T P hc) m (s.map (greenTau T)).prod
    have hGL_ne (n : ℕ) : (Nat.card (GL (Fin n) k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    simp only [Multiset.map_cons, Multiset.prod_cons]
    apply mul_right_cancel₀ (mul_ne_zero (hGL_ne P.natDegree) (hGL_ne m))
    rw [hchoose, pow_add, pow_add]
    set q : ℂ := (Nat.card k : ℂ)
    set D : ℂ := (s.map fun Q ↦ (q ^ Q.natDegree - 1)).prod
    linear_combination
      q ^ P.natDegree.choose 2 * q ^ m.choose 2 * (q ^ P.natDegree - 1) * D * hstep +
      (s.map (greenTau T)).prod (ofEnd (1 : Module.End k (Fin m → k))) * q ^ m.choose 2 * D *
        Nat.card (GL (Fin (P.natDegree + m)) k) * greenTau_ofEnd_one_mul T hP hx +
      Nat.card (GL (Fin P.natDegree) k) * Nat.card (GL (Fin (P.natDegree + m)) k) *
        ih fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)

end TauCeti.HallAlgebra
