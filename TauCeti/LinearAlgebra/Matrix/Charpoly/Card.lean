/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import TauCeti.LinearAlgebra.Charpoly.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RingTheory.Polynomial.Monic.Multiplicative
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The number of matrices with a given characteristic polynomial

Let `F` be a field with `q` elements. For a monic irreducible polynomial `f` over `F` put
`u_f = q ^ (-deg f)`, write `v_f(p)` for the multiplicity of `f` in `p`, and let
`(u; u)_k = ∏_{i=1}^{k} (1 - uⁱ)`.

This file counts the matrices with a given characteristic polynomial `p` of degree `n`: divided by
`|GLₙ|`, their number is `∏_f u_f ^ v_f(p) / (u_f; u_f)_{v_f(p)}`. Both sides satisfy the recursion
`q ^ deg p * A(p) = ∑_{r ∣ p} A(r)` of `TauCeti.LinearAlgebra.Charpoly.Card`.

## Main results

* `Polynomial.Monic.natCard_charpoly_div_natCard_GL`: the number of matrices with a given
  characteristic polynomial, divided by `|GLₙ|`.
* `Polynomial.Monic.natCard_charpoly_eq`: the number itself.

## References

* I. Reiner, *On the number of matrices with given characteristic polynomial*, Illinois J. Math. 5
  (1961), 324–329.
-/

public section

open Finset Module Polynomial

namespace TauCeti

open _root_.TauCeti.Polynomial (MonicIrreducible)

variable {F : Type*} [Field F] [Finite F]

/-- The local factors `uᵏ / (u; u)ₖ`, `u = q ^ (-deg f)`, satisfy the recursion of
`Polynomial.Monic.natCard_pow_mul_natCard_charpoly_div_natCard_GL`. -/
private theorem natCard_pow_mul_finprod_multiplicity {p : F[X]} (hp : p.Monic) :
    (Nat.card F : ℚ) ^ p.natDegree *
        ∏ᶠ f : MonicIrreducible F, ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ multiplicity f.val p /
          qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
            (multiplicity f.val p) =
      ∑ r ∈ (finite_setOf_monic_dvd hp.ne_zero).toFinset,
        ∏ᶠ f : MonicIrreducible F, ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ multiplicity f.val r /
          qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
            (multiplicity f.val r) := by
  have hq : (Nat.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let u (f : MonicIrreducible F) : ℚ := (Nat.card F : ℚ)⁻¹ ^ f.val.natDegree
  rw [Polynomial.sum_monic_dvd_finprod_multiplicity
    (c := fun f k ↦ u f ^ k / qPochhammer (u f) (u f) k) (by simp) hp,
    ← hp.finprod_pow_natDegree_mul_multiplicity]
  obtain ⟨s, rfl⟩ := hp.exists_finsupp_prod_pow_eq
  rw [Polynomial.finprod_multiplicity_finsupp_prod_pow
      (c := fun f k ↦ (Nat.card F : ℚ) ^ (f.val.natDegree * k)) (by simp),
    Polynomial.finprod_multiplicity_finsupp_prod_pow
      (c := fun f k ↦ u f ^ k / qPochhammer (u f) (u f) k) (by simp),
    Polynomial.finprod_multiplicity_finsupp_prod_pow
      (c := fun f k ↦ ∑ j ∈ range (k + 1), u f ^ j / qPochhammer (u f) (u f) j) (by simp),
    ← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun f _ ↦ ?_
  have hne : qPochhammer (u f) (u f) (s f) ≠ 0 :=
    ((isUnit_qPochhammer_self_iff _ _).mpr fun i _ ↦ by
      simpa only [u, ← pow_mul] using isUnit_one_sub_inv_natCard_pow F
        (mul_ne_zero f.property.2.natDegree_pos.ne' i.succ_ne_zero)).ne_zero
  rw [sum_range_succ_pow_div_qPochhammer hne]
  simp only [u, inv_pow, ← pow_mul] at hne ⊢
  field_simp

/-- **The number of matrices with a given characteristic polynomial**, as a proportion of `|GLₙ|`.
Over a field with `q` elements let `p` be monic of degree `n`, and for a monic irreducible `f` let
`u_f = q ^ (-deg f)` and let `v_f(p)` be the multiplicity of `f` in `p`. The number of `n × n`
matrices with characteristic polynomial `p`, divided by `|GLₙ|`, is
`∏_f u_f ^ v_f(p) / (u_f; u_f)_{v_f(p)}`, where `(u; u)_k = ∏_{i=1}^{k} (1 - uⁱ)`. -/
theorem _root_.Polynomial.Monic.natCard_charpoly_div_natCard_GL {p : F[X]} (hp : p.Monic) :
    (Nat.card {A : Matrix (Fin p.natDegree) (Fin p.natDegree) F // A.charpoly = p} /
        Nat.card (GL (Fin p.natDegree) F) : ℚ) =
      ∏ᶠ f : MonicIrreducible F, ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ multiplicity f.val p /
        qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
          (multiplicity f.val p) := by
  classical
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  subst hn
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · obtain rfl := hp.natDegree_eq_zero.mp h0
    have hone (f : MonicIrreducible F) : multiplicity f.val 1 = 0 :=
      multiplicity_eq_zero_of_not_dvd fun h ↦ f.property.2.not_isUnit (isUnit_of_dvd_one h)
    have : IsEmpty (Fin (1 : F[X]).natDegree) := by simpa only [h0] using Fin.isEmpty
    simp [hone, Nat.card_unique]
  have hq : (Nat.card F : ℚ) ^ p.natDegree - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact (one_lt_pow₀ (by exact_mod_cast Finite.one_lt_card) hpos.ne').ne'
  have hmem : p ∈ (finite_setOf_monic_dvd hp.ne_zero).toFinset :=
    (Set.Finite.mem_toFinset _).mpr ⟨hp, dvd_rfl⟩
  have hA := hp.natCard_pow_mul_natCard_charpoly_div_natCard_GL
  have hB := natCard_pow_mul_finprod_multiplicity hp
  rw [← add_sum_erase _ _ hmem] at hA hB
  rw [sum_congr rfl fun r hr ↦ ?_] at hA
  · refine mul_left_cancel₀ hq ?_
    linear_combination hA - hB
  · obtain ⟨hne, hr⟩ := mem_erase.mp hr
    obtain ⟨hrm, hrp⟩ := (Set.Finite.mem_toFinset _).mp hr
    refine ih _ (lt_of_le_of_ne (natDegree_le_of_dvd hrp hp.ne_zero) fun h ↦ hne ?_) hrm rfl
    exact (eq_of_monic_of_dvd_of_natDegree_le hrm hp hrp h.ge).symm

/-- **Reiner's formula for the number of matrices with a given characteristic polynomial.** Over a
field with `q` elements let `p` be monic of degree `n`, with a monic irreducible `f` of multiplicity
`v_f(p)` in `p`. The number of `n × n` matrices with characteristic polynomial `p` is
`q ^ (n (n - 1)) ∏_{i=1}^{n} (1 - q⁻ⁱ) / ∏_f ∏_{i=1}^{v_f(p)} (1 - q ^ (-i deg f))`. -/
theorem _root_.Polynomial.Monic.natCard_charpoly_eq {p : F[X]} (hp : p.Monic) :
    (Nat.card {A : Matrix (Fin p.natDegree) (Fin p.natDegree) F // A.charpoly = p} : ℚ) =
      (Nat.card F : ℚ) ^ (p.natDegree * (p.natDegree - 1)) *
        qPochhammer (Nat.card F : ℚ)⁻¹ (Nat.card F : ℚ)⁻¹ p.natDegree /
          ∏ᶠ f : MonicIrreducible F, qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
            ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) (multiplicity f.val p) := by
  have hq : (Nat.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hGL : (Nat.card (GL (Fin p.natDegree) F) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsq : p.natDegree * p.natDegree = p.natDegree * (p.natDegree - 1) + p.natDegree := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have hu : ∏ᶠ f : MonicIrreducible F, ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ multiplicity f.val p
      = ((Nat.card F : ℚ) ^ p.natDegree)⁻¹ := by
    simp_rw [← pow_mul]
    rw [hp.finprod_pow_natDegree_mul_multiplicity, inv_pow]
  have hcard : (Nat.card (GL (Fin p.natDegree) F) : ℚ) =
      (Nat.card F : ℚ) ^ (p.natDegree * (p.natDegree - 1)) * (Nat.card F : ℚ) ^ p.natDegree *
        qPochhammer (Nat.card F : ℚ)⁻¹ (Nat.card F : ℚ)⁻¹ p.natDegree := by
    simpa only [Fintype.card_fin, hsq, pow_add] using
      Matrix.natCast_natCard_GL_eq_pow_mul_qPochhammer (ι := Fin p.natDegree) hq
  -- Separate the powers of `u_f` from the q-Pochhammer products in the product formula.
  have hdiv := hp.natCard_charpoly_div_natCard_GL
  rw [finprod_div_distrib
    (Polynomial.hasFiniteMulSupport_multiplicity
      (c := fun f k ↦ ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) ^ k) (by simp) p)
    (Polynomial.hasFiniteMulSupport_multiplicity
      (c := fun f k ↦ qPochhammer ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree)
        ((Nat.card F : ℚ)⁻¹ ^ f.val.natDegree) k) (by simp) p), hu, div_eq_iff hGL] at hdiv
  rw [hdiv, hcard]
  field_simp

end TauCeti
