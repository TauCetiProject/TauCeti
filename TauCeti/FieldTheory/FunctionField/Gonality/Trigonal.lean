/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.IntermediateField.Adjoin.PrimeDegree

/-!
# Uniqueness of a degree-three rational subfield

The rational case of Castelnuovo's inequality (Stichtenoth, Algebraic Function Fields and
Codes, Theorem 3.11.3 and Corollary 3.11.4) bounds the genus in terms of the degrees of two
pencils generating the field. When the first degree is prime, noncontainment suffices.
In particular, two distinct trigonal pencils can occur only in genus at most four.

We use the powers of the second generator as in
`TauCeti.genus_le_finrank_sub_one_mul_finrank_sub_one`. Counting their products with powers
of the first via `TauCeti.Divisor.card_mul_succ_le_dim_nsmul_poles_add` lets us work even
when the base field is smaller than the full constant field.
-/

public section

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

-- For the power count, choose a multiple of the poles of x large enough to compare
-- the dimension defect of an arbitrary A with that of n (x)∞ + C.
private theorem exists_riemannRochSpace_nsmul_poles_add_sub_ne_bot
    (hF : IsFunctionField k F) {u : Fˣ}
    (hu : Transcendental k (u : F)) (A C : Divisor k F) :
    ∃ n : ℕ, riemannRochSpace (n • Divisor.poles hF u + C - A) ≠ ⊥ := by
  have := hF.finiteDimensional_adjoin hu
  let n := (Divisor.degree A + genus k F - Divisor.degree C).toNat
  refine ⟨n, (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp ?_⟩
  have hgap := Divisor.degree_add_one_sub_genus_le_dim hF (n • Divisor.poles hF u + C - A)
  rw [Divisor.degree_sub, Divisor.degree_add, map_nsmul, nsmul_eq_mul,
    Divisor.degree_poles hF u hu] at hgap
  have hn : (n : ℤ) ≤ n * (Module.finrank k⟮(u : F)⟯ F : ℤ) :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast Module.finrank_pos)
  omega

/-- If `k(x)` has prime index `p` and `z` lies outside it, the genus is at most
`(p - 1) * (q - 1)` for `q = [F : k(z)]`. This also covers algebraic `z`, when the genus
is zero. -/
theorem genus_le_of_finrank_prime_of_not_le {x z : F} (hp : (Module.finrank k⟮x⟯ F).Prime)
    (h : ¬ k⟮z⟯ ≤ k⟮x⟯) :
    genus k F ≤ (Module.finrank k⟮x⟯ F - 1) * (Module.finrank k⟮z⟯ F - 1) := by
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos hp.pos
  by_cases hx : IsAlgebraic k x
  · have : FiniteDimensional k k⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    have : FiniteDimensional k F := Module.Finite.trans k⟮x⟯ F
    simp [genus_eq_zero_of_finiteDimensional]
  have hF := IsFunctionField.of_finiteDimensional_adjoin hx
  let u := Units.mk0 x (Transcendental.ne_zero hx)
  let v := Units.mk0 z fun he ↦ h (IntermediateField.adjoin_simple_le_iff.mpr (by simp [he]))
  -- The powers of z below p are independent over k(x).
  have htop := IntermediateField.adjoin_range_algebraMap_eq_top_of_finrank_prime hp h
  rw [← IntermediateField.adjoin_eq_range_algebraMap_adjoin,
    IntermediateField.adjoin_adjoin_right] at htop
  set p := Module.finrank k⟮x⟯ F
  have hm : (minpoly k⟮x⟯ z).natDegree = p := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite k⟮x⟯ z), htop,
      IntermediateField.finrank_top']
  let c : Fin (minpoly k⟮x⟯ z).natDegree → Fˣ := fun i ↦ v ^ i.val
  have hli : LinearIndependent k⟮x⟯ fun i ↦ (c i : F) := by
    simpa only [c, Units.val_pow_eq_pow_val, v, Units.val_mk0] using
      linearIndependent_pow (K := k⟮x⟯) z
  let C := (p - 1) • Divisor.poles hF v
  have hC (i : Fin (minpoly k⟮x⟯ z).natDegree) : Divisor.poles hF (v ^ i.val) ≤ C := by
    rw [Divisor.poles_pow]
    exact nsmul_le_nsmul_left (Divisor.poles_nonneg hF v) (by omega)
  set q := Module.finrank k⟮z⟯ F
  have hq : Divisor.degree (Divisor.poles hF v) ≤ ((q - 1 : ℕ) : ℤ) + 1 := by
    by_cases ha : IsAlgebraic k (v : F)
    · have hzero : Divisor.poles hF v = 0 :=
        AlgebraicGeometry.WeilDivisor.ext fun P ↦ by simp [P.ord_eq_zero_of_isAlgebraic ha]
      rw [hzero, Divisor.degree_zero]
      positivity
    rw [Divisor.degree_poles hF v ha, Units.val_mk0]
    omega
  -- Compare each divisor with a sufficiently large multiple of the poles of x plus C.
  refine genus_le fun A ↦ ?_
  obtain ⟨n, hne⟩ := exists_riemannRochSpace_nsmul_poles_add_sub_ne_bot hF (u := u) hx A C
  let D := n • Divisor.poles hF u + C
  have hbound := Divisor.dim_sub_degree_le_of_riemannRochSpace_ne_bot hF hne
  have hg : p * (n + 1) ≤ Divisor.dim D := by
    simpa only [Fintype.card_fin, hm] using Divisor.card_mul_succ_le_dim_nsmul_poles_add hF u hx
      c hli hC n
  have hu : Divisor.degree (Divisor.poles hF u) = (p : ℤ) := Divisor.degree_poles hF u hx
  have hmul := mul_le_mul_of_nonneg_left hq (Int.natCast_nonneg (p - 1))
  have hg' : (p : ℤ) * (n + 1) ≤ Divisor.dim D := by exact_mod_cast hg
  simp only [D, C, Divisor.degree_add, map_nsmul, nsmul_eq_mul, hu] at hbound hg'
  push_cast [hp.one_le] at hbound hmul ⊢
  linarith only [hg', hbound, hmul]

/-- In genus at least five, any two rational subfields of index three coincide. -/
theorem adjoin_eq_adjoin_of_finrank_adjoin_eq_three
    (hg : 5 ≤ genus k F) {x z : F}
    (hx : Module.finrank k⟮x⟯ F = 3) (hz : Module.finrank k⟮z⟯ F = 3) :
    k⟮z⟯ = k⟮x⟯ := by
  have : FiniteDimensional k⟮z⟯ F := Module.finite_of_finrank_pos (by norm_num [hz])
  by_contra hne
  have hp : (Module.finrank k⟮x⟯ F).Prime := hx ▸ Nat.prime_three
  have h := genus_le_of_finrank_prime_of_not_le hp
    (fun hle ↦ hne (IntermediateField.eq_of_le_of_finrank_eq' hle (hz.trans hx.symm)))
  rw [hx, hz] at h
  omega

end TauCeti
