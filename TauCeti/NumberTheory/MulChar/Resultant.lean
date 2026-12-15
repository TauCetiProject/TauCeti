/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Irreducible factors of a resultant character

Resultant reciprocity separates the sign and leading coefficient from the residue-field norms.
-/

public section

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

namespace MulChar

variable {F T : Type*} [Field F] [DecidableEq F] [CommMonoidWithZero T]

/-- The character of the resultant is a degree-dependent scalar times the product of the norm
characters at the distinct irreducible factors, raised to their multiplicities. -/
theorem apply_resultant_eq_prod_norm (χ : MulChar F T) (f g : F[X]) :
    χ (g.resultant f) = χ ((-1 : F) ^ f.natDegree * f.leadingCoeff) ^ g.natDegree *
      ∏ P ∈ (normalizedFactors f).toFinset,
        χ (Algebra.norm F (AdjoinRoot.mk P g)) ^ (normalizedFactors f).count P := by
  by_cases hf : f = 0
  · simp [hf]
  let s := normalizedFactors f
  let factors := ∏ P ∈ s.toFinset, P ^ s.count P
  have hfac : C f.leadingCoeff * factors = f := by
    simpa only [factors, ← Finset.prod_multiset_count] using
      leadingCoeff_mul_prod_normalizedFactors f
  have hmonic (P : F[X]) (hP : P ∈ s.toFinset) : P.Monic :=
    ((_root_.Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hP)).2.1
  have hres : f.resultant g = f.leadingCoeff ^ g.natDegree * factors.resultant g := by
    calc
      f.resultant g = (C f.leadingCoeff * factors).resultant g :=
        congrArg (·.resultant g) hfac.symm
      _ = _ := by rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hf), resultant_C_mul_left]
  have hprod : factors.resultant g =
      ∏ P ∈ s.toFinset, Algebra.norm F (AdjoinRoot.mk P g) ^ s.count P := by
    dsimp only [factors]
    rw [resultant_prod_left_of_monic _ (fun P hP => (hmonic P hP).pow _) g]
    refine Finset.prod_congr rfl fun P hP => ?_
    rw [AdjoinRoot.norm_mk_eq_resultant (hmonic P hP)]
    exact resultant_pow_left P g (s.count P) g.natDegree
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr (hmonic P hP).ne_zero)) le_rfl
  rw [resultant_comm, hres, hprod]
  rw [← mul_assoc, Nat.mul_comm g.natDegree f.natDegree, pow_mul, ← mul_pow, map_mul,
    map_pow, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun P _ => map_pow χ _ _

end MulChar
