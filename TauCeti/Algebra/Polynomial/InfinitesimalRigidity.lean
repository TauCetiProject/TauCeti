/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Ring

/-!
# Infinitesimal rigidity of separable polynomial maps

A polynomial with nonzero derivative has unique infinitesimal lifts of a nonconstant
polynomial substitution with regular leading coefficient. In particular, two affine-linear
substitutions with equal composite, one with regular scale, which agree modulo a square-zero
ideal are identical. This
is the affine-chart rigidity calculation for separable maps, with arbitrary coefficient
algebras including nonreduced ones.

Adapted from GromovWitten, `Curves/StableMaps/PolynomialAffineRigidity.lean` (Apache 2.0).
-/

public section

open Polynomial

namespace TauCeti

variable {k S : Type*} [Field k] [CommRing S] [Algebra k S]

/-- A polynomial with nonzero derivative distinguishes polynomial substitutions differing by
an element of square zero, if one substitution has positive degree and regular leading
coefficient. -/
theorem eq_of_comp_eq_comp_of_sq_zero_sub {f : k[X]} (hf : f.derivative ≠ 0)
    {g h : S[X]} (hg : IsRegular g.leadingCoeff) (hdeg : g.natDegree ≠ 0)
    (hsq : (h - g) ^ 2 = 0)
    (heq : (f.map (algebraMap k S)).comp h = (f.map (algebraMap k S)).comp g) : h = g := by
  nontriviality S
  have hlead : IsRegular (f.derivative.map (algebraMap k S)).leadingCoeff := by
    rw [leadingCoeff_map_of_injective (algebraMap k S).injective]
    exact ((isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)).map (algebraMap k S)).isRegular
  have hunit := hlead.mul (hg.pow (f.derivative.map (algebraMap k S)).natDegree)
  have hcomp : IsRegular ((f.derivative.map (algebraMap k S)).comp g).leadingCoeff := by
    rw [Polynomial.leadingCoeff, natDegree_comp_eq_of_mul_ne_zero hunit.ne_zero,
      coeff_comp_degree_mul_degree hdeg]
    exact hunit
  have ht := Polynomial.aeval_add_of_sq_eq_zero (f.map (algebraMap k S)) g (h - g) hsq
  change (f.map (algebraMap k S)).comp (g + (h - g)) =
    (f.map (algebraMap k S)).comp g + (f.map (algebraMap k S)).derivative.comp g * (h - g) at ht
  rw [add_sub_cancel, heq, Polynomial.derivative_map] at ht
  have hprod : (f.derivative.map (algebraMap k S)).comp g * (h - g) = 0 :=
    add_left_cancel (ht.symm.trans (add_zero _).symm)
  by_contra hne
  have hne' : (h - g).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hm : ((f.derivative.map (algebraMap k S)).comp g).leadingCoeff *
      (h - g).leadingCoeff ≠ 0 := fun hz ↦ hne' (hcomp.left.mul_left_eq_zero_iff.mp hz)
  apply hm
  rw [← leadingCoeff_mul' hm, hprod, leadingCoeff_zero]

/-- Two affine-linear substitutions of a polynomial with nonzero derivative which have equal
composites and agree modulo a square-zero ideal in both coefficients are identical if the first
scale is regular. -/
theorem affine_substitutions_eq_of_sq_zero {f : k[X]} (hf : f.derivative ≠ 0)
    (I : Ideal S) (hI : I ^ 2 = ⊥) (a a' b b' : S) (ha_reg : IsRegular a)
    (ha : a' - a ∈ I) (hb : b' - b ∈ I)
    (heq : (f.map (algebraMap k S)).comp (C a' * X + C b') =
      (f.map (algebraMap k S)).comp (C a * X + C b)) : a' = a ∧ b' = b := by
  nontriviality S
  have hmul {x y : S} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
    have h := Ideal.mul_mem_mul hx hy
    rwa [← pow_two, hI, Ideal.mem_bot] at h
  have hsub : (C a' * X + C b') - (C a * X + C b) =
      C (a' - a) * X + C (b' - b) := by
    simp only [map_sub]
    ring
  have hsq : ((C a' * X + C b') - (C a * X + C b)) ^ 2 = 0 := by
    rw [hsub]
    calc
      _ = C ((a' - a) * (a' - a)) * X ^ 2 +
          C (2 * ((a' - a) * (b' - b))) * X + C ((b' - b) * (b' - b)) := by
        simp only [map_mul, map_ofNat]
        ring
      _ = 0 := by simp [hmul ha ha, hmul ha hb, hmul hb hb]
  have h := eq_of_comp_eq_comp_of_sq_zero_sub hf
    (by rw [leadingCoeff_linear ha_reg.ne_zero]; exact ha_reg)
    (by rw [natDegree_linear ha_reg.ne_zero]; exact one_ne_zero) hsq heq
  constructor
  · simpa using congrArg (fun p : S[X] => p.coeff 1) h
  · simpa using congrArg (fun p : S[X] => p.coeff 0) h

end TauCeti
