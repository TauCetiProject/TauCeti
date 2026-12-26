/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Enumerative.CdIndex.Existence
public import TauCeti.Combinatorics.Enumerative.CdIndex.FlagHSpan
public import TauCeti.Combinatorics.Enumerative.CdIndex.FlagPolynomial
public import TauCeti.Combinatorics.Enumerative.CdIndex.Substitution

/-!
# The Fibonacci upper bound for Eulerian flag vectors

The flag h-vectors of Eulerian posets of positive rank `n` span a space of dimension at
most `Nat.fib n` over `ℚ`. Encoding a flag vector as its ab-polynomial is injective on
vectors extended by zero. For an Eulerian poset, cd-index existence places this polynomial
in the image of the cd-substitution, and it is homogeneous of degree `n - 1`.
The dimension of that homogeneous image is the Fibonacci number `Nat.fib n`.

The affine span therefore has dimension at most `Nat.fib n - 1`. These are the upper
bounds in the Bayer–Billera dimension theorem; equality additionally requires enough
linearly independent flag vectors of Eulerian posets.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Theorem 3.17.2.
* M. M. Bayer and L. J. Billera, *Generalized Dehn–Sommerville relations for polytopes,
  spheres and Eulerian partially ordered sets*, Invent. Math. 79 (1985), 143–157.
-/

public section

namespace TauCeti

open Finset FreeAlgebra
open TauCeti.GradedAlgebra (wordSpan)

/-- The polynomial encoding any Eulerian flag h-vector is in the image of cd-substitution. -/
theorem flagPolynomial_mem_range_cdSubst_of_mem_eulerianFlagHVectors {n : ℕ}
    {v : Finset ℕ → ℚ} (hv : v ∈ eulerianFlagHVectors n) :
    flagPolynomial ℚ n v ∈ (cdSubst ℚ).toLinearMap.range := by
  obtain ⟨P, _, _, _, _, _, _, hP, rfl, rfl⟩ := mem_eulerianFlagHVectors_iff.1 hv
  have heq := (flagPolynomial_eq_iff ℚ (grade ℕ (⊤ : P))
    (fun S => if S ⊆ Ioo 0 (grade ℕ (⊤ : P)) then (flagH P S : ℚ) else 0)
    (fun S => (flagH P S : ℚ))).2 (fun S hS => ite_eq_left hS)
  rw [heq, flagPolynomial_flagH]
  obtain ⟨Φ, hΦ⟩ := exists_lift_eq_abIndex (R := ℚ)
    (isUnit_iff_ne_zero.2 (by norm_num)) (isEulerian_def.1 hP)
  exact ⟨Φ, by simpa only [cdSubst_def, AlgHom.toLinearMap_apply] using hΦ⟩

/-- The encoding of the span of Eulerian flag h-vectors is contained in the homogeneous
part of the image of cd-substitution. -/
theorem map_flagPolynomial_span_eulerianFlagHVectors_le (n : ℕ) :
    (Submodule.span ℚ (eulerianFlagHVectors n)).map (flagPolynomial ℚ n) ≤
      (cdSubst ℚ).toLinearMap.range ⊓ wordSpan ℚ (ι ℚ) (fun _ => 1) (n - 1) := by
  rw [Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨flagPolynomial_mem_range_cdSubst_of_mem_eulerianFlagHVectors hv,
    flagPolynomial_mem_wordSpan ℚ n v⟩

/-- The linear span of the flag h-vectors of Eulerian posets of positive rank `n` has
dimension at most the Fibonacci number `Nat.fib n`. -/
theorem finrank_span_eulerianFlagHVectors_le_fib {n : ℕ} (hn : 0 < n) :
    Module.finrank ℚ (Submodule.span ℚ (eulerianFlagHVectors n)) ≤ Nat.fib n := by
  let V := Submodule.span ℚ (eulerianFlagHVectors n)
  let C := (cdSubst ℚ).toLinearMap.range ⊓ wordSpan ℚ (ι ℚ) (fun _ => 1) (n - 1)
  have hdim : Module.finrank ℚ C = Nat.fib n := by
    simpa only [C, Nat.sub_add_cancel hn] using
      finrank_range_cdSubst_inf_wordSpan ℚ (n - 1)
  have : FiniteDimensional ℚ C := Module.finite_of_finrank_pos (hdim ▸ (Nat.fib_pos.2 hn))
  let f : V →ₗ[ℚ] C := ((flagPolynomial ℚ n).domRestrict V).codRestrict C fun v =>
    map_flagPolynomial_span_eulerianFlagHVectors_le n ⟨v, v.property, rfl⟩
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    apply flagPolynomial_injOn ℚ n
    · exact fun S hS => apply_eq_zero_of_mem_span_eulerianFlagHVectors v.property hS
    · exact fun S hS => apply_eq_zero_of_mem_span_eulerianFlagHVectors w.property hS
    · exact congrArg Subtype.val h
  exact hdim ▸ LinearMap.finrank_le_finrank_of_injective hf

/-- The affine span of the flag h-vectors of Eulerian posets of rank `n` has
dimension at most `Nat.fib n - 1`. -/
theorem finrank_direction_affineSpan_eulerianFlagHVectors_le_fib_sub_one (n : ℕ) :
    Module.finrank ℚ (affineSpan ℚ (eulerianFlagHVectors n)).direction ≤ Nat.fib n - 1 := by
  obtain rfl | hn := n.eq_zero_or_pos
  · rw [eulerianFlagHVectors_of_le_two (n := 0) (by omega)]
    simp
  · have h := finrank_span_eulerianFlagHVectors_le_fib hn
    rw [finrank_span_eulerianFlagHVectors_eq_finrank_direction_add_one] at h
    omega

end TauCeti
