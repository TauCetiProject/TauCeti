/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum

/-!
# Polynomials in an operator that is unipotent for a complete filtration

Let `F 0 = M ⊇ F 1 ⊇ ⋯` be a complete separated filtration of an `R`-module `M`, and let `γ` be an
endomorphism of `M` such that `γ - 1` raises the filtration by one step. Such operators are the
generators of a pro-`p` group that acts on a lattice and trivially on the graded pieces.

A polynomial `p` satisfies `p(γ) = p(1) + (γ - 1) q(γ)`, and the second term raises the filtration.
So `p(γ)` is invertible as soon as `p(1)` is a unit of `R`. Two cases are used to compute the
cohomology of `γ`, that is, the kernel and the cokernel of `γ - 1`.

* For `p = 1 + X + ⋯ + X ^ (n - 1)` and `n` a unit, the ratio `(γ ^ n - 1) / (γ - 1)` is invertible.
  So `γ` and `γ ^ n` have the same cohomology: the generator can be changed.
* For `p = ζ X - 1` and `ζ - 1` a unit, `ζ γ - 1` is invertible. So the cohomology of a twist by a
  character which is not trivial on the residue ring is zero.

## Main results

* `TauCeti.IsCompleteFiltration.isUnit_aeval`: `p(γ)` is invertible when `p(1)` is a unit.
* `TauCeti.IsCompleteFiltration.isUnit_sum_range_pow`, with its consequences
  `TauCeti.IsCompleteFiltration.ker_pow_sub_one` and
  `TauCeti.IsCompleteFiltration.range_pow_sub_one`.
* `TauCeti.IsCompleteFiltration.isUnit_smul_sub_one`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), §2.3.
-/

public section

open Polynomial

namespace TauCeti.IsCompleteFiltration

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {F : ℕ → Submodule R M}
  (hF : IsCompleteFiltration F) (hF0 : F 0 = ⊤) {γ : Module.End R M}
  (hγ : ∀ k, (F k).map (γ - 1) ≤ F (k + 1))

include hF hγ

/-- A polynomial in an operator `γ` for which `γ - 1` raises the filtration preserves the
filtration. -/
theorem aeval_apply_mem (p : R[X]) {k : ℕ} {x : M} (hx : x ∈ F k) : aeval γ p x ∈ F k := by
  have hstep {y : M} (hy : y ∈ F k) : γ y ∈ F k := by
    have := add_mem hy (hF.antitone k.le_succ (hγ k ⟨y, hy, rfl⟩))
    rwa [LinearMap.sub_apply, one_apply_eq_self, add_sub_cancel] at this
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    refine (F k).smul_mem a ?_
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hstep ih

include hF0

/-- **Invertible polynomials in a unipotent operator.** If `γ - 1` raises a complete separated
filtration with `F 0 = ⊤` and `p(1)` is a unit, then `p(γ)` is invertible. -/
theorem isUnit_aeval {p : R[X]} (hp : IsUnit (p.eval 1)) : IsUnit (aeval γ p) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := (1 : R)) (p := p)
  obtain ⟨u, hu⟩ := hp
  let T : Module.End R M := aeval γ (C (↑u⁻¹ : R) * q) * (γ - 1)
  have hT (k : ℕ) : (F k).map T ≤ F (k + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hF.aeval_apply_mem hγ _ (hγ k ⟨x, hx, rfl⟩)
  have hpT : aeval γ p = algebraMap R (Module.End R M) u * (1 + T) := by
    have hfac : p = C (u : R) * (1 + C (↑u⁻¹ : R) * q * (X - C 1)) := by
      rw [mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul,
        mul_comm q, ← C_1, ← hq, hu, add_sub_cancel]
    conv_lhs => rw [hfac]
    simp only [T, map_mul, map_add, map_sub, map_one, aeval_C, aeval_X]
  rw [hpT]
  exact (u.isUnit.map _).mul (hF.isUnit_one_add hF0 hT)

/-- If `n` is a unit, then `1 + γ + ⋯ + γ ^ (n - 1)` is invertible. -/
theorem isUnit_sum_range_pow {n : ℕ} (hn : IsUnit (n : R)) :
    IsUnit (∑ i ∈ Finset.range n, γ ^ i) := by
  simpa using hF.isUnit_aeval hF0 hγ (p := ∑ i ∈ Finset.range n, X ^ i)
    (by simpa [eval_finsetSum] using hn)

/-- If `n` is a unit, then `γ` and `γ ^ n` have the same fixed vectors. -/
theorem ker_pow_sub_one {n : ℕ} (hn : IsUnit (n : R)) :
    LinearMap.ker (γ ^ n - 1) = LinearMap.ker (γ - 1) := by
  have hinj := ((Module.End.isUnit_iff _).1 (hF.isUnit_sum_range_pow hF0 hγ hn)).injective
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← geom_sum_mul, mul_apply_eq_comp,
    map_eq_zero_iff _ hinj]

/-- If `n` is a unit, then `γ - 1` and `γ ^ n - 1` have the same range. -/
theorem range_pow_sub_one {n : ℕ} (hn : IsUnit (n : R)) :
    LinearMap.range (γ ^ n - 1) = LinearMap.range (γ - 1) := by
  have hsurj := ((Module.End.isUnit_iff _).1 (hF.isUnit_sum_range_pow hF0 hγ hn)).surjective
  rw [← mul_geom_sum, Module.End.mul_eq_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj)]

/-- If `ζ - 1` is a unit, then `ζ γ - 1` is invertible. -/
theorem isUnit_smul_sub_one {ζ : R} (hζ : IsUnit (ζ - 1)) : IsUnit (ζ • γ - 1) := by
  have h := hF.isUnit_aeval hF0 hγ (p := C ζ * X - 1) (by simpa using hζ)
  rwa [map_sub, map_mul, aeval_C, aeval_X, map_one, ← Algebra.smul_def] at h

end TauCeti.IsCompleteFiltration
