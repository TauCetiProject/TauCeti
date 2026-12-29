/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Ample.KrullDimension
import TauCeti.AlgebraicGeometry.LineBundle.Power.Growth
import TauCeti.Topology.Algebra.Order.Polynomial
import TauCeti.Topology.KrullDimension.Basic

/-!
# Positivity of the top self-intersection number of an ample class

Let `X` be a proper scheme of dimension `d` over a field `k` and `a` an ample class of line bundles
on `X`. This file proves that the numerical intersection number `(aᵈ)` is positive
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eulerIntersectionNumber_pos`). The scheme need
not be reduced, irreducible or equidimensional, and the field is arbitrary.

By Snapper's theorem, `χ(X, aⁿ)` is a polynomial `q(n)` of degree at most `d`, and `(aᵈ)` is `d!`
times its coefficient of `nᵈ`. By Serre vanishing, `χ(X, aⁿ) = dim_k Γ(X, aⁿ)` for all large `n`
(`AlgebraicGeometry.Scheme.Modules.eventually_twistedEulerChar_eq_finrank`), so it suffices to bound
`dim_k Γ(X, aⁿ)` below by a positive multiple of `nᵈ`. Some positive power of `a` is the class of a
line bundle `L` with a global section `s` whose nonvanishing locus `X_s` is affine of dimension `d`
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_ringKrullDim_nonvanishingLocus_eq`).
There are `d` algebraically independent functions on `X_s`, and their monomials give linearly
independent global sections of the powers of `L`
(`AlgebraicGeometry.Scheme.Modules.exists_linearIndependent_tensorPow_of_algebraicIndependent`), so
`dim_k Γ(X, Lⁿ) ≥ c nᵈ` with `c > 0` for all `n`
(`AlgebraicGeometry.Scheme.Modules.exists_pos_forall_le_finrank_tensorPow`).
This replaces the induction on the dimension by cutting with effective divisors, and needs no
sections avoiding the associated points of `X`.

The statement is the case of a single ample class of the positivity of ample intersection numbers;
for a closed subscheme `Z` of dimension `d`, apply it on `Z` to the pullback of `a`, which is ample
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.pullback`).

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eulerIntersectionNumber_pos`: on a proper
  scheme of dimension `d`, an ample class has positive self-intersection number `(aᵈ)`.

## References

* [The Stacks Project, Lemma 33.45.9, Tag 0BEV](https://stacks.math.columbia.edu/tag/0BEV), proved
  there by cutting with effective divisors.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Springer, 2004, Example 1.2.33 and
  Theorem 1.2.23, for the asymptotic Riemann–Roch argument.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace Filter Polynomial
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}} (k : Type u) [Field k] [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

/-- **Ample classes have positive top self-intersection.** On a proper scheme `X` of dimension
`d = |ι|` over a field `k`, an ample class `a` has positive numerical intersection number
`(aᵈ) > 0`. -/
@[stacks 0BEV "The case of a single ample class on `X` itself."]
theorem IsAmple.eulerIntersectionNumber_pos {ι : Type*} [Fintype ι] {a : LineBundleClass X}
    (ha : a.IsAmple) (hX : topologicalKrullDim X = Fintype.card ι) :
    0 < eulerIntersectionNumber k fun _ : ι ↦ a := by
  obtain ⟨m, hm, L, hL, s, -, hdim⟩ := ha.exists_ringKrullDim_nonvanishingLocus_eq
  -- Since `(aᵐ)ᵈ = mᵈ (aᵈ)`, it suffices to treat the class `b = aᵐ` of `L`.
  suffices h : 0 < eulerIntersectionNumber k fun _ : ι ↦ LineBundleClass.mk L by
    simp only [hL, ← zpow_natCast] at h
    rw [eulerIntersectionNumber_zpow k hX.le (fun _ ↦ a) fun _ ↦ (m : ℤ), Finset.prod_const] at h
    exact pos_of_mul_pos_right h (by positivity)
  -- Snapper's polynomial `q(n) = χ(X, bⁿ)` has `(bᵈ) = d! qᵈ`, and `qᵈ ≥ c > 0` since
  -- `q(n) ≥ c nᵈ` for all large `n`.
  obtain ⟨q, hq, hqv⟩ := Scheme.Modules.exists_polynomial_eval_eq_twistedEulerChar k
    (InvertibleSheaf.trivial X).obj (LineBundleClass.mk L)
    ((topologicalKrullDim_subspace_le X _).trans hX.le)
  have hqv' (n : ℕ) : q.eval (n : ℚ) = Scheme.Modules.twistedEulerChar k
      (InvertibleSheaf.trivial X).obj (LineBundleClass.mk L ^ n) := by
    simpa only [Int.cast_natCast, zpow_natCast] using hqv n
  have hb : (LineBundleClass.mk L).IsAmple := hL ▸ ha.pow hm
  obtain ⟨c, hc, hcq⟩ := Scheme.Modules.exists_pos_forall_le_finrank_tensorPow k s
    (hX.symm.trans hdim.symm).le
  have hle := coeff_le_coeff_of_eventually_eval_natCast_le (P := C c * Polynomial.X ^ _)
    (natDegree_C_mul_X_pow_le c _) hq ?_
  swap
  -- For large `n`, `q(n) = χ(X, bⁿ) = dim_k Γ(X, 𝒪_X ⊗ Lⁿ) = dim_k Γ(X, Lⁿ)` by Serre vanishing.
  · filter_upwards [Scheme.Modules.eventually_twistedEulerChar_eq_finrank k
      (InvertibleSheaf.trivial X).obj L hb] with n hχ
    rw [eval_mul, eval_C, eval_pow, eval_X, hqv' n, hχ.2,
      ← Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections,
      Scheme.Modules.finrank_cohomology_congr k
        (whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) _ ≪≫ λ_ _) 0,
      Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections]
    exact hcq n
  simp only [coeff_C_mul_X_pow, ↓reduceIte] at hle
  have hpos : (0 : ℚ) < eulerIntersectionNumber k fun _ : ι ↦ LineBundleClass.mk L := by
    rw [coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff k hq fun n _ ↦ hqv' n]
    exact mul_pos (by exact_mod_cast (Fintype.card ι).factorial_pos) (hc.trans_le hle)
  exact_mod_cast hpos

end TauCeti.AlgebraicGeometry.LineBundleClass
