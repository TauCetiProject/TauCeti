/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic

/-!
# Sums of Hecke functions on `GL_m` in terms of constant terms

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`, let `U` be the
image of `GL_m(R)` in `GL_m(K)`, and let `N` be the upper unitriangular group. By the Iwasawa
decomposition every left coset of `U` is `ϖ ^ a * u * U` for a unique `a : m → ℤ` and a unique `u`
in `N(K) ⧸ N(R)` (`HeckeRing.GLn.bijective_mk_diagGL_zpow_mul_out`). So a sum over `GL_m(K) ⧸ U` is
a sum over `a` of sums over `N(K) ⧸ N(R)`. For a Hecke function `f` the inner sums are the constant
terms of `f` (`HeckeRing.GLn.constantTerm`).

## Main results

* `HeckeRing.GLn.finsum_mul_eq_finsum_constantTerm_mul`: the sum over `GL_m(K) ⧸ U` of `f` times a
  function which depends only on the exponents `a`.
* `HeckeRing.GLn.finsum_apply_out_eq_finsum_constantTerm`: the sum of `f` over `GL_m(K) ⧸ U` is the
  sum of its constant terms.
* `HeckeRing.GLn.natCast_relIndex_eq_finsum_constantTerm`: the number of left cosets of `U` in
  `U g U` is the sum of the constant terms of its indicator function.

## References

* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §4.
-/

public section

open Matrix TauCeti Subgroup.HeckeFunctionAlgebra
open scoped Pointwise

namespace HeckeRing.GLn

variable {R K m A : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Fintype m] [LinearOrder m] [CommSemiring A] {ϖ : R} {π : Kˣ}

/-- **Integration in Iwasawa coordinates.** Let `w` be a function on `GL_m(K)` whose value at
`ϖ ^ a * u * k` is `c a`, for `u` upper unitriangular and `k` in `GL_m(R)`. The sum of `f * w` over
the left cosets of `GL_m(R)` is the sum of the constant terms of `f` times `c`. -/
theorem finsum_mul_eq_finsum_constantTerm_mul (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (f : (integralGL R K m).HeckeFunctionAlgebra A) {w : GL m K → A} {c : (m → ℤ) → A}
    (hw : ∀ a, ∀ u ∈ upperUnitriangularGroup m K, ∀ k ∈ integralGL R K m,
      w (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u * k) = c a) :
    ∑ᶠ q : GL m K ⧸ integralGL R K m, f q.out * w q.out =
      ∑ᶠ a : m → ℤ, constantTerm π f a * c a := by
  have hbij := bijective_mk_diagGL_zpow_mul_out (m := m) hϖ hπ
  have hfin : (Function.support fun q : GL m K ⧸ integralGL R K m ↦ f q.out * w q.out).Finite :=
    f.isHeckeFunction.finite_support.subset fun q hq ↦ left_ne_zero_of_mul hq
  rw [← finsum_comp _ hbij, finsum_curry _ (hfin.preimage hbij.injective.injOn)]
  refine finsum_congr fun a ↦ ?_
  rw [constantTerm_apply, finsum_mul' _ _ (f.finite_support_apply_mul_out _ _)]
  refine finsum_congr fun u ↦ ?_
  obtain ⟨⟨k, hk⟩, hq⟩ := QuotientGroup.mk_out_eq_mul (integralGL R K m)
    (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u.out : GL m K))
  dsimp only
  rw [hq, hw a _ u.out.property k hk, f.isHeckeFunction.mul_right _ hk]

/-- The sum of a Hecke function over the left cosets of `GL_m(R)` is the sum of its constant
terms. -/
theorem finsum_apply_out_eq_finsum_constantTerm (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (f : (integralGL R K m).HeckeFunctionAlgebra A) :
    ∑ᶠ q : GL m K ⧸ integralGL R K m, f q.out = ∑ᶠ a : m → ℤ, constantTerm π f a := by
  simpa using finsum_mul_eq_finsum_constantTerm_mul hϖ hπ f (w := 1) (c := 1) (by simp)

/-- **The number of left cosets in a double coset.** The index `[U : U ∩ g U g⁻¹]`, for
`U = GL_m(R)`, is the sum of the constant terms of the indicator function of `U g U`. -/
theorem natCast_relIndex_eq_finsum_constantTerm (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (g : GL m K) [(ConjAct.toConjAct g • integralGL R K m).IsFiniteRelIndex (integralGL R K m)] :
    ((ConjAct.toConjAct g • integralGL R K m).relIndex (integralGL R K m) : A) =
      ∑ᶠ a : m → ℤ, constantTerm π (indicatorDoubleCoset (integralGL R K m) A g) a := by
  rw [← finsum_indicatorDoubleCoset_out, finsum_apply_out_eq_finsum_constantTerm hϖ hπ]

end HeckeRing.GLn
