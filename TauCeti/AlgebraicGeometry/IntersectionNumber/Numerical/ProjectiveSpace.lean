/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import Mathlib.RingTheory.Polynomial.HilbertPoly
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# The degree of projective space

Let `M` be a vector space of dimension `n + 1` over a field `k` and `ℙⁿ = Proj (Sym M)`, with
hyperplane class `h = [𝒪(1)]`. The numerical intersection number of `n` copies of `h` is one:

`(hⁿ · ℙⁿ) = 1`

(`TauCeti.SymmetricAlgebra.eulerIntersectionNumber_twistingSheaf_one`). Indeed, for `m ≥ 0` the
twisting sheaf `𝒪(m)` has no higher cohomology and `dim H⁰(ℙⁿ, 𝒪(m)) = binom(m + n, n)`, the number
of monomials of degree `m` in `n + 1` variables, so `χ(ℙⁿ, hᵐ)` is the value at `m` of the
polynomial `(m + 1) ⋯ (m + n) / n!` (Mathlib's `Polynomial.preHilbertPoly ℚ n 0`), of degree `n`
and leading coefficient `1 / n!`. The self-intersection `(hⁿ)` is `n!` times that leading
coefficient.

Since the intersection number is multilinear and every twisting sheaf `𝒪(d)` has class `hᵈ`,
the intersection number of `𝒪(d₁), …, 𝒪(dₙ)` is `d₁ ⋯ dₙ`
(`TauCeti.SymmetricAlgebra.eulerIntersectionNumber_twistingSheaf`).

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.5.1 (the cohomology of `𝒪(m)`).
* [The Stacks Project, Section 33.45, Tag 0BEL](https://stacks.math.columbia.edu/tag/0BEL): the
  numerical intersection numbers.
* W. Fulton, *Intersection Theory*, 2nd ed., Example 2.5.2 and §3.1.
-/

public section

open AlgebraicGeometry Polynomial TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.SymmetricAlgebra

variable {k M : Type u} [Field k] [AddCommMonoid M] [Module k M]

local notation "𝒮" => homogeneousSubmodule k M

/-- For `m ≥ 0`, the Euler characteristic of `𝒪(m)` on projective space `Proj (Sym M)` of
dimension `n`, for `M` of dimension `n + 1`, is `binom(m + n, n)`: only `H⁰` contributes. -/
private theorem twistedEulerChar_twistingSheaf_one_pow {n : ℕ} (hM : Module.finrank k M = n + 1)
    (m : ℕ) :
    Scheme.Modules.twistedEulerChar k (InvertibleSheaf.trivial (Proj 𝒮)).obj
        (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ m) = (m + n).choose n := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : Module.Finite k M := Module.finite_of_finrank_eq_succ hM
  let b := Module.finBasisOfFinrankEq k M hM
  rw [← zpow_natCast, ← lineBundleClass_twistingSheaf_eq_zpow k M,
    Scheme.Modules.twistedEulerChar_trivial_mk,
    Scheme.Modules.lengthEulerChar_eq_eulerCharBelow k _ (n := 1) fun i hi ↦
      b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by simp; omega) hi]
  simp only [Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero, pow_zero,
    one_mul, zero_add]
  rw [finrank_cohomology_zero_twistingSheaf m b, Fintype.card_fin, Nat.multichoose_eq,
    show n + 1 + m - 1 = m + n by omega, Nat.choose_symm_add]

/-- **The degree of projective space is one.** On projective space `Proj (Sym M)` of dimension `n`
over a field `k`, for `M` of dimension `n + 1`, the numerical intersection number of `n` copies of
the hyperplane class `h = [𝒪(1)]` is `(hⁿ) = 1`. -/
theorem eulerIntersectionNumber_twistingSheaf_one {ι : Type*} [Fintype ι]
    (hM : Module.finrank k M = Fintype.card ι + 1) :
    LineBundleClass.eulerIntersectionNumber k
      (fun _ : ι ↦ LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩) = 1 := by
  have h := LineBundleClass.coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff k
    (natDegree_preHilbertPoly ℚ (Fintype.card ι) 0).le fun m _ ↦ by
      rw [preHilbertPoly_eq_choose_add_sub ℚ _ (Nat.zero_le _), Nat.sub_zero,
        twistedEulerChar_twistingSheaf_one_pow hM, Int.cast_natCast]
  rw [coeff_preHilbertPoly_self, mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero _))]
    at h
  exact_mod_cast h

/-- **Intersection numbers of twisting sheaves on projective space.** On projective space
`Proj (Sym M)` of dimension `n` over a field `k`, the numerical intersection number of the twisting
sheaves `𝒪(d₁), …, 𝒪(dₙ)` is `d₁ ⋯ dₙ`. -/
theorem eulerIntersectionNumber_twistingSheaf {ι : Type*} [Fintype ι]
    (hM : Module.finrank k M = Fintype.card ι + 1) (d : ι → ℤ) :
    LineBundleClass.eulerIntersectionNumber k
      (fun i ↦ LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 (d i), inferInstance⟩) = ∏ i, d i := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : Module.Finite k M := Module.finite_of_finrank_eq_succ hM
  rw [funext fun i ↦ lineBundleClass_twistingSheaf_eq_zpow k M (d i),
    LineBundleClass.eulerIntersectionNumber_zpow k
      (topologicalKrullDim_proj_le_of_finrank_eq_succ hM),
    eulerIntersectionNumber_twistingSheaf_one hM, mul_one]

end TauCeti.SymmetricAlgebra
