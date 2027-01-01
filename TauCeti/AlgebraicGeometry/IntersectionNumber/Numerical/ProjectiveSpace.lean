/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Section
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import Mathlib.RingTheory.Polynomial.HilbertPoly
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.EulerCharacteristic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# The degree of projective space

Let `M` be a vector space of dimension `n + 1` over a field `k` and `ℙⁿ = Proj (Sym M)`, with
hyperplane class `h = [𝒪(1)]`. The numerical intersection number of `n` copies of `h` is one:

`(hⁿ · ℙⁿ) = 1`

(`TauCeti.SymmetricAlgebra.eulerIntersectionNumber_twistingSheaf_one`). Indeed, for `m ≥ 0` the
twisting sheaf `𝒪(m)` has no higher cohomology and `dim H⁰(ℙⁿ, 𝒪(m)) = binom(m + n, n)`, the number
of monomials of degree `m` in `n + 1` variables
(`Module.Basis.lengthEulerChar_twistingSheaf_natCast`), so `χ(ℙⁿ, hᵐ)` is the value at `m` of the
polynomial `(m + 1) ⋯ (m + n) / n!` (Mathlib's `Polynomial.preHilbertPoly ℚ n 0`), of degree `n`
and leading coefficient `1 / n!`. The self-intersection `(hⁿ)` is `n!` times that leading
coefficient.

Since the intersection number is multilinear and every twisting sheaf `𝒪(d)` has class `hᵈ`,
the intersection number of `𝒪(d₁), …, 𝒪(dₙ)` is `d₁ ⋯ dₙ`
(`TauCeti.SymmetricAlgebra.eulerIntersectionNumber_twistingSheaf`).

The polynomial projective space `Proj k[Xⱼ | j ∈ J]` with `n + 1` variables is isomorphic to
`Proj (Sym (k^J))`, compatibly with `𝒪(1)`, so `(hⁿ) = 1` there as well
(`AlgebraicGeometry.Proj.eulerIntersectionNumber_twistingSheaf_one`).

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.5.1 (the cohomology of `𝒪(m)`).
* [The Stacks Project, Section 33.45, Tag 0BEL](https://stacks.math.columbia.edu/tag/0BEL): the
  numerical intersection numbers.
* W. Fulton, *Intersection Theory*, 2nd ed., Example 2.5.2 and §3.1.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.SymmetricAlgebra

variable {k M : Type u} [Field k] [AddCommMonoid M] [Module k M]

local notation "𝒮" => homogeneousSubmodule k M

/-- **The degree of projective space is one.** On projective space `Proj (Sym M)` of dimension `n`
over a field `k`, for `M` of dimension `n + 1`, the numerical intersection number of `n` copies of
the hyperplane class `h = [𝒪(1)]` is `(hⁿ) = 1`. -/
theorem eulerIntersectionNumber_twistingSheaf_one {ι : Type*} [Fintype ι]
    (hM : Module.finrank k M = Fintype.card ι + 1) :
    LineBundleClass.eulerIntersectionNumber k
      (fun _ : ι ↦ LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩) = 1 := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : Module.Finite k M := Module.finite_of_finrank_eq_succ hM
  have h := LineBundleClass.coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff k
    (natDegree_preHilbertPoly ℚ (Fintype.card ι) 0).le fun m _ ↦ by
      rw [preHilbertPoly_eq_choose_add_sub ℚ _ (Nat.zero_le _), Nat.sub_zero, ← zpow_natCast,
        ← lineBundleClass_twistingSheaf_eq_zpow k M, Scheme.Modules.twistedEulerChar_trivial_mk,
        (Module.finBasisOfFinrankEq k M hM).lengthEulerChar_twistingSheaf_natCast m
          (Fintype.card_fin _), Int.cast_natCast]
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

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k J : Type u} [Field k]

local notation "ℬ" => MvPolynomial.homogeneousSubmodule J k

/-- The isomorphism `Proj (Sym (k^J)) ≅ Proj k[Xⱼ]` of the standard basis pulls the class of
`𝒪(1)` back to the class of `𝒪(1)`. -/
private theorem pullback_projSymmetricAlgebraIsoPolynomial_twistingSheaf_one [Finite J] :
    LineBundleClass.pullback (Pi.basisFun k J).projSymmetricAlgebraIsoPolynomial.hom
        (LineBundleClass.mk ⟨twistingSheaf ℬ 1, inferInstance⟩) =
      LineBundleClass.mk
        ⟨twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (J → k)) 1,
          inferInstance⟩ := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  refine ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫ ?_⟩
  rw [Module.Basis.projSymmetricAlgebraIsoPolynomial_hom]
  exact pullbackTwistingSheafIso _ _ MvPolynomial.X MvPolynomial.X_mem_homogeneousSubmodule
    (iSup_basicOpen_X_eq_top k J) 1

/-- **The degree of projective space.** On the polynomial projective space
`ℙ^J_k = Proj k[Xⱼ | j ∈ J]` of dimension `n` over a field `k`, for `J` with `n + 1` elements, the
numerical intersection number of `n` copies of the hyperplane class `h = [𝒪(1)]` is `(hⁿ) = 1`. -/
theorem eulerIntersectionNumber_twistingSheaf_one [Fintype J] {ι : Type*} [Fintype ι]
    (hJ : Fintype.card J = Fintype.card ι + 1) :
    LineBundleClass.eulerIntersectionNumber k
      (fun _ : ι ↦ LineBundleClass.mk ⟨twistingSheaf ℬ 1, inferInstance⟩) = 1 := by
  rw [← LineBundleClass.eulerIntersectionNumber_pullback_of_isIso k
      (Pi.basisFun k J).projSymmetricAlgebraIsoPolynomial.hom,
    pullback_projSymmetricAlgebraIsoPolynomial_twistingSheaf_one]
  exact TauCeti.SymmetricAlgebra.eulerIntersectionNumber_twistingSheaf_one
    (by rw [Module.finrank_fintype_fun_eq_card, hJ])

end AlgebraicGeometry.Proj
