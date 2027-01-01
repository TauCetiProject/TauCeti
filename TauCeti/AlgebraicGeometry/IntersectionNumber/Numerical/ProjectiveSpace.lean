/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Section
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# The degree of projective space

Let `ℙ` be projective space of dimension `d` over a field `k` and `H` the class of the twisting
sheaf `𝒪(1)`. The top self-intersection number `(H^d)_ℙ` is `1`. Here `ℙ` is either the projective
spectrum of the symmetric algebra of a `k`-vector space of dimension `d + 1`, or the polynomial
projective space `Proj k[Xⱼ | j ∈ J]` with `d + 1` variables.

For `n ≥ 0` the higher cohomology of `𝒪(n)` vanishes and `H⁰(ℙ, 𝒪(n))` has a basis of the
monomials of degree `n`, so `χ(ℙ, 𝒪(n)) = binom(n + d, d)`. This is the value at `n` of the
polynomial `q = (n + d)(n + d - 1) ⋯ (n + 1) / d!`, whose leading coefficient is `1 / d!`. The
self-intersection number `(H^d)` is `d!` times the leading coefficient of such a polynomial
(`LineBundleClass.coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff`), so `(H^d) = 1`.

The number `(H^d) = 1` normalizes the degrees of rational self-maps of projective space: a
morphism pulling `H` back to `aH` has `k`-th degree `a^k (H^d) = a^k`.

## Main declarations

* `TauCeti.SymmetricAlgebra.eulerIntersectionNumber_twistingSheaf_one`: `(H^d) = 1` on the
  projective spectrum of the symmetric algebra of a vector space of dimension `d + 1`.
* `AlgebraicGeometry.Proj.eulerIntersectionNumber_twistingSheaf_one`: `(H^d) = 1` on the
  polynomial projective space with `d + 1` variables.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.5.1 for the cohomology of `𝒪(n)`, and
  Exercise III.5.2 for the Euler characteristic polynomial.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.SymmetricAlgebra

variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M]

local notation "𝒮" => homogeneousSubmodule k M

/-- On projective space of dimension `d`, the Euler characteristic of `𝒪(n)` for `n ≥ 0` is the
number `binom(n + d, d)` of monomials of degree `n` in `d + 1` variables. -/
private theorem twistedEulerChar_zpow_twistingSheaf_one {d : ℕ}
    (h : Module.finrank k M = d + 1) (n : ℕ) :
    Scheme.Modules.twistedEulerChar k (InvertibleSheaf.trivial (Proj 𝒮)).obj
        (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ n) =
      ((n + d).choose d : ℤ) := by
  have : Module.Finite k M := Module.finite_of_finrank_eq_succ h
  let b := Module.finBasis k M
  rw [← zpow_natCast, ← lineBundleClass_twistingSheaf_eq_zpow,
    Scheme.Modules.twistedEulerChar_trivial_mk,
    Scheme.Modules.lengthEulerChar_eq_eulerCharBelow k _ (n := 1) fun i hi ↦
      b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
        (by rw [Fintype.card_fin]; omega) hi,
    Scheme.Modules.eulerCharBelow_succ]
  have : Nonempty (Fin (Module.finrank k M)) := ⟨⟨0, by omega⟩⟩
  rw [finrank_cohomology_zero_twistingSheaf n b, Fintype.card_fin, h, Nat.multichoose_eq,
    show d + 1 + n - 1 = n + d by omega, Nat.choose_symm_add]
  simp

/-- The polynomial `(n + d)(n + d - 1) ⋯ (n + 1) / d!`, whose value at `n ∈ ℕ` is
`binom(n + d, d)`. -/
private noncomputable def binomialPolynomial (d : ℕ) : ℚ[X] :=
  C ((d.factorial : ℚ)⁻¹) * (descPochhammer ℚ d).comp (X + C (d : ℚ))

private theorem eval_binomialPolynomial (d n : ℕ) :
    (binomialPolynomial d).eval (n : ℚ) = ((n + d).choose d : ℚ) := by
  have hd : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  rw [binomialPolynomial, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

private theorem natDegree_binomialPolynomial_le (d : ℕ) : (binomialPolynomial d).natDegree ≤ d := by
  refine natDegree_C_mul_le _ _ |>.trans ?_
  rw [natDegree_comp, descPochhammer_natDegree, natDegree_X_add_C, mul_one]

private theorem coeff_binomialPolynomial (d : ℕ) :
    (binomialPolynomial d).coeff d = ((d.factorial : ℚ))⁻¹ := by
  have hmonic : ((descPochhammer ℚ d).comp (X + C (d : ℚ))).Monic :=
    (monic_descPochhammer ℚ d).comp_X_add_C _
  have hdeg : ((descPochhammer ℚ d).comp (X + C (d : ℚ))).natDegree = d := by
    rw [natDegree_comp, descPochhammer_natDegree, natDegree_X_add_C, mul_one]
  have h1 : ((descPochhammer ℚ d).comp (X + C (d : ℚ))).coeff d = 1 := by
    rw [← hmonic.coeff_natDegree, hdeg]
  rw [binomialPolynomial, coeff_C_mul, h1, mul_one]

/-- **The degree of projective space.** On the projective spectrum `ℙ` of the symmetric algebra of
a vector space `M` of dimension `d + 1` over `k`, the top self-intersection number `(H^d)` of the
class `H` of `𝒪(1)` is `1`. The `d` factors are indexed by any type `ι` with `d` elements. -/
theorem eulerIntersectionNumber_twistingSheaf_one {ι : Type*} [Fintype ι]
    (h : Module.finrank k M = Fintype.card ι + 1) :
    LineBundleClass.eulerIntersectionNumber k
      (fun _ : ι ↦ LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩) = 1 := by
  have hd : ((Fintype.card ι).factorial : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card ι).factorial_ne_zero
  have := LineBundleClass.coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff k
    (a := LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩) (ι := ι)
    (natDegree_binomialPolynomial_le _) fun n _ ↦ by
      rw [eval_binomialPolynomial, twistedEulerChar_zpow_twistingSheaf_one h]
      push_cast
      rfl
  rw [coeff_binomialPolynomial, mul_inv_cancel₀ hd] at this
  exact_mod_cast this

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
`ℙ^J_k = Proj k[Xⱼ | j ∈ J]` over a field `k` with `d + 1` variables, the top self-intersection
number `(H^d)` of the class `H` of `𝒪(1)` is `1`. The `d` factors are indexed by any type `ι` with
`d` elements. -/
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
