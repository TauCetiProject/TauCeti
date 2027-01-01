/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Taylor.Constant

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import TauCeti.FieldTheory.GaloisGroups.Cubic

/-!
# Check: the constant `∛2` over `ℤ[∛2, 1/6]` is not in the Taylor equalizer

Let `R = ℤ[∛2, 1/6] = ℤ[x, 1/6]/(x³ - 2)`. Here `ℤ[∛2]` is the ring of integers of `ℚ(∛2)`, whose
discriminant is `-108 = -2² · 3³`. The ring `R` is étale over `ℤ`, presented by `f = x³ - 2` and
`g = 6`: the derivative `3 x²` of `f` is invertible, as `3 x² · x - 3 f = 6`.

The constant family of `r ∈ R` lies in the Taylor equalizer of the pair `(ℤ, R)` exactly when every
completed Frobenius `φ_p` fixes `r`
(`TauCeti.EtaleLambdaPair.constantFamily_mem_taylorEqualizer_iff`). This fails for `r = ∛2` at
`p = 5`. Modulo `5` the polynomial `x³ - 2 = (x - 3)(x² + 3x + 4)` has an irreducible quadratic
factor (`TauCeti.CubicConstantsExamples.X_pow_three_sub_two_eq_mul`,
`TauCeti.CubicConstantsExamples.irreducible_X_sq_add_three_mul_X_add_four`), and `φ_5` moves the
quadratic component of `∛2`. Concretely, in `R / 5R = 𝔽₅[x]/(x³ - 2)` one has `x⁵ = 2 x² ≠ x`,
while `φ_5 (x) ≡ x⁵` modulo `5`. So:

* `φ_5` does not fix `∛2`
  (`TauCeti.CubicConstantsExamples.completedEtaleFrobenius_cbrtTwo_ne`), and the constant family of
  `∛2` is not glued
  (`TauCeti.CubicConstantsExamples.constantFamily_cbrtTwo_notMem_taylorEqualizer`). The constants
  do not embed `R` into the Taylor equalizer.
* `R` is a domain in which `∛2` is the only cube root of `2`: another one would reduce to a root of
  `t² + 3t + 4` in `𝔽₅`, under the reduction `∛2 ↦ 3`. Hence every ring endomorphism of `R` fixes
  `∛2` (`TauCeti.CubicConstantsExamples.map_cbrtTwo`), and `φ_5` is not the completion of a
  ring endomorphism of `R`
  (`TauCeti.CubicConstantsExamples.not_exists_ringHom_completedEtaleFrobenius_eq`).

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Remark 2.8 and §2.11,
  pp. 16–17.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti.CubicConstantsExamples

open ArithmeticLambdaStructure DeltaRing EtaleLambdaPair

/-- The polynomials `f = X ^ 3 - 2` and `g = 6`, which present `ℤ[∛2, 1 / 6]`. The derivative
`3 X ^ 2` is invertible, since `3 X ^ 2 * X - 3 * (X ^ 3 - 2) = 6`. -/
def cubicPresentation : StandardEtalePair ℤ where
  f := X ^ 3 - 2
  monic_f := by monicity!
  g := 6
  cond := ⟨X, -3, 1, by simp; ring⟩

/-- The étale `ℤ`-algebra `ℤ[∛2, 1 / 6]`. -/
def Cubic : Type := cubicPresentation.Ring

instance : CommRing Cubic := inferInstanceAs (CommRing cubicPresentation.Ring)

/-- The identity, as a ring isomorphism from the presentation to `Cubic`. The two rings carry
different `ℤ`-algebra structures: the presentation that of a quotient of a polynomial ring over `ℤ`,
and `Cubic` the canonical one of a ring. The declarations below use this isomorphism, and do not
unfold `Cubic`. -/
def cubicEquiv : cubicPresentation.Ring ≃+* Cubic :=
  RingEquiv.refl cubicPresentation.Ring

instance : Algebra.Etale ℤ Cubic := .of_equiv cubicEquiv.toIntAlgEquiv

/-- The cube root `∛2` of `2`. -/
def cbrtTwo : Cubic := cubicEquiv cubicPresentation.X

/-- The pair `(ℤ, ℤ[∛2, 1 / 6])`. -/
abbrev cubicPair : EtaleLambdaPair.{0, 0} :=
  .of isPerfectlyCovered_int Cubic

/-! ### Reduction modulo `5` -/

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Modulo `5`, `x³ - 2 = (x - 3)(x² + 3x + 4)`. -/
theorem X_pow_three_sub_two_eq_mul :
    (X ^ 3 - 2 : (ZMod 5)[X]) = (X - 3) * (X ^ 2 + 3 * X + 4) := by
  have h5 : (5 : (ZMod 5)[X]) = 0 := by
    rw [← map_ofNat C 5, show (5 : ZMod 5) = 0 by decide, map_zero]
  linear_combination (X + 2) * h5

/-- The quadratic factor `x² + 3x + 4` of `x³ - 2` modulo `5` is irreducible: it has no root in
`𝔽₅`. -/
theorem irreducible_X_sq_add_three_mul_X_add_four :
    Irreducible (X ^ 2 + 3 * X + 4 : (ZMod 5)[X]) := by
  have hdeg : (X ^ 2 + 3 * X + 4 : (ZMod 5)[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun t ↦ ?_
  simp only [IsRoot.def, eval_add, eval_pow, eval_mul, eval_X, eval_ofNat]
  revert t
  decide

/-- The reduction `𝔽₅[x]/(x³ - 2)` of `ℤ[∛2, 1 / 6]` modulo `5`. -/
abbrev Reduction : Type := AdjoinRoot (X ^ 3 - 2 : (ZMod 5)[X])

/-- `5` vanishes in `𝔽₅[x]/(x³ - 2)`. -/
theorem natCast_five_reduction : ((5 : ℕ) : Reduction) = 0 := by
  rw [← map_natCast (algebraMap (ZMod 5) Reduction), ZMod.natCast_self, map_zero]

/-- The class of `x` in `𝔽₅[x]/(x³ - 2)` is a cube root of `2`. -/
theorem root_pow_three : AdjoinRoot.root (X ^ 3 - 2 : (ZMod 5)[X]) ^ 3 = 2 := by
  have h := AdjoinRoot.mk_self (f := (X ^ 3 - 2 : (ZMod 5)[X]))
  rw [map_sub, map_pow, AdjoinRoot.mk_X, map_ofNat] at h
  exact sub_eq_zero.mp h

/-- In `𝔽₅[x]/(x³ - 2)` the class of `x` is not fixed by the Frobenius: `x⁵ = 2 x² ≠ x`. -/
theorem root_pow_five_ne : AdjoinRoot.root (X ^ 3 - 2 : (ZMod 5)[X]) ^ 5 ≠ AdjoinRoot.root _ := by
  have hmonic : (X ^ 3 - 2 : (ZMod 5)[X]).Monic := by monicity!
  have hdeg : (2 * X ^ 2 - X : (ZMod 5)[X]).degree = 2 := by compute_degree!
  have hdeg3 : (X ^ 3 - 2 : (ZMod 5)[X]).degree = 3 := by compute_degree!
  intro h
  -- `2 x² - x` has degree `2 < 3`, so its class is nonzero, but it is `x⁵ - x = 0`.
  refine AdjoinRoot.mk_ne_zero_of_degree_lt hmonic (ne_zero_of_degree_gt (n := 0) (by
    rw [hdeg]; decide)) (by rw [hdeg, hdeg3]; decide) ?_
  rw [map_sub, map_mul, map_pow, AdjoinRoot.mk_X, map_ofNat]
  linear_combination (-AdjoinRoot.root (X ^ 3 - 2 : (ZMod 5)[X]) ^ 2) * root_pow_three + h

/-- The class of `x` in `𝔽₅[x]/(x³ - 2)` is the image of `∛2` under a homomorphism out of
`ℤ[∛2, 1 / 6]`. -/
theorem hasMap_root : cubicPresentation.HasMap (AdjoinRoot.root (X ^ 3 - 2 : (ZMod 5)[X])) := by
  have h5 : (5 : Reduction) = 0 := by exact_mod_cast natCast_five_reduction
  have h6 : (6 : Reduction) = 1 := by linear_combination h5
  refine ⟨?_, ?_⟩
  · simp only [cubicPresentation, map_sub, map_pow, aeval_X, map_ofNat, root_pow_three, sub_self]
  · simp only [cubicPresentation, map_ofNat, h6, isUnit_one]

/-- The reduction `ℤ[∛2, 1 / 6] → 𝔽₅[x]/(x³ - 2)` modulo `5`, sending `∛2` to the class of `x`. -/
def reduce : Cubic →+* Reduction :=
  (cubicPresentation.lift _ hasMap_root).toRingHom.comp cubicEquiv.symm.toRingHom

theorem reduce_cbrtTwo : reduce cbrtTwo = AdjoinRoot.root _ := by
  simp [reduce, cbrtTwo]

/-- The reduction modulo `5`, extended to the `5`-adic completion of `ℤ[∛2, 1 / 6]`. -/
def completionReduce : AdicCompletion (Ideal.span {((5 : ℕ) : Cubic)}) Cubic →+* Reduction :=
  (Ideal.Quotient.lift _ reduce fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_natCast, natCast_five_reduction, mul_zero]).comp
    (AdicCompletion.evalOneₐ _).toRingHom

theorem completionReduce_algebraMap (r : Cubic) :
    completionReduce (algebraMap Cubic _ r) = reduce r := by
  simp [completionReduce]

/-! ### The Frobenius at `5` moves `∛2` -/

/-- The completed Frobenius `φ_5` of the `5`-adic completion of `ℤ[∛2, 1 / 6]` does not fix `∛2`:
modulo `5` it is the `5`-th power map, and `∛2 ^ 5 = 2 ∛2 ^ 2` differs from `∛2` modulo `5`. -/
theorem completedEtaleFrobenius_cbrtTwo_ne :
    (cubicPair.isFrobeniusLift_adams_base 5).completedEtaleFrobenius Cubic
      (algebraMap Cubic _ cbrtTwo) ≠ algebraMap Cubic _ cbrtTwo := fun h ↦ by
  have key := ((cubicPair.isFrobeniusLift_adams_base 5).isFrobeniusLift_completedEtaleFrobenius
    Cubic).map_apply_eq_pow natCast_five_reduction completionReduce (algebraMap Cubic _ cbrtTwo)
  rw [h, completionReduce_algebraMap, reduce_cbrtTwo] at key
  exact root_pow_five_ne key.symm

/-- **The constant `∛2` is not glued.** The constant family of `∛2` does not lie in the Taylor
equalizer of the pair `(ℤ, ℤ[∛2, 1 / 6])`, as the Frobenius `φ_5` moves `∛2`. -/
theorem constantFamily_cbrtTwo_notMem_taylorEqualizer :
    cubicPair.constantFamily cbrtTwo ∉ cubicPair.taylorEqualizer := fun h ↦
  completedEtaleFrobenius_cbrtTwo_ne
    ((constantFamily_mem_taylorEqualizer_iff (P := cubicPair) cbrtTwo).mp h 5)

/-! ### Ring endomorphisms fix `∛2` -/

/-- `∛2` is a cube root of `2`. -/
theorem cbrtTwo_pow_three : cbrtTwo ^ 3 = 2 := by
  have h : aeval cubicPresentation.X (X ^ 3 - 2 : ℤ[X]) = 0 := cubicPresentation.hasMap_X.1
  rw [map_sub, map_pow, aeval_X, map_ofNat, sub_eq_zero] at h
  rw [cbrtTwo, ← map_pow, h, map_ofNat]

/-- `ℤ[∛2, 1 / 6]` is a domain, as a localization of the domain `ℤ[X]/(X ^ 3 - 2)`: by Gauss's
lemma, `X ^ 3 - 2` is irreducible over `ℤ` since it is over `ℚ`. -/
instance : IsDomain Cubic := by
  have hmonic : (X ^ 3 - 2 : ℤ[X]).Monic := by monicity!
  have hdeg : (X ^ 3 - 2 : ℤ[X]).degree = 3 := by compute_degree!
  have hirr : Irreducible (X ^ 3 - 2 : ℤ[X]) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).2
      (by simpa using irreducible_X_pow_three_sub_two)
  -- By definition, `cubicPresentation` is the pair `f = X ^ 3 - 2` and `g = 6`.
  have := AdjoinRoot.isDomain_of_prime (f := cubicPresentation.f) hirr.prime
  have h6 : AdjoinRoot.mk cubicPresentation.f cubicPresentation.g ≠ 0 := by
    rw [show cubicPresentation.g = C 6 from (C_ofNat 6).symm, AdjoinRoot.mk_C]
    exact (map_ne_zero_iff _ (AdjoinRoot.of.injective_of_monic_of_degree_pos hmonic
      (by rw [hdeg]; decide))).2 (by norm_num)
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h6)
  -- Only the injectivity of this isomorphism is used. Keeping it opaque, rather than elaborating
  -- it against a stated type, avoids comparing the two `ℤ`-algebra structures of its target.
  have e := cubicPresentation.equivAwayAdjoinRoot
  exact Function.Injective.isDomain (RingHomClass.toRingHom e |>.comp
      (cubicEquiv.symm : Cubic →+* cubicPresentation.Ring))
    ((EquivLike.injective e).comp cubicEquiv.symm.injective)

/-- The reduction `ℤ[∛2, 1 / 6] → 𝔽₅` sending `∛2` to the root `3` of `x³ - 2` modulo `5`. -/
def reduceRoot : Cubic →+* ZMod 5 :=
  (cubicPresentation.lift (3 : ZMod 5)
    ⟨by simp only [cubicPresentation, map_sub, map_pow, aeval_X, map_ofNat]; decide, by
      simp only [cubicPresentation, map_ofNat]
      rw [show (6 : ZMod 5) = 1 by decide]
      exact isUnit_one⟩).toRingHom.comp cubicEquiv.symm.toRingHom

theorem reduceRoot_cbrtTwo : reduceRoot cbrtTwo = 3 := by
  simp only [reduceRoot, cbrtTwo, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, RingEquiv.symm_apply_apply, AlgHom.toRingHom_eq_coe]
  exact cubicPresentation.lift_X _ _

/-- `∛2` is the only cube root of `2` in `ℤ[∛2, 1 / 6]`. Another one `y` would be a root of
`y² + ∛2 y + ∛2²`, hence its image in `𝔽₅` a root of `t² + 3 t + 4`, which has none. -/
theorem eq_cbrtTwo_of_pow_three_eq_two {y : Cubic} (hy : y ^ 3 = 2) : y = cbrtTwo := by
  have h : (y - cbrtTwo) * (y ^ 2 + cbrtTwo * y + cbrtTwo ^ 2) = 0 := by
    linear_combination hy - cbrtTwo_pow_three
  refine sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right fun h' ↦ ?_)
  have h5 := congrArg reduceRoot h'
  rw [map_add, map_add, map_mul, map_pow, map_pow, reduceRoot_cbrtTwo, map_zero] at h5
  revert h5
  generalize reduceRoot y = t
  revert t
  decide

/-- **Every ring endomorphism of `ℤ[∛2, 1 / 6]` fixes `∛2`.** -/
theorem map_cbrtTwo (σ : Cubic →+* Cubic) : σ cbrtTwo = cbrtTwo :=
  eq_cbrtTwo_of_pow_three_eq_two (by rw [← map_pow, cbrtTwo_pow_three, map_ofNat])

/-- **The Frobenius `φ_5` is not global.** No ring endomorphism of `ℤ[∛2, 1 / 6]` extends to the
completed Frobenius `φ_5` of its `5`-adic completion, since it would fix `∛2`. -/
theorem not_exists_ringHom_completedEtaleFrobenius_eq :
    ¬∃ σ : Cubic →+* Cubic, ∀ r, (cubicPair.isFrobeniusLift_adams_base 5).completedEtaleFrobenius
      Cubic (algebraMap Cubic _ r) = algebraMap Cubic _ (σ r) := fun ⟨σ, hσ⟩ ↦
  completedEtaleFrobenius_cbrtTwo_ne ((hσ cbrtTwo).trans (by rw [map_cbrtTwo]))

end TauCeti.CubicConstantsExamples
