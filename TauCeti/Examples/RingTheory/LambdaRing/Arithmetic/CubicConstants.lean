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
import TauCeti.Algebra.Algebra.Hom
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Etale.StandardEtale.Irreducible

/-!
# Check: the constant `∛2` over `ℤ[∛2, 1/6]` is not in the Taylor equalizer

Let `R = ℤ[∛2, 1/6] = ℤ[x, 1/6]/(x³ - 2)`. Here `ℤ[∛2]` is the ring of integers of `ℚ(∛2)`, whose
discriminant is `-108 = -2² · 3³`. The ring `R` is étale over `ℤ`, presented by `f = x³ - 2` and
`g = 6`: the derivative `3 x²` of `f` is invertible, as `3 x² · x - 3 f = 6`.

Ring homomorphisms `R → S` correspond to the cube roots of `2` in `S`, for a ring `S` in which `6`
is invertible (`TauCeti.CubicConstantsExamples.lift`, `TauCeti.CubicConstantsExamples.ringHom_ext`).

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
  `∛2` (`TauCeti.CubicConstantsExamples.map_cbrtTwo`) and is the identity
  (`TauCeti.CubicConstantsExamples.ringHom_eq_id`), and `φ_5` is not the completion of a ring
  endomorphism of `R`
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
  cond := ⟨X, -3, 1, by
    simp only [derivative_sub, derivative_X_pow, derivative_ofNat, map_natCast]
    ring⟩

/-- There is a homomorphism `ℤ[∛2, 1 / 6] → S` sending `∛2` to `x` exactly when `x ^ 3 = 2` and `6`
is invertible in `S`. -/
theorem hasMap_iff {S : Type*} [CommRing S] [Algebra ℤ S] (x : S) :
    cubicPresentation.HasMap x ↔ x ^ 3 = 2 ∧ IsUnit (6 : S) := by
  simp [StandardEtalePair.HasMap, cubicPresentation, sub_eq_zero, map_ofNat]

/-- The étale `ℤ`-algebra `ℤ[∛2, 1 / 6]`. -/
def Cubic : Type := cubicPresentation.Ring

instance : CommRing Cubic := inferInstanceAs (CommRing cubicPresentation.Ring)

/-- The identity, as a ring isomorphism from the presentation to `Cubic`. The two rings carry
different `ℤ`-algebra structures: the presentation that of a quotient of a polynomial ring over `ℤ`,
and `Cubic` the canonical one of a ring. The declarations below use this isomorphism, and do not
unfold `Cubic`. -/
def cubicEquiv : cubicPresentation.Ring ≃+* Cubic :=
  RingEquiv.refl cubicPresentation.Ring

instance : Algebra.Etale ℤ Cubic :=
  .of_equiv (AlgEquiv.ofCommutes cubicEquiv fun n ↦ by simp only [eq_intCast, map_intCast])

/-- The cube root `∛2` of `2`. -/
def cbrtTwo : Cubic := cubicEquiv cubicPresentation.X

/-- `∛2` is a cube root of `2`. -/
@[simp]
theorem cbrtTwo_pow_three : cbrtTwo ^ 3 = 2 := by
  rw [cbrtTwo, ← map_pow, ((hasMap_iff _).1 cubicPresentation.hasMap_X).1, map_ofNat]

/-- `6` is invertible in `ℤ[∛2, 1 / 6]`. -/
theorem isUnit_six : IsUnit (6 : Cubic) := by
  rw [← map_ofNat cubicEquiv 6]
  exact ((hasMap_iff _).1 cubicPresentation.hasMap_X).2.map cubicEquiv

/-- The ring homomorphism `ℤ[∛2, 1 / 6] → S` sending `∛2` to a cube root `x` of `2`, for a ring `S`
in which `6` is invertible. -/
def lift {S : Type*} [CommRing S] (x : S) (hx : x ^ 3 = 2) (h6 : IsUnit (6 : S)) : Cubic →+* S :=
  (cubicPresentation.lift x ((hasMap_iff x).2 ⟨hx, h6⟩)).toRingHom.comp cubicEquiv.symm.toRingHom

@[simp]
theorem lift_cbrtTwo {S : Type*} [CommRing S] (x : S) (hx : x ^ 3 = 2) (h6 : IsUnit (6 : S)) :
    lift x hx h6 cbrtTwo = x := by
  simp [lift, cbrtTwo]

/-- Ring homomorphisms out of `ℤ[∛2, 1 / 6]` are equal if they agree on `∛2`. -/
@[ext]
theorem ringHom_ext {S : Type*} [CommRing S] {f g : Cubic →+* S} (h : f cbrtTwo = g cbrtTwo) :
    f = g := by
  have key : (f.comp cubicEquiv.toRingHom).toIntAlgHom' =
      (g.comp cubicEquiv.toRingHom).toIntAlgHom' :=
    StandardEtalePair.hom_ext (by simpa [cbrtTwo] using h)
  ext r
  simpa using DFunLike.congr_fun key (cubicEquiv.symm r)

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

/-- The reduction `ℤ[∛2, 1 / 6] → 𝔽₅[x]/(x³ - 2)` modulo `5`, sending `∛2` to the class of `x`. -/
def reduce : Cubic →+* Reduction :=
  lift (AdjoinRoot.root _) root_pow_three <| by
    have h5 : (5 : Reduction) = 0 := by exact_mod_cast natCast_five_reduction
    rw [show (6 : Reduction) = 1 by linear_combination h5]
    exact isUnit_one

@[simp]
theorem reduce_cbrtTwo : reduce cbrtTwo = AdjoinRoot.root _ :=
  lift_cbrtTwo ..

/-! ### The Frobenius at `5` moves `∛2` -/

/-- The completed Frobenius `φ_5` of the `5`-adic completion of `ℤ[∛2, 1 / 6]` does not fix `∛2`:
modulo `5` it is the `5`-th power map, and `∛2 ^ 5 = 2 ∛2 ^ 2` differs from `∛2` modulo `5`. -/
theorem completedEtaleFrobenius_cbrtTwo_ne :
    (cubicPair.isFrobeniusLift_adams_base 5).completedEtaleFrobenius Cubic
      (algebraMap Cubic _ cbrtTwo) ≠ algebraMap Cubic _ cbrtTwo := fun h ↦ by
  -- The reduction modulo `5` extends to the `5`-adic completion.
  have h5 : (Ideal.span {((5 : ℕ) : Cubic)}).map reduce ≤ ⊥ := by
    rw [Ideal.map_span_natCast, natCast_five_reduction, Ideal.span_singleton_zero]
  have key := ((cubicPair.isFrobeniusLift_adams_base 5).isFrobeniusLift_completedEtaleFrobenius
    Cubic).map_apply_eq_pow natCast_five_reduction (AdicCompletion.liftOfComplete reduce h5)
    (algebraMap Cubic _ cbrtTwo)
  rw [h, AdicCompletion.liftOfComplete_algebraMap, reduce_cbrtTwo] at key
  exact root_pow_five_ne key.symm

/-- **The constant `∛2` is not glued.** The constant family of `∛2` does not lie in the Taylor
equalizer of the pair `(ℤ, ℤ[∛2, 1 / 6])`, as the Frobenius `φ_5` moves `∛2`. -/
theorem constantFamily_cbrtTwo_notMem_taylorEqualizer :
    cubicPair.constantFamily cbrtTwo ∉ cubicPair.taylorEqualizer := fun h ↦
  completedEtaleFrobenius_cbrtTwo_ne
    ((constantFamily_mem_taylorEqualizer_iff (P := cubicPair) cbrtTwo).mp h 5)

/-! ### Ring endomorphisms fix `∛2` -/

/-- The reduction `ℤ[∛2, 1 / 6] → 𝔽₅` sending `∛2` to the root `3` of `x³ - 2` modulo `5`. -/
def reduceRoot : Cubic →+* ZMod 5 :=
  lift 3 (by decide) (by rw [show (6 : ZMod 5) = 1 by decide]; exact isUnit_one)

@[simp]
theorem reduceRoot_cbrtTwo : reduceRoot cbrtTwo = 3 :=
  lift_cbrtTwo ..

/-- `ℤ[∛2, 1 / 6]` is a domain, as a standard étale algebra whose polynomial `X ^ 3 - 2` is prime:
by Gauss's lemma, it is irreducible over `ℤ` since it is over `ℚ`. -/
instance : IsDomain Cubic := by
  have hmonic : (X ^ 3 - 2 : ℤ[X]).Monic := by monicity!
  have hirr : Irreducible (X ^ 3 - 2 : ℤ[X]) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).2
      (by simpa using irreducible_X_pow_three_sub_two)
  let P : StandardEtalePresentation ℤ cubicPresentation.Ring :=
    ⟨cubicPresentation, cubicPresentation.X, cubicPresentation.hasMap_X, by
      simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
  -- By definition, the polynomial `f` of `cubicPresentation` is `X ^ 3 - 2`.
  have : NoZeroDivisors cubicPresentation.Ring :=
    P.noZeroDivisors_of_prime (p := P.f) hirr.prime dvd_rfl (m := 0) (by simp)
  have : NoZeroDivisors Cubic :=
    cubicEquiv.symm.injective.noZeroDivisors _ (map_zero _) (map_mul _)
  have : Nontrivial Cubic := reduceRoot.domain_nontrivial
  exact NoZeroDivisors.to_isDomain Cubic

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
@[simp]
theorem map_cbrtTwo (σ : Cubic →+* Cubic) : σ cbrtTwo = cbrtTwo :=
  eq_cbrtTwo_of_pow_three_eq_two (by rw [← map_pow, cbrtTwo_pow_three, map_ofNat])

/-- The only ring endomorphism of `ℤ[∛2, 1 / 6]` is the identity. -/
theorem ringHom_eq_id (σ : Cubic →+* Cubic) : σ = RingHom.id Cubic :=
  ringHom_ext (by simp)

/-- **The Frobenius `φ_5` is not global.** No ring endomorphism of `ℤ[∛2, 1 / 6]` extends to the
completed Frobenius `φ_5` of its `5`-adic completion, since it would fix `∛2`. -/
theorem not_exists_ringHom_completedEtaleFrobenius_eq :
    ¬∃ σ : Cubic →+* Cubic, ∀ r, (cubicPair.isFrobeniusLift_adams_base 5).completedEtaleFrobenius
      Cubic (algebraMap Cubic _ r) = algebraMap Cubic _ (σ r) := fun ⟨σ, hσ⟩ ↦
  completedEtaleFrobenius_cbrtTwo_ne ((hσ cbrtTwo).trans (by rw [map_cbrtTwo]))

end TauCeti.CubicConstantsExamples
