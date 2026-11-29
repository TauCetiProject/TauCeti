/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Basic

/-!
# Kac's word operators on the tensor algebra

For a commutative ring `K`, a `K`-module `H`, and families `α : I → Module.Dual K H`, `h : I → H`,
and `μ : Module.Dual K H`, this file defines Kac's operators on the tensor algebra
`K[FreeMonoid I]` and verifies their commutator identities.

On a word `w = j₁ ⋯ jₛ`:

* `lowering i` (`fᵢ`) acts by left multiplication by the letter `i`;
* `cartanAction α μ x` (`x ∈ H`) acts by the scalar `(μ - α(w))(x)`, where `α(w)` is the sum
  `rootSum α w` of the functionals `α j` along `w`;
* `raising α μ h k` (`eₖ`) acts by `eₖ 1 = 0` and
  `eₖ (j w) = j (eₖ w) + δⱼₖ (μ - α(w))(hₖ) w`.

For a `TauCeti.CartanRealization` `R` over a field `K`, specializing `α = R.root` and
`h = R.coroot` yields `TauCeti.KacMoody.satisfiesAuxRelations_wordRep`. The bundled lift of these
operators to the auxiliary Lie algebra is constructed in
`TauCeti/Algebra/Lie/KacMoody/Auxiliary.lean`, where under `Matrix.IsGeneralizedCartan A` it yields
`TauCeti.KacMoody.eq_zero_of_quotientTriangular_sum_eq_zero`, and hence Cartan injectivity
(`TauCeti/Algebra/Lie/KacMoody/CartanInjective.lean`), the one-sided Serre quotient
identifications (`TauCeti/Algebra/Lie/KacMoody/Triangular.lean`), and highest-weight existence
(`TauCeti/Algebra/Lie/KacMoody/HighestWeight/Existence.lean`).

## Main definitions

* `TauCeti.KacMoody.rootSum`: the sum of the family `α` along a word in `FreeMonoid I`.
* `TauCeti.KacMoody.wordWeightLinearMap`: the linear operator on `K[FreeMonoid I]` scaling each
  word `w` by `rootSum α w x`.
* `TauCeti.KacMoody.cartanAction`, `TauCeti.KacMoody.lowering`, and `TauCeti.KacMoody.raising`:
  the Cartan, lowering, and raising operators on `K[FreeMonoid I]`.

## Main results

* `TauCeti.KacMoody.wordWeightLinearMap_mul` and `TauCeti.KacMoody.wordWeightLinearMap_lie`:
  `wordWeightLinearMap α x` is a derivation for both the associative product and commutator bracket.
* `TauCeti.KacMoody.raising_one`, `TauCeti.KacMoody.raising_single_of_mul`, and
  `TauCeti.KacMoody.wordWeightLinearMap_raising_single`: action of `raising` on the empty word and
  on basis words, together with its weight shift.
* `TauCeti.KacMoody.satisfiesAuxRelations_wordRep`: `cartanAction R.root μ`,
  `raising R.root μ R.coroot`, and `lowering` satisfy `TauCeti.KacMoody.SatisfiesAuxRelations R`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Cambridge University Press, 1990,
  Theorem 1.2.
-/

public section

open LieAlgebra
open scoped MonoidAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

namespace KacMoody

section Lowering

open MonoidAlgebra

variable {I K : Type*} [CommRing K]

/-- The lowering operator: left multiplication by a letter. -/
noncomputable def lowering (i : I) : Module.End K K[FreeMonoid I] :=
  Algebra.lmul K K[FreeMonoid I] (single (FreeMonoid.of i) 1)

/-- `TauCeti.KacMoody.lowering` equals left multiplication by the single-letter basis element. -/
theorem lowering_eq_lmul (i : I) :
    lowering (K := K) i =
      Algebra.lmul K K[FreeMonoid I] (MonoidAlgebra.of K (FreeMonoid I) (.of i)) := by
  rw [lowering, MonoidAlgebra.of_apply]

/-- `TauCeti.KacMoody.lowering` acts by left multiplication by the single-letter monomial. -/
theorem lowering_apply (i : I) (y : K[FreeMonoid I]) :
    lowering i y = single (FreeMonoid.of i) 1 * y := by
  rw [lowering, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']

/-- Action of `TauCeti.KacMoody.lowering` on a monomial. -/
@[simp]
theorem lowering_single (i : I) (w : FreeMonoid I) (c : K) :
    lowering i (single w c) = single (FreeMonoid.of i * w) c := by
  rw [lowering_apply, single_mul_single, one_mul]

end Lowering

section WordRep

open MonoidAlgebra

variable {I K H : Type*} [CommRing K] [AddCommGroup H] [Module K H]
  (α : I → Module.Dual K H)

/-- The sum of the linear functionals `α` along a word. -/
def rootSum (w : FreeMonoid I) : Module.Dual K H :=
  (FreeMonoid.lift (Multiplicative.ofAdd ∘ α) w).toAdd

/-- The root sum of the empty word is zero. -/
@[simp]
theorem rootSum_one : rootSum α (1 : FreeMonoid I) = 0 := by
  rw [rootSum, map_one, toAdd_one]

/-- Prepending a letter adds its functional to the root sum. -/
theorem rootSum_of_mul (i : I) (w : FreeMonoid I) :
    rootSum α (.of i * w) = α i + rootSum α w := by
  simp [rootSum]

/-- The root sum of a single-letter word is its functional `α i`. -/
@[simp]
theorem rootSum_of (i : I) : rootSum α (.of i) = α i := by
  simp [rootSum]

/-- The root sum is additive under word concatenation. -/
@[simp]
theorem rootSum_mul (w w' : FreeMonoid I) :
    rootSum α (w * w') = rootSum α w + rootSum α w' := by
  simp [rootSum]

/-- The linear operator on the tensor algebra multiplying each word by the value at `x` of the
sum of `α` along it, as a linear function of `x ∈ H`. -/
noncomputable def wordWeightLinearMap : H →ₗ[K] Module.End K K[FreeMonoid I] :=
  ((MonoidAlgebra.basis (FreeMonoid I) K).constr K).toLinearMap ∘ₗ
    LinearMap.pi fun w => (rootSum α w).smulRight (single w (1 : K))

/-- Action of `TauCeti.KacMoody.wordWeightLinearMap` on a monomial. -/
@[simp]
theorem wordWeightLinearMap_single (x : H) (w : FreeMonoid I) (c : K) :
    wordWeightLinearMap α x (single w c) = rootSum α w x • single w c := by
  have hc : single w c = c • MonoidAlgebra.basis (FreeMonoid I) K w := by
    simp [basis_apply]
  rw [hc, map_smul, wordWeightLinearMap]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.constr_basis,
    LinearMap.pi_apply, LinearMap.smulRight_apply]
  simp [mul_comm]

/-- `TauCeti.KacMoody.wordWeightLinearMap` satisfies the Leibniz rule for multiplication on the
tensor algebra. -/
theorem wordWeightLinearMap_mul (x : H) (y z : K[FreeMonoid I]) :
    wordWeightLinearMap α x (y * z) =
      wordWeightLinearMap α x y * z + y * wordWeightLinearMap α x z := by
  let b := MonoidAlgebra.basis (FreeMonoid I) K
  have key : (LinearMap.mul K K[FreeMonoid I]).compr₂ (wordWeightLinearMap α x) =
      (LinearMap.mul K K[FreeMonoid I]).compl₁₂ (wordWeightLinearMap α x) LinearMap.id +
        (LinearMap.mul K K[FreeMonoid I]).compl₁₂ LinearMap.id (wordWeightLinearMap α x) :=
    b.ext fun w => b.ext fun w' => by
      simp [b, wordWeightLinearMap_single, single_mul_single, rootSum_mul, add_smul]
  exact LinearMap.congr_fun₂ key y z

/-- `TauCeti.KacMoody.wordWeightLinearMap` satisfies the Leibniz rule for the commutator bracket on
the tensor algebra. -/
theorem wordWeightLinearMap_lie (x : H) (a b : K[FreeMonoid I]) :
    wordWeightLinearMap α x ⁅a, b⁆ =
      ⁅wordWeightLinearMap α x a, b⁆ + ⁅a, wordWeightLinearMap α x b⁆ := by
  simp only [Ring.lie_def, map_sub, wordWeightLinearMap_mul]
  abel

/-- `D_x fⱼ = fⱼ D_x + αⱼ(x) fⱼ` for `D_x = wordWeightLinearMap α x`. -/
theorem wordWeightLinearMap_lowering (x : H) (j : I) (y : K[FreeMonoid I]) :
    wordWeightLinearMap α x (lowering j y) =
      lowering j (wordWeightLinearMap α x y) + α j x • lowering j y := by
  rw [lowering_apply, lowering_apply, wordWeightLinearMap_mul, wordWeightLinearMap_single,
    rootSum_of, add_comm, smul_mul_assoc]

variable (μ : Module.Dual K H)

/-- The Cartan operators: `x ∈ H` acts on a word `w` by `(μ - α(w))(x)`, where `α(w)` is the sum
of `α` along `w`. -/
noncomputable def cartanAction : H →ₗ[K] Module.End K K[FreeMonoid I] :=
  μ.smulRight 1 - wordWeightLinearMap α

/-- Action of `TauCeti.KacMoody.cartanAction` on any element of the tensor algebra. -/
theorem cartanAction_apply (x : H) (y : K[FreeMonoid I]) :
    cartanAction α μ x y = μ x • y - wordWeightLinearMap α x y := by
  simp [cartanAction]

/-- Action of `TauCeti.KacMoody.cartanAction` on a monomial. -/
@[simp]
theorem cartanAction_single (x : H) (w : FreeMonoid I) (c : K) :
    cartanAction α μ x (single w c) = (μ x - rootSum α w x) • single w c := by
  simp [cartanAction, wordWeightLinearMap_single, sub_smul]

/-- The Cartan operators on the tensor algebra commute. -/
theorem lie_cartanAction_cartanAction (x y : H) :
    ⁅cartanAction α μ x, cartanAction α μ y⁆ = 0 := by
  refine (MonoidAlgebra.basis (FreeMonoid I) K).ext fun w => ?_
  simp only [basis_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    cartanAction_single, map_smul, smul_smul, mul_comm, sub_self, LinearMap.zero_apply]

/-- The commutator between `cartanAction` and `lowering`: `⁅h(x), fⱼ⁆ = -αⱼ(x) fⱼ`. -/
theorem lie_cartanAction_lowering (x : H) (j : I) :
    ⁅cartanAction α μ x, lowering j⁆ = -(α j x • lowering (K := K) j) := by
  refine (MonoidAlgebra.basis (FreeMonoid I) K).ext fun w => ?_
  simp only [basis_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.neg_apply, LinearMap.smul_apply, lowering_single, cartanAction_single,
    map_smul, rootSum_of_mul, LinearMap.add_apply]
  module

variable (h : I → H) [DecidableEq I]

/-- The raising operator `eₖ` on words: `eₖ 1 = 0` and
`eₖ (j w) = j (eₖ w) + δⱼₖ (μ - α(w))(hₖ) w`. -/
private noncomputable def raisingWord (k : I) (w : FreeMonoid I) : K[FreeMonoid I] :=
  w.mulRecOn 0 fun j w r => single (FreeMonoid.of j) 1 * r +
    if j = k then (μ (h k) - rootSum α w (h k)) • single w 1 else 0

/-- The raising operator `eₖ`, extended linearly from words. -/
noncomputable def raising (k : I) : Module.End K K[FreeMonoid I] :=
  (MonoidAlgebra.basis (FreeMonoid I) K).constr K (raisingWord α μ h k)

private theorem raising_single_one (k : I) (w : FreeMonoid I) :
    raising α μ h k (single w 1) = raisingWord α μ h k w := by
  rw [raising, ← basis_apply, Module.Basis.constr_basis]

private theorem raisingWord_one (k : I) : raisingWord α μ h k 1 = 0 := by
  simp [raisingWord]

private theorem raisingWord_of_mul (k j : I) (w : FreeMonoid I) :
    raisingWord α μ h k (.of j * w) = single (FreeMonoid.of j) 1 * raisingWord α μ h k w +
      if j = k then (μ (h k) - rootSum α w (h k)) • single w 1 else 0 := by
  simp [raisingWord]

/-- `TauCeti.KacMoody.raising` kills the empty word `1`. -/
@[simp]
theorem raising_one (k : I) : raising α μ h k (1 : K[FreeMonoid I]) = 0 := by
  rw [MonoidAlgebra.one_def, raising_single_one, raisingWord_one]

/-- Recursive formula for `TauCeti.KacMoody.raising` on a nonempty basis word. -/
theorem raising_single_of_mul (k j : I) (w : FreeMonoid I) :
    raising α μ h k (single (.of j * w) 1) =
      single (FreeMonoid.of j) 1 * raising α μ h k (single w 1) +
        if j = k then (μ (h k) - rootSum α w (h k)) • single w 1 else 0 := by
  simp [raising_single_one, raisingWord_of_mul]

/-- `eₖ fⱼ = fⱼ eₖ + δⱼₖ hₖ` on the tensor algebra. -/
theorem raising_lowering (k j : I) (y : K[FreeMonoid I]) :
    raising α μ h k (lowering j y) = lowering j (raising α μ h k y) +
      if j = k then cartanAction α μ (h k) y else 0 := by
  let b := MonoidAlgebra.basis (FreeMonoid I) K
  have key : raising α μ h k ∘ₗ lowering j = lowering j ∘ₗ raising α μ h k +
      if j = k then cartanAction α μ (h k) else 0 :=
    b.ext fun w => by
      rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, basis_apply,
        lowering_single, raising_single_of_mul, lowering_apply]
      split_ifs <;> simp [cartanAction_single, sub_smul]
  have := LinearMap.congr_fun key y
  split_ifs at this ⊢ <;> simpa using this

/-- The raising operator decreases the word's root sum by `αₖ`, and therefore increases its Cartan
weight `μ - α(w)` by `αₖ`. -/
theorem wordWeightLinearMap_raising_single (x : H) (k : I) (w : FreeMonoid I) :
    wordWeightLinearMap α x (raising α μ h k (single w 1)) =
      (rootSum α w x - α k x) • raising α μ h k (single w 1) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [← MonoidAlgebra.one_def]
  | of_mul j w ih =>
    rw [raising_single_of_mul, map_add, ← lowering_apply, wordWeightLinearMap_lowering, ih,
      rootSum_of_mul]
    split_ifs with hjk
    · subst hjk
      simp only [map_smul, wordWeightLinearMap_single, LinearMap.add_apply, smul_add, smul_smul,
        lowering_apply]
      module
    · simp only [map_zero, add_zero, map_smul, lowering_apply, LinearMap.add_apply]
      module

/-- Bracket of a Cartan operator with a raising operator: `⁅h(x), eₖ⁆ = αₖ(x) eₖ`. -/
theorem lie_cartanAction_raising (x : H) (k : I) :
    ⁅cartanAction α μ x, raising α μ h k⁆ = α k x • raising α μ h k := by
  refine (MonoidAlgebra.basis (FreeMonoid I) K).ext fun w => ?_
  simp only [basis_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, cartanAction_single, map_smul]
  rw [cartanAction_apply, wordWeightLinearMap_raising_single]
  module

/-- Bracket of matching raising and lowering operators: `⁅eₖ, fₖ⁆ = h(hₖ)`. -/
theorem lie_raising_lowering_self (k : I) :
    ⁅raising α μ h k, lowering k⁆ = cartanAction α μ (h k) := by
  refine LinearMap.ext fun y => ?_
  simp [Ring.lie_def, raising_lowering]

/-- Distinct raising and lowering operators commute: `⁅eₖ, fⱼ⁆ = 0` for `k ≠ j`. -/
theorem lie_raising_lowering_of_ne {k j : I} (hkj : k ≠ j) :
    ⁅raising α μ h k, lowering (K := K) j⁆ = 0 := by
  refine LinearMap.ext fun y => ?_
  simp [Ring.lie_def, raising_lowering, Ne.symm hkj]

end WordRep

section Realization

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (μ : Module.Dual K H) [DecidableEq I]

/-- The Cartan, raising, and lowering operators on `K[FreeMonoid I]` satisfy the auxiliary
Kac–Moody relations `TauCeti.KacMoody.SatisfiesAuxRelations`. -/
theorem satisfiesAuxRelations_wordRep :
    SatisfiesAuxRelations R (cartanAction R.root μ) (raising R.root μ R.coroot)
      (lowering (K := K)) where
  lie_cartan_cartan := lie_cartanAction_cartanAction R.root μ
  lie_cartan_positive := lie_cartanAction_raising R.root μ R.coroot
  lie_cartan_negative := lie_cartanAction_lowering R.root μ
  lie_positive_negative_self := lie_raising_lowering_self R.root μ R.coroot
  lie_positive_negative_of_ne _ _ := lie_raising_lowering_of_ne R.root μ R.coroot

end Realization

end KacMoody

end TauCeti
