/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.FieldTheory.PurelyInseparable.Automorphism
import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.FieldTheory.Separable.FixedField
import TauCeti.FieldTheory.Separable.PerfectField

/-!
# The perfect closure of `K(t)`: Rosenlicht's criterion without separable generation

Rosenlicht's lemma (`TauCeti.linearIndependent_pow_of_fixedField_eq_bot`) says that if the
automorphisms of a field `E` of characteristic `p` over `K` fix only `K`, then the `p`-th powers of
`K`-linearly independent elements of `E` are `K`-linearly independent. For finitely generated
`E / K` this criterion of MacLane yields a separating transcendence basis
(`TauCeti.exists_isTranscendenceBasis_and_isSeparable_of_fixedField_eq_bot`), and this is how
Rosenlicht shows that a function field with infinitely many automorphisms is separably generated.

This file shows that finite generation cannot be dropped there. Let `K` be a perfect infinite
field, for instance an algebraic closure of `𝔽_p`, and let `E` be a perfect closure of the rational
function field `K(t)`. The translations `t ↦ t + a`, `a ∈ K`, of `K(t)` fix only `K`
(`TauCeti.RatFunc.exists_eq_C_of_forall_translationAut_eq`), and they extend to `E`
(`AlgEquiv.exists_apply_algebraMap_eq`), whose `K`-automorphisms therefore fix only `K` as well
(`TauCeti.fixedField_top_eq_bot_of_isPurelyInseparable`). So the criterion holds in `E`. But `E`
is perfect and transcendental over `K`, so it has no separating transcendence basis over `K`
(`Algebra.IsSeparablyGenerated.isAlgebraic_of_perfectRing`). Every finitely generated subextension
of `E / K` is separably generated, as `K` is perfect (Mathlib's instance
`Algebra.IsTranscendentalSeparable` over a perfect field), so `E / K` also separates Mathlib's
notions of separably generated and transcendental separable extensions.

## Main results

All in the namespace `TauCeti.Examples.PerfectClosureRatFunc`:

* `fixedField_top_eq_bot`: the `K`-automorphisms of a perfect closure of `K(t)` fix only `K`.
* `linearIndependent_pow`: so the `p`-th powers of `K`-linearly independent elements are
  `K`-linearly independent.
* `not_isSeparablyGenerated`: in characteristic `p > 0`, a perfect closure of `K(t)` is not
  separably generated over `K`.
* `exists_fixedField_top_eq_bot_and_not_isSeparablyGenerated`: in every characteristic `p > 0`
  there is a field extension whose automorphisms fix only the base field and which is not
  separably generated.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3, Lemma and Corollary, pp. 4–5.
-/

public section

namespace TauCeti.Examples.PerfectClosureRatFunc

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
  [IsScalarTower K (RatFunc K) E] [IsPurelyInseparable (RatFunc K) E] [PerfectField E]

/-- **The automorphisms of a perfect closure of `K(t)` fix only `K`**, for `K` perfect and
infinite. -/
theorem fixedField_top_eq_bot [PerfectField K] [Infinite K] :
    IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E)) = ⊥ :=
  fixedField_top_eq_bot_of_isPurelyInseparable (F := RatFunc K) RatFunc.fixedField_top_eq_bot

/-- **Rosenlicht's criterion holds in a perfect closure of `K(t)`**, for `K` perfect and infinite:
the `p`-th powers of `K`-linearly independent elements are `K`-linearly independent. -/
theorem linearIndependent_pow [PerfectField K] [Infinite K] (p : ℕ) [ExpChar E p] {ι : Type*}
    {v : ι → E} (hv : LinearIndependent K v) : LinearIndependent K fun i ↦ v i ^ p :=
  linearIndependent_pow_of_fixedField_eq_bot p fixedField_top_eq_bot hv

omit [IsPurelyInseparable (RatFunc K) E] in
/-- **A perfect field containing `K(t)` is not separably generated over `K`** in characteristic
`p > 0`: it is transcendental over `K`. In particular a perfect closure of `K(t)` has no separating
transcendence basis over `K`. -/
theorem not_isSeparablyGenerated (p : ℕ) [Fact p.Prime] [CharP E p] :
    ¬ Algebra.IsSeparablyGenerated K E := fun _ ↦
  RatFunc.transcendental_X <| (isAlgebraic_algebraMap_iff (algebraMap (RatFunc K) E).injective).1 <|
    (Algebra.IsSeparablyGenerated.isAlgebraic_of_perfectRing (K := K) p).isAlgebraic _

/-- **Finite generation cannot be dropped from Rosenlicht's corollary.** In every characteristic
`p > 0` there is a field extension `E / K` whose `K`-automorphisms fix only `K`, so that
Rosenlicht's criterion holds, but which has no separating transcendence basis: `K` an algebraic
closure of `𝔽_p` and `E` the perfect closure of `K(t)`. -/
theorem exists_fixedField_top_eq_bot_and_not_isSeparablyGenerated (p : ℕ) [Fact p.Prime] :
    ∃ (K E : Type) (_ : Field K) (_ : Field E) (_ : Algebra K E), CharP K p ∧
      IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E)) = ⊥ ∧
      ¬ Algebra.IsSeparablyGenerated K E := by
  let K := AlgebraicClosure (ZMod p)
  let E := perfectClosure (RatFunc K) (AlgebraicClosure (RatFunc K))
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  exact ⟨K, E, inferInstance, inferInstance, inferInstance, inferInstance, fixedField_top_eq_bot,
    not_isSeparablyGenerated p⟩

end TauCeti.Examples.PerfectClosureRatFunc
