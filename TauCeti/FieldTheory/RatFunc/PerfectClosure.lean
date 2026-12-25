/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
import TauCeti.FieldTheory.PurelyInseparable.Automorphism
import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.FieldTheory.Separable.PerfectClosure

/-!
# The perfect closure of a rational function field

Let `K` be a perfect field of characteristic `p > 0`, and let `E` be a perfect field purely
inseparable over the rational function field `K(t)`, that is, a perfect closure of `K(t)`. This
file shows that `E / K` satisfies the hypotheses of Rosenlicht's criterion except finite
generation, and fails its conclusion. So finite generation cannot be dropped from
`TauCeti.exists_isTranscendenceBasis_and_isSeparable_of_fixedField_eq_bot`.

* If `K` is infinite, the `K`-automorphisms of `E` fix only `K`. The `K`-automorphisms of `K(t)`
  fix only `K`, since there are infinitely many of them (for instance the translations
  `t ↦ t + a`), and they extend to the perfect closure. By Rosenlicht's lemma
  `TauCeti.linearIndependent_pow_of_fixedField_eq_bot`, the `p`-th powers of `K`-linearly
  independent elements of `E` are then `K`-linearly independent.
* Still, `E / K` has no separating transcendence basis: a perfect field of characteristic `p` is
  separably generated over `K` only when it is algebraic over `K`, while `t` is transcendental.

Hence `E` is not finitely generated over `K`: since `K` is perfect, every finitely generated
extension of `K` is separably generated (Mathlib's `Algebra.IsTranscendentalSeparable`), but
`E / K` is not. This holds for every perfect field `E` containing `K(t)`, finite or infinite `K`,
without using the automorphisms. Rosenlicht applies his criterion to function fields, which are
finitely generated, and the fixed-field computation shows that this hypothesis is the one that
fails here.

## Main results

* `TauCeti.RatFunc.fixedField_top_eq_bot_of_isPurelyInseparable`: for infinite perfect `K`, the
  `K`-automorphisms of `E` fix only `K`.
* `TauCeti.RatFunc.not_isSeparablyGenerated_of_perfectField`: a perfect field containing `K(t)`
  is not separably generated over `K` in characteristic `p > 0`.
* `TauCeti.RatFunc.not_essFiniteType_of_perfectField`: for perfect `K` of characteristic `p > 0`,
  a perfect field containing `K(t)` is not finitely generated over `K`.
* `TauCeti.RatFunc.not_essFiniteType_perfectClosure_algebraicClosure_zmod`: the case of the
  perfect closure of `K(t)` inside an algebraic closure, for an algebraic closure `K` of `𝔽_p`.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3, Lemma and Corollary, pp. 4–5.
-/

public section

namespace TauCeti.RatFunc

open _root_.RatFunc

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
  [IsScalarTower K (RatFunc K) E]

/-- **The automorphisms of the perfect closure of `K(t)` fix only `K`**: if `K` is an infinite
perfect field and `E` is a perfect field purely inseparable over `K(t)`, then the only elements of
`E` fixed by every `K`-automorphism of `E` are those of `K`.

Perfectness of `K` cannot be dropped: over an imperfect field `K` of characteristic `p`, the
`p`-th root in `E` of an `a ∈ K` without a `p`-th root in `K` is fixed by every `K`-automorphism
of `E`. The conclusion also holds for finite `K` with `q` elements, where the `q`-power Frobenius
of `E` alone fixes only `K`; that case is not covered here, since the argument used, extending the
automorphisms of `K(t)`, needs infinitely many of them. -/
theorem fixedField_top_eq_bot_of_isPurelyInseparable [PerfectField K] [Infinite K]
    [PerfectField E] [IsPurelyInseparable (RatFunc K) E] :
    IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E)) = ⊥ := by
  have := infinite_algEquiv (K := K)
  exact IntermediateField.fixedField_top_eq_bot_of_isPurelyInseparable
    ((IsFunctionField.ratFunc K).fixedField_top_eq_bot isIntegrallyClosedIn_ratFunc)

/-- **A perfect field containing `K(t)` has no separating transcendence basis over `K`**: if `K`
has prime characteristic `p` and `E` is a perfect field containing `K(t)`, for instance a perfect
closure of `K(t)`, then `E / K` is not separably generated.

The characteristic hypothesis cannot be dropped: in characteristic zero, `K(t)` is perfect and
separably generated over `K`. -/
theorem not_isSeparablyGenerated_of_perfectField (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectField E] : ¬ Algebra.IsSeparablyGenerated K E := by
  rw [Algebra.isSeparablyGenerated_iff_isSeparable_of_perfectField K E p]
  exact fun h ↦ transcendental_algebraMap_X (h.isAlgebraic.isAlgebraic _)

/-- **A perfect field containing `K(t)` is not finitely generated over `K`**: if `K` is a
perfect field of prime characteristic and `E` is a perfect field containing `K(t)`, for instance a
perfect closure of `K(t)`, then `E` is not finitely generated over `K`.

When `K` is infinite and `E` is purely inseparable over `K(t)`, the `K`-automorphisms of `E` fix
only `K` (`fixedField_top_eq_bot_of_isPurelyInseparable`), so this is the hypothesis of finite
generation in Rosenlicht's criterion
`TauCeti.exists_isTranscendenceBasis_and_isSeparable_of_fixedField_eq_bot` that fails. -/
theorem not_essFiniteType_of_perfectField (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K]
    [PerfectField E] : ¬ Algebra.EssFiniteType K E :=
  fun _ ↦ not_isSeparablyGenerated_of_perfectField (K := K) (E := E) p inferInstance

/-- **The perfect closure of `K(t)` for an algebraic closure `K` of `𝔽_p` is not finitely
generated over `K`**: the perfect closure of `K(t)` in an algebraic closure of `K(t)` is not
finitely generated over `K`.

Its `K`-automorphisms fix only `K` (`fixedField_top_eq_bot_of_isPurelyInseparable`), and it has
no separating transcendence basis over `K` (`not_isSeparablyGenerated_of_perfectField`). -/
theorem not_essFiniteType_perfectClosure_algebraicClosure_zmod (p : ℕ) [Fact p.Prime] :
    ¬ Algebra.EssFiniteType (AlgebraicClosure (ZMod p))
      (perfectClosure (RatFunc (AlgebraicClosure (ZMod p)))
        (AlgebraicClosure (RatFunc (AlgebraicClosure (ZMod p))))) :=
  not_essFiniteType_of_perfectField p

end TauCeti.RatFunc
