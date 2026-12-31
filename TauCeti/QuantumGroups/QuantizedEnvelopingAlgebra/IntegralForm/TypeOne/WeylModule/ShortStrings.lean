/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Simple
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.StringBound
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.DividedPower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.FiniteType

/-!
# Weyl modules with short strings

Let `D` be a Cartan datum of finite type with Weyl group `W`, and let `U_k` be the specialized
integral form over a field `k`, at an arbitrary `q ∈ kˣ`. Let `rᵢ` (`stringBound D k i`) be the
least `n ≥ 1` with `[n]_(qᵢ) = 0` in `k`, or `∞`. If `⟨λ, w hᵢ⟩ < rᵢ` for all `i` and all `w ∈ W`,
then the Weyl module `Δ(λ)` has short strings, that is, `Eᵢ^(n)` and `Fᵢ^(n)` act on it by `0` for
all `n ≥ rᵢ`, and so has its quotient `L(λ)`. The `w hᵢ` are the coroots of the roots in the
`W`-orbit of `αᵢ`. If `λ` is not dominant, both modules are zero.

Other subquotients of `Δ(λ)` have short strings by `HasShortStrings.of_injective` and
`HasShortStrings.of_surjective`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.hasShortStrings_weylModule`: the criterion for `Δ(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.hasShortStrings_simpleModule`: the criterion for `L(λ)`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] [Fintype ι] {lam : X}

/-- **`Δ(λ)` has short strings if `⟨λ, w hᵢ⟩ < rᵢ` for all `i` and all `w` in the Weyl group**, for
a Cartan datum of finite type, over every field and at every `q ∈ kˣ`. -/
theorem hasShortStrings_weylModule (hD : D.IsFiniteType)
    (hlam : ∀ i (w : D.weylGroup),
      ((D.pairing lam ((w : Y ≃ₗ[ℤ] Y) (D.coroot i))).toNat : ℕ∞) < stringBound D k i) :
    HasShortStrings D k (weylModule D k lam) := by
  classical
  by_cases hdom : D.IsDominant lam
  · have := hD.finite_weylGroup
    have := finite_weylModule k hD lam
    have h : SatisfiesWeightLaws D _ (weylModuleGrading D k lam).piece :=
      satisfiesWeightLaws_weylModule
    exact (isHighestWeightVector_weylModuleHighestVector k hdom).hasShortStrings h
      span_weylModuleHighestVector
      (h.exists_forall_divided_smul_eq_zero_of_finite
        (weylModuleGrading D k lam).finite_piece_ne_bot).2 hlam
  · have := subsingleton_weylModule_of_not_isDominant (k := k) hdom
    exact ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩

/-- **`L(λ)` has short strings if `⟨λ, w hᵢ⟩ < rᵢ` for all `i` and all `w` in the Weyl group**, for
a Cartan datum of finite type, over every field and at every `q ∈ kˣ`. -/
theorem hasShortStrings_simpleModule (hD : D.IsFiniteType)
    (hlam : ∀ i (w : D.weylGroup),
      ((D.pairing lam ((w : Y ≃ₗ[ℤ] Y) (D.coroot i))).toNat : ℕ∞) < stringBound D k i) :
    HasShortStrings D k (simpleModule D k lam) :=
  (hasShortStrings_weylModule hD hlam).of_surjective _ (Submodule.mkQ_surjective _)

end QuantizedEnvelopingAlgebra

end TauCeti
