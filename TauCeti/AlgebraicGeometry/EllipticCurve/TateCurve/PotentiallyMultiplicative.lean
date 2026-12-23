/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Twist

/-!
# Potentially multiplicative reduction: twisted Tate curves over a local field

Let `K` be a nonarchimedean local field of characteristic other than `2`, presented with an
ultrametric absolute value defining its topology, and let `E/K` be an elliptic curve whose
`j`-invariant is not integral, `|j(E)| > 1`. Then:

* there is exactly one `q ∈ Kˣ` with `|q| < 1` whose Tate curve `E_q` has `j(E_q) = j(E)`;
* `E` is the quadratic twist of `E_q` by exactly one continuous character
  `η : Gal(Kᵃˡᵍ/K) → {±1}`;
* on a minimal equation, the reduction type of `E` is read off from `η`: `E` has multiplicative
  reduction exactly when `η` is unramified (trivial on the inertia subgroup `I_K`), split
  multiplicative reduction exactly when `η = 1`, nonsplit multiplicative reduction exactly when
  `η` is unramified and nontrivial, and additive reduction exactly when `η` is ramified.

All of this holds in residue characteristic `2` as well, with the reduction always computed on a
minimal equation.

The first two statements are `TauCeti.existsUnique_tateCurveAt_j` and
`TauCeti.existsUnique_isQuadraticTwistBy_tateCurveAt`. The reduction criteria are those for twists
of a curve with split multiplicative reduction (`QuadraticTwist/Reduction.lean`), applied to
`E_q`, which has split multiplicative reduction over the valuation ring `𝒪[K]` of the local field
(`TauCeti.hasSplitMultiplicativeReduction_tateCurveAt_valuation_integer`).

## Main results

* `WeierstrassCurve.existsUnique_tateTwist_and_reduction`: the unique Tate parameter, the
  unique twisting character, and the four reduction criteria in terms of the character.

## References

* B. Mazur and K. Rubin, *Selmer companion curves*, Trans. Amer. Math. Soc. 367 (2015), §2,
  Definition 2.1 and Proposition 2.2.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, V.5.
-/

public section

namespace WeierstrassCurve

open ValuativeRel TauCeti

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K]

/-- **Curves with nonintegral `j`-invariant are twisted Tate curves, with reduction type given by
the twisting character.** Let `K` be a nonarchimedean local field of characteristic other than
`2`, with an ultrametric absolute value defining its topology, and let `E/K` be an elliptic curve
with `|j(E)| > 1`. There is exactly one `q ∈ Kˣ` with `|q| < 1` and `j(E_q) = j(E)`. For such a
`q`, `E` is the quadratic twist of the Tate curve `E_q` by exactly one continuous character
`η : Gal(Kᵃˡᵍ/K) → {±1}`, and on a minimal equation `E` has

* multiplicative reduction exactly when `η` is trivial on the inertia subgroup `I_K`,
* split multiplicative reduction exactly when `η = 1`,
* nonsplit multiplicative reduction exactly when `η` is trivial on `I_K` but `η ≠ 1`,
* additive reduction exactly when `η` is nontrivial on `I_K`.

This holds in every residue characteristic, including `2`. -/
theorem existsUnique_tateTwist_and_reduction (h2 : (2 : K) ≠ 0) (E : WeierstrassCurve K)
    [E.IsElliptic] (hj : 1 < ‖E.j‖) :
    (∃! q : Kˣ, ∃ hq : ‖(q : K)‖ < 1, (tateCurveAt q hq).j = E.j) ∧
    ∀ (q : Kˣ) (hq : ‖(q : K)‖ < 1), (tateCurveAt q hq).j = E.j →
      (∃! η : Gal(AlgebraicClosure K/K) →ₜ* ℤˣ, (tateCurveAt q hq).IsQuadraticTwistBy E η) ∧
      ∀ η : Gal(AlgebraicClosure K/K) →ₜ* ℤˣ, (tateCurveAt q hq).IsQuadraticTwistBy E η →
        ((E.minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K] ↔
          ∀ g ∈ inertiaSubgroup K, η g = 1) ∧
        ((E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K] ↔ η = 1) ∧
        ((E.minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K] ∧
            ¬ (E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K] ↔
          (∀ g ∈ inertiaSubgroup K, η g = 1) ∧ η ≠ 1) ∧
        ((E.minimal 𝒪[K]).HasAdditiveReduction 𝒪[K] ↔
          ∃ g ∈ inertiaSubgroup K, η g ≠ 1) := by
  refine ⟨?_, fun q hq hqj ↦ ⟨existsUnique_isQuadraticTwistBy_tateCurveAt h2 E q hq hqj,
    fun η hη ↦ ⟨hη.hasMultiplicativeReduction_minimal_iff,
      hη.hasSplitMultiplicativeReduction_minimal_iff 𝒪[K],
      hη.hasMultiplicativeReduction_and_not_hasSplitMultiplicativeReduction_iff,
      hη.hasAdditiveReduction_minimal_iff⟩⟩⟩
  -- the Tate parameter, unique as an element of the open unit ball
  obtain ⟨⟨q, hq⟩, hqj, huniq⟩ := existsUnique_tateCurveAt_j E.j hj
  exact ⟨q, ⟨hq, hqj⟩, fun q' ⟨hq', hq'j⟩ ↦ congrArg Subtype.val (huniq ⟨q', hq'⟩ hq'j)⟩

end WeierstrassCurve
