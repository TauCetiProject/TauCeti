/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.CupProduct
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral

/-!
# The associativity homotopy of the integral Morse cup product

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold
`M`, with pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them and orientation
data of their unstable manifolds. A triple product of linear forms `a`, `b` and `c` on the Morse
chains of `f₁`, `f₂` and `f₃` with coefficients in a commutative ring `R` can be bracketed in two
ways with the integral Morse cup product
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct`): as `(a ∪ b) ∪ c`, through the cup
products of `(Y; X₁, X₂)` and `(X₀; Y, X₃)`, or as `a ∪ (b ∪ c)`, through those of `(Y'; X₂, X₃)`
and `(X₀; X₁, Y')`. The cup product need not be associative on cochains; the two bracketings are
related by a chain homotopy which counts metric flow trees with one root and three leaves
(`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`) with signs. This file is the integral
counterpart of the algebraic half of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Basic`: it reduces the
associativity homotopy formula to signed counts of broken trees.

**The homotopy.** The signed counts of the rigid trees from a critical point `p` of `f₀` to
critical points `q`, `r` and `s` of `f₁`, `f₂` and `f₃` are recorded by an arbitrary integer
function `τ p q r s`, kept only when `ind p + 1 = ind q + ind r + ind s`
(`TauCeti.signedMorseTreeCoeff`). The **associativity homotopy**
`H = TauCeti.signedMorseTreeHomotopy` is the trilinear map sending `a`, `b` and `c` to the linear
form on the Morse chains of `f₀` whose value at `p` is the sum over `(q, r, s)` of
`τ p q r s * a q * b r * c s` (`TauCeti.signedMorseTreeHomotopy_apply_single`). It lowers the total
degree by one (`TauCeti.signedMorseTreeHomotopy_apply_single_eq_zero`).

**The homotopy formula.** With the Morse coboundary `δa = a ∘ ∂` and the Koszul signs `σ`, which
multiply a critical point `q` by `(-1) ^ ind q`, the cup product satisfies the Leibniz rule
`δ(a ∪ b) = δa ∪ b + (a ∘ σ) ∪ δb` when the integral Morse diagonals are chain maps
(`signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq` in the
namespace `TauCeti.IsAdaptedPseudoGradient`).
The compatible form of the associativity homotopy formula is

`(a ∪ b) ∪ c - a ∪ (b ∪ c) = δH(a, b, c) + H(δa, b, c) + H(a ∘ σ, δb, c) + H(a ∘ σ, b ∘ σ, δc)`.

Both sides change in the same way under `δ`: since `∂` lowers the index by one, `δ(a ∘ σ)` is
`-(δa) ∘ σ`, and the terms this produces cancel in pairs. Whether the formula holds can be read off
the coefficients alone. The **defect** `TauCeti.IsAdaptedPseudoGradient.signedMorseTreeDefect` at
`(p, q, r, s)` is the integer coefficient of `a q * b r * c s` in the difference of the two sides,
written through the coefficients of the integral Morse boundaries and diagonals and the tree
coefficients:

* `Σₑ Δₗ(p; e, s) Δₗ'(e; q, r) - Σₑ Δᵣ(p; q, e) Δᵣ'(e; r, s)`, the signed counts of the trees
  broken along either internal edge, for the critical points `e` of `g` and of `g'`;
* minus `Σ_{p'} ∂₀(p, p') τ(p', q, r, s)`, the trees broken at the root;
* minus `Σ_{q'} τ(p, q', r, s) ∂₁(q', q)`, `(-1) ^ ind q Σ_{r'} τ(p, q, r', s) ∂₂(r', r)` and
  `(-1) ^ (ind q + ind r) Σ_{s'} τ(p, q, r, s') ∂₃(s', s)`, the trees broken at the leaves.

The formula holds for all linear forms with coefficients in `R` exactly when all the defects
vanish in `R`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_signedMorseCupProduct_sub_eq_iff`), and
the defect vanishes for index reasons unless `ind p = ind q + ind r + ind s`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseTreeDefect_eq_zero_of_manifoldMorseIndex_ne`). Like
the defect of the integral diagonal (`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalDefect`),
this needs neither transversality nor finiteness of any slice. On forms vanishing on boundaries
the formula leaves `(a ∪ b) ∪ c - a ∪ (b ∪ c) = H(a, b, c) ∘ ∂₀`, which gives the associativity
of the cup product on cohomology
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct_assoc_of_signedMorseTreeDefect`,
in `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Cohomology`).

For the geometric data, `τ p q r s` is the number of points of the tree slice counted with the
signs of an orientation of the one-dimensional spaces of trees, and the defects vanish because the
broken trees are the oriented ends of the compactified spaces of trees with
`ind p = ind q + ind r + ind s`. Both the orientation of the spaces of trees and this description
of their ends are not constructed here.

## Main definitions

* `TauCeti.signedMorseTreeCoeff`: the coefficients of the associativity homotopy.
* `TauCeti.signedMorseTreeHomotopy`: the associativity homotopy of signed tree counts.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseTreeDefect`: the defect of the associativity homotopy
  formula.

## Main results

* `TauCeti.signedMorseTreeHomotopy_apply_single`: the values of the homotopy.
* `TauCeti.signedMorseTreeHomotopy_apply_single_eq_zero`: the homotopy has degree `-1`.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseTreeDefect_eq_zero_of_manifoldMorseIndex_ne`: the
  defect vanishes unless `ind p = ind q + ind r + ind s`.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_signedMorseCupProduct_sub_eq_iff`: the
  associativity homotopy formula holds exactly when the defects vanish.

## References

* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (products and their associativity by
  counting flow trees for several Morse functions).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 and Appendix A (metric trees with three leaves, the associativity
  homotopy of the cup product and its signs).
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ}

/-! ### The associativity homotopy -/

section Homotopy

variable {τ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ →
  criticalPoints 𝓘(ℝ, E) f₂ → criticalPoints 𝓘(ℝ, E) f₃ → ℤ}

variable (τ) in
/-- The coefficient of `(q, r, s)` in the associativity homotopy of the signed tree counts `τ` at
`p`, for critical points `p`, `q`, `r` and `s` of `f₀`, `f₁`, `f₂` and `f₃`: `τ p q r s` when
`ind p + 1 = ind q + ind r + ind s`, and `0` otherwise. -/
noncomputable def signedMorseTreeCoeff (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) : ℤ :=
  if manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s then
    τ p q r s
  else 0

/-- When `ind p + 1 = ind q + ind r + ind s`, the coefficient of the associativity homotopy is the
signed tree count. -/
theorem signedMorseTreeCoeff_of_manifoldMorseIndex_eq {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    signedMorseTreeCoeff τ p q r s = τ p q r s :=
  ite_eq_left hind

/-- When `ind p + 1 ≠ ind q + ind r + ind s`, the coefficient of the associativity homotopy
vanishes. -/
@[simp]
theorem signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≠ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    signedMorseTreeCoeff τ p q r s = 0 :=
  ite_eq_right hind

variable [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **The associativity homotopy** of the signed tree counts `τ` with coefficients in a commutative
ring `R`: the trilinear map sending linear forms `a`, `b` and `c` on the Morse chains of `f₁`, `f₂`
and `f₃` to the linear form on those of `f₀` whose value at a critical point `p` is the sum, over
the triples `(q, r, s)` with `ind q + ind r + ind s = ind p + 1`, of `τ p q r s * a q * b r * c s`
(`TauCeti.signedMorseTreeHomotopy_apply_single`). -/
noncomputable def signedMorseTreeHomotopy (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (τ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ →
      criticalPoints 𝓘(ℝ, E) f₂ → criticalPoints 𝓘(ℝ, E) f₃ → ℤ)
    (R : Type*) [CommRing R] :
    ((criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) →ₗ[R]
      ((criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) →ₗ[R]
        ((criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R) →ₗ[R]
          ((criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  haveI := hf₂.finite_criticalPoints.to_subtype
  haveI := hf₃.finite_criticalPoints.to_subtype
  letI := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  letI := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  letI := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₃)
  -- The sum over `(q, r, s)` of the trilinear maps `(a, b, c) ↦ (a q * b r) • (c s • φ)`, for the
  -- linear form `φ` taking the value `signedMorseTreeCoeff τ p q r s` at `p`.
  ∑ q, ∑ r, ∑ s,
    ((LinearMap.mul R R).compl₁₂ (LinearMap.applyₗ (Finsupp.single q 1))
      (LinearMap.applyₗ (Finsupp.single r 1))).compr₂
      ((LinearMap.lsmul R _).compl₂
        (LinearMap.toSpanSingleton R _
            (Finsupp.linearCombination R fun p ↦ (signedMorseTreeCoeff τ p q r s : R)) ∘ₗ
          LinearMap.applyₗ (Finsupp.single s 1)))

variable {R : Type*} [CommRing R]

/-- **The associativity homotopy on a critical point.** The value of `H(a, b, c)` at a critical
point `p` of `f₀` is the sum, over the critical points `q`, `r` and `s` of `f₁`, `f₂` and `f₃`, of
the coefficient `signedMorseTreeCoeff` times `a q * b r * c s`. -/
theorem signedMorseTreeHomotopy_apply_single [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₂)] [Fintype (criticalPoints 𝓘(ℝ, E) f₃)]
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R)
    (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R) (p : criticalPoints 𝓘(ℝ, E) f₀) :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b c (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃, (signedMorseTreeCoeff τ p q r s : R) *
        (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  simp only [signedMorseTreeHomotopy, LinearMap.sum_apply]
  -- The definition sums with the `Fintype.ofFinite` instances, which agree with the ambient ones
  -- because `Fintype` is a subsingleton; then evaluate each summand at `p`.
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦
    Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦
      Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ by
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          LinearMap.applyₗ_apply_apply, LinearMap.compl₂_apply, LinearMap.lsmul_apply,
          LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
          Finsupp.linearCombination_single, smul_eq_mul, one_mul]
        ring

/-- **The associativity homotopy has degree `-1`.** If the linear forms `a`, `b` and `c` vanish on
the critical points of `f₁`, `f₂` and `f₃` of index other than `k`, `l` and `m`, then `H(a, b, c)`
vanishes on the critical points `p` of `f₀` with `ind p + 1 ≠ k + l + m`. -/
theorem signedMorseTreeHomotopy_apply_single_eq_zero (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃) {k l m : ℕ}
    {a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R} {b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R}
    {c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R}
    (ha : ∀ q : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ q ≠ k →
      a (Finsupp.single q 1) = 0)
    (hb : ∀ r : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ r ≠ l →
      b (Finsupp.single r 1) = 0)
    (hc : ∀ s : criticalPoints 𝓘(ℝ, E) f₃, manifoldMorseIndex 𝓘(ℝ, E) f₃ s ≠ m →
      c (Finsupp.single s 1) = 0)
    {p : criticalPoints 𝓘(ℝ, E) f₀} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≠ k + l + m) :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b c (Finsupp.single p 1) = 0 := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  have := hf₃.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₃)
  rw [signedMorseTreeHomotopy_apply_single]
  refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  -- A term survives only if `ind q = k`, `ind r = l`, `ind s = m` and the indices fit.
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = k
  · by_cases hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ r = l
    · by_cases hs : manifoldMorseIndex 𝓘(ℝ, E) f₃ s = m
      · rw [signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne (by rwa [hq, hr, hs]),
          Int.cast_zero, zero_mul]
      · rw [hc s hs, mul_zero, mul_zero]
    · rw [hb r hr, mul_zero, zero_mul, mul_zero]
  · rw [ha q hq, zero_mul, zero_mul, mul_zero]

end Homotopy

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-! ### The defect of the associativity homotopy formula -/

section Defect

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
  (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y')
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
  (𝔬₃ : MorseOrientation f₃ X₃) (𝔬ₑ : MorseOrientation g Y) (𝔬ₑ' : MorseOrientation g' Y')
  (τ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ →
    criticalPoints 𝓘(ℝ, E) f₂ → criticalPoints 𝓘(ℝ, E) f₃ → ℤ)

/-- The **defect of the associativity homotopy formula** of the signed tree counts `τ` at critical
points `p`, `q`, `r` and `s` of `f₀`, `f₁`, `f₂` and `f₃`: the integer coefficient of
`a q * b r * c s` in the value at `p` of
`(a ∪ b) ∪ c - a ∪ (b ∪ c) - (δH(a, b, c) + H(δa, b, c) + H(a ∘ σ, δb, c) + H(a ∘ σ, b ∘ σ, δc))`,
for the cup products through `g` and through `g'`, the associativity homotopy `H` of `τ` and the
Koszul signs `σ : q ↦ (-1) ^ ind q • q`. It is expressed through the coefficients of the integral
Morse diagonals and boundaries and the tree coefficients alone, and the formula holds over a
commutative ring `R` exactly when all the defects vanish in `R`
(`signedMorseCupProduct_signedMorseCupProduct_sub_eq_iff`). -/
noncomputable def signedMorseTreeDefect (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) : ℤ :=
  ∑ᶠ e, hX₀.signedMorseDiagonalCoeff hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ p e s *
      hY.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ e q r -
    ∑ᶠ e, hX₀.signedMorseDiagonalCoeff hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' p q e *
      hY'.signedMorseDiagonalCoeff hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ e r s -
    ∑ᶠ p', hX₀.signedMorseBoundaryCoeff 𝔬₀ p p' * signedMorseTreeCoeff τ p' q r s -
    ∑ᶠ q', signedMorseTreeCoeff τ p q' r s * hX₁.signedMorseBoundaryCoeff 𝔬₁ q' q -
    (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
      ∑ᶠ r', signedMorseTreeCoeff τ p q r' s * hX₂.signedMorseBoundaryCoeff 𝔬₂ r' r -
    (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
      ∑ᶠ s', signedMorseTreeCoeff τ p q r s' * hX₃.signedMorseBoundaryCoeff 𝔬₃ s' s

/-- The defining formula of the defect. -/
theorem signedMorseTreeDefect_def (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) :
    hX₀.signedMorseTreeDefect hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ' τ p q r s =
      ∑ᶠ e, hX₀.signedMorseDiagonalCoeff hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ p e s *
          hY.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ e q r -
        ∑ᶠ e, hX₀.signedMorseDiagonalCoeff hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' p q e *
          hY'.signedMorseDiagonalCoeff hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ e r s -
        ∑ᶠ p', hX₀.signedMorseBoundaryCoeff 𝔬₀ p p' * signedMorseTreeCoeff τ p' q r s -
        ∑ᶠ q', signedMorseTreeCoeff τ p q' r s * hX₁.signedMorseBoundaryCoeff 𝔬₁ q' q -
        (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
          ∑ᶠ r', signedMorseTreeCoeff τ p q r' s * hX₂.signedMorseBoundaryCoeff 𝔬₂ r' r -
        (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
          ∑ᶠ s', signedMorseTreeCoeff τ p q r s' * hX₃.signedMorseBoundaryCoeff 𝔬₃ s' s :=
  (rfl)

variable {hX₀ hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ' τ}

/-- **The defect vanishes for index reasons** unless `ind p = ind q + ind r + ind s`: each of its
terms composes two diagonal coefficients, which preserve the total index, or a boundary
coefficient, which lowers the index by one, with a tree coefficient, which raises it by one. -/
theorem signedMorseTreeDefect_eq_zero_of_manifoldMorseIndex_ne {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (h : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≠ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    hX₀.signedMorseTreeDefect hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ' τ p q r s = 0 := by
  have hL (e : criticalPoints 𝓘(ℝ, E) g) :
      hX₀.signedMorseDiagonalCoeff hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ p e s *
        hY.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ e q r = 0 := by
    by_cases he : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) g e + manifoldMorseIndex 𝓘(ℝ, E) f₃ s
    · exact mul_eq_zero_of_right _ (signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne
        (by omega))
    · exact mul_eq_zero_of_left (signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne he) _
  have hR (e : criticalPoints 𝓘(ℝ, E) g') :
      hX₀.signedMorseDiagonalCoeff hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' p q e *
        hY'.signedMorseDiagonalCoeff hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ e r s = 0 := by
    by_cases he : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g' e
    · exact mul_eq_zero_of_right _ (signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne
        (by omega))
    · exact mul_eq_zero_of_left (signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne he) _
  have h₀ (p' : criticalPoints 𝓘(ℝ, E) f₀) :
      hX₀.signedMorseBoundaryCoeff 𝔬₀ p p' * signedMorseTreeCoeff τ p' q r s = 0 := by
    by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ p' + 1
    · rw [signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne (by omega), mul_zero]
    · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hp, zero_mul]
  have h₁ (q' : criticalPoints 𝓘(ℝ, E) f₁) :
      signedMorseTreeCoeff τ p q' r s * hX₁.signedMorseBoundaryCoeff 𝔬₁ q' q = 0 := by
    by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q' = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1
    · rw [signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne (by omega), zero_mul]
    · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hq, mul_zero]
  have h₂ (r' : criticalPoints 𝓘(ℝ, E) f₂) :
      signedMorseTreeCoeff τ p q r' s * hX₂.signedMorseBoundaryCoeff 𝔬₂ r' r = 0 := by
    by_cases hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ r' = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1
    · rw [signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne (by omega), zero_mul]
    · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hr, mul_zero]
  have h₃ (s' : criticalPoints 𝓘(ℝ, E) f₃) :
      signedMorseTreeCoeff τ p q r s' * hX₃.signedMorseBoundaryCoeff 𝔬₃ s' s = 0 := by
    by_cases hs : manifoldMorseIndex 𝓘(ℝ, E) f₃ s' = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1
    · rw [signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne (by omega), zero_mul]
    · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hs, mul_zero]
  rw [signedMorseTreeDefect_def, finsum_eq_zero_of_forall_eq_zero hL,
    finsum_eq_zero_of_forall_eq_zero hR, finsum_eq_zero_of_forall_eq_zero h₀,
    finsum_eq_zero_of_forall_eq_zero h₁, finsum_eq_zero_of_forall_eq_zero h₂,
    finsum_eq_zero_of_forall_eq_zero h₃]
  ring

end Defect

/-! ### The six terms of the associativity homotopy formula -/

section Terms

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {𝔬₃ : MorseOrientation f₃ X₃} {𝔬ₑ : MorseOrientation g Y} {𝔬ₑ' : MorseOrientation g' Y'}
  {τ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ →
    criticalPoints 𝓘(ℝ, E) f₂ → criticalPoints 𝓘(ℝ, E) f₃ → ℤ}
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
  {R : Type*} [CommRing R]
  (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R)
  (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R) (p : criticalPoints 𝓘(ℝ, E) f₀)

/-- **`(a ∪ b) ∪ c` counts trees broken along the internal edge of the first shape**: its value at
`p` is the sum over `(q, r, s)` of `Σₑ Δₗ(p; e, s) Δₗ'(e; q, r)` times `a q * b r * c s`. -/
private theorem signedMorseCupProduct_signedMorseCupProduct_left_apply_single
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)] [Fintype (criticalPoints 𝓘(ℝ, E) g)] :
    hX₀.signedMorseCupProduct hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hg hf₃ R
        (hY.signedMorseCupProduct hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b) c (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
          (∑ e, (hX₀.signedMorseDiagonalCoeff hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ p e s : R) *
            hY.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ e q r) *
        (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  rw [signedMorseCupProduct_apply_single, Fintype.sum_prod_type]
  simp_rw [signedMorseCupProduct_apply_single, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `e, s, q, r` to `q, r, s, e`, the nesting on the right.
  refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.symm).trans <|
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.symm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

/-- **`a ∪ (b ∪ c)` counts trees broken along the internal edge of the second shape**: its value
at `p` is the sum over `(q, r, s)` of `Σₑ Δᵣ(p; q, e) Δᵣ'(e; r, s)` times `a q * b r * c s`. -/
private theorem signedMorseCupProduct_signedMorseCupProduct_right_apply_single
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)] [Fintype (criticalPoints 𝓘(ℝ, E) g')] :
    hX₀.signedMorseCupProduct hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₁ hg' R a
        (hY'.signedMorseCupProduct hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hf₂ hf₃ R b c) (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
          (∑ e, (hX₀.signedMorseDiagonalCoeff hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' p q e : R) *
            hY'.signedMorseDiagonalCoeff hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ e r s) *
        (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  rw [signedMorseCupProduct_apply_single, Fintype.sum_prod_type]
  simp_rw [signedMorseCupProduct_apply_single, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `q, e, r, s` to `q, r, s, e`, the nesting on the right.
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.symm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

/-- **`H(a, b, c) ∘ ∂₀` counts trees broken at the root**: its value at `p` is the sum over
`(q, r, s)` of `Σ_{p'} ∂₀(p, p') τ(p', q, r, s)` times `a q * b r * c s`. -/
private theorem signedMorseTreeHomotopy_apply_signedMorseBoundary_single
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₂)] [Fintype (criticalPoints 𝓘(ℝ, E) f₃)] :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b c
        (hX₀.signedMorseBoundary 𝔬₀ hf₀ R (Finsupp.single p 1)) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃, (∑ p', (hX₀.signedMorseBoundaryCoeff 𝔬₀ p p' : R) *
          signedMorseTreeCoeff τ p' q r s) *
        (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  simp_rw [apply_signedMorseBoundary_single hf₀, smul_eq_mul,
    signedMorseTreeHomotopy_apply_single]
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `p', q, r, s` to `q, r, s, p'`, the nesting on the right.
  refine (Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.symm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

/-- **`H(δa, b, c)` counts trees broken at the first leaf**: its value at `p` is the sum over
`(q, r, s)` of `Σ_{q'} τ(p, q', r, s) ∂₁(q', q)` times `a q * b r * c s`. -/
private theorem signedMorseTreeHomotopy_comp_signedMorseBoundary_left_apply_single
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)] :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R (a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R) b c
        (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃, (∑ q', (signedMorseTreeCoeff τ p q' r s : R) *
          hX₁.signedMorseBoundaryCoeff 𝔬₁ q' q) *
        (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  rw [signedMorseTreeHomotopy_apply_single]
  simp_rw [LinearMap.comp_apply, apply_signedMorseBoundary_single hf₁, smul_eq_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `q', r, s, q` to `q, r, s, q'`, the nesting on the right.
  refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle).trans <|
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.symm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

/-- **`H(a ∘ σ, δb, c)` counts trees broken at the second leaf**: its value at `p` is the sum over
`(q, r, s)` of `(-1) ^ ind q Σ_{r'} τ(p, q, r', s) ∂₂(r', r)` times `a q * b r * c s`. -/
private theorem signedMorseTreeHomotopy_comp_signedMorseBoundary_middle_apply_single
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)] :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R
        (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
        (b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R) c (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃, ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
          ∑ r', (signedMorseTreeCoeff τ p q r' s : R) * hX₂.signedMorseBoundaryCoeff 𝔬₂ r' r) *
        (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  rw [signedMorseTreeHomotopy_apply_single]
  -- The Koszul signs contribute `(-1) ^ ind q`; expand the boundary of each `r'` in the `r`.
  simp_rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.signEquiv_single,
    ← Finsupp.smul_single, map_zsmul, zsmul_eq_mul, apply_signedMorseBoundary_single hf₂,
    smul_eq_mul]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `q, r', s, r` to `q, r, s, r'`, the nesting on the right.
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.trans <|
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

/-- **`H(a ∘ σ, b ∘ σ, δc)` counts trees broken at the third leaf**: its value at `p` is the sum
over `(q, r, s)` of `(-1) ^ (ind q + ind r) Σ_{s'} τ(p, q, r, s') ∂₃(s', s)` times
`a q * b r * c s`. -/
private theorem signedMorseTreeHomotopy_comp_signedMorseBoundary_right_apply_single
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)] :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R
        (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
        (b ∘ₗ (Finsupp.signEquiv (A := R) R fun r : criticalPoints 𝓘(ℝ, E) f₂ ↦
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₂ r).toLinearMap)
        (c ∘ₗ hX₃.signedMorseBoundary 𝔬₃ hf₃ R) (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃, ((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
            manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
          ∑ s', (signedMorseTreeCoeff τ p q r s' : R) * hX₃.signedMorseBoundaryCoeff 𝔬₃ s' s) *
        (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  rw [signedMorseTreeHomotopy_apply_single]
  -- The Koszul signs contribute `(-1) ^ ind q` and `(-1) ^ ind r`; expand the boundary of each
  -- `s'` in the `s`.
  simp_rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.signEquiv_single,
    ← Finsupp.smul_single, map_zsmul, zsmul_eq_mul, apply_signedMorseBoundary_single hf₃,
    smul_eq_mul]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `q, r, s', s` to `q, r, s, s'`, the nesting on the right.
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

/-- The difference of the two sides of the associativity homotopy formula, evaluated at `p`, is
the sum over `(q, r, s)` of the defect times `a q * b r * c s`. -/
private theorem signedMorseTreeHomotopy_formula_apply_single
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)] :
    (hX₀.signedMorseCupProduct hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hg hf₃ R
          (hY.signedMorseCupProduct hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b) c -
        hX₀.signedMorseCupProduct hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₁ hg' R a
          (hY'.signedMorseCupProduct hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hf₂ hf₃ R b c) -
        (signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b c ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R +
          signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R (a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R) b c +
          signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R
            (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
            (b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R) c +
          signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R
            (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
            (b ∘ₗ (Finsupp.signEquiv (A := R) R fun r : criticalPoints 𝓘(ℝ, E) f₂ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₂ r).toLinearMap)
            (c ∘ₗ hX₃.signedMorseBoundary 𝔬₃ hf₃ R))) (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
        (hX₀.signedMorseTreeDefect hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ' τ p q r s : R) *
          (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hg.finite_criticalPoints.to_subtype
  have := hg'.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₀)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) g)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) g')
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    signedMorseCupProduct_signedMorseCupProduct_left_apply_single,
    signedMorseCupProduct_signedMorseCupProduct_right_apply_single,
    signedMorseTreeHomotopy_apply_signedMorseBoundary_single,
    signedMorseTreeHomotopy_comp_signedMorseBoundary_left_apply_single,
    signedMorseTreeHomotopy_comp_signedMorseBoundary_middle_apply_single,
    signedMorseTreeHomotopy_comp_signedMorseBoundary_right_apply_single,
    signedMorseTreeDefect_def, finsum_eq_sum_of_fintype]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

end Terms

/-! ### The associativity homotopy formula -/

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {𝔬₃ : MorseOrientation f₃ X₃} {𝔬ₑ : MorseOrientation g Y} {𝔬ₑ' : MorseOrientation g' Y'}
  {τ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ →
    criticalPoints 𝓘(ℝ, E) f₂ → criticalPoints 𝓘(ℝ, E) f₃ → ℤ}
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
  {R : Type*} [CommRing R]

/-- **The associativity homotopy formula holds exactly when its defects vanish.** Over a
commutative ring `R`, the associativity homotopy `H` of the signed tree counts `τ` satisfies

`(a ∪ b) ∪ c - a ∪ (b ∪ c) = H(a, b, c) ∘ ∂₀ + H(a ∘ ∂₁, b, c) + H(a ∘ σ₁, b ∘ ∂₂, c) +`
`  H(a ∘ σ₁, b ∘ σ₂, c ∘ ∂₃)`

for all linear forms `a`, `b` and `c` on the Morse chains of `f₁`, `f₂` and `f₃`, where the cup
products are taken through `g` and through `g'` and `σ` multiplies a critical point `q` by
`(-1) ^ ind q`, exactly when the integer defect `signedMorseTreeDefect` vanishes in `R` at all
critical points `p`, `q`, `r` and `s`. This needs neither transversality nor finiteness of any
slice. -/
theorem signedMorseCupProduct_signedMorseCupProduct_sub_eq_iff :
    (∀ (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R)
        (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R)
        (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R),
        hX₀.signedMorseCupProduct hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hg hf₃ R
            (hY.signedMorseCupProduct hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b) c -
          hX₀.signedMorseCupProduct hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₁ hg' R a
            (hY'.signedMorseCupProduct hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hf₂ hf₃ R b c) =
        signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b c ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R +
          signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R (a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R) b c +
          signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R
            (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
            (b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R) c +
          signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R
            (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
            (b ∘ₗ (Finsupp.signEquiv (A := R) R fun r : criticalPoints 𝓘(ℝ, E) f₂ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₂ r).toLinearMap)
            (c ∘ₗ hX₃.signedMorseBoundary 𝔬₃ hf₃ R)) ↔
      ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
        (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃),
        (hX₀.signedMorseTreeDefect hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ' τ p q r s : R) = 0 := by
  classical
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  have := hf₃.finite_criticalPoints.to_subtype
  have := hg.finite_criticalPoints.to_subtype
  have := hg'.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₀)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₃)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) g)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) g')
  refine ⟨fun h p q r s ↦ ?_, fun h a b c ↦ ?_⟩
  · -- Test the formula against the coordinate forms at `q`, `r` and `s`.
    have := signedMorseTreeHomotopy_formula_apply_single hf₀ hf₁ hf₂ hf₃ hg hg'
      (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂) (hX₃ := hX₃) (hY := hY) (hY' := hY') (𝔬₀ := 𝔬₀)
      (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂) (𝔬₃ := 𝔬₃) (𝔬ₑ := 𝔬ₑ) (𝔬ₑ' := 𝔬ₑ') (τ := τ)
      (Finsupp.lapply (R := R) q) (Finsupp.lapply (R := R) r) (Finsupp.lapply (R := R) s) p
    rw [sub_eq_zero.2 (h _ _ _)] at this
    simpa [Finsupp.single_apply] using this.symm
  · -- Both sides agree on every critical point `p`, where their difference is a sum of defects.
    refine sub_eq_zero.1 (Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_)
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    rw [signedMorseTreeHomotopy_formula_apply_single hf₀ hf₁ hf₂ hf₃ hg hg']
    simp [h]

end IsAdaptedPseudoGradient

end TauCeti
