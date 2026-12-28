/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Cohomology
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Associativity
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology

/-!
# Associativity of the Morse cup product on cohomology

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold
`M`, with Morse–Smale pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them. The
mod-two Morse cup product on cohomology
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct`) of a Morse–Smale
triple counts Y-shaped flow lines. A triple product `α ∪ β ∪ γ` of classes of `f₁`, `f₂` and `f₃`
can be bracketed in two ways, through `g` or through `g'`:

* `(α ∪ β) ∪ γ`, with the cup products of the triples `(Y; X₁, X₂)` and `(X₀; Y, X₃)`;
* `α ∪ (β ∪ γ)`, with the cup products of the triples `(Y'; X₂, X₃)` and `(X₀; X₁, Y')`.

The cup product need not be associative on cochains. It is associative on cohomology as soon as
the two bracketings of cocycles differ by a coboundary, which is what an associativity homotopy
provides. This file proves both steps.

* **From cocycles to cohomology.** Work with linear forms on all mod-two Morse chains, on which the
  cup products of `TauCeti.morseCupProduct` act. Suppose that for all linear forms `a`, `b` and `c`
  vanishing on boundaries the sum `(a ∪ b) ∪ c + a ∪ (b ∪ c)` is of the form `φ ∘ ∂₀`. Then the two
  bracketings agree on cohomology
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_assoc_of_exists`).
  The graded cup product of cochains of degrees `i` and `j` is the restriction to degree `i + j` of
  the cup product of their extensions by zero, which is concentrated in that degree
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainExtension_morseCochainCupProduct`),
  so the graded bracketings of cocycles differ by the restriction of `φ ∘ ∂₀` to degree `n`. That
  is the coboundary of the restriction of `φ` to degree `n - 1`, and it vanishes for `n = 0`. Over
  `ZMod 2` a sum is a difference, so the general statement
  `TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc_of_sub_mem_range` applies.
* **From broken trees to cohomology.** The associativity homotopy
  `TauCeti.morseTreeHomotopy` of a family of tree slices `T` satisfies the associativity homotopy
  formula exactly when the six kinds of broken trees are evenly many
  (`TauCeti.morseCupProduct_morseCupProduct_add_eq_iff`). On forms vanishing on boundaries the
  formula reads `(a ∪ b) ∪ c + a ∪ (b ∪ c) = H(a, b, c) ∘ ∂₀`, so when the tree slices of the
  rigid trees are finite and the broken trees are evenly many, the Morse cup product is
  associative on cohomology
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_assoc_of_even`).

For the geometric tree slices `TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`, that the rigid
tree slices are finite and that the broken trees are evenly many, as the ends of compact
one-dimensional spaces of trees, needs the compactness and gluing of tree spaces; both are
hypotheses here. They are proved for Morse–Smale pseudo-gradients that are Morse–Smale for trees,
with the four triples of the two bracketings Morse–Smale, by
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.finite_morseTreeSlice` in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.LongEdge` and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.even_ncard_ends_morseTreeSlice` in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Ends`, where the mod-two Morse
cup product is shown to be associative on cohomology without these hypotheses
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_assoc`).

**The integral cup product.** The same reduction applies to the integral Morse cup product
`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct` with coefficients in a
commutative ring `R`, which counts Y-shaped flow lines with signs and is defined for Morse–Smale
pseudo-gradients when the integral Morse diagonals are chain maps. If for all
`R`-linear forms `a`, `b` and `c` on the Morse chains with coefficients in `R` vanishing on
boundaries the difference `(a ∪ b) ∪ c - a ∪ (b ∪ c)` is of the form `φ ∘ ∂₀`, then the integral
cup product is associative on cohomology
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct_assoc_of_exists`). Here the
extension of the cup product of integral cochains is
`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainExtension_signedMorseCochainCupProduct`. The
associativity homotopy `TauCeti.signedMorseTreeHomotopy` of integer tree counts `τ` provides such
forms `φ` when the defects of its homotopy formula vanish
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_signedMorseCupProduct_sub_eq_iff`): on
forms vanishing on boundaries the formula reads `(a ∪ b) ∪ c - a ∪ (b ∪ c) = H(a, b, c) ∘ ∂₀`, so
then the integral cup product is associative on cohomology
(`signedMorseCohomologyCupProduct_assoc_of_signedMorseTreeDefect_eq_zero` in the namespace
`TauCeti.IsAdaptedPseudoGradient`).
For the geometric data `τ` counts the rigid trees with signs from orientations of the tree spaces
(`TauCeti.IsAdaptedPseudoGradient.signedMorseTreeSliceCount`), and the defects vanish because the
broken trees are the oriented ends of the one-dimensional tree spaces. This is proved in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.SignedEnds`, where the integral
Morse cup product is shown to be associative on cohomology without this hypothesis
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.signedMorseCohomologyCupProduct_assoc`).

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_assoc_of_exists`:
  the mod-two Morse cup product is associative on cohomology when the two bracketings of forms
  vanishing on boundaries differ by a form composed with the Morse boundary.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_assoc_of_even`:
  it is associative on cohomology when the rigid tree slices are finite and the broken trees are
  evenly many. For the geometric tree slices, the unconditional statement is
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_assoc` in
  `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Ends`.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct_assoc_of_exists`: the integral
  Morse cup product with coefficients in a commutative ring is associative on cohomology when the
  two bracketings of forms vanishing on boundaries differ by a form composed with the Morse
  boundary.
* `signedMorseCohomologyCupProduct_assoc_of_signedMorseTreeDefect_eq_zero` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`): it is associative on cohomology when the defects of the
  associativity homotopy formula of some integer tree counts vanish. For the geometric tree slices,
  the unconditional statement is
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.signedMorseCohomologyCupProduct_assoc` in
  `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.SignedEnds`.

## References

* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (the associativity of the Morse cup
  product on cohomology through flow trees with three leaves).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (the associativity homotopy of the Morse cup product and the induced
  associative product on Morse cohomology).
-/

public section

universe u

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmaleTriple

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
  (hL : IsMorseSmaleTriple hX₀ hY hX₃) (hL' : IsMorseSmaleTriple hY hX₁ hX₂)
  (hR : IsMorseSmaleTriple hX₀ hX₁ hY') (hR' : IsMorseSmaleTriple hY' hX₂ hX₃)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (h₃ : hX₃.IsMorseSmale) (hₑ : hY.IsMorseSmale) (hₑ' : hY'.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')

include hL hL' hR hR' in
/-- **The mod-two Morse cup product is associative on cohomology when the bracketings of cocycles
differ by a coboundary.** Let `(X₀; Y, X₃)`, `(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)` be
Morse–Smale triples of Morse–Smale pseudo-gradients. Suppose that for all linear forms `a`, `b` and
`c` on the mod-two Morse chains of `f₁`, `f₂` and `f₃` vanishing on boundaries, the sum of the two
bracketings `(a ∪ b) ∪ c + a ∪ (b ∪ c)`, through `g` and through `g'`, is a linear form composed
with the Morse boundary of `f₀`. Then for classes `α`, `β` and `γ` of degrees `i`, `j` and `k`,
`(α ∪ β) ∪ γ = α ∪ (β ∪ γ)` in the mod-two Morse cohomology of `f₀`. -/
theorem morseCohomologyCupProduct_assoc_of_exists
    (hassoc : ∀ (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
      (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
      (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2),
      a ∘ₗ h₁.morseBoundary hf₁ = 0 → b ∘ₗ h₂.morseBoundary hf₂ = 0 →
      c ∘ₗ h₃.morseBoundary hf₃ = 0 →
      ∃ φ : (criticalPoints 𝓘(ℝ, E) f₀ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2,
        morseCupProduct f₀ hg hf₃ (hX₀.morseYSlice hY hX₃)
            (morseCupProduct g hf₁ hf₂ (hY.morseYSlice hX₁ hX₂) a b) c +
          morseCupProduct f₀ hf₁ hg' (hX₀.morseYSlice hX₁ hY') a
            (morseCupProduct g' hf₂ hf₃ (hY'.morseYSlice hX₂ hX₃) b c) =
        φ ∘ₗ h₀.morseBoundary hf₀)
    {i j k m l n : ℕ} (him : i + j = m) (hmn : m + k = n) (hjl : j + k = l) (hln : i + l = n)
    (α : (h₁.morseCochainComplex hf₁).homology i) (β : (h₂.morseCochainComplex hf₂).homology j)
    (γ : (h₃.morseCochainComplex hf₃).homology k) :
    hL.morseCohomologyCupProduct h₀ hₑ h₃ hf₀ hg hf₃ m k n hmn
        (hL'.morseCohomologyCupProduct hₑ h₁ h₂ hg hf₁ hf₂ i j m him α β) γ =
      hR.morseCohomologyCupProduct h₀ h₁ hₑ' hf₀ hf₁ hg' i l n hln α
        (hR'.morseCohomologyCupProduct hₑ' h₂ h₃ hg' hf₂ hf₃ j k l hjl β γ) := by
  simp only [morseCohomologyCupProduct_def]
  refine CochainComplex.moduleCatHomologyMap₂_assoc_of_sub_mem_range _ _ _ _ _ _ _ _ (n - 1) him
    hmn hjl hln (fun a b c ha hb hc ↦ ?_) α β γ
  obtain ⟨φ, hφ⟩ := hassoc _ _ _
    ((h₁.morseCochainExtension_comp_morseBoundary_eq_zero_iff hf₁ a).2 ha)
    ((h₂.morseCochainExtension_comp_morseBoundary_eq_zero_iff hf₂ b).2 hb)
    ((h₃.morseCochainExtension_comp_morseBoundary_eq_zero_iff hf₃ c).2 hc)
  -- Both bracketings of graded cochains are restrictions to degree `n` of the bracketings of their
  -- extensions by zero, whose sum is `φ ∘ ∂₀`.
  have hsum : h₀.morseCochainCupProduct hₑ h₃ hf₀ hg hf₃ m k n hmn
        (hₑ.morseCochainCupProduct h₁ h₂ hg hf₁ hf₂ i j m him a b) c -
      h₀.morseCochainCupProduct h₁ hₑ' hf₀ hf₁ hg' i l n hln a
        (hₑ'.morseCochainCupProduct h₂ h₃ hg' hf₂ hf₃ j k l hjl b c) =
      h₀.morseCochainRestriction hf₀ n (φ ∘ₗ h₀.morseBoundary hf₀) := by
    rw [ZModModule.sub_eq_add, ← hφ, map_add,
      IsMorseSmale.morseCochainCupProduct_apply h₀ hₑ h₃ hf₀ hg hf₃,
      IsMorseSmale.morseCochainCupProduct_apply h₀ h₁ hₑ' hf₀ hf₁ hg',
      IsMorseSmale.morseCochainExtension_morseCochainCupProduct,
      IsMorseSmale.morseCochainExtension_morseCochainCupProduct]
  exact hsum ▸ h₀.morseCochainRestriction_comp_morseBoundary_mem_range hf₀ n φ

include hL hL' hR hR' in
/-- **The mod-two Morse cup product is associative on cohomology when the broken trees come in
pairs.** Let `(X₀; Y, X₃)`, `(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)` be Morse–Smale triples
of Morse–Smale pseudo-gradients, and `T` a tree family whose slices `T p q r s` with
`ind p + 1 = ind q + ind r + ind s` are finite. Suppose that for all critical points `p`, `q`, `r`
and `s` of `f₀`, `f₁`, `f₂` and `f₃` with `ind p = ind q + ind r + ind s`, the trees from `p` to
`q`, `r` and `s` broken along either internal edge, at the root and at each leaf
(`TauCeti.morseLeftBrokenTreeSet` and its five companions, for the Y-slices of the four triples)
are evenly many in total. Then for classes `α`, `β` and `γ` of degrees `i`, `j` and `k`,
`(α ∪ β) ∪ γ = α ∪ (β ∪ γ)` in the mod-two Morse cohomology of `f₀`: the associativity homotopy
`TauCeti.morseTreeHomotopy` of `T` relates the two bracketings. -/
theorem morseCohomologyCupProduct_assoc_of_even {γ' : Type*} {T : M → M → M → M → Set γ'}
    (hT : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (T p q r s).Finite)
    (heven : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s →
      Even ((morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hY hX₃)
          (hY.morseYSlice hX₁ hX₂) p q r s).ncard +
        (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' (hX₀.morseYSlice hX₁ hY')
          (hY'.morseYSlice hX₂ hX₃) p q r s).ncard +
        (morseRootBrokenTreeSet f₁ f₂ f₃ T hX₀ p q r s).ncard +
        (morseFirstLeafBrokenTreeSet f₀ f₂ f₃ T hX₁ p q r s).ncard +
        (morseSecondLeafBrokenTreeSet f₀ f₁ f₃ T hX₂ p q r s).ncard +
        (morseThirdLeafBrokenTreeSet f₀ f₁ f₂ T hX₃ p q r s).ncard))
    {i j k m l n : ℕ} (him : i + j = m) (hmn : m + k = n) (hjl : j + k = l) (hln : i + l = n)
    (α : (h₁.morseCochainComplex hf₁).homology i) (β : (h₂.morseCochainComplex hf₂).homology j)
    (γ : (h₃.morseCochainComplex hf₃).homology k) :
    hL.morseCohomologyCupProduct h₀ hₑ h₃ hf₀ hg hf₃ m k n hmn
        (hL'.morseCohomologyCupProduct hₑ h₁ h₂ hg hf₁ hf₂ i j m him α β) γ =
      hR.morseCohomologyCupProduct h₀ h₁ hₑ' hf₀ hf₁ hg' i l n hln α
        (hR'.morseCohomologyCupProduct hₑ' h₂ h₃ hg' hf₂ hf₃ j k l hjl β γ) := by
  have hH := (morseCupProduct_morseCupProduct_add_eq_iff h₀ hf₀ h₁ hf₁ h₂ hf₂ h₃ hf₃ hg hg'
    (fun _ _ _ hind ↦ hL.finite_morseYSlice h₀ hₑ h₃ hf₀ hg hf₃ hind.le)
    (fun _ _ _ hind ↦ hL'.finite_morseYSlice hₑ h₁ h₂ hg hf₁ hf₂ hind.le)
    (fun _ _ _ hind ↦ hR.finite_morseYSlice h₀ h₁ hₑ' hf₀ hf₁ hg' hind.le)
    (fun _ _ _ hind ↦ hR'.finite_morseYSlice hₑ' h₂ h₃ hg' hf₂ hf₃ hind.le) hT).2 heven
  -- On forms vanishing on boundaries, the associativity homotopy formula leaves only the term
  -- `H(a, b, c) ∘ ∂₀`.
  refine hL.morseCohomologyCupProduct_assoc_of_exists hL' hR hR' h₀ h₁ h₂ h₃ hₑ hₑ' hf₀ hf₁ hf₂
    hf₃ hg hg' (fun a b c ha hb hc ↦ ⟨morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T a b c, ?_⟩) him hmn hjl
    hln α β γ
  rw [hH a b c, ha, hb, hc]
  simp

end IsMorseSmaleTriple

/-! ### The integral Morse cup product -/

section Integral

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {𝔬₃ : MorseOrientation f₃ X₃} {𝔬ₑ : MorseOrientation g Y} {𝔬ₑ' : MorseOrientation g' Y'}
  {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {hf₂ : IsMorse 𝓘(ℝ, E) f₂}
  {hf₃ : IsMorse 𝓘(ℝ, E) f₃} {hg : IsMorse 𝓘(ℝ, E) g} {hg' : IsMorse 𝓘(ℝ, E) g'}
  {R : Type*} [CommRing R]

variable
  (hΔL : hX₀.signedMorseDiagonalMap hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hg hf₃ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
    ((hY.signedMorseBoundary 𝔬ₑ hg R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun e : criticalPoints 𝓘(ℝ, E) g ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) g e).toLinearMap
          (hX₃.signedMorseBoundary 𝔬₃ hf₃ R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hg hf₃ R)
  (hΔL' : hY.signedMorseDiagonalMap hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ hY.signedMorseBoundary 𝔬ₑ hg R =
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
      hY.signedMorseDiagonalMap hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
  (hΔR : hX₀.signedMorseDiagonalMap hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₁ hg' R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hY'.signedMorseBoundary 𝔬ₑ' hg' R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₁ hg' R)
  (hΔR' : hY'.signedMorseDiagonalMap hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hf₂ hf₃ R ∘ₗ
      hY'.signedMorseBoundary 𝔬ₑ' hg' R =
    ((hX₂.signedMorseBoundary 𝔬₂ hf₂ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun r : criticalPoints 𝓘(ℝ, E) f₂ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₂ r).toLinearMap
          (hX₃.signedMorseBoundary 𝔬₃ hf₃ R)) ∘ₗ
      hY'.signedMorseDiagonalMap hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hf₂ hf₃ R)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale)
  (hₑ : hY.IsMorseSmale) (hₑ' : hY'.IsMorseSmale)

/-- **The integral Morse cup product is associative on cohomology when the bracketings of cocycles
differ by a coboundary.** Let `R` be a commutative ring, and let the integral Morse diagonals of
`(X₀; Y, X₃)`, `(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)` be chain maps and the six
pseudo-gradients be Morse–Smale, so that the integral Morse cup products on cohomology with
coefficients in `R` are defined. Suppose that for all `R`-linear forms
`a`, `b` and `c` on the Morse chains of `f₁`, `f₂` and `f₃` with coefficients in `R` vanishing on
boundaries, the difference of the two bracketings `(a ∪ b) ∪ c - a ∪ (b ∪ c)`, through `g` and
through `g'`, is a linear form composed with the Morse boundary of `f₀`. Then for classes `α`, `β`
and `γ` of degrees `i`, `j` and `k`, `(α ∪ β) ∪ γ = α ∪ (β ∪ γ)` in the Morse cohomology of `f₀`
with coefficients in `R`. -/
theorem signedMorseCohomologyCupProduct_assoc_of_exists
    (hassoc : ∀ (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R)
      (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R),
      a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R = 0 → b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R = 0 →
      c ∘ₗ hX₃.signedMorseBoundary 𝔬₃ hf₃ R = 0 →
      ∃ φ : (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] R,
        hX₀.signedMorseCupProduct hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hg hf₃ R
            (hY.signedMorseCupProduct hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b) c -
          hX₀.signedMorseCupProduct hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₁ hg' R a
            (hY'.signedMorseCupProduct hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hf₂ hf₃ R b c) =
        φ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    {i j k m l n : ℕ} (him : i + j = m) (hmn : m + k = n) (hjl : j + k = l) (hln : i + l = n)
    (α : (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).homology i)
    (β : (h₂.signedMorseCochainComplex 𝔬₂ hf₂ R).homology j)
    (γ : (h₃.signedMorseCochainComplex 𝔬₃ hf₃ R).homology k) :
    signedMorseCohomologyCupProduct hX₀ hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hf₀ hg hf₃ R hΔL h₀ hₑ h₃ m k n hmn
        (signedMorseCohomologyCupProduct hY hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hg hf₁ hf₂ R hΔL' hₑ h₁ h₂ i j m
          him α β) γ =
      signedMorseCohomologyCupProduct hX₀ hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₀ hf₁ hg' R hΔR h₀ h₁ hₑ' i l n
        hln α (signedMorseCohomologyCupProduct hY' hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hg' hf₂ hf₃ R hΔR' hₑ' h₂
          h₃ j k l hjl β γ) := by
  simp only [signedMorseCohomologyCupProduct_def]
  refine CochainComplex.moduleCatHomologyMap₂_assoc_of_sub_mem_range _ _ _ _ _ _ _ _ (n - 1) him
    hmn hjl hln (fun a b c ha hb hc ↦ ?_) α β γ
  obtain ⟨φ, hφ⟩ := hassoc _ _ _
    (signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff a |>.2 <|
      (h₁.signedMorseCochainComplex_d_apply i a).symm.trans ha)
    (signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff b |>.2 <|
      (h₂.signedMorseCochainComplex_d_apply j b).symm.trans hb)
    (signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff c |>.2 <|
      (h₃.signedMorseCochainComplex_d_apply k c).symm.trans hc)
  -- Both bracketings of graded cochains are restrictions to degree `n` of the bracketings of their
  -- extensions, whose difference is `φ ∘ ∂₀`.
  have hsub : hX₀.signedMorseCochainCupProduct hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hg hf₃ R m k n hmn
        (hY.signedMorseCochainCupProduct hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j m him a b) c -
      hX₀.signedMorseCochainCupProduct hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₁ hg' R i l n hln a
        (hY'.signedMorseCochainCupProduct hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hf₂ hf₃ R j k l hjl b c) =
      signedMorseCochainRestriction f₀ R n (φ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R) := by
    rw [← hφ, map_sub]
    -- The cochains are typed as terms of the cochain complexes, which are the modules of additive
    -- maps only by definition, so the rewrites are applied through `congrArg`.
    congr 1
    · exact (signedMorseCochainCupProduct_apply hmn _ c).trans (congrArg
        (fun x ↦ signedMorseCochainRestriction f₀ R n
          (hX₀.signedMorseCupProduct hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hg hf₃ R x
            (signedMorseCochainExtension f₃ R k c)))
        (signedMorseCochainExtension_signedMorseCochainCupProduct him a b))
    · exact (signedMorseCochainCupProduct_apply hln a _).trans (congrArg
        (fun x ↦ signedMorseCochainRestriction f₀ R n
          (hX₀.signedMorseCupProduct hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₁ hg' R
            (signedMorseCochainExtension f₁ R i a) x))
        (signedMorseCochainExtension_signedMorseCochainCupProduct hjl b c))
  exact hsub ▸ h₀.signedMorseCochainRestriction_comp_signedMorseBoundary_mem_range n φ

/-- **The integral Morse cup product is associative on cohomology when the defects of an
associativity homotopy vanish.** Let `R` be a commutative ring, and let the integral Morse
diagonals of `(X₀; Y, X₃)`, `(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)` be chain maps and the
six pseudo-gradients be Morse–Smale, so that the integral Morse cup products on cohomology with
coefficients in `R` are defined. Suppose that for some integer tree
counts `τ` the defect `signedMorseTreeDefect` of the associativity homotopy formula vanishes in `R`
at all critical points `p`, `q`, `r` and `s` with `ind p = ind q + ind r + ind s`. Then for classes
`α`, `β` and `γ` of degrees `i`, `j` and `k`, `(α ∪ β) ∪ γ = α ∪ (β ∪ γ)` in the Morse cohomology
of `f₀` with coefficients in `R`. -/
theorem signedMorseCohomologyCupProduct_assoc_of_signedMorseTreeDefect_eq_zero
    (τ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ →
      criticalPoints 𝓘(ℝ, E) f₂ → criticalPoints 𝓘(ℝ, E) f₃ → ℤ)
    (hτ : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s →
      (hX₀.signedMorseTreeDefect hX₁ hX₂ hX₃ hY hY' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ' τ p q r s : R) = 0)
    {i j k m l n : ℕ} (him : i + j = m) (hmn : m + k = n) (hjl : j + k = l) (hln : i + l = n)
    (α : (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).homology i)
    (β : (h₂.signedMorseCochainComplex 𝔬₂ hf₂ R).homology j)
    (γ : (h₃.signedMorseCochainComplex 𝔬₃ hf₃ R).homology k) :
    signedMorseCohomologyCupProduct hX₀ hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hf₀ hg hf₃ R hΔL h₀ hₑ h₃ m k n hmn
        (signedMorseCohomologyCupProduct hY hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hg hf₁ hf₂ R hΔL' hₑ h₁ h₂ i j m
          him α β) γ =
      signedMorseCohomologyCupProduct hX₀ hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₀ hf₁ hg' R hΔR h₀ h₁ hₑ' i l n
        hln α (signedMorseCohomologyCupProduct hY' hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hg' hf₂ hf₃ R hΔR' hₑ' h₂
          h₃ j k l hjl β γ) := by
  have hH := (signedMorseCupProduct_signedMorseCupProduct_sub_eq_iff hf₀ hf₁ hf₂ hf₃ hg hg').2
    fun p q r s ↦ by
      by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s
      · exact hτ p q r s hind
      · rw [signedMorseTreeDefect_eq_zero_of_manifoldMorseIndex_ne hind, Int.cast_zero]
  -- On forms vanishing on boundaries, the associativity homotopy formula leaves only the term
  -- `H(a, b, c) ∘ ∂₀`.
  refine signedMorseCohomologyCupProduct_assoc_of_exists hΔL hΔL' hΔR hΔR' h₀ h₁ h₂ h₃ hₑ hₑ'
    (fun a b c ha hb hc ↦ ⟨signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b c, ?_⟩) him hmn hjl
    hln α β γ
  rw [hH a b c, ha, hb, hc]
  simp

end Integral

end IsAdaptedPseudoGradient

end TauCeti
