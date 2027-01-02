/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Refl
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Generic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Transverse
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.ChainMap
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.SignedEnds
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Unit

/-!
# Naturality of the integral Morse cup product under comparison maps

Let `f₀`, `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀`, `X₁` adapted to them and orientation data `𝔬₀`, `𝔬₁`, and let `R` be a
commutative ring. When the pair `(X₀, X₁)` is Morse–Smale, counting the points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with signs, for `ind p = ind q`, gives the *comparison map*

`κ₀₁ : H^n(f₁, X₁; R) → H^n(f₀, X₀; R)`

(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseCohomologyComparison`, defined in
`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Refl`), the map induced on cohomology
by the continuation map along the identity of `M`. The integral Morse cup product takes the classes
of two Morse data to the cohomology of a third. This file proves that the comparison maps carry the
cup product of three Morse data to that of another three, when two sets of metric flow trees joining
them are transverse
(`IsMorseSmaleTree.signedMorseCohomologyComparison_signedMorseCohomologyCupProduct`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`).

**The unit.** For a Morse–Smale triple `(X₀; X₁, X₂)` the rigid Y-flow lines whose first leaf ends
at a critical point of index `0` are the points of `W^u_{X₀}(p) ∩ W^s_{X₂}(r)`. So the cup product
with the unit class of `f₁` is the comparison map, `1 ∪ β = κ₀₂ β`, and likewise `α ∪ 1 = κ₀₁ α`.

**The argument.** Associativity of the cup product of the data of a Morse–Smale tree
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.signedMorseCohomologyCupProduct_assoc`), with
one of the three classes the unit, therefore moves comparison maps through cup products: for a tree
with root `X₀`, leaves `X₁`, `X₂` and `X₃`, and internal edges `Y` and `Y'`,

* `κ(β ∪ γ) = κ(β) ∪ γ`, from `(1 ∪ β) ∪ γ = 1 ∪ (β ∪ γ)`;
* `κ(α) ∪ γ = α ∪ κ(γ)`, from `(α ∪ 1) ∪ γ = α ∪ (1 ∪ γ)`;
* `κ(α ∪ β) = α ∪ κ(β)`, from `(α ∪ β) ∪ 1 = α ∪ (β ∪ 1)`.

Let `(X₀; X₁, X₂)` and `(Y₀; Y₁, Y₂)` be two triples of Morse data. For classes `α` of `Y₁` and `β`
of `Y₂`, the third identity, for the tree with leaves `Y₁`, `Y₂`, `Z` and internal edges `Y₀`, `X₂`,
and the second, for the tree with leaves `Y₁`, `Z'`, `X₂` and internal edges `X₁`, `X₂`, give

`κ(α ∪ β) = α ∪ κ(β) = κ(α) ∪ κ(β)`,

the middle product being that of `(X₀; Y₁, X₂)`, which is a Morse–Smale triple because the second
tree is transverse at length zero. Here `Z` and `Z'` are auxiliary Morse data that carry only the
unit class. No homotopy between the two cup products has to be constructed.

**Generic data.** The transversality of the two trees and of the triples at their vertices holds
after moving `Y₁`, `Y₂`, `Z` and `Z'` by diffeomorphisms arbitrarily close to the identity, by
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Generic`. So when `(X₀, Y₀)` is a
Morse–Smale pair, arbitrarily small motions of `Y₁` and `Y₂` make the comparison maps carry the cup
product of `(Y₀; Y₁, Y₂)` to that of `(X₀; X₁, X₂)`, without any assumption on trees
(`exists_frequently_signedMorseCohomologyComparison_signedMorseCohomologyCupProduct`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`).

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmalePair.signedMorseCohomologyComparison_signedMorseCohomologyUnit`: the comparison map
  preserves the unit class.
* `IsMorseSmaleTriple.signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_left_eq_comparison`
  and its `_right` twin: the cup product with a unit class is a comparison map.
* `IsMorseSmaleTree.signedMorseCohomologyComparison_signedMorseCohomologyCupProduct_eq_left`,
  `IsMorseSmaleTree.signedMorseCohomologyCupProduct_signedMorseCohomologyComparison_left_eq_right`,
  `IsMorseSmaleTree.signedMorseCohomologyComparison_signedMorseCohomologyCupProduct_eq_right`:
  the three identities above.
* `IsMorseSmaleTree.signedMorseCohomologyComparison_signedMorseCohomologyCupProduct`: the
  comparison maps carry the cup product of `(Y₀; Y₁, Y₂)` to that of `(X₀; X₁, X₂)`.
* `exists_frequently_signedMorseCohomologyComparison_signedMorseCohomologyCupProduct`: they do so
  after arbitrarily small motions of `Y₁` and `Y₂`, with no hypothesis on trees.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (continuation maps).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§3–5 (perturbed flow trees of one Morse
  function, and the A∞ relations of the products counting them).
-/

public section

universe u v

open CategoryTheory
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g₀ g₁ g₂ g g' k k' : M → ℝ}
  {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y Y' Z Z' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}

/-! ### The comparison map and the unit class -/

section Comparison

variable (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (R : Type v) [CommRing R]

/-- **The comparison map preserves the unit class** of integral Morse cohomology. -/
@[simp]
theorem IsMorseSmalePair.signedMorseCohomologyComparison_signedMorseCohomologyUnit :
    h.signedMorseCohomologyComparison h₀ h₁ 𝔬₀ 𝔬₁ hf₀ hf₁ R 0
        (h₁.signedMorseCohomologyUnit 𝔬₁ hf₁ R) = h₀.signedMorseCohomologyUnit 𝔬₀ hf₀ R := by
  rw [IsMorseSmale.signedMorseCohomologyUnit_def, IsMorseSmale.signedMorseCohomologyUnit_def,
    signedMorseCohomologyComparison_homologyπ_moduleCatCyclesMk]
  congr 2
  rw [MorseOrientation.signedMorseCochainUnit_def, MorseOrientation.signedMorseCochainUnit_def,
    signedMorseCochainRestriction_comp_signedContinuationMapAt, signedContinuationMap_refl,
    h.signedMorseAugmentation_comp_signedPairMap 𝔬₀ 𝔬₁ hf₀ hf₁ R]

end Comparison

/-! ### The cup product with a unit class -/

namespace IsMorseSmaleTriple

variable (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (h₂ : hX₂.IsMorseSmale) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (𝔬₂ : MorseOrientation f₂ X₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (R : Type v) [CommRing R]

include h h₀ h₂ hf₀ in
/-- **The cup product of cochains with the unit cocycle on the left** is the graded integral
continuation map along the identity: `1 ∪ b` counts the points of `W^u_{X₀}(p) ∩ W^s_{X₂}(r)` with
signs. -/
theorem signedMorseCochainCupProduct_signedMorseCochainUnit_left_eq_comp_signedContinuationMapAt
    {j : ℕ}
    (b : ({r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j} →₀ ℤ) →ₗ[ℤ] R) :
    hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R 0 j j (zero_add j)
        (𝔬₁.signedMorseCochainUnit R) b =
      b ∘ₗ hX₀.signedContinuationMapAt hX₂ 𝔬₀ 𝔬₂ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf₂ ℤ j := by
  rw [signedMorseCochainCupProduct_apply,
    MorseOrientation.signedMorseCochainExtension_signedMorseCochainUnit,
    signedMorseCupProduct_signedMorseAugmentation_left_eq_comp_signedPairMap hf₁ hf₂
      (fun _ _ hpr ↦ h.isMorseSmalePair_right.finite_unstableSet_inter_stableSet h₀ h₂ hf₀ hf₂
        hpr.le)
      -- A Y-flow line from `p` to `c` and `r` with `ind p = ind r` has `ind c = 0`.
      fun _ _ _ _ _ ↦ h.morseYSlice_eq_empty hf₀ (by omega),
    ← signedContinuationMap_refl, ← signedMorseCochainRestriction_comp_signedContinuationMapAt,
    signedMorseCochainRestriction_signedMorseCochainExtension]

include h h₀ h₁ hf₀ in
/-- **The cup product of cochains with the unit cocycle on the right** is the graded integral
continuation map along the identity: `a ∪ 1` counts the points of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with
signs. -/
theorem signedMorseCochainCupProduct_signedMorseCochainUnit_right_eq_comp_signedContinuationMapAt
    {i : ℕ}
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i} →₀ ℤ) →ₗ[ℤ] R) :
    hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i 0 i (add_zero i) a
        (𝔬₂.signedMorseCochainUnit R) =
      a ∘ₗ hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf₁ ℤ i := by
  rw [signedMorseCochainCupProduct_apply,
    MorseOrientation.signedMorseCochainExtension_signedMorseCochainUnit,
    signedMorseCupProduct_signedMorseAugmentation_right_eq_comp_signedPairMap hf₁ hf₂
      (fun _ _ hpq ↦ h.isMorseSmalePair_left.finite_unstableSet_inter_stableSet h₀ h₁ hf₀ hf₁
        hpq.le)
      -- A Y-flow line from `p` to `q` and `c` with `ind p = ind q` has `ind c = 0`.
      fun _ _ _ _ _ ↦ h.morseYSlice_eq_empty hf₀ (by omega),
    ← signedContinuationMap_refl, ← signedMorseCochainRestriction_comp_signedContinuationMapAt,
    signedMorseCochainRestriction_signedMorseCochainExtension]

/-- **The cup product with the unit class on the left is the comparison map**: `1 ∪ β = κ₀₂ β` for
a class `β` of `f₂`. When the root and the second leaf are the same Morse datum
`(f₂, X₂, 𝔬₂) = (f₀, X₀, 𝔬₀)`, this is the left unit law
`signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_left`. -/
theorem signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_left_eq_comparison {j : ℕ}
    (β : (h₂.signedMorseCochainComplex 𝔬₂ hf₂ R).homology j) :
    signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R
        (h.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ h₁ h₂ hf₀ hf₁ hf₂ 𝔬₀ 𝔬₁ 𝔬₂) h₀ h₁ h₂
        0 j j (zero_add j) (h₁.signedMorseCohomologyUnit 𝔬₁ hf₁ R) β =
      h.isMorseSmalePair_right.signedMorseCohomologyComparison h₀ h₂ 𝔬₀ 𝔬₂ hf₀ hf₂ R j β := by
  rw [signedMorseCohomologyCupProduct_def, IsMorseSmale.signedMorseCohomologyUnit_def,
    IsMorseSmalePair.signedMorseCohomologyComparison_def]
  exact CochainComplex.moduleCatHomologyMap₂_left_eq_homologyMap _ _ _ _
    (h₁.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬₁ hf₁ R)
    (fun _ ↦
      (h.signedMorseCochainCupProduct_signedMorseCochainUnit_left_eq_comp_signedContinuationMapAt
        h₀ h₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R _).trans
        (signedContinuationCochainMap_f_apply h₀ h₂ _ R j _).symm) β

/-- **The cup product with the unit class on the right is the comparison map**: `α ∪ 1 = κ₀₁ α` for
a class `α` of `f₁`. When the root and the first leaf are the same Morse datum
`(f₁, X₁, 𝔬₁) = (f₀, X₀, 𝔬₀)`, this is the right unit law
`signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_right`. -/
theorem signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_right_eq_comparison {i : ℕ}
    (α : (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).homology i) :
    signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R
        (h.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ h₁ h₂ hf₀ hf₁ hf₂ 𝔬₀ 𝔬₁ 𝔬₂) h₀ h₁ h₂
        i 0 i (add_zero i) α (h₂.signedMorseCohomologyUnit 𝔬₂ hf₂ R) =
      h.isMorseSmalePair_left.signedMorseCohomologyComparison h₀ h₁ 𝔬₀ 𝔬₁ hf₀ hf₁ R i α := by
  rw [signedMorseCohomologyCupProduct_def, IsMorseSmale.signedMorseCohomologyUnit_def,
    IsMorseSmalePair.signedMorseCohomologyComparison_def]
  exact CochainComplex.moduleCatHomologyMap₂_right_eq_homologyMap _ _ _ _
    (h₂.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬₂ hf₂ R)
    (fun _ ↦
      (h.signedMorseCochainCupProduct_signedMorseCochainUnit_right_eq_comp_signedContinuationMapAt
        h₀ h₁ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R _).trans
        (signedContinuationCochainMap_f_apply h₀ h₁ _ R i _).symm) α

end IsMorseSmaleTriple

/-! ### Moving comparison maps through cup products -/

namespace IsMorseSmaleTree

section Tree

variable {hX₃ : IsAdaptedPseudoGradient f₃ X₃} {hY : IsAdaptedPseudoGradient g Y}
  {hY' : IsAdaptedPseudoGradient g' Y'}
  (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (hL : IsMorseSmaleTriple hX₀ hY hX₃)
  (hL' : IsMorseSmaleTriple hY hX₁ hX₂) (hR : IsMorseSmaleTriple hX₀ hX₁ hY')
  (hR' : IsMorseSmaleTriple hY' hX₂ hX₃) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale) (hY's : hY'.IsMorseSmale)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
  (𝔬₃ : MorseOrientation f₃ X₃) (𝔬ₑ : MorseOrientation g Y) (𝔬ₑ' : MorseOrientation g' Y')
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
  (R : Type v) [CommRing R]

include h h₁ hf₁ in
/-- **Moving a comparison map onto the first factor.** For Morse–Smale tree data with root `X₀`,
leaves `X₁`, `X₂`, `X₃` and internal edges `Y`, `Y'`, and classes `β` of `f₂` and `γ` of `f₃`,
`κ(β ∪ γ) = κ(β) ∪ γ` in the Morse cohomology of `f₀`. The first product is taken in the cohomology
of `g'` and the second is that of `(X₀; Y, X₃)`. -/
theorem signedMorseCohomologyComparison_signedMorseCohomologyCupProduct_eq_left
    {i j n : ℕ} (hn : i + j = n)
    (β : (h₂.signedMorseCochainComplex 𝔬₂ hf₂ R).homology i)
    (γ : (h₃.signedMorseCochainComplex 𝔬₃ hf₃ R).homology j) :
    hR.isMorseSmalePair_right.signedMorseCohomologyComparison h₀ hY's 𝔬₀ 𝔬ₑ' hf₀ hg' R n
        (signedMorseCohomologyCupProduct hY' hX₂ hX₃ 𝔬ₑ' 𝔬₂ 𝔬₃ hg' hf₂ hf₃ R
          (hR'.signedMorseDiagonalMap_comp_signedMorseBoundary hY's h₂ h₃ hg' hf₂ hf₃ 𝔬ₑ' 𝔬₂ 𝔬₃)
          hY's h₂ h₃ i j n hn β γ) =
      signedMorseCohomologyCupProduct hX₀ hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hf₀ hg hf₃ R
        (hL.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ hYs h₃ hf₀ hg hf₃ 𝔬₀ 𝔬ₑ 𝔬₃) h₀ hYs h₃
        i j n hn
        (hL'.isMorseSmalePair_right.signedMorseCohomologyComparison hYs h₂ 𝔬ₑ 𝔬₂ hg hf₂ R i β)
        γ := by
  obtain ⟨𝔬₁⟩ := hX₁.nonempty_morseOrientation
  rw [← hR.signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_left_eq_comparison h₀ h₁ hY's
      𝔬₀ 𝔬₁ 𝔬ₑ',
    ← hL'.signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_left_eq_comparison hYs h₁ h₂ 𝔬ₑ
      𝔬₁ 𝔬₂]
  exact (IsMorseSmaleTriple.signedMorseCohomologyCupProduct_assoc h hL hL' hR hR' h₀ h₁ h₂ h₃ hYs
    hY's hf₀ hf₁ hf₂ hf₃ hg hg' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ' (zero_add i) hn hn (zero_add n) _ β γ).symm

include h h₂ hf₂ in
/-- **Moving a comparison map between the factors.** For Morse–Smale tree data with root `X₀`,
leaves `X₁`, `X₂`, `X₃` and internal edges `Y`, `Y'`, and classes `α` of `f₁` and `γ` of `f₃`,
`κ(α) ∪ γ = α ∪ κ(γ)` in the Morse cohomology of `f₀`. The first product is that of `(X₀; Y, X₃)`
and the second is that of `(X₀; X₁, Y')`. -/
theorem signedMorseCohomologyCupProduct_signedMorseCohomologyComparison_left_eq_right
    {i j n : ℕ} (hn : i + j = n)
    (α : (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).homology i)
    (γ : (h₃.signedMorseCochainComplex 𝔬₃ hf₃ R).homology j) :
    signedMorseCohomologyCupProduct hX₀ hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ hf₀ hg hf₃ R
        (hL.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ hYs h₃ hf₀ hg hf₃ 𝔬₀ 𝔬ₑ 𝔬₃) h₀ hYs h₃
        i j n hn
        (hL'.isMorseSmalePair_left.signedMorseCohomologyComparison hYs h₁ 𝔬ₑ 𝔬₁ hg hf₁ R i α) γ =
      signedMorseCohomologyCupProduct hX₀ hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₀ hf₁ hg' R
        (hR.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ h₁ hY's hf₀ hf₁ hg' 𝔬₀ 𝔬₁ 𝔬ₑ') h₀ h₁
        hY's i j n hn α
        (hR'.isMorseSmalePair_right.signedMorseCohomologyComparison hY's h₃ 𝔬ₑ' 𝔬₃ hg' hf₃ R j
          γ) := by
  obtain ⟨𝔬₂⟩ := hX₂.nonempty_morseOrientation
  rw [← hL'.signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_right_eq_comparison hYs h₁ h₂
      𝔬ₑ 𝔬₁ 𝔬₂,
    ← hR'.signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_left_eq_comparison hY's h₂ h₃
      𝔬ₑ' 𝔬₂ 𝔬₃]
  exact IsMorseSmaleTriple.signedMorseCohomologyCupProduct_assoc h hL hL' hR hR' h₀ h₁ h₂ h₃ hYs
    hY's hf₀ hf₁ hf₂ hf₃ hg hg' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ' (add_zero i) hn (zero_add j) hn α _ γ

include h h₃ hf₃ in
/-- **Moving a comparison map onto the second factor.** For Morse–Smale tree data with root `X₀`,
leaves `X₁`, `X₂`, `X₃` and internal edges `Y`, `Y'`, and classes `α` of `f₁` and `β` of `f₂`,
`κ(α ∪ β) = α ∪ κ(β)` in the Morse cohomology of `f₀`. The first product is taken in the cohomology
of `g` and the second is that of `(X₀; X₁, Y')`. -/
theorem signedMorseCohomologyComparison_signedMorseCohomologyCupProduct_eq_right
    {i j n : ℕ} (hn : i + j = n)
    (α : (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).homology i)
    (β : (h₂.signedMorseCochainComplex 𝔬₂ hf₂ R).homology j) :
    hL.isMorseSmalePair_left.signedMorseCohomologyComparison h₀ hYs 𝔬₀ 𝔬ₑ hf₀ hg R n
        (signedMorseCohomologyCupProduct hY hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ hg hf₁ hf₂ R
          (hL'.signedMorseDiagonalMap_comp_signedMorseBoundary hYs h₁ h₂ hg hf₁ hf₂ 𝔬ₑ 𝔬₁ 𝔬₂)
          hYs h₁ h₂ i j n hn α β) =
      signedMorseCohomologyCupProduct hX₀ hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ' hf₀ hf₁ hg' R
        (hR.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ h₁ hY's hf₀ hf₁ hg' 𝔬₀ 𝔬₁ 𝔬ₑ') h₀ h₁
        hY's i j n hn α
        (hR'.isMorseSmalePair_left.signedMorseCohomologyComparison hY's h₂ 𝔬ₑ' 𝔬₂ hg' hf₂ R j
          β) := by
  obtain ⟨𝔬₃⟩ := hX₃.nonempty_morseOrientation
  rw [← hL.signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_right_eq_comparison h₀ hYs h₃
      𝔬₀ 𝔬ₑ 𝔬₃,
    ← hR'.signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_right_eq_comparison hY's h₂ h₃
      𝔬ₑ' 𝔬₂ 𝔬₃]
  exact IsMorseSmaleTriple.signedMorseCohomologyCupProduct_assoc h hL hL' hR hR' h₀ h₁ h₂ h₃ hYs
    hY's hf₀ hf₁ hf₂ hf₃ hg hg' 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ 𝔬ₑ' hn (add_zero n) (add_zero j) hn α β _

end Tree

/-! ### Naturality under a change of Morse data -/

section Naturality

variable {hY₀ : IsAdaptedPseudoGradient g₀ Y₀} {hY₁ : IsAdaptedPseudoGradient g₁ Y₁}
  {hY₂ : IsAdaptedPseudoGradient g₂ Y₂} {hZ : IsAdaptedPseudoGradient k Z}
  {hZ' : IsAdaptedPseudoGradient k' Z'}

/-- **The comparison maps carry one integral Morse cup product to another.** Let `(X₀; X₁, X₂)` and
`(Y₀; Y₁, Y₂)` be Morse–Smale triples of Morse–Smale pseudo-gradients adapted to Morse functions on
a compact boundaryless manifold, with any orientation data. Suppose that for some Morse–Smale
pseudo-gradients `Z` and `Z'` adapted to Morse functions

* the tree data with root `X₀`, leaves `Y₁`, `Y₂`, `Z` and internal edges `Y₀`, `X₂`, and
* the tree data with root `X₀`, leaves `Y₁`, `Z'`, `X₂` and internal edges `X₁`, `X₂`

are Morse–Smale, together with the triples `(X₀; Y₀, Z)`, `(X₂; Y₂, Z)`, `(X₁; Y₁, Z')` and
`(X₂; Z', X₂)` at their vertices. Then for classes `α` of `g₁` and `β` of `g₂` with
coefficients in a commutative ring, the comparison maps `κᵢ` from the Morse cohomology of
`(gᵢ, Yᵢ)` to that of `(fᵢ, Xᵢ)` satisfy `κ₀(α ∪ β) = κ₁(α) ∪ κ₂(β)`. -/
theorem signedMorseCohomologyComparison_signedMorseCohomologyCupProduct
    (hT : IsMorseSmaleTree hX₀ hY₁ hY₂ hZ hY₀ hX₂) (hT' : IsMorseSmaleTree hX₀ hY₁ hZ' hX₂ hX₁ hX₂)
    (hX : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hY : IsMorseSmaleTriple hY₀ hY₁ hY₂)
    (hZ₀ : IsMorseSmaleTriple hX₀ hY₀ hZ) (hZ₁ : IsMorseSmaleTriple hX₁ hY₁ hZ')
    (hZ₂ : IsMorseSmaleTriple hX₂ hY₂ hZ) (hZ₂' : IsMorseSmaleTriple hX₂ hZ' hX₂)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₀' : hY₀.IsMorseSmale) (h₁' : hY₁.IsMorseSmale) (h₂' : hY₂.IsMorseSmale)
    (hZs : hZ.IsMorseSmale) (hZs' : hZ'.IsMorseSmale)
    (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
    (𝔬₀' : MorseOrientation g₀ Y₀) (𝔬₁' : MorseOrientation g₁ Y₁) (𝔬₂' : MorseOrientation g₂ Y₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hg₀ : IsMorse 𝓘(ℝ, E) g₀) (hg₁ : IsMorse 𝓘(ℝ, E) g₁) (hg₂ : IsMorse 𝓘(ℝ, E) g₂)
    (hk : IsMorse 𝓘(ℝ, E) k) (hk' : IsMorse 𝓘(ℝ, E) k') (R : Type v) [CommRing R] {i j n : ℕ}
    (hn : i + j = n)
    (α : (h₁'.signedMorseCochainComplex 𝔬₁' hg₁ R).homology i)
    (β : (h₂'.signedMorseCochainComplex 𝔬₂' hg₂ R).homology j) :
    hZ₀.isMorseSmalePair_left.signedMorseCohomologyComparison h₀ h₀' 𝔬₀ 𝔬₀' hf₀ hg₀ R n
        (signedMorseCohomologyCupProduct hY₀ hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₀ hg₁ hg₂ R
          (hY.signedMorseDiagonalMap_comp_signedMorseBoundary h₀' h₁' h₂' hg₀ hg₁ hg₂ 𝔬₀' 𝔬₁' 𝔬₂')
          h₀' h₁' h₂' i j n hn α β) =
      signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R
        (hX.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ h₁ h₂ hf₀ hf₁ hf₂ 𝔬₀ 𝔬₁ 𝔬₂) h₀ h₁ h₂
        i j n hn
        (hZ₁.isMorseSmalePair_left.signedMorseCohomologyComparison h₁ h₁' 𝔬₁ 𝔬₁' hf₁ hg₁ R i α)
        (hZ₂.isMorseSmalePair_left.signedMorseCohomologyComparison h₂ h₂' 𝔬₂ 𝔬₂' hf₂ hg₂ R j
          β) := by
  -- `κ₀(α ∪ β) = α ∪ κ₂(β) = κ₁(α) ∪ κ₂(β)`, the middle product being that of `(X₀; Y₁, X₂)`.
  have hXY := hT'.isMorseSmaleTriple_omit_second_leaf
  rw [hT.signedMorseCohomologyComparison_signedMorseCohomologyCupProduct_eq_right hZ₀ hY hXY hZ₂ h₀
      h₁' h₂' hZs h₀' h₂
      𝔬₀ 𝔬₁' 𝔬₂' 𝔬₀' 𝔬₂ hf₀ hg₁ hg₂ hk hg₀ hf₂,
    hT'.signedMorseCohomologyCupProduct_signedMorseCohomologyComparison_left_eq_right hX hZ₁ hXY
      hZ₂' h₀ h₁' hZs' h₂ h₁ h₂
      𝔬₀ 𝔬₁' 𝔬₂ 𝔬₁ 𝔬₂ hf₀ hg₁ hk' hf₂ hf₁ hf₂,
    h₂.signedMorseCohomologyComparison_self, LinearMap.id_apply]

end Naturality

end IsMorseSmaleTree

/-! ### Naturality for generic data -/

section Generic

variable {hY₀ : IsAdaptedPseudoGradient g₀ Y₀} {hY₁ : IsAdaptedPseudoGradient g₁ Y₁}
  {hY₂ : IsAdaptedPseudoGradient g₂ Y₂}

/-- **The comparison maps are multiplicative after arbitrarily small motions of the leaves.** On a
compact boundaryless manifold `M`, let `(X₀; X₁, X₂)` be a Morse–Smale triple of Morse–Smale
pseudo-gradients, and let `Y₀`, `Y₁` and `Y₂` be Morse–Smale pseudo-gradients such that `(X₀, Y₀)`
is a Morse–Smale pair, all adapted to Morse functions. There are finitely many complete smooth
vector fields `V` on `M` such that, for times `t 0` and `t 1` arbitrarily close to `0`, the
pullbacks `Y₁'` and `Y₂'` of `Y₁` and `Y₂` under the ordered flows of `V` for the times `t 0` and
`t 1` have the following property: `(Y₀; Y₁', Y₂')` is a Morse–Smale triple of Morse–Smale
pseudo-gradients, `(X₁, Y₁')` and `(X₂, Y₂')` are Morse–Smale pairs, and the comparison maps `κᵢ`
satisfy `κ₀(α ∪ β) = κ₁(α) ∪ κ₂(β)`, for all orientation data and all commutative rings of
coefficients. No tree has to be assumed transverse. For the times `0` the ordered flow is the
identity (`TauCeti.orderedFlowDiffeomorph_zero`). -/
theorem exists_frequently_signedMorseCohomologyComparison_signedMorseCohomologyCupProduct
    (hX : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hY₀' : IsMorseSmalePair hX₀ hY₀)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₀' : hY₀.IsMorseSmale) (h₁' : hY₁.IsMorseSmale) (h₂' : hY₂.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hg₀ : IsMorse 𝓘(ℝ, E) g₀) (hg₁ : IsMorse 𝓘(ℝ, E) g₁) (hg₂ : IsMorse 𝓘(ℝ, E) g₂) :
    ∃ (k : ℕ) (V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x)
      (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
      (hc : ∀ i, IsCompleteVectorField (V i)),
      ∃ᶠ t in 𝓝 (0 : Fin 2 → Fin k → ℝ),
        let σ (i : Fin 2) := orderedFlowDiffeomorph le_top hV hc (t i)
        ∃ (hY : IsMorseSmaleTriple hY₀ (hY₁.mpullback (σ 0)) (hY₂.mpullback (σ 1)))
          (hXY₁ : IsMorseSmalePair hX₁ (hY₁.mpullback (σ 0)))
          (hXY₂ : IsMorseSmalePair hX₂ (hY₂.mpullback (σ 1)))
          (hs₁ : (hY₁.mpullback (σ 0)).IsMorseSmale) (hs₂ : (hY₂.mpullback (σ 1)).IsMorseSmale)
          (hg₁' : IsMorse 𝓘(ℝ, E) (g₁ ∘ σ 0)) (hg₂' : IsMorse 𝓘(ℝ, E) (g₂ ∘ σ 1)),
          ∀ (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
            (𝔬₂ : MorseOrientation f₂ X₂) (𝔬₀' : MorseOrientation g₀ Y₀)
            (𝔬₁' : MorseOrientation (g₁ ∘ σ 0) (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (σ 0) Y₁))
            (𝔬₂' : MorseOrientation (g₂ ∘ σ 1) (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (σ 1) Y₂))
            (R : Type v) [CommRing R] {i j n : ℕ} (hn : i + j = n)
            (α : (hs₁.signedMorseCochainComplex 𝔬₁' hg₁' R).homology i)
            (β : (hs₂.signedMorseCochainComplex 𝔬₂' hg₂' R).homology j),
            hY₀'.signedMorseCohomologyComparison h₀ h₀' 𝔬₀ 𝔬₀' hf₀ hg₀ R n
                (signedMorseCohomologyCupProduct hY₀ _ _ 𝔬₀' 𝔬₁' 𝔬₂' hg₀ hg₁' hg₂' R
                  (hY.signedMorseDiagonalMap_comp_signedMorseBoundary h₀' hs₁ hs₂ hg₀ hg₁' hg₂'
                    𝔬₀' 𝔬₁' 𝔬₂') h₀' hs₁ hs₂ i j n hn α β) =
              signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R
                (hX.signedMorseDiagonalMap_comp_signedMorseBoundary h₀ h₁ h₂ hf₀ hf₁ hf₂ 𝔬₀ 𝔬₁
                  𝔬₂) h₀ h₁ h₂ i j n hn
                (hXY₁.signedMorseCohomologyComparison h₁ hs₁ 𝔬₁ 𝔬₁' hf₁ hg₁' R i α)
                (hXY₂.signedMorseCohomologyComparison h₂ hs₂ 𝔬₂ 𝔬₂' hf₂ hg₂' R j β) := by
  -- The auxiliary leaves `Z` and `Z'` can be started at `X₂`.
  obtain ⟨k, V, hV, hc, hfr⟩ :=
    exists_frequently_isMorseSmaleTree_and_isMorseSmaleTree_mpullback_orderedFlowDiffeomorph
      hX.isMorseSmalePair_right h₂ hY₀' hX₁ hY₁ hY₂ hX₂ hX₂ hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ hf₂ hf₂
  -- Keep the times of the two leaves `Y₁` and `Y₂`, which are the first two of the four.
  have hlim : Filter.Tendsto (fun (t : Fin 4 → Fin k → ℝ) ↦ ![t 0, t 1]) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have hs {g : M → ℝ} {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hY : IsAdaptedPseudoGradient g Y}
      (h : hY.IsMorseSmale) (σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : (hY.mpullback σ).IsMorseSmale :=
    h.pullback (Diffeomorph.mfderiv_apply_mpullback σ (by simp) Y)
  refine ⟨k, V, hV, hc, hlim.frequently (hfr.mono ?_)⟩
  rintro t ⟨hT, hT', hY, hZ₀, hZ₁, hZ₂, hZ₂'⟩
  -- Evaluate `![t 0, t 1]` at the two leaves.
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨hY, hZ₁.isMorseSmalePair_left, hZ₂.isMorseSmalePair_left, hs h₁' _, hs h₂' _,
    (isMorse_comp_diffeomorph_iff _).2 hg₁, (isMorse_comp_diffeomorph_iff _).2 hg₂, ?_⟩
  intro 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₀' 𝔬₁' 𝔬₂' R _ i j n hn α β
  exact hT.signedMorseCohomologyComparison_signedMorseCohomologyCupProduct hT' hX hY hZ₀ hZ₁ hZ₂
    hZ₂' h₀ h₁ h₂ h₀' (hs h₁' _) (hs h₂' _) (hs h₂ _) (hs h₂ _) 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₀' 𝔬₁' 𝔬₂' hf₀ hf₁ hf₂
    hg₀ _ _ ((isMorse_comp_diffeomorph_iff _).2 hf₂) ((isMorse_comp_diffeomorph_iff _).2 hf₂) R hn
    α β

end Generic

end IsAdaptedPseudoGradient

end TauCeti
