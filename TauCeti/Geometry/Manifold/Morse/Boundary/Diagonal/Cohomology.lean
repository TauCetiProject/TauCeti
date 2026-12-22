/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Augmentation
public import TauCeti.Geometry.Manifold.Morse.Boundary.Cochain
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.ChainMap
public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
import TauCeti.Algebra.Module.ZMod.Sign
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Unit

/-!
# The mod-two Morse cup product on cohomology

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them and forming a Morse–Smale triple
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`). The mod-two Morse cup product
`TauCeti.morseCupProduct` of the Y-slices `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` multiplies
linear forms on all mod-two Morse chains of `f₁` and of `f₂`, and satisfies the Leibniz rule
`δ(a ∪ b) = δa ∪ b + a ∪ δb`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCupProduct_comp_morseBoundary`). This
file makes it a product of the graded mod-two Morse cochain complexes
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainComplex`, whose cochains of degree `i`
are the linear forms on the Morse chains of index `i`, and descends it to Morse cohomology.

**Cochains.** A cochain `a` of degree `i` extends by zero to a linear form on all Morse chains
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainExtension`), which vanishes on the
critical points of index other than `i`, and a linear form on all Morse chains restricts to a
cochain of each degree (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainRestriction`).
For cochains `a` of degree `i` of
`f₁` and `b` of degree `j` of `f₂`, and `i + j = n`, the cochain `a ∪ b` of degree `n` of `f₀`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainCupProduct`) is the cup product of these
extensions, restricted to the chains of index `n`. Its value at a critical point `p` of index `n`
is the sum over the critical points `q` of `f₁` of index `i` and `r` of `f₂` of index `j` of the
number of points of the Y-slice from `p` to `q` and `r` modulo two times `a q * b r`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainCupProduct_hom_single`). Since the
extension by zero of the coboundary `δa = a ∘ ∂` is the extension of `a` composed with the total
boundary (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainExtension_d`), and similarly
for restriction, the Leibniz rule of the total cup product becomes the Leibniz rule of the graded
one
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCochainComplex_d_morseCochainCupProduct`),
in the form `δ(a ∪ b) = δa ∪ b + (-1) ^ i a ∪ δb` of a product of cochains, whose sign is `1`
modulo two.

**Cohomology.** By the Leibniz rule, the cup product of two cocycles is a cocycle, and the cup
product of a cocycle and a coboundary, in either order, is a coboundary. So the cup product
descends to a `ZMod 2`-bilinear map

`H^i(f₁, X₁; ZMod 2) × H^j(f₂, X₂; ZMod 2) → H^n(f₀, X₀; ZMod 2)`, `i + j = n`,

the **mod-two Morse cup product on cohomology**
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct`), which sends the
classes of two cocycles to the class of their cup product
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_homologyπ`). It is
the instance for the Morse cochain complexes of the product on the cohomology of cochain
complexes of modules `TauCeti.CochainComplex.moduleCatHomologyMap₂`.

**The unit.** The augmentation `TauCeti.morseAugmentation`, the sum of the dual cochains of the
critical points of index `0`, is a Morse cochain of degree `0`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainUnit`), and a cocycle since it vanishes
on boundaries. Its class is the **unit class**
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCohomologyUnit` in `H⁰(f, X; ZMod 2)`. For a
Morse–Smale triple whose root and second leaf follow the same pseudo-gradient `X₀`, the Y-slices
from `p` to `c` and `r` with `ind p = ind r` are empty unless `ind c = 0`, and the remaining ones
split `W^u_{X₀}(p) ∩ W^s_{X₀}(r)`, which is `{p}` when `p = r` and empty otherwise. So the unit
cocycle is a left unit for the cup product of cochains on the nose
(`IsMorseSmaleTriple.morseCochainCupProduct_morseCochainUnit_left`) and the unit class a left unit
on cohomology (`IsMorseSmaleTriple.morseCohomologyCupProduct_morseCohomologyUnit_left`), both in the
namespace `TauCeti.IsAdaptedPseudoGradient`, and symmetrically on the right when the root and the
first leaf agree.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainCupProduct`: the cup product of
  mod-two Morse cochains of degrees `i` and `j`, a cochain of degree `i + j`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct`: the mod-two
  Morse cup product on cohomology.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainUnit`,
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCohomologyUnit`: the unit cocycle and the unit
  class.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainCupProduct_hom_apply`: the cup product
  of cochains is the restriction of the cup product of their extensions by zero.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainCupProduct_hom_single`: its value at a
  critical point is a count of Y-flow lines.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainExtension_morseCochainCupProduct`: the
  extension by zero of the cup product of cochains is the cup product of their extensions.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCochainComplex_d_morseCochainCupProduct`:
  the Leibniz rule for the cup product of cochains.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_homologyπ`: the cup
  product of the classes of two cocycles is the class of their cup product.
* In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`,
  `morseCohomologyCupProduct_eq_zero_of_finrank_lt`: the cup product vanishes in degrees above the
  dimension.
* In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`,
  `morseCochainCupProduct_morseCochainUnit_left` and `_right`: the unit laws for the cup product of
  cochains, and `morseCohomologyCupProduct_morseCohomologyUnit_left` and `_right`: the unit laws on
  cohomology.

## References

* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Lecture Notes Ser. 18, Seoul Nat. Univ., 1993, 1–102 (the Morse cup
  product by counting Y-shaped flow lines).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (the cup product on Morse
  cohomology induced by the Y-shaped flow trees).
-/

public section

noncomputable section

universe u

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

/-! ### The cup product of Morse cochains -/

section Cochain

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)

/-- **The cup product of mod-two Morse cochains.** For cochains `a` of degree `i` of `f₁` and `b`
of degree `j` of `f₂`, with `i + j = n`, the cochain `a ∪ b` of degree `n` of `f₀` whose value at a
critical point `p` of index `n` counts modulo two the Y-flow lines from `p` to critical points `q`
of index `i` and `r` of index `j`, weighted by `a q * b r`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainCupProduct_hom_single`). It is the
mod-two Morse cup product `TauCeti.morseCupProduct` of the Y-slices of `(X₀, X₁, X₂)`, applied to
the extensions of `a` and `b` by zero to all Morse chains and restricted to the chains of index `n`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainCupProduct_hom_apply`). -/
def morseCochainCupProduct (i j n : ℕ) (_hn : i + j = n) :
    (h₁.morseCochainComplex hf₁).X i →ₗ[ZMod 2] (h₂.morseCochainComplex hf₂).X j →ₗ[ZMod 2]
      (h₀.morseCochainComplex hf₀).X n :=
  ((morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂)).compl₁₂ (h₁.morseCochainExtension hf₁ i)
    (h₂.morseCochainExtension hf₂ j)).compr₂ (h₀.morseCochainRestriction hf₀ n)

/-- The cup product of cochains is the restriction to the chains of index `n` of the cup product of
their extensions by zero to linear forms on all Morse chains. -/
theorem morseCochainCupProduct_apply {i j n : ℕ} (hn : i + j = n)
    (a : (h₁.morseCochainComplex hf₁).X i) (b : (h₂.morseCochainComplex hf₂).X j) :
    morseCochainCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ i j n hn a b =
      h₀.morseCochainRestriction hf₀ n
        (morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) (h₁.morseCochainExtension hf₁ i a)
          (h₂.morseCochainExtension hf₂ j b)) :=
  (rfl)

/-- **The cup product of cochains on a chain.** The value of `a ∪ b` on a chain `c` of index `n` is
the value on `c` of the cup product of the extensions of `a` and `b` by zero to linear forms on all
Morse chains. -/
theorem morseCochainCupProduct_hom_apply {i j n : ℕ} (hn : i + j = n)
    (a : (h₁.morseCochainComplex hf₁).X i) (b : (h₂.morseCochainComplex hf₂).X j)
    (c : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ ZMod 2) :
    ((morseCochainCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ i j n hn a b).hom c).down =
      morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂)
        (h₁.morseCochainExtension hf₁ i a) (h₂.morseCochainExtension hf₂ j b)
        (c.mapDomain Subtype.val) :=
  h₀.morseCochainRestriction_hom_apply hf₀ n _ c

/-- **The cup product of cochains at a critical point.** The value of `a ∪ b` at a critical point
`p` of `f₀` of index `n` is the sum, over the critical points `q` of `f₁` of index `i` and `r` of
`f₂` of index `j`, of the number of points of the Y-slice `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`
modulo two times `a q * b r`. -/
theorem morseCochainCupProduct_hom_single {i j n : ℕ} (hn : i + j = n)
    [Fintype {q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i}]
    [Fintype {r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j}]
    (a : (h₁.morseCochainComplex hf₁).X i) (b : (h₂.morseCochainComplex hf₂).X j)
    (p : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n}) :
    ((morseCochainCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ i j n hn a b).hom (Finsupp.single p 1)).down =
      ∑ q : {q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i},
        ∑ r : {r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j},
          ((hX₀.morseYSlice hX₁ hX₂ p q r).ncard : ZMod 2) *
            ((a.hom (Finsupp.single q 1)).down * (b.hom (Finsupp.single r 1)).down) := by
  classical
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  rw [morseCochainCupProduct_hom_apply, Finsupp.mapDomain_single, morseCupProduct_apply_single,
    Fintype.sum_prod_type]
  -- Only the critical points of index `i` and `j` contribute, where the extensions by zero of `a`
  -- and `b` are `a` and `b`.
  refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun x hx ↦ ?_)
    fun q ↦ Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun y hy ↦ ?_)
      fun r ↦ ?_).symm
  · have hi : manifoldMorseIndex 𝓘(ℝ, E) f₁ x ≠ i := fun hx' ↦ hx ⟨⟨x, hx'⟩, rfl⟩
    exact Finset.sum_eq_zero fun y _ ↦ by
      rw [h₁.morseCochainExtension_single_of_ne hf₁ i a hi, zero_mul, mul_zero]
  · have hj : manifoldMorseIndex 𝓘(ℝ, E) f₂ y ≠ j := fun hy' ↦ hy ⟨⟨y, hy'⟩, rfl⟩
    rw [h₂.morseCochainExtension_single_of_ne hf₂ j b hj, mul_zero, mul_zero]
  · have hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r := by
      rw [p.property, q.property, r.property, hn]
    rw [h₁.morseCochainExtension_single_of_eq hf₁ i a q.property,
      h₂.morseCochainExtension_single_of_eq hf₂ j b r.property, morseDiagonalCoeff_eq_ncard hind]

/-- **The extension of a cup product of cochains.** The extension by zero of the cup product
`a ∪ b` of cochains of degrees `i` and `j` is the cup product of the extensions of `a` and `b`: the
latter already vanishes at the critical points of index other than `i + j`, since the Morse diagonal
preserves the total index. -/
theorem morseCochainExtension_morseCochainCupProduct {i j n : ℕ} (hn : i + j = n)
    (a : (h₁.morseCochainComplex hf₁).X i) (b : (h₂.morseCochainComplex hf₂).X j) :
    h₀.morseCochainExtension hf₀ n (morseCochainCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ i j n hn a b) =
      morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) (h₁.morseCochainExtension hf₁ i a)
        (h₂.morseCochainExtension hf₂ j b) := by
  classical
  rw [morseCochainCupProduct_apply]
  refine h₀.morseCochainExtension_morseCochainRestriction hf₀ n fun p hp ↦ ?_
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  rw [morseCupProduct_apply_single]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  -- A pair `(q, r)` contributes only if `ind q = i` and `ind r = j`, and then the diagonal
  -- coefficient vanishes since `ind p ≠ i + j`.
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1 = i
  · by_cases hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ x.2 = j
    · rw [morseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by omega), zero_mul]
    · rw [h₂.morseCochainExtension_single_of_ne hf₂ j b hr, mul_zero, mul_zero]
  · rw [h₁.morseCochainExtension_single_of_ne hf₁ i a hq, zero_mul, mul_zero]

end Cochain

/-! ### The unit cocycle -/

section Unit

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)

/-- **The unit cocycle** of mod-two Morse cohomology: the augmentation `TauCeti.morseAugmentation`,
which adds up the coefficients of the critical points of index `0`, as a Morse cochain of degree
`0`. It takes the value `1` at each critical point of index `0`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainUnit_hom_single`), so it is the sum of
the dual cochains of the minima. -/
def morseCochainUnit : (h₀.morseCochainComplex hf₀).X 0 :=
  h₀.morseCochainRestriction hf₀ 0 (morseAugmentation f₀)

/-- The unit cocycle is the restriction of the augmentation to the chains of index `0`. -/
theorem morseCochainUnit_def :
    h₀.morseCochainUnit hf₀ = h₀.morseCochainRestriction hf₀ 0 (morseAugmentation f₀) :=
  (rfl)

/-- The unit cocycle takes the value `1` at every critical point of index `0`. -/
@[simp]
theorem morseCochainUnit_hom_single
    (p : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0}) :
    ((h₀.morseCochainUnit hf₀).hom (Finsupp.single p 1)).down = 1 := by
  rw [morseCochainUnit_def, morseCochainRestriction_hom_apply, Finsupp.mapDomain_single,
    morseAugmentation_single]
  simp [p.property]

/-- The extension by zero of the unit cocycle to all Morse chains is the augmentation. -/
@[simp]
theorem morseCochainExtension_morseCochainUnit :
    h₀.morseCochainExtension hf₀ 0 (h₀.morseCochainUnit hf₀) = morseAugmentation f₀ := by
  refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, morseAugmentation_single]
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f₀ q = 0
  · rw [morseCochainExtension_single_of_eq _ _ _ _ hq, morseCochainUnit_hom_single]
    simp [hq]
  · rw [morseCochainExtension_single_of_ne _ _ _ _ hq]
    simp [hq]

/-- **The unit cocycle is a cocycle**: its coboundary is the augmentation of the Morse boundary of
the chains of index `1`, which vanishes. -/
@[simp]
theorem morseCochainComplex_d_morseCochainUnit :
    ((h₀.morseCochainComplex hf₀).d 0 1).hom (h₀.morseCochainUnit hf₀) = 0 := by
  rw [morseCochainUnit_def, morseCochainComplex_d_morseCochainRestriction,
    h₀.morseAugmentation_comp_morseBoundary hf₀, map_zero]

/-- **The unit class** of mod-two Morse cohomology: the class in `H⁰(f₀, X₀; ZMod 2)` of the unit
cocycle `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainUnit`. -/
def morseCohomologyUnit : (h₀.morseCochainComplex hf₀).homology 0 :=
  ((h₀.morseCochainComplex hf₀).homologyπ 0).hom
    ((h₀.morseCochainComplex hf₀).moduleCatCyclesMk (h₀.morseCochainUnit hf₀) 1 (by simp)
      (h₀.morseCochainComplex_d_morseCochainUnit hf₀))

/-- The unit class is the class of the unit cocycle. -/
theorem morseCohomologyUnit_def :
    h₀.morseCohomologyUnit hf₀ = ((h₀.morseCochainComplex hf₀).homologyπ 0).hom
      ((h₀.morseCochainComplex hf₀).moduleCatCyclesMk (h₀.morseCochainUnit hf₀) 1 (by simp)
        (h₀.morseCochainComplex_d_morseCochainUnit hf₀)) :=
  (rfl)

end Unit

end IsMorseSmale

/-! ### The Leibniz rule and the cup product on cohomology -/

namespace IsMorseSmaleTriple

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)

include h in
/-- **The Leibniz rule for the cup product of mod-two Morse cochains.** For a Morse–Smale triple
`(X₀, X₁, X₂)` of Morse–Smale pseudo-gradients on a compact boundaryless manifold, and cochains `a`
of degree `i` and `b` of degree `j`, `δ(a ∪ b) = δa ∪ b + (-1) ^ i a ∪ δb`; the sign is `1` modulo
two, and is written to match the Leibniz rule of a product of cochains. -/
theorem morseCochainComplex_d_morseCochainCupProduct {i j n : ℕ} (hn : i + j = n)
    (a : (h₁.morseCochainComplex hf₁).X i) (b : (h₂.morseCochainComplex hf₂).X j) :
    ((h₀.morseCochainComplex hf₀).d n (n + 1)).hom
        (h₀.morseCochainCupProduct h₁ h₂ hf₀ hf₁ hf₂ i j n hn a b) =
      h₀.morseCochainCupProduct h₁ h₂ hf₀ hf₁ hf₂ (i + 1) j (n + 1)
          ((Nat.succ_add i j).trans (congrArg Nat.succ hn))
          (((h₁.morseCochainComplex hf₁).d i (i + 1)).hom a) b +
        (-1 : ℤ) ^ i • h₀.morseCochainCupProduct h₁ h₂ hf₀ hf₁ hf₂ i (j + 1) (n + 1)
          ((Nat.add_succ i j).trans (congrArg Nat.succ hn)) a
          (((h₂.morseCochainComplex hf₂).d j (j + 1)).hom b) := by
  rw [ZModModule.neg_one_pow_zsmul]
  simp only [IsMorseSmale.morseCochainCupProduct, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    IsMorseSmale.morseCochainExtension_d,
    IsMorseSmale.morseCochainComplex_d_morseCochainRestriction,
    h.morseCupProduct_comp_morseBoundary h₀ h₁ h₂ hf₀ hf₁ hf₂, map_add]

/-- **The mod-two Morse cup product on cohomology.** For a Morse–Smale triple `(X₀, X₁, X₂)` of
Morse–Smale pseudo-gradients adapted to Morse functions `f₀`, `f₁` and `f₂` on a compact
boundaryless manifold, and `i + j = n`, the `ZMod 2`-bilinear map
`H^i(f₁, X₁; ZMod 2) × H^j(f₂, X₂; ZMod 2) → H^n(f₀, X₀; ZMod 2)` sending the classes of two
cocycles to the class of their cup product, which counts Y-flow lines modulo two
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_homologyπ`). -/
def morseCohomologyCupProduct (i j n : ℕ) (hn : i + j = n) :
    (h₁.morseCochainComplex hf₁).homology i →ₗ[ZMod 2]
      (h₂.morseCochainComplex hf₂).homology j →ₗ[ZMod 2] (h₀.morseCochainComplex hf₀).homology n :=
  CochainComplex.moduleCatHomologyMap₂ (h₀.morseCochainCupProduct h₁ h₂ hf₀ hf₁ hf₂)
    (fun _ _ _ hn a b ↦ h.morseCochainComplex_d_morseCochainCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ hn a b)
    i j n hn

/-- The Morse cup product on cohomology is the product on cohomology induced by the cup product of
Morse cochains. -/
theorem morseCohomologyCupProduct_def (i j n : ℕ) (hn : i + j = n) :
    h.morseCohomologyCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ i j n hn =
      CochainComplex.moduleCatHomologyMap₂ (h₀.morseCochainCupProduct h₁ h₂ hf₀ hf₁ hf₂)
        (fun _ _ _ hn a b ↦
          h.morseCochainComplex_d_morseCochainCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ hn a b)
        i j n hn :=
  (rfl)

/-- **The cup product of classes.** The Morse cup product of the classes of two cocycles is the
class of their cup product. -/
@[simp]
theorem morseCohomologyCupProduct_homologyπ {i j n : ℕ} (hn : i + j = n)
    (a : (h₁.morseCochainComplex hf₁).cycles i) (b : (h₂.morseCochainComplex hf₂).cycles j) :
    h.morseCohomologyCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ i j n hn
        (((h₁.morseCochainComplex hf₁).homologyπ i).hom a)
        (((h₂.morseCochainComplex hf₂).homologyπ j).hom b) =
      ((h₀.morseCochainComplex hf₀).homologyπ n).hom
        (CochainComplex.moduleCatCyclesMap₂ (h₀.morseCochainCupProduct h₁ h₂ hf₀ hf₁ hf₂)
          (fun _ _ _ hn a b ↦
            h.morseCochainComplex_d_morseCochainCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ hn a b)
          i j n hn a b) :=
  CochainComplex.moduleCatHomologyMap₂_homologyπ _ _ i j n hn a b

/-- **The cup product vanishes above the dimension.** For `i + j = n` with `n` greater than the
dimension of `M`, the Morse cup product of classes of degrees `i` and `j` is zero, since the Morse
cohomology of degree `n` vanishes. -/
theorem morseCohomologyCupProduct_eq_zero_of_finrank_lt {i j n : ℕ} (hn : i + j = n)
    (hlt : Module.finrank ℝ E < n) (x : (h₁.morseCochainComplex hf₁).homology i)
    (y : (h₂.morseCochainComplex hf₂).homology j) :
    h.morseCohomologyCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ i j n hn x y = 0 :=
  have := ModuleCat.subsingleton_of_isZero
    (h₀.isZero_homology_morseCochainComplex_of_finrank_lt hf₀ hlt)
  Subsingleton.elim _ _

/-! ### The unit laws -/

section Unit

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)

/-- **The unit cocycle is a left unit for the cup product of mod-two Morse cochains.** For a
Morse–Smale triple `(X₀, X₁, X₀)` of Morse–Smale pseudo-gradients whose root and second leaf agree,
the cup product of the unit cocycle of `f₁` with a cochain `b` of `f₀` is `b`. -/
@[simp]
theorem morseCochainCupProduct_morseCochainUnit_left (h : IsMorseSmaleTriple hX₀ hX₁ hX₀) {j : ℕ}
    (b : (h₀.morseCochainComplex hf₀).X j) :
    h₀.morseCochainCupProduct h₁ h₀ hf₀ hf₁ hf₀ 0 j j (zero_add j) (h₁.morseCochainUnit hf₁) b =
      b := by
  simp only [IsMorseSmale.morseCochainCupProduct, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    IsMorseSmale.morseCochainExtension_morseCochainUnit]
  -- A Y-flow line from `p` to `c` and `r` with `ind p = ind r` has `ind c = 0`.
  rw [h₀.morseCupProduct_morseAugmentation_left hf₀ hf₁ fun p r hpr c hc ↦
      h.morseYSlice_eq_empty hf₀ (by omega),
    IsMorseSmale.morseCochainRestriction_morseCochainExtension]

/-- **The unit cocycle is a right unit for the cup product of mod-two Morse cochains.** For a
Morse–Smale triple `(X₀, X₀, X₂)` of Morse–Smale pseudo-gradients whose root and first leaf agree,
the cup product of a cochain `a` of `f₀` with the unit cocycle of `f₂` is `a`. -/
@[simp]
theorem morseCochainCupProduct_morseCochainUnit_right (h : IsMorseSmaleTriple hX₀ hX₀ hX₂)
    {i : ℕ} (a : (h₀.morseCochainComplex hf₀).X i) :
    h₀.morseCochainCupProduct h₀ h₂ hf₀ hf₀ hf₂ i 0 i (add_zero i) a (h₂.morseCochainUnit hf₂) =
      a := by
  simp only [IsMorseSmale.morseCochainCupProduct, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    IsMorseSmale.morseCochainExtension_morseCochainUnit]
  -- A Y-flow line from `p` to `q` and `c` with `ind p = ind q` has `ind c = 0`.
  rw [h₀.morseCupProduct_morseAugmentation_right hf₀ hf₂ fun p q hpq c hc ↦
      h.morseYSlice_eq_empty hf₀ (by omega),
    IsMorseSmale.morseCochainRestriction_morseCochainExtension]

/-- **The unit class is a left unit for the mod-two Morse cup product on cohomology.** For a
Morse–Smale triple `(X₀, X₁, X₀)` of Morse–Smale pseudo-gradients whose root and second leaf agree,
the cup product of the unit class of `f₁` with a class `β` of `f₀` is `β`. -/
@[simp]
theorem morseCohomologyCupProduct_morseCohomologyUnit_left (h : IsMorseSmaleTriple hX₀ hX₁ hX₀)
    {q : ℕ} (β : (h₀.morseCochainComplex hf₀).homology q) :
    h.morseCohomologyCupProduct h₀ h₁ h₀ hf₀ hf₁ hf₀ 0 q q (zero_add q)
      (h₁.morseCohomologyUnit hf₁) β = β := by
  rw [morseCohomologyCupProduct_def, IsMorseSmale.morseCohomologyUnit_def]
  exact CochainComplex.moduleCatHomologyMap₂_unit_left _ _ _
    (h₁.morseCochainComplex_d_morseCochainUnit hf₁)
    (h.morseCochainCupProduct_morseCochainUnit_left h₀ h₁ hf₀ hf₁) β

/-- **The unit class is a right unit for the mod-two Morse cup product on cohomology.** For a
Morse–Smale triple `(X₀, X₀, X₂)` of Morse–Smale pseudo-gradients whose root and first leaf agree,
the cup product of a class `α` of `f₀` with the unit class of `f₂` is `α`. -/
@[simp]
theorem morseCohomologyCupProduct_morseCohomologyUnit_right (h : IsMorseSmaleTriple hX₀ hX₀ hX₂)
    {p : ℕ} (α : (h₀.morseCochainComplex hf₀).homology p) :
    h.morseCohomologyCupProduct h₀ h₀ h₂ hf₀ hf₀ hf₂ p 0 p (add_zero p) α
      (h₂.morseCohomologyUnit hf₂) = α := by
  rw [morseCohomologyCupProduct_def, IsMorseSmale.morseCohomologyUnit_def]
  exact CochainComplex.moduleCatHomologyMap₂_unit_right _ _ _
    (h₂.morseCochainComplex_d_morseCochainUnit hf₂)
    (h.morseCochainCupProduct_morseCochainUnit_right h₀ h₂ hf₀ hf₂) α

end Unit

end IsMorseSmaleTriple

end IsAdaptedPseudoGradient

end TauCeti
