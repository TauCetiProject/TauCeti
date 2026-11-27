/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.CupProduct
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Transverse
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.DimensionZero
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Unit
import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ExtremeIndex

/-!
# The Morse cup product in dimension zero

Let `M` be a compact manifold modelled on a zero-dimensional space `E`, that is, a finite set of
isolated points. Every function on `M` is a Morse function whose critical points are all the points
of `M`, each of index `0` (`TauCeti.isMorse_of_subsingleton`,
`TauCeti.criticalPoints_eq_univ_of_subsingleton`). This file computes the Morse diagonal and the
Morse cup product of `M` on the actual finite point model, which is the degenerate case the general
construction has to get right.

**The point model.** Every vector field on `M` is a pseudo-gradient adapted to every function, and
its flow is the identity, so the stable and unstable manifolds of a point are the point itself
(`TauCeti.Geometry.Manifold.Morse.PseudoGradient.DimensionZero`). The tangent spaces are zero, so
every pseudo-gradient is Morse–Smale and every triple of pseudo-gradients is a Morse–Smale
triple. The Y-slice from `p` to `q` and `r` is
`{p} ∩ {q} ∩ {r}` (`TauCeti.IsAdaptedPseudoGradient.morseYSlice_of_subsingleton`): there is one
constant Y-flow line from `p` to `p` and `p`, and none between distinct points.

**The diagonal and the cup product.** Hence the Morse diagonal sends a point `p` to `p ⊗ p`. Modulo
two the coefficient of `q ⊗ r` at `p` is `1` when `q = r = p` and `0` otherwise
(`TauCeti.IsAdaptedPseudoGradient.morseDiagonalCoeff_morseYSlice_of_subsingleton`). With
integral coefficients it is the product of the augmentation signs `±1` of the three orientations
chosen at `p` (`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalCoeff_of_subsingleton`): in
dimension zero an orientation of the unstable manifold of `p` is just a sign. Dually, the cup
product of cochains, that is, of functions on the points with values in a commutative ring `R`, is
their pointwise product, up to those signs
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_apply_single_of_subsingleton`). Two
consequences make the componentwise structure explicit:

* the dual cochains of two distinct points have product zero (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`, `signedMorseCupProduct_lapply_lapply_of_subsingleton_of_ne`):
  for two isolated points, `(1, 0) ∪ (0, 1) = (0, 0)` in `R × R`, which summing the components
  before multiplying would miss;
* the augmentation, the sum of the dual cochains of all the points weighted by their augmentation
  signs, is a unit on each side when the root and the other leaf carry the same orientation data
  (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
  `signedMorseCupProduct_signedMorseAugmentation_left_of_subsingleton` and its right
  counterpart): for two isolated points with the orientations of the empty bases it is `(1, 1)`.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.isMorseSmale_of_subsingleton`,
  `TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTriple_of_subsingleton`: the transversality
  conditions hold.
* `TauCeti.IsAdaptedPseudoGradient.morseYSlice_of_subsingleton`: the Y-slices.
* `TauCeti.IsAdaptedPseudoGradient.morseDiagonalCoeff_morseYSlice_of_subsingleton`,
  `TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalCoeff_of_subsingleton`: the coefficients of
  the mod-two and of the integral Morse diagonal.
* `TauCeti.IsAdaptedPseudoGradient.morseCupProduct_morseYSlice_apply_single_of_subsingleton`: the
  mod-two cup product is the pointwise product.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_apply_single_of_subsingleton`: the cup
  product with coefficients in `R` is the pointwise product, up to the orientation signs.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_lapply_lapply_of_subsingleton_of_ne`: the
  dual cochains of distinct points have product zero.
* In the namespace `TauCeti.IsAdaptedPseudoGradient`,
  `signedMorseCupProduct_signedMorseAugmentation_left_of_subsingleton` and
  `signedMorseCupProduct_signedMorseAugmentation_right_of_subsingleton`: the augmentation is a
  two-sided unit.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (Y-flow lines and the Morse cup product).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

namespace IsAdaptedPseudoGradient

variable [CompactSpace M] [T2Space M] [Subsingleton E]
  {f f₀ f₁ f₂ : M → ℝ} {X X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-! ### Transversality -/

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- In dimension zero every subspace of a tangent space is the whole tangent space. -/
private theorem submodule_eq_top_of_subsingleton {y : M}
    (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) y)) : S = ⊤ :=
  have : Subsingleton (TangentSpace 𝓘(ℝ, E) y) := inferInstanceAs (Subsingleton E)
  Subsingleton.elim _ _

/-- **In dimension zero every pseudo-gradient is Morse–Smale**: the tangent spaces are zero, so
the transversality condition holds trivially. -/
theorem isMorseSmale_of_subsingleton (hX : IsAdaptedPseudoGradient f X) : hX.IsMorseSmale :=
  IsMorseSmale.of_forall fun _ _ y _ _ _ ↦ submodule_eq_top_of_subsingleton (y := y) _

/-- **In dimension zero every triple of pseudo-gradients is a Morse–Smale triple**: the tangent
spaces are zero, so the transversality conditions hold trivially. -/
theorem isMorseSmaleTriple_of_subsingleton (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hX₂ : IsAdaptedPseudoGradient f₂ X₂) :
    IsMorseSmaleTriple hX₀ hX₁ hX₂ :=
  isMorseSmaleTriple_iff.2 fun _ _ _ y _ ↦ ⟨submodule_eq_top_of_subsingleton (y := y) _,
    submodule_eq_top_of_subsingleton (y := y) _⟩

/-! ### The Y-slices and the mod-two cup product -/

section ModTwo

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂)

/-- **The Y-slices in dimension zero.** The only Y-flow line from `p` to `q` and `r` is the
constant one, when `p = q = r`. -/
@[simp]
theorem morseYSlice_of_subsingleton (p q r : M) :
    hX₀.morseYSlice hX₁ hX₂ p q r = {p} ∩ {q} ∩ {r} := by
  rw [morseYSlice_def, unstableSet_flow_of_subsingleton, stableSet_flow_of_subsingleton,
    stableSet_flow_of_subsingleton]

/-- The Y-slice from `p` to `q` and `r` is `{p}` when `q = r = p`. -/
theorem morseYSlice_of_subsingleton_of_eq {p q r : M} (hq : q = p) (hr : r = p) :
    hX₀.morseYSlice hX₁ hX₂ p q r = {p} := by
  rw [morseYSlice_of_subsingleton, hq, hr, inter_self, inter_self]

/-- The Y-slice from `p` to `q` and `r` is empty unless `q = r = p`. -/
theorem morseYSlice_of_subsingleton_of_not {p q r : M} (h : ¬(q = p ∧ r = p)) :
    hX₀.morseYSlice hX₁ hX₂ p q r = ∅ := by
  rw [morseYSlice_of_subsingleton]
  refine eq_empty_of_forall_notMem fun y hy ↦ h ?_
  simp only [mem_inter_iff, mem_singleton_iff] at hy
  exact ⟨hy.1.2.symm.trans hy.1.1, hy.2.symm.trans hy.1.1⟩

open Classical in
/-- **The mod-two Morse diagonal in dimension zero.** The coefficient of `q ⊗ r` at `p` is `1`
when `q = r = p` and `0` otherwise. -/
theorem morseDiagonalCoeff_morseYSlice_of_subsingleton (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂) :
    morseDiagonalCoeff f₀ f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) p q r =
      if (q : M) = p ∧ (r : M) = p then 1 else 0 := by
  rw [morseDiagonalCoeff_eq_ncard (by simp)]
  split_ifs with h
  · rw [morseYSlice_of_subsingleton_of_eq hX₀ hX₁ hX₂ h.1 h.2, ncard_singleton, Nat.cast_one]
  · rw [morseYSlice_of_subsingleton_of_not hX₀ hX₁ hX₂ h, ncard_empty, Nat.cast_zero]

/-- **The mod-two Morse cup product in dimension zero is the pointwise product.** For critical
points `p`, `q` and `r` of `f₀`, `f₁` and `f₂` at the same point of `M`, the value of `a ∪ b` at
`p` is the product of the values of `a` at `q` and of `b` at `r`. -/
theorem morseCupProduct_morseYSlice_apply_single_of_subsingleton (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
    {r : criticalPoints 𝓘(ℝ, E) f₂} (hq : (q : M) = p) (hr : (r : M) = p) :
    morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) a b (Finsupp.single p 1) =
      a (Finsupp.single q 1) * b (Finsupp.single r 1) := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  rw [morseCupProduct_apply_single, Finset.sum_eq_single (q, r)]
  · rw [morseDiagonalCoeff_morseYSlice_of_subsingleton, ite_eq_left ⟨hq, hr⟩, one_mul]
  · rintro ⟨q', r'⟩ - hne
    rw [morseDiagonalCoeff_morseYSlice_of_subsingleton, ite_eq_right, zero_mul]
    rintro ⟨hq', hr'⟩
    exact hne (Prod.ext (Subtype.ext (hq'.trans hq.symm)) (Subtype.ext (hr'.trans hr.symm)))
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

end ModTwo

/-! ### The integral cup product -/

section Integral

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ : MorseOrientation f₀ X₀}
  {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}

open Classical in
/-- **The integral Morse diagonal in dimension zero.** The coefficient of `q ⊗ r` at `p` is the
product of the augmentation signs of the orientations at `p`, `q` and `r` when `q = r = p`, and `0`
otherwise. -/
theorem signedMorseDiagonalCoeff_of_subsingleton (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂) :
    hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r =
      if (q : M) = p ∧ (r : M) = p then
        𝔬₀.augmentationSign p * 𝔬₁.augmentationSign q * 𝔬₂.augmentationSign r
      else 0 := by
  have hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r := by simp
  rw [signedMorseDiagonalCoeff_eq_signedMorseYCount hpqr, signedMorseYCount_def]
  split_ifs with h
  · rw [morseYSlice_of_subsingleton_of_eq hX₀ hX₁ hX₂ h.1 h.2, finsum_mem_singleton,
      morseYSign_of_morseIndex_eq_zero_left (by simp),
      pairSign_of_morseIndex_eq_zero (by simp), 𝔬₀.augmentationSign_of_morseIndex_eq_zero (by simp),
      𝔬₁.augmentationSign_of_morseIndex_eq_zero (by simp),
      𝔬₂.augmentationSign_of_morseIndex_eq_zero (by simp)]
    ring
  · rw [morseYSlice_of_subsingleton_of_not hX₀ hX₁ hX₂ h, finsum_mem_empty]

variable (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  {R : Type*} [CommRing R]

/-- **The Morse cup product in dimension zero is the pointwise product, up to signs.** For
critical points `p`, `q` and `r` of `f₀`, `f₁` and `f₂` at the same point of `M`, the value of
`a ∪ b` at `p` is the product of the values of `a` at `q` and of `b` at `r`, times the augmentation
signs of the three orientations there. -/
theorem signedMorseCupProduct_apply_single_of_subsingleton
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R)
    {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
    {r : criticalPoints 𝓘(ℝ, E) f₂} (hq : (q : M) = p) (hr : (r : M) = p) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b (Finsupp.single p 1) =
      (𝔬₀.augmentationSign p * 𝔬₁.augmentationSign q * 𝔬₂.augmentationSign r : ℤ) *
        (a (Finsupp.single q 1) * b (Finsupp.single r 1)) := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  rw [signedMorseCupProduct_apply_single, Finset.sum_eq_single (q, r)]
  · rw [signedMorseDiagonalCoeff_of_subsingleton, ite_eq_left ⟨hq, hr⟩]
  · rintro ⟨q', r'⟩ - hne
    rw [signedMorseDiagonalCoeff_of_subsingleton, ite_eq_right, Int.cast_zero, zero_mul]
    rintro ⟨hq', hr'⟩
    exact hne (Prod.ext (Subtype.ext (hq'.trans hq.symm)) (Subtype.ext (hr'.trans hr.symm)))
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- **The dual cochains of two distinct points have product zero.** In dimension zero, if `q` and
`r` are distinct points, the cup product of the dual cochain of `q`, which is `1` at `q` and `0`
elsewhere, with that of `r` vanishes. -/
theorem signedMorseCupProduct_lapply_lapply_of_subsingleton_of_ne {q : criticalPoints 𝓘(ℝ, E) f₁}
    {r : criticalPoints 𝓘(ℝ, E) f₂} (hqr : (q : M) ≠ r) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R (Finsupp.lapply q) (Finsupp.lapply r) =
      0 := by
  refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  have hp₁ : (p : M) ∈ criticalPoints 𝓘(ℝ, E) f₁ := by simp
  have hp₂ : (p : M) ∈ criticalPoints 𝓘(ℝ, E) f₂ := by simp
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [signedMorseCupProduct_apply_single_of_subsingleton hf₁ hf₂ _ _ (p := p) (q := ⟨p, hp₁⟩)
    (r := ⟨p, hp₂⟩) rfl rfl]
  -- The point `p` is not both `q` and `r`, so one of the two factors vanishes.
  by_cases hq : (p : M) = q
  · have hr : (p : M) ≠ r := hq ▸ hqr
    simp [Subtype.ext_iff, hr]
  · simp [Subtype.ext_iff, hq]

end Integral

/-! ### The unit -/

section Unit

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁}
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {R : Type*} [CommRing R]

/-- **The augmentation is a left unit for the cup product in dimension zero**, whatever the
orientations, when the root and the second leaf carry the same pseudo-gradient and orientation
data. -/
theorem signedMorseCupProduct_signedMorseAugmentation_left_of_subsingleton
    (b : (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] R) :
    hX₀.signedMorseCupProduct hX₁ hX₀ 𝔬₀ 𝔬₁ 𝔬₀ hf₁ hf₀ R (𝔬₁.signedMorseAugmentation R) b = b := by
  refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  have hp₁ : (p : M) ∈ criticalPoints 𝓘(ℝ, E) f₁ := by simp
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [signedMorseCupProduct_apply_single_of_subsingleton hf₁ hf₀ _ _ (p := p) (q := ⟨p, hp₁⟩)
    (r := p) rfl rfl, MorseOrientation.signedMorseAugmentation_single]
  push_cast
  linear_combination ((𝔬₁.augmentationSign ⟨p, hp₁⟩ : R) * 𝔬₁.augmentationSign ⟨p, hp₁⟩ *
      b (Finsupp.single p 1)) * 𝔬₀.augmentationSign_mul_self (R := R) (q := p) (by simp) +
    b (Finsupp.single p 1) * 𝔬₁.augmentationSign_mul_self (R := R) (q := ⟨p, hp₁⟩) (by simp)

/-- **The augmentation is a right unit for the cup product in dimension zero**, whatever the
orientations, when the root and the first leaf carry the same pseudo-gradient and orientation
data. -/
theorem signedMorseCupProduct_signedMorseAugmentation_right_of_subsingleton
    (a : (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] R) :
    hX₀.signedMorseCupProduct hX₀ hX₁ 𝔬₀ 𝔬₀ 𝔬₁ hf₀ hf₁ R a (𝔬₁.signedMorseAugmentation R) = a := by
  refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  have hp₁ : (p : M) ∈ criticalPoints 𝓘(ℝ, E) f₁ := by simp
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [signedMorseCupProduct_apply_single_of_subsingleton hf₀ hf₁ _ _ (p := p) (q := p)
    (r := ⟨p, hp₁⟩) rfl rfl, MorseOrientation.signedMorseAugmentation_single]
  push_cast
  linear_combination ((𝔬₁.augmentationSign ⟨p, hp₁⟩ : R) * 𝔬₁.augmentationSign ⟨p, hp₁⟩ *
      a (Finsupp.single p 1)) * 𝔬₀.augmentationSign_mul_self (R := R) (q := p) (by simp) +
    a (Finsupp.single p 1) * 𝔬₁.augmentationSign_mul_self (R := R) (q := ⟨p, hp₁⟩) (by simp)

end Unit

end IsAdaptedPseudoGradient

end TauCeti
