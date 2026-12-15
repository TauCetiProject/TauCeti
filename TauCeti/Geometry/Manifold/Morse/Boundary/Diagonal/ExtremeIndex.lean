/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Unit
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ExtremeIndex

/-!
# The integral Morse diagonal at critical points of extreme index

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M` of dimension `n`,
with pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them and orientation data `𝔬₀`, `𝔬₁` and `𝔬₂`
(`TauCeti.MorseOrientation`). The coefficient `Δ(p, q, r)` of the integral Morse diagonal
(`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalCoeff`) counts with signs the points of the
Y-slice `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`. When the root has index `0`, or one leaf has
top index and the other index `0`, the Y-slice has at most one point, and its sign depends only on
the orientation data, through the augmentation signs (`TauCeti.MorseOrientation.augmentationSign`)
and the fundamental signs (`TauCeti.IsAdaptedPseudoGradient.fundamentalSign`) of the integral Morse
complex. This is the counterpart for the diagonal of
`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ExtremeIndex`.

* **Root of index `0`.** The unstable manifold of `p` is the point `p`, so `Δ(p, q, r)` is the
  product `η₀(p) η₁(q) η₂(r)` of the augmentation signs when `p` flows to `q` along `X₁` and to `r`
  along `X₂`, and `0` otherwise (`signedMorseDiagonalCoeff_of_morseIndex_eq_zero`).
* **A leaf of index `0` and the other of index `n`.** If `ind q = 0` and `ind r = n`, the stable
  manifold of `r` is the point `r`, so `Δ(p, q, r)` is `η₁(q) F₀(p) F₂(r)` when `r` lies on
  `W^u_{X₀}(p) ∩ W^s_{X₁}(q)`, and `0` otherwise, for the fundamental signs `F₀` and `F₂` of any
  orientation `oM` of `M` (`signedMorseDiagonalCoeff_of_morseIndex_eq_finrank_right`); symmetrically
  when `ind q = n` and `ind r = 0` (`signedMorseDiagonalCoeff_of_morseIndex_eq_finrank_left`).

On a manifold of dimension `1` every critical point has index `0` or `1`, and these formulas
determine every coefficient `Δ(p, q, r)` with `ind p = ind q + ind r`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseDiagonalCoeff_of_morseIndex_eq_zero`: the coefficients at a root of index `0`.
* `signedMorseDiagonalCoeff_of_morseIndex_eq_finrank_right`: the coefficients at a first leaf of
  index `0` and a second leaf of top index.
* `signedMorseDiagonalCoeff_of_morseIndex_eq_finrank_left`: the coefficients at a first leaf of top
  index and a second leaf of index `0`.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 and Appendix A (the orientations of the spaces of Y-flow lines).
-/

public section

open Function Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} (𝔬₀ : MorseOrientation f₀ X₀)
  (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)

open scoped Classical in
/-- **The integral Morse diagonal at a root of index `0`.** The unstable manifold of a critical
point `p` of index `0` is the point `p` itself, so the Y-slice from `p` to `q` and `r` is `{p}` when
`p` flows to `q` along `X₁` and to `r` along `X₂`, and empty otherwise. Its point counts with the
product of the augmentation signs of `p`, `q` and `r`. Both sides vanish unless `q` and `r` have
index `0`. -/
theorem signedMorseDiagonalCoeff_of_morseIndex_eq_zero (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
    {r : criticalPoints 𝓘(ℝ, E) f₂} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) :
    hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r =
      if (p : M) ∈ hX₁.flow.stableSet q ∧ (p : M) ∈ hX₂.flow.stableSet r then
        𝔬₀.augmentationSign p * 𝔬₁.augmentationSign q * 𝔬₂.augmentationSign r
      else 0 := by
  by_cases hqr : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = 0 ∧ manifoldMorseIndex 𝓘(ℝ, E) f₂ r = 0
  swap
  · -- A leaf of positive index: both sides vanish.
    rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by omega)]
    rcases not_and_or.1 hqr with hq | hr
    · rw [𝔬₁.augmentationSign_of_morseIndex_ne_zero hq, mul_zero, zero_mul, ite_self]
    · rw [𝔬₂.augmentationSign_of_morseIndex_ne_zero hr, mul_zero, ite_self]
  obtain ⟨hq, hr⟩ := hqr
  have hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r := by omega
  rw [signedMorseDiagonalCoeff_eq_signedMorseYCount hpqr, signedMorseYCount_def, morseYSlice_def,
    hX₀.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf₀
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property) hp, inter_assoc]
  split_ifs with h
  · rw [singleton_inter_of_mem h, finsum_mem_singleton, morseYSign_of_morseIndex_eq_zero_left hq,
      pairSign_of_morseIndex_eq_zero hp, 𝔬₀.augmentationSign_of_morseIndex_eq_zero hp,
      𝔬₁.augmentationSign_of_morseIndex_eq_zero hq, 𝔬₂.augmentationSign_of_morseIndex_eq_zero hr]
    ring
  · rw [singleton_inter_eq_empty.2 h, finsum_mem_empty]

open scoped Classical in
/-- **The integral Morse diagonal at a second leaf of top index.** Let the first leaf `q` have
index `0` and the second leaf `r` index `n = dim M`. The stable manifold of `r` is the point `r`
itself, so the Y-slice from `p` to `q` and `r` is `{r}` when `r` lies on
`W^u_{X₀}(p) ∩ W^s_{X₁}(q)`, and empty otherwise. Its point counts with the augmentation sign of `q`
times the fundamental signs of `p` and `r` for any orientation `oM` of `M`. Both sides vanish unless
`p` has index `n`. -/
theorem signedMorseDiagonalCoeff_of_morseIndex_eq_finrank_right (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E))) {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    (hq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = 0)
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ r = finrank ℝ E) :
    hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r =
      if (r : M) ∈ hX₀.flow.unstableSet p ∧ (r : M) ∈ hX₁.flow.stableSet q then
        𝔬₁.augmentationSign q * hX₀.fundamentalSign 𝔬₀ oM p * hX₂.fundamentalSign 𝔬₂ oM r
      else 0 := by
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E
  swap
  · rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by omega),
      fundamentalSign_of_morseIndex_ne hp, mul_zero, zero_mul, ite_self]
  have hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r := by omega
  rw [signedMorseDiagonalCoeff_eq_signedMorseYCount hpqr, signedMorseYCount_def, morseYSlice_def,
    hX₂.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hr]
  split_ifs with h
  · rw [inter_singleton_of_mem h, finsum_mem_singleton, morseYSign_of_morseIndex_eq_zero_left hq,
      pairSign_of_morseIndex_eq_finrank 𝔬₀ 𝔬₂ hf₀ oM hp hr h.1,
      𝔬₁.augmentationSign_of_morseIndex_eq_zero hq, mul_assoc]
  · rw [inter_singleton_eq_empty.2 h, finsum_mem_empty]

open scoped Classical in
/-- **The integral Morse diagonal at a first leaf of top index.** Let the first leaf `q` have index
`n = dim M` and the second leaf `r` index `0`. The stable manifold of `q` is the point `q` itself,
so the Y-slice from `p` to `q` and `r` is `{q}` when `q` lies on `W^u_{X₀}(p) ∩ W^s_{X₂}(r)`, and
empty otherwise. Its point counts with the augmentation sign of `r` times the fundamental signs of
`p` and `q` for any orientation `oM` of `M`. Both sides vanish unless `p` has index `n`. -/
theorem signedMorseDiagonalCoeff_of_morseIndex_eq_finrank_left (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E))) {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    (hq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = finrank ℝ E)
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ r = 0) :
    hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r =
      if (q : M) ∈ hX₀.flow.unstableSet p ∧ (q : M) ∈ hX₂.flow.stableSet r then
        𝔬₂.augmentationSign r * hX₀.fundamentalSign 𝔬₀ oM p * hX₁.fundamentalSign 𝔬₁ oM q
      else 0 := by
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E
  swap
  · rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by omega),
      fundamentalSign_of_morseIndex_ne hp, mul_zero, zero_mul, ite_self]
  have hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r := by omega
  rw [signedMorseDiagonalCoeff_eq_signedMorseYCount hpqr, signedMorseYCount_def, morseYSlice_def,
    hX₁.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property) hq, inter_right_comm]
  split_ifs with h
  · rw [inter_singleton_of_mem h, finsum_mem_singleton, morseYSign_of_morseIndex_eq_zero_right hr,
      pairSign_of_morseIndex_eq_finrank 𝔬₀ 𝔬₁ hf₀ oM hp hq h.1,
      𝔬₂.augmentationSign_of_morseIndex_eq_zero hr, mul_assoc]
  · rw [inter_singleton_eq_empty.2 h, finsum_mem_empty]

end IsAdaptedPseudoGradient

end TauCeti
