/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.ExtremeIndex
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.SignedBroken

/-!
# The Leibniz rule for the integral Morse diagonal of the circle

On the circle `S¹ = ℝ ⧸ 2πℤ`, let `f = δ cos (2 (θ - r))` and `f' = δ' cos (2 (θ - r'))` with
`δ, δ' > 0` and `r' = r + π / 4` (`TauCeti.circleCosTwo`), so that the critical points of `f'` lie
halfway between those of `f`. Let `X` and `X'` be arbitrary pseudo-gradients adapted to `f` and
`f'`, with arbitrary orientation data `𝔬` and `𝔬'`. This file proves that the integral Morse
diagonal `Δ` (`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap`) of the triple
`(f, X; f, X; f', X')`, whose root and first leaf agree, is a chain map for the Koszul differential:

`Δ ∘ ∂ = (∂ ⊗ 1 + ε ⊗ ∂') ∘ Δ`

with coefficients in every commutative ring
(`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_circleCosTwo`),
and so is the diagonal of `(f, X; f', X'; f, X)`, whose root and second leaf agree, by the exchange
of the leaves
(`signedMorseDiagonalMap_comp_signedMorseBoundary_circleCosTwo_swap` in the namespace
`TauCeti.IsAdaptedPseudoGradient`).
By `TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_eq_iff`, the
integral Morse cup products of these triples satisfy the graded Leibniz rule, and they are the
factors from which `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus` builds the cup product
of the two-torus.

**The computation.** Write `p_j = r + j π` and `q_i = r + π / 2 + i π` for the maxima and minima of
`f`, and `p'_k`, `q'_l` for those of `f'`. By the index count
(`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalDefect_eq_zero_of_morseIndex_ne`), the defect
of the chain-map identity can be nonzero only at a maximum `p_j` of the root and minima `q_i` and
`q'_l` of the leaves. Every coefficient involved has an end of extreme index, so it is given by
augmentation and fundamental signs
(`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.ExtremeIndex`) and by the arcs of stable and
unstable manifolds of `f` and `f'`
(`TauCeti.IsAdaptedPseudoGradient.coe_mem_stableSet_circleCosTwo_of_mem_Ioo`):

* `Δ (∂ p_j)` only sees the minimum `q_i` of the root, which flows along `X'` to `q'_i`;
* `(∂ ⊗ 1) (Δ p_j)` only sees the Y-flow line with vertex `p_j`, which flows along `X'` to
  `q'_{j + 1}`;
* `(ε ⊗ ∂') (Δ p_j)` only sees the Y-flow line with vertex `p'_j`, which lies on the trajectory of
  `X` from `p_j` to `q_j`.

The boundary coefficients of `f` and `f'` (`signedMorseBoundaryCoeff_circleCosTwo`) then make the
three contributions cancel.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseDiagonalDefect_circleCosTwo`: the defects of the chain-map identity vanish.
* `signedMorseDiagonalMap_comp_signedMorseBoundary_circleCosTwo`: the Leibniz rule for
  `(f, X; f, X; f', X')`.
* `signedMorseDiagonalMap_comp_signedMorseBoundary_circleCosTwo_swap`: the Leibniz rule for
  `(f, X; f', X'; f, X)`.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (the Morse cup product from Y-flow lines and its Leibniz rule).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations and the Morse complex over `ℤ`).
-/

public section

open Function Module Set
open scoped Manifold ContDiff Real

namespace TauCeti

local instance morseDiagonalCircleTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {δ δ' r r' : ℝ} {X X' : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}

/-! ### Arcs of stable and unstable manifolds -/

namespace IsAdaptedPseudoGradient

variable (hδ : 0 < δ) (hδ' : 0 < δ') (hr : r' = r + π / 4)
  (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
  (hX' : IsAdaptedPseudoGradient (circleCosTwo δ' r') X')

include hδ' hr in
/-- The minimum `q_i = r + π / 2 + i π` of `f` flows along `X'` to the minimum
`q'_i = r' + π / 2 + i π` of `f'`, and to no other. -/
private theorem circleCosTwoMin_mem_stableSet_circleCosTwoMin_iff (i l : Fin 2) :
    circleCosTwoMin r i ∈ hX'.flow.stableSet (circleCosTwoMin r' l) ↔ l = i := by
  have hπ := Real.pi_pos
  have hS : (univ : Set (Fin 2)).PairwiseDisjoint fun l ↦
      hX'.flow.stableSet (circleCosTwoMin r' l) :=
    fun _ _ _ _ h ↦ Flow.disjoint_stableSet (by rwa [Ne, circleCosTwoMin_inj])
  have h := coe_mem_stableSet_circleCosTwo_of_mem_Ioo hδ' hX' (n := ((i : ℕ) : ℤ))
    (y := r + π / 2 + i * π) ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [show r' + (((i : ℕ) : ℤ) : ℝ) * π + π / 2 = r' + π / 2 + i * π by push_cast; ring,
    ← circleCosTwoMin_def, ← circleCosTwoMin_def] at h
  exact ⟨fun h' ↦ hS.elim_set (mem_univ l) (mem_univ i) _ h' h, fun h' ↦ h' ▸ h⟩

include hδ' hr in
/-- The maximum `p_j = r + j π` of `f` flows along `X'` to the minimum `q'_{j + 1}` of `f'`, and to
no other: it lies on the arc `(r' + (j - 1) π, r' + j π)`. -/
private theorem circleCosTwoMax_mem_stableSet_circleCosTwoMin_iff (j l : Fin 2) :
    circleCosTwoMax r j ∈ hX'.flow.stableSet (circleCosTwoMin r' l) ↔ l = j + 1 := by
  have hπ := Real.pi_pos
  have hS : (univ : Set (Fin 2)).PairwiseDisjoint fun l ↦
      hX'.flow.stableSet (circleCosTwoMin r' l) :=
    fun _ _ _ _ h ↦ Flow.disjoint_stableSet (by rwa [Ne, circleCosTwoMin_inj])
  have h := coe_mem_stableSet_circleCosTwo_of_mem_Ioo hδ' hX' (n := ((j : ℕ) : ℤ) - 1)
    (y := r + j * π) ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [← circleCosTwoMax_def] at h
  -- The minimum `r' + (j - 1) π + π / 2` is `q'_{j + 1}`.
  have hq : ((r' + (((j : ℕ) : ℤ) - 1 : ℤ) * π + π / 2 : ℝ) : AddCircle (2 * π)) =
      circleCosTwoMin r' (j + 1) := by
    rw [circleCosTwoMin_def]
    fin_cases j
    · conv_lhs => rw [← AddCircle.coe_add_period]
      congr 1
      push_cast [Fin.val_zero, Fin.val_one]
      ring
    · congr 1
      push_cast [Fin.val_zero, Fin.val_one]
      ring
  rw [hq] at h
  exact ⟨fun h' ↦ hS.elim_set (mem_univ l) (mem_univ (j + 1)) _ h' h, fun h' ↦ h' ▸ h⟩

include hδ hr in
/-- The maximum `p'_k = r' + k π` of `f'` comes along `X` from the maximum `p_k` of `f`, and from no
other. -/
private theorem rotatedMax_mem_unstableSet_circleCosTwoMax_iff (k j : Fin 2) :
    circleCosTwoMax r' k ∈ hX.flow.unstableSet (circleCosTwoMax r j) ↔ j = k := by
  have hπ := Real.pi_pos
  have hS : (univ : Set (Fin 2)).PairwiseDisjoint fun j ↦
      hX.flow.unstableSet (circleCosTwoMax r j) :=
    fun _ _ _ _ h ↦ Flow.disjoint_unstableSet (by rwa [Ne, circleCosTwoMax_inj])
  have h := coe_mem_unstableSet_circleCosTwo_of_mem_Ioo hδ hX (n := ((k : ℕ) : ℤ))
    (y := r' + k * π) ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [show r + (((k : ℕ) : ℤ) : ℝ) * π = r + k * π by push_cast; ring,
    ← circleCosTwoMax_def, ← circleCosTwoMax_def] at h
  exact ⟨fun h' ↦ hS.elim_set (mem_univ j) (mem_univ k) _ h' h, fun h' ↦ h' ▸ h⟩

include hδ hr in
/-- The maximum `p'_k = r' + k π` of `f'` flows along `X` to the minimum `q_k` of `f`, and to no
other. -/
private theorem rotatedMax_mem_stableSet_circleCosTwoMin_iff (k i : Fin 2) :
    circleCosTwoMax r' k ∈ hX.flow.stableSet (circleCosTwoMin r i) ↔ i = k := by
  have hπ := Real.pi_pos
  have hS : (univ : Set (Fin 2)).PairwiseDisjoint fun i ↦
      hX.flow.stableSet (circleCosTwoMin r i) :=
    fun _ _ _ _ h ↦ Flow.disjoint_stableSet (by rwa [Ne, circleCosTwoMin_inj])
  have h := coe_mem_stableSet_circleCosTwo_of_mem_Ioo hδ hX (n := ((k : ℕ) : ℤ))
    (y := r' + k * π) ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [show r + (((k : ℕ) : ℤ) : ℝ) * π + π / 2 = r + π / 2 + k * π by push_cast; ring,
    ← circleCosTwoMin_def, ← circleCosTwoMax_def] at h
  exact ⟨fun h' ↦ hS.elim_set (mem_univ i) (mem_univ k) _ h' h, fun h' ↦ h' ▸ h⟩

/-! ### The three terms of the defect -/

variable (𝔬 : MorseOrientation (circleCosTwo δ r) X) (𝔬' : MorseOrientation (circleCosTwo δ' r') X')

include hδ hδ' hr in
/-- **`Δ (∂ p_j)` at `q_i ⊗ q'_l`.** Of the critical points in the boundary of the maximum `p_j`,
only the minimum `q_i` reaches `q_i` along the first leaf, and it reaches `q'_l` along the second
leaf exactly when `l = i`. -/
private theorem finsum_signedMorseBoundaryCoeff_mul_signedMorseDiagonalCoeff_circleCosTwo
    (j i l : Fin 2) :
    ∑ᶠ p', hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) p' *
        hX.signedMorseDiagonalCoeff hX hX' 𝔬 𝔬 𝔬' p' (circleCosTwoMinCrit δ r i)
          (circleCosTwoMinCrit δ' r' l) =
      if l = i then
        hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) *
          𝔬'.augmentationSign (circleCosTwoMinCrit δ' r' l)
      else 0 := by
  have hf := isMorse_circleCosTwo hδ.ne' r
  have hmin := manifoldMorseIndex_circleCosTwoMinCrit hδ r i
  rw [finsum_eq_single _ (circleCosTwoMinCrit δ r i) fun p' hp' ↦ ?_]
  · have hsq := 𝔬.augmentationSign_mul_self (R := ℤ) hmin
    rw [Int.cast_id] at hsq
    rw [signedMorseDiagonalCoeff_of_morseIndex_eq_zero 𝔬 𝔬 𝔬' hf hmin]
    simp only [coe_circleCosTwoMinCrit,
      hX.mem_stableSet_self (circleCosTwoMin_mem_criticalPoints δ r i), true_and,
      circleCosTwoMin_mem_stableSet_circleCosTwoMin_iff hδ' hr hX' i l]
    split_ifs
    · rw [hsq, one_mul]
    · rw [mul_zero]
  · by_cases hp0 : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p' = 0
    · -- A critical point of index `0` other than `q_i` does not flow to `q_i`.
      rw [signedMorseDiagonalCoeff_of_morseIndex_eq_zero 𝔬 𝔬 𝔬' hf hp0,
        ite_eq_right fun h ↦ hp' (Subtype.ext (hX.eq_of_mem_stableSet_of_mfderiv_eq_zero
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 p'.property) h.1)), mul_zero]
    · rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by
        rw [hmin, manifoldMorseIndex_circleCosTwoMinCrit hδ']; omega), mul_zero]

include hδ hδ' hr in
/-- **`(∂ ⊗ 1) (Δ p_j)` at `q_i ⊗ q'_l`.** The only Y-flow line from `p_j` whose first leaf ends at
a maximum is the one with vertex `p_j`, and its second leaf ends at `q'_l` exactly when
`l = j + 1`. -/
private theorem finsum_signedMorseDiagonalCoeff_mul_signedMorseBoundaryCoeff_circleCosTwo_left
    (j i l : Fin 2) :
    ∑ᶠ q', hX.signedMorseDiagonalCoeff hX hX' 𝔬 𝔬 𝔬' (circleCosTwoMaxCrit δ r j) q'
          (circleCosTwoMinCrit δ' r' l) *
        hX.signedMorseBoundaryCoeff 𝔬 q' (circleCosTwoMinCrit δ r i) =
      if l = j + 1 then
        𝔬'.augmentationSign (circleCosTwoMinCrit δ' r' l) *
          hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i)
      else 0 := by
  set oS := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  have hf := isMorse_circleCosTwo hδ.ne' r
  have hmax : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMaxCrit δ r j) =
      finrank ℝ ℝ := (manifoldMorseIndex_circleCosTwoMaxCrit hδ r j).trans (finrank_self ℝ).symm
  have hmin' := manifoldMorseIndex_circleCosTwoMinCrit hδ' r' l
  rw [finsum_eq_single _ (circleCosTwoMaxCrit δ r j) fun q' hq' ↦ ?_]
  · have hsq := fundamentalSign_mul_self (R := ℤ) (hX := hX) (𝔬 := 𝔬) (oM := oS) hmax
    rw [Int.cast_id] at hsq
    rw [signedMorseDiagonalCoeff_of_morseIndex_eq_finrank_left 𝔬 𝔬 𝔬' hf oS hmax hmin']
    simp only [coe_circleCosTwoMaxCrit, coe_circleCosTwoMinCrit,
      hX.mem_unstableSet_self (circleCosTwoMax_mem_criticalPoints δ r j), true_and,
      circleCosTwoMax_mem_stableSet_circleCosTwoMin_iff hδ' hr hX' j l]
    split_ifs
    · linear_combination 𝔬'.augmentationSign (circleCosTwoMinCrit δ' r' l) *
        hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) * hsq
    · rw [zero_mul]
  · by_cases hq1 : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q' = finrank ℝ ℝ
    · -- A critical point of top index other than `p_j` does not come from `p_j`.
      rw [signedMorseDiagonalCoeff_of_morseIndex_eq_finrank_left 𝔬 𝔬 𝔬' hf oS hq1 hmin',
        ite_eq_right fun h ↦ hq' (Subtype.ext (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 q'.property) h.1)), zero_mul]
    · rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by omega), zero_mul]

include hδ hδ' hr in
/-- **`(ε ⊗ ∂') (Δ p_j)` at `q_i ⊗ q'_l`.** The only Y-flow line from `p_j` to `q_i` whose second
leaf ends at a maximum of `f'` is the one with vertex `p'_j`, which lies on the trajectory from
`p_j` to `q_i` exactly when `i = j`. -/
private theorem finsum_signedMorseDiagonalCoeff_mul_signedMorseBoundaryCoeff_circleCosTwo_right
    (j i l : Fin 2) :
    ∑ᶠ r'', hX.signedMorseDiagonalCoeff hX hX' 𝔬 𝔬 𝔬' (circleCosTwoMaxCrit δ r j)
          (circleCosTwoMinCrit δ r i) r'' *
        hX'.signedMorseBoundaryCoeff 𝔬' r'' (circleCosTwoMinCrit δ' r' l) =
      if i = j then
        𝔬.augmentationSign (circleCosTwoMinCrit δ r i) *
            hX.fundamentalSign 𝔬 ((AddCircle.orientation (2 * π)).reindex
              (finCongr (finrank_self ℝ).symm)) (circleCosTwoMaxCrit δ r j) *
          hX'.fundamentalSign 𝔬' ((AddCircle.orientation (2 * π)).reindex
              (finCongr (finrank_self ℝ).symm)) (circleCosTwoMaxCrit δ' r' j) *
          hX'.signedMorseBoundaryCoeff 𝔬' (circleCosTwoMaxCrit δ' r' j)
            (circleCosTwoMinCrit δ' r' l)
      else 0 := by
  set oS := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  have hf := isMorse_circleCosTwo hδ.ne' r
  have hmin := manifoldMorseIndex_circleCosTwoMinCrit hδ r i
  have hmax' : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') (circleCosTwoMaxCrit δ' r' j) =
      finrank ℝ ℝ := (manifoldMorseIndex_circleCosTwoMaxCrit hδ' r' j).trans (finrank_self ℝ).symm
  rw [finsum_eq_single _ (circleCosTwoMaxCrit δ' r' j) fun r'' hr'' ↦ ?_]
  · rw [signedMorseDiagonalCoeff_of_morseIndex_eq_finrank_right 𝔬 𝔬 𝔬' hf oS hmin hmax']
    simp only [coe_circleCosTwoMaxCrit, coe_circleCosTwoMinCrit,
      rotatedMax_mem_unstableSet_circleCosTwoMax_iff hδ hr hX j j, true_and,
      rotatedMax_mem_stableSet_circleCosTwoMin_iff hδ hr hX j i]
    split_ifs
    · rfl
    · rw [zero_mul]
  · by_cases hr1 : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') r'' = finrank ℝ ℝ
    · -- The maximum `p'_k` comes from `p_j` only when `k = j`.
      obtain ⟨k, hk⟩ := exists_eq_circleCosTwoMax_of_manifoldMorseIndex_eq_one hδ' r'
        r''.property (hr1.trans (finrank_self ℝ))
      refine (congrArg (· * _) ((signedMorseDiagonalCoeff_of_morseIndex_eq_finrank_right 𝔬 𝔬 𝔬'
        hf oS hmin hr1).trans (ite_eq_right fun h ↦ hr'' ?_))).trans (zero_mul _)
      have h := h.1
      rw [hk, coe_circleCosTwoMaxCrit, rotatedMax_mem_unstableSet_circleCosTwoMax_iff hδ hr hX] at h
      exact Subtype.ext (by rw [hk, coe_circleCosTwoMaxCrit, h])
    · rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by
        rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ, hmin]; rw [finrank_self] at hr1; omega),
        zero_mul]

/-! ### The Leibniz rule -/

include hδ hδ' hr in
/-- The defect of the chain-map identity at a maximum `p_j` of the root and minima `q_i` and `q'_l`
of the leaves vanishes. -/
private theorem signedMorseDiagonalDefect_circleCosTwoMaxCrit (j i l : Fin 2) :
    hX.signedMorseDiagonalDefect hX hX' 𝔬 𝔬 𝔬' (circleCosTwoMaxCrit δ r j)
      (circleCosTwoMinCrit δ r i) (circleCosTwoMinCrit δ' r' l) = 0 := by
  set oS := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  have hmax' : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') (circleCosTwoMaxCrit δ' r' j) =
      finrank ℝ ℝ := (manifoldMorseIndex_circleCosTwoMaxCrit hδ' r' j).trans (finrank_self ℝ).symm
  have hsq := fundamentalSign_mul_self (R := ℤ) (hX := hX') (𝔬 := 𝔬') (oM := oS) hmax'
  rw [Int.cast_id] at hsq
  rw [signedMorseDiagonalDefect_def,
    finsum_signedMorseBoundaryCoeff_mul_signedMorseDiagonalCoeff_circleCosTwo hδ hδ' hr hX hX',
    finsum_signedMorseDiagonalCoeff_mul_signedMorseBoundaryCoeff_circleCosTwo_left hδ hδ' hr hX
      hX',
    finsum_signedMorseDiagonalCoeff_mul_signedMorseBoundaryCoeff_circleCosTwo_right hδ hδ' hr hX
      hX',
    manifoldMorseIndex_circleCosTwoMinCrit hδ, pow_zero, one_mul,
    signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬 i j,
    signedMorseBoundaryCoeff_circleCosTwo hδ' hX' 𝔬' l j]
  -- The remaining identity holds for all signs, given `F'(p'_j) ^ 2 = 1`.
  generalize hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r j) = a at *
  generalize 𝔬.augmentationSign (circleCosTwoMinCrit δ r i) = b at *
  generalize 𝔬'.augmentationSign (circleCosTwoMinCrit δ' r' l) = c at *
  generalize hX'.fundamentalSign 𝔬' oS (circleCosTwoMaxCrit δ' r' j) = d at *
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceAdd, ↓reduceIte, Int.reduceNeg,
      zero_ne_one, one_ne_zero, neg_mul, mul_neg, one_mul, zero_add, sub_zero, sub_neg_eq_add] <;>
    first
    | ring1
    | linear_combination (a * b * c) * hsq
    | linear_combination (-(a * b * c)) * hsq

include hδ hδ' hr in
/-- **The defects of the integral Morse diagonal of the circle vanish.** For the triple
`(f, X; f, X; f', X')` with `f = δ cos (2 (θ - r))`, `f' = δ' cos (2 (θ - r'))`, `δ, δ' > 0` and
`r' = r + π / 4`, and for all orientation data `𝔬` and `𝔬'`, the coefficient of `q ⊗ r''` in
`Δ (∂ p) - (∂ ⊗ 1 + ε ⊗ ∂') (Δ p)` vanishes at all critical points `p`, `q` and `r''`. -/
theorem signedMorseDiagonalDefect_circleCosTwo (p q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r))
    (r'' : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r')) :
    hX.signedMorseDiagonalDefect hX hX' 𝔬 𝔬 𝔬' p q r'' = 0 := by
  by_cases h : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p =
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q +
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') r'' + 1
  swap
  · exact signedMorseDiagonalDefect_eq_zero_of_morseIndex_ne h
  -- In dimension one, `p` is a maximum and `q`, `r''` are minima.
  have hp : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≤ 1 :=
    (manifoldMorseIndex_le_finrank (x := (p : AddCircle (2 * π)))).trans (finrank_self ℝ).le
  obtain ⟨j, hj⟩ := exists_eq_circleCosTwoMax_of_manifoldMorseIndex_eq_one hδ r p.property
    (by omega)
  obtain ⟨i, hi⟩ := exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero hδ r q.property
    (by omega)
  obtain ⟨l, hl⟩ := exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero hδ' r' r''.property
    (by omega)
  obtain rfl : p = circleCosTwoMaxCrit δ r j := Subtype.ext (by rw [hj, coe_circleCosTwoMaxCrit])
  obtain rfl : q = circleCosTwoMinCrit δ r i := Subtype.ext (by rw [hi, coe_circleCosTwoMinCrit])
  obtain rfl : r'' = circleCosTwoMinCrit δ' r' l :=
    Subtype.ext (by rw [hl, coe_circleCosTwoMinCrit])
  exact signedMorseDiagonalDefect_circleCosTwoMaxCrit hδ hδ' hr hX hX' 𝔬 𝔬' j i l

variable (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (hf' : IsMorse 𝓘(ℝ) (circleCosTwo δ' r'))
  (R : Type*) [CommRing R]

include hδ hδ' hr in
/-- **The Leibniz rule for the integral Morse diagonal of the circle.** For `f = δ cos (2 (θ - r))`
and `f' = δ' cos (2 (θ - r'))` with `δ, δ' > 0` and `r' = r + π / 4`, every pair of adapted
pseudo-gradients `X` and `X'` and all orientation data `𝔬` and `𝔬'`, the integral Morse diagonal
`Δ` of `(f, X; f, X; f', X')` is a chain map for the Koszul differential,
`Δ ∘ ∂ = (∂ ⊗ 1 + ε ⊗ ∂') ∘ Δ`, with coefficients in every commutative ring `R`. -/
theorem signedMorseDiagonalMap_comp_signedMorseBoundary_circleCosTwo :
    hX.signedMorseDiagonalMap hX hX' 𝔬 𝔬 𝔬' hf hf' R ∘ₗ hX.signedMorseBoundary 𝔬 hf R =
      ((hX.signedMorseBoundary 𝔬 hf R).rTensor (criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') →₀ R) +
          TensorProduct.map
            (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q).toLinearMap
            (hX'.signedMorseBoundary 𝔬' hf' R)) ∘ₗ
        hX.signedMorseDiagonalMap hX hX' 𝔬 𝔬 𝔬' hf hf' R :=
  (signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalDefect hf hf hf').2
    fun p q r'' ↦ by
      rw [signedMorseDiagonalDefect_circleCosTwo hδ hδ' hr hX hX' 𝔬 𝔬' p q r'', Int.cast_zero]

include hδ hδ' hr in
/-- **The Leibniz rule for the integral Morse diagonal of the circle, with the leaves exchanged.**
In the setting of `signedMorseDiagonalMap_comp_signedMorseBoundary_circleCosTwo`, the integral
Morse diagonal `Δ` of `(f, X; f', X'; f, X)` is a chain map for the Koszul differential,
`Δ ∘ ∂ = (∂' ⊗ 1 + ε' ⊗ ∂) ∘ Δ`, with coefficients in every commutative ring `R`. -/
theorem signedMorseDiagonalMap_comp_signedMorseBoundary_circleCosTwo_swap :
    hX.signedMorseDiagonalMap hX' hX 𝔬 𝔬' 𝔬 hf' hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R =
      ((hX'.signedMorseBoundary 𝔬' hf' R).rTensor (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) +
          TensorProduct.map
            (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q).toLinearMap
            (hX.signedMorseBoundary 𝔬 hf R)) ∘ₗ
        hX.signedMorseDiagonalMap hX' hX 𝔬 𝔬' 𝔬 hf' hf R :=
  signedMorseDiagonalMap_swap_comp_signedMorseBoundary_eq_iff.2
    (signedMorseDiagonalMap_comp_signedMorseBoundary_circleCosTwo hδ hδ' hr hX hX' 𝔬 𝔬' hf hf' R)

end IsAdaptedPseudoGradient

end TauCeti
