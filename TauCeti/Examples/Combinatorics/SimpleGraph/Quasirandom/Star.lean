/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Quasirandom.Eigenvalue
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.Star
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.CycleHom
import TauCeti.Combinatorics.SimpleGraph.Spectrum.CompleteMultipartite

/-!
# The spectral quasirandom properties of the star `K_(1,3)`

The star `K_(1,3)` is Mathlib's `starGraph (0 : Fin 4)`: the centre `0` is adjacent to the three
other vertices. It is not regular, so it tests the spectral quasirandom properties of
`SimpleGraph.IsEig` and the trace formula `SimpleGraph.card_hom_cycleGraph_eq_sum_pow` away from
the regular case, where the largest eigenvalue is the degree.

* Its sorted adjacency eigenvalues are `√3, 0, 0, -√3`
  (`TauCeti.QuasirandomStarExample.ofFn_adjEigenvalues_starGraph_fin_four`), through its
  isomorphism with the complete bipartite graph `K_(1,3)`.
* Its edge density is `t(K₂, K_(1,3)) = 6/16 = 3/8`, and at the density `p = 3/8` (indeed at
  every `p ≤ √3/2`) it satisfies EIG exactly for the tolerances `ε ≥ √3/4`
  (`TauCeti.QuasirandomStarExample.isEig_starGraph_fin_four_iff`). The least tolerance comes from
  the smallest eigenvalue `-√3`: the variant of EIG that bounds only the second eigenvalue
  `λ₂ = 0`, rather than every `|λᵢ|` with `i ≥ 2`, would accept the smaller tolerance
  `(√3 - 3/2)/4`.
* The trace formula gives `hom(C₃, K_(1,3)) = (√3)³ + (-√3)³ = 0` and
  `hom(C₄, K_(1,3)) = 9 + 9 = 18`, so `t(C₄, K_(1,3)) = 18/256`.
* C4 implies EIG (`SimpleGraph.isEig_of_cycleGraph_four`) applies with
  `δ = t(C₄) - p⁴ = 207/4096`, and the tolerance `(5δ)^(1/4)` it gives is consistent with the least
  tolerance `√3/4`: their fourth powers are `1035/4096` and `144/4096`. EIG implies C4
  (`SimpleGraph.homDensityFin_cycleGraph_four_le_of_isEig`) applies at the least tolerance.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Theorem 3.1.1 and its proof, and Remark 3.1.18 (the trace
  formula).
-/

public section

open Finset SimpleGraph TauCeti.DenseGraphLimits
open scoped unitInterval

namespace TauCeti.QuasirandomStarExample

/-! ### The adjacency spectrum -/

/-- The adjacency spectrum of the star `K_(1,3)` is `√3, -√3, 0, 0`. -/
theorem adjSpectrum_starGraph_fin_four :
    (starGraph (0 : Fin 4)).adjSpectrum = √3 ::ₘ -√3 ::ₘ Multiset.replicate 2 0 := by
  -- Transport the spectrum of `completeBipartiteGraph Unit (Fin 3)` along an isomorphism.
  obtain ⟨e⟩ := (nonempty_iso_completeBipartiteGraph_unit_iff_exists_eq_starGraph
    (V := Fin 4) (W := Fin 3) (by simp)).2 ⟨0, rfl⟩
  rw [e.adjSpectrum_eq, adjSpectrum_completeBipartiteGraph]
  simp

/-- The sorted adjacency eigenvalues of the star `K_(1,3)` are `√3, 0, 0, -√3`. -/
theorem ofFn_adjEigenvalues_starGraph_fin_four :
    List.ofFn (starGraph (0 : Fin 4)).adjEigenvalues = [√3, 0, 0, -√3] := by
  -- Both lists are nonincreasing and have the same entries, so they are equal.
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  refine List.Perm.eq_of_sortedGE (starGraph 0).adjEigenvalues_antitone.sortedGE_ofFn
    (by simp [List.sortedGE_iff_pairwise, h3]) (Multiset.coe_eq_coe.1 ?_)
  rw [← Fin.univ_val_map, ← adjSpectrum_def, adjSpectrum_starGraph_fin_four]
  exact Multiset.coe_eq_coe.2 (.cons √3 (List.perm_middle (l₁ := [0, 0]) (l₂ := [])).symm)

/-- The sorted adjacency eigenvalues of the star `K_(1,3)`, index by index: `√3` at index `0`,
`-√3` at index `3` and `0` in between. -/
theorem adjEigenvalues_starGraph_fin_four (i : Fin (Fintype.card (Fin 4))) :
    (starGraph (0 : Fin 4)).adjEigenvalues i =
      if (i : ℕ) = 0 then √3 else if (i : ℕ) = 3 then -√3 else 0 := by
  have h : List.ofFn (fun j : Fin (Fintype.card (Fin 4)) ↦
      if (j : ℕ) = 0 then √3 else if (j : ℕ) = 3 then -√3 else 0) = [√3, 0, 0, -√3] := by
    rw [List.ofFn_congr (Fintype.card_fin 4)]
    simp [List.ofFn_succ]
  exact congrFun (List.ofFn_injective (ofFn_adjEigenvalues_starGraph_fin_four.trans h.symm)) i

/-- The largest adjacency eigenvalue of the star `K_(1,3)` is `√3`. -/
theorem largestEigenvalue_starGraph_fin_four :
    (starGraph (0 : Fin 4)).largestEigenvalue = √3 := by
  simp [largestEigenvalue_def, adjEigenvalues_starGraph_fin_four]

/-- The second adjacency eigenvalue of the star `K_(1,3)` is `0`. -/
theorem secondAdjEigenvalue_starGraph_fin_four :
    (starGraph (0 : Fin 4)).secondAdjEigenvalue = 0 := by
  simp [secondAdjEigenvalue_eq _ (by simp : 2 ≤ Fintype.card (Fin 4)),
    adjEigenvalues_starGraph_fin_four]

/-- The nontrivial spectral radius of the star `K_(1,3)` is `√3`, the absolute value of its
smallest eigenvalue `-√3`. -/
theorem nontrivialSpectralRadius_starGraph_fin_four :
    (starGraph (0 : Fin 4)).nontrivialSpectralRadius = √3 := by
  refine le_antisymm ((nontrivialSpectralRadius_le_iff _ (Real.sqrt_nonneg 3)).2 fun i hi ↦ ?_) ?_
  · rw [adjEigenvalues_starGraph_fin_four]
    split_ifs with h0
    · exact absurd h0 hi
    · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg 3)]
    · simp
  · simpa [adjEigenvalues_starGraph_fin_four, abs_of_nonneg (Real.sqrt_nonneg 3)] using
      (starGraph (0 : Fin 4)).abs_adjEigenvalues_le_nontrivialSpectralRadius
        (i := ⟨3, by simp⟩) (by simp)

/-- The sum of the `k`-th powers of the adjacency eigenvalues of the star `K_(1,3)`. -/
theorem sum_adjEigenvalues_starGraph_fin_four_pow (k : ℕ) :
    ∑ i, (starGraph (0 : Fin 4)).adjEigenvalues i ^ k = √3 ^ k + 2 * 0 ^ k + (-√3) ^ k := by
  rw [← List.sum_ofFn, show List.ofFn (fun i ↦ (starGraph (0 : Fin 4)).adjEigenvalues i ^ k) =
    (List.ofFn (starGraph (0 : Fin 4)).adjEigenvalues).map (· ^ k) from List.map_ofFn.symm,
    ofFn_adjEigenvalues_starGraph_fin_four]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-! ### Edges and cycles -/

/-- The star `K_(1,3)` has `3` edges. -/
theorem card_edgeFinset_starGraph_fin_four : #(starGraph (0 : Fin 4)).edgeFinset = 3 := by
  decide

/-- The edge density of the star `K_(1,3)` is `t(K₂, K_(1,3)) = 2 · 3 / 4² = 3/8`. -/
theorem homDensityFin_top_starGraph_fin_four :
    homDensityFin (⊤ : SimpleGraph (Fin 2)) (starGraph (0 : Fin 4)) = 3 / 8 := by
  rw [homDensityFin_top_fin_two, card_edgeFinset_starGraph_fin_four, Fintype.card_fin]
  norm_num

/-- The star `K_(1,3)` has no closed walk of length `3`: by the trace formula,
`hom(C₃, K_(1,3)) = (√3)³ + (-√3)³ = 0`. -/
theorem card_hom_cycleGraph_three_starGraph_fin_four :
    Nat.card (cycleGraph 3 →g starGraph (0 : Fin 4)) = 0 := by
  have h := card_hom_cycleGraph_eq_sum_pow (starGraph (0 : Fin 4)) (k := 3) (by norm_num)
  rw [sum_adjEigenvalues_starGraph_fin_four_pow] at h
  exact_mod_cast (h.trans (by ring) : (Nat.card (cycleGraph 3 →g starGraph (0 : Fin 4)) : ℝ) = 0)

/-- The star `K_(1,3)` has `18` closed walks of length `4`: by the trace formula,
`hom(C₄, K_(1,3)) = (√3)⁴ + (-√3)⁴ = 9 + 9`. -/
theorem card_hom_cycleGraph_four_starGraph_fin_four :
    Nat.card (cycleGraph 4 →g starGraph (0 : Fin 4)) = 18 := by
  have h := card_hom_cycleGraph_eq_sum_pow (starGraph (0 : Fin 4)) (k := 4) (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [sum_adjEigenvalues_starGraph_fin_four_pow] at h
  exact_mod_cast (h.trans (by linear_combination (2 * √3 ^ 2 + 6) * h3) :
    (Nat.card (cycleGraph 4 →g starGraph (0 : Fin 4)) : ℝ) = 18)

/-- The `4`-cycle density of the star `K_(1,3)` is `t(C₄, K_(1,3)) = 18/4⁴ = 9/128`. -/
theorem homDensityFin_cycleGraph_four_starGraph_fin_four :
    homDensityFin (cycleGraph 4) (starGraph (0 : Fin 4)) = 9 / 128 := by
  rw [homDensityFin_def, card_hom_cycleGraph_four_starGraph_fin_four, Fintype.card_fin]
  norm_num

/-! ### EIG at the edge density -/

/-- At every density `p ≤ √3/2`, in particular at its edge density `3/8`, the star `K_(1,3)`
satisfies EIG exactly for the tolerances `ε ≥ √3/4`: the binding constraint is the smallest
eigenvalue, `|-√3| ≤ 4ε`, while the largest eigenvalue only needs `|√3 - 4p| ≤ 4ε`. -/
theorem isEig_starGraph_fin_four_iff {p : I} (hp : (p : ℝ) ≤ √3 / 2) {ε : ℝ} :
    (starGraph (0 : Fin 4)).IsEig p ε ↔ √3 / 4 ≤ ε := by
  -- the deviation of the largest eigenvalue is dominated by the nontrivial spectral radius
  have habs : |√3 - p * 4| ≤ √3 := abs_le.2 ⟨by linarith, by linarith [p.property.1]⟩
  rw [isEig_iff_largestEigenvalue, largestEigenvalue_starGraph_fin_four,
    nontrivialSpectralRadius_starGraph_fin_four, Fintype.card_fin]
  push_cast
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    exact ⟨habs.trans (by linarith), by linarith⟩

/-- The edge density `3/8` of the star `K_(1,3)` is at most `√3/2`. -/
private theorem three_div_eight_le_sqrt_three_div_two : (3 / 8 : ℝ) ≤ √3 / 2 := by
  have h : (3 / 4 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

-- The star `K_(1,3)` does not satisfy EIG at `p = 3/8` with the tolerance `(√3 - 3/2)/4`,
-- although its largest eigenvalue is within that tolerance of `p n` and its second eigenvalue
-- `λ₂ = 0` is too: EIG bounds all of `|λ₂|, …, |λₙ|`, not only `λ₂`.
example {p : I} (hp : (p : ℝ) = 3 / 8) :
    |(starGraph (0 : Fin 4)).largestEigenvalue - p * 4| ≤ (√3 - 3 / 2) / 4 * 4 ∧
      |(starGraph (0 : Fin 4)).secondAdjEigenvalue| ≤ (√3 - 3 / 2) / 4 * 4 ∧
      ¬ (starGraph (0 : Fin 4)).IsEig p ((√3 - 3 / 2) / 4) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hlt : 3 / 2 ≤ √3 := by nlinarith
  rw [largestEigenvalue_starGraph_fin_four, secondAdjEigenvalue_starGraph_fin_four,
    isEig_starGraph_fin_four_iff (hp.trans_le three_div_eight_le_sqrt_three_div_two), hp]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · simpa using hlt
  · linarith

/-! ### The implications between C4 and EIG -/

-- C4 implies EIG on the star `K_(1,3)`, at `p = 3/8` and `δ = t(C₄) - p⁴ = 207/4096`: the
-- conclusion is EIG with tolerance `(5δ)^(1/4) = (1035/4096)^(1/4)`, consistently with the least
-- EIG tolerance `√3/4`, whose fourth power is `144/4096`.
example {p : I} (hp : (p : ℝ) = 3 / 8) :
    (starGraph (0 : Fin 4)).IsEig p √(√(5 * (207 / 4096))) ∧ √3 / 4 ≤ √(√(5 * (207 / 4096))) := by
  have h := isEig_of_cycleGraph_four (starGraph (0 : Fin 4)) (p := p) (δ := 207 / 4096)
    (by rw [homDensityFin_top_starGraph_fin_four, hp]; norm_num)
    (by rw [homDensityFin_cycleGraph_four_starGraph_fin_four, hp]; norm_num)
  exact ⟨h, (isEig_starGraph_fin_four_iff (hp.trans_le three_div_eight_le_sqrt_three_div_two)).1 h⟩

-- EIG implies C4 on the star `K_(1,3)`, at `p = 3/8` and the least EIG tolerance `δ = √3/4`:
-- `t(C₄) = 9/128` is at most `(3/8 + √3/4)⁴ + 3/16`.
example : homDensityFin (cycleGraph 4) (starGraph (0 : Fin 4)) ≤ (3 / 8 + √3 / 4) ^ 4 + 3 / 16 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := homDensityFin_cycleGraph_four_le_of_isEig _
    ((isEig_starGraph_fin_four_iff (p := ⟨3 / 8, by norm_num, by norm_num⟩)
      three_div_eight_le_sqrt_three_div_two).2 le_rfl)
  rwa [div_pow, h3, show (3 : ℝ) / 4 ^ 2 = 3 / 16 by norm_num] at h

end TauCeti.QuasirandomStarExample
