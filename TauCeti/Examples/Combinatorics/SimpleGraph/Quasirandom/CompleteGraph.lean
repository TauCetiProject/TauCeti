/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Quasirandom.Codegree
public import TauCeti.Combinatorics.SimpleGraph.Quasirandom.Counting
public import TauCeti.Combinatorics.SimpleGraph.Quasirandom.Eigenvalue
public import TauCeti.Combinatorics.SimpleGraph.Spectrum.Sum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.CycleHom
import TauCeti.Combinatorics.SimpleGraph.Density
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Complement

/-!
# The quasirandom properties of complete graphs

This file evaluates the quasirandom properties `SimpleGraph.IsDisc`, `SimpleGraph.IsDiscSelf`,
`SimpleGraph.IsCodeg` and `SimpleGraph.IsEig`, and the implications between them, on the complete
graph `K₄ = (⊤ : SimpleGraph (Fin 4))`, on a clique with isolated vertices and on the graph with
one vertex, and checks that the hypotheses of the implications cannot be dropped. Since
`e(X, Y) = |X| |Y| - |X ∩ Y|` in a complete graph, all of its quasirandom deviations are explicit.

* **`K₄` at the density `p = 3/4`**, its edge density `t(K₂, K₄) = 3/4`. It satisfies DISC and
  DISC′ exactly for the tolerances `ε ≥ 1/16`, the deviation `|2 - 3|` of `X = Y = {0, 1}`
  (`TauCeti.QuasirandomCompleteGraphExample.isDisc_top_fin_four_iff`,
  `TauCeti.QuasirandomCompleteGraphExample.isDiscSelf_top_fin_four_iff`), and CODEG exactly for
  `ε ≥ 3/32`: the codegree deviations are `1/4` off the diagonal and `3/4` on it, summing to `6`
  (`TauCeti.QuasirandomCompleteGraphExample.isCodeg_top_fin_four_iff`). Its `4`-cycle density is
  `t(C₄, K₄) = 84/256`, with `hom(C₄, K₄) = 3⁴ + 3 · (-1)⁴` by the trace formula
  (`TauCeti.QuasirandomCompleteGraphExample.card_hom_cycleGraph_four_top_fin_four`), so C4 holds
  with `δ = 84/256 - 81/256 = 3/256`. The bounds that C4 ⇒ CODEG and CODEG ⇒ DISC derive from
  these are compared with the exact least tolerances.
* **`K₄` at `p = 1`.** The least tolerances are `1/4` for DISC and EIG and `7/16` for CODEG
  (the calibrations `SimpleGraph.isDisc_top_one_iff` and its companions), and DISC ⇒ COUNT and
  EIG ⇒ C4 are evaluated at the least tolerance `1/4`.
* **The clique `K_m` with `m ≥ 2` isolated vertices**, `K_m ⊕ E_m` on `n = 2m` vertices. Its sorted
  adjacency spectrum is `m - 1`, then `0` and `-1`, so at `p = (m - 1)/(2m)` it satisfies EIG
  exactly for `ε ≥ 1/(2m)`
  (`TauCeti.QuasirandomCompleteGraphExample.isEig_top_sum_bot_iff`), while its edge density is
  `(m - 1)/(4m) = p/2`: EIG does not determine the edge density.
* **The graph on one vertex.** At `p = 1` every property needs tolerance `1`, because the diagonal
  pair `(x, x)`, never an edge, counts in `p |X| |Y|`. Its edge density is `0`, so it satisfies
  C4 at `p = 1` with `δ = 0` but neither CODEG nor EIG: the edge-density hypothesis of C4 ⇒ CODEG
  and C4 ⇒ EIG cannot be dropped. At `p = 1/2` it shows that DISC ⇒ COUNT is attained by the
  edge `K₂`.
* **The empty vertex type** satisfies DISC with tolerance `0` but not COUNT for the pattern with
  one vertex, whose density there is `0` and not `1`: DISC ⇒ COUNT needs a vertex.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Theorem 3.1.1 and its proof.
-/

public section

open Finset SimpleGraph TauCeti.DenseGraphLimits
open scoped unitInterval

namespace TauCeti.QuasirandomCompleteGraphExample

/-! ### `K₄` at the density `3/4`: discrepancy -/

/-- The edge density of `K₄` is `t(K₂, K₄) = 12/16 = 3/4`. -/
theorem homDensityFin_top_top_fin_four :
    homDensityFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 4)) = 3 / 4 := by
  have h : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
  rw [homDensityFin_top_fin_two, h, Fintype.card_fin]
  norm_num

/-- In `K₄`, every DISC deviation at the density `3/4` is at most `1`:
`|e(X, Y) - 3/4 |X| |Y|| = ||X| |Y| / 4 - |X ∩ Y|| ≤ 1`. -/
theorem abs_card_interedges_top_fin_four_sub_le (X Y : Finset (Fin 4)) :
    |(#((⊤ : SimpleGraph (Fin 4)).interedges X Y) : ℝ) - 3 / 4 * #X * #Y| ≤ 1 := by
  have he : (#((⊤ : SimpleGraph (Fin 4)).interedges X Y) : ℝ) + #(X ∩ Y) = #X * #Y := by
    exact_mod_cast card_interedges_top_add_card_inter X Y
  -- `| |X| |Y| - 4 |X ∩ Y| | ≤ 4`, decided over all `16²` pairs of sets
  have hXY : ∀ X Y : Finset (Fin 4),
      #X * #Y ≤ 4 * #(X ∩ Y) + 4 ∧ 4 * #(X ∩ Y) ≤ #X * #Y + 4 := by
    decide
  obtain ⟨h₁, h₂⟩ := hXY X Y
  have h₁' : (#X : ℝ) * #Y ≤ 4 * #(X ∩ Y) + 4 := by exact_mod_cast h₁
  have h₂' : 4 * (#(X ∩ Y) : ℝ) ≤ #X * #Y + 4 := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

/-- In `K₄`, the set `X = {0, 1}` has `e(X, X) = 2`, so its DISC′ deviation at the density `3/4`
is `|e(X, X) - 3/4 |X|²| = |2 - 3| = 1`. -/
theorem card_interedges_top_fin_four_pair :
    #((⊤ : SimpleGraph (Fin 4)).interedges {0, 1} {0, 1}) = 2 := by
  decide

/-- At the density `p = 3/4`, `K₄` satisfies DISC exactly for the tolerances `ε ≥ 1/16`. -/
theorem isDisc_top_fin_four_iff {p : I} (hp : (p : ℝ) = 3 / 4) {ε : ℝ} :
    (⊤ : SimpleGraph (Fin 4)).IsDisc p ε ↔ 1 / 16 ≤ ε := by
  rw [isDisc_iff, Fintype.card_fin, hp]
  push_cast
  refine ⟨fun h ↦ ?_, fun h X Y ↦ (abs_card_interedges_top_fin_four_sub_le X Y).trans ?_⟩
  · have h := h {0, 1} {0, 1}
    rw [card_interedges_top_fin_four_pair, card_pair (by decide)] at h
    norm_num at h
    linarith
  · linarith

/-- At the density `p = 3/4`, `K₄` satisfies DISC′ exactly for the tolerances `ε ≥ 1/16`, the same
least tolerance as for DISC. -/
theorem isDiscSelf_top_fin_four_iff {p : I} (hp : (p : ℝ) = 3 / 4) {ε : ℝ} :
    (⊤ : SimpleGraph (Fin 4)).IsDiscSelf p ε ↔ 1 / 16 ≤ ε := by
  refine ⟨fun h ↦ ?_, fun h ↦ ((isDisc_top_fin_four_iff hp).2 h).isDiscSelf⟩
  have h := isDiscSelf_iff.1 h {0, 1}
  rw [Fintype.card_fin, hp, card_interedges_top_fin_four_pair, card_pair (by decide)] at h
  norm_num at h
  linarith

-- The polarization identity behind DISC′ ⇒ DISC, on `K₄` with `X = {0, 1, 2}` and
-- `Y = {1, 2, 3}`: with `B = X ∩ Y`, `A = X \ Y` and `C = Y \ X`,
-- `2 e(X, Y) = e(X ∪ Y, X ∪ Y) + e(B, B) - e(A, A) - e(C, C)`, that is `2 · 7 = 12 + 2 - 0 - 0`.
example :
    #((⊤ : SimpleGraph (Fin 4)).interedges {0, 1, 2} {1, 2, 3}) = 7 ∧
      #((⊤ : SimpleGraph (Fin 4)).interedges univ univ) = 12 ∧
      #((⊤ : SimpleGraph (Fin 4)).interedges {1, 2} {1, 2}) = 2 ∧
      #((⊤ : SimpleGraph (Fin 4)).interedges {0} {0}) = 0 ∧
      #((⊤ : SimpleGraph (Fin 4)).interedges {3} {3}) = 0 := by
  decide

/-! ### `K₄` at the density `3/4`: codegrees -/

/-- In `K₄`, two vertices have `2` common neighbours if they are distinct, and a vertex has its
`3` neighbours. -/
theorem card_inter_neighborFinset_top_fin_four (u v : Fin 4) :
    #((⊤ : SimpleGraph (Fin 4)).neighborFinset u ∩ (⊤ : SimpleGraph (Fin 4)).neighborFinset v) =
      if u = v then 3 else 2 := by
  revert u v
  decide

/-- At the density `p = 3/4`, the codegree deviations `|codeg(u, v) - p² n|` of `K₄` sum to
`12 · 1/4 + 4 · 3/4 = 6`. -/
theorem sum_sum_abs_card_inter_neighborFinset_top_fin_four_sub {p : I}
    (hp : (p : ℝ) = 3 / 4) :
    ∑ u, ∑ v, |(#((⊤ : SimpleGraph (Fin 4)).neighborFinset u ∩
      (⊤ : SimpleGraph (Fin 4)).neighborFinset v) : ℝ) - (p : ℝ) ^ 2 * Fintype.card (Fin 4)| =
        6 := by
  simp only [card_inter_neighborFinset_top_fin_four, hp, Fintype.card_fin, Fin.sum_univ_four]
  norm_num

/-- At the density `p = 3/4`, `K₄` satisfies CODEG exactly for the tolerances `ε ≥ 3/32`. -/
theorem isCodeg_top_fin_four_iff {p : I} (hp : (p : ℝ) = 3 / 4) {ε : ℝ} :
    (⊤ : SimpleGraph (Fin 4)).IsCodeg p ε ↔ 3 / 32 ≤ ε := by
  rw [isCodeg_iff, sum_sum_abs_card_inter_neighborFinset_top_fin_four_sub hp, Fintype.card_fin]
  constructor <;> intro h <;> push_cast at * <;> linarith

/-! ### `K₄`: the trace formula and the `4`-cycle density -/

/-- `K₄` has `84` closed walks of length `4`: by the trace formula and its eigenvalues
`3, -1, -1, -1`, `hom(C₄, K₄) = 3⁴ + 3 · (-1)⁴`. Counting only labelled `4`-cycles (injective
homomorphisms) would give `4! = 24` instead. -/
theorem card_hom_cycleGraph_four_top_fin_four :
    Nat.card (cycleGraph 4 →g (⊤ : SimpleGraph (Fin 4))) = 84 := by
  have h := card_hom_cycleGraph_eq_sum_pow (⊤ : SimpleGraph (Fin 4)) (k := 4) (by norm_num)
  rw [Finset.sum_eq_multiset_sum, ← Function.comp_def (· ^ 4), ← Multiset.map_map,
    ← adjSpectrum_def, adjSpectrum_top] at h
  exact_mod_cast (h.trans (by norm_num) :
    (Nat.card (cycleGraph 4 →g (⊤ : SimpleGraph (Fin 4))) : ℝ) = 84)

/-- The `4`-cycle density of `K₄` is `t(C₄, K₄) = 84/4⁴ = 21/64`. -/
theorem homDensityFin_cycleGraph_four_top_fin_four :
    homDensityFin (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) = 21 / 64 := by
  rw [homDensityFin_def, card_hom_cycleGraph_four_top_fin_four, Fintype.card_fin]
  norm_num

/-! ### `K₄` at the density `3/4`: C4 ⇒ CODEG ⇒ DISC -/

-- C4 implies CODEG on `K₄` at `p = 3/4`, with `δ = t(C₄) - p⁴ = 84/256 - 81/256 = 3/256`: the
-- conclusion is CODEG with tolerance `√(5δ) = √15/16`, consistently with the least CODEG tolerance
-- `3/32` (`isCodeg_top_fin_four_iff`).
example {p : I} (hp : (p : ℝ) = 3 / 4) :
    (⊤ : SimpleGraph (Fin 4)).IsCodeg p √(5 * (3 / 256)) ∧ 3 / 32 ≤ √(5 * (3 / 256)) := by
  have h := isCodeg_of_cycleGraph_four (⊤ : SimpleGraph (Fin 4)) (p := p) (δ := 3 / 256)
    (by rw [homDensityFin_top_top_fin_four, hp]; norm_num)
    (by rw [homDensityFin_cycleGraph_four_top_fin_four, hp]; norm_num)
  exact ⟨h, (isCodeg_top_fin_four_iff hp).1 h⟩

-- CODEG implies DISC on `K₄` at `p = 3/4`, with the least CODEG tolerance `δ = 3/32`: the
-- conclusion is DISC with tolerance `√(δ + 2√(3δ))`, which exceeds `1`, far from the least DISC
-- tolerance `1/16`; the bound is correct but not sharp.
example {p : I} (hp : (p : ℝ) = 3 / 4) :
    (⊤ : SimpleGraph (Fin 4)).IsDisc p √(3 / 32 + 2 * √(3 * (3 / 32))) ∧
      1 < √(3 / 32 + 2 * √(3 * (3 / 32))) := by
  refine ⟨isDisc_of_isCodeg _ (by rw [homDensityFin_top_top_fin_four, hp]; norm_num)
    ((isCodeg_top_fin_four_iff hp).2 le_rfl), ?_⟩
  rw [Real.lt_sqrt zero_le_one]
  have h : (1 / 2 : ℝ) < √(3 * (3 / 32)) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-! ### `K₄` at the density `1` -/

-- At `p = 1`, `K₄` satisfies DISC and EIG exactly for `ε ≥ 1/4`, and CODEG exactly for
-- `ε ≥ 7/16`: its eigenvalues are `3, -1, -1, -1`, with `|3 - 4| = |-1| = 1`, and its codegree
-- deviations sum to `12 · 2 + 4 · 1 = 28 = 7/16 · 4³`.
example {ε : ℝ} :
    ((⊤ : SimpleGraph (Fin 4)).IsDisc 1 ε ↔ 1 / 4 ≤ ε) ∧
      ((⊤ : SimpleGraph (Fin 4)).IsEig 1 ε ↔ 1 / 4 ≤ ε) ∧
      ((⊤ : SimpleGraph (Fin 4)).IsCodeg 1 ε ↔ 7 / 16 ≤ ε) := by
  rw [isDisc_top_one_iff, isEig_top_one_iff, isCodeg_top_one_iff, Fintype.card_fin]
  norm_num

-- DISC implies COUNT on `K₄` at `p = 1` and `δ = 1/4`, for the triangle and the `4`-cycle:
-- `|t(K₃, K₄) - 1| = |3/8 - 1| ≤ 3/4` and `|t(C₄, K₄) - 1| = |21/64 - 1| ≤ 1`.
example :
    |homDensityFin (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) - 1| ≤ 3 * (1 / 4) ∧
      |homDensityFin (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) - 1| ≤ 4 * (1 / 4) := by
  have hdisc : (⊤ : SimpleGraph (Fin 4)).IsDisc 1 (1 / 4) := by
    rw [isDisc_top_one_iff, Fintype.card_fin]
    norm_num
  have h₃ := hdisc.abs_homDensityFin_sub_pow_le (⊤ : SimpleGraph (Fin 3))
  have h₄ := hdisc.abs_homDensityFin_sub_pow_le (cycleGraph 4)
  have he₃ : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by decide
  have he₄ : #(cycleGraph 4).edgeFinset = 4 := by decide
  rw [he₃] at h₃
  rw [he₄] at h₄
  push_cast at h₃ h₄
  exact ⟨by simpa using h₃, by simpa using h₄⟩

-- EIG implies C4 on `K₄` at `p = 1` and the least EIG tolerance `δ = 1/4`:
-- `t(C₄, K₄) = 21/64 ≤ (1 + 1/4)⁴ + (1/4)² = 641/256`.
example : homDensityFin (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) ≤ 641 / 256 := by
  have hE : (⊤ : SimpleGraph (Fin 4)).IsEig 1 (1 / 4) := by
    rw [isEig_top_one_iff, Fintype.card_fin]
    norm_num
  have h := homDensityFin_cycleGraph_four_le_of_isEig _ hE
  norm_num at h
  linarith

/-! ### A clique with isolated vertices: EIG does not fix the edge density -/

section CliqueWithIsolatedVertices

variable {m : ℕ}

/-- The adjacency spectrum of the clique `K_m` together with `m` isolated vertices is `m - 1`,
then `-1` with multiplicity `m - 1` and `0` with multiplicity `m`. -/
theorem adjSpectrum_top_sum_bot [NeZero m] :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊥ : SimpleGraph (Fin m))).adjSpectrum =
      ((m : ℝ) - 1) ::ₘ Multiset.replicate (m - 1) (-1) + Multiset.replicate m 0 := by
  rw [adjSpectrum_sum, adjSpectrum_top, adjSpectrum_bot, Fintype.card_fin]

/-- Every adjacency eigenvalue of the clique `K_m` with `m` isolated vertices is `m - 1`, `-1` or
`0`. -/
private theorem eq_or_eq_or_eq_of_mem_adjSpectrum_top_sum_bot {θ : ℝ}
    (h : θ ∈ ((⊤ : SimpleGraph (Fin m)) ⊕g (⊥ : SimpleGraph (Fin m))).adjSpectrum) :
    θ = m - 1 ∨ θ = -1 ∨ θ = 0 := by
  cases m with
  | zero => simp [adjSpectrum_def] at h
  | succ m =>
    rw [adjSpectrum_top_sum_bot] at h
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_replicate] at h
    tauto

/-- The largest adjacency eigenvalue of the clique `K_m` with `m` isolated vertices is `m - 1`. -/
theorem largestEigenvalue_top_sum_bot [NeZero m] :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊥ : SimpleGraph (Fin m))).largestEigenvalue = m - 1 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  refine le_antisymm ?_ (le_largestEigenvalue_of_mem_adjSpectrum _ ?_)
  · rcases eq_or_eq_or_eq_of_mem_adjSpectrum_top_sum_bot (m := m)
      (largestEigenvalue_mem_adjSpectrum _)
      with h | h | h <;> rw [h] <;> linarith
  · simp [adjSpectrum_top_sum_bot]

/-- For `m ≥ 2`, the smallest adjacency eigenvalue of the clique `K_m` with `m` isolated vertices
is `-1`. -/
theorem smallestEigenvalue_top_sum_bot [NeZero m] (hm : 2 ≤ m) :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊥ : SimpleGraph (Fin m))).smallestEigenvalue = -1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  refine le_antisymm (smallestEigenvalue_le_of_mem_adjSpectrum _ ?_) ?_
  · simp [adjSpectrum_top_sum_bot, Multiset.mem_replicate]
    omega
  · rcases eq_or_eq_or_eq_of_mem_adjSpectrum_top_sum_bot (m := m)
      (smallestEigenvalue_mem_adjSpectrum _)
      with h | h | h <;> rw [h] <;> linarith

/-- Twice the number of edges of the clique `K_m` with `m` isolated vertices is `m (m - 1)`, the
sum of the squares of its adjacency eigenvalues. -/
theorem two_mul_card_edgeFinset_top_sum_bot :
    2 * (#((⊤ : SimpleGraph (Fin m)) ⊕g (⊥ : SimpleGraph (Fin m))).edgeFinset : ℝ) =
      m * (m - 1) := by
  cases m with
  | zero =>
    -- on the empty vertex type there are no edges
    simp [Finset.eq_empty_of_isEmpty]
  | succ m =>
    rw [← sum_map_sq_adjSpectrum, adjSpectrum_top_sum_bot]
    simp
    ring

/-- The edge density of the clique `K_m` with `m` isolated vertices is
`t(K₂) = m (m - 1) / (2m)² = (m - 1) / (4m)`. -/
theorem homDensityFin_top_top_sum_bot :
    homDensityFin (⊤ : SimpleGraph (Fin 2))
      ((⊤ : SimpleGraph (Fin m)) ⊕g (⊥ : SimpleGraph (Fin m))) = (m - 1) / (4 * m) := by
  rw [homDensityFin_top_fin_two, two_mul_card_edgeFinset_top_sum_bot, Fintype.card_sum,
    Fintype.card_fin]
  push_cast
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp
    ring

/-- For `m ≥ 2`, the nontrivial spectral radius of the clique `K_m` with `m` isolated vertices is
`1`: every sorted eigenvalue after the first is `0` or `-1`. -/
theorem nontrivialSpectralRadius_top_sum_bot (hm : 2 ≤ m) :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊥ : SimpleGraph (Fin m))).nontrivialSpectralRadius = 1 := by
  have : NeZero m := ⟨by omega⟩
  set G := (⊤ : SimpleGraph (Fin m)) ⊕g (⊥ : SimpleGraph (Fin m))
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine le_antisymm ((G.nontrivialSpectralRadius_le_iff zero_le_one).2 fun i hi ↦ ?_) ?_
  · have hmem : G.adjEigenvalues i ∈ G.adjSpectrum := by
      rw [adjSpectrum_def]
      exact Multiset.mem_map_of_mem _ (mem_univ_val i)
    rcases eq_or_eq_or_eq_of_mem_adjSpectrum_top_sum_bot hmem with h | h | h
    · -- a second eigenvalue `m - 1` would make the squares sum to more than `m (m - 1)`
      let i₀ : Fin (Fintype.card (Fin m ⊕ Fin m)) := ⟨0, Fintype.card_pos⟩
      have h₀ : G.adjEigenvalues i₀ = m - 1 := by
        rw [← largestEigenvalue_def, largestEigenvalue_top_sum_bot]
      have hne : i₀ ≠ i := fun h ↦ hi (by rw [← h])
      have hsq : G.adjEigenvalues i₀ ^ 2 + G.adjEigenvalues i ^ 2 ≤ m * (m - 1) := by
        rw [← sum_pair hne (f := fun j ↦ G.adjEigenvalues j ^ 2),
          ← two_mul_card_edgeFinset_top_sum_bot, ← sum_adjEigenvalues_sq]
        exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      rw [h₀, h] at hsq
      rw [h, abs_of_nonneg (by linarith)]
      nlinarith
    · simp [h]
    · simp [h]
  · rw [nontrivialSpectralRadius_eq_max, smallestEigenvalue_top_sum_bot hm]
    simp

/-- The clique `K_m` with `m ≥ 2` isolated vertices, at `p = (m - 1) / (2m)`, satisfies EIG
exactly for the tolerances `ε ≥ 1 / (2m)`, although its edge density is `p / 2`
(`TauCeti.QuasirandomCompleteGraphExample.homDensityFin_top_top_sum_bot`): EIG does not determine
the edge density. -/
theorem isEig_top_sum_bot_iff (hm : 2 ≤ m) {p : I} (hp : (p : ℝ) = (m - 1) / (2 * m)) {ε : ℝ} :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊥ : SimpleGraph (Fin m))).IsEig p ε ↔ 1 / (2 * m) ≤ ε := by
  have : NeZero m := ⟨by omega⟩
  have hpn : (p : ℝ) * ((m : ℝ) + m) = m - 1 := by
    rw [hp]
    field_simp
    ring
  rw [isEig_iff_largestEigenvalue, largestEigenvalue_top_sum_bot,
    nontrivialSpectralRadius_top_sum_bot hm, Fintype.card_sum, Fintype.card_fin]
  push_cast
  rw [hpn, sub_self, abs_zero, div_le_iff₀ (by positivity)]
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    constructor <;> nlinarith

end CliqueWithIsolatedVertices

/-! ### The graph on one vertex -/

-- At `p = 1`, the graph on one vertex satisfies each of DISC, DISC′, CODEG and EIG exactly for
-- the tolerances `ε ≥ 1`: the only pair of vertices is the diagonal pair `(x, x)`, which is no
-- edge but counts in `p |X| |Y|`.
example {ε : ℝ} :
    ((⊤ : SimpleGraph (Fin 1)).IsDisc 1 ε ↔ 1 ≤ ε) ∧
      ((⊤ : SimpleGraph (Fin 1)).IsDiscSelf 1 ε ↔ 1 ≤ ε) ∧
      ((⊤ : SimpleGraph (Fin 1)).IsCodeg 1 ε ↔ 1 ≤ ε) ∧
      ((⊤ : SimpleGraph (Fin 1)).IsEig 1 ε ↔ 1 ≤ ε) := by
  rw [isDisc_top_one_iff, isDiscSelf_top_one_iff, isCodeg_top_one_iff, isEig_top_one_iff,
    Fintype.card_fin]
  norm_num

/-- The graph on one vertex has edge density `t(K₂, K₁) = 0`. -/
theorem homDensityFin_top_top_fin_one :
    homDensityFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 1)) = 0 := by
  have h : #(⊤ : SimpleGraph (Fin 1)).edgeFinset = 0 := by decide
  rw [homDensityFin_top_fin_two, h]
  simp

/-- The graph on one vertex has `4`-cycle density `t(C₄, K₁) = 0`. -/
theorem homDensityFin_cycleGraph_four_top_fin_one :
    homDensityFin (cycleGraph 4) (⊤ : SimpleGraph (Fin 1)) = 0 := by
  -- a homomorphism from a graph with an edge needs an edge in the target
  have h : IsEmpty (cycleGraph 4 →g (⊤ : SimpleGraph (Fin 1))) :=
    ⟨fun f ↦ by
      simpa [Subsingleton.elim (f 1) (f 0)] using
        f.map_adj (show (cycleGraph 4).Adj 0 1 by decide)⟩
  rw [homDensityFin_def, Nat.card_of_isEmpty]
  simp

-- The edge-density hypothesis `p - δ ≤ t(K₂, G)` of C4 ⇒ CODEG
-- (`SimpleGraph.isCodeg_of_cycleGraph_four`) and of C4 ⇒ EIG
-- (`SimpleGraph.isEig_of_cycleGraph_four`) cannot be dropped: the graph on one vertex satisfies
-- `t(C₄) ≤ p⁴ + δ` at `p = 1` and `δ = 0`, but neither CODEG nor EIG with the tolerance `0`.
example :
    homDensityFin (cycleGraph 4) (⊤ : SimpleGraph (Fin 1)) ≤ ((1 : I) : ℝ) ^ 4 + 0 ∧
      ¬ (⊤ : SimpleGraph (Fin 1)).IsCodeg 1 √(5 * 0) ∧
      ¬ (⊤ : SimpleGraph (Fin 1)).IsEig 1 √(√(5 * 0)) := by
  simp only [mul_zero, Real.sqrt_zero]
  rw [homDensityFin_cycleGraph_four_top_fin_one, isCodeg_top_one_iff, isEig_top_one_iff,
    Fintype.card_fin]
  norm_num

-- DISC ⇒ COUNT (`SimpleGraph.IsDisc.abs_homDensityFin_sub_pow_le`) is attained by the edge `K₂`
-- on the graph with one vertex at `p = 1/2`: it satisfies DISC with `δ = 1/2`, and
-- `|t(K₂) - p| = 1/2 = e(K₂) δ`.
example {p : I} (hp : (p : ℝ) = 1 / 2) :
    (⊤ : SimpleGraph (Fin 1)).IsDisc p (1 / 2) ∧
      |homDensityFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 1)) - (p : ℝ) ^ 1| =
        #(⊤ : SimpleGraph (Fin 2)).edgeFinset * (1 / 2) := by
  have he : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
  refine ⟨isDisc_iff.2 fun X Y ↦ ?_, ?_⟩
  · -- the only vertex is adjacent to nothing, and `|X|, |Y| ≤ 1`
    have h : #((⊤ : SimpleGraph (Fin 1)).interedges X Y) = 0 := by
      revert X Y
      decide
    have hX : (#X : ℝ) ≤ 1 := by exact_mod_cast card_le_univ X |>.trans (by simp)
    have hY : (#Y : ℝ) ≤ 1 := by exact_mod_cast card_le_univ Y |>.trans (by simp)
    have hXY : (#X : ℝ) * #Y ≤ 1 * 1 := mul_le_mul hX hY (by positivity) zero_le_one
    have hXY₀ : 0 ≤ (#X : ℝ) * #Y := by positivity
    rw [h, hp, Fintype.card_fin, abs_le]
    constructor <;> nlinarith
  · rw [homDensityFin_top_top_fin_one, he, hp]
    norm_num

/-! ### The empty vertex type -/

-- DISC ⇒ COUNT needs a vertex: on the empty vertex type every graph satisfies DISC with
-- tolerance `0`, while the pattern `⊥` on one vertex, with no edges, has density `0` there and not
-- `p⁰ = 1`.
example (p : I) :
    (⊥ : SimpleGraph (Fin 0)).IsDisc p 0 ∧
      homDensityFin (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 0)) = 0 ∧
      #(⊥ : SimpleGraph (Fin 1)).edgeFinset = 0 := by
  refine ⟨isDisc_iff.2 fun X Y ↦ ?_, ?_, by simp⟩
  · simp [eq_empty_of_isEmpty X, eq_empty_of_isEmpty Y]
  · rw [homDensityFin_def, Fintype.card_fin, Fintype.card_fin]
    simp

end TauCeti.QuasirandomCompleteGraphExample
