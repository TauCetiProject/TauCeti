/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.RootsOfUnity
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BipartiteSpectrum
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph.BoxProd
import TauCeti.Combinatorics.SimpleGraph.CycleGraph.StrongCube
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Kneser
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sandwich
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ShannonCapacity
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.StrongProduct
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Symmetry
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThreeForms
import TauCeti.Combinatorics.SimpleGraph.Matching.Numbers
import TauCeti.Combinatorics.SimpleGraph.Perfect.Complement
import TauCeti.Combinatorics.SimpleGraph.Spectrum.CompleteMultipartite
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Uniqueness
import TauCeti.Examples.Combinatorics.SimpleGraph.Coloring.Fractional
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.PosSemidef.Circulant

/-!
# Examples for the Lovász theta function and the Shannon capacity

This file evaluates the theorems on the Lovász theta function `ϑ` on small graphs, and gives
examples where a conclusion fails for a graph that does not satisfy the hypotheses.

* **The pentagon.** Two explicit matrices certify `ϑ(C₅) = √5`: a positive semidefinite matrix
  `B` of trace `1` that vanishes on the edges and has entry sum `√5`, and a matrix `A` that is `1`
  off the edges and satisfies `A ≤ √5 • 1`. The sandwich `2 < √5 < 3` is strict on both sides.
* **The path on three vertices** has `ϑ(P₃) = ϑ(P₃ᶜ) = 2`, so the complement inequality
  `n ≤ ϑ(G) ϑ(Gᶜ)` can be strict. Equality holds for vertex-transitive graphs, but not for all
  graphs.
* **Other cycles.** `ϑ(C₇)` is `3.3177` to four places, strictly between `3` and `4`. The
  formula for odd cycles fails for `C₄` and for `cycleGraph 1`.
* **The Petersen graph** has `ϑ = 4` and its complement has `ϑ = 5 / 2`.
* **The star `K_(1,3)`** is not regular, and violates the ratio bound with its maximum degree in
  place of the degree.
* **Products.** The strong product `C₅ ⊠ C₅` is `8`-regular with `ϑ = α = 5`, while the box
  product `C₅ □ C₅` has independence number `10`.
* **The Shannon capacity** of the pentagon is strictly between its independence number `2` and
  its fractional clique cover number `5 / 2`, and the third strong power does not reach it.
* **Conventions.** The nearby wrong definitions of `ϑ`, with the matrix vanishing on the non-edges
  or with the cost `1 / ⟪c, u i⟫ ^ 2` evaluated at a zero inner product, give other values.

## References

* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §4, p. 7, and
  §§20–25, pp. 21–30.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7.
-/

public section

open Finset Matrix Real SimpleGraph

namespace TauCeti.LovaszThetaExample

/-! ### Conventions -/

-- The triangle has `ϑ = 1`. A matrix vanishing on the *non-edges* instead of the edges computes
-- `ϑ` of the complement, here the edgeless graph on three vertices, which is `3`.
example : (⊤ : SimpleGraph (Fin 3)).lovaszTheta = 1 ∧
    (⊤ : SimpleGraph (Fin 3))ᶜ.lovaszTheta = 3 := by
  simp

-- On two isolated vertices `ϑ = 2`, but with Lean's `1 / 0 = 0` the orthonormal representation
-- `e₀, e₁` with handle `e₀` has both costs `1 / ⟪c, u i⟫ ^ 2` at most `1`. This is why the cost
-- condition is written as `1 ≤ t * ⟪c, u i⟫ ^ 2`.
example : (⊥ : SimpleGraph (Fin 2)).lovaszTheta = 2 ∧
    ∃ (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)),
      ‖c‖ = 1 ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → inner ℝ (u i) (u j) = 0) ∧
      ∀ i, 1 / inner ℝ c (u i) ^ 2 ≤ 1 := by
  refine ⟨by simp, fun i ↦ EuclideanSpace.single i 1, EuclideanSpace.single 0 1, by simp,
    by simp, fun i j hij ↦ by simp [EuclideanSpace.inner_single_left, hij], fun i ↦ ?_⟩
  fin_cases i <;> simp [EuclideanSpace.inner_single_left]

-- The upper bound is by the chromatic number of the *complement*: the edgeless graph on three
-- vertices is `1`-colourable, and has `ϑ = 3`.
example : (⊥ : SimpleGraph (Fin 3)).Colorable 1 ∧ (⊥ : SimpleGraph (Fin 3)).lovaszTheta = 3 :=
  ⟨⟨⟨fun _ ↦ 0, by simp⟩⟩, by simp⟩

/-! ### The pentagon -/

/-- The semidefinite certificate for the pentagon: the circulant matrix with `1 / 5` on the
diagonal, `0` on the edges and `(√5 - 1) / 10` at the other pairs. -/
noncomputable def pentagonPrimal : Matrix (Fin 5) (Fin 5) ℝ :=
  circulant ![1 / 5, 0, (√5 - 1) / 10, (√5 - 1) / 10, 0]

/-- The eigenvalue certificate for the pentagon: the circulant matrix with `1 - (5 - √5) / 2` on
the edges and `1` elsewhere. -/
noncomputable def pentagonDual : Matrix (Fin 5) (Fin 5) ℝ :=
  circulant ![1, 1 - (5 - √5) / 2, 1, 1, 1 - (5 - √5) / 2]

/-- The entries of the semidefinite certificate: `1 / 5` on the diagonal, `0` on the edges of the
pentagon and `(√5 - 1) / 10` at the other pairs. -/
@[simp]
theorem pentagonPrimal_apply (i j : Fin 5) : pentagonPrimal i j =
    if i = j then 1 / 5 else if (cycleGraph 5).Adj i j then 0 else (√5 - 1) / 10 := by
  have h : i - j = 0 ∧ i = j ∨ (i - j = 1 ∨ i - j = 4) ∧ i ≠ j ∧ (cycleGraph 5).Adj i j ∨
      (i - j = 2 ∨ i - j = 3) ∧ i ≠ j ∧ ¬(cycleGraph 5).Adj i j := by decide +revert
  rcases h with ⟨h, rfl⟩ | ⟨h | h, hne, hadj⟩ | ⟨h | h, hne, hadj⟩ <;>
    simp [pentagonPrimal, circulant_apply, *]

/-- The entries of the eigenvalue certificate: `1 - (5 - √5) / 2` on the edges of the pentagon and
`1` elsewhere. -/
@[simp]
theorem pentagonDual_apply (i j : Fin 5) : pentagonDual i j =
    if (cycleGraph 5).Adj i j then 1 - (5 - √5) / 2 else 1 := by
  have h : (i - j = 1 ∨ i - j = 4) ∧ (cycleGraph 5).Adj i j ∨
      (i - j = 0 ∨ i - j = 2 ∨ i - j = 3) ∧ ¬(cycleGraph 5).Adj i j := by decide +revert
  rcases h with ⟨h | h, hadj⟩ | ⟨h | h | h, hadj⟩ <;>
    simp [pentagonDual, circulant_apply, h, hadj]

/-- The semidefinite certificate for the pentagon vanishes on the edges. -/
theorem pentagonPrimal_apply_of_adj {i j : Fin 5} (h : (cycleGraph 5).Adj i j) :
    pentagonPrimal i j = 0 := by
  simp [h, h.ne]

/-- The eigenvalue certificate for the pentagon is `1` off the edges. -/
theorem pentagonDual_apply_of_not_adj {i j : Fin 5} (h : ¬(cycleGraph 5).Adj i j) :
    pentagonDual i j = 1 := by
  simp [h]

/-- The semidefinite certificate for the pentagon has trace `1`. -/
@[simp]
theorem trace_pentagonPrimal : pentagonPrimal.trace = 1 := by
  simp [Matrix.trace]

/-- The entries of the semidefinite certificate for the pentagon sum to `√5`. -/
theorem sum_pentagonPrimal : ∑ i, ∑ j, pentagonPrimal i j = √5 := by
  simp only [pentagonPrimal, Fin.sum_univ_five, circulant_apply]
  simp
  ring

/-- The semidefinite certificate for the pentagon is positive semidefinite. -/
theorem posSemidef_pentagonPrimal : pentagonPrimal.PosSemidef := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  -- The eigenvalue at the all-ones vector is `√5 / 5`. Removing that component leaves a circulant
  -- matrix with the eigenvalues `0` and `(5 - √5) / 10`.
  set v : Fin 5 → ℝ := ![1 / 5, 0, (√5 - 1) / 10, (√5 - 1) / 10, 0]
  have hM : (circulant fun i ↦ v i - √5 / 25).PosSemidef := by
    refine posSemidef_circulant_of_mulVec_eq_smul (κ := (5 - √5) / 10)
      (fun i ↦ by rw [star_trivial]; fin_cases i <;> rfl) (by nlinarith [Real.sqrt_nonneg 5])
      (funext fun i ↦ ?_)
    fin_cases i <;>
    · simp [v, mulVec, dotProduct, Fin.sum_univ_five, circulant_apply]
      linarith
  have h : pentagonPrimal =
      circulant (fun i ↦ v i - √5 / 25) + (√5 / 25) • vecMulVec (fun _ ↦ 1) fun _ ↦ 1 := by
    ext i j
    simp [pentagonPrimal, v, circulant_apply, vecMulVec_apply]
  rw [h]
  exact hM.add ((posSemidef_vecMulVec_self _).smul (by positivity))

/-- The eigenvalue certificate for the pentagon is at most `√5`. -/
theorem posSemidef_sqrt_five_smul_one_sub_pentagonDual :
    (√5 • (1 : Matrix (Fin 5) (Fin 5) ℝ) - pentagonDual).PosSemidef := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h : √5 • (1 : Matrix (Fin 5) (Fin 5) ℝ) - pentagonDual =
      circulant ![√5 - 1, (3 - √5) / 2, -1, -1, (3 - √5) / 2] := by
    rw [pentagonDual, ← circulant_single_one, ← circulant_smul, ← circulant_sub]
    congr 1
    ext i
    fin_cases i <;> simp <;> ring
  rw [h]
  -- The eigenvalues of this circulant matrix are `0` and `(5 √5 - 5) / 2`.
  refine posSemidef_circulant_of_mulVec_eq_smul (κ := (5 * √5 - 5) / 2)
    (fun i ↦ by rw [star_trivial]; fin_cases i <;> rfl) (by nlinarith [Real.sqrt_nonneg 5])
    (funext fun i ↦ ?_)
  fin_cases i <;>
  · simp [mulVec, dotProduct, Fin.sum_univ_five, circulant_apply]
    linarith

-- The two matrices certify `ϑ(C₅) = √5`: `B` from below, through the semidefinite form of `ϑ`,
-- and `A` from above, through the eigenvalue form.
example : (cycleGraph 5).lovaszTheta = √5 := by
  refine le_antisymm ((cycleGraph 5).lovaszTheta_le_of_posSemidef_smul_one_sub
    (fun _ _ ↦ pentagonDual_apply_of_not_adj) posSemidef_sqrt_five_smul_one_sub_pentagonDual) ?_
  rw [← sum_pentagonPrimal]
  exact sum_le_lovaszTheta posSemidef_pentagonPrimal trace_pentagonPrimal
    fun _ _ ↦ pentagonPrimal_apply_of_adj

-- Both inequalities of the sandwich `α ≤ ϑ ≤ χ(Gᶜ)` are strict: `2 < √5 < 3`.
example : (cycleGraph 5).indepNum = 2 ∧ (2 : ℝ) < (cycleGraph 5).lovaszTheta ∧
    (cycleGraph 5).lovaszTheta < 3 ∧ (cycleGraph 5)ᶜ.chromaticNumber = 3 := by
  obtain ⟨e⟩ := nonempty_iso_compl_cycleGraph_five
  rw [lovaszTheta_cycleGraph_five, Real.lt_sqrt (by norm_num), Real.sqrt_lt' (by norm_num),
    ← chromaticNumber_congr e, chromaticNumber_cycleGraph_of_odd 5 (by norm_num) (by decide)]
  exact ⟨indepNum_cycleGraph (by decide), by norm_num, by norm_num, rfl⟩

-- The smallest adjacency eigenvalue of the pentagon is `-(1 + √5) / 2`, and the ratio bound
-- `n (-λₙ) / (d - λₙ)` evaluates to `5 (1 + √5) / (5 + √5) = √5`, so it is attained.
example : (cycleGraph 5).smallestEigenvalue = -(1 + √5) / 2 ∧
    5 * (1 + √5) / (5 + √5) = (cycleGraph 5).lovaszTheta := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  constructor
  · rw [smallestEigenvalue_cycleGraph_of_odd (by decide) (by norm_num), Nat.cast_ofNat,
      cos_pi_div_five]
    ring
  · rw [lovaszTheta_cycleGraph_five, div_eq_iff (by positivity)]
    linear_combination -h5

/-! ### The path on three vertices -/

/-- The path on three vertices has `ϑ(P₃) = 2`. -/
theorem lovaszTheta_pathGraph_three : (pathGraph 3).lovaszTheta = 2 := by
  rw [lovaszTheta_eq_indepNum_of_colorable_compl
    (IsBipartite.pathGraph 3).isPerfect.colorable_compl_indepNum, indepNum_pathGraph]
  norm_num

/-- The complement of the path on three vertices, an edge and an isolated vertex, has `ϑ = 2`. -/
theorem lovaszTheta_compl_pathGraph_three : (pathGraph 3)ᶜ.lovaszTheta = 2 := by
  have h : (pathGraph 3)ᶜ.indepNum = 2 := by
    rw [indepNum_compl]
    have h₃ : (pathGraph 3).CliqueFree 3 :=
      Colorable.cliqueFree (IsBipartite.pathGraph 3) (by norm_num)
    have h₂ : (pathGraph 3).IsClique ({0, 1} : Finset (Fin 3)) := by decide
    have hcard : #({0, 1} : Finset (Fin 3)) = 2 := card_pair (by decide)
    exact le_antisymm (Nat.lt_succ_iff.1 h₃.cliqueNum_lt) (hcard ▸ h₂.card_le_cliqueNum)
  rw [lovaszTheta_eq_indepNum_of_colorable_compl
    (IsBipartite.pathGraph 3).isPerfect.compl.colorable_compl_indepNum, h]
  norm_num

-- The complement inequality `n ≤ ϑ(G) ϑ(Gᶜ)` is strict for `P₃`: `3 < 2 · 2`.
example : (Fintype.card (Fin 3) : ℝ) < (pathGraph 3).lovaszTheta * (pathGraph 3)ᶜ.lovaszTheta := by
  rw [lovaszTheta_pathGraph_three, lovaszTheta_compl_pathGraph_three]
  norm_num

-- So the equality `ϑ(G) ϑ(Gᶜ) = n` for vertex-transitive graphs shows that `P₃` is not
-- vertex-transitive.
example : ¬(pathGraph 3).IsVertexTransitive := fun h ↦ by
  have := h.lovaszTheta_mul_compl
  rw [lovaszTheta_pathGraph_three, lovaszTheta_compl_pathGraph_three] at this
  norm_num at this

/-! ### Other cycles -/

-- `ϑ(C₇) = 7 cos (π / 7) / (1 + cos (π / 7))` is `3.3177` to four places. It lies strictly between
-- `α(C₇) = 3` and the number `4` of cliques covering `C₇`.
example : |(cycleGraph 7).lovaszTheta - 3.3177| < 1 / 20000 ∧ (cycleGraph 7).indepNum = 3 := by
  refine ⟨?_, indepNum_cycleGraph (by decide)⟩
  have hc := cubic_root_cos_pi_div_seven
  have h₁ : (1 : ℝ) / 2 < cos (π / 7) := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (by linarith [pi_pos])
  rw [lovaszTheta_cycleGraph (by decide) (by norm_num), Nat.cast_ofNat]
  set c := cos (π / 7)
  have h₂ : 0.90096 < c := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.2 h₁.le) (sub_nonneg.2 h)]
  have h₃ : c < 0.90099 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.2 h₁.le) (sub_nonneg.2 h)]
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ (by linarith),
    div_lt_iff₀ (by linarith)]
  constructor <;> linarith

-- The theta functions of `C₇` and of its complement multiply to `7`, as `C₇` is
-- vertex-transitive.
example : (cycleGraph 7)ᶜ.lovaszTheta = (1 + cos (π / 7)) / cos (π / 7) ∧
    (cycleGraph 7).lovaszTheta * (cycleGraph 7)ᶜ.lovaszTheta = 7 := by
  refine ⟨?_, by simpa using (isVertexTransitive_cycleGraph 7).lovaszTheta_mul_compl⟩
  simpa using lovaszTheta_compl_cycleGraph (n := 7) (by decide) (by norm_num)

-- The formula for odd cycles fails for the `4`-cycle: `C₄` is bipartite, so `ϑ(C₄) = α(C₄) = 2`,
-- while the formula gives a smaller value.
example : (cycleGraph 4).lovaszTheta = 2 ∧
    4 * cos (π / 4) / (1 + cos (π / 4)) < (cycleGraph 4).lovaszTheta := by
  have h : (cycleGraph 4).lovaszTheta = 2 := by
    rw [lovaszTheta_eq_indepNum_of_colorable_compl (IsBipartite.isPerfect
      (chromaticNumber_le_iff_colorable.1
        (chromaticNumber_cycleGraph_of_even 4 (by norm_num) (by decide)).le)
      ).colorable_compl_indepNum, indepNum_cycleGraph (by decide)]
    norm_num
  refine ⟨h, ?_⟩
  have hc : cos (π / 4) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) (by positivity)
  have hc' : 0 < cos (π / 4) := cos_pi_div_pos (by norm_num)
  rw [h, div_lt_iff₀ (by linarith)]
  linarith

-- It also fails for `n = 1`: a single vertex has `ϑ = 1`, while `1 + cos π = 0` and the formula
-- evaluates to `0`.
example : (cycleGraph 1).lovaszTheta = 1 ∧
    ((1 : ℕ) : ℝ) * cos (π / (1 : ℕ)) / (1 + cos (π / (1 : ℕ))) = 0 := by
  simp [cycleGraph_one_eq_top]

/-! ### The Petersen graph and the star -/

-- The Petersen graph has `ϑ = 4`. It is vertex-transitive on ten vertices, so its complement has
-- `ϑ = 10 / 4`.
example : petersenGraph.lovaszTheta = 4 ∧ petersenGraphᶜ.lovaszTheta = 5 / 2 := by
  refine ⟨lovaszTheta_petersenGraph, ?_⟩
  have h := (isVertexTransitive_kneserGraph (α := Fin 5) (k := 2)).lovaszTheta_mul_compl
  rw [lovaszTheta_petersenGraph, petersenGraph_card.1] at h
  push_cast at h
  linarith

-- The ratio bound `ϑ (d - λₙ) ≤ n (-λₙ)` for `d`-regular graphs does not hold for all graphs with
-- the maximum degree in place of `d`: the star `K_(1,3)` has `ϑ = 3`, maximum degree `3` and
-- `λₙ = -√3`, and `3 (3 + √3) > 4 √3`.
example : (completeBipartiteGraph Unit (Fin 3)).lovaszTheta = 3 ∧
    (completeBipartiteGraph Unit (Fin 3)).maxDegree = 3 ∧
    (completeBipartiteGraph Unit (Fin 3)).smallestEigenvalue = -√3 ∧
    Fintype.card (Unit ⊕ Fin 3) * -(completeBipartiteGraph Unit (Fin 3)).smallestEigenvalue <
      (completeBipartiteGraph Unit (Fin 3)).lovaszTheta *
        ((completeBipartiteGraph Unit (Fin 3)).maxDegree -
          (completeBipartiteGraph Unit (Fin 3)).smallestEigenvalue) := by
  have hb : (completeBipartiteGraph Unit (Fin 3)).IsBipartite :=
    IsBipartite.completeBipartiteGraph _ _
  have hθ : (completeBipartiteGraph Unit (Fin 3)).lovaszTheta = 3 := by
    rw [lovaszTheta_eq_indepNum_of_colorable_compl hb.isPerfect.colorable_compl_indepNum,
      indepNum_completeBipartiteGraph]
    simp
  have hd : (completeBipartiteGraph Unit (Fin 3)).maxDegree = 3 := by decide
  have hev : (completeBipartiteGraph Unit (Fin 3)).smallestEigenvalue = -√3 := by
    rw [(Connected.isBipartite_iff_smallestEigenvalue_eq_neg_largestEigenvalue
      (connected_completeBipartiteGraph _ _)).1 hb, largestEigenvalue_completeBipartiteGraph]
    simp
  refine ⟨hθ, hd, hev, ?_⟩
  rw [hθ, hd, hev]
  have h₀ := Real.sqrt_lt' (show (0 : ℝ) < 2 by norm_num) (x := 3) |>.2 (by norm_num)
  norm_num
  linarith

/-! ### Products -/

-- The strong product of an edge and two isolated vertices has `ϑ = 1 · 2`.
example : ((⊤ : SimpleGraph (Fin 2)) ⊠ (⊥ : SimpleGraph (Fin 2))).lovaszTheta = 2 := by
  simp [lovaszTheta_strongProd]

-- The strong square of the pentagon is `(3 · 3 - 1)`-regular.
example : (cycleGraph 5 ⊠ cycleGraph 5).IsRegularOfDegree 8 :=
  have h := isRegularOfDegree_cycleGraph (n := 5) (by norm_num)
  h.strongProd h

-- The strong square of the pentagon has `ϑ = √5 · √5 = 5`, attained by the independent set
-- `{(i, 2i)}`. The box product `C₅ □ C₅` has the larger independence number `10`.
example : (cycleGraph 5 ⊠ cycleGraph 5).lovaszTheta = 5 ∧
    (cycleGraph 5 ⊠ cycleGraph 5).indepNum = 5 ∧ (cycleGraph 5 □ cycleGraph 5).indepNum = 10 := by
  refine ⟨?_, indepNum_strongProd_cycleGraph_five, indepNum_boxProd_cycleGraph_five⟩
  rw [lovaszTheta_strongProd, lovaszTheta_cycleGraph_five, Real.mul_self_sqrt (by norm_num)]

/-! ### The Shannon capacity -/

-- The Shannon capacity `√5` of the pentagon lies strictly between its independence number `2`
-- and its fractional clique cover number `5 / 2`.
example : ((cycleGraph 5).indepNum : ℝ) < (cycleGraph 5).shannonCapacity ∧
    (cycleGraph 5).shannonCapacity < (cycleGraph 5)ᶜ.fractionalChromaticNumber := by
  rw [indepNum_cycleGraph (by decide), shannonCapacity_cycleGraph_five,
    FractionalColoringExample.fractionalChromaticNumber_compl_cycleGraph_five,
    Real.lt_sqrt (by positivity), Real.sqrt_lt' (by norm_num)]
  norm_num

-- The term `k = 2` of the supremum defining the capacity of the pentagon already reaches it,
-- while the term `k = 3`, which is `10 ^ (1 / 3)`, does not.
example : (((cycleGraph 5).strongPow 2).indepNum : ℝ) ^ (1 / (2 : ℝ)) =
      (cycleGraph 5).shannonCapacity ∧
    (((cycleGraph 5).strongPow 3).indepNum : ℝ) ^ (1 / (3 : ℝ)) <
      (cycleGraph 5).shannonCapacity := by
  rw [indepNum_strongPow_cycleGraph_five_two, indepNum_strongPow_cycleGraph_five_three,
    shannonCapacity_cycleGraph_five, Real.sqrt_eq_rpow]
  refine ⟨by norm_num, ?_⟩
  rw [one_div 3, Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  push_cast
  nlinarith [Real.sqrt_nonneg 5]

end TauCeti.LovaszThetaExample
