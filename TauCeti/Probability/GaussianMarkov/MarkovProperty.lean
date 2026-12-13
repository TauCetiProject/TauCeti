/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Coordinate
public import TauCeti.Probability.GraphicalModel.MarkovLaw
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.Probability.Distributions.Gaussian.Conditional.Precision

/-!
# The Markov properties of a Gaussian law

Let `x ~ N(μ, Q⁻¹)` on `ι → ℝ`, with `Q` positive definite, and let `G` be a simple graph on the
finite index set `ι`. The pairwise, local and global Markov properties of the law of `x` for `G`
are equivalent, and each holds exactly when `Q_{ij} = 0` for every non-adjacent pair `i ≠ j`
(`SimpleGraph.gaussianLaw_markov_tfae`). A *GMRF precision* for `G` is a positive definite `Q`
whose off-diagonal entries are nonzero exactly on the edges of `G` (`SimpleGraph.IsGMRFPrecision`);
then `N(μ, Q⁻¹)` is globally Markov for `G`, and `G` is the least graph for which it is pairwise
Markov (`SimpleGraph.IsGMRFPrecision.isGlobalMarkovLaw_and_le`).

The zeros of `Q` and the pairwise property agree by the criterion
`TauCeti.Probability.condIndepFun_gaussianLaw_blocks_iff` for the blocks `{i}` and `{j}` given
the other coordinates. For the global property, let `S` separate `A` from `B`. Given `x_S`, the
coordinates off `S` are Gaussian with precision `Q_{DD}`, `D = Sᶜ`; for `a ∈ A` the vertices of
`D` reachable from `a` in `G` restricted to `D` form a set `U` that contains no vertex of `B`, and
`Q_{DD}` has no entry from `U` to `D \ U`. So `Q_{DD}` is block triangular for the indicator of
`U`, and so is its inverse, the conditional covariance; its entries from `a` to `B` vanish. The
local and pairwise properties follow from the global one for every law.

## Main definitions

* `SimpleGraph.IsGMRFPrecision G Q`: `Q` is positive definite and `Q_{ij} ≠ 0` for `i ≠ j` exactly
  when `i` and `j` are adjacent in `G`.

## Main results

* `SimpleGraph.isPairwiseMarkovLaw_gaussianLaw_inv_iff`: `N(μ, Q⁻¹)` is pairwise Markov for `G`
  exactly when `Q` vanishes off the edges of `G`.
* `SimpleGraph.isGlobalMarkovLaw_gaussianLaw_inv`: if `Q` vanishes off the edges of `G`, then
  `N(μ, Q⁻¹)` is globally Markov for `G`, with no positivity assumption.
* `SimpleGraph.gaussianLaw_markov_tfae`: the four conditions are equivalent.
* `SimpleGraph.IsGMRFPrecision.isGlobalMarkovLaw_and_le`: a GMRF is globally Markov for its graph,
  which is its least pairwise Markov graph.

The route follows `MSSS/Lattice/GaussianMarkov.lean` (`gaussianLaw_markov_tfae`,
`globalMarkov_of_precisionZeros`) of B. Braams, `lean-MSSS`,
<https://github.com/bjbraams/lean-MSSS>, with blocks indexed by finite sets and the block-inverse
step taken from Mathlib's block triangular matrices.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Definition 2.1, pp. 21-22, and Theorem 2.4, p. 24.
* H. Rue and L. Held, Discrete spatial variation, chapter 12 of A. E. Gelfand, P. J. Diggle,
  M. Fuentes and P. Guttorp (eds.), *Handbook of Spatial Statistics*, CRC Press, 2010,
  Definition 12.1, p. 173, and Theorem 12.3, p. 175.
* A. Bulinski and E. Spodarev, Introduction to random fields, chapter 9 of E. Spodarev (ed.),
  *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in Mathematics 2068,
  Springer, 2013, Theorem 9.5, p. 303.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace SimpleGraph

variable {ι : Type*} (G : SimpleGraph ι) {Q : Matrix ι ι ℝ}

/-- `Q` is a **GMRF precision** for `G` (Rue-Held, Definition 2.1): it is positive definite, and
for `i ≠ j` the entry `Q_{ij}` is nonzero exactly when `i` and `j` are adjacent in `G`. -/
def IsGMRFPrecision (Q : Matrix ι ι ℝ) : Prop :=
  Q.PosDef ∧ ∀ i j, i ≠ j → (Q i j ≠ 0 ↔ G.Adj i j)

variable {G} in
/-- The definition of `IsGMRFPrecision`, unfolded. -/
theorem isGMRFPrecision_iff :
    G.IsGMRFPrecision Q ↔ Q.PosDef ∧ ∀ i j, i ≠ j → (Q i j ≠ 0 ↔ G.Adj i j) :=
  Iff.rfl

variable {G} in
/-- A GMRF precision is positive definite. -/
theorem IsGMRFPrecision.posDef (hQ : G.IsGMRFPrecision Q) : Q.PosDef :=
  hQ.1

variable {G} in
/-- Off the diagonal, a GMRF precision for `G` is nonzero exactly on the edges of `G`. -/
theorem IsGMRFPrecision.apply_ne_zero_iff (hQ : G.IsGMRFPrecision Q) {i j : ι} (hij : i ≠ j) :
    Q i j ≠ 0 ↔ G.Adj i j :=
  hQ.2 i j hij

variable [Fintype ι] [DecidableEq ι]

/-- **Zero precision entries are the pairwise Markov property** (Rue-Held, Theorem 2.4). For `Q`
positive definite, `N(μ, Q⁻¹)` is pairwise Markov for `G` exactly when `Q_{ij} = 0` for every
non-adjacent pair `i ≠ j`. -/
theorem isPairwiseMarkovLaw_gaussianLaw_inv_iff (μ : ι → ℝ) (hQ : Q.PosDef) :
    G.IsPairwiseMarkovLaw (gaussianLaw μ Q⁻¹) ↔ ∀ i j, i ≠ j → ¬G.Adj i j → Q i j = 0 := by
  rw [isPairwiseMarkovLaw_def]
  refine forall₄_congr fun i j hij _ ↦ ?_
  rw [condIndepFun_gaussianLaw_blocks_iff μ hQ (by simp) (by simp)]
  -- the block off `{i, j}ᶜ` is `{i, j}`, where the inverse vanishes off the diagonal exactly
  -- when `Q_{ij}` does
  have key := (hQ.submatrix Subtype.val_injective).inv_apply_eq_zero_iff_of_eq_or_eq
    (⟨i, by simp⟩ : ↥({i, j}ᶜᶜ : Finset ι)) ⟨j, by simp⟩ fun c ↦ by
      have hc := c.property
      simp only [compl_compl, mem_insert, mem_singleton] at hc
      exact hc.imp (fun h ↦ Subtype.ext h) fun h ↦ Subtype.ext h
  rw [Matrix.submatrix_apply] at key
  refine ⟨fun h ↦ key.1 (h i (mem_singleton_self i) j (mem_singleton_self j)),
    fun h a ha b hb ↦ ?_⟩
  obtain rfl := mem_singleton.1 ha
  obtain rfl := mem_singleton.1 hb
  exact key.2 h

/-- **Zero precision entries give the global Markov property** (Rue-Held, Theorem 2.4). If
`Q_{ij} = 0` for every non-adjacent pair `i ≠ j`, then `N(μ, Q⁻¹)` is globally Markov for `G`.
No positivity is needed: for `Q` not positive definite the law is the point mass at `μ`. -/
theorem isGlobalMarkovLaw_gaussianLaw_inv (μ : ι → ℝ)
    (hzero : ∀ i j, i ≠ j → ¬G.Adj i j → Q i j = 0) :
    G.IsGlobalMarkovLaw (gaussianLaw μ Q⁻¹) := by
  classical
  by_cases hQ : ¬Q.PosDef
  · -- the law is the point mass at `μ`, under which every block is almost surely constant
    refine isGlobalMarkovLaw_def.2 fun A B _ _ _ _ _ ↦ ?_
    refine (condIndepFun_const_left (A.restrict μ) B.restrict).congr ?_ .rfl
    rw [gaussianLaw_inv_of_not_posDef μ hQ, Filter.EventuallyEq, ae_dirac_eq,
      Filter.eventually_pure]
  rw [not_not] at hQ
  refine isGlobalMarkovLaw_def.2 fun A B S _ hAS hBS hsep ↦ ?_
  refine (condIndepFun_gaussianLaw_blocks_iff μ hQ hAS hBS).2 fun a ha b hb ↦ ?_
  set M : Matrix ↥Sᶜ ↥Sᶜ ℝ := Q.submatrix ((↑) : ↥Sᶜ → ι) ((↑) : ↥Sᶜ → ι)
  set a' : ↥Sᶜ := ⟨a, mem_compl.2 (Finset.disjoint_left.1 hAS ha)⟩
  set b' : ↥Sᶜ := ⟨b, mem_compl.2 (Finset.disjoint_left.1 hBS hb)⟩
  -- the graph `G` restricted to the vertices off `S`, and its walks as walks of `G`
  let H : SimpleGraph ↥Sᶜ := G.comap (↑)
  let f : H →g G := ⟨(↑), fun h ↦ h⟩
  -- the indicator of the vertices off `S` reachable from `a`
  let β : ↥Sᶜ → ℕ := fun u ↦ if H.Reachable a' u then 1 else 0
  have hb' : ¬H.Reachable a' b' := fun ⟨w⟩ ↦ by
    obtain ⟨v, hv, hvS⟩ := hsep.exists_mem_support ha hb (w.map f)
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨u, -, rfl⟩ := hv
    exact (mem_compl.1 u.property) hvS
  -- `M` has no entry from a vertex reachable from `a` to one that is not
  have htri : M.BlockTriangular β := fun u v huv ↦ by
    have hu : H.Reachable a' u := by
      by_contra h
      simp [β, h] at huv
    have hv : ¬H.Reachable a' v := fun h ↦ by simp [β, hu, h] at huv
    have hne : (u : ι) ≠ v := fun h ↦ hv (Subtype.ext h ▸ hu)
    simp only [M, Matrix.submatrix_apply]
    exact hzero u v hne fun hadj ↦ hv (hu.trans (Adj.reachable (G := H) hadj))
  have : Invertible M := (hQ.submatrix (Subtype.val_injective (p := (· ∈ Sᶜ)))).isUnit.invertible
  refine Matrix.blockTriangular_inv_of_blockTriangular htri ?_
  simp [β, hb']

/-- **The Markov properties of a Gaussian law** (Rue-Held, Theorem 2.4). For `Q` positive definite
and any graph `G`, the following are equivalent: `Q_{ij} = 0` for every non-adjacent pair `i ≠ j`;
`N(μ, Q⁻¹)` is pairwise Markov for `G`; locally Markov; globally Markov. -/
theorem gaussianLaw_markov_tfae [DecidableRel G.Adj] (μ : ι → ℝ) (hQ : Q.PosDef) :
    List.TFAE [∀ i j, i ≠ j → ¬G.Adj i j → Q i j = 0,
      G.IsPairwiseMarkovLaw (gaussianLaw μ Q⁻¹), G.IsLocalMarkovLaw (gaussianLaw μ Q⁻¹),
      G.IsGlobalMarkovLaw (gaussianLaw μ Q⁻¹)] := by
  tfae_have 1 ↔ 2 := (G.isPairwiseMarkovLaw_gaussianLaw_inv_iff μ hQ).symm
  tfae_have 1 → 4 := G.isGlobalMarkovLaw_gaussianLaw_inv μ
  tfae_have 4 → 3 := IsGlobalMarkovLaw.isLocalMarkovLaw
  tfae_have 3 → 2 := IsLocalMarkovLaw.isPairwiseMarkovLaw
  tfae_finish

variable {G} in
/-- **A GMRF is globally Markov for its graph, and its graph is the least pairwise Markov graph**
(Rue-Held, Definition 2.1 and Theorem 2.4). If `Q` is a GMRF precision for `G`, then
`N(μ, Q⁻¹)` is globally Markov for `G`, and every graph `G'` for which it is pairwise Markov
contains `G`. -/
theorem IsGMRFPrecision.isGlobalMarkovLaw_and_le (hQ : G.IsGMRFPrecision Q) (μ : ι → ℝ) :
    G.IsGlobalMarkovLaw (gaussianLaw μ Q⁻¹) ∧
      ∀ G' : SimpleGraph ι, G'.IsPairwiseMarkovLaw (gaussianLaw μ Q⁻¹) → G ≤ G' := by
  refine ⟨G.isGlobalMarkovLaw_gaussianLaw_inv μ fun i j hij hadj ↦ ?_,
    fun G' hG' i j hadj ↦ ?_⟩
  · exact not_not.1 (mt (hQ.apply_ne_zero_iff hij).1 hadj)
  · by_contra h
    exact (hQ.apply_ne_zero_iff hadj.ne).2 hadj
      ((G'.isPairwiseMarkovLaw_gaussianLaw_inv_iff μ hQ.posDef).1 hG' i j hadj.ne h)

end SimpleGraph
