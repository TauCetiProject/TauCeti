/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Coordinate.Basic
public import TauCeti.Probability.GraphicalModel.MarkovLaw
import TauCeti.LinearAlgebra.Matrix.Block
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

The zeros of `Q` and the pairwise property agree by
`TauCeti.Probability.condIndepFun_iff_precision_eq_zero`: the restriction to `{i}` and the
coordinate `x_i` generate the same σ-algebra. For the global property, let `S` separate `A` from
`B` and use the criterion `TauCeti.Probability.condIndepFun_gaussianLaw_blocks_iff`. Given `x_S`,
the coordinates off `S` are Gaussian with precision `Q_{DD}`, `D = Sᶜ`; for `a ∈ A` the vertices
of `D` reachable from `a` in `G` restricted to `D` form a set `U` that contains no vertex of `B`,
and `Q_{DD}` has no entry from `U` to `D \ U`. So `Q_{DD}` is block triangular for the indicator
of `U`, and so is its inverse, the conditional covariance; its entries from `a` to `B` vanish. The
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
step given by `Matrix.inv_apply_eq_zero_of_notMem_of_mem`.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.2 and Definition 2.1, pp. 21–22, and Theorem 2.4, p. 24.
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

/-- **Zero precision entries are the pairwise Markov property** (Rue-Held, Theorem 2.2). For `Q`
positive definite, `N(μ, Q⁻¹)` is pairwise Markov for `G` exactly when `Q_{ij} = 0` for every
non-adjacent pair `i ≠ j`. -/
theorem isPairwiseMarkovLaw_gaussianLaw_inv_iff (μ : ι → ℝ) (hQ : Q.PosDef) :
    G.IsPairwiseMarkovLaw (gaussianLaw μ Q⁻¹) ↔ ∀ i j, i ≠ j → ¬G.Adj i j → Q i j = 0 := by
  rw [isPairwiseMarkovLaw_def]
  refine forall₄_congr fun i j _ _ ↦ ?_
  -- the restriction to `{k}` and the evaluation at `k` generate the same σ-algebra
  have hσ (k : ι) : MeasurableSpace.pi.comap (({k} : Finset ι).restrict (π := fun _ ↦ ℝ)) =
      Real.measurableSpace.comap fun x ↦ x k := by
    rw [← TauCeti.MeasureTheory.cylinderEvents_coe_eq_comap_restrict (X := fun _ ↦ ℝ),
      coe_singleton, cylinderEvents, _root_.iSup_singleton]
  rw [← condIndepFun_iff_precision_eq_zero μ hQ i j, compl_eq_univ_sdiff,
    condIndepFun_iff_condIndep, condIndepFun_iff_condIndep, hσ, hσ]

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
    rw [gaussianLaw_inv_of_not_posDef μ hQ]
    exact (ae_eq_dirac (A.restrict (π := fun _ ↦ ℝ))).symm
  rw [not_not] at hQ
  refine isGlobalMarkovLaw_def.2 fun A B S _ hAS hBS hsep ↦ ?_
  refine (condIndepFun_gaussianLaw_blocks_iff μ hQ hAS hBS).2 fun a ha b hb ↦ ?_
  set M : Matrix ↥Sᶜ ↥Sᶜ ℝ := Q.submatrix ((↑) : ↥Sᶜ → ι) ((↑) : ↥Sᶜ → ι)
  set a' : ↥Sᶜ := ⟨a, mem_compl.2 (Finset.disjoint_left.1 hAS ha)⟩
  set b' : ↥Sᶜ := ⟨b, mem_compl.2 (Finset.disjoint_left.1 hBS hb)⟩
  -- the graph `G` restricted to the vertices off `S`, where `b` is not reachable from `a`
  let H : SimpleGraph ↥Sᶜ := G.comap (↑)
  have hb' : ¬H.Reachable a' b' := by
    have h := isVertexSetSeparator_iff_not_reachable.1 hsep a ha b hb
    rw [← Finset.coe_compl] at h
    exact h a'.property b'.property
  -- `M` has no entry from a vertex reachable from `a` to one that is not
  refine M.inv_apply_eq_zero_of_notMem_of_mem (s := {v | ¬H.Reachable a' v}) ?_
    (not_not.2 .rfl) hb'
  intro u v hu hv
  have hu : H.Reachable a' u := not_not.1 hu
  have hne : (u : ι) ≠ v := fun h ↦ hv (Subtype.ext h ▸ hu)
  simp only [M, Matrix.submatrix_apply]
  exact hzero u v hne fun hadj ↦ hv (hu.trans (Adj.reachable (G := H) hadj))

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
