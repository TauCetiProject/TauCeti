/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Independence.DependencyGraph
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.RandomSums.Symmetry

/-!
# Checks for dependency graphs

Two checks of `TauCeti.Probability.IsDependencyGraph` and of the variable model
`TauCeti.Probability.isDependencyGraph_of_measurable`.

* **Pairwise independence is not enough.** Let `ε 0, ε 1, ε 2` be independent Rademacher signs and
  let `pairProduct ε i` be the product of the two signs other than `ε i`. The three products are
  pairwise independent (`pairwise_indepFun_pairProduct`), but their product is `1`
  almost surely (`ae_prod_pairProduct_eq_one`), so the singletons `{i}` are not a dependency graph
  (`not_isDependencyGraph_pairProduct`). The variable model gives the complete graph, because any
  two of the index pairs `{1, 2}`, `{2, 0}`, `{0, 1}` meet (`isDependencyGraph_pairProduct`).
* **A variable that reads nothing.** In the variable model, an index `i` with `vbl i = ∅` has a
  constant `X i`, and its neighbourhood is `{i}`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.DependencyGraph

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section PairProduct

variable {ε : Fin 3 → Ω → ℝ}

/-- The product of the two signs other than `ε i`, for `i : Fin 3`. -/
def pairProduct (ε : Fin 3 → Ω → ℝ) (i : Fin 3) (ω : Ω) : ℝ :=
  ε (i + 1) ω * ε (i + 2) ω

/-- Unfolding `pairProduct`. -/
@[simp] theorem pairProduct_apply (i : Fin 3) (ω : Ω) :
    pairProduct ε i ω = ε (i + 1) ω * ε (i + 2) ω :=
  (rfl)

/-- For three distinct indices, `pairProduct ε i` is the product of the signs `ε k` and `ε j`. -/
private theorem pairProduct_eq_mul {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    pairProduct ε i = fun ω ↦ ε k ω * ε j ω := by
  have h : (i + 1 = k ∧ i + 2 = j) ∨ (i + 1 = j ∧ i + 2 = k) := by lia
  ext ω
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [pairProduct_apply, h₁, h₂, mul_comm]

/-- **The three products are pairwise independent.** The products with indices `i ≠ j` are
`ε k ε j` and `ε k ε i`, and multiplying the independent signs `ε j`, `ε i` by the independent
sign `ε k` does not change their joint law. -/
theorem pairwise_indepFun_pairProduct (hε : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) rademacherMeasure P) :
    Pairwise fun i j ↦ IndepFun (pairProduct ε i) (pairProduct ε j) P := by
  intro i j hij
  obtain ⟨k, hik, hjk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by decide +revert
  have hm (l : Fin 3) : AEMeasurable (ε l) P := (hlaw l).aemeasurable
  let X : Fin 2 → Ω → ℝ := fun a ↦ ε (![j, i] a)
  have hX : iIndepFun X P := hε.precomp (g := ![j, i]) (by
    rw [Matrix.injective_pair_iff_ne]; exact hij.symm)
  have hU : IndepFun (fun ω (_ : Fin 2) ↦ ε k ω) (fun ω a ↦ X a ω) P := by
    refine (hε.indepFun_finset₀ {k} {i, j} (by simp [hik.symm, hjk.symm]) hm).comp
      (φ := fun (z : ({k} : Finset (Fin 3)) → ℝ) (_ : Fin 2) ↦ z ⟨k, by simp⟩)
      (ψ := fun (z : ({i, j} : Finset (Fin 3)) → ℝ) (a : Fin 2) ↦
        z ⟨![j, i] a, by fin_cases a <;> simp⟩) (by fun_prop) (by fun_prop)
  have hd := hX.randomize_joint (𝕜 := ℝ)
    (fun a ↦ symmetricLaw_real_iff.2 ⟨hm _, by rw [(hlaw _).map_eq]; infer_instance⟩) hU
    (fun _ ↦ hm k) fun _ ↦ (hlaw k).ae_norm_eq_one_of_rademacherMeasure
  have h := (hX.of_identDistrib hd.symm).indepFun (zero_ne_one (α := Fin 2))
  rw [pairProduct_eq_mul hij hik hjk, pairProduct_eq_mul hij.symm hjk hik]
  simpa [X] using h

/-- The product of the three products is `1` almost surely, since each sign occurs twice. -/
theorem ae_prod_pairProduct_eq_one (hlaw : ∀ k, HasLaw (ε k) rademacherMeasure P) :
    ∀ᵐ ω ∂P, ∏ i, pairProduct ε i ω = 1 := by
  filter_upwards [ae_all_iff.2 fun k ↦ (hlaw k).ae_sq_eq_one_of_rademacherMeasure] with ω h
  calc ∏ i, pairProduct ε i ω = ∏ i, ε i ω ^ 2 := by
        simp only [Fin.prod_univ_three, pairProduct_apply, Fin.isValue, zero_add, Fin.reduceAdd]
        ring
    _ = 1 := by simp [h]

/-- **Pairwise independence does not make the singletons a dependency graph.** The subfamilies
with index sets `{0, 1}` and `{2}` are not independent, because the product of the first two
products is the third, while each has mean zero. The signs themselves need only be pairwise
independent. -/
theorem not_isDependencyGraph_pairProduct (hε : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hlaw : ∀ k, HasLaw (ε k) rademacherMeasure P) :
    ¬ IsDependencyGraph P (pairProduct ε) fun i ↦ {i} := by
  intro hN
  have := (hlaw 0).isProbabilityMeasure
  have hind : IndepFun (fun ω ↦ pairProduct ε 0 ω * pairProduct ε 1 ω) (pairProduct ε 2) P :=
    (hN.indepFun {0, 1} {2} (by simp)).comp
      (φ := fun z : ({0, 1} : Finset (Fin 3)) → ℝ ↦ z ⟨0, by simp⟩ * z ⟨1, by simp⟩)
      (ψ := fun z : ({2} : Finset (Fin 3)) → ℝ ↦ z ⟨2, by simp⟩) (by fun_prop) (by fun_prop)
  have hm (i : Fin 3) : AEStronglyMeasurable (pairProduct ε i) P :=
    ((hlaw _).aemeasurable.mul (hlaw _).aemeasurable).aestronglyMeasurable
  have hmul := hind.integral_fun_mul_eq_mul_integral ((hm 0).mul (hm 1)) (hm 2)
  have h1 : ∫ ω, pairProduct ε 0 ω * pairProduct ε 1 ω * pairProduct ε 2 ω ∂P = 1 := by
    refine integral_eq_const ((ae_prod_pairProduct_eq_one hlaw).mono fun ω h ↦ ?_)
    rwa [Fin.prod_univ_three] at h
  have h2 : ∫ ω, pairProduct ε 2 ω ∂P = 0 := by
    have hne : (2 + 1 : Fin 3) ≠ 2 + 2 := by decide
    simp only [pairProduct_apply]
    rw [(hε hne).integral_fun_mul_eq_mul_integral (hlaw _).aemeasurable.aestronglyMeasurable
      (hlaw _).aemeasurable.aestronglyMeasurable, (hlaw _).integral_rademacherMeasure, zero_mul]
  rw [h1, h2, mul_zero] at hmul
  exact one_ne_zero hmul

/-- **The variable model gives the complete graph.** Each product reads two of the three signs, and
any two such pairs of signs meet. -/
theorem isDependencyGraph_pairProduct (hε : iIndepFun ε P) (hm : ∀ k, AEMeasurable (ε k) P) :
    IsDependencyGraph P (pairProduct ε) fun _ ↦ Finset.univ := by
  -- the variable model for measurable representatives `Z k` of the signs
  let Z : Fin 3 → Ω → ℝ := fun k ↦ (hm k).mk (ε k)
  have hZ : iIndepFun Z P := (iIndepFun_congr fun k ↦ (hm k).ae_eq_mk).1 hε
  refine IsDependencyGraph.congr (X := pairProduct Z) ?_ fun i ↦
    ((hm (i + 1)).ae_eq_mk.symm.mul (hm (i + 2)).ae_eq_mk.symm)
  have h := isDependencyGraph_of_measurable Z (fun k ↦ (hm k).measurable_mk) hZ
    (fun i : Fin 3 ↦ {i + 1, i + 2}) (pairProduct Z) fun i ↦ ?_
  · convert h using 2 with i
    decide +revert
  · have hS (v : Fin 3) (hv : v ∈ ({i + 1, i + 2} : Finset (Fin 3))) :=
      measurable_blockSigma_of_mem (Z := Z) (Finset.mem_coe.2 hv)
    have h := (hS (i + 1) (by simp)).mul (hS (i + 2) (by simp))
    rwa [blockSigma_def] at h

end PairProduct

/-- **A variable that reads nothing.** If no variable `Y v` is available to `X i`, that is
`vbl i = ∅`, then `X i` is constant and its neighbourhood in the variable model is `{i}`. -/
example {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V] {β : V → Type*}
    [∀ v, MeasurableSpace (β v)] (Y : ∀ v, Ω → β v) (vbl : ι → Finset V) {X : ι → Ω → ℝ} {i : ι}
    (hX : Measurable[⨆ v ∈ vbl i, MeasurableSpace.comap (Y v) inferInstance] (X i))
    (hi : vbl i = ∅) :
    (∃ c, X i = fun _ ↦ c) ∧
      insert i (Finset.univ.filter fun j ↦ ¬ Disjoint (vbl i) (vbl j)) = {i} := by
  refine ⟨eq_const_of_measurable_bot (hX.mono ?_ le_rfl), by simp [hi]⟩
  simp [hi]

end TauCeti.Examples.DependencyGraph
