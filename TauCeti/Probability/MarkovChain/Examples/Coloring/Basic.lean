/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.SimpleGraph.Coloring.AllowedColors
public import TauCeti.Probability.Kernel.Glauber
import TauCeti.Combinatorics.SimpleGraph.Coloring.Degeneracy
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Kernel.Invariance

/-!
# Glauber dynamics for graph colorings

Let `G` be a simple graph on a finite vertex type `V`. A `q`-coloring is any map
`x : V → Fin q`; it is proper when adjacent vertices get different colors. The colors allowed at
a vertex `w` of `x` are those carried by no neighbor of `w` (`SimpleGraph.allowedColors`, from
`TauCeti.Combinatorics.SimpleGraph.Coloring.AllowedColors`).

The **Glauber dynamics for colorings** (`SimpleGraph.coloringGlauber`) runs on all colorings,
proper or not. From `x` it chooses a vertex `w` uniformly and recolors it with a uniformly chosen
allowed color, keeping `x` when no color is allowed. With at least one vertex it is a Markov
kernel, and with more colors than the maximum degree the fallback never occurs.

The chain never leaves the proper colorings: the allowed colors at `w` of a proper coloring are
exactly the colors that keep it proper when given to `w`. On a proper coloring the chain is
therefore the Glauber dynamics `MeasureTheory.Measure.glauber` of the uniform law on the proper
colorings, since conditioning that law on the colorings that agree with `x` off `w` gives the
uniform law on those obtained by recoloring `w` with an allowed color. As the Glauber dynamics
satisfies detailed balance for its target, the coloring dynamics satisfies detailed balance with
respect to the uniform law on the proper colorings, which is therefore stationary; with more
colors than the maximum degree, proper colorings exist and this law is a probability measure. Its
mixing
time is bounded in `TauCeti.Probability.MarkovChain.Examples.Coloring.Mixing`.

## Main definitions

* `SimpleGraph.coloringGlauber`: the Glauber dynamics for `q`-colorings.

## Main statements

* `SimpleGraph.isMarkovKernel_coloringGlauber`: with at least one vertex, the dynamics is a
  Markov kernel.
* `SimpleGraph.ae_coloringGlauber_ne_of_adj`: from a proper coloring, the next coloring is almost
  surely proper.
* `SimpleGraph.coloringGlauber_apply_eq_glauber`: on a proper coloring, the dynamics agrees with
  the Glauber dynamics of the uniform law on the proper colorings.
* `SimpleGraph.isReversible_coloringGlauber`, `SimpleGraph.invariant_coloringGlauber`: the
  uniform law on the proper colorings satisfies detailed balance, and is stationary.
* `SimpleGraph.isProbabilityMeasure_uniformOn_of_maxDegree_lt`: with more colors than the maximum
  degree, the uniform law on the proper colorings is a probability measure.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 3.3.1.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

/-- With more colors than the maximum degree, proper colorings exist, so the uniform law on the
proper colorings is a probability measure. -/
theorem isProbabilityMeasure_uniformOn_of_maxDegree_lt [MeasurableSpace (V → Fin q)]
    [MeasurableSingletonClass (V → Fin q)] (hq : G.maxDegree < q) :
    IsProbabilityMeasure (uniformOn {y : V → Fin q | ∀ ⦃u w⦄, G.Adj u w → y u ≠ y w}) := by
  obtain ⟨C⟩ := G.colorable_maxDegree_add_one.mono hq
  exact isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨C, fun _ _ h ↦ C.valid h⟩

variable [DecidableEq V]

variable (G q) in
/-- The **Glauber dynamics for `q`-colorings** of `G`, on all colorings: a uniformly chosen
vertex `w` is recolored with a uniformly chosen color allowed at `w`, and the coloring is kept
when no color is allowed. -/
noncomputable def coloringGlauber [MeasurableSpace (V → Fin q)]
    [MeasurableSingletonClass (V → Fin q)] : Kernel (V → Fin q) (V → Fin q) :=
  Kernel.ofFunOfCountable fun x ↦ (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ w,
    if (G.allowedColors x w).Nonempty then
      (uniformOn (G.allowedColors x w : Set (Fin q))).map (Function.update x w)
    else Measure.dirac x

variable [MeasurableSpace (V → Fin q)] [MeasurableSingletonClass (V → Fin q)]

/-- The row of the coloring dynamics at `x` averages over the vertices `w` the law of `x`
recolored at `w` with a uniform allowed color, with the point mass at `x` when no color is
allowed. -/
theorem coloringGlauber_apply (x : V → Fin q) :
    G.coloringGlauber q x = (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ w,
      if (G.allowedColors x w).Nonempty then
        (uniformOn (G.allowedColors x w : Set (Fin q))).map (Function.update x w)
      else Measure.dirac x := (rfl)

/-- With more colors than the maximum degree, every vertex has an allowed color, so the dynamics
always recolors the chosen vertex. -/
theorem coloringGlauber_apply_of_maxDegree_lt (hq : G.maxDegree < q) (x : V → Fin q) :
    G.coloringGlauber q x = (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ w,
      (uniformOn (G.allowedColors x w : Set (Fin q))).map (Function.update x w) := by
  simp only [coloringGlauber_apply, allowedColors_nonempty x
    ((G.degree_le_maxDegree _).trans_lt (hq.trans_eq (Fintype.card_fin q).symm)), ↓reduceIte]

/-- With at least one vertex, the coloring dynamics is a Markov kernel. -/
instance isMarkovKernel_coloringGlauber [Nonempty V] : IsMarkovKernel (G.coloringGlauber q) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hrow (w : V) : (if (G.allowedColors x w).Nonempty then
      (uniformOn (G.allowedColors x w : Set (Fin q))).map (Function.update x w)
      else Measure.dirac x) Set.univ = 1 := by
    split_ifs with h
    · have := isProbabilityMeasure_uniformOn (G.allowedColors x w).finite_toSet (coe_nonempty.2 h)
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
      exact measure_univ
    · exact measure_univ
  rw [coloringGlauber_apply, smul_apply, _root_.sum_apply]
  simp only [hrow, sum_const, card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- From a proper coloring, the coloring dynamics almost surely moves to a proper coloring. -/
theorem ae_coloringGlauber_ne_of_adj {x : V → Fin q} (hx : ∀ ⦃u w⦄, G.Adj u w → x u ≠ x w) :
    ∀ᵐ y ∂G.coloringGlauber q x, ∀ ⦃u w⦄, G.Adj u w → y u ≠ y w := by
  rw [ae_iff, coloringGlauber_apply, smul_apply, _root_.sum_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun w _ ↦ ?_)
  split_ifs with hA
  · -- Recoloring `w` with an allowed color keeps the coloring proper.
    rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet,
      uniformOn_eq_zero_iff (G.allowedColors x w).finite_toSet]
    ext c
    simp only [Set.mem_inter_iff, mem_coe, Set.mem_preimage, Set.mem_ofPred_eq,
      mem_allowedColors_iff_forall_adj_update_ne hx, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]
    exact fun h ↦ h
  · exact (dirac_eq_zero_iff_notMem (Set.toFinite _).measurableSet).2 fun h ↦ h hx

/-- On a proper coloring, the coloring dynamics is the Glauber dynamics of the uniform law on the
proper colorings. -/
theorem coloringGlauber_apply_eq_glauber {x : V → Fin q}
    (hx : ∀ ⦃u w⦄, G.Adj u w → x u ≠ x w) :
    G.coloringGlauber q x =
      (uniformOn {y : V → Fin q | ∀ ⦃u w⦄, G.Adj u w → y u ≠ y w}).glauber x := by
  set P := {y : V → Fin q | ∀ ⦃u w⦄, G.Adj u w → y u ≠ y w}
  rw [coloringGlauber_apply, Measure.glauber_apply]
  congr 1
  refine sum_congr rfl fun w _ ↦ ?_
  set B := ({w}ᶜ : Set V).pi fun u ↦ {x u}
  have hxA : x w ∈ G.allowedColors x w := mem_allowedColors.2 fun u hu ↦ (hx hu).symm
  have hxB : x ∈ P ∩ B := ⟨hx, fun u _ ↦ rfl⟩
  have hB : uniformOn P B ≠ 0 := by
    rw [ne_eq, uniformOn_eq_zero_iff (Set.toFinite P)]
    exact Set.ne_empty_iff_nonempty.2 ⟨x, hxB⟩
  rw [ite_eq_left ⟨_, hxA⟩, ite_eq_right hB]
  -- Recoloring `w` maps the allowed colors bijectively onto the proper colorings that agree with
  -- `x` off `w`, and conditioning the uniform law on `P` to `B` gives the uniform law on `P ∩ B`.
  have hbij : Set.BijOn (Function.update x w) (G.allowedColors x w : Set (Fin q)) (P ∩ B) := by
    have hy (y : V → Fin q) (hy : y ∈ B) : Function.update x w (y w) = y :=
      Function.update_eq_iff.2 ⟨rfl, fun u hu ↦ (hy u hu).symm⟩
    refine ⟨fun c hc ↦ ⟨(mem_allowedColors_iff_forall_adj_update_ne hx).1 hc, fun u hu ↦ ?_⟩,
      (Function.update_injective x w).injOn, fun y hyPB ↦ ⟨y w, ?_, hy y hyPB.2⟩⟩
    · exact Function.update_of_ne hu c x
    · exact (mem_allowedColors_iff_forall_adj_update_ne hx).2 (by rw [hy y hyPB.2]; exact hyPB.1)
  rw [hbij.map_uniformOn, uniformOn, uniformOn,
    cond_cond_eq_cond_inter' (Set.toFinite P).measurableSet (Set.toFinite B).measurableSet
      (by simp)]

/-- The coloring dynamics satisfies detailed balance with respect to the uniform law on the
proper colorings. -/
theorem isReversible_coloringGlauber :
    (G.coloringGlauber q).IsReversible
      (uniformOn {y : V → Fin q | ∀ ⦃u w⦄, G.Adj u w → y u ≠ y w}) := by
  set P := {y : V → Fin q | ∀ ⦃u w⦄, G.Adj u w → y u ≠ y w}
  -- From a proper coloring the chain never reaches an improper one.
  have hzero {x y : V → Fin q} (hx : x ∈ P) (hy : y ∉ P) : G.coloringGlauber q x {y} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.2 hy) (ae_iff.1 (ae_coloringGlauber_ne_of_adj hx))
  have hπ {y : V → Fin q} (hy : y ∉ P) : uniformOn P {y} = 0 := by
    rw [uniformOn_eq_zero_iff (Set.toFinite P), Set.inter_singleton_eq_empty.2 hy]
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
  · -- Between proper colorings the chain is the Glauber dynamics of the uniform law on them.
    rw [coloringGlauber_apply_eq_glauber hx, coloringGlauber_apply_eq_glauber hy]
    exact Kernel.isReversible_iff_singleton.1 (Measure.isReversible_glauber _) x y
  · rw [hzero hx hy, hπ hy, mul_zero, zero_mul]
  · rw [hzero hy hx, hπ hx, mul_zero, zero_mul]
  · rw [hπ hx, hπ hy, zero_mul, zero_mul]

/-- With at least one vertex, the uniform law on the proper colorings is stationary for the
coloring dynamics. -/
theorem invariant_coloringGlauber [Nonempty V] :
    (G.coloringGlauber q).Invariant
      (uniformOn {y : V → Fin q | ∀ ⦃u w⦄, G.Adj u w → y u ≠ y w}) :=
  isReversible_coloringGlauber.invariant

end SimpleGraph
