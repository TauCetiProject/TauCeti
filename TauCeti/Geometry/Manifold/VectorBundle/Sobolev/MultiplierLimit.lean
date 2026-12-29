/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Bounded multipliers tending to one on `Lᵖ` sections

Let `V → M` be a real vector bundle over a compact manifold, with a finite bundle atlas `A`, and let
`1 ≤ p < ∞`. If continuous functions `φ n : M → ℝ` are uniformly bounded and converge to `1` off a
null set of `M` (`TauCeti.IsNullSet`), along a countably generated filter in `n`, then `φ n • s → s`
in the space `W^{0,p}(V)` of `Lᵖ` sections, for every continuous section `s`
(`TauCeti.SobolevSection.tendsto_ofContMDiffSection_zero_of_eq_smul`). In every chart this is the
dominated convergence theorem.

## Main results

* `TauCeti.SobolevSection.tendsto_ofContMDiffSection_zero_of_eq_smul`: bounded multipliers tending
  to `1` off a null set tend to the identity on continuous sections in `Lᵖ`.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace TauCeti

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [IsManifold 𝓘(ℝ, E) (0 : ℕ) M] [ContMDiffVectorBundle (0 : ℕ) F V 𝓘(ℝ, E)]

/-- **Multipliers tending to one.** Let `φ n` be continuous functions on `M`, uniformly bounded, and
converging to `1` off a null set `Z` along a countably generated filter `l`. For a continuous
section `s` and `1 ≤ p < ∞`, the sections `t n = φ n • s` converge to `s` along `l` in the space of
`Lᵖ` sections. -/
theorem SobolevSection.tendsto_ofContMDiffSection_zero_of_eq_smul (hp : p ≠ ⊤) {κ : Type*}
    {l : Filter κ} [l.IsCountablyGenerated] {φ : κ → M → ℝ} (hφ : ∀ n, Continuous (φ n)) {C : ℝ}
    (hC : ∀ n x, ‖φ n x‖ ≤ C) {Z : Set M} (hZ : IsNullSet 𝓘(ℝ, E) Z)
    (hlim : ∀ x ∉ Z, Tendsto (fun n ↦ φ n x) l (𝓝 1)) {s : Cₛ^(0 : ℕ)⟮𝓘(ℝ, E); F, V⟯}
    {t : κ → Cₛ^(0 : ℕ)⟮𝓘(ℝ, E); F, V⟯} (ht : ∀ n x, t n x = φ n x • s x) :
    Tendsto (fun n ↦ ofContMDiffSection A μ p 0 (t n)) l
      (𝓝 (ofContMDiffSection A μ p 0 s)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
    (congrArg norm (map_sub _ _ _).symm).trans_le (norm_ofContMDiffSection_le A μ p 0 (t n - s)))
      ?_)
  simp only [zero_add, Finset.sum_range_one]
  suffices H : ∀ (i : Fin A.n) (j : Fin (finrank ℝ F)), Tendsto (fun n ↦ lpNorm
      (iteratedFDeriv ℝ 0 fun y ↦ (finBasis ℝ F).coord j (A.coord i (t n - s : Cₛ^(0 : ℕ)⟮𝓘(ℝ, E);
        F, V⟯) y)) p (μ.restrict (A.image i))) l (𝓝 0) by
    have h := tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ H i j
    simp only [Finset.sum_const_zero] at h
    exact h
  intro i j
  -- The `j`th component `g` of the reading of `s` in chart `i` is an `Lᵖ` function.
  set g : E → ℝ := fun y ↦ (finBasis ℝ F).coord j (A.coord i s y)
  have hG : MemLp (A.coord i s) p (μ.restrict (A.image i)) :=
    ((Lp.memLp _).mono_measure le_rfl).ae_eq (chartValueL_ofContMDiffSection_ae A μ p 0 s i)
  have hg : MemLp g p (μ.restrict (A.image i)) :=
    (LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)).comp_memLp' hG
  -- The multipliers, read in chart `i`, tend to `1` almost everywhere.
  have hnull : μ ((A.chart i) '' (Z ∩ (A.chart i).source)) = 0 := by
    simpa using hZ.chartwise (A.center i) μ
  have key := tendsto_eLpNorm_smul_sub_of_ae_tendsto_one hp hg
    (c := fun n y ↦ φ n ((A.chart i).symm y)) (l := l) (C := C)
    (.of_forall fun n ↦ ((hφ n).comp_continuousOn (A.continuousOn_chart_symm i)
      ).aestronglyMeasurable (A.image i).isOpen.measurableSet)
    (.of_forall fun n ↦ .of_forall fun y ↦ hC n _) (by
      filter_upwards [ae_restrict_mem (A.image i).isOpen.measurableSet,
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)] with y hy hyZ
      obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
      have hxs := A.dom_subset_chart_source i hx
      rw [(A.chart i).left_inv hxs]
      exact hlim _ fun h ↦ hyZ ⟨x, ⟨h, hxs⟩, rfl⟩)
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp key
  rw [ENNReal.toReal_zero] at h0
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ le_of_eq_of_le ?_ le_rfl) h0
  rw [lpNorm_iteratedFDeriv_zero, ← toReal_eLpNorm, Function.comp_apply]
  congr 1
  refine eLpNorm_congr_ae ((ae_restrict_iff' (A.image i).isOpen.measurableSet).2
    (.of_forall fun y hy ↦ ?_))
  have hts : ⇑(t n) = fun x ↦ φ n x • s x := funext (ht n)
  simp only [ContMDiffSection.coe_sub, A.coord_sub i _ _ hy, map_sub, Pi.sub_apply, g]
  rw [hts, A.coord_fun_smul i _ _ hy, map_smul]

end TauCeti
