/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Ray
public import TauCeti.Geometry.MeasureTheory.Varifold.Current.Basic
public import TauCeti.Geometry.MeasureTheory.Varifold.LineVarifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Regular
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.LinearAlgebra.Ray
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.NormedSpace
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# Checks for the regular and the singular set of a varifold

* **Lines.** The varifold of a line, with any constant multiplicity, for instance `1/2`, is regular
  at every point (`TauCeti.Examples.VarifoldRegular.regularSet_smul_lineVarifold`): regularity of
  the support ignores the multiplicity.
* **Two crossing lines** through `0` have singular set `{0}`, for every class `r ≥ 1`
  (`TauCeti.Examples.VarifoldRegular.singularSet_crossingLines`).
* **The triple junction**, three half-lines from `0` in directions `a`, `b` and `-(a + b)`, has
  singular set `{0}`, for every class `r ≥ 1`
  (`TauCeti.Examples.VarifoldRegular.singularSet_tripleJunction`).
* **The classes differ.** The varifold `v(Σ, 1)` on an open `W ⊆ ℝ²`, for `Σ` the graph of
  `t ↦ |t|^{3/2}`, is `C^1`-regular at every point of its support
  (`TauCeti.Examples.VarifoldRegular.regularSet_one_powGraphVarifold`). If `0 ∈ W`, for instance for
  `W = ℝ²` or `W = (-1, 1) × ℝ`, then `0` is not `C^2`-regular
  (`TauCeti.Examples.VarifoldRegular.zero_mem_singularSet_two_powGraphVarifold`).
-/

open Euclidean Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff ENNReal Manifold

public noncomputable section

namespace TauCeti.Examples.VarifoldRegular

/-! ### Lines and half-lines -/

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ∞ω} {a b : E}

/-- The third direction `-(a + b)` of a triple junction does not vanish. -/
private theorem neg_add_ne_zero_of_linearIndependent (hab : LinearIndependent ℝ ![a, b]) :
    -(a + b) ≠ 0 := by
  intro h
  have h' : (1 : ℝ) • a + (1 : ℝ) • b = 0 := by simpa only [one_smul] using neg_eq_zero.1 h
  exact one_ne_zero (LinearIndependent.pair_iff.1 hab 1 1 h').1

/-- **The triple junction**: the three half-lines from `0` in directions `a`, `b` and `-(a + b)`,
for linearly independent `a` and `b`, form a set that is singular exactly at `0`. -/
theorem singularLocus_tripleJunction (hr : 1 ≤ r) (hab : LinearIndependent ℝ ![a, b]) :
    singularLocus 𝓘(ℝ, E) r 1 (⋃ i, ray (![a, b, -(a + b)] i)) = {0} := by
  have ha : a ≠ 0 := hab.ne_zero 0
  have hb : b ≠ 0 := hab.ne_zero 1
  have hc : -(a + b) ≠ 0 := neg_add_ne_zero_of_linearIndependent hab
  have h1 : ¬ SameRay ℝ a b := fun h ↦ by
    obtain ⟨s, t, hs, -, h⟩ := h.exists_pos ha hb
    exact hs.ne' (LinearIndependent.pair_iff.1 hab s (-t) (by rw [h]; module)).1
  have h2 : ¬ SameRay ℝ a (-(a + b)) := fun h ↦ by
    obtain ⟨s, t, -, ht, h⟩ := h.exists_pos ha hc
    exact ht.ne' (LinearIndependent.pair_iff.1 hab (s + t) t (by rw [add_smul, h]; module)).2
  have h3 : ¬ SameRay ℝ b (-(a + b)) := fun h ↦ by
    obtain ⟨s, t, -, ht, h⟩ := h.exists_pos hb hc
    exact ht.ne' (LinearIndependent.pair_iff.1 hab t (s + t) (by rw [add_smul, h]; module)).1
  refine singularLocus_iUnion_ray hr (fun i j hij ↦ ?_) (i := 0) (j := 1) hab
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | assumption
      | exact fun h ↦ h1 h.symm
      | exact fun h ↦ h2 h.symm
      | exact fun h ↦ h3 h.symm

end Lines

section LineVarifolds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r : ℕ∞ω} {a b u : E}

/-- The support of the weight of the varifold of the line `ℝu` through `0` is this line. -/
private theorem support_weight_lineVarifold_zero (u : E) (P : grassmannian ℝ E 1) :
    (weight (lineVarifold 0 u P)).support = (ℝ ∙ u : Set E) := by
  simp only [support_weight_lineVarifold, zero_add, Submodule.span_singleton_eq_range]

/-- **Regularity of the support ignores the multiplicity**: a line with a constant multiplicity
`c ≠ 0`, for instance `c = 1/2`, is regular at each of its points, for every class `r`. -/
theorem regularSet_smul_lineVarifold (hu : u ≠ 0) (P : grassmannian ℝ E 1) {c : ℝ≥0∞}
    (hc : c ≠ 0) : regularSet r (c • lineVarifold 0 u P) = (ℝ ∙ u : Set E) := by
  ext x
  rw [regularSet_smul hc, mem_regularSet, support_weight_lineVarifold_zero]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ x, ?_⟩⟩
  exact isEmbeddedSubmanifoldAt_span_singleton hu r h

/-- **Two crossing lines**: the varifold of two lines through `0` with positive constant
multiplicities `c` and `d` is singular exactly at `0`, for every class `r ≥ 1`. -/
theorem singularSet_crossingLines (hr : 1 ≤ r) (hab : LinearIndependent ℝ ![a, b])
    (P Q : grassmannian ℝ E 1) {c d : ℝ≥0∞} (hc : c ≠ 0) (hd : d ≠ 0) :
    singularSet r (c • lineVarifold 0 a P + d • lineVarifold 0 b Q) = {0} := by
  rw [singularSet_def, weight_add, weight_smul, weight_smul, Measure.support_add,
    Measure.support_smul_measure _ _ hc, Measure.support_smul_measure _ _ hd,
    support_weight_lineVarifold_zero, support_weight_lineVarifold_zero, Opens.coe_top,
    inter_univ]
  exact singularLocus_span_union_span hr hab

/-- The support of the weight of the varifold of the half-line from `0` in the direction `u` is this
half-line. -/
private theorem support_weight_rayVarifold_zero (u : E) (P : grassmannian ℝ E 1) :
    (weight (rayVarifold 0 u P)).support = ray u := by
  simp only [support_weight_rayVarifold, zero_add, ray_def]

/-- **The triple junction**: the varifold of the three half-lines from `0` in directions `a`, `b`
and `-(a + b)`, for linearly independent `a` and `b`, is singular exactly at `0`, for every class
`r ≥ 1`. -/
theorem singularSet_tripleJunction (hr : 1 ≤ r) (hab : LinearIndependent ℝ ![a, b])
    (P : Fin 3 → grassmannian ℝ E 1) :
    singularSet r
      (rayVarifold 0 a (P 0) + rayVarifold 0 b (P 1) + rayVarifold 0 (-(a + b)) (P 2)) = {0} := by
  rw [singularSet_def, weight_add, weight_add, Measure.support_add, Measure.support_add,
    support_weight_rayVarifold_zero, support_weight_rayVarifold_zero,
    support_weight_rayVarifold_zero, Opens.coe_top, inter_univ,
    ← singularLocus_tripleJunction hr hab]
  congr 1
  ext x
  simp [Fin.exists_fin_succ, or_assoc]

end LineVarifolds

/-! ### The graph of `|t|^{3/2}` -/

/-- The graph `{(|t|^{3/2}, t)}` in `ℝ²`. -/
def powGraph : Set (WithLp 2 (ℝ × ℝ)) :=
  {y | y.fst = ‖y.snd‖ ^ (3 / 2 : ℝ)}

theorem mem_powGraph {y : WithLp 2 (ℝ × ℝ)} : y ∈ powGraph ↔ y.fst = ‖y.snd‖ ^ (3 / 2 : ℝ) :=
  Iff.rfl

/-- The function `t ↦ |t|^{3/2}` is of class `C^1`. -/
private theorem contDiff_abs_rpow : ContDiff ℝ 1 fun t : ℝ ↦ ‖t‖ ^ (3 / 2 : ℝ) :=
  contDiff_norm_rpow (by norm_num)

/-- The graph of `|t|^{3/2}` is a `C^1` curve. -/
theorem isEmbeddedSubmanifoldAt_powGraph (x : WithLp 2 (ℝ × ℝ)) :
    IsEmbeddedSubmanifoldAt 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 1 1 powGraph x := by
  -- Exchanging the coordinates identifies `powGraph` with the graph `{(t, |t|^{3/2})}` in `ℝ × ℝ`.
  let e : WithLp 2 (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  have he : e ⁻¹' {p | p.2 = ‖p.1‖ ^ (3 / 2 : ℝ)} = powGraph := by
    ext y
    simp [e, mem_powGraph]
  exact he ▸ (contDiff_abs_rpow.isEmbeddedSubmanifoldAt_graph (by simp)
    (e x)).preimage_continuousLinearEquiv e

/-- Along a `C^2` curve in the graph of `|t|^{3/2}` that starts at `0`, the height is `O(s^2)`, and
its derivative at `0` vanishes. -/
private theorem fst_eq_zero_and_isBigO_of_mem_powGraph {γ : ℝ → WithLp 2 (ℝ × ℝ)}
    {v : WithLp 2 (ℝ × ℝ)} (h0 : γ 0 = 0) (hγ : ContDiffAt ℝ 2 γ 0) (hγv : HasDerivAt γ v 0)
    (hγA : ∀ᶠ s in 𝓝 0, γ s ∈ powGraph) :
    v.fst = 0 ∧ (fun s ↦ (γ s).fst) =O[𝓝 0] fun s ↦ s ^ 2 := by
  have hy : HasDerivAt (fun s ↦ (γ s).fst) v.fst 0 :=
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγv
  have hy0 : (γ 0).fst = 0 := by simp [h0]
  -- The height is nonnegative, so its derivative at `0` vanishes.
  have hmin : IsLocalMin (fun s ↦ (γ s).fst) 0 := by
    filter_upwards [hγA] with s hs
    rw [hy0, mem_powGraph.1 hs]
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hv : v.fst = 0 := hmin.hasDerivAt_eq_zero hy
  refine ⟨hv, ?_⟩
  -- So the Taylor polynomial of order one of the height vanishes.
  have hT (s : ℝ) : taylorWithinEval (fun s ↦ (γ s).fst) 1 univ 0 s = 0 := by
    simp [taylorWithinEval_succ, hy.deriv, hv, hy0]
  have hC : ContDiffWithinAt ℝ ((1 : ℕ) + 1) (fun s ↦ (γ s).fst) univ 0 :=
    (((WithLp.fstL 2 ℝ ℝ ℝ).contDiff.contDiffAt.comp 0 hγ).of_le (by norm_num)).contDiffWithinAt
  simpa only [hT, sub_zero, nhdsWithin_univ, one_add_one_eq_two] using taylor_isBigO convex_univ hC

/-- The graph of `|t|^{3/2}` is not a `C^2` curve near `0`. -/
theorem not_isEmbeddedSubmanifoldAt_two_powGraph :
    ¬ IsEmbeddedSubmanifoldAt 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 1 powGraph 0 := by
  -- Along a `C^2` curve `γ = (y, t)` in the graph with `t'(0) ≠ 0`, the function
  -- `y(s) = |t(s)|^{3/2}` would be `O(s^2)`.
  intro h
  obtain ⟨T, hT, -, hcurve⟩ := h.exists_tangentSpace one_le_two (by simp [mem_powGraph])
  have : Nontrivial T := (rank_pos_iff_nontrivial (R := ℝ)).1 (by simp [hT])
  obtain ⟨⟨v, hvT⟩, hv⟩ := exists_ne (0 : T)
  obtain ⟨γ, h0, hγ, hγv, hγA⟩ := hcurve v hvT
  obtain ⟨hv1, hO⟩ := fst_eq_zero_and_isBigO_of_mem_powGraph h0 hγ hγv hγA
  have hv2 : v.snd ≠ 0 := fun h ↦ hv (Subtype.ext ((WithLp.ext_iff 2).2 (Prod.ext hv1 h)))
  have ht : HasDerivAt (fun s ↦ (γ s).snd) v.snd 0 :=
    (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγv
  obtain ⟨C, hC⟩ := hO.bound
  -- `y(s) / s^{3/2}` tends to `|t'(0)|^{3/2}` and to `0`.
  have hlim : Tendsto (fun s ↦ ‖s⁻¹ • (γ s).snd‖ ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (‖v.snd‖ ^ (3 / 2 : ℝ))) := by
    refine Tendsto.rpow_const ?_ (.inr (by norm_num))
    have := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (ht.hasDerivWithinAt (s := Ioi 0))
    simpa [slope_fun_def, h0] using this.norm
  have hlim0 : Tendsto (fun s : ℝ ↦ C * s ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ ↦ C * s ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 (C * 0 ^ (1 / 2 : ℝ))) :=
      (Real.continuousAt_rpow_const 0 _ (.inr (by norm_num))).const_mul C
    simpa using this.mono_left nhdsWithin_le_nhds
  have hle : ‖v.snd‖ ^ (3 / 2 : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto hlim hlim0 ?_
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hγA.filter_mono nhdsWithin_le_nhds] with s hs hs0 hsA
    have hs0' : 0 < s := mem_Ioi.1 hs0
    have hpos : 0 < s ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hs0' _
    have hsq : s ^ 2 = s ^ (1 / 2 : ℝ) * s ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hs0', ← Real.rpow_natCast]
      norm_num
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0'.le,
      Real.mul_rpow (inv_nonneg.2 hs0'.le) (norm_nonneg _), Real.inv_rpow hs0'.le,
      ← mem_powGraph.1 hsA, inv_mul_le_iff₀ hpos]
    calc (γ s).fst ≤ C * ‖s ^ 2‖ := (le_abs_self _).trans hs
      _ = s ^ (3 / 2 : ℝ) * (C * s ^ (1 / 2 : ℝ)) := by
        rw [Real.norm_of_nonneg (sq_nonneg s), hsq]
        ring
  exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hv2) _).not_ge hle

/-- The vector `(φ'(t), 1)` tangent to the graph of `φ(t) = |t|^{3/2}` at the point over `t`, as a
frame of one vector. -/
def powGraphFrame (y : WithLp 2 (ℝ × ℝ)) (_ : Fin 1) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (deriv (fun t : ℝ ↦ ‖t‖ ^ (3 / 2 : ℝ)) y.snd, 1)

private theorem measurable_powGraphFrame : Measurable powGraphFrame :=
  .of_eval fun _ ↦ (WithLp.measurable_toLp 2 _).comp <|
    ((measurable_deriv _).comp (WithLp.sndL 2 ℝ ℝ ℝ).measurable).prodMk measurable_const

private theorem linearIndependent_powGraphFrame (y : WithLp 2 (ℝ × ℝ)) :
    LinearIndependent ℝ (powGraphFrame y) :=
  linearIndependent_unique_iff.2 fun h ↦ one_ne_zero (congrArg WithLp.snd h)

/-- The varifold `v(Σ ∩ W, 1)` of the part of the graph `Σ` of `|t|^{3/2}` in an open `W ⊆ ℝ²`: the
length measure of `Σ`, each point carrying the tangent line of `Σ`. -/
def powGraphVarifold (W : Opens (WithLp 2 (ℝ × ℝ))) :
    Measure (W × grassmannian ℝ (WithLp 2 (ℝ × ℝ)) 1) :=
  Distribution.frameVarifold ((μHE[1].restrict powGraph).comap ((↑) : W → WithLp 2 (ℝ × ℝ)))
    powGraphFrame

variable (W : Opens (WithLp 2 (ℝ × ℝ)))

/-- The weight of the varifold of the graph is its length measure. -/
theorem weight_powGraphVarifold :
    weight (powGraphVarifold W) = (μHE[1].restrict powGraph).restrict W := by
  rw [powGraphVarifold, Distribution.weight_frameVarifold _ measurable_powGraphFrame
    (.of_forall fun y ↦ linearIndependent_powGraphFrame y)]
  exact map_comap_subtypeVal W.isOpen.measurableSet _

/-- In `W`, the support of the weight of the varifold of the graph is the graph. -/
theorem support_weight_powGraphVarifold_inter :
    (weight (powGraphVarifold W)).support ∩ W = powGraph ∩ W := by
  have h := contDiff_abs_rpow.continuous.support_restrict_range_normalGraphEmbedding
  rw [range_normalGraphEmbedding, Module.finrank_self] at h
  rw [weight_powGraphVarifold, Measure.support_restrict_inter_of_isOpen _ W.isOpen]
  exact congrArg (· ∩ (W : Set _)) h

/-- **The classes differ, `C^1`**: the varifold of the graph of `|t|^{3/2}` is `C^1`-regular at
every point of the graph. -/
theorem regularSet_one_powGraphVarifold : regularSet 1 (powGraphVarifold W) = powGraph ∩ W := by
  rw [regularSet_def, support_weight_powGraphVarifold_inter, regularLocus_inter_of_isOpen W.isOpen]
  congr 1
  ext x
  simp [isEmbeddedSubmanifoldAt_powGraph x]

variable {W}

/-- **The classes differ, `C^2`**: the varifold of the graph of `|t|^{3/2}` is not `C^2`-regular
at `0`. -/
theorem zero_mem_singularSet_two_powGraphVarifold (h0 : 0 ∈ W) :
    0 ∈ singularSet 2 (powGraphVarifold W) := by
  rw [singularSet_def, support_weight_powGraphVarifold_inter,
    singularLocus_inter_of_isOpen W.isOpen]
  exact ⟨mem_singularLocus.2 ⟨by simp [mem_powGraph], not_isEmbeddedSubmanifoldAt_two_powGraph⟩, h0⟩

end TauCeti.Examples.VarifoldRegular
