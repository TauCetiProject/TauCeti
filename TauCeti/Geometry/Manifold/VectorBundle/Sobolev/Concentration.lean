/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.Wkp.Concentration
import TauCeti.Analysis.Sobolev.Wkp.Extension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Concentrating bumps in Sobolev sections and the critical embedding

Let `M` be a manifold without boundary modelled on a real inner product space `E` of dimension
`n ≥ 1`, let `V → M` be a real vector bundle with nonzero finite-dimensional model fibre `F`, and
let `A` be a finite bundle atlas, so that `M` is compact. In the critical case `k = n`, `p = 1` of
the Sobolev embedding, every element of `W^{n,1}(V)` has a continuous representative
(`TauCeti.SobolevSection.existsUnique_continuous_ae_eq_coord_of_finrank_le`), while for `k > n`
the embedding of `W^{k,1}(V)` into continuous sections is compact by the Rellich–Kondrachov
theorem (Adams–Fournier, Theorem 6.3). This file shows that
compactness fails in the critical case: the unit ball of `W^{n,1}(V)` is not relatively compact for
the uniform norm, already for elements concentrated in an arbitrarily small open set read in one
chart.

The example is the Euclidean concentrating bump
(`TauCeti.Wkp.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_iteratedFDeriv_sub`): test functions
`u_j` in the unit ball of `W^{n+l,1}` of a small ball, whose `l`-th derivatives are pairwise
uniformly separated. Read in chart `i` and multiplied by a unit vector `b` of the model fibre, they
are the chart data of elements `w_j` of `W^{n+l,1}(V)` vanishing off a fixed closed subset of the
domain of chart `i`. Extension by zero from that chart is a continuous linear map
(`TauCeti.SobolevSection.extendByZeroL`, applied through
`TauCeti.SobolevSection.exists_forall_norm_le_and_chartValueL_ae_eq`), so the `w_j` are bounded in
`W^{n+l,1}(V)`, while the `l`-th derivatives of their chart readings `u_j b` stay uniformly
separated
(`TauCeti.SobolevSection.exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub_of_hasExtensionByZero`).
At `l = 0`, no continuous linear map from `W^{n,1}(V)` to bounded continuous functions that reads
the chart data of chart `i` on an open set is a compact operator
(`TauCeti.SobolevSection.not_isCompactOperator_of_ae_eq_chartValueL_of_hasExtensionByZero`).

Both statements assume that extension by zero from one chart is available at the order in question
(`TauCeti.SobolevSection.HasExtensionByZero`). For smooth bundles over Hausdorff smooth manifolds
it is, in every dimension (`TauCeti.SobolevSection.hasExtensionByZero`), and supplying it
discharges this hypothesis of both statements for smooth bundles over compact Hausdorff smooth
manifolds with finite bundle atlases. Over surfaces it is also available for bundles and
manifolds of class `C^{2+l}` (`TauCeti.SobolevSection.hasExtensionByZero_of_le`), so on a compact
`C²` surface the critical embedding `W^{2,1}(V) → C⁰` is not compact
(`TauCeti.SobolevSection.exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub`,
`TauCeti.SobolevSection.not_isCompactOperator_of_ae_eq_chartValueL`).

## Main results

* `TauCeti.SobolevSection.exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub_of_hasExtensionByZero`:
  a bounded sequence in `W^{n+l,1}(V)` whose chart readings are smooth and have pairwise uniformly
  separated `l`-th derivatives on a given open set.
* `TauCeti.SobolevSection.not_isCompactOperator_of_ae_eq_chartValueL_of_hasExtensionByZero`: the
  critical map `W^{n,1}(V) → C⁰`, read in a chart, is not compact.
* `TauCeti.SobolevSection.exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub`,
  `TauCeti.SobolevSection.not_isCompactOperator_of_ae_eq_chartValueL`: the same over surfaces,
  without the extension-by-zero assumption.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003,
  Theorem 4.12 (the critical embedding `W^{n,1} → C⁰`) and Theorem 6.3 together with the remarks
  following it (compactness requires a strict margin).
-/

public section

noncomputable section

universe u

open MeasureTheory Set TopologicalSpace Metric Module Bundle
open scoped Manifold ContDiff Distributions ENNReal BoundedContinuousFunction

namespace TauCeti

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ}

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-! ### Concentrating bumps -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The separation of the Euclidean concentrating bumps, read in a chart: if the `l`-th
derivatives of two functions supported in a set `K` are a distance at least `c > 0` apart at some
point, then that point lies in `K`, and the `l`-th derivatives of their products with a unit
vector `b` are a distance at least `c` apart there. -/
private theorem mem_and_le_norm_iteratedFDeriv_smul_sub {l : ℕ} {u u' : E → ℝ}
    (hu : ContDiff ℝ l u) (hu' : ContDiff ℝ l u') {K : Set E} (huK : tsupport u ⊆ K)
    (huK' : tsupport u' ⊆ K) {c : ℝ} (hc : 0 < c) {b : F} (hb : ‖b‖ = 1) {x : E}
    (hx : c ≤ ‖iteratedFDeriv ℝ l u x - iteratedFDeriv ℝ l u' x‖) :
    x ∈ K ∧ c ≤ ‖iteratedFDeriv ℝ l (fun y ↦ u y • b) x -
      iteratedFDeriv ℝ l (fun y ↦ u' y • b) x‖ := by
  refine ⟨by_contra fun hxK ↦ ?_, ?_⟩
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxK (huK (tsupport_iteratedFDeriv_subset l h)),
      image_eq_zero_of_notMem_tsupport fun h ↦ hxK (huK' (tsupport_iteratedFDeriv_subset l h)),
      sub_zero, norm_zero] at hx
    exact hx.not_gt hc
  · -- Multiplying by the unit vector `b` does not change the distance between the derivatives.
    have he : (fun y ↦ u y • b) - (fun y ↦ u' y • b) = fun y ↦ (u - u') y • b := by
      ext y
      simp [sub_smul]
    have hsmul {v : E → ℝ} (hv : ContDiff ℝ l v) : ContDiff ℝ l fun y ↦ v y • b :=
      hv.smul contDiff_const
    rwa [← iteratedFDeriv_sub_apply (hsmul hu).contDiffAt (hsmul hu').contDiffAt, he,
      (hu.sub hu').contDiffAt.norm_iteratedFDeriv_smul_const (f := u - u'), hb, mul_one,
      iteratedFDeriv_sub_apply hu.contDiffAt hu'.contDiffAt]

/-- **Concentrating bumps in Sobolev sections.** Let `M` have dimension `n ≥ 1` and `V` a nonzero
model fibre, let `l` be an order of differentiation, and assume extension by zero from one chart at
order `n + l`. For every nonempty open set `U` inside the image of a chart `i` there are a bounded
sequence `w_j` in `W^{n+l,1}(V)` and a constant `c > 0` such that the chart-`i` readings of the
`w_j` are smooth functions `g_j`, the `l`-th derivatives of any two of which are at distance at
least `c` at some point of `U`. So the critical embedding of `W^{n+l,1}(V)` into `C^l` sections
maps a bounded set to a set that is not relatively compact. -/
theorem exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub_of_hasExtensionByZero [Nontrivial E]
    [Nontrivial F] (l : ℕ) (h : HasExtensionByZero A μ 1 (finrank ℝ E + l)) (i : Fin A.n)
    {U : Set E} (hU : IsOpen U) (hUi : U ⊆ A.image i) (hUne : U.Nonempty) :
    ∃ (w : ℕ → SobolevSection A μ 1 (finrank ℝ E + l)) (g : ℕ → E → F) (C c : ℝ), 0 < c ∧
      (∀ j, ‖w j‖ ≤ C) ∧ (∀ j, ContDiff ℝ ∞ (g j)) ∧
      (∀ j, A.sectionChartData.chartValueL μ 1 (finrank ℝ E + l) i (w j)
        =ᵐ[μ.restrict (A.image i)] g j) ∧
      ∀ j j', j ≠ j' → ∃ y ∈ U, c ≤ ‖iteratedFDeriv ℝ l (g j) y - iteratedFDeriv ℝ l (g j') y‖ := by
  -- A closed ball `K` in `U`, and the Euclidean concentrating bumps `u j` on its interior `B`.
  obtain ⟨y₀, hy₀⟩ := hUne
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU y₀ hy₀
  set K := closedBall y₀ (ε / 2)
  have hKU : K ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  let B : Opens E := ⟨ball y₀ (ε / 2), isOpen_ball⟩
  have hBi : B ≤ A.image i := ball_subset_closedBall.trans (hKU.trans hUi)
  have hsuppK (φ : 𝓓(B, ℝ)) : tsupport φ ⊆ K := φ.tsupport_subset.trans ball_subset_closedBall
  have hcd (φ : 𝓓(B, ℝ)) : ContDiff ℝ l φ := φ.contDiff.of_le (by exact_mod_cast le_top)
  obtain ⟨u, c, hc, hu, hsep⟩ :=
    Wkp.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_iteratedFDeriv_sub (mu := μ) (Omega := B)
      ⟨y₀, mem_ball_self (half_pos hε)⟩ l
  -- The bumps, read in chart `i` and multiplied by a unit vector `b`, extend by zero.
  obtain ⟨b, hb⟩ := exists_norm_eq F zero_le_one
  obtain ⟨C, hC0, hC⟩ := exists_forall_norm_le_and_chartValueL_ae_eq h isClosed_closedBall
    (hKU.trans hUi) b
  have hψ (j : ℕ) : ⇑(TestFunction.monoCLM ℝ (u j) : 𝓓(A.image i, ℝ)) = u j :=
    TestFunction.coe_monoCLM_of_le le_rfl hBi (u j)
  choose w hw hwg using fun j ↦ hC (TestFunction.monoCLM ℝ (u j)) (by rw [hψ]; exact hsuppK _)
  refine ⟨w, fun j y ↦ u j y • b, C, c, hc, fun j ↦ ?_,
    fun j ↦ (u j).contDiff.smul contDiff_const, fun j ↦ by simpa only [hψ] using hwg j,
    fun j j' hjj' ↦ ?_⟩
  · -- The extension by zero preserves the bound `‖u j‖_{W^{n+l,1}} ≤ 1`.
    refine (hw j).trans (mul_le_of_le_one_right hC0 ?_)
    rw [Wkp.norm_ofTestFunctionₗ_monoCLM hBi]
    exact hu j
  · obtain ⟨x, hx⟩ := hsep j j' hjj'
    obtain ⟨hxK, hxc⟩ := mem_and_le_norm_iteratedFDeriv_smul_sub (hcd (u j)) (hcd (u j'))
      (hsuppK (u j)) (hsuppK (u j')) hc hb hx
    exact ⟨x, hKU hxK, hxc⟩

/-- **The critical embedding `W^{n,1}(V) → C⁰` is not compact.** Let `M` have dimension `n ≥ 1`
and `V` a nonzero model fibre, and assume extension by zero from one chart at order `n`. For a
nonempty open set `U` inside the image of a chart `i`, no continuous linear map from `W^{n,1}(V)`
to bounded continuous functions that agrees on `U` with the chart-`i` data of every element is a
compact operator. -/
theorem not_isCompactOperator_of_ae_eq_chartValueL_of_hasExtensionByZero [Nontrivial E]
    [Nontrivial F] (h : HasExtensionByZero A μ 1 (finrank ℝ E)) {i : Fin A.n} {U : Set E}
    (hU : IsOpen U) (hUi : U ⊆ A.image i) (hUne : U.Nonempty)
    (T : SobolevSection A μ 1 (finrank ℝ E) →L[ℝ] E →ᵇ F)
    (hT : ∀ w, (T w : E → F) =ᵐ[μ.restrict U]
      A.sectionChartData.chartValueL μ 1 (finrank ℝ E) i w) :
    ¬ IsCompactOperator T := by
  intro hK
  obtain ⟨w, g, C, c, hc, hw, hg, hwg, hsep⟩ :=
    exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub_of_hasExtensionByZero 0 h i hU hUi hUne
  obtain ⟨j, j', hjj', hlt⟩ := hK.exists_dist_lt_of_norm_le hw hc
  obtain ⟨y, hyU, hy⟩ := hsep j j' hjj'.ne
  -- At order `0` the separation of the derivatives is the separation of the values.
  have hg0 (j : ℕ) : ContDiff ℝ 0 (g j) := (hg j).of_le (by exact_mod_cast le_top)
  rw [← iteratedFDeriv_sub_apply (hg0 j).contDiffAt (hg0 j').contDiffAt, norm_iteratedFDeriv_zero,
    Pi.sub_apply] at hy
  -- On `U`, the continuous functions `T (w j)` and `g j` agree almost everywhere, hence everywhere.
  have hTg (j : ℕ) : EqOn (T (w j)) (g j) U :=
    Measure.eqOn_open_of_ae_eq ((hT (w j)).trans (ae_restrict_of_ae_restrict_of_subset hUi (hwg j)))
      hU (T (w j)).continuous.continuousOn (hg j).continuous.continuousOn
  have hdist := BoundedContinuousFunction.dist_coe_le_dist (f := T (w j)) (g := T (w j')) y
  rw [hTg j hyU, hTg j' hyU, dist_eq_norm] at hdist
  exact (hy.trans hdist).not_gt hlt

/-! ### Surfaces -/

section Planar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas ℂ M F V} {n : WithTop ℕ∞} [IsManifold 𝓘(ℝ, ℂ) n M]
  [ContMDiffVectorBundle n F V 𝓘(ℝ, ℂ)]

/-- Over a `C^{2+l}` surface, extension by zero from one chart holds at the order `2 + l`. -/
private theorem hasExtensionByZero_finrank_add {l : ℕ} (hn : 2 + (l : WithTop ℕ∞) ≤ n) :
    HasExtensionByZero A volume 1 (finrank ℝ ℂ + l) :=
  hasExtensionByZero_of_le (zero_lt_two.trans_le (le_self_add.trans hn)).ne'
    (by rw [Complex.finrank_real_complex]; exact_mod_cast hn)

/-- **Concentrating bumps in Sobolev sections over a surface.** For a `C^{2+l}` bundle with nonzero
model fibre over a compact `C^{2+l}` surface, and a nonempty open set `U` inside the image of a
chart `i`, there are a bounded sequence `w_j` in `W^{2+l,1}(V)` and a constant `c > 0` such that
the chart-`i` readings of the `w_j` are smooth functions, the `l`-th derivatives of any two of which
are at distance at least `c` at some point of `U`. -/
theorem exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub [Nontrivial F] (l : ℕ)
    (hn : 2 + (l : WithTop ℕ∞) ≤ n) (i : Fin A.n) {U : Set ℂ} (hU : IsOpen U)
    (hUi : U ⊆ A.image i) (hUne : U.Nonempty) :
    ∃ (w : ℕ → SobolevSection A volume 1 (finrank ℝ ℂ + l)) (g : ℕ → ℂ → F) (C c : ℝ), 0 < c ∧
      (∀ j, ‖w j‖ ≤ C) ∧ (∀ j, ContDiff ℝ ∞ (g j)) ∧
      (∀ j, A.sectionChartData.chartValueL volume 1 (finrank ℝ ℂ + l) i (w j)
        =ᵐ[volume.restrict (A.image i)] g j) ∧
      ∀ j j', j ≠ j' → ∃ y ∈ U, c ≤ ‖iteratedFDeriv ℝ l (g j) y - iteratedFDeriv ℝ l (g j') y‖ :=
  have : IsManifold 𝓘(ℝ, ℂ) 1 M := IsManifold.of_le (one_le_two.trans (le_self_add.trans hn))
  exists_seq_norm_le_and_le_norm_iteratedFDeriv_sub_of_hasExtensionByZero l
    (hasExtensionByZero_finrank_add hn) i hU hUi hUne

/-- **The critical embedding `W^{2,1}(V) → C⁰` over a surface is not compact.** For a `C²` bundle
with nonzero model fibre over a compact `C²` surface, and a nonempty open set `U` inside the image
of a chart `i`, no continuous linear map from `W^{2,1}(V)` to bounded continuous functions that
agrees on `U` with the chart-`i` data of every element is a compact operator. -/
theorem not_isCompactOperator_of_ae_eq_chartValueL [Nontrivial F] (hn : 2 ≤ n)
    {i : Fin A.n} {U : Set ℂ} (hU : IsOpen U) (hUi : U ⊆ A.image i) (hUne : U.Nonempty)
    (T : SobolevSection A volume 1 (finrank ℝ ℂ) →L[ℝ] ℂ →ᵇ F)
    (hT : ∀ w, (T w : ℂ → F) =ᵐ[volume.restrict U]
      A.sectionChartData.chartValueL volume 1 (finrank ℝ ℂ) i w) :
    ¬ IsCompactOperator T :=
  have : IsManifold 𝓘(ℝ, ℂ) 1 M := IsManifold.of_le (one_le_two.trans hn)
  not_isCompactOperator_of_ae_eq_chartValueL_of_hasExtensionByZero
    (hasExtensionByZero_finrank_add (l := 0) (by simpa using hn)) hU hUi hUne T hT

end Planar

end SobolevSection

end TauCeti
