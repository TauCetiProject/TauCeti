/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CountableSeminorms
public import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Finite-atlas `C^k` norms

Let `M` be a manifold and `k` a natural number. A *finite chart atlas with compact coordinate
pieces* is a finite family of points `c i` together with compact subsets `K i` of the extended
chart targets at `c i`, such that every point of `M` has coordinates in the relative interior of
some `K i`. Its `C^k` seminorm on vector-valued maps is the maximum over `i` of the compact chart
seminorms `ContMDiffMap.chartCkSeminorm (c i) (K i) k`, that is, the largest coordinate
derivative of order at most `k` on the pieces `K i`.

This seminorm is a norm (`ContMDiffMap.finiteAtlasSeminorm_eq_zero_iff`). On `C^k` maps it
generates the weak Whitney topology (`ContMDiffMap.withSeminorms_finiteAtlasSeminorm`), and
two finite atlases whose relative interiors cover the manifold give equivalent norms
(`ContMDiffMap.exists_finiteAtlasSeminorm_le`). A compact
manifold modelled on a locally compact space has such an atlas
(`TauCeti.exists_finite_compact_chart_cover`), so its space of vector-valued `C^k`
maps is a normable space (`ContMDiffMap.isNormableSpace_of_compactSpace`). These are the finite-jet
norms on which Banach-space methods such as the Sard–Smale theorem are applied to spaces of `C^k`
functions on compact manifolds.

The atlas may include boundary and corner charts: derivatives are taken within the extended chart
targets and interiors are relative to them. The coefficient space is an arbitrary normed space.

## Main definitions

* `ContMDiffMap.finiteAtlasSeminorm`: the `C^k` seminorm of a finite chart atlas with compact
  coordinate pieces.

## Main results

* `ContMDiffMap.exists_chartCkSeminorm_le_finiteAtlasSeminorm`: every compact chart `C^k`
  seminorm is bounded by a multiple of the finite-atlas seminorm.
* `ContMDiffMap.exists_finiteAtlasSeminorm_le`: the seminorm of any finite atlas is bounded by
  a multiple of that of a covering atlas; so any two covering atlases give equivalent norms.
* `ContMDiffMap.exists_norm_iteratedFDeriv_extChartAt_symm_le_chartCkSeminorm` and
  `ContMDiffMap.exists_norm_iteratedFDeriv_extChartAt_symm_le`: on a boundaryless manifold
  modelled on a locally compact space, near each point of a chart target, a compact chart seminorm
  and hence the finite-atlas seminorm bound the coordinate derivatives of order at most `k`.
* `ContMDiffMap.norm_apply_le_finiteAtlasSeminorm`: the finite-atlas seminorm bounds every value.
* `ContMDiffMap.finiteAtlasSeminorm_eq_zero_iff`: the finite-atlas seminorm is a norm.
* `ContMDiffMap.withSeminorms_finiteAtlasSeminorm`: it generates the weak Whitney topology on
  `C^k` maps.
* `ContMDiffMap.isNormableSpace_of_compactSpace`: on such manifolds the weak Whitney topology on
  vector-valued `C^k` maps is normable.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1, for the `C^k` topology on maps of
  a compact manifold defined by finitely many charts.
-/

public section

open Set Filter Topology
open scoped Manifold TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} [IsManifold I n M]
  {ι : Type*} [Fintype ι] (c : ι → M)
  (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)

/-- The `C^k` seminorm of a finite chart atlas with compact coordinate pieces `K i` in the
extended chart targets at the points `c i`: the largest coordinate derivative of order at most
`k` on the pieces. -/
noncomputable def finiteAtlasSeminorm (k : ℕ) (hk : k ≤ n) :
    Seminorm 𝕜 C^n⟮I, M; 𝓘(𝕜, F), F⟯ :=
  Finset.univ.sup fun i ↦ chartCkSeminorm (c i) (K i) k hk

/-- Each chart seminorm of a finite atlas is bounded by the finite-atlas seminorm. -/
theorem chartCkSeminorm_le_finiteAtlasSeminorm (k : ℕ) (hk : k ≤ n) (i : ι) :
    chartCkSeminorm (F := F) (c i) (K i) k hk ≤ finiteAtlasSeminorm c K k hk :=
  Finset.le_sup (f := fun i ↦ chartCkSeminorm (F := F) (c i) (K i) k hk) (Finset.mem_univ i)

/-- A nonnegative bound on the finite-atlas seminorm is a bound on every coordinate derivative
of order at most `k` on every compact piece. -/
theorem finiteAtlasSeminorm_le_iff (k : ℕ) (hk : k ≤ n) (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) {r : ℝ}
    (hr : 0 ≤ r) :
    finiteAtlasSeminorm c K k hk f ≤ r ↔
      ∀ i (m : ℕ) (hm : m ≤ k), ∀ z ∈ K i,
        ‖chartIteratedFDeriv f (c i) m ((Nat.cast_le.mpr hm).trans hk) z‖ ≤ r := by
  constructor
  · intro h i
    exact (chartCkSeminorm_le_iff (c i) (K i) k hk f hr).mp
      ((chartCkSeminorm_le_finiteAtlasSeminorm c K k hk i f).trans h)
  · intro h
    exact Seminorm.finset_sup_apply_le hr fun i _ ↦
      (chartCkSeminorm_le_iff (c i) (K i) k hk f hr).mpr (h i)

/-- Multiplying a scalar function by a fixed vector scales its finite-atlas seminorm by
the norm of that vector. No covering hypothesis on the chart pieces is required. -/
@[simp]
theorem finiteAtlasSeminorm_smul_const (k : ℕ) (hk : k ≤ n) (β : C^n⟮I, M; 𝕜⟯) (v : F) :
    finiteAtlasSeminorm c K k hk (β • (const v : C^n⟮I, M; 𝓘(𝕜, F), F⟯)) =
      finiteAtlasSeminorm c K k hk β * ‖v‖ := by
  let g : C^n⟮I, M; 𝓘(𝕜, F), F⟯ := β • const v
  have hjet (x : M) (m : ℕ) (hm : m ≤ n) (z : (extChartAt I x).target) :
      ‖chartIteratedFDeriv g x m hm z‖ = ‖chartIteratedFDeriv β x m hm z‖ * ‖v‖ := by
    rw [chartIteratedFDeriv_self_target_apply, chartIteratedFDeriv_self_target_apply]
    have hcomp : g ∘ (extChartAt I x).symm =
        fun y ↦ β ((extChartAt I x).symm y) • v := by
      funext y
      simp only [g, Function.comp_apply, coe_smul', Pi.smul_apply', const_apply]
    rw [hcomp]
    have hβ := (β.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
    exact ((hβ z z.property).of_le hm).norm_iteratedFDerivWithin_smul_const
      (uniqueDiffOn_extChartAt_target x) z.property v
  apply le_antisymm
  · refine (finiteAtlasSeminorm_le_iff c K k hk g
      (mul_nonneg (apply_nonneg _ _) (norm_nonneg v))).2 ?_
    intro i m hm z hz
    rw [hjet]
    exact mul_le_mul_of_nonneg_right
      ((finiteAtlasSeminorm_le_iff c K k hk β (apply_nonneg _ _)).1 le_rfl i m hm z hz)
      (norm_nonneg v)
  · by_cases hv : v = 0
    · rw [hv, norm_zero, mul_zero]
      exact apply_nonneg _ _
    have hv' := norm_pos_iff.mpr hv
    refine (le_div_iff₀ hv').mp ((finiteAtlasSeminorm_le_iff c K k hk β
      (div_nonneg (apply_nonneg _ _) hv'.le)).2 ?_)
    intro i m hm z hz
    rw [le_div_iff₀ hv', ← hjet]
    exact (finiteAtlasSeminorm_le_iff c K k hk g (apply_nonneg _ _)).1 le_rfl i m hm z hz

/-- The finite-atlas seminorm is continuous for the weak Whitney topology. -/
theorem continuous_finiteAtlasSeminorm (k : ℕ) (hk : k ≤ n) :
    Continuous (finiteAtlasSeminorm (F := F) c K k hk) := by
  have := isTopologicalAddGroup_manifoldWeakWhitney (I := I) (M := M) (F := F) (n := n)
  exact Seminorm.continuous_finsetSup fun i _ ↦ continuous_chartCkSeminorm (c i) (K i) k hk

variable {c K}

/-- Convergence in the finite-atlas `C^k` seminorm gives pointwise convergence of the coordinate
derivatives of order at most `k` on the pieces. -/
theorem tendsto_chartIteratedFDeriv_of_tendsto_finiteAtlasSeminorm {k : ℕ} {hk : k ≤ n}
    {β : Type*} {l : Filter β} {u : β → C^n⟮I, M; 𝓘(𝕜, F), F⟯} {g : C^n⟮I, M; 𝓘(𝕜, F), F⟯}
    (h : Tendsto (fun b ↦ finiteAtlasSeminorm c K k hk (u b - g)) l (𝓝 0)) (i : ι) {m : ℕ}
    (hm : m ≤ k) {z : (extChartAt I (c i)).target} (hz : z ∈ K i) :
    Tendsto (fun b ↦ chartIteratedFDeriv (u b) (c i) m ((Nat.cast_le.mpr hm).trans hk) z) l
      (𝓝 (chartIteratedFDeriv g (c i) m ((Nat.cast_le.mpr hm).trans hk) z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun b ↦ ?_) h
  have hb := (finiteAtlasSeminorm_le_iff c K k hk (u b - g) (apply_nonneg _ _)).mp le_rfl i m hm
    z hz
  rwa [chartIteratedFDeriv_sub, sub_apply] at hb

/-- **Coordinate derivatives are locally bounded by a compact chart seminorm.** On a
boundaryless manifold modelled on a locally compact space, each point of a chart target has a
neighbourhood on which the coordinate derivatives of order at most `k` of vector-valued maps are
bounded by one compact chart `C^k` seminorm of the same chart. -/
theorem exists_norm_iteratedFDeriv_extChartAt_symm_le_chartCkSeminorm [I.Boundaryless]
    [LocallyCompactSpace E] (x : M) {w₀ : E} (hw₀ : w₀ ∈ (extChartAt I x).target) (k : ℕ)
    (hk : k ≤ n) {m : ℕ} (hm : m ≤ k) :
    ∃ L : TopologicalSpace.Compacts (extChartAt I x).target, ∀ᶠ z in 𝓝 w₀,
      ∀ f : C^n⟮I, M; 𝓘(𝕜, F), F⟯,
        ‖iteratedFDeriv 𝕜 m (fun w ↦ f ((extChartAt I x).symm w)) z‖ ≤
          chartCkSeminorm x L k hk f := by
  have ht : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  -- A compact neighbourhood of `w₀` in the chart target gives a compact chart seminorm.
  obtain ⟨L, hL, hw₀L, hLt⟩ := exists_compact_subset ht hw₀
  let L' : TopologicalSpace.Compacts (extChartAt I x).target := ⟨Subtype.val ⁻¹' L,
    Topology.IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hLt])⟩
  refine ⟨L', ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 hw₀L] with z hz f
  have hz' := (chartCkSeminorm_le_iff x L' k hk f (apply_nonneg _ _)).mp le_rfl m hm
    ⟨z, hLt hz⟩ hz
  rwa [chartIteratedFDeriv_self_target_apply, iteratedFDerivWithin_of_isOpen m ht (hLt hz)]
    at hz'

section Cover

variable (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
  (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ : (extChartAt I (c i)).target) ∈
    interior (K i : Set (extChartAt I (c i)).target))

include hK in
/-- If the relative interiors of the compact pieces cover the manifold, every compact chart `C^k`
seminorm is bounded by a positive multiple of the finite-atlas seminorm. -/
theorem exists_chartCkSeminorm_le_finiteAtlasSeminorm (x : M)
    (L : TopologicalSpace.Compacts (extChartAt I x).target) (k : ℕ) (hk : k ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C^n⟮I, M; 𝓘(𝕜, F), F⟯,
      chartCkSeminorm x L k hk f ≤ C * finiteAtlasSeminorm c K k hk f := by
  classical
  -- The coordinate points of the chart at `x` represented in the interior of the piece `K i`.
  let U (i : ι) : Set (extChartAt I x).target :=
    {z | ∃ hz : (extChartAt I x).symm z ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) ((extChartAt I x).symm z), (extChartAt I (c i)).map_source hz⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target)}
  have hs : Continuous (fun z : (extChartAt I x).target ↦ (extChartAt I x).symm z) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_extChartAt_symm x)
  have hU (i : ι) : IsOpen (U i) :=
    (TauCeti.isOpen_setOf_extChartAt_mem (c i) isOpen_interior).preimage hs
  have hc : (L : Set (extChartAt I x).target) ⊆ ⋃ i ∈ Finset.univ, U i := by
    intro z _
    obtain ⟨i, hi⟩ := hK ((extChartAt I x).symm z)
    exact mem_biUnion (Finset.mem_univ i) hi
  obtain ⟨P, hP, hPU, hLP⟩ := L.isCompact.finite_compact_cover Finset.univ U
    (fun i _ ↦ hU i) hc
  have hb (i : ι) : ∃ C : ℝ, 0 < C ∧ ∀ f : C^n⟮I, M; 𝓘(𝕜, F), F⟯,
      chartCkSeminorm x ⟨P i, hP i⟩ k hk f ≤ C * chartCkSeminorm (c i) (K i) k hk f :=
    exists_chartCkSeminorm_le_coordChange x (c i) ⟨P i, hP i⟩ (K i)
      (fun z hz ↦ (hPU i hz).1) (fun z hz ↦ interior_subset (hPU i hz).2) k hk
  choose C hC hbound using hb
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
  refine ⟨1 + ∑ i, C i, add_pos_of_pos_of_nonneg zero_lt_one hsum, fun f ↦ ?_⟩
  refine chartCkSeminorm_le_of_subset_biUnion x L Finset.univ (fun i ↦ ⟨P i, hP i⟩) hLP.subset
    k hk (fun i _ ↦ (hC i).le) f (apply_nonneg (finiteAtlasSeminorm c K k hk) f)
    fun i _ ↦ (hbound i f).trans ?_
  exact mul_le_mul_of_nonneg_left (chartCkSeminorm_le_finiteAtlasSeminorm c K k hk i f) (hC i).le

include hK in
/-- **Equivalence of finite-atlas norms.** The `C^k` seminorm of any finite atlas is bounded by
a positive multiple of that of a finite atlas whose interiors cover the manifold. -/
theorem exists_finiteAtlasSeminorm_le {ι' : Type*} [Fintype ι'] (c' : ι' → M)
    (K' : ∀ i, TopologicalSpace.Compacts (extChartAt I (c' i)).target) (k : ℕ) (hk : k ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C^n⟮I, M; 𝓘(𝕜, F), F⟯,
      finiteAtlasSeminorm c' K' k hk f ≤ C * finiteAtlasSeminorm c K k hk f := by
  classical
  choose C hC hbound using fun i ↦
    exists_chartCkSeminorm_le_finiteAtlasSeminorm (F := F) hK (c' i) (K' i) k hk
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
  refine ⟨1 + ∑ i, C i, add_pos_of_pos_of_nonneg zero_lt_one hsum, fun f ↦ ?_⟩
  calc finiteAtlasSeminorm c' K' k hk f
      ≤ ∑ i, chartCkSeminorm (c' i) (K' i) k hk f := by
        refine (Seminorm.finset_sup_le_sum (fun i ↦ chartCkSeminorm (F := F) (c' i) (K' i) k hk)
          Finset.univ f).trans_eq ?_
        simp only [sum_apply]
    _ ≤ ∑ i, C i * finiteAtlasSeminorm c K k hk f := Finset.sum_le_sum fun i _ ↦ hbound i f
    _ = (∑ i, C i) * finiteAtlasSeminorm c K k hk f := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + ∑ i, C i) * finiteAtlasSeminorm c K k hk f :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (apply_nonneg _ _)

include hK in
/-- **Coordinate derivatives are locally bounded by the finite-atlas seminorm.** On a
boundaryless manifold modelled on a locally compact space, near each point of a chart target, the
coordinate derivatives of order at most `k` of vector-valued maps are bounded by one multiple of
their finite-atlas seminorms. -/
theorem exists_norm_iteratedFDeriv_extChartAt_symm_le [I.Boundaryless] [LocallyCompactSpace E]
    (x : M) {w₀ : E} (hw₀ : w₀ ∈ (extChartAt I x).target) (k : ℕ) (hk : k ≤ n) {m : ℕ}
    (hm : m ≤ k) :
    ∃ C, ∀ᶠ z in 𝓝 w₀, ∀ f : C^n⟮I, M; 𝓘(𝕜, F), F⟯,
      ‖iteratedFDeriv 𝕜 m (fun w ↦ f ((extChartAt I x).symm w)) z‖ ≤
        C * finiteAtlasSeminorm c K k hk f := by
  obtain ⟨L, hL⟩ := exists_norm_iteratedFDeriv_extChartAt_symm_le_chartCkSeminorm (F := F) x hw₀
    k hk hm
  obtain ⟨C, -, hC⟩ := exists_chartCkSeminorm_le_finiteAtlasSeminorm (F := F) hK x L k hk
  exact ⟨C, hL.mono fun z hz f ↦ (hz f).trans (hC f)⟩

end Cover

/-- Every value of a map is bounded by its finite-atlas seminorm when the compact pieces cover the
manifold, since every point then has coordinates in some compact piece, where the derivative of
order zero is the value of the map. -/
theorem norm_apply_le_finiteAtlasSeminorm
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ K i)
    (k : ℕ) (hk : k ≤ n) (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (y : M) :
    ‖f y‖ ≤ finiteAtlasSeminorm c K k hk f := by
  obtain ⟨i, hy, hyK⟩ := hK y
  have hle := (finiteAtlasSeminorm_le_iff c K k hk f (apply_nonneg _ _)).mp le_rfl i 0
    (Nat.zero_le k) _ hyK
  have hval := chartIteratedFDeriv_zero_apply f (c i)
    ⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ (fun j ↦ Fin.elim0 j)
  rw [(extChartAt I (c i)).left_inv hy] at hval
  rw [← hval]
  -- The two norms differ only in the spelling of the chart target in the coercion type.
  exact ((ContinuousMultilinearMap.le_opNorm _ _).trans_eq
    (by rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]; rfl)).trans hle

/-- **The finite-atlas seminorm is a norm**: it vanishes only on the zero map when the compact
pieces cover the manifold, since it bounds every value of the map
(`ContMDiffMap.norm_apply_le_finiteAtlasSeminorm`). -/
theorem finiteAtlasSeminorm_eq_zero_iff
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ K i)
    (k : ℕ) (hk : k ≤ n) (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) :
    finiteAtlasSeminorm c K k hk f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  ext y
  exact norm_le_zero_iff.mp ((norm_apply_le_finiteAtlasSeminorm hK k hk f y).trans h.le)

/-- On a nonempty manifold covered by the compact pieces, the finite-atlas seminorm of the constant
map with value `v` is `‖v‖`. -/
theorem finiteAtlasSeminorm_const [Nonempty M]
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ K i)
    (k : ℕ) (hk : k ≤ n) (v : F) :
    finiteAtlasSeminorm c K k hk (const v : C^n⟮I, M; 𝓘(𝕜, F), F⟯) = ‖v‖ := by
  -- At most `‖v‖` in every chart, and at least the norm of a value of the map.
  refine le_antisymm (Seminorm.finset_sup_apply_le (norm_nonneg v) fun i _ ↦
    chartCkSeminorm_const_le (c i) (K i) k hk v) ?_
  obtain ⟨y⟩ := ‹Nonempty M›
  simpa only [const_apply] using norm_apply_le_finiteAtlasSeminorm hK k hk (const v) y

section Topology

variable (k : ℕ) [IsManifold I k M]

/-- **The finite-atlas norm generates the weak Whitney topology** on `C^k` maps, when the
relative interiors of its compact pieces cover the manifold. -/
theorem withSeminorms_finiteAtlasSeminorm
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target)) :
    WithSeminorms fun _ : Unit ↦ finiteAtlasSeminorm (F := F) (n := k) c K k le_rfl := by
  have hp := withSeminorms_manifoldWeakWhitney (I := I) (M := M) (F := F) (n := k)
  let _ := hp.isTopologicalAddGroup
  refine hp.congr ?_ (Seminorm.IsBounded.of_real ?_)
  · intro _
    obtain ⟨s, C, -, hbound⟩ := Seminorm.bound_of_continuous hp _
      (continuous_finiteAtlasSeminorm (F := F) c K k le_rfl)
    exact ⟨s, C, by simpa only [Seminorm.comp_id] using hbound⟩
  · rintro ⟨x, ⟨m, hm⟩, L⟩
    have hmk : m ≤ k := by exact_mod_cast hm
    obtain ⟨C, -, hbound⟩ :=
      exists_chartCkSeminorm_le_finiteAtlasSeminorm (F := F) hK x L k le_rfl
    refine ⟨{()}, C, fun f ↦ ?_⟩
    simpa only [LinearMap.id_apply, chartSeminormFamily_apply, Finset.sup_singleton] using
      (chartDerivativeSeminorm_le_chartCkSeminorm x L hm le_rfl hmk f).trans (hbound f)

/-- **Normability of `C^k` maps on a compact manifold.** On a compact manifold modelled on a
locally compact space, the weak Whitney topology on vector-valued `C^k` maps is generated by
a single seminorm, the `C^k` seminorm of a finite atlas. -/
theorem isNormableSpace_of_compactSpace [CompactSpace M] [LocallyCompactSpace H] :
    IsNormableSpace 𝕜 C^k⟮I, M; 𝓘(𝕜, F), F⟯ := by
  obtain ⟨N, c, K, hK⟩ := TauCeti.exists_finite_compact_chart_cover (I := I) (M := M)
  exact ⟨⟨_, withSeminorms_finiteAtlasSeminorm (F := F) k hK⟩⟩

end Topology

end ContMDiffMap
