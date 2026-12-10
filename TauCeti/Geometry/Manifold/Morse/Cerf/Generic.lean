/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import TauCeti.Geometry.Manifold.Morse.Cerf.Basic
-- Private: used only inside proofs.
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.Morse.Cerf.Relative
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Seminorm
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Topology.Sets.Compacts
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Generic families have only birth–death degeneracies on a manifold

Cerf's theorem for one-parameter families says that a generic family `f t : M → ℝ` of functions
on a manifold has, besides nondegenerate critical points, only birth–death points
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn`). This file proves this statement for families on
a boundaryless finite-dimensional Hausdorff manifold `M`: on each compact set the good families
form an open dense set, and on a σ-compact `M` the families with only birth–death degeneracies
everywhere form a residual set. A family is a
`C^n` function `F` on `ℝ × M`, read as `f t x = F (t, x)`, and the families carry the weak Whitney
topology of `C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯`.

* **Openness in a parameter.** For families `f p` depending jointly `C³` on a parameter `p` in a
  normed space, the parameters for which `f p` has only birth–death degeneracies on a compact set
  `K ⊆ ℝ × M` form a neighbourhood of each of its points
  (`HasManifoldBirthDeathCriticalPointsOn.eventually_hasManifoldBirthDeathCriticalPointsOn`).
  This is read off the vector-space statement
  `TauCeti.HasBirthDeathCriticalPointsOn.eventually_hasBirthDeathCriticalPointsOn` on finitely many
  compact pieces of `K`, each lying over the source of a single chart, in which the condition may
  be read (`TauCeti.hasManifoldBirthDeathCriticalPointsOn_iff_of_mem_maximalAtlas`).
* **Density.** For `n ≥ 4`, a compact set `K ⊆ ℝ × M` and a `C^n` function `χ` of the parameter,
  every `C^n` family `F` with only birth–death degeneracies at the points of `K` whose parameter
  is not in the interior of `{χ = 1}` is a weak Whitney limit of families
  `G (t, x) = F (t, x) - χ t * P x` with only birth–death degeneracies on all of `K`, where `P` is
  a smooth function with compact support in any prescribed neighbourhood of the projection of `K`
  to `M` (`ContMDiffMap.exists_hasManifoldBirthDeathCriticalPointsOn_sub_mul`). With `χ = 1` the
  families with only birth–death degeneracies on `K` are dense
  (`TauCeti.dense_setOf_hasManifoldBirthDeathCriticalPointsOn`). With a cutoff `χ` vanishing
  outside `(a', b')` and equal to `1` on `[a, b]`, a family with only birth–death degeneracies at
  the parameters outside `(a, b)`, for instance one running between two Morse functions, is
  approximated by such families equal to `F` at every parameter outside `(a', b')`, so with the
  germs of the family at the ends of the parameter interval unchanged
  (`ContMDiffMap.exists_hasManifoldBirthDeathCriticalPointsOn_eq_of_notMem_Ioo`).
* **Openness.** For `n ≥ 3` and a compact set `K ⊆ ℝ × M`, the `C^n` families with only
  birth–death degeneracies on `K` form an open set in the weak Whitney topology
  (`TauCeti.isOpen_setOf_hasManifoldBirthDeathCriticalPointsOn`). Cover `K` by finitely many
  compact pieces, each lying over the source of a single chart `φ` of `M`. On such a piece the
  condition is read in the chart
  (`TauCeti.hasManifoldBirthDeathCriticalPointsOn_iff_of_mem_maximalAtlas`), and a weak Whitney
  neighbourhood of `F` given by the compact chart `C³` seminorm of the chart image, in the product
  chart of `ℝ × M`, makes the joint coordinate derivatives through order three of nearby families
  uniformly close to those of `F` there. The vector-space statement
  `TauCeti.HasBirthDeathCriticalPointsOn.exists_pos_forall_norm_iteratedFDeriv_sub_le` then
  applies.
* **Genericity.** For `n ≥ 4` and a σ-compact `M`, intersecting these open dense sets over a compact
  exhaustion of `ℝ × M`, the `C^n` families with only birth–death degeneracies on all of `ℝ × M`
  form a residual set (`TauCeti.mem_residual_setOf_hasManifoldBirthDeathCriticalPointsOn`).

The proof follows the one for Morse functions, `TauCeti.Geometry.Manifold.Morse.Generic.Basic`,
with Cerf's cubic perturbations in place of linear ones. Near a point `c` of `M`, choose a smooth
bump function `β` at `c` and the extended chart `φ` at `c`, and perturb the family `F` to
`F (t, y) - χ t * Q p (β y • φ y)`, where `Q p` is the polynomial of degree at most three with
coefficients `p` (`TauCeti.cubicPerturbation`). Where `β = 1` this reads
`F (t, φ⁻¹ z) - χ t * Q p z` in coordinates, and where moreover `χ = 1` near `t`, almost every
coefficient `p` leaves only birth–death degeneracies
(`TauCeti.ae_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation_of_eventuallyEq_one`). The
perturbation is jointly smooth in `p`, hence continuous in `p` for the weak Whitney topology
(`ContMDiff.continuous_manifoldWeakWhitney`), and by openness in the parameter `p` small
coefficients keep the family close to `F` and keep only birth–death degeneracies where it already
had them. Covering the projection of `K` by finitely many such charts and perturbing one chart at a
time gives the result; the points whose parameter is not in the interior of `{χ = 1}` are covered
by the hypothesis, which every small perturbation preserves.

## Main results

* `TauCeti.HasManifoldBirthDeathCriticalPointsOn.eventually_hasManifoldBirthDeathCriticalPointsOn`:
  having only birth–death degeneracies on a compact set is open in a parameter.
* `ContMDiffMap.exists_hasManifoldBirthDeathCriticalPointsOn_sub_mul`: arbitrarily small
  perturbations `F (t, x) - χ t * P x` leave only birth–death degeneracies on a compact set.
* `TauCeti.dense_setOf_hasManifoldBirthDeathCriticalPointsOn`: the families with only birth–death
  degeneracies on a compact set are dense.
* `ContMDiffMap.exists_hasManifoldBirthDeathCriticalPointsOn_eq_of_notMem_Ioo`: the relative
  version, with the family fixed at the parameters outside an interval.
* `TauCeti.eventually_hasManifoldBirthDeathCriticalPointsOn_nhds`,
  `TauCeti.isOpen_setOf_hasManifoldBirthDeathCriticalPointsOn`: having only birth–death
  degeneracies on a compact set is open in the weak Whitney topology.
* `TauCeti.mem_residual_setOf_hasManifoldBirthDeathCriticalPointsOn`: a generic family has only
  birth–death degeneracies.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (generic one-parameter families and bifurcations).
* M. Hirsch, *Differential Topology*, GTM 33, Springer, 1976, Chapter 6, §1, for the local
  perturbation argument for Morse functions.
-/

public section

open Function Set Filter MeasureTheory
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **Reduction to single charts.** Let `f a` be families of functions on `M` indexed along a
filter `l`. If, for every compact set `L ⊆ K` lying over the source of a single chart, the families
`f a` eventually have only birth–death degeneracies on `L`, then they eventually have only
birth–death degeneracies on the compact set `K`: finitely many such pieces cover `K`. -/
private theorem eventually_hasManifoldBirthDeathCriticalPointsOn_of_chart {α : Type*}
    {l : Filter α} {f : α → ℝ → M → ℝ} {K : Set (ℝ × M)} (hK : IsCompact K)
    (hloc : ∀ (L : Set (ℝ × M)) (x : M), IsCompact L → L ⊆ K →
      (∀ z ∈ L, z.2 ∈ (chartAt H x).source) →
        ∀ᶠ a in l, HasManifoldBirthDeathCriticalPointsOn I (f a) L) :
    ∀ᶠ a in l, HasManifoldBirthDeathCriticalPointsOn I (f a) K := by
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover (fun z : ℝ × M ↦ univ ×ˢ (chartAt H z.2).source)
    fun z _ ↦ prod_mem_nhds univ_mem (chart_source_mem_nhds H z.2)
  obtain ⟨L, hLc, hLU, hKL⟩ := hK.finite_compact_cover t
    (fun z ↦ univ ×ˢ (chartAt H z.2).source)
    (fun z _ ↦ isOpen_univ.prod (chartAt H z.2).open_source) hKt
  have hLK {i : ℝ × M} (hi : i ∈ t) : L i ⊆ K := hKL ▸ subset_biUnion_of_mem (u := L) hi
  filter_upwards [(eventually_all_finset t).2 fun i hi ↦
    hloc (L i) i.2 (hLc i) (hLK hi) fun z hz ↦ (hLU i hz).2] with a ha
  refine hasManifoldBirthDeathCriticalPointsOn_iff.2 fun z hz ↦ ?_
  rw [hKL] at hz
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
  exact hasManifoldBirthDeathCriticalPointsOn_iff.1 (ha i hi) z hzi

/-! ### Openness in a parameter -/

section Parameter

variable [IsManifold I 3 M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

omit [T2Space M] in
/-- Openness in a parameter over the source of a single chart: if `f p` is jointly `C³` at the
points of a compact set `L` lying over the source of the chart at `x`, for every `p` near `p₀`,
and `f p₀` has only birth–death degeneracies on `L`, then so does `f p` for `p` near `p₀`. -/
private theorem eventually_hasManifoldBirthDeathCriticalPointsOn_of_mem_chart_source
    {f : Λ → ℝ → M → ℝ} {p₀ : Λ} {L : Set (ℝ × M)} (hL : IsCompact L) {x : M}
    (hLx : ∀ z ∈ L, z.2 ∈ (chartAt H x).source)
    (hf : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ L, ContMDiffAt (𝓘(ℝ, Λ).prod (𝓘(ℝ).prod I)) 𝓘(ℝ) 3
      (fun q : Λ × (ℝ × M) ↦ f q.1 q.2.1 q.2.2) (p, z))
    (h : HasManifoldBirthDeathCriticalPointsOn I (f p₀) L) :
    ∀ᶠ p in 𝓝 p₀, HasManifoldBirthDeathCriticalPointsOn I (f p) L := by
  have he : chartAt H x ∈ IsManifold.maximalAtlas I 3 M := IsManifold.chart_mem_maximalAtlas x
  -- Each `f p` is jointly `C³` on `L`, so the condition may be read in the chart at `x`.
  have hiff {p : Λ} (hp : ∀ z ∈ L, ContMDiffAt (𝓘(ℝ, Λ).prod (𝓘(ℝ).prod I)) 𝓘(ℝ) 3
      (fun q : Λ × (ℝ × M) ↦ f q.1 q.2.1 q.2.2) (p, z)) :=
    hasManifoldBirthDeathCriticalPointsOn_iff_of_mem_maximalAtlas (f := f p) he hLx
      fun z hz ↦ (hp z hz).comp z (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  -- In the chart, `L` is compact and the family is jointly `C³`, after regrouping the variables
  -- as `((p, t), x)`.
  have hL' : IsCompact (Prod.map id (extChartAt I x) '' L) :=
    hL.image_of_continuousOn (continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt x).comp continuous_snd.continuousOn
        fun z hz ↦ by rw [extChartAt_source]; exact hLx z hz))
  have hC : ∀ w ∈ Prod.map id (extChartAt I x) '' L, ContDiffAt ℝ 3
      (fun q : Λ × (ℝ × E) ↦ f q.1 q.2.1 ((extChartAt I x).symm q.2.2)) (p₀, w) := by
    rintro _ ⟨z, hz, rfl⟩
    have hregroup : ContMDiffAt (𝓘(ℝ, Λ × ℝ).prod I) 𝓘(ℝ) 3
        (fun q : (Λ × ℝ) × M ↦ f q.1.1 q.1.2 q.2) ((p₀, z.1), z.2) :=
      (hf.self_of_nhds z hz).comp ((p₀, z.1), z.2) ((contDiff_fst.contMDiff.comp
        contMDiff_fst).prodMk ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd)).contMDiffAt
    exact (hregroup.contDiffAt_comp_prodMap_extend_symm he (hLx z hz)).comp
      (p₀, (z.1, extChartAt I x z.2)) (f := fun q : Λ × (ℝ × E) ↦ ((q.1, q.2.1), q.2.2))
      (by fun_prop)
  filter_upwards [((hiff hf.self_of_nhds).1 h).eventually_hasBirthDeathCriticalPointsOn
    (f := fun p t y ↦ f p t ((extChartAt I x).symm y)) hL' hC, hf] with p hp hps
  exact (hiff hps).2 hp

/-- **Only birth–death degeneracies on a compact set is an open condition in a parameter.** Let
`f p` be one-parameter families of functions on a boundaryless finite-dimensional Hausdorff
manifold, depending on a parameter `p` in a real normed space, jointly `C³` in `p`, `t` and `x` at
every point of `{p₀} × K` for a compact set `K ⊆ ℝ × M`. If `f p₀` has only birth–death
degeneracies on `K`, then so does `f p` for every `p` close to `p₀`. -/
theorem HasManifoldBirthDeathCriticalPointsOn.eventually_hasManifoldBirthDeathCriticalPointsOn
    {f : Λ → ℝ → M → ℝ} {p₀ : Λ} {K : Set (ℝ × M)} (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContMDiffAt (𝓘(ℝ, Λ).prod (𝓘(ℝ).prod I)) 𝓘(ℝ) 3
      (fun q : Λ × (ℝ × M) ↦ f q.1 q.2.1 q.2.2) (p₀, z))
    (h : HasManifoldBirthDeathCriticalPointsOn I (f p₀) K) :
    ∀ᶠ p in 𝓝 p₀, HasManifoldBirthDeathCriticalPointsOn I (f p) K := by
  -- The family stays jointly `C³` at the points of `K` for parameters near `p₀`.
  have hsmooth : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K, ContMDiffAt (𝓘(ℝ, Λ).prod (𝓘(ℝ).prod I)) 𝓘(ℝ) 3
      (fun q : Λ × (ℝ × M) ↦ f q.1 q.2.1 q.2.2) (p, z) :=
    hK.eventually_forall_of_forall_eventually fun z hz ↦
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf z hz)
  -- It suffices to treat compact pieces of `K` lying over the source of a single chart.
  exact eventually_hasManifoldBirthDeathCriticalPointsOn_of_chart hK fun L _ hL hLK hLx ↦
    eventually_hasManifoldBirthDeathCriticalPointsOn_of_mem_chart_source hL hLx
      (hsmooth.mono fun p hp z hz ↦ hp z (hLK hz)) (h.mono hLK)

end Parameter

/-! ### Density -/

section WeakWhitney

open scoped TauCeti.ManifoldWeakWhitney

variable [IsManifold I ∞ M] {n : ℕ∞}

/-- The cubic polynomial with coefficients `p`, read in the extended chart at `c` and cut off by
the bump function `β`: the function `y ↦ cubicPerturbation p (β y • extChartAt I c y)`. -/
private noncomputable def bumpCubic {c : M} (β : SmoothBumpFunction I c)
    (p : CubicCoefficients E) (y : M) : ℝ :=
  cubicPerturbation p (β y • extChartAt I c y)

omit [I.Boundaryless] in
/-- The cut-off cubic polynomial is smooth jointly in its coefficients and the point. -/
private theorem contMDiff_bumpCubic {c : M} (β : SmoothBumpFunction I c) :
    ContMDiff (𝓘(ℝ, CubicCoefficients E).prod I) 𝓘(ℝ) ∞
      (fun q : CubicCoefficients E × M ↦ bumpCubic β q.1 q.2) :=
  contDiff_cubicPerturbation.contMDiff.comp (contMDiff_fst.prodMk_space
    ((β.contMDiff_smul (contMDiffOn_extChartAt (n := ∞))).comp contMDiff_snd))

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- The cut-off cubic polynomial is supported in the support of the bump function. -/
private theorem tsupport_bumpCubic_subset {c : M} (β : SmoothBumpFunction I c)
    (p : CubicCoefficients E) : tsupport (bumpCubic β p) ⊆ tsupport β :=
  closure_mono <| support_subset_iff'.2 fun y hy ↦ by
    simp [bumpCubic, notMem_support.1 hy, ← Pi.zero_def]

omit [I.Boundaryless] in
/-- The cut-off cubic polynomial with fixed coefficients is smooth. -/
private theorem contMDiff_bumpCubic_left {c : M} (β : SmoothBumpFunction I c)
    (p : CubicCoefficients E) : ContMDiff I 𝓘(ℝ) ∞ (bumpCubic β p) :=
  (contMDiff_bumpCubic β).comp ((contMDiff_const (c := p)).prodMk contMDiff_id)

/-- The perturbation `F (t, x) - χ t * P x` as a `C^n` family. -/
private noncomputable def subMul (F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ n χ) {P : M → ℝ} (hP : ContMDiff I 𝓘(ℝ) ∞ P) :
    C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun z ↦ F z - χ z.1 * P z.2, F.contMDiff.sub ((hχ.contMDiff.comp contMDiff_fst).mul
    ((hP.of_le (WithTop.coe_le_coe.2 le_top)).comp contMDiff_snd))⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private theorem subMul_apply (F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ n χ) {P : M → ℝ} (hP : ContMDiff I 𝓘(ℝ) ∞ P) (t : ℝ) (x : M) :
    subMul F hχ hP (t, x) = F (t, x) - χ t * P x :=
  (rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private theorem subMul_zero (F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ n χ) : subMul F hχ (P := fun _ ↦ 0) contMDiff_const = F := by
  ext ⟨t, x⟩
  simp [subMul_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private theorem subMul_subMul (F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ n χ) {P P' : M → ℝ} (hP : ContMDiff I 𝓘(ℝ) ∞ P)
    (hP' : ContMDiff I 𝓘(ℝ) ∞ P') : subMul (subMul F hχ hP) hχ hP' = subMul F hχ (hP.add hP') := by
  ext ⟨t, x⟩
  simp only [subMul_apply, Pi.add_apply]
  ring

/-- **Almost every local cubic perturbation is good where the bump function is `1`.** At the points
over the open set where the bump function `β` at `c` is `1` inside the chart source, whose
parameter lies in the interior of `{χ = 1}`, almost every perturbation
`F (t, x) - χ t * bumpCubic β p x` of a `C^n` family, `n ≥ 4`, has only birth–death
degeneracies: in the chart at `c` it is the family `F (t, φ⁻¹ w) - χ t * cubicPerturbation p w`
of the vector-space statement. -/
private theorem ae_hasManifoldBirthDeathCriticalPointsOn_subMul_bumpCubic (hn : 4 ≤ n)
    (F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯) {χ : ℝ → ℝ} (hχ : ContDiff ℝ n χ) {c : M}
    (β : SmoothBumpFunction I c) [MeasurableSpace (CubicCoefficients E)]
    [BorelSpace (CubicCoefficients E)] (ν : Measure (CubicCoefficients E)) [ν.IsAddHaarMeasure] :
    ∀ᵐ p ∂ν, HasManifoldBirthDeathCriticalPointsOn I
      (fun t x ↦ subMul F hχ (contMDiff_bumpCubic_left β p) (t, x))
      {z | z.2 ∈ (chartAt H c).source ∩ interior {y | β y = 1} ∧
        z.1 ∈ interior {t | χ t = 1}} := by
  set φ := extChartAt I c with hφ
  set e := chartAt H c
  set W := e.source ∩ interior {y | β y = 1}
  have hWo : IsOpen W := e.open_source.inter isOpen_interior
  have hWs : W ⊆ e.source := inter_subset_left
  have hβW {y : M} (hy : y ∈ W) : β y = 1 := interior_subset hy.2
  have he : e ∈ IsManifold.maximalAtlas I 3 M := IsManifold.chart_mem_maximalAtlas c
  have hn₃ : (3 : WithTop ℕ∞) ≤ n :=
    WithTop.coe_le_coe.2 (show (3 : ℕ∞) ≤ n from le_trans (by norm_num) hn)
  have hφW : IsOpen (φ '' W) := by
    rw [φ.image_eq_target_inter_inv_preimage (by rwa [extChartAt_source])]
    exact (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) hWo
  -- In the chart, the unperturbed family is jointly `C⁴`.
  have hf : ∀ z ∈ Prod.map id φ '' {z | z.2 ∈ W ∧ z.1 ∈ interior {t | χ t = 1}},
      ContDiffAt ℝ 4 (uncurry fun t w ↦ F (t, φ.symm w)) z := by
    rintro _ ⟨z, hz, rfl⟩
    exact ((F.contMDiff.of_le (WithTop.coe_le_coe.2 hn)).contMDiffAt (x := (z.1, z.2))
      ).contDiffAt_comp_prodMap_extend_symm (IsManifold.chart_mem_maximalAtlas c) (hWs hz.1)
  filter_upwards [ae_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation_of_eventuallyEq_one
    (χ := χ) ν hf (by rintro _ ⟨z, hz, rfl⟩; exact mem_interior_iff_mem_nhds.1 hz.2)] with p hpV
  refine (hasManifoldBirthDeathCriticalPointsOn_iff_of_mem_maximalAtlas
    (f := fun t x ↦ subMul F hχ (contMDiff_bumpCubic_left β p) (t, x))
    (s := {z | z.2 ∈ W ∧ z.1 ∈ interior {t | χ t = 1}}) he (fun z hz ↦ hWs hz.1)
    fun z _ ↦ ((subMul F hχ (contMDiff_bumpCubic_left β p)).contMDiff.of_le hn₃).contMDiffAt).2
    (hpV.congr_of_eventuallyEq ?_)
  -- Over `W` the coordinate expression of the perturbation is `F (t, φ⁻¹ w) - χ t * Q p w`.
  rintro _ ⟨z, hz, rfl⟩
  filter_upwards [continuousAt_snd.preimage_mem_nhds (hφW.mem_nhds (mem_image_of_mem φ hz.1))]
    with ⟨s, w⟩ hw
  obtain ⟨y, hy, rfl⟩ := hw
  have hyφ : φ.symm (φ y) = y := φ.left_inv (by rw [extChartAt_source]; exact hWs hy)
  simp only [uncurry_apply_pair]
  rw [OpenPartialHomeomorph.extend_coe_symm, ← extChartAt_coe_symm, hyφ, subMul_apply]
  simp only [bumpCubic, hβW hy, one_smul, ← hφ]

/-- **One local perturbation.** Near every point `c` of `M` there is an open set `W` such that
every `C^n` family `F`, `n ≥ 4`, with only birth–death degeneracies on a compact set `A` has
arbitrarily close perturbations `F (t, x) - χ t * P x`, with `P` smooth and supported in a
prescribed neighbourhood `U` of `c`, with only birth–death degeneracies on `A` and at the points
over `W` whose parameter lies in the interior of `{χ = 1}`. -/
private theorem exists_isOpen_forall_exists_hasManifoldBirthDeathCriticalPointsOn (hn : 4 ≤ n)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ n χ) (c : M) {U : Set M} (hU : U ∈ 𝓝 c) :
    ∃ W : Set M, IsOpen W ∧ c ∈ W ∧ ∀ (F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯) (A : Set (ℝ × M)),
      IsCompact A → HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ F (t, x)) A →
      ∀ 𝒰 ∈ 𝓝 F, ∃ P : M → ℝ, ∃ hP : ContMDiff I 𝓘(ℝ) ∞ P, HasCompactSupport P ∧
        tsupport P ⊆ U ∧ subMul F hχ hP ∈ 𝒰 ∧
        HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ subMul F hχ hP (t, x))
          (A ∪ {z | z.2 ∈ W ∧ z.1 ∈ interior {t | χ t = 1}}) := by
  obtain ⟨β, -, hβU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.mp hU
  refine ⟨(chartAt H c).source ∩ interior {y | β y = 1},
    (chartAt H c).open_source.inter isOpen_interior,
    ⟨mem_chart_source H c, mem_interior_iff_mem_nhds.2 β.eventuallyEq_one⟩,
    fun F A hA hFA 𝒰 h𝒰 ↦ ?_⟩
  have hn₃ : (3 : WithTop ℕ∞) ≤ n :=
    WithTop.coe_le_coe.2 (show (3 : ℕ∞) ≤ n from le_trans (by norm_num) hn)
  -- The perturbed families, jointly `C^n` in the coefficients and the point.
  have hjoint : ContMDiff (𝓘(ℝ, CubicCoefficients E).prod (𝓘(ℝ).prod I)) 𝓘(ℝ) n
      (fun q : CubicCoefficients E × (ℝ × M) ↦ F q.2 - χ q.2.1 * bumpCubic β q.1 q.2.2) :=
    (F.contMDiff.comp contMDiff_snd).sub ((hχ.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).mul
      (((contMDiff_bumpCubic β).of_le (WithTop.coe_le_coe.2 le_top)).comp
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))
  set G : CubicCoefficients E → C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯ :=
    fun p ↦ subMul F hχ (contMDiff_bumpCubic_left β p)
  have hG0 : G 0 = F := by
    ext ⟨t, x⟩
    simp [G, subMul_apply, bumpCubic]
  -- Small coefficients keep the perturbation in `𝒰` and with only birth–death degeneracies on `A`.
  have hnear : ∀ᶠ p in 𝓝 (0 : CubicCoefficients E), G p ∈ 𝒰 ∧
      HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ G p (t, x)) A := by
    have ht := (hjoint.continuous_manifoldWeakWhitney (f := G)).tendsto 0
    rw [hG0] at ht
    refine (ht.eventually_mem h𝒰).and
      (HasManifoldBirthDeathCriticalPointsOn.eventually_hasManifoldBirthDeathCriticalPointsOn
        (f := fun p t x ↦ G p (t, x)) hA (fun z _ ↦ (hjoint.of_le hn₃).contMDiffAt) ?_)
    simpa [hG0] using hFA
  -- A coefficient in this neighbourhood which is good over the set where `β = 1`.
  borelize (CubicCoefficients E)
  obtain ⟨p, ⟨hp𝒰, hpA⟩, hpW⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Measure.measure_pos_of_mem_nhds _ hnear).ne'
    (ae_restrict_of_ae (ae_hasManifoldBirthDeathCriticalPointsOn_subMul_bumpCubic hn F hχ β
      Measure.addHaar))
  refine ⟨bumpCubic β p, contMDiff_bumpCubic_left β p,
    β.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_bumpCubic_subset β p),
    (tsupport_bumpCubic_subset β p).trans hβU, hp𝒰, ?_⟩
  rw [hasManifoldBirthDeathCriticalPointsOn_union]
  exact ⟨hpA, hpW⟩

/-- **Cerf's perturbation on a manifold.** Let `F` be a `C^n` family of functions on a boundaryless
finite-dimensional Hausdorff manifold `M`, `n ≥ 4`, read as `f t x = F (t, x)`, and `χ` a `C^n`
function of the parameter. Let `K ⊆ ℝ × M` be compact, with projection to `M` inside an open set
`U`, and suppose that `F` has only birth–death degeneracies at the points of `K` whose parameter is
not in the interior of `{t | χ t = 1}`. Then every weak Whitney neighbourhood of `F` contains a
family `G` with only birth–death degeneracies on `K`, of the form
`G (t, x) = F (t, x) - χ t * P x` for a smooth function `P` with compact support in `U`. -/
theorem _root_.ContMDiffMap.exists_hasManifoldBirthDeathCriticalPointsOn_sub_mul (hn : 4 ≤ n)
    (F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯) {χ : ℝ → ℝ} (hχ : ContDiff ℝ n χ)
    {K : Set (ℝ × M)} {U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : ∀ z ∈ K, z.2 ∈ U)
    (hF : HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ F (t, x))
      (K ∩ {z | z.1 ∉ interior {t | χ t = 1}}))
    {𝒰 : Set C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯} (h𝒰 : 𝒰 ∈ 𝓝 F) :
    ∃ G ∈ 𝒰, HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ G (t, x)) K ∧
      ∃ P : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ P ∧ HasCompactSupport P ∧ tsupport P ⊆ U ∧
        ∀ t x, G (t, x) = F (t, x) - χ t * P x := by
  classical
  obtain ⟨𝒱, h𝒱𝒰, h𝒱, hF𝒱⟩ := mem_nhds_iff.mp h𝒰
  set S := Prod.snd '' K
  have hS : IsCompact S := hK.image continuous_snd
  have hK₀ : IsCompact (K ∩ {z | z.1 ∉ interior {t | χ t = 1}}) :=
    hK.inter_right (isOpen_interior.isClosed_compl.preimage continuous_fst)
  choose W hWo hcW hW using fun x : S ↦
    exists_isOpen_forall_exists_hasManifoldBirthDeathCriticalPointsOn (I := I) hn hχ (x : M)
      (hU.mem_nhds (by obtain ⟨z, hz, hzx⟩ := x.property; exact hzx ▸ hKU z hz))
  -- Cover the projection of `K` by finitely many compact pieces of the sets `W`.
  obtain ⟨t, hSt⟩ := hS.elim_finite_subcover W hWo fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hcW ⟨x, hx⟩⟩
  obtain ⟨L, hLc, hLW, hSL⟩ := hS.finite_compact_cover t W (fun x _ ↦ hWo x) hSt
  have hKL (x : S) : IsCompact (K ∩ univ ×ˢ L x) :=
    hK.inter_right (isClosed_univ.prod (hLc x).isClosed)
  suffices ∀ s : Finset S, ∃ P : M → ℝ, ∃ hP : ContMDiff I 𝓘(ℝ) ∞ P, HasCompactSupport P ∧
      tsupport P ⊆ U ∧ subMul F hχ hP ∈ 𝒱 ∧
      HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ subMul F hχ hP (t, x))
        ((K ∩ {z | z.1 ∉ interior {t | χ t = 1}}) ∪ ⋃ x ∈ s, K ∩ univ ×ˢ L x) by
    obtain ⟨P, hP, hPc, hPU, hP𝒱, hPK⟩ := this t
    refine ⟨_, h𝒱𝒰 hP𝒱, hPK.mono fun z hz ↦ Or.inr ?_, P, hP, hPc, hPU, subMul_apply F hχ hP⟩
    have hzS : z.2 ∈ ⋃ x ∈ t, L x := hSL ▸ mem_image_of_mem Prod.snd hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzS
    exact mem_iUnion₂.2 ⟨x, hx, hz, mem_univ _, hzx⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 0, contMDiff_const, HasCompactSupport.zero, by simp [← Pi.zero_def],
      by rw [subMul_zero]; exact hF𝒱, ?_⟩
    rw [subMul_zero]
    simpa using hF
  | insert x s _ ih =>
    obtain ⟨P, hP, hPc, hPU, hP𝒱, hPK⟩ := ih
    obtain ⟨P', hP', hP'c, hP'U, hP'𝒱, hP'K⟩ := hW x (subMul F hχ hP) _
      (hK₀.union (s.finite_toSet.isCompact_biUnion fun y _ ↦ hKL y)) hPK 𝒱 (h𝒱.mem_nhds hP𝒱)
    have hsum := subMul_subMul F hχ hP hP'
    refine ⟨P + P', hP.add hP', hPc.add hP'c, (tsupport_add _ _).trans (union_subset hPU hP'U),
      hsum ▸ hP'𝒱, hsum ▸ hP'K.mono ?_⟩
    rintro z (hz | hz)
    · exact Or.inl (Or.inl hz)
    rw [Finset.set_biUnion_insert] at hz
    rcases hz with hz | hz
    · by_cases hzχ : z.1 ∈ interior {t | χ t = 1}
      · exact Or.inr ⟨hLW x hz.2.2, hzχ⟩
      · exact Or.inl (Or.inl ⟨hz.1, hzχ⟩)
    · exact Or.inl (Or.inr hz)

/-- **Families with only birth–death degeneracies are dense.** For a compact set `K` of
`ℝ × M`, with `M` a boundaryless finite-dimensional Hausdorff manifold, and `n ≥ 4`, every `C^n`
family `F` of functions on `M`, read as `f t x = F (t, x)`, is a limit in the weak Whitney topology
of `C^n` families with only birth–death degeneracies on `K`. -/
theorem dense_setOf_hasManifoldBirthDeathCriticalPointsOn (hn : 4 ≤ n) {K : Set (ℝ × M)}
    (hK : IsCompact K) :
    Dense {F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯ |
      HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ F (t, x)) K} := by
  refine dense_iff_inter_open.2 fun 𝒰 h𝒰 ⟨F, hF⟩ ↦ ?_
  obtain ⟨G, hG, hGK, -⟩ := F.exists_hasManifoldBirthDeathCriticalPointsOn_sub_mul hn
    (χ := 1) contDiff_const hK isOpen_univ (fun _ _ ↦ mem_univ _)
    (by simp [hasManifoldBirthDeathCriticalPointsOn_iff])
    (h𝒰.mem_nhds hF)
  exact ⟨G, hG, hGK⟩

/-- **Cerf genericity with the ends of the parameter interval fixed.** Let `F` be a `C^n` family,
`n ≥ 4`, of functions on a boundaryless finite-dimensional Hausdorff manifold, read as
`f t x = F (t, x)`, and `K ⊆ ℝ × M` compact. Suppose that `F` has only birth–death degeneracies at
the points of `K` whose parameter lies outside an interval `(a, b)`, for instance because its
critical points there are nondegenerate, and let `a' < a` and `b < b'`. Then every weak Whitney
neighbourhood of `F` contains a family `G` with only birth–death degeneracies on `K` which agrees
with `F` at every parameter outside `(a', b')`. -/
theorem _root_.ContMDiffMap.exists_hasManifoldBirthDeathCriticalPointsOn_eq_of_notMem_Ioo
    (hn : 4 ≤ n) (F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯) {K : Set (ℝ × M)} (hK : IsCompact K)
    {a b a' b' : ℝ} (ha : a' < a) (hb : b < b')
    (hF : HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ F (t, x)) (K ∩ {z | z.1 ∉ Ioo a b}))
    {𝒰 : Set C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯} (h𝒰 : 𝒰 ∈ 𝓝 F) :
    ∃ G ∈ 𝒰, HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ G (t, x)) K ∧
      ∀ t ∉ Ioo a' b', ∀ x, G (t, x) = F (t, x) := by
  have hd : Disjoint (Ioo a' b')ᶜ (Icc a b) :=
    disjoint_compl_left_iff_subset.2 (Icc_subset_Ioo ha hb)
  obtain ⟨χ, hχ, -, hχ₀, hχ₁⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤) isOpen_Ioo.isClosed_compl isClosed_Icc hd
  -- The interval `(a, b)` lies in the interior of `{χ = 1}`, which contains `[a, b]`.
  have hab : Ioo a b ⊆ interior {t | χ t = 1} := by
    rw [← interior_Icc]
    exact interior_mono fun t ht ↦ (hχ₁ t).1 ht
  obtain ⟨G, hG, hGK, P, -, -, -, hGF⟩ := F.exists_hasManifoldBirthDeathCriticalPointsOn_sub_mul hn
    (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hK isOpen_univ (fun _ _ ↦ mem_univ _)
    (hF.mono (inter_subset_inter_right _ fun z hz hzab ↦ hz (hab hzab))) h𝒰
  refine ⟨G, hG, hGK, fun t ht x ↦ ?_⟩
  rw [hGF, (hχ₀ t).1 ht, zero_mul, sub_zero]

end WeakWhitney

/-! ### Openness in the weak Whitney topology -/

section Open

open scoped TauCeti.ManifoldWeakWhitney

variable {n : ℕ∞ω} [IsManifold I n M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I n M] in
/-- In the extended chart of `ℝ × M` at `(t, x)`, a function `F` on `ℝ × M` reads
`(s, y) ↦ F (s, φ⁻¹ y)`, where `φ` is the extended chart of `M` at `x`. -/
private theorem comp_extChartAt_prod_symm (F : ℝ × M → ℝ) (t : ℝ) (x : M) :
    F ∘ (extChartAt (𝓘(ℝ).prod I) (t, x)).symm =
      uncurry fun s y ↦ F (s, (extChartAt I x).symm y) := by
  ext ⟨s, y⟩
  simp only [comp_apply, extChartAt_prod_symm_apply, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, uncurry_apply_pair]

omit [T2Space M] in
/-- Openness over the source of a single chart: if a `C^n` family `F`, `n ≥ 3`, has only
birth–death degeneracies on a compact set `L` lying over the source of the chart at `x`, then so
does every family near `F` in the weak Whitney topology. The joint coordinate derivatives through
order three of nearby families are uniformly close to those of `F` on the chart image of `L`. -/
private theorem eventually_hasManifoldBirthDeathCriticalPointsOn_nhds_of_mem_chart_source
    (hn : 3 ≤ n) {F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯} {L : Set (ℝ × M)} (hL : IsCompact L)
    {x : M} (hLx : ∀ z ∈ L, z.2 ∈ (chartAt H x).source)
    (h : HasManifoldBirthDeathCriticalPointsOn I (fun t y ↦ F (t, y)) L) :
    ∀ᶠ G : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯ in 𝓝 F,
      HasManifoldBirthDeathCriticalPointsOn I (fun t y ↦ G (t, y)) L := by
  have : IsManifold I 3 M := IsManifold.of_le hn
  have hn' : ((3 : ℕ) : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have he : chartAt H x ∈ IsManifold.maximalAtlas I 3 M := IsManifold.chart_mem_maximalAtlas x
  have hC3 (G : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯) (z : ℝ × M) :
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry fun t y ↦ G (t, y)) z :=
    (G.contMDiff.of_le hn).contMDiffAt
  -- For every family the condition on `L` may be read in the chart at `x`.
  have hiff (G : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯) :=
    hasManifoldBirthDeathCriticalPointsOn_iff_of_mem_maximalAtlas
      (f := fun t y ↦ G (t, y)) he hLx fun z _ ↦ hC3 G z
  set L' := Prod.map id (extChartAt I x) '' L
  have hL' : IsCompact L' :=
    hL.image_of_continuousOn (continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt x).comp continuous_snd.continuousOn
        fun z hz ↦ by rw [extChartAt_source]; exact hLx z hz))
  have hL'T : L' ⊆ (extChartAt (𝓘(ℝ).prod I) ((0 : ℝ), x)).target := by
    rintro _ ⟨z, hz, rfl⟩
    rw [extChartAt_prod_target, extChartAt_model_space_eq_id, PartialEquiv.refl_target]
    exact ⟨mem_univ _, (extChartAt I x).map_source (by rw [extChartAt_source]; exact hLx z hz)⟩
  -- Every family is jointly `C³` in the chart, at the points of `L'`.
  have hCG (G : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯) :
      ∀ w ∈ L', ContDiffAt ℝ 3 (uncurry fun s y ↦ G (s, (extChartAt I x).symm y)) w := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hC3 G z).contDiffAt_comp_prodMap_extend_symm he (hLx z hz)
  obtain ⟨δ, hδ, hpers⟩ :=
    ((hiff F).1 h).exists_pos_forall_norm_iteratedFDeriv_sub_le hL' (hCG F)
  -- The compact set `L'` of the chart target of `ℝ × M` at `(0, x)`, with its `C³` ball.
  let K : TopologicalSpace.Compacts (extChartAt (𝓘(ℝ).prod I) ((0 : ℝ), x)).target :=
    Topology.IsInducing.subtypeVal.preimageCompacts hL'
      (by simpa only [Subtype.range_coe] using hL'T)
  have hT : IsOpen (extChartAt (𝓘(ℝ).prod I) ((0 : ℝ), x)).target := isOpen_extChartAt_target _
  filter_upwards [ContMDiffMap.ball_chartCkSeminorm_mem_nhds ((0 : ℝ), x) K 3 hn' F hδ] with G hG
  rw [ContMDiffMap.mem_ball_chartCkSeminorm_iff _ _ _ _ _ _ hδ] at hG
  refine (hiff G).2 (hpers _ (hCG G) fun w hw k hk ↦ ?_)
  have hw' : w ∈ (extChartAt (𝓘(ℝ).prod I) ((0 : ℝ), x)).target := hL'T hw
  have hk' := (hG k hk ⟨w, hw'⟩ hw).le
  simp only [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
    iteratedFDerivWithin_of_isOpen k hT hw', comp_extChartAt_prod_symm] at hk'
  -- `extChartAt I x` is by definition the extended chart `(chartAt H x).extend I` of `hpers`.
  exact hk'

/-- **Only birth–death degeneracies on a compact set is open in the weak Whitney topology.** Let
`F` be a `C^n` family, `n ≥ 3`, of functions on a boundaryless finite-dimensional manifold, read as
`f t x = F (t, x)`, with only birth–death degeneracies on a compact set `K ⊆ ℝ × M`. Then every
family near `F` in the weak Whitney topology again has only birth–death degeneracies on `K`. -/
theorem eventually_hasManifoldBirthDeathCriticalPointsOn_nhds (hn : 3 ≤ n)
    {F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯} {K : Set (ℝ × M)} (hK : IsCompact K)
    (h : HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ F (t, x)) K) :
    ∀ᶠ G : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯ in 𝓝 F,
      HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ G (t, x)) K := by
  -- It suffices to treat compact pieces of `K` lying over the source of a single chart.
  exact eventually_hasManifoldBirthDeathCriticalPointsOn_of_chart hK fun L _ hL hLK hLx ↦
    eventually_hasManifoldBirthDeathCriticalPointsOn_nhds_of_mem_chart_source hn hL hLx
      (h.mono hLK)

/-- For a compact set `K ⊆ ℝ × M` and `n ≥ 3`, the `C^n` families with only birth–death
degeneracies on `K` form an open set in the weak Whitney topology. -/
theorem isOpen_setOf_hasManifoldBirthDeathCriticalPointsOn (hn : 3 ≤ n) {K : Set (ℝ × M)}
    (hK : IsCompact K) :
    IsOpen {F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯ |
      HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ F (t, x)) K} :=
  isOpen_iff_mem_nhds.2 fun _ hF ↦ eventually_hasManifoldBirthDeathCriticalPointsOn_nhds hn hK hF

end Open

section Residual

open scoped TauCeti.ManifoldWeakWhitney

variable [IsManifold I ∞ M] {n : ℕ∞}

/-- **Cerf's theorem: a generic family has only birth–death degeneracies.** For `n ≥ 4` and a
boundaryless finite-dimensional Hausdorff manifold `M` that is σ-compact, the `C^n` families of
functions on `M`, read as `f t x = F (t, x)`, with only birth–death degeneracies on all of
`ℝ × M` form a residual set in the weak Whitney topology: on each compact set of an exhaustion of
`ℝ × M` they form an open dense set. -/
theorem mem_residual_setOf_hasManifoldBirthDeathCriticalPointsOn [SigmaCompactSpace M]
    (hn : 4 ≤ n) :
    {F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯ |
      HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ F (t, x)) univ} ∈ residual _ := by
  have : IsManifold I (n : ℕ∞ω) M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  have h3 : ((3 : ℕ∞) : ℕ∞ω) ≤ n := WithTop.coe_le_coe.2 (le_trans (by norm_num) hn)
  -- Having only birth–death degeneracies everywhere is having them on each compact set of the
  -- exhaustion of `ℝ × M`.
  have hset : {F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯ |
      HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ F (t, x)) univ} =
      ⋂ m, {F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯ |
        HasManifoldBirthDeathCriticalPointsOn I (fun t x ↦ F (t, x))
          (compactCovering (ℝ × M) m)} := by
    ext F
    simp only [mem_ofPred_eq, mem_iInter, hasManifoldBirthDeathCriticalPointsOn_iff]
    exact ⟨fun h m z _ ↦ h z (mem_univ z), fun h z _ ↦
      h _ z (Classical.choose_spec (exists_mem_compactCovering z))⟩
  rw [hset, countable_iInter_mem]
  exact fun m ↦ residual_of_dense_open
    (isOpen_setOf_hasManifoldBirthDeathCriticalPointsOn h3 (isCompact_compactCovering _ m))
    (dense_setOf_hasManifoldBirthDeathCriticalPointsOn hn (isCompact_compactCovering _ m))

end Residual

end TauCeti
