/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# The local intersection index of two maps

Let `P` and `X` be topological manifolds of the same dimension `n`, oriented by `o` and `oX`, and
let `f, g : P → X` be continuous. A *coincidence* of `f` and `g` is a point `p` with `f p = g p`.
In a chart `φ` of `X` around `x₀ = f p`, the coincidences near `p` are the zeros of the coordinate
difference `φ ∘ f - φ ∘ g`. This file counts an isolated coincidence by the local index
(`TauCeti.HomologicalOrientation.localIndex`) of that difference.

To avoid orienting the model space, the difference is read back in `X`: the **chart difference**
`TauCeti.chartDifference φ f g x₀`, given by `q ↦ φ⁻¹ (φ (f q) - φ (g q) + φ x₀)`, is defined near
`p`, and takes the value `x₀` exactly at the coincidences. Its local index at `p`, for the
orientations `o` and `oX`, is the **intersection index** `o.intersectionIndex oX f g p`. It is `0`
if `p` is not a coincidence, and also if `p` is not an isolated one.

The definition uses the preferred chart at `f p`, but any chart around `f p` gives the same integer
(`TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_chartDifference`). The proof goes
through `X × X`. Near `p` the map `(f, g)` is homotopic to `(d, x₀)`, where `d` is the chart
difference for `φ`, through maps meeting the diagonal only at the coincidences
(`TauCeti.exists_homotopy_chartDifference`). Composing this homotopy with the chart difference of
the two projections `X × X → X` for a second chart `ψ` joins the chart differences of `f` and `g`
for `ψ` and for `φ`.

If a chart `φ` carries `oX` at `f p` to an orientation of the model space, the intersection index is
the local index of `φ ∘ f - φ ∘ g` itself for that orientation
(`TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_sub`).

When `P = M × N` is a product of manifolds of complementary dimensions, and `f` and `g` factor
through the two projections, the coincidences are the intersection points of the two maps, and the
index is their local intersection number. The sum of these numbers is the homological intersection
number (`TauCeti.Geometry.Manifold.IntersectionNumber`).

## Main definitions

* `TauCeti.chartDifference`: the difference of two maps in a chart, read back in the manifold.
* `TauCeti.HomologicalOrientation.intersectionIndex`: the local intersection index of two maps at a
  point.

## Main results

* `TauCeti.exists_homotopy_chartDifference`: `(f, g)` is homotopic to `(d, x₀)` near a coincidence.
* `TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_chartDifference`: the
  intersection index is computed in any chart.
* `TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_sub`: in an oriented chart, it is
  the local index of the coordinate difference.
* `TauCeti.HomologicalOrientation.intersectionIndex_congr`: it depends only on the germs of the two
  maps.
* `TauCeti.HomologicalOrientation.intersectionIndex_const`: the intersection index of `f` with the
  constant map at `f p` is the local index of `f` at `p`.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §4 (intersection numbers
  through the difference map) and Chapter VIII, §4 (local indices).
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 (local intersection numbers).
-/

public section

noncomputable section

open Filter Module Set Topology TopologicalSpace

namespace TauCeti

/-! ### The difference of two maps in a chart -/

section Chart

variable {P X E : Type*} [TopologicalSpace P] [TopologicalSpace X] [NormedAddCommGroup E]
  (φ : OpenPartialHomeomorph X E) (f g : C(P, X)) (x₀ : X)

/-- The open set of points `q` at which `f` and `g` both take values in the source of the chart `φ`
and the coordinate difference `φ (f q) - φ (g q)`, translated by `φ x₀`, lies in its target. -/
def chartDifferenceDomain : Opens P where
  carrier := (f ⁻¹' φ.source ∩ g ⁻¹' φ.source) ∩
    (fun q ↦ φ (f q) - φ (g q) + φ x₀) ⁻¹' φ.target
  is_open' := ContinuousOn.isOpen_inter_preimage
    (((φ.continuousOn.comp f.continuous.continuousOn inter_subset_left).sub
      (φ.continuousOn.comp g.continuous.continuousOn inter_subset_right)).add continuousOn_const)
    ((φ.open_source.preimage f.continuous).inter (φ.open_source.preimage g.continuous))
    φ.open_target

variable {φ f g x₀} in
/-- Membership in the domain of the chart difference. -/
theorem mem_chartDifferenceDomain {q : P} : q ∈ chartDifferenceDomain φ f g x₀ ↔
    f q ∈ φ.source ∧ g q ∈ φ.source ∧ φ (f q) - φ (g q) + φ x₀ ∈ φ.target :=
  and_assoc

/-- **The chart difference** of two maps `f` and `g` into `X`: the coordinate difference
`φ (f q) - φ (g q)`, translated by `φ x₀` and read back in `X`. It takes the value `x₀` exactly at
the coincidences of `f` and `g` (`TauCeti.chartDifference_eq_iff`). -/
def chartDifference : C(chartDifferenceDomain φ f g x₀, X) where
  toFun q := φ.symm (φ (f q) - φ (g q) + φ x₀)
  continuous_toFun := by
    have h (q : chartDifferenceDomain φ f g x₀) := mem_chartDifferenceDomain.1 q.property
    exact φ.symm.continuousOn.comp_continuous (((φ.continuousOn.comp_continuous
      (f.continuous.comp continuous_subtypeVal) fun q ↦ (h q).1).sub
      (φ.continuousOn.comp_continuous (g.continuous.comp continuous_subtypeVal) fun q ↦
        (h q).2.1)).add continuous_const) fun q ↦ (h q).2.2

/-- The value of the chart difference at a point of its domain. -/
@[simp]
theorem chartDifference_apply (q : chartDifferenceDomain φ f g x₀) :
    chartDifference φ f g x₀ q = φ.symm (φ (f q) - φ (g q) + φ x₀) :=
  (rfl)

variable {φ f g x₀}

/-- A coincidence of `f` and `g` with value in the source of `φ` lies in the domain of their chart
difference based at that value. -/
theorem mem_chartDifferenceDomain_of_eq {p : P} (hf : f p ∈ φ.source) (h : f p = g p) :
    p ∈ chartDifferenceDomain φ f g (f p) :=
  mem_chartDifferenceDomain.2 ⟨hf, h ▸ hf, by simpa [h] using φ.map_source (h ▸ hf)⟩

/-- The chart difference takes the value `x₀` exactly at the coincidences of `f` and `g`. -/
theorem chartDifference_eq_iff (hx₀ : x₀ ∈ φ.source) (q : chartDifferenceDomain φ f g x₀) :
    chartDifference φ f g x₀ q = x₀ ↔ f q = g q := by
  obtain ⟨hfq, hgq, ht⟩ := mem_chartDifferenceDomain.1 q.property
  rw [chartDifference_apply, eq_comm, φ.eq_symm_apply hx₀ ht, right_eq_add, sub_eq_zero,
    φ.injOn.eq_iff hfq hgq]

/-- **Straightening the second map.** Near a coincidence `p` of `f` and `g` with value `x₀`, the map
`(f, g)` into `X × X` is homotopic to `(d, x₀)`, for `d` the chart difference of `f` and `g`. The
homotopy subtracts `t (φ (g q) - φ x₀)` from both coordinates. It meets the diagonal only at the
coincidences of `f` and `g`, and it fixes `p`. -/
theorem exists_homotopy_chartDifference [NormedSpace ℝ E] {p : P} (hf : f p = x₀) (hg : g p = x₀)
    (hx₀ : x₀ ∈ φ.source) :
    ∃ (W : Opens P) (hW : W ≤ chartDifferenceDomain φ f g x₀) (F : C(unitInterval × W, X × X)),
      p ∈ W ∧ (∀ q, F (0, q) = (f q, g q)) ∧
        (∀ q, F (1, q) = (chartDifference φ f g x₀ ⟨q, hW q.property⟩, x₀)) ∧
        (∀ t q, (F (t, q)).1 = (F (t, q)).2 ↔ f q = g q) ∧
          ∀ t (q : W), (q : P) = p → F (t, q) = (x₀, x₀) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hx₀)
  let near (k : C(P, X)) : Set P :=
    k ⁻¹' φ.source ∩ (fun q ↦ φ (k q)) ⁻¹' Metric.ball (φ x₀) (r / 2)
  have hnear (k : C(P, X)) : IsOpen (near k) := ContinuousOn.isOpen_inter_preimage
    (φ.continuousOn.comp k.continuous.continuousOn fun _ h ↦ h)
    (φ.open_source.preimage k.continuous) Metric.isOpen_ball
  let W : Opens P := ⟨near f ∩ near g, (hnear f).inter (hnear g)⟩
  have hseg {u v : E} (hu : u ∈ Metric.ball (φ x₀) (r / 2)) (hv : v ∈ Metric.ball (φ x₀) (r / 2))
      (t : unitInterval) : u - (t : ℝ) • (v - φ x₀) ∈ φ.target := by
    refine hball ?_
    rw [mem_ball_iff_norm] at hu hv ⊢
    calc ‖u - (t : ℝ) • (v - φ x₀) - φ x₀‖ = ‖(u - φ x₀) - (t : ℝ) • (v - φ x₀)‖ := by
          congr 1; abel
      _ ≤ ‖u - φ x₀‖ + ‖(t : ℝ) • (v - φ x₀)‖ := norm_sub_le _ _
      _ ≤ ‖u - φ x₀‖ + ‖v - φ x₀‖ := by
          gcongr
          rw [norm_smul, Real.norm_of_nonneg t.property.1]
          exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
      _ < r := by linarith
  have hφf : Continuous fun q : W ↦ φ (f q) :=
    φ.continuousOn.comp_continuous (f.continuous.comp continuous_subtypeVal) fun q ↦ q.property.1.1
  have hφg : Continuous fun q : W ↦ φ (g q) :=
    φ.continuousOn.comp_continuous (g.continuous.comp continuous_subtypeVal) fun q ↦ q.property.2.1
  have hsmul : Continuous fun z : unitInterval × W ↦ (z.1 : ℝ) • (φ (g z.2) - φ x₀) :=
    (continuous_subtypeVal.comp continuous_fst).smul
      ((hφg.comp continuous_snd).sub continuous_const)
  refine ⟨W, fun q hq ↦ mem_chartDifferenceDomain.2 ⟨hq.1.1, hq.2.1, ?_⟩,
    ⟨fun z ↦ (φ.symm (φ (f z.2) - (z.1 : ℝ) • (φ (g z.2) - φ x₀)),
      φ.symm (φ (g z.2) - (z.1 : ℝ) • (φ (g z.2) - φ x₀))), ?_⟩, ?_, fun q ↦ ?_, fun q ↦ ?_,
      fun t q ↦ ?_, fun t q hq ↦ ?_⟩
  · simpa [sub_add] using hseg hq.1.2 hq.2.2 1
  · exact .prodMk (φ.symm.continuousOn.comp_continuous ((hφf.comp continuous_snd).sub hsmul)
        fun z ↦ hseg z.2.property.1.2 z.2.property.2.2 z.1)
      (φ.symm.continuousOn.comp_continuous ((hφg.comp continuous_snd).sub hsmul)
        fun z ↦ hseg z.2.property.2.2 z.2.property.2.2 z.1)
  · have h (k : C(P, X)) (hk : k p = x₀) : p ∈ near k :=
      ⟨by simpa [hk] using hx₀, by simpa [hk] using half_pos hr⟩
    exact ⟨h f hf, h g hg⟩
  · simp [φ.left_inv q.property.1.1, φ.left_inv q.property.2.1]
  · simp [sub_add, φ.left_inv hx₀]
  · have h₁ := hseg q.property.1.2 q.property.2.2 t
    have h₂ := hseg q.property.2.2 q.property.2.2 t
    simp only [ContinuousMap.coe_mk]
    rw [φ.symm.injOn.eq_iff h₁ h₂, sub_left_inj, φ.injOn.eq_iff q.property.1.1 q.property.2.1]
  · simp [hq, hf, hg, φ.left_inv hx₀]

end Chart

namespace HomologicalOrientation

/-! ### The intersection index -/

variable {P E : Type} [TopologicalSpace P] [T2Space P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E P] {n : ℕ} (o : HomologicalOrientation P E n)
  {X F : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F X] (oX : HomologicalOrientation X F n) (f g : C(P, X))

/-- The local index of the chart difference of `f` and `g` in the chart `φ`. -/
private def chartIndex (φ : OpenPartialHomeomorph X F) (x₀ : X)
    (p : chartDifferenceDomain φ f g x₀) : ℤ :=
  (o.comap (chartDifferenceDomain φ f g x₀).isOpenEmbedding').localIndex oX
    (chartDifference φ f g x₀) p

/-- At a coincidence which is not isolated, the local index of the chart difference vanishes. -/
private theorem chartIndex_of_frequently {φ : OpenPartialHomeomorph X F} {p : P}
    (hφ : f p ∈ φ.source) (h : f p = g p) (hfg : ∃ᶠ q in 𝓝[≠] p, f q = g q) :
    o.chartIndex oX f g φ (f p) ⟨p, mem_chartDifferenceDomain_of_eq hφ h⟩ = 0 := by
  set U := chartDifferenceDomain φ f g (f p)
  have hpU : p ∈ U := mem_chartDifferenceDomain_of_eq hφ h
  refine localIndex_of_frequently_eq _ _ _ ?_
  rw [← U.isOpenEmbedding'.map_nhdsNE_eq ⟨p, hpU⟩, frequently_map] at hfg
  refine hfg.mono fun q hq ↦ ?_
  rw [(chartDifference_eq_iff hφ q).2 hq, (chartDifference_eq_iff hφ ⟨p, hpU⟩).2 h]

/-- The local index of the chart difference is the same in all charts around the common value. -/
private theorem chartIndex_eq (hF : finrank ℝ F = n) {φ ψ : OpenPartialHomeomorph X F} {p : P}
    (hφ : f p ∈ φ.source) (hψ : f p ∈ ψ.source) (h : f p = g p) :
    o.chartIndex oX f g φ (f p) ⟨p, mem_chartDifferenceDomain_of_eq hφ h⟩ =
      o.chartIndex oX f g ψ (f p) ⟨p, mem_chartDifferenceDomain_of_eq hψ h⟩ := by
  by_cases hfg : ∀ᶠ q in 𝓝[≠] p, f q ≠ g q
  swap
  · have hfg' : ∃ᶠ q in 𝓝[≠] p, f q = g q := by simpa using not_eventually.1 hfg
    rw [o.chartIndex_of_frequently oX f g hφ h hfg', o.chartIndex_of_frequently oX f g hψ h hfg']
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hfg)
  obtain ⟨W, hW, H, hpW, hH0, hH1, hHeq, hHp⟩ :=
    exists_homotopy_chartDifference (φ := φ) (f := f) (g := g) (p := p) rfl h.symm hφ
  let Ω := chartDifferenceDomain ψ (ContinuousMap.fst : C(X × X, X)) ContinuousMap.snd (f p)
  have hΩ : ∀ᶠ q : W in 𝓝 ⟨p, hpW⟩, ∀ t ∈ (univ : Set unitInterval), H (t, q) ∈ Ω := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ ↦ ?_
    refine ((H.continuous.comp continuous_swap).tendsto (⟨p, hpW⟩, t)).eventually
      (Ω.isOpen.mem_nhds ?_)
    rw [Function.comp_apply, Prod.swap_prod_mk, hHp t _ rfl]
    exact mem_chartDifferenceDomain_of_eq (f := ContinuousMap.fst) (g := ContinuousMap.snd)
      (p := (f p, f p)) hψ rfl
  obtain ⟨W₁, hW₁, hW₁o, hpW₁⟩ := _root_.eventually_nhds_iff.1 hΩ
  let W' : Opens W := ⟨W₁ ∩ Subtype.val ⁻¹' V, hW₁o.inter (hVo.preimage continuous_subtypeVal)⟩
  have hj := W.isOpenEmbedding'.comp W'.isOpenEmbedding'
  have hΩ' (t : unitInterval) (q : W') : H (t, q) ∈ Ω := hW₁ q q.property.1 t (mem_univ t)
  have hψU (q : W') : (q : P) ∈ chartDifferenceDomain ψ f g (f p) := by
    have := hΩ' 0 q
    rwa [hH0] at this
  let iφ : C(W', chartDifferenceDomain φ f g (f p)) := ⟨fun q ↦ ⟨q, hW q.val.property⟩, by fun_prop⟩
  let iψ : C(W', chartDifferenceDomain ψ f g (f p)) := ⟨fun q ↦ ⟨q, hψU q⟩, by fun_prop⟩
  let G : ((chartDifference ψ f g (f p)).comp iψ).Homotopy
      ((chartDifference φ f g (f p)).comp iφ) :=
    { toFun z := chartDifference ψ ContinuousMap.fst ContinuousMap.snd (f p)
        ⟨H (z.1, z.2), hΩ' z.1 z.2⟩
      continuous_toFun := by fun_prop
      map_zero_left q := by simp [hH0, iψ]
      map_one_left q := by
        have := (mem_chartDifferenceDomain.1 (hΩ' 1 q)).1
        simp only [hH1, ContinuousMap.fst_apply] at this
        simp only [chartDifference_apply] at this
        simp [hH1, iφ, ψ.left_inv this] }
  have hp' : (⟨p, hpW⟩ : W) ∈ W' := ⟨hpW₁, hpV⟩
  have key := (o.comap hj).localIndex_eq_of_homotopy oX hF G (x := ⟨⟨p, hpW⟩, hp'⟩) (y := f p)
    ((chartDifference_eq_iff hψ _).2 h) ((chartDifference_eq_iff hφ _).2 h) fun t q hq hG ↦ by
      have h₁ := (chartDifference_eq_iff hψ _).1 hG
      exact hV q q.property.2 (fun h ↦ hq (Subtype.ext (Subtype.ext h))) ((hHeq t q).1 h₁)
  rw [o.localIndex_comap_opens oX hF hj (i := iψ) (fun _ ↦ rfl)
      (f := chartDifference ψ f g (f p)) fun _ ↦ rfl,
    o.localIndex_comap_opens oX hF hj (i := iφ) (fun _ ↦ rfl)
      (f := chartDifference φ f g (f p)) fun _ ↦ rfl] at key
  exact key.symm

open Classical in
/-- **The local intersection index** of `f, g : P → X` at `p`, for orientations `o` of `P` and `oX`
of `X`. If `f p = g p = x₀`, it is the local index at `p` of the chart difference
`q ↦ φ⁻¹ (φ (f q) - φ (g q) + φ x₀)`, which takes the value `x₀` exactly at the coincidences of `f`
and `g`. It does not depend on the chart `φ` around `x₀`
(`TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_chartDifference`); the definition
uses the preferred one. It is `0` if `f p ≠ g p`, and also if `p` is not an isolated coincidence. -/
def intersectionIndex (p : P) : ℤ :=
  if h : f p = g p then
    (o.comap (chartDifferenceDomain (chartAt F (f p)) f g (f p)).isOpenEmbedding').localIndex oX
      (chartDifference (chartAt F (f p)) f g (f p))
      ⟨p, mem_chartDifferenceDomain_of_eq (mem_chart_source F (f p)) h⟩
  else 0

/-- The intersection index vanishes away from the coincidences. -/
theorem intersectionIndex_of_ne {p : P} (h : f p ≠ g p) : o.intersectionIndex oX f g p = 0 :=
  dite_eq_right h

/-- **The intersection index is computed in any chart** `φ` around the common value `f p = g p`. -/
theorem intersectionIndex_eq_localIndex_chartDifference (hF : finrank ℝ F = n)
    {φ : OpenPartialHomeomorph X F} {p : P} (hφ : f p ∈ φ.source) (h : f p = g p) :
    o.intersectionIndex oX f g p =
      (o.comap (chartDifferenceDomain φ f g (f p)).isOpenEmbedding').localIndex oX
        (chartDifference φ f g (f p)) ⟨p, mem_chartDifferenceDomain_of_eq hφ h⟩ :=
  (dite_eq_left h).trans (o.chartIndex_eq oX f g hF (mem_chart_source F (f p)) hφ h)

/-- The intersection index vanishes at a coincidence which is not isolated. -/
theorem intersectionIndex_of_frequently_eq {p : P} (h : ∃ᶠ q in 𝓝[≠] p, f q = g q) :
    o.intersectionIndex oX f g p = 0 := by
  by_cases hp : f p = g p
  · exact (dite_eq_left hp).trans
      (o.chartIndex_of_frequently oX f g (mem_chart_source F (f p)) hp h)
  · exact o.intersectionIndex_of_ne oX f g hp

variable {f g} in
/-- **The intersection index depends only on the germs** of the two maps at the point. -/
theorem intersectionIndex_congr (hF : finrank ℝ F = n) {f' g' : C(P, X)} {p : P}
    (hf : f =ᶠ[𝓝 p] f') (hg : g =ᶠ[𝓝 p] g') :
    o.intersectionIndex oX f g p = o.intersectionIndex oX f' g' p := by
  by_cases h : f p = g p
  swap
  · rw [o.intersectionIndex_of_ne oX f g h, o.intersectionIndex_of_ne]
    rwa [← hf.eq_of_nhds, ← hg.eq_of_nhds]
  have h' : f' p = g' p := by rwa [← hf.eq_of_nhds, ← hg.eq_of_nhds]
  have hφ := mem_chart_source F (f p)
  have hφ' : f' p ∈ (chartAt F (f p)).source := hf.eq_of_nhds ▸ hφ
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 (hf.and hg)
  let W : Opens P := ⟨U, hUo⟩ ⊓ chartDifferenceDomain (chartAt F (f p)) f g (f p)
  let i : C(W, chartDifferenceDomain (chartAt F (f p)) f g (f p)) :=
    ⟨fun q ↦ ⟨q, q.property.2⟩, by fun_prop⟩
  let i' : C(W, chartDifferenceDomain (chartAt F (f p)) f' g' (f' p)) :=
    ⟨fun q ↦ ⟨q, by
      rw [mem_chartDifferenceDomain, ← (hU q q.property.1).1, ← (hU q q.property.1).2,
        ← hf.eq_of_nhds]
      exact mem_chartDifferenceDomain.1 q.property.2⟩,
      by fun_prop⟩
  have hpW : p ∈ W := ⟨hpU, mem_chartDifferenceDomain_of_eq hφ h⟩
  rw [o.intersectionIndex_eq_localIndex_chartDifference oX f g hF hφ h,
    o.intersectionIndex_eq_localIndex_chartDifference oX f' g' hF hφ' h']
  have h₁ := o.localIndex_comap_opens oX hF W.isOpenEmbedding' (i := i) (fun _ ↦ rfl)
    (f := chartDifference (chartAt F (f p)) f g (f p))
    (f' := (chartDifference (chartAt F (f p)) f g (f p)).comp i) (fun _ ↦ rfl) ⟨p, hpW⟩
  have h₂ := o.localIndex_comap_opens oX hF W.isOpenEmbedding' (i := i') (fun _ ↦ rfl)
    (f := chartDifference (chartAt F (f p)) f' g' (f' p))
    (f' := (chartDifference (chartAt F (f p)) f g (f p)).comp i) (fun q ↦ by
      simp [i, i', (hU q q.property.1).1, (hU q q.property.1).2, hf.eq_of_nhds]) ⟨p, hpW⟩
  exact h₁.symm.trans h₂

/-- Reversing the orientation of the source negates the intersection index. -/
@[simp]
theorem intersectionIndex_neg_left (hF : finrank ℝ F = n) (p : P) :
    (-o).intersectionIndex oX f g p = -o.intersectionIndex oX f g p := by
  by_cases h : f p = g p
  · have hφ := mem_chart_source F (f p)
    rw [intersectionIndex_eq_localIndex_chartDifference _ oX f g hF hφ h,
      intersectionIndex_eq_localIndex_chartDifference _ oX f g hF hφ h, comap_neg,
      localIndex_neg_left _ _ hF]
  · rw [intersectionIndex_of_ne _ _ _ _ h, intersectionIndex_of_ne _ _ _ _ h, neg_zero]

/-- Reversing the orientation of the target negates the intersection index. -/
@[simp]
theorem intersectionIndex_neg_right (hF : finrank ℝ F = n) (p : P) :
    o.intersectionIndex (-oX) f g p = -o.intersectionIndex oX f g p := by
  by_cases h : f p = g p
  · have hφ := mem_chart_source F (f p)
    rw [intersectionIndex_eq_localIndex_chartDifference _ _ f g hF hφ h,
      intersectionIndex_eq_localIndex_chartDifference _ _ f g hF hφ h,
      localIndex_neg_right _ _ hF]
  · rw [intersectionIndex_of_ne _ _ _ _ h, intersectionIndex_of_ne _ _ _ _ h, neg_zero]

/-- The intersection index of `f` with the constant map at `f p` is the local index of `f` at
`p`. -/
@[simp]
theorem intersectionIndex_const (hF : finrank ℝ F = n) (p : P) :
    o.intersectionIndex oX f (.const P (f p)) p = o.localIndex oX f p := by
  have hφ := mem_chart_source F (f p)
  rw [o.intersectionIndex_eq_localIndex_chartDifference oX f (.const P (f p)) hF hφ rfl]
  have h := o.localIndex_comap oX hF
    (chartDifferenceDomain (chartAt F (f p)) f (.const P (f p)) (f p)).isOpenEmbedding'
    IsOpenEmbedding.id (f := chartDifference (chartAt F (f p)) f (.const P (f p)) (f p)) (g := f)
    (x := ⟨p, mem_chartDifferenceDomain_of_eq hφ rfl⟩) (.of_forall fun q ↦ by
      simp [(chartAt F (f p)).left_inv (mem_chartDifferenceDomain.1 q.property).1])
  rwa [comap_id] at h

/-- **The intersection index in an oriented chart.** Let `φ` be a chart of `X` whose restriction to
an open neighbourhood `S` of `f p` has local index `1` at `f p`, for an orientation `oF` of the
model space. At a coincidence `p` of `f` and `g`, the intersection index is the local index of the
coordinate difference `φ ∘ f - φ ∘ g`, read as a map `δ` defined on an open neighbourhood `W` of
`p`. -/
theorem intersectionIndex_eq_localIndex_sub (hF : finrank ℝ F = n)
    (oF : HomologicalOrientation F F n) {φ : OpenPartialHomeomorph X F} {S : Opens X}
    (hS : (S : Set X) ⊆ φ.source) {φS : C(S, F)} (hφS : ∀ x, φS x = φ x) {p : P} (hp : f p ∈ S)
    (hφ : (oX.comap S.isOpenEmbedding').localIndex oF φS ⟨f p, hp⟩ = 1) (h : f p = g p)
    {W : Opens P} (hpW : p ∈ W) {δ : C(W, F)}
    (hδ : ∀ᶠ q in 𝓝 (⟨p, hpW⟩ : W), δ q = φ (f q) - φ (g q)) :
    o.intersectionIndex oX f g p =
      (o.comap W.isOpenEmbedding').localIndex oF δ ⟨p, hpW⟩ := by
  have hφp := hS hp
  let U := chartDifferenceDomain φ f g (f p)
  let κ : C(U, X) := chartDifference φ f g (f p)
  have hpU : p ∈ U := mem_chartDifferenceDomain_of_eq hφp h
  have hκp : κ ⟨p, hpU⟩ = f p := (chartDifference_eq_iff hφp _).2 h
  have ev₁ : ∀ᶠ q in 𝓝 p, ∃ hq : q ∈ W, δ ⟨q, hq⟩ = φ (f q) - φ (g q) := by
    rw [← W.isOpenEmbedding'.map_nhds_eq ⟨p, hpW⟩, eventually_map]
    exact hδ.mono fun q hq ↦ ⟨q.property, hq⟩
  have ev₂ : ∀ᶠ q in 𝓝 p, ∃ hq : q ∈ U, κ ⟨q, hq⟩ ∈ S := by
    rw [← U.isOpenEmbedding'.map_nhds_eq ⟨p, hpU⟩, eventually_map]
    exact (κ.continuous.continuousAt.eventually_mem (S.isOpen.mem_nhds (by rwa [hκp]))).mono
      fun q hq ↦ ⟨q.property, hq⟩
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1 (ev₁.and ev₂)
  let W₁ : Opens P := ⟨V, hVo⟩
  let i : C(W₁, W) := ⟨fun q ↦ ⟨q, (hV q q.property).1.1⟩, by fun_prop⟩
  let i' : C(W₁, U) := ⟨fun q ↦ ⟨q, (hV q q.property).2.1⟩, by fun_prop⟩
  let κ₁ : C(W₁, S) := ⟨fun q ↦ ⟨κ (i' q), (hV q q.property).2.2⟩, by fun_prop⟩
  have hκ₁ : κ₁ ⟨p, hpV⟩ = ⟨f p, hp⟩ := Subtype.ext hκp
  have hφinj : ∀ x, φS x = φS (κ₁ ⟨p, hpV⟩) → x = κ₁ ⟨p, hpV⟩ := fun x hx ↦
    Subtype.ext (φ.injOn (hS x.property) (hS (κ₁ _).property) (by rwa [hφS, hφS] at hx))
  -- `κ` lands in `S` near `p`, and `φ` straightens it to a translate of `δ`.
  have h₁ : (o.comap W₁.isOpenEmbedding').localIndex (oX.comap S.isOpenEmbedding') κ₁ ⟨p, hpV⟩ =
      o.intersectionIndex oX f g p := by
    refine Eq.trans ?_ ((o.localIndex_comap_opens oX hF W₁.isOpenEmbedding' (i := i')
      (fun _ ↦ rfl) (f := κ) (f' := κ.comp i') (fun _ ↦ rfl) ⟨p, hpV⟩).trans
        (o.intersectionIndex_eq_localIndex_chartDifference oX f g hF hφp h).symm)
    have := (o.comap W₁.isOpenEmbedding').localIndex_comap oX hF IsOpenEmbedding.id
      S.isOpenEmbedding' (f := κ₁) (g := κ.comp i') (x := ⟨p, hpV⟩) (.of_forall fun _ ↦ rfl)
    rwa [comap_id] at this
  have hcomp : φS.comp κ₁ = (ContinuousMap.addRight (φ (f p))).comp (δ.comp i) := by
    ext q
    have hq := mem_chartDifferenceDomain.1 (i' q).property
    simp only [ContinuousMap.comp_apply, hφS, ContinuousMap.coe_addRight]
    rw [show δ (i q) = _ from (hV q q.property).1.2]
    exact φ.right_inv hq.2.2
  have h₂ := (o.comap W₁.isOpenEmbedding').localIndex_comp (oX.comap S.isOpenEmbedding') oF hF
    (f := κ₁) (g := φS) (x := ⟨p, hpV⟩)
    (eventually_nhdsWithin_of_forall fun x hx hx' ↦ hx (hφinj x hx'))
  have h₃ := (o.comap W₁.isOpenEmbedding').localIndex_comp oF oF hF
    (f := δ.comp i) (g := ContinuousMap.addRight (φ (f p))) (x := ⟨p, hpV⟩)
    (eventually_nhdsWithin_of_forall fun x hx hx' ↦ hx (add_right_cancel hx'))
  rw [hκ₁, hφ, one_mul, hcomp] at h₂
  rw [localIndex_addRight oF hF, one_mul] at h₃
  rw [← h₁, ← h₂, h₃, o.localIndex_comap_opens oF hF W₁.isOpenEmbedding' (i := i) (fun _ ↦ rfl)
    (f := δ) fun _ ↦ rfl]
  rfl

end HomologicalOrientation

end TauCeti
