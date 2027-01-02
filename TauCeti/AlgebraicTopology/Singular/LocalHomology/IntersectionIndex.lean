/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.Topology.OpenPartialHomeomorph.ChartDifference
public import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# The local intersection index of two maps

Let `P` and `X` be topological manifolds of the same dimension `n`, oriented by `o` and `oX`, and
let `f, g : P → X` be continuous. A *coincidence* of `f` and `g` is a point `p` with `f p = g p`.
In a chart `φ` of `X` around `x₀ = f p`, the coincidences near `p` are the zeros of the coordinate
difference `φ ∘ f - φ ∘ g`. This file counts an isolated coincidence by the local index
(`TauCeti.HomologicalOrientation.localIndex`) of that difference.

To avoid orienting the model space, the difference is read back in `X`: the **chart difference**
`φ.chartDifference f g x₀`, given by `q ↦ φ⁻¹ (φ (f q) - φ (g q) + φ x₀)`, is defined near
`p`, and takes the value `x₀` exactly at the coincidences. Its local index at `p`, for the
orientations `o` and `oX`, is the **intersection index** `o.intersectionIndex oX f g p`. It is `0`
if `p` is not a coincidence, and also if `p` is not an isolated one.

The definition uses the preferred chart at `f p`, but any chart around `f p` gives the same integer
(`TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_chartDifference`). The proof goes
through `X × X`. Near `p` the map `(f, g)` is homotopic to `(d, x₀)`, where `d` is the chart
difference for `φ`, through maps meeting the diagonal only at the coincidences
(`OpenPartialHomeomorph.exists_homotopy_chartDifference`). Composing this homotopy with the chart
difference of the two projections `X × X → X` for a second chart `ψ` joins the chart differences of
`f` and `g` for `ψ` and for `φ`.

If a chart `φ` carries `oX` at `f p` to an orientation of the model space, the intersection index is
the local index of `φ ∘ f - φ ∘ g` itself for that orientation
(`TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_sub`). If moreover a continuous
map `Φ`, defined on all of `X`, agrees with `φ` near `f p`, it is the local index of `Φ ∘ f - Φ ∘ g`
(`TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_comp_sub`).

When `P = M × N` is a product of manifolds of complementary dimensions, and `f` and `g` factor
through the two projections, the coincidences are the intersection points of the two maps, and the
index counts them with signs. For maps `f` and `g` of closed oriented `p`-manifolds `M` and `N` into
a closed connected oriented smooth `2p`-manifold, with finitely many coincidences, the homological
intersection number is `(-1)ᵖᵖ` times the sum of the indices
(`TauCeti.Geometry.Manifold.IntersectionNumber`). So for odd `p` the index is the negative of the
usual local intersection number, which compares the orientation of `TM ⊕ TN` with that of `TX`, and
for even `p`, such as for surfaces in a four-manifold, the two agree.

## Main definitions

* `TauCeti.HomologicalOrientation.intersectionIndex`: the local intersection index of two maps at a
  point.

## Main results

* `TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_chartDifference`: the
  intersection index is computed in any chart.
* `TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_sub`: in an oriented chart, it is
  the local index of the coordinate difference, read on an open neighbourhood of the point;
  `TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_of_eventually_eq_sub` is the case
  of a coordinate difference which extends to the whole source.
* `TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_comp_sub`: it is the local index
  of `Φ ∘ f - Φ ∘ g`, for a globally defined map `Φ` with the germ of an oriented chart.
* `TauCeti.HomologicalOrientation.intersectionIndex_comap`: it is natural under open embeddings of
  the source and the target.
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
open OpenPartialHomeomorph (mem_chartDifferenceDomain mem_chartDifferenceDomain_of_eq
  chartDifference_apply chartDifference_eq_iff exists_homotopy_chartDifference)

namespace TauCeti

namespace HomologicalOrientation

/-! ### The intersection index -/

variable {P E : Type} [TopologicalSpace P] [T2Space P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E P] {n : ℕ} (o : HomologicalOrientation P E n)
  {X F : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F X] (oX : HomologicalOrientation X F n) (f g : C(P, X))

/-- The local index of the chart difference of `f` and `g` in the chart `φ`. -/
private def chartIndex (φ : OpenPartialHomeomorph X F) (x₀ : X)
    (p : φ.chartDifferenceDomain f g x₀) : ℤ :=
  (o.comap (φ.chartDifferenceDomain f g x₀).isOpenEmbedding').localIndex oX
    (φ.chartDifference f g x₀) p

/-- At a coincidence which is not isolated, the local index of the chart difference vanishes. -/
private theorem chartIndex_of_frequently {φ : OpenPartialHomeomorph X F} {p : P}
    (hφ : f p ∈ φ.source) (h : f p = g p) (hfg : ∃ᶠ q in 𝓝[≠] p, f q = g q) :
    o.chartIndex oX f g φ (f p) ⟨p, mem_chartDifferenceDomain_of_eq hφ h⟩ = 0 := by
  set U := φ.chartDifferenceDomain f g (f p)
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
  let Ω := ψ.chartDifferenceDomain (ContinuousMap.fst : C(X × X, X)) ContinuousMap.snd (f p)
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
  have hψU (q : W') : (q : P) ∈ ψ.chartDifferenceDomain f g (f p) := by
    have := mem_chartDifferenceDomain.1 (hΩ' 0 q)
    rw [hH0] at this
    exact mem_chartDifferenceDomain.2 this
  let iφ : C(W', φ.chartDifferenceDomain f g (f p)) := ⟨fun q ↦ ⟨q, hW q.val.property⟩, by fun_prop⟩
  let iψ : C(W', ψ.chartDifferenceDomain f g (f p)) := ⟨fun q ↦ ⟨q, hψU q⟩, by fun_prop⟩
  let G : ((ψ.chartDifference f g (f p)).comp iψ).Homotopy
      ((φ.chartDifference f g (f p)).comp iφ) :=
    { toFun z := ψ.chartDifference ContinuousMap.fst ContinuousMap.snd (f p)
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
      (f := ψ.chartDifference f g (f p)) fun _ ↦ rfl,
    o.localIndex_comap_opens oX hF hj (i := iφ) (fun _ ↦ rfl)
      (f := φ.chartDifference f g (f p)) fun _ ↦ rfl] at key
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
    (o.comap ((chartAt F (f p)).chartDifferenceDomain f g (f p)).isOpenEmbedding').localIndex oX
      ((chartAt F (f p)).chartDifference f g (f p))
      ⟨p, mem_chartDifferenceDomain_of_eq (mem_chart_source F (f p)) h⟩
  else 0

/-- The intersection index vanishes away from the coincidences. -/
@[simp]
theorem intersectionIndex_of_ne {p : P} (h : f p ≠ g p) : o.intersectionIndex oX f g p = 0 :=
  dite_eq_right h

/-- When the coincidences of `f` and `g` are finitely many, the sum of the intersection indices
over all points is the sum over the coincidences. -/
theorem finsum_intersectionIndex_eq_sum (hfin : {x | f x = g x}.Finite) :
    ∑ᶠ x, o.intersectionIndex oX f g x = ∑ x ∈ hfin.toFinset, o.intersectionIndex oX f g x :=
  finsum_eq_sum_of_support_subset _ fun x hx ↦ by
    rw [Set.Finite.coe_toFinset]
    exact by_contra fun hne ↦ hx (o.intersectionIndex_of_ne oX f g hne)

/-- **The intersection index is computed in any chart** `φ` around the common value `f p = g p`. -/
theorem intersectionIndex_eq_localIndex_chartDifference (hF : finrank ℝ F = n)
    {φ : OpenPartialHomeomorph X F} {p : P} (hφ : f p ∈ φ.source) (h : f p = g p) :
    o.intersectionIndex oX f g p =
      (o.comap (φ.chartDifferenceDomain f g (f p)).isOpenEmbedding').localIndex oX
        (φ.chartDifference f g (f p)) ⟨p, mem_chartDifferenceDomain_of_eq hφ h⟩ :=
  (dite_eq_left h).trans (o.chartIndex_eq oX f g hF (mem_chart_source F (f p)) hφ h)

/-- The intersection index vanishes at a coincidence which is not isolated. -/
theorem intersectionIndex_of_frequently_eq {p : P} (h : ∃ᶠ q in 𝓝[≠] p, f q = g q) :
    o.intersectionIndex oX f g p = 0 := by
  by_cases hp : f p = g p
  · exact (dite_eq_left hp).trans
      (o.chartIndex_of_frequently oX f g (mem_chart_source F (f p)) hp h)
  · exact o.intersectionIndex_of_ne oX f g hp

variable {f g} in
/-- **The intersection index is natural under open embeddings.** Let `j : W → P` and `k : Y → X` be
open embeddings, and let `f', g' : W → Y` satisfy `f ∘ j = k ∘ f'` and `g ∘ j = k ∘ g'` near `w`.
The intersection index of `f'` and `g'` at `w`, for the orientations pulled back along `j` and `k`,
is that of `f` and `g` at `j w`. So the intersection index can be computed on open subsets of `P`
and `X`. -/
theorem intersectionIndex_comap (hF : finrank ℝ F = n) {W Y : Type} [TopologicalSpace W]
    [T2Space W] [ChartedSpace E W] [TopologicalSpace Y] [T2Space Y] [ChartedSpace F Y] {j : W → P}
    (hj : IsOpenEmbedding j) {k : Y → X} (hk : IsOpenEmbedding k) {f' g' : C(W, Y)} {w : W}
    (hf : ∀ᶠ q in 𝓝 w, f (j q) = k (f' q)) (hg : ∀ᶠ q in 𝓝 w, g (j q) = k (g' q)) :
    (o.comap hj).intersectionIndex (oX.comap hk) f' g' w = o.intersectionIndex oX f g (j w) := by
  have hfw := hf.self_of_nhds
  have hgw := hg.self_of_nhds
  by_cases h : f' w = g' w
  swap
  · rw [intersectionIndex_of_ne _ _ _ _ h, o.intersectionIndex_of_ne oX f g]
    rwa [hfw, hgw, hk.injective.ne_iff]
  have h' : f (j w) = g (j w) := by rw [hfw, hgw, h]
  have : Nonempty Y := ⟨f' w⟩
  -- Compute both sides in a chart `φ` of `X` and in its pull-back `ψ` along `k`.
  let φ := chartAt F (f (j w))
  let ψ : OpenPartialHomeomorph Y F := (hk.toOpenPartialHomeomorph k).trans φ
  have hφ : f (j w) ∈ φ.source := mem_chart_source F _
  have hψ : f' w ∈ ψ.source := by simpa [ψ, ← hfw] using hφ
  obtain ⟨S, hS, hSo, hwS⟩ := _root_.eventually_nhds_iff.1 (hf.and hg)
  let W₁ : Opens W := ⟨S, hSo⟩ ⊓ ψ.chartDifferenceDomain f' g' (f' w)
  have hwW₁ : w ∈ W₁ := ⟨hwS, mem_chartDifferenceDomain_of_eq hψ h⟩
  have hW₁ (q : W₁) : j q ∈ φ.chartDifferenceDomain f g (f (j w)) := by
    have := mem_chartDifferenceDomain.1 q.property.2
    rw [mem_chartDifferenceDomain, (hS q q.property.1).1, (hS q q.property.1).2, hfw]
    simp only [ψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.coe_trans] at this
    exact ⟨this.1.2, this.2.1.2, this.2.2.1⟩
  let i : C(W₁, ψ.chartDifferenceDomain f' g' (f' w)) := ⟨fun q ↦ ⟨q, q.property.2⟩, by fun_prop⟩
  let i' : C(W₁, φ.chartDifferenceDomain f g (f (j w))) :=
    ⟨fun q ↦ ⟨j q, hW₁ q⟩, (hj.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hjW := hj.comp W₁.isOpenEmbedding'
  have hi' : IsOpenEmbedding i' :=
    (IsOpenEmbedding.of_comp_iff i' (Opens.isOpenEmbedding' _)).1 hjW
  have h₁ := (o.comap hj).localIndex_comap_opens (oX.comap hk) hF W₁.isOpenEmbedding' (i := i)
    (fun _ ↦ rfl) (f := ψ.chartDifference f' g' (f' w))
    (f' := (ψ.chartDifference f' g' (f' w)).comp i) (fun _ ↦ rfl) ⟨w, hwW₁⟩
  have h₂ := (o.comap (φ.chartDifferenceDomain f g (f (j w))).isOpenEmbedding').localIndex_comap oX
    hF hi' hk (f := (ψ.chartDifference f' g' (f' w)).comp i)
    (g := φ.chartDifference f g (f (j w))) (x := ⟨w, hwW₁⟩) (.of_forall fun q ↦ by
      have ht := (mem_chartDifferenceDomain.1 q.property.2).2.2
      simp only [ψ, OpenPartialHomeomorph.trans_target] at ht
      have hr := hk.toOpenPartialHomeomorph_right_inv k (by simpa using ht.2)
      simpa [i, i', ψ, (hS q q.property.1).1, (hS q q.property.1).2, hfw] using hr.symm)
  rw [o.comap_comap_of_comp_eq hj _ hjW rfl] at h₁
  rw [o.comap_comap_of_comp_eq _ hi' hjW rfl] at h₂
  rw [intersectionIndex_eq_localIndex_chartDifference _ _ f' g' hF hψ h,
    o.intersectionIndex_eq_localIndex_chartDifference oX f g hF hφ h']
  exact h₁.symm.trans h₂

variable {f g} in
/-- **The intersection index depends only on the germs** of the two maps at the point. -/
theorem intersectionIndex_congr (hF : finrank ℝ F = n) {f' g' : C(P, X)} {p : P}
    (hf : f =ᶠ[𝓝 p] f') (hg : g =ᶠ[𝓝 p] g') :
    o.intersectionIndex oX f g p = o.intersectionIndex oX f' g' p := by
  have h := o.intersectionIndex_comap oX hF .id .id (f := f') (g := g') hf.symm hg.symm
  rwa [comap_id, comap_id] at h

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
    ((chartAt F (f p)).chartDifferenceDomain f (.const P (f p)) (f p)).isOpenEmbedding'
    IsOpenEmbedding.id (f := (chartAt F (f p)).chartDifference f (.const P (f p)) (f p)) (g := f)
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
  let U := φ.chartDifferenceDomain f g (f p)
  let κ : C(U, X) := φ.chartDifference f g (f p)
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
    exact (congrArg φ (OpenPartialHomeomorph.chartDifference_apply φ f g (f p) (i' q))).trans
      (φ.right_inv hq.2.2)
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
  -- `i ⟨p, hpV⟩` is `⟨p, hpW⟩` by the definition of `i`.
  rfl

/-- **The intersection index in an oriented chart, with a globally defined difference.** Let `φ` be
a chart of `X` whose restriction to an open neighbourhood `S` of `f p` has local index `1` at `f p`,
for an orientation `oF` of the model space. At a coincidence `p` of `f` and `g`, the intersection
index is the local index at `p` of any continuous map `δ` on `P` which agrees near `p` with the
coordinate difference `φ ∘ f - φ ∘ g`. -/
theorem intersectionIndex_eq_localIndex_of_eventually_eq_sub (hF : finrank ℝ F = n)
    (oF : HomologicalOrientation F F n) {φ : OpenPartialHomeomorph X F} {S : Opens X}
    (hS : (S : Set X) ⊆ φ.source) {φS : C(S, F)} (hφS : ∀ x, φS x = φ x) {p : P} (hp : f p ∈ S)
    (hφ : (oX.comap S.isOpenEmbedding').localIndex oF φS ⟨f p, hp⟩ = 1) (h : f p = g p)
    {δ : C(P, F)} (hδ : ∀ᶠ q in 𝓝 p, δ q = φ (f q) - φ (g q)) :
    o.intersectionIndex oX f g p = o.localIndex oF δ p := by
  have hδ' : ∀ᶠ q : (⊤ : Opens P) in 𝓝 ⟨p, mem_univ p⟩, δ q = φ (f q) - φ (g q) :=
    (continuous_subtypeVal.tendsto (⟨p, mem_univ p⟩ : (⊤ : Opens P))).eventually hδ
  rw [o.intersectionIndex_eq_localIndex_sub oX f g hF oF hS hφS hp hφ h (W := ⊤) (mem_univ p)
    (δ := δ.comp ⟨Subtype.val, continuous_subtypeVal⟩) hδ']
  exact o.localIndex_comap_comp oF hF (⊤ : Opens P).isOpenEmbedding' δ ⟨p, mem_univ p⟩

variable {f g} in
/-- **The intersection index through a map with the germ of a chart.** Let `f` and `g` agree at
`p`, and let `Φ : X → F` be a continuous map which agrees near `f p` with a chart `φ` of `X` and has
local index `1` at `f p`, for an orientation `oF` of the model space. The intersection index of `f`
and `g` at `p` is the local index of `Φ ∘ f - Φ ∘ g`. -/
theorem intersectionIndex_eq_localIndex_comp_sub (hF : finrank ℝ F = n)
    (oF : HomologicalOrientation F F n) {φ : OpenPartialHomeomorph X F} {p : P}
    (hp : f p ∈ φ.source) {Φ : C(X, F)} (hΦ : Φ =ᶠ[𝓝 (f p)] φ)
    (hΦ₁ : oX.localIndex oF Φ (f p) = 1) (h : f p = g p) :
    o.intersectionIndex oX f g p = o.localIndex oF (Φ.comp f - Φ.comp g) p := by
  -- An open set `S` on which `Φ` is the chart `φ`.
  obtain ⟨T, hT, hTo, hpT⟩ := _root_.eventually_nhds_iff.1 hΦ
  let S : Opens X := ⟨T ∩ φ.source, hTo.inter φ.open_source⟩
  have hpS : f p ∈ S := ⟨hpT, hp⟩
  have hφS := oX.localIndex_comap_comp oF hF S.isOpenEmbedding' Φ ⟨f p, hpS⟩
  refine o.intersectionIndex_eq_localIndex_of_eventually_eq_sub oX f g hF oF (S := S)
    inter_subset_right (fun x ↦ hT x x.property.1) hpS (hφS.trans hΦ₁) h ?_
  filter_upwards [f.continuous.continuousAt.eventually hΦ,
    g.continuous.continuousAt.eventually (p := fun y ↦ Φ y = φ y) (h ▸ hΦ)] with q h₁ h₂
  simp [h₁, h₂]

end HomologicalOrientation

end TauCeti
