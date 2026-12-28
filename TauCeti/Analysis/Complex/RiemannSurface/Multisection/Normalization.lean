/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FiberMultiset
public import TauCeti.Analysis.Complex.RiemannSurface.Multisection.Branches
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.Instances.Comap.Basic
import TauCeti.Geometry.Manifold.Instances.PunctureFilling

/-!
# The normalization of a multisection over a compact Riemann surface

Let `M` be a compact Riemann surface, `π : E → M` a continuous map and `R` a multisection of `π`: a
family `R y` of finite multisets of points of `E` over the points `y` of `M`. If near every point
the multigraph of `R` is a finite union of branches (`MultisectionBranches`), then it has a global
normalization: finitely many compact connected Riemann surfaces `S_c` with multiplicities `N_c`,
nonconstant holomorphic maps `p_c : S_c → M`, and continuous maps `u_c : S_c → E` over them, with
`R y = ∑ c, N_c • u_c (p_c⁻¹ y)`, the fibres being counted with local multiplicity. The maps `u_c`
are jointly injective off a finite set.

## The construction

Finitely many of the discs carrying branches cover `M`; let `T` be the set of their centres. Off the
fibres over `T`, the multigraph projects to `M` by a local homeomorphism, along which it inherits
the complex structure of `M`. Its ends are the punctured discs of the branches at the points of `T`,
and filling the punctures gives a compact Riemann surface, on which the multiplicity is locally
constant. The surfaces `S_c` are its connected components.

## Main definitions

* `TauCeti.RiemannSurface.MultisectionNormalization R`: a normalization of the multisection `R`.

## Main results

* `TauCeti.RiemannSurface.exists_multisectionNormalization`: a multisection of a compact Riemann
  surface with branches at every point has a normalization, whose maps are locally branches composed
  with holomorphic functions.
* `TauCeti.RiemannSurface.MultisectionNormalization.card_eq_sum_mult_mul_degree`: the number of
  points of the multisection is the total degree `∑ c, N_c * deg p_c`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §8, Theorems 8.4
  and 8.9.
* E. Girondo, G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins d'Enfants*,
  London Mathematical Society Student Texts 79, §1.2.7.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- The unit disc of `ℂ`, as a subtype. -/
local notation "𝔻" => Set.Elem (ball (0 : ℂ) 1)

/-- The punctured unit disc of `ℂ`, as a subtype. -/
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

namespace RiemannSurface

open MultisectionBranches PunctureFilling

section Construction

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace E]
  {R : M → Multiset E} {π : E → M} {B : ∀ x, MultisectionBranches R x}

/-- The base coordinate of a branch has the number of sheets as local multiplicity at `0`. -/
private theorem localMultiplicity_base_zero [IsManifold 𝓘(ℂ) ω M] {x : M} (a : (B x).Branch) :
    localMultiplicity ((B x).base a) 0 = (B x).sheets a := by
  have : IsManifold 𝓘(ℂ) 1 M := .of_le (n := ω) le_top
  have hpow : localMultiplicity (fun t : ℂ ↦ (B x).chart x + t ^ (B x).sheets a) 0 =
      (B x).sheets a := by
    refine Eq.trans ?_ (localMultiplicity_pow_zero ((B x).sheets a))
    simp only [localMultiplicity_eq_analyticOrderNatAt_sub, add_sub_add_left_eq_sub]
  have h0 : (B x).chart x + 0 ^ (B x).sheets a = (B x).chart x := by
    rw [zero_pow ((B x).sheets_pos a).ne', add_zero]
  have hsymm : ∀ᶠ z in 𝓝 ((B x).chart x), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (B x).chart.symm z := by
    filter_upwards [(B x).chart.open_target.mem_nhds ((B x).mem_chart_target)] with z hz
    exact ((contMDiffOn_symm_of_mem_maximalAtlas (B x).chart_mem_maximalAtlas).contMDiffAt
      ((B x).chart.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hbase : (B x).base a = (B x).chart.symm ∘ fun t ↦ (B x).chart x + t ^ (B x).sheets a :=
    funext (base_apply a)
  rw [hbase, localMultiplicity_comp_of_eventually_mdifferentiableAt (by rwa [h0])
    (.of_forall fun t ↦ DifferentiableAt.mdifferentiableAt (by fun_prop)), hpow, h0,
    (localMultiplicity_eq_one_iff hsymm).2 ⟨(B x).chart.target,
      (B x).chart.open_target.mem_nhds ((B x).mem_chart_target), (B x).chart.symm.injOn⟩, one_mul]

/-! ### The punctures -/

/-- Finitely many points `T` whose discs of branches cover the base, each with a radius `q x` such
that the disc of radius `q x` about `x` contains no other point of `T`. -/
private structure IsPunctureSet (B : ∀ x, MultisectionBranches R x) (T : Finset M) (q : M → ℝ) :
    Prop where
  pos : ∀ x, 0 < q x
  le_radius : ∀ x, q x ≤ (B x).radius
  eq_of_mem : ∀ x, ∀ y ∈ T, y ∈ (B x).chart.source → ‖(B x).chart y - (B x).chart x‖ < q x → y = x
  exists_mem : ∀ y, ∃ x ∈ T, y ∈ (B x).chart.source ∧
    ‖(B x).chart y - (B x).chart x‖ < (B x).radius

/-- A compact surface has a finite set of punctures. -/
private theorem exists_isPunctureSet [CompactSpace M] [T2Space M]
    (B : ∀ x, MultisectionBranches R x) : ∃ T q, IsPunctureSet B T q := by
  let U (x : M) (r : ℝ) : Set M := (B x).chart.source ∩ (B x).chart ⁻¹' ball ((B x).chart x) r
  have hU (x : M) {r : ℝ} (hr : 0 < r) : U x r ∈ 𝓝 x :=
    ((B x).chart.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨(B x).mem_chart_source, mem_ball_self hr⟩
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ U x (B x).radius)
    fun x _ ↦ hU x (B x).radius_pos
  have hq (x : M) : ∃ r > 0, r ≤ (B x).radius ∧ ∀ y ∈ T, y ∈ (B x).chart.source →
      ‖(B x).chart y - (B x).chart x‖ < r → y = x := by
    have hV : ((T : Set M) \ {x})ᶜ ∈ 𝓝 x :=
      (T.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1
      ((B x).chart.symm.continuousAt ((B x).mem_chart_target) |>.preimage_mem_nhds
        (by rwa [(B x).chart.left_inv ((B x).mem_chart_source)]))
    refine ⟨min r (B x).radius, lt_min hr (B x).radius_pos, min_le_right _ _, fun y hy hys hyr ↦ ?_⟩
    have := hrV (mem_ball_iff_norm.2 (hyr.trans_le (min_le_left _ _)))
    rw [mem_preimage, (B x).chart.left_inv hys] at this
    by_contra hyx
    exact this ⟨hy, hyx⟩
  choose q hq using hq
  refine ⟨T, q, fun x ↦ (hq x).1, fun x ↦ (hq x).2.1, fun x ↦ (hq x).2.2, fun y ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hT (mem_univ y))
  exact ⟨x, hx, hxy.1, by simpa [dist_eq_norm] using hxy.2⟩

/-! ### The punctured multigraph -/

variable (R π) in
/-- The multigraph with the fibres over the finite set `T` removed. -/
private def puncturedMultigraph (T : Finset M) : Set E := {e | e ∈ multigraph R ∧ π e ∉ T}

variable {T : Finset M} {q : M → ℝ}

omit [ChartedSpace ℂ M] in
private theorem nhdsWithin_puncturedMultigraph [T2Space M] (hπ : Continuous π)
    (e : puncturedMultigraph R π T) : map Subtype.val (𝓝 e) = 𝓝[multigraph R] (e : E) := by
  rw [map_nhds_subtypeVal]
  exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hπ.continuousAt.preimage_mem_nhds
    (T.finite_toSet.isClosed.isOpen_compl.mem_nhds e.property.2)))

/-- Every point of the punctured multigraph lies on a branch at a point of `T`, off its centre. -/
private theorem IsPunctureSet.exists_disc_eq (h : IsPunctureSet B T q)
    (hR : ∀ y, ∀ e ∈ R y, π e = y) (e : puncturedMultigraph R π T) :
    ∃ x ∈ T, ∃ a, ∃ t ∈ (B x).domain a, t ≠ 0 ∧ (B x).disc a t = e := by
  obtain ⟨x, hx, hs, hr⟩ := h.exists_mem (π e)
  obtain ⟨a, t, ht, hte⟩ := MultisectionBranches.exists_disc_eq (B := B x) hs hr
    (mem_of_mem_multigraph hR e.property.1)
  have htd : t ∈ (B x).domain a := mem_domain.2 (ht ▸ hr)
  refine ⟨x, hx, a, t, htd, fun h0 ↦ e.property.2 ?_, hte⟩
  rw [← hte, proj_disc hR htd, h0, base_zero]
  exact hx

variable [T2Space M] [T2Space E]

/-- The projection of the punctured multigraph is a local homeomorphism. -/
private theorem IsPunctureSet.isLocalHomeomorph (h : IsPunctureSet B T q)
    (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y) :
    IsLocalHomeomorph fun e : puncturedMultigraph R π T ↦ π e := by
  have hc : Continuous fun e : puncturedMultigraph R π T ↦ π e := hπ.comp continuous_subtypeVal
  have ho : IsOpenMap fun e : puncturedMultigraph R π T ↦ π e := by
    refine isOpenMap_iff_nhds_le.2 fun e ↦ ?_
    obtain ⟨x, -, a, t, ht, h0, hte⟩ := h.exists_disc_eq hR e
    have := map_proj_nhdsWithin hπ hR ht h0
    rw [hte, ← nhdsWithin_puncturedMultigraph hπ, map_map, ← proj_disc hR ht, hte] at this
    exact this.ge
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun e ↦ ?_
  obtain ⟨x, -, a, t, ht, h0, hte⟩ := h.exists_disc_eq hR e
  obtain ⟨ψ, -, -, hψ⟩ := exists_contMDiffAt_inverse hπ hR ht h0
  rw [hte, ← nhdsWithin_puncturedMultigraph hπ, eventually_map] at hψ
  obtain ⟨U, hU, hUo, heU⟩ := eventually_nhds_iff.1 hψ
  refine ⟨U, hUo.mem_nhds heU, .of_continuous_injective_isOpenMap (hc.comp continuous_subtypeVal)
    (fun z z' hz ↦ Subtype.ext (Subtype.ext ?_)) (ho.comp hUo.isOpenMap_subtypeVal)⟩
  rw [← hU z z.property, ← hU z' z'.property]
  exact congrArg _ (congrArg ψ hz)

/-! ### The ends -/

variable (B T) in
/-- The ends of the punctured multigraph: the branches at the points of `T`. -/
private abbrev End : Type _ := Σ x : T, (B x).Branch

/-- The scale of an end: a `k`-th root of the radius `q x`. -/
private def scale (q : M → ℝ) (i : End B T) : ℝ := q i.1 ^ (((B i.1).sheets i.2 : ℝ)⁻¹)

variable (h : IsPunctureSet B T q)
include h

namespace IsPunctureSet

omit [T2Space M] [T2Space E] in
private theorem scale_pos (i : End B T) : 0 < scale q i := Real.rpow_pos_of_pos (h.pos _) _

omit [T2Space M] [T2Space E] in
private theorem scale_pow (i : End B T) : scale q i ^ (B i.1).sheets i.2 = q i.1 :=
  Real.rpow_inv_natCast_pow (h.pos _).le ((B i.1).sheets_pos i.2).ne'

omit [T2Space M] [T2Space E] in
private theorem norm_scale_mul_pow (i : End B T) (w : ℂ) :
    ‖((scale q i : ℂ) * w) ^ (B i.1).sheets i.2‖ = q i.1 * ‖w‖ ^ (B i.1).sheets i.2 := by
  rw [mul_pow, norm_mul, ← Complex.ofReal_pow, h.scale_pow, Complex.norm_real, norm_pow,
    Real.norm_of_nonneg (h.pos _).le]

omit [T2Space M] [T2Space E] in
private theorem norm_scale_mul_pow_lt (i : End B T) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖((scale q i : ℂ) * w) ^ (B i.1).sheets i.2‖ < q i.1 := by
  rw [h.norm_scale_mul_pow]
  exact mul_lt_of_lt_one_right (h.pos _)
    (pow_lt_one₀ (norm_nonneg _) hw ((B i.1).sheets_pos i.2).ne')

omit [T2Space M] [T2Space E] in
private theorem scale_mul_mem_domain (i : End B T) {w : ℂ} (hw : ‖w‖ < 1) :
    (scale q i : ℂ) * w ∈ (B i.1).domain i.2 :=
  mem_domain.2 ((h.norm_scale_mul_pow_lt i hw).trans_le (h.le_radius _))

omit [T2Space M] [T2Space E] in
private theorem scale_mul_ne_zero (i : End B T) {w : ℂ} (hw : w ≠ 0) : (scale q i : ℂ) * w ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (h.scale_pos i).ne') hw

omit [T2Space M] [T2Space E] in
private theorem disc_scale_mul_mem (hR : ∀ y, ∀ e ∈ R y, π e = y) (i : End B T) (w : 𝔻*) :
    (B i.1).disc i.2 (scale q i * w) ∈ puncturedMultigraph R π T := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.property.1
  have hd := h.scale_mul_mem_domain i hw
  refine ⟨disc_mem_multigraph hd, fun hT ↦ ?_⟩
  rw [proj_disc hR hd] at hT
  refine base_ne hd (h.scale_mul_ne_zero i w.property.2)
    (h.eq_of_mem _ _ hT (base_mem_source hd) ?_)
  rw [chart_base hd, add_sub_cancel_left]
  exact h.norm_scale_mul_pow_lt i hw

/-- The punctured disc at an end of the punctured multigraph. -/
private def endDisc (hR : ∀ y, ∀ e ∈ R y, π e = y) (i : End B T) (w : 𝔻*) :
    puncturedMultigraph R π T :=
  ⟨(B i.1).disc i.2 (scale q i * w), h.disc_scale_mul_mem hR i w⟩

omit [T2Space M] [T2Space E] in
private theorem proj_endDisc (hR : ∀ y, ∀ e ∈ R y, π e = y) (i : End B T) (w : 𝔻*) :
    π (h.endDisc hR i w) = (B i.1).base i.2 (scale q i * w) :=
  proj_disc hR (h.scale_mul_mem_domain i (mem_ball_zero_iff.1 w.property.1))

private theorem isOpenEmbedding_endDisc (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y)
    (i : End B T) : IsOpenEmbedding (h.endDisc hR i) := by
  have hdom (w : 𝔻*) := h.scale_mul_mem_domain i (mem_ball_zero_iff.1 w.property.1)
  refine .of_continuous_injective_isOpenMap ?_ (fun w w' hw ↦ ?_) (isOpenMap_iff_nhds_le.2
    fun w ↦ ?_)
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun w ↦ ?_) _
    exact ContinuousAt.comp (g := (B i.1).disc i.2) (continuousAt_disc (hdom w)) (by fun_prop)
  · have := (eq_and_eq_of_disc_eq (hdom w) (hdom w') (h.scale_mul_ne_zero i w.property.2)
      (congrArg Subtype.val hw)).2
    exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast (h.scale_pos i).ne') this)
  · -- both filters have the same image in `E`
    refine (Filter.map_injective Subtype.val_injective ?_).ge
    have hs : (scale q i : ℂ) ≠ 0 := by exact_mod_cast (h.scale_pos i).ne'
    have hval : map (Subtype.val : 𝔻* → ℂ) (𝓝 w) = 𝓝 (w : ℂ) :=
      (isOpen_ball.sdiff isClosed_singleton).isOpenEmbedding_subtypeVal.map_nhds_eq w
    have hmul : map (fun w : ℂ ↦ (scale q i : ℂ) * w) (𝓝 w) = 𝓝 ((scale q i : ℂ) * w) :=
      (Homeomorph.mulLeft₀ _ hs).map_nhds_eq _
    rw [nhdsWithin_puncturedMultigraph hπ, map_map]
    have h1 : 𝓝[multigraph R] ((h.endDisc hR i w : puncturedMultigraph R π T) : E) =
        map ((B i.1).disc i.2) (𝓝 (scale q i * w)) :=
      (map_disc_nhds hπ hR (hdom w) (h.scale_mul_ne_zero i w.property.2)).symm
    rw [h1, ← hmul, map_map, ← hval, map_map]
    rfl

omit [T2Space M] [T2Space E] in
/-- Along an end over `x`, the multigraph tends to the centre of the branch. -/
private theorem tendsto_endDisc (hR : ∀ y, ∀ e ∈ R y, π e = y) (i : End B T) :
    Tendsto (Subtype.val ∘ h.endDisc hR i) (comap (↑) (𝓝 (0 : ℂ))) (𝓝 ((B i.1).disc i.2 0)) := by
  have h0 : Tendsto (fun w : ℂ ↦ (scale q i : ℂ) * w) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const_mul (scale q i : ℂ)).tendsto 0)
  exact ((continuousAt_disc (zero_mem_domain _)).tendsto.comp h0).comp tendsto_comap

omit [T2Space M] [T2Space E] in
private theorem tendsto_proj_endDisc (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y)
    (i : End B T) :
    Tendsto ((fun e : puncturedMultigraph R π T ↦ π e) ∘ h.endDisc hR i)
      (comap (↑) (𝓝 (0 : ℂ))) (𝓝 (i.1 : M)) := by
  have := (hπ.tendsto _).comp (h.tendsto_endDisc hR i)
  rwa [proj_disc hR (zero_mem_domain _), base_zero] at this

/-! ### The filled surface -/

private theorem t2Space_filling (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y) :
    T2Space (PunctureFilling (h.endDisc hR)) := by
  have hc : Continuous fun e : puncturedMultigraph R π T ↦ π e := hπ.comp continuous_subtypeVal
  refine PunctureFilling.t2Space (fun i ↦ (h.isOpenEmbedding_endDisc hπ hR i).continuous)
    (fun i ↦ (h.isOpenEmbedding_endDisc hπ hR i).isOpenMap) (fun i e ↦ ?_) fun i j hij ↦ ?_
  · refine disjoint_of_map (f := fun e : puncturedMultigraph R π T ↦ π e) ?_
    rw [map_map]
    refine (disjoint_nhds_nhds.2 fun hi ↦ e.property.2 ?_).mono (hc.tendsto e)
      (h.tendsto_proj_endDisc hπ hR i)
    exact hi ▸ i.1.property
  · by_cases hx : i.1 = j.1
    · obtain ⟨x, a⟩ := i
      obtain ⟨x', a'⟩ := j
      obtain rfl : x = x' := hx
      refine disjoint_of_disjoint_of_mem (Set.disjoint_left.2 ?_) range_mem_map range_mem_map
      rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
      refine hij (Sigma.ext rfl (heq_of_eq ?_))
      exact (eq_and_eq_of_disc_eq
        (h.scale_mul_mem_domain ⟨x, a⟩ (mem_ball_zero_iff.1 w.property.1))
        (h.scale_mul_mem_domain ⟨x, a'⟩ (mem_ball_zero_iff.1 w'.property.1))
        (h.scale_mul_ne_zero ⟨x, a⟩ w.property.2) (congrArg Subtype.val hw').symm).1
    · refine disjoint_of_map (f := fun e : puncturedMultigraph R π T ↦ π e) ?_
      rw [map_map, map_map]
      exact (disjoint_nhds_nhds.2 fun hi ↦ hx (Subtype.ext hi)).mono
        (h.tendsto_proj_endDisc hπ hR i) (h.tendsto_proj_endDisc hπ hR j)

omit [T2Space M] [T2Space E] in
/-- Points of the multigraph over a small punctured disc about a point of `T` lie on the discs of
radius `1 / 2` of the ends. -/
private theorem exists_nhds_forall_mem_endDisc (hR : ∀ y, ∀ e ∈ R y, π e = y) (x : T) :
    ∃ V, IsOpen V ∧ (x : M) ∈ V ∧ ∀ e : puncturedMultigraph R π T, π e ∈ V →
      e ∈ ⋃ i, h.endDisc hR i '' {w | ‖(w : ℂ)‖ < 1 / 2} := by
  have hq := h.pos x
  let r (a : (B x).Branch) : ℝ := q x * (1 / 2) ^ (B x).sheets a
  refine ⟨(B x).chart.source ∩ (B x).chart ⁻¹'
      (ball ((B x).chart x) (q x) ∩ ⋂ a, ball ((B x).chart x) (r a)),
    (B x).chart.isOpen_inter_preimage
      (isOpen_ball.inter (isOpen_iInter_of_finite fun a ↦ isOpen_ball)),
    ⟨(B x).mem_chart_source, mem_ball_self hq, mem_iInter.2 fun a ↦ mem_ball_self (by positivity)⟩,
    fun e ⟨hes, heq, her⟩ ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at heq
  obtain ⟨a, t, ht, hte⟩ := MultisectionBranches.exists_disc_eq (B := B x) hes
    (heq.trans_le (h.le_radius _)) (mem_of_mem_multigraph hR e.property.1)
  let i : End B T := ⟨x, a⟩
  have hs : (scale q i : ℂ) ≠ 0 := by exact_mod_cast (h.scale_pos i).ne'
  have hw : (scale q i : ℂ) * (t / scale q i) = t := mul_div_cancel₀ t hs
  have hnorm : ‖t / scale q i‖ < 1 / 2 := by
    have h1 := h.norm_scale_mul_pow i (t / scale q i)
    have h2 := mem_iInter.1 her a
    rw [hw] at h1
    rw [mem_ball, dist_eq_norm, ← ht, h1] at h2
    exact lt_of_pow_lt_pow_left₀ _ (by norm_num) (lt_of_mul_lt_mul_left h2 hq.le)
  have h0 : t ≠ 0 := fun h0 ↦ e.property.2 (by
    rw [← hte, h0, proj_disc hR (zero_mem_domain a), base_zero]
    exact x.property)
  exact mem_iUnion.2 ⟨i, ⟨t / scale q i, mem_ball_zero_iff.2 (hnorm.trans (by norm_num)),
    div_ne_zero h0 hs⟩, hnorm, Subtype.ext ((congrArg ((B x).disc a) hw).trans hte)⟩

private theorem compactSpace_filling [CompactSpace M] (hπ : Continuous π)
    (hR : ∀ y, ∀ e ∈ R y, π e = y) : CompactSpace (PunctureFilling (h.endDisc hR)) := by
  refine PunctureFilling.compactSpace (r := 1 / 2) (by norm_num) ?_
  choose V hVo hxV hV using h.exists_nhds_forall_mem_endDisc hR
  -- the part of the multigraph over the complement of the neighbourhoods `V x` is compact
  have hS : IsCompact (multigraph R ∩ π ⁻¹' (⋃ x, V x)ᶜ) :=
    (isCompact_multigraph hR B).inter_right ((isOpen_iUnion hVo).isClosed_compl.preimage hπ)
  have hS' : IsCompact ((↑) ⁻¹' (multigraph R ∩ π ⁻¹' (⋃ x, V x)ᶜ) :
      Set (puncturedMultigraph R π T)) := by
    refine IsInducing.subtypeVal.isCompact_preimage' hS fun e he ↦ ?_
    exact Subtype.range_coe.symm ▸ ⟨he.1, fun hT ↦ he.2 (mem_iUnion.2 ⟨⟨π e, hT⟩, hxV _⟩)⟩
  refine hS'.of_isClosed_subset (isOpen_iUnion fun i ↦ (h.isOpenEmbedding_endDisc hπ hR
    i).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl fun e he ↦ ?_
  refine ⟨e.property.1, fun hVe ↦ he ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 hVe
  exact hV x e hx

variable [IsManifold 𝓘(ℂ) ω M]

/-- The charts of the filled surface. -/
@[instance_reducible]
private def chartedSpaceFilling (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y) :
    ChartedSpace ℂ (PunctureFilling (h.endDisc hR)) :=
  letI := (h.isLocalHomeomorph hπ hR).chartedSpaceComap (H := ℂ)
  PunctureFilling.chartedSpace (h.isOpenEmbedding_endDisc hπ hR)

private theorem isManifold_filling (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y) :
    @IsManifold _ _ _ _ _ _ _ 𝓘(ℂ) ω _ _ (h.chartedSpaceFilling hπ hR) := by
  have hp := h.isLocalHomeomorph hπ hR
  let := hp.chartedSpaceComap (H := ℂ)
  have : IsManifold 𝓘(ℂ) ω (puncturedMultigraph R π T) := hp.isManifold_chartedSpaceComap
  refine PunctureFilling.isManifold (h.isOpenEmbedding_endDisc hπ hR) fun i ↦
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn_symm _ ?_
  rw [puncturedDiscChart_target, hp.contMDiffOn_chartedSpaceComap_iff]
  refine ⟨puncturedDiscChart_target (h.isOpenEmbedding_endDisc hπ hR i) ▸
    (puncturedDiscChart _).continuousOn_symm, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℂ ↦ (B i.1).base i.2 (scale q i * w)) z :=
    (contMDiffAt_base (h.scale_mul_mem_domain i hz1)).comp z
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hz] with z' hz'
  have := puncturedDiscChart_symm_apply (h.isOpenEmbedding_endDisc hπ hR i) ⟨z', hz'⟩
  rw [comp_apply, this, h.proj_endDisc hR]

/-! ### The normalizing map -/

omit [T2Space M] [T2Space E] [IsManifold 𝓘(ℂ) ω M] in
/-- The map from the filled surface to the multigraph. -/
private def fillingMap (hR : ∀ y, ∀ e ∈ R y, π e = y) (s : PunctureFilling (h.endDisc hR)) : E :=
  extend Subtype.val (fun i ↦ (B i.1).disc i.2 0) s

omit [T2Space M] [T2Space E] [IsManifold 𝓘(ℂ) ω M] in
private theorem fillingMap_incl (hR : ∀ y, ∀ e ∈ R y, π e = y) (e : puncturedMultigraph R π T) :
    h.fillingMap hR (incl _ e) = e := extend_incl _ _ _

omit [T2Space M] [T2Space E] [IsManifold 𝓘(ℂ) ω M] in
private theorem fillingMap_disc (hR : ∀ y, ∀ e ∈ R y, π e = y) (i : End B T) (w : 𝔻) :
    h.fillingMap hR (disc _ i w) = (B i.1).disc i.2 (scale q i * w) := by
  by_cases hw : w = 0
  · rw [hw, disc_zero, fillingMap, extend_center, unitBall.coe_zero, mul_zero]
  · have := disc_inclusion (φ := h.endDisc hR) i ⟨w, w.property, fun h0 ↦ hw (Subtype.ext h0)⟩
    exact (congrArg _ this).trans (h.fillingMap_incl hR _)

/-- The projection of the filled surface to the base is holomorphic at the points of the punctured
multigraph. -/
private theorem contMDiffAt_proj_fillingMap_incl (hπ : Continuous π)
    (hR : ∀ y, ∀ e ∈ R y, π e = y) (e : puncturedMultigraph R π T) :
    letI := h.chartedSpaceFilling hπ hR
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (π ∘ h.fillingMap hR) (incl _ e) := by
  have hp := h.isLocalHomeomorph hπ hR
  let := hp.chartedSpaceComap (H := ℂ)
  let := h.chartedSpaceFilling hπ hR
  have : IsManifold 𝓘(ℂ) ω (PunctureFilling (h.endDisc hR)) := h.isManifold_filling hπ hR
  have happ (e' : puncturedMultigraph R π T) :
      chartAt ℂ (incl (h.endDisc hR) e) (incl _ e') = chartAt ℂ (π e) (π e') :=
    (PunctureFilling.chartAt_incl_apply_incl (h.isOpenEmbedding_endDisc hπ hR) e e').trans
      (hp.chartAt_chartedSpaceComap_apply e e')
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      ((chartAt ℂ (π e)).symm ∘ chartAt ℂ (incl (h.endDisc hR) e)) (incl _ e) := by
    refine ContMDiffAt.comp _ ?_ (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source ℂ _))
    rw [happ]
    exact contMDiffOn_chart_symm.contMDiffAt
      ((chartAt ℂ (π e)).open_target.mem_nhds (mem_chart_target ℂ _))
  refine h1.congr_of_eventuallyEq ?_
  rw [nhds_incl fun i ↦ (h.isOpenEmbedding_endDisc hπ hR i).continuous]
  refine eventually_map.2 ?_
  filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds (chart_source_mem_nhds ℂ (π e))]
    with e' he'
  rw [comp_apply, comp_apply, happ, h.fillingMap_incl hR]
  exact ((chartAt ℂ (π e)).left_inv he').symm

/-- **The local form of the normalizing map.** Near each point, the filled surface is mapped to the
multigraph by a branch composed with a holomorphic coordinate. -/
private theorem exists_fillingMap_eventuallyEq (hπ : Continuous π)
    (hR : ∀ y, ∀ e ∈ R y, π e = y) (s : PunctureFilling (h.endDisc hR)) :
    letI := h.chartedSpaceFilling hπ hR
    ∃ x, ∃ (a : (B x).Branch) (ψ : PunctureFilling (h.endDisc hR) → ℂ),
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ψ s ∧ ψ s ∈ (B x).domain a ∧
        h.fillingMap hR =ᶠ[𝓝 s] (B x).disc a ∘ ψ := by
  let := h.chartedSpaceFilling hπ hR
  have : IsManifold 𝓘(ℂ) ω (PunctureFilling (h.endDisc hR)) := h.isManifold_filling hπ hR
  have hc (i : End B T) := (h.isOpenEmbedding_endDisc hπ hR i).continuous
  induction s using PunctureFilling.induction with
  | incl e =>
    obtain ⟨x, -, a, t, ht, h0, hte⟩ := h.exists_disc_eq hR e
    obtain ⟨ψ, hψ, hψt, hψe⟩ := exists_contMDiffAt_inverse hπ hR ht h0
    have hbase : (B x).base a t = (π ∘ h.fillingMap hR) (incl _ e) := by
      rw [comp_apply, h.fillingMap_incl hR, ← hte, proj_disc hR ht]
    refine ⟨x, a, ψ ∘ π ∘ h.fillingMap hR,
      ContMDiffAt.comp _ (hbase ▸ hψ) (h.contMDiffAt_proj_fillingMap_incl hπ hR e), ?_, ?_⟩
    · rw [comp_apply, ← hbase, hψt]
      exact ht
    · rw [nhds_incl hc]
      refine eventually_map.2 ?_
      rw [hte, ← nhdsWithin_puncturedMultigraph hπ, eventually_map] at hψe
      filter_upwards [hψe] with e' he'
      rw [comp_apply, comp_apply, comp_apply, h.fillingMap_incl hR, he']
  | center i =>
    let := (h.isLocalHomeomorph hπ hR).chartedSpaceComap (H := ℂ)
    have hch : chartAt ℂ (center (h.endDisc hR) i) (center _ i) = 0 :=
      PunctureFilling.chartAt_center_apply_center (h.isOpenEmbedding_endDisc hπ hR) i
    refine ⟨i.1, i.2, fun s ↦ scale q i * chartAt ℂ (center (h.endDisc hR) i) s,
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp _
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (mem_chart_source ℂ _)), ?_, ?_⟩
    · simpa only [hch, mul_zero] using zero_mem_domain i.2
    · filter_upwards [(h.isOpenEmbedding_endDisc hπ hR i |>
        isOpenEmbedding_disc hc).isOpen_range.mem_nhds ⟨0, disc_zero i⟩]
      rintro _ ⟨w, rfl⟩
      have hw : chartAt ℂ (center (h.endDisc hR) i) (disc _ i w) = w :=
        PunctureFilling.chartAt_center_apply_disc (h.isOpenEmbedding_endDisc hπ hR) i w
      rw [comp_apply, hw, h.fillingMap_disc hR]

private theorem continuous_fillingMap (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y) :
    Continuous (h.fillingMap hR) := by
  let := h.chartedSpaceFilling hπ hR
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  obtain ⟨x, a, ψ, hψ, hψs, hev⟩ := h.exists_fillingMap_eventuallyEq hπ hR s
  exact ((continuousAt_disc hψs).comp hψ.continuousAt).congr hev.symm

/-- The projection of the filled surface to the base is holomorphic. -/
private theorem mdifferentiable_proj_fillingMap (hπ : Continuous π)
    (hR : ∀ y, ∀ e ∈ R y, π e = y) :
    letI := h.chartedSpaceFilling hπ hR
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (π ∘ h.fillingMap hR) := by
  let := h.chartedSpaceFilling hπ hR
  intro s
  obtain ⟨x, a, ψ, hψ, hψs, hev⟩ := h.exists_fillingMap_eventuallyEq hπ hR s
  refine (((contMDiffAt_base hψs).comp s hψ).congr_of_eventuallyEq ?_).mdifferentiableAt (by simp)
  filter_upwards [hev, hψ.continuousAt.preimage_mem_nhds ((isOpen_domain a).mem_nhds hψs)]
    with s' hs' hd
  rw [comp_apply, hs', comp_apply, comp_apply, proj_disc hR hd]

/-! ### Multiplicities -/

/-- The projection of the filled surface is unramified at the points of the punctured
multigraph. -/
private theorem localMultiplicity_incl (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y)
    (e : puncturedMultigraph R π T) :
    letI := h.chartedSpaceFilling hπ hR
    localMultiplicity (π ∘ h.fillingMap hR) (incl _ e) = 1 := by
  let := h.chartedSpaceFilling hπ hR
  have : IsManifold 𝓘(ℂ) ω (PunctureFilling (h.endDisc hR)) := h.isManifold_filling hπ hR
  have : IsManifold 𝓘(ℂ) 1 (PunctureFilling (h.endDisc hR)) := .of_le (n := ω) le_top
  have : IsManifold 𝓘(ℂ) 1 M := .of_le (n := ω) le_top
  refine (localMultiplicity_eq_one_iff
    (.of_forall (h.mdifferentiable_proj_fillingMap hπ hR))).2 ?_
  obtain ⟨U, hU, heU, hinj⟩ := (h.isLocalHomeomorph hπ hR).isLocallyInjective e
  refine ⟨incl _ '' U, ?_, ?_⟩
  · rw [nhds_incl fun i ↦ (h.isOpenEmbedding_endDisc hπ hR i).continuous]
    exact image_mem_map (hU.mem_nhds heU)
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hzz'
    rw [comp_apply, comp_apply, h.fillingMap_incl hR, h.fillingMap_incl hR] at hzz'
    exact congrArg _ (hinj hz hz' hzz')

/-- At the added point of a branch, the projection of the filled surface has the number of sheets
of the branch as local multiplicity. -/
private theorem localMultiplicity_center (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y)
    (i : End B T) :
    letI := h.chartedSpaceFilling hπ hR
    localMultiplicity (π ∘ h.fillingMap hR) (center _ i) = (B i.1).sheets i.2 := by
  let := (h.isLocalHomeomorph hπ hR).chartedSpaceComap (H := ℂ)
  let := h.chartedSpaceFilling hπ hR
  have : IsManifold 𝓘(ℂ) ω (PunctureFilling (h.endDisc hR)) := h.isManifold_filling hπ hR
  have : IsManifold 𝓘(ℂ) 1 (PunctureFilling (h.endDisc hR)) := .of_le (n := ω) le_top
  have : IsManifold 𝓘(ℂ) 1 M := .of_le (n := ω) le_top
  have hs : (scale q i : ℂ) ≠ 0 := by exact_mod_cast (h.scale_pos i).ne'
  let c := chartAt ℂ (center (h.endDisc hR) i)
  let ψ : PunctureFilling (h.endDisc hR) → ℂ := fun s ↦ scale q i * c s
  have hψ : ∀ᶠ s in 𝓝 (center (h.endDisc hR) i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ s := by
    filter_upwards [chart_source_mem_nhds ℂ (center (h.endDisc hR) i)] with s hs
    exact ((contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp s
      (contMDiffAt_of_mem_maximalAtlas (n := 1) (IsManifold.chart_mem_maximalAtlas _)
        hs)).mdifferentiableAt one_ne_zero
  have hψ1 : localMultiplicity ψ (center (h.endDisc hR) i) = 1 :=
    (localMultiplicity_eq_one_iff hψ).2 ⟨c.source, chart_source_mem_nhds ℂ _,
      fun s hs' s' hs'' hss' ↦ c.injOn hs' hs'' (mul_left_cancel₀ hs hss')⟩
  have hψ0 : ψ (center (h.endDisc hR) i) = 0 := by
    have : c (center _ i) = 0 :=
      PunctureFilling.chartAt_center_apply_center (h.isOpenEmbedding_endDisc hπ hR) i
    simp only [ψ, this, mul_zero]
  have hev : π ∘ h.fillingMap hR =ᶠ[𝓝 (center (h.endDisc hR) i)] (B i.1).base i.2 ∘ ψ := by
    filter_upwards [(isOpenEmbedding_disc (fun i ↦ (h.isOpenEmbedding_endDisc hπ hR i).continuous)
      (h.isOpenEmbedding_endDisc hπ hR i)).isOpen_range.mem_nhds ⟨0, disc_zero i⟩]
    rintro _ ⟨w, rfl⟩
    have hw : c (disc _ i w) = w :=
      PunctureFilling.chartAt_center_apply_disc (h.isOpenEmbedding_endDisc hπ hR) i w
    simp only [comp_apply, ψ, hw, h.fillingMap_disc hR]
    exact proj_disc hR (h.scale_mul_mem_domain i (mem_ball_zero_iff.1 w.property))
  rw [localMultiplicity_congr hev, localMultiplicity_comp_of_eventually_mdifferentiableAt ?_ hψ,
    hψ1, hψ0, mul_one, localMultiplicity_base_zero]
  rw [hψ0]
  filter_upwards [(isOpen_domain i.2).mem_nhds (zero_mem_domain i.2)] with t ht
  exact (contMDiffAt_base ht).mdifferentiableAt (by simp)

/-- The multiplicity of the multisection along the filled surface. -/
private def fillingMult (hR : ∀ y, ∀ e ∈ R y, π e = y) (s : PunctureFilling (h.endDisc hR)) : ℕ :=
  open Classical in
  extend (fun e : puncturedMultigraph R π T ↦ (R (π e)).count (e : E))
    (fun i ↦ (B i.1).mult i.2) s

omit [IsManifold 𝓘(ℂ) ω M] in
private theorem isLocallyConstant_fillingMult (hπ : Continuous π)
    (hR : ∀ y, ∀ e ∈ R y, π e = y) : IsLocallyConstant (h.fillingMult hR) := by
  classical
  have hc (i : End B T) := (h.isOpenEmbedding_endDisc hπ hR i).continuous
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun s ↦ ?_
  induction s using PunctureFilling.induction with
  | incl e =>
    obtain ⟨x, -, a, t, ht, h0, hte⟩ := h.exists_disc_eq hR e
    have key : ∀ᶠ e' in 𝓝[multigraph R] (e : E), (R (π e')).count e' = (B x).mult a := by
      rw [← hte, ← map_disc_nhds hπ hR ht h0, eventually_map]
      filter_upwards [(isOpen_domain a).mem_nhds ht, isOpen_ne.mem_nhds h0] with t' ht' h0'
      rw [proj_disc hR ht', count_disc ht' h0']
    rw [← nhdsWithin_puncturedMultigraph hπ, eventually_map] at key
    rw [nhds_incl hc, eventually_map]
    filter_upwards [key] with e' he'
    simp only [fillingMult, extend_incl]
    convert he'.trans key.self_of_nhds.symm
  | center i =>
    filter_upwards [(isOpenEmbedding_disc hc (h.isOpenEmbedding_endDisc hπ hR
      i)).isOpen_range.mem_nhds ⟨0, disc_zero i⟩]
    rintro _ ⟨w, rfl⟩
    by_cases hw : w = 0
    · rw [hw, disc_zero]
    have hw' := disc_inclusion (φ := h.endDisc hR) i ⟨w, w.property, fun h0 ↦ hw (Subtype.ext h0)⟩
    refine (congrArg (h.fillingMult hR) hw').trans ?_
    simp only [fillingMult, extend_incl, extend_center]
    rw [h.proj_endDisc hR]
    exact count_disc (h.scale_mul_mem_domain i (mem_ball_zero_iff.1 w.property))
      (h.scale_mul_ne_zero i fun h0 ↦ hw (Subtype.ext h0))

/-! ### The multisection as a fibre sum -/

omit [T2Space M] [T2Space E] [IsManifold 𝓘(ℂ) ω M] in
/-- The multiplicities along the filled surface are positive. -/
private theorem fillingMult_pos (hR : ∀ y, ∀ e ∈ R y, π e = y)
    (s : PunctureFilling (h.endDisc hR)) : 0 < h.fillingMult hR s := by
  classical
  induction s using PunctureFilling.induction with
  | incl e =>
    simp only [fillingMult, extend_incl]
    convert Multiset.count_pos.2 (mem_of_mem_multigraph hR e.property.1)
  | center i =>
    simp only [fillingMult, extend_center]
    exact (B i.1).mult_pos i.2

/-- The projection of the filled surface is constant near no point. -/
private theorem not_eventuallyConst_proj_fillingMap (hπ : Continuous π)
    (hR : ∀ y, ∀ e ∈ R y, π e = y) (s : PunctureFilling (h.endDisc hR)) :
    ¬ EventuallyConst (π ∘ h.fillingMap hR) (𝓝 s) := by
  let := h.chartedSpaceFilling hπ hR
  have : IsManifold 𝓘(ℂ) ω (PunctureFilling (h.endDisc hR)) := h.isManifold_filling hπ hR
  have : IsManifold 𝓘(ℂ) 1 (PunctureFilling (h.endDisc hR)) := .of_le (n := ω) le_top
  have : IsManifold 𝓘(ℂ) 1 M := .of_le (n := ω) le_top
  refine (localMultiplicity_pos_iff (.of_forall (h.mdifferentiable_proj_fillingMap hπ hR))).1 ?_
  induction s using PunctureFilling.induction with
  | incl e => rw [h.localMultiplicity_incl hπ hR]; exact one_pos
  | center i => rw [h.localMultiplicity_center hπ hR]; exact (B i.1).sheets_pos i.2

omit [T2Space M] [T2Space E] [IsManifold 𝓘(ℂ) ω M] in
private theorem fillingMap_center (hR : ∀ y, ∀ e ∈ R y, π e = y) (i : End B T) :
    h.fillingMap hR (center _ i) = (B i.1).disc i.2 0 := extend_center _ _ _

omit [T2Space M] [T2Space E] [IsManifold 𝓘(ℂ) ω M] in
private theorem proj_fillingMap_center (hR : ∀ y, ∀ e ∈ R y, π e = y) (i : End B T) :
    π (h.fillingMap hR (center _ i)) = i.1 := by
  rw [h.fillingMap_center hR, proj_disc hR (zero_mem_domain _), base_zero]

/-- Over a point of `T`, the multisection is the pushforward of the fibre of the filled surface,
with multiplicities. -/
private theorem apply_eq_sum_fillingMap_of_mem (hπ : Continuous π)
    (hR : ∀ y, ∀ e ∈ R y, π e = y) {y : M} (hyT : y ∈ T)
    (hy : ((π ∘ h.fillingMap hR) ⁻¹' {y}).Finite) :
    letI := h.chartedSpaceFilling hπ hR
    R y = ∑ s ∈ hy.toFinset, h.fillingMult hR s •
      Multiset.replicate (localMultiplicity (π ∘ h.fillingMap hR) s) (h.fillingMap hR s) := by
  classical
  let := h.chartedSpaceFilling hπ hR
  -- the fibre consists of the added points of the branches at `y`
  let c (a : (B y).Branch) : PunctureFilling (h.endDisc hR) := center _ ⟨⟨y, hyT⟩, a⟩
  have hc : Injective c := fun a a' haa' ↦ by simpa [c] using haa'
  have himg : hy.toFinset = Finset.univ.image c := by
    ext s
    simp only [Finite.mem_toFinset, mem_preimage, comp_apply, mem_singleton_iff,
      Finset.mem_image, Finset.mem_univ, true_and]
    induction s using PunctureFilling.induction with
    | incl e =>
      rw [h.fillingMap_incl hR]
      exact ⟨fun he ↦ (e.property.2 (he ▸ hyT)).elim, fun ⟨a, ha⟩ ↦ (center_ne_incl _ _ ha).elim⟩
    | center i =>
      rw [h.proj_fillingMap_center hR]
      constructor
      · rintro rfl
        exact ⟨i.2, rfl⟩
      · rintro ⟨a, ha⟩
        rw [← center_injective ha]
  rw [himg, Finset.sum_image hc.injOn, (B y).apply_eq_sum_replicate]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h.localMultiplicity_center hπ hR, h.fillingMap_center hR]
  simp only [c, fillingMult, extend_center]

/-- Over a point outside `T`, the multisection is the pushforward of the fibre of the filled
surface, with multiplicities. -/
private theorem apply_eq_sum_fillingMap_of_notMem (hπ : Continuous π)
    (hR : ∀ y, ∀ e ∈ R y, π e = y) {y : M} (hyT : y ∉ T)
    (hy : ((π ∘ h.fillingMap hR) ⁻¹' {y}).Finite) :
    letI := h.chartedSpaceFilling hπ hR
    R y = ∑ s ∈ hy.toFinset, h.fillingMult hR s •
      Multiset.replicate (localMultiplicity (π ∘ h.fillingMap hR) s) (h.fillingMap hR s) := by
  classical
  let := h.chartedSpaceFilling hπ hR
  -- the fibre consists of the points of the support of `R y`
  have hmem {e : E} (he : e ∈ R y) : e ∈ puncturedMultigraph R π T :=
    ⟨mem_multigraph.2 ⟨y, he⟩, by rwa [hR y e he]⟩
  let g (e : (R y).toFinset) : PunctureFilling (h.endDisc hR) :=
    incl _ ⟨e, hmem (Multiset.mem_toFinset.1 e.property)⟩
  have hg : Injective g := fun e e' hee' ↦ Subtype.ext <| by
    have := congrArg (h.fillingMap hR) hee'
    rwa [h.fillingMap_incl hR, h.fillingMap_incl hR] at this
  have himg : hy.toFinset = (R y).toFinset.attach.image g := by
    ext s
    simp only [Finite.mem_toFinset, mem_preimage, comp_apply, mem_singleton_iff,
      Finset.mem_image, Finset.mem_attach, true_and]
    induction s using PunctureFilling.induction with
    | incl e =>
      rw [h.fillingMap_incl hR]
      constructor
      · rintro rfl
        exact ⟨⟨e, Multiset.mem_toFinset.2 (mem_of_mem_multigraph hR e.property.1)⟩, rfl⟩
      · rintro ⟨e', he'⟩
        rw [← incl_injective he']
        exact hR y e' (Multiset.mem_toFinset.1 e'.property)
    | center i =>
      rw [h.proj_fillingMap_center hR]
      exact ⟨fun hi ↦ (hyT (hi ▸ i.1.property)).elim, fun ⟨a, ha⟩ ↦ (incl_ne_center _ _ ha).elim⟩
  rw [himg, Finset.sum_image hg.injOn]
  conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq (R y), ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [g, h.localMultiplicity_incl hπ hR, h.fillingMap_incl hR, fillingMult, extend_incl,
    Multiset.replicate_one, hR y e (Multiset.mem_toFinset.1 e.property)]

/-- **The multisection is the pushforward of the fibres of the filled surface**, with
multiplicities. -/
private theorem apply_eq_sum_fillingMap (hπ : Continuous π) (hR : ∀ y, ∀ e ∈ R y, π e = y) (y : M)
    (hy : ((π ∘ h.fillingMap hR) ⁻¹' {y}).Finite) :
    letI := h.chartedSpaceFilling hπ hR
    R y = ∑ s ∈ hy.toFinset, h.fillingMult hR s •
      Multiset.replicate (localMultiplicity (π ∘ h.fillingMap hR) s) (h.fillingMap hR s) := by
  by_cases hyT : y ∈ T
  · exact h.apply_eq_sum_fillingMap_of_mem hπ hR hyT hy
  · exact h.apply_eq_sum_fillingMap_of_notMem hπ hR hyT hy

omit [T2Space M] [T2Space E] [IsManifold 𝓘(ℂ) ω M] in
/-- The normalizing map identifies only the added points with other points. -/
private theorem mem_range_center_of_fillingMap_eq (hR : ∀ y, ∀ e ∈ R y, π e = y)
    {s s' : PunctureFilling (h.endDisc hR)} (hss' : s ≠ s')
    (hs : h.fillingMap hR s = h.fillingMap hR s') : s ∈ range (center (h.endDisc hR)) := by
  induction s using PunctureFilling.induction with
  | center i => exact mem_range_self i
  | incl e =>
    exfalso
    rw [h.fillingMap_incl hR] at hs
    induction s' using PunctureFilling.induction with
    | incl e' =>
      rw [h.fillingMap_incl hR] at hs
      exact hss' (congrArg _ (Subtype.ext hs))
    | center i => exact e.property.2 (by rw [hs, h.proj_fillingMap_center hR]; exact i.1.property)

end IsPunctureSet

end Construction

public section

universe u v w

/-- **A normalization of a multisection** `R` of a map to a Riemann surface `M`: finitely many
compact connected Riemann surfaces with nonconstant holomorphic maps `p_c` to `M`, continuous maps
`u_c` to the total space and positive multiplicities `N_c`, such that `R y = ∑ c, N_c • u_c (p_c⁻¹
y)`, the fibres being counted with local multiplicity, and such that the `u_c` are jointly injective
off a finite set. -/
structure MultisectionNormalization {M : Type u} {E : Type v} [TopologicalSpace M]
    [ChartedSpace ℂ M] [TopologicalSpace E] (R : M → Multiset E) where
  /-- The index type of the components. -/
  Component : Type w
  /-- There are finitely many components. -/
  [fintypeComponent : Fintype Component]
  /-- The surface of a component. -/
  Surface : Component → Type w
  /-- The topology of a component. -/
  [topologicalSpace : ∀ c, TopologicalSpace (Surface c)]
  /-- The charts of a component. -/
  [chartedSpace : ∀ c, ChartedSpace ℂ (Surface c)]
  /-- The components are Riemann surfaces. -/
  [isManifold : ∀ c, IsManifold 𝓘(ℂ) ω (Surface c)]
  /-- The components are Hausdorff. -/
  [t2Space : ∀ c, T2Space (Surface c)]
  /-- The components are compact. -/
  [compactSpace : ∀ c, CompactSpace (Surface c)]
  /-- The components are connected. -/
  [connectedSpace : ∀ c, ConnectedSpace (Surface c)]
  /-- The holomorphic projection of a component to the base. -/
  proj : ∀ c, FiniteHolomorphicMap (Surface c) M
  /-- The map from a component to the total space. -/
  map : ∀ c, Surface c → E
  /-- The multiplicity of a component. -/
  mult : Component → ℕ
  /-- The maps to the total space are continuous. -/
  continuous_map : ∀ c, Continuous (map c)
  /-- The multiplicities are positive. -/
  mult_pos : ∀ c, 0 < mult c
  /-- The multisection is the pushforward of the fibres of the components, with multiplicities. -/
  apply_eq_sum : ∀ y, R y = ∑ c, mult c • (fiberMultiset (proj c) y).map (map c)
  /-- Only finitely many points of the components share their image with another point. -/
  finite_setOf_map_eq : {s : Σ c, Surface c | ∃ s' ≠ s, map s.fst s.snd = map s'.fst s'.snd}.Finite

namespace MultisectionNormalization

attribute [instance] fintypeComponent topologicalSpace chartedSpace isManifold t2Space compactSpace
  connectedSpace

variable {M : Type u} {E : Type v} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace E]
  {R : M → Multiset E} (𝒩 : MultisectionNormalization.{u, v, w} R)

/-- The points of the multisection over `y` are the images of the points of the components
over `y`. -/
theorem mem_iff [IsManifold 𝓘(ℂ) 1 M] {y : M} {e : E} :
    e ∈ R y ↔ ∃ c, ∃ s : 𝒩.Surface c, 𝒩.proj c s = y ∧ 𝒩.map c s = e := by
  have hpos (c) (s : 𝒩.Surface c) : 0 < localMultiplicity (𝒩.proj c) s :=
    (localMultiplicity_pos_iff (.of_forall (𝒩.proj c).holomorphic)).2
      ((𝒩.proj c).not_eventuallyConst s)
  simp only [𝒩.apply_eq_sum y, Multiset.mem_sum, Finset.mem_univ, true_and, Multiset.mem_nsmul,
    Multiset.mem_map, mem_fiberMultiset ((𝒩.proj _).finite_fiber y), ne_eq,
    (𝒩.mult_pos _).ne', not_false_eq_true, hpos, and_true]

/-- **The total degree of a normalization.** The number of points of a multisection over any point
of the base is the sum of the degrees of the components of its normalization, counted with
multiplicity. -/
theorem card_eq_sum_mult_mul_degree [IsManifold 𝓘(ℂ) 1 M] [T2Space M] [PreconnectedSpace M]
    (y : M) : Multiset.card (R y) = ∑ c, 𝒩.mult c * degree (𝒩.proj c) := by
  rw [𝒩.apply_eq_sum y, Multiset.card_sum]
  simp only [Multiset.card_nsmul, Multiset.card_map, FiniteHolomorphicMap.card_fiberMultiset]

end MultisectionNormalization

/-! ### The components of the filled surface -/

section Component

variable {M : Type u} {E : Type v} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace E]
  {X : Type w} [TopologicalSpace X] [ChartedSpace ℂ X] [CompactSpace X] [LocallyConnectedSpace X]

/-- A connected component of a compact surface, as an open subset. -/
private def component (c : ConnectedComponents X) : TopologicalSpace.Opens X :=
  ⟨ConnectedComponents.mk ⁻¹' {c}, (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩

omit [ChartedSpace ℂ X] [CompactSpace X] in
private theorem mk_eq {c : ConnectedComponents X} (s : component c) :
    ConnectedComponents.mk (s : X) = c := s.property

omit [ChartedSpace ℂ X] [CompactSpace X] in
private theorem isConnected_component (c : ConnectedComponents X) :
    IsConnected (component c : Set X) := by
  obtain ⟨s, rfl⟩ := ConnectedComponents.surjective_coe c
  have := isConnected_connectedComponent (x := s)
  rwa [← connectedComponents_preimage_singleton] at this

private instance (c : ConnectedComponents X) : ConnectedSpace (component c) :=
  isConnected_iff_connectedSpace.1 (isConnected_component c)

private instance (c : ConnectedComponents X) : CompactSpace (component c) :=
  isCompact_iff_compactSpace.1 ((isClosed_discrete ({c} : Set (ConnectedComponents X))).preimage
    ConnectedComponents.continuous_coe).isCompact

omit [ChartedSpace ℂ X] [CompactSpace X] in
private theorem injective_component_val :
    Injective fun s : Σ c : ConnectedComponents X, component c ↦ (s.snd : X) := by
  rintro ⟨c, s⟩ ⟨c', s'⟩ (hss' : (s : X) = s')
  obtain rfl : c = c' := (mk_eq s).symm.trans ((congrArg _ hss').trans (mk_eq s'))
  rw [Subtype.ext hss']

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 M] {P : X → M}
  (hP : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) P)
include hP

omit [CompactSpace X] in
private theorem localMultiplicity_comp_val (c : ConnectedComponents X) (s : component c) :
    localMultiplicity (fun s : component c ↦ P s) s = localMultiplicity P s := by
  have hval : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : component c → X) :=
    (contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero
  refine (localMultiplicity_comp_of_eventually_mdifferentiableAt (g := P) (.of_forall hP)
    (.of_forall hval)).trans ?_
  rw [(localMultiplicity_eq_one_iff (.of_forall hval)).2
    ⟨univ, univ_mem, Subtype.val_injective.injOn⟩, mul_one]

variable (hne : ∀ s, ¬ EventuallyConst P (𝓝 s))
include hne

/-- The restriction to a component of a holomorphic map which is constant near no point. -/
private def componentMap (c : ConnectedComponents X) : FiniteHolomorphicMap (component c) M :=
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun s : component c ↦ P s :=
    hP.comp ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero)
  have hnec (s : component c) : ¬ EventuallyConst (fun s : component c ↦ P s) (𝓝 s) := by
    rw [← localMultiplicity_pos_iff (.of_forall hmd), localMultiplicity_comp_val hP]
    exact (localMultiplicity_pos_iff (.of_forall hP)).2 (hne s)
  { toFun := fun s ↦ P s
    holomorphic := hmd
    nonconstant := by
      by_contra! hc
      obtain ⟨s⟩ := (inferInstance : Nonempty (component c))
      exact hnec s ((EventuallyConst.const (P s)).congr (.of_forall fun s' ↦ hc s s'))
    finite_fiber := finite_preimage_singleton hmd hnec }

omit [TopologicalSpace E] in
/-- The part of a fibre sum in one component is the fibre sum of the component. -/
private theorem sum_filter_eq_map_fiberMultiset [DecidableEq (ConnectedComponents X)] {y : M}
    (hy : (P ⁻¹' {y}).Finite) (F : X → E) (c : ConnectedComponents X) :
    ∑ s ∈ hy.toFinset with ConnectedComponents.mk s = c,
        Multiset.replicate (localMultiplicity P s) (F s) =
      (fiberMultiset (componentMap hP hne c) y).map fun s : component c ↦ F s := by
  have hy' := (componentMap hP hne c).finite_fiber y
  have hfib : {s ∈ hy.toFinset | ConnectedComponents.mk s = c} =
      hy'.toFinset.map (Function.Embedding.subtype (· ∈ component c)) := by
    ext s
    simp only [Finset.mem_filter, Finite.mem_toFinset, Finset.mem_map, mem_preimage,
      mem_singleton_iff, Function.Embedding.subtype_apply]
    exact ⟨fun hs ↦ ⟨⟨s, hs.right⟩, hs.left, rfl⟩, fun ⟨s', hs', hs⟩ ↦ hs ▸ ⟨hs', mk_eq s'⟩⟩
  rw [hfib, Finset.sum_map, fiberMultiset_eq_sum hy', ← Multiset.coe_mapAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_replicate]
  exact congrArg (Multiset.replicate · (F s)) (localMultiplicity_comp_val hP c s).symm

omit [LocallyConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The normalization given by the components of a compact, possibly disconnected, surface. -/
private def ofSurface [IsManifold 𝓘(ℂ) ω X] [T2Space X] {R : M → Multiset E} {F : X → E}
    (hF : Continuous F) {N : X → ℕ} (hN : IsLocallyConstant N) (hNpos : ∀ s, 0 < N s)
    (hR : ∀ y (hy : (P ⁻¹' {y}).Finite), R y = ∑ s ∈ hy.toFinset,
      N s • Multiset.replicate (localMultiplicity P s) (F s))
    (hinj : {s | ∃ s' ≠ s, F s = F s'}.Finite) : MultisectionNormalization.{u, v, w} R :=
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have : IsManifold 𝓘(ℂ) 1 X := .of_le (n := ω) le_top
  let rep (c : ConnectedComponents X) : X := (ConnectedComponents.surjective_coe c).choose
  have hrep (c) : ConnectedComponents.mk (rep c) = c :=
    (ConnectedComponents.surjective_coe c).choose_spec
  { Component := ConnectedComponents X
    fintypeComponent := .ofFinite _
    Surface := fun c ↦ component c
    proj := componentMap hP hne
    map := fun c s ↦ F s
    mult := fun c ↦ N (rep c)
    continuous_map := fun c ↦ hF.comp continuous_subtypeVal
    mult_pos := fun c ↦ hNpos _
    apply_eq_sum := fun y ↦ by
      classical
      let : Fintype (ConnectedComponents X) := .ofFinite _
      have hy : (P ⁻¹' {y}).Finite := finite_preimage_singleton hP hne y
      rw [hR y hy, ← Finset.sum_fiberwise _ (ConnectedComponents.mk : X → ConnectedComponents X)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← sum_filter_eq_map_fiberMultiset hP hne hy F c, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ congrArg (· • _) ?_
      exact hN.apply_eq_of_isPreconnected (isConnected_component c).isPreconnected
        (Finset.mem_filter.1 hs).right (hrep c)
    finite_setOf_map_eq := by
      refine (hinj.preimage injective_component_val.injOn).subset ?_
      rintro s ⟨s', hss', hs⟩
      exact ⟨s'.snd, injective_component_val.ne hss', hs⟩ }

end Component

/-- **Existence of the normalization.** Let `R` be a multisection of a continuous map `π : E → M` to
a compact Riemann surface, with branches at every point. Then `R` has a normalization, whose maps
`u_c` to `E` lie over its projections to `M`, and near each point `u_c` is a branch composed with a
holomorphic function. In particular `u_c` inherits every local property of the branches which is
stable under holomorphic reparametrization. -/
theorem exists_multisectionNormalization {M : Type u} {E : Type v} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M] [CompactSpace M] [T2Space M] [TopologicalSpace E]
    [T2Space E] {R : M → Multiset E} {π : E → M} (hπ : Continuous π)
    (hR : ∀ y, ∀ e ∈ R y, π e = y) (B : ∀ x, MultisectionBranches R x) :
    ∃ 𝒩 : MultisectionNormalization.{u, v, max u v} R,
      (∀ c s, 𝒩.proj c s = π (𝒩.map c s)) ∧
      ∀ c (s : 𝒩.Surface c), ∃ x, ∃ (a : (B x).Branch) (ψ : 𝒩.Surface c → ℂ),
        ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ψ s ∧ ψ s ∈ (B x).domain a ∧
          𝒩.map c =ᶠ[𝓝 s] (B x).disc a ∘ ψ := by
  obtain ⟨T, q, h⟩ := exists_isPunctureSet B
  let : ChartedSpace ℂ (PunctureFilling (h.endDisc hR)) := h.chartedSpaceFilling hπ hR
  have : IsManifold 𝓘(ℂ) ω (PunctureFilling (h.endDisc hR)) := h.isManifold_filling hπ hR
  have : IsManifold 𝓘(ℂ) 1 M := .of_le (n := ω) le_top
  have : T2Space (PunctureFilling (h.endDisc hR)) := h.t2Space_filling hπ hR
  have : CompactSpace (PunctureFilling (h.endDisc hR)) := h.compactSpace_filling hπ hR
  let 𝒩 : MultisectionNormalization R := ofSurface (h.mdifferentiable_proj_fillingMap hπ hR)
    (h.not_eventuallyConst_proj_fillingMap hπ hR) (h.continuous_fillingMap hπ hR)
    (h.isLocallyConstant_fillingMult hπ hR) (h.fillingMult_pos hR)
    (h.apply_eq_sum_fillingMap hπ hR) ((finite_range (center (h.endDisc hR))).subset
      fun s ⟨s', hss', hs⟩ ↦ h.mem_range_center_of_fillingMap_eq hR hss'.symm hs)
  refine ⟨𝒩, fun c s ↦ rfl, fun c s ↦ ?_⟩
  obtain ⟨x, a, ψ, hψ, hψs, hev⟩ := h.exists_fillingMap_eventuallyEq hπ hR s.val
  exact ⟨x, a, ψ ∘ Subtype.val, hψ.comp s (contMDiff_subtypeVal (n := ω) s), hψs,
    continuous_subtypeVal.continuousAt.eventually hev⟩

end

end RiemannSurface

end TauCeti
