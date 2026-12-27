/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Interpolation
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.LeftRightLim

/-!
# Pairs and sums of càdlàg paths

Two half-line càdlàg paths `x` in `E` and `y` in `F` form the càdlàg path
`TauCeti.Cadlag.prodMk x y` in `E × F`, which is `t ↦ (x t, y t)`. The J1 topology on the paths in
`E × F` is finer than the product topology on pairs of paths: the coordinates of a path can be
aligned with those of a limit by different time changes, whereas the path itself needs a common one.

The pair `prodMk x y` is a J1-continuous function of `x` and `y` at `(x, y)` exactly when `x` and
`y` have no common jump time, that is, are never discontinuous at the same time
(`TauCeti.Cadlag.continuousAt_prodMk_iff`). The same criterion holds for the pointwise sum of two
paths, for instance real ones (`TauCeti.Cadlag.continuousAt_ofFun_add_iff`). So addition of real
càdlàg paths is not continuous: if `x i → x` and `y i → y`, but the paths `x i` and `y i` jump at
slightly different times near a common jump time of `x` and `y`, the sums make two jumps there,
where the sum of the limits makes at most one.

## Main declarations

* `TauCeti.Cadlag.prodMk`: the path `t ↦ (x t, y t)`.
* `Continuous.continuousAt_cadlagMap_prodMk_iff`: for a continuous `φ : E × F → G` that is
  injective in each variable up to inseparability, the path `t ↦ φ (x t, y t)` depends
  continuously on the paths at `(x, y)` if and only if they have no common jump time.
* `TauCeti.Cadlag.continuousAt_prodMk_iff`: the case of pairs.
* `TauCeti.Cadlag.continuousAt_ofFun_mul_iff`, `TauCeti.Cadlag.continuousAt_ofFun_add_iff`: the case
  of pointwise products and sums, for a continuous cancellative operation on a separated space.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Problem 12.2, p. 137, for the discontinuity of addition.
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace TauCeti.Cadlag

section ProdMk

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- The path `t ↦ (x t, y t)` in `E × F`. -/
def prodMk (x : Cadlag E) (y : Cadlag F) : Cadlag (E × F) :=
  ⟨fun t ↦ (x t, y t), x.isCadlag.prodMk y.isCadlag⟩

/-- The function underlying `prodMk x y` is `t ↦ (x t, y t)`. -/
@[simp] theorem coe_prodMk (x : Cadlag E) (y : Cadlag F) : ⇑(prodMk x y) = fun t ↦ (x t, y t) := by
  rfl

/-- The value of `prodMk x y` at `t` is `(x t, y t)`. -/
@[simp] theorem prodMk_apply (x : Cadlag E) (y : Cadlag F) (t : ℝ≥0) :
    prodMk x y t = (x t, y t) := by
  rfl

/-- The first coordinate of the path `prodMk x y` is `x`. -/
@[simp] theorem map_fst_prodMk (x : Cadlag E) (y : Cadlag F) : map Prod.fst (prodMk x y) = x :=
  ext fun t ↦ by rw [map_apply _ continuous_fst, prodMk_apply]

/-- The second coordinate of the path `prodMk x y` is `y`. -/
@[simp] theorem map_snd_prodMk (x : Cadlag E) (y : Cadlag F) : map Prod.snd (prodMk x y) = y :=
  ext fun t ↦ by rw [map_apply _ continuous_snd, prodMk_apply]

/-- A path in a product is the pair of its coordinates. -/
@[simp] theorem prodMk_map_fst_map_snd (z : Cadlag (E × F)) :
    prodMk (map Prod.fst z) (map Prod.snd z) = z :=
  ext fun t ↦ by rw [prodMk_apply, map_apply _ continuous_fst, map_apply _ continuous_snd]

/-- A pair of constant paths is constant. -/
@[simp] theorem prodMk_const (e : E) (f : F) : prodMk (const e) (const f) = const (e, f) :=
  ext fun t ↦ by simp only [prodMk_apply, const_apply]

end ProdMk

variable {E F ι : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]

/-- Let the time changes `r i` align the paths `x i` with `x₀`, and let the time changes `m i` tend
to the identity and eventually agree with `r i` at each time of `[0, T]` where `x₀` jumps by more
than `c`. Then eventually `x i ∘ m i` is within `d` of `x₀` on `[0, T]`, for every `d > c`. -/
private theorem eventually_forall_edist_apply_lt {l : Filter ι} {x : ι → Cadlag E} {x₀ : Cadlag E}
    {r m : ι → ℝ≥0 ≃o ℝ≥0} (hr : TendstoUniformly (fun i ↦ ⇑(r i).symm) id l)
    (hx : TendstoLocallyUniformly (fun i t ↦ x i (r i t)) x₀ l)
    (hm : Tendsto (fun i ↦ (m i).logSlope) l (𝓝 0)) {T : ℝ≥0} {c d : ℝ≥0∞} (hcd : c < d)
    (hmr : ∀ t ≤ T, ¬ContinuousAt x₀ t → c < edist (leftLim x₀ t) (x₀ t) →
      ∀ᶠ i in l, m i t = r i t) :
    ∀ᶠ i in l, ∀ t ≤ T, edist (x i (m i t)) (x₀ t) < d := by
  obtain ⟨b, hcb, hbd⟩ := exists_between hcd
  have hK : IsCompact (Iic T) := Icc_bot (a := T) ▸ isCompact_Icc
  suffices ∀ t ∈ Iic T, ∀ᶠ q : ι × ℝ≥0 in l ×ˢ 𝓝 t, edist (x q.1 (m q.1 q.2)) (x₀ q.2) < d from
    (Eventually.curry (hK.mem_prod_nhdsSet_of_forall this)).mono fun i hi ↦ hi.self_of_nhdsSet
  intro t ht
  -- The path `x i` at the time `m i u` is close to `x₀` at the time `σ (i, u)`, which tends to `t`.
  let σ (q : ι × ℝ≥0) : ℝ≥0 := (r q.1).symm (m q.1 q.2)
  have hmt : Tendsto (fun q : ι × ℝ≥0 ↦ m q.1 q.2) (l ×ˢ 𝓝 t) (𝓝 t) :=
    tendsto_snd.congr_uniformity <| tendstoLocallyUniformly_iff_forall_tendsto.1
      (OrderIso.tendstoLocallyUniformly_of_tendsto_logSlope hm) t
  have hσ : Tendsto σ (l ×ˢ 𝓝 t) (𝓝 t) := hmt.congr_uniformity <|
    (tendstoUniformly_iff_tendsto.1 hr).comp (tendsto_fst.prodMk tendsto_top)
  have hclose : ∀ᶠ q in l ×ˢ 𝓝 t, edist (x₀ (σ q)) (x q.1 (m q.1 q.2)) < d - b := by
    simpa only [σ, comp_apply, OrderIso.apply_symm_apply] using
      ((tendstoLocallyUniformly_iff_forall_tendsto.1 hx t).comp
        (tendsto_fst.prodMk hσ)).eventually (edist_mem_uniformity (tsub_pos_of_lt hbd))
  suffices ∀ᶠ q in l ×ˢ 𝓝 t, edist (x₀ (σ q)) (x₀ q.2) < b by
    filter_upwards [hclose, this] with q hq hq'
    calc edist (x q.1 (m q.1 q.2)) (x₀ q.2)
        ≤ edist (x₀ (σ q)) (x q.1 (m q.1 q.2)) + edist (x₀ (σ q)) (x₀ q.2) :=
          edist_triangle_left _ _ _
      _ < d - b + b := ENNReal.add_lt_add hq hq'
      _ = d := tsub_add_cancel_of_le hbd.le
  rcases le_or_gt (edist (leftLim x₀ t) (x₀ t)) c with hjump | hjump
  · exact (hσ.prodMk_nhds tendsto_snd).eventually
      (x₀.isCadlag.eventually_edist_lt (hjump.trans_lt hcb))
  have hdisc : ¬ContinuousAt x₀ t := fun h ↦ (zero_le.trans_lt hjump).ne'
    (x₀.isCadlag.inseparable_leftLim_iff.2 h).edist_eq_zero
  -- At a large jump, `σ (i, ·)` fixes `t`, so `σ (i, u)` and `u` are on the same side of `t`.
  have key {A : Set ℝ≥0} {a : E} (ha : Tendsto x₀ (𝓝[A] t) (𝓝 a))
      (hA : ∀ i, m i t = r i t → ∀ u ∈ A, σ (i, u) ∈ A) :
      ∀ᶠ q in l ×ˢ 𝓝[A] t, edist (x₀ (σ q)) (x₀ q.2) < b := by
    have hσA : Tendsto σ (l ×ˢ 𝓝[A] t) (𝓝[A] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hσ.mono_left (prod_mono_right _ nhdsWithin_le_nhds), ?_⟩
      filter_upwards [tendsto_fst.eventually (hmr t ht hdisc hjump),
        tendsto_snd.eventually self_mem_nhdsWithin] with q hq hqA using hA q.1 hq q.2 hqA
    refine ((ha.comp hσA).edist (ha.comp tendsto_snd)).eventually_lt_const ?_
    simpa using hcb.bot_lt
  rw [← nhdsLT_sup_nhdsGE, prod_sup, eventually_sup]
  exact ⟨key (x₀.isCadlag.tendsto_nhdsLT_leftLim t) fun i hi u hu ↦
      (r i).symm_apply_lt.2 (((m i).strictMono hu).trans_eq hi),
    key (continuousWithinAt_Ioi_iff_Ici.1 (x₀.isCadlag.isRightContinuous t)) fun i hi u hu ↦
      (r i).le_symm_apply.2 (hi.ge.trans ((m i).monotone hu))⟩

/-- If two paths have no common jump time, pairing of paths is J1-continuous at them. -/
private theorem continuousAt_prodMk {x : Cadlag E} {y : Cadlag F}
    (h : ∀ t, ContinuousAt x t ∨ ContinuousAt y t) :
    ContinuousAt (fun p : Cadlag E × Cadlag F ↦ prodMk p.1 p.2) (x, y) := by
  classical
  obtain ⟨r, hr, hx⟩ := exists_orderIso_tendstoLocallyUniformly_of_tendsto
    (continuousAt_fst (p := (x, y)))
  obtain ⟨s, hs, hy⟩ := exists_orderIso_tendstoLocallyUniformly_of_tendsto
    (continuousAt_snd (p := (x, y)))
  refine (nhds_basis_logSlope _).tendsto_right_iff.2 fun ⟨T, ε⟩ hε ↦ ?_
  obtain ⟨d, hd, hdε⟩ := exists_between hε
  obtain ⟨c, hc, hcd⟩ := exists_between hd
  -- At each of the finitely many large jumps, follow the time change of the path that jumps.
  let f (p : Cadlag E × Cadlag F) (t : ℝ≥0) : ℝ≥0 := if ContinuousAt x t then s p t else r p t
  have hlim {q : Cadlag E × Cadlag F → ℝ≥0 ≃o ℝ≥0}
      (hq : TendstoUniformly (fun p ↦ ⇑(q p).symm) id (𝓝 (x, y))) (t : ℝ≥0) :
      Tendsto (fun p ↦ q p t) (𝓝 (x, y)) (𝓝 t) :=
    Uniform.tendsto_nhds_left.2 <| by
      simpa [comp_def] using (tendstoUniformly_iff_tendsto.1 hq).comp
        (tendsto_id.prodMk (tendsto_top (f := fun p ↦ q p t)))
  have hf (t : ℝ≥0) : Tendsto (fun p ↦ f p t) (𝓝 (x, y)) (𝓝 t) := by
    by_cases ht : ContinuousAt x t
    · simpa [f, ht] using hlim hs t
    · simpa [f, ht] using hlim hr t
  have hfin := (x.isCadlag.finite_setOf_edist_leftLim_gt hc T).union
    (y.isCadlag.finite_setOf_edist_leftLim_gt hc T)
  obtain ⟨m, hm, hmf⟩ := hfin.toFinset.exists_tendsto_logSlope_eventually_eqOn (f := f)
    (l := 𝓝 (x, y)) (.of_forall fun p ↦ by simp [f, ← bot_eq_zero']) fun t _ ↦ hf t
  rw [Finite.coe_toFinset] at hmf
  have hxm : ∀ᶠ p in 𝓝 (x, y), ∀ t ≤ T, edist (p.1 (m p t)) (x t) < d := by
    refine eventually_forall_edist_apply_lt hr hx hm hcd fun t ht hxt hjump ↦ hmf.mono fun p hp ↦ ?_
    simpa only [f, ite_eq_right hxt] using hp (.inl ⟨ht, hjump⟩)
  have hym : ∀ᶠ p in 𝓝 (x, y), ∀ t ≤ T, edist (p.2 (m p t)) (y t) < d := by
    refine eventually_forall_edist_apply_lt hs hy hm hcd fun t ht hyt hjump ↦ hmf.mono fun p hp ↦ ?_
    simpa only [f, ite_eq_left ((h t).resolve_right hyt)] using hp (.inr ⟨ht, hjump⟩)
  filter_upwards [hm.eventually_lt_const hε, hxm, hym] with p hmp hxp hyp
  refine ⟨m p, hmp, (iSup₂_le fun t ht ↦ ?_).trans_lt hdε⟩
  rw [prodMk_apply, prodMk_apply, Prod.edist_eq]
  exact max_le (hxp t ht).le (hyp t ht).le

/-- **Functions of two paths.** Let `φ : E × F → G` be continuous and, up to inseparability,
injective in each variable. The path `t ↦ φ (x t, y t)` is a J1-continuous function of the pair of
paths at `(x, y)` if and only if, at every time, `x` or `y` is continuous. The hypotheses on
injectivity are only needed for the direct implication. -/
theorem _root_.Continuous.continuousAt_cadlagMap_prodMk_iff {G : Type*} [PseudoEMetricSpace G]
    {φ : E × F → G} (hφ : Continuous φ)
    (hl : ∀ e e' f, Inseparable (φ (e, f)) (φ (e', f)) → Inseparable e e')
    (hr : ∀ e f f', Inseparable (φ (e, f)) (φ (e, f')) → Inseparable f f')
    {x : Cadlag E} {y : Cadlag F} :
    ContinuousAt (fun p : Cadlag E × Cadlag F ↦ map φ (prodMk p.1 p.2)) (x, y) ↔
      ∀ t, ContinuousAt x t ∨ ContinuousAt y t := by
  refine ⟨fun h t ↦ ?_, fun h ↦ hφ.cadlagMap.continuousAt.comp (continuousAt_prodMk h)⟩
  by_contra! hxy
  obtain ⟨hx, hy⟩ := hxy
  refine hy (continuousAt_eval_iff.1 fun B hB ↦ ?_)
  have hlim : Tendsto (map φ (prodMk x y)) (𝓝[<] t) (𝓝 (φ (leftLim x t, leftLim y t))) := by
    simpa only [coe_map _ hφ, comp_def, prodMk_apply] using (hφ.tendsto _).comp
      ((x.isCadlag.tendsto_nhdsLT_leftLim t).prodMk_nhds (y.isCadlag.tendsto_nhdsLT_leftLim t))
  -- For `y'` close to `y`, the value `φ (x t, y' t)` is close to the left limit or to the value at
  -- `t` of the path `φ (x, y)`. Both are separated from `φ (x t, leftLim y t)`, so `y' t` cannot be
  -- close to `leftLim y t`, and has to be close to `y t`.
  have hsep₁ : Disjoint (𝓝 (φ (x t, leftLim y t))) (𝓝 (leftLim (map φ (prodMk x y)) t)) := by
    have : (𝓝[<] t).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 fun h ↦ hx (h ▸ x.continuousAt_zero)⟩
    rw [disjoint_nhds_nhds_iff_not_inseparable]
    exact fun h ↦ hx (x.isCadlag.inseparable_leftLim_iff.1 (hl _ _ _
      (h.trans hlim.inseparable_leftLim).symm))
  have hsep₂ : Disjoint (𝓝 (φ (x t, leftLim y t))) (𝓝 (map φ (prodMk x y) t)) := by
    rw [disjoint_nhds_nhds_iff_not_inseparable, map_apply _ hφ, prodMk_apply]
    exact fun h ↦ hy (y.isCadlag.inseparable_leftLim_iff.1 (hr _ _ _ h))
  obtain ⟨V, hV, U, hU, hVU⟩ := Filter.disjoint_iff.1 (hsep₁.sup_right hsep₂)
  have hW : (fun f ↦ φ (x t, f)) ⁻¹' V ∪ B ∈ 𝓝 (leftLim y t) :=
    mem_of_superset ((hφ.comp (.prodMk_right (x t))).continuousAt hV) subset_union_left
  have hy' : ∀ᶠ y' : Cadlag F in 𝓝 y, y' t ∈ (fun f ↦ φ (x t, f)) ⁻¹' V ∪ B :=
    (Continuous.prodMk_left t).continuousAt.eventually
      (eventually_nhds_apply_mem hW (mem_of_superset hB subset_union_right))
  have hφy' : ∀ᶠ y' : Cadlag F in 𝓝 y, map φ (prodMk x y') t ∈ U :=
    ((Continuous.prodMk_left t).continuousAt.eventually
      (eventually_nhds_apply_mem hU.1 hU.2)).filter_mono
        (h.comp (Continuous.prodMk_right x).continuousAt)
  refine mem_map.2 ?_
  filter_upwards [hy', hφy'] with y' h₁ h₂
  rw [map_apply _ hφ, prodMk_apply] at h₂
  exact h₁.resolve_left fun h₁ ↦ hVU.le_bot ⟨h₁, h₂⟩

/-- **Pairs of paths.** The path `t ↦ (x t, y t)` is a J1-continuous function of the pair of paths
at `(x, y)` if and only if, at every time, `x` or `y` is continuous. -/
theorem continuousAt_prodMk_iff {x : Cadlag E} {y : Cadlag F} :
    ContinuousAt (fun p : Cadlag E × Cadlag F ↦ prodMk p.1 p.2) (x, y) ↔
      ∀ t, ContinuousAt x t ∨ ContinuousAt y t := by
  simpa only [map_id] using
    (continuous_id (X := E × F)).continuousAt_cadlagMap_prodMk_iff (x := x) (y := y)
      (fun _ _ _ h ↦ h.map continuous_fst) fun _ _ _ h ↦ h.map continuous_snd

/-- The underlying function of the pointwise product of two paths. -/
@[to_additive (attr := simp) /-- The underlying function of the pointwise sum of two paths. -/]
theorem coe_ofFun_mul {M : Type*} [TopologicalSpace M] [Mul M] [ContinuousMul M] (x y : Cadlag M) :
    ⇑(ofFun (⇑x * ⇑y)) = ⇑x * ⇑y :=
  coe_ofFun (x.isCadlag.mul y.isCadlag)

/-- **Products of paths.** In an extended metric space with a continuous cancellative
multiplication, the pointwise product of two paths is a J1-continuous function of the pair of paths
at `(x, y)` if and only if, at every time, `x` or `y` is continuous. -/
@[to_additive /-- **Sums of paths.** In an extended metric space with a continuous cancellative
addition, such as `ℝ`, the pointwise sum of two paths is a J1-continuous function of the pair of
paths at `(x, y)` if and only if, at every time, `x` or `y` is continuous. -/]
theorem continuousAt_ofFun_mul_iff {M : Type*} [EMetricSpace M] [Mul M] [IsCancelMul M]
    [ContinuousMul M] {x y : Cadlag M} :
    ContinuousAt (fun p : Cadlag M × Cadlag M ↦ ofFun (⇑p.1 * ⇑p.2)) (x, y) ↔
      ∀ t, ContinuousAt x t ∨ ContinuousAt y t := by
  have h (x y : Cadlag M) : ofFun (⇑x * ⇑y) = map (fun q ↦ q.1 * q.2) (prodMk x y) := by
    ext t
    rw [coe_ofFun_mul, Pi.mul_apply, map_apply _ continuous_mul, prodMk_apply]
  simp only [h]
  exact continuous_mul.continuousAt_cadlagMap_prodMk_iff
    (fun _ _ _ h ↦ .of_eq (mul_right_cancel h.eq)) fun _ _ _ h ↦ .of_eq (mul_left_cancel h.eq)

end TauCeti.Cadlag
