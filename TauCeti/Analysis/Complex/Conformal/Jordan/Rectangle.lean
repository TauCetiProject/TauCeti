/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Jordan.UpperHalfPlane
public import TauCeti.Analysis.Complex.UpperHalfPlane.StripDoubleCover
import TauCeti.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Topology.Separation.InvFunOn

/-!
# Holomorphic double covers of the strip by a Jordan rectangle

Let `Ω` be a bounded domain of `ℂ` whose frontier is a Jordan curve, with four distinct frontier
points `x₁`, `y₁`, `x₂`, `y₂` in cyclic order: `x₁` and `x₂` separate `y₁` from `y₂` on the
frontier. They cut the frontier into four arcs, and `Ω` is a *rectangle* with corners `x₁`, `y₁`,
`x₂`, `y₂`. This file shows that there is a holomorphic map `u` of `Ω` into the strip
`0 < z.im < 1` which is a branched double cover with one branch point, extends continuously to
`closure Ω` away from the corners, maps the four arcs alternately to the two boundary lines of the
strip, and whose real part tends to `-∞` at `x₁` and `x₂` and to `+∞` at `y₁` and `y₂`. Any two
holomorphic maps of `Ω` into the strip that are continuous up to the boundary away from finitely
many points and send each boundary point to the same boundary line differ by a real translation;
two such maps with the same corner at the negative end never send the boundary to opposite lines.
So, when the sides are labelled alternately by two curves, as the `α`- and `β`-sides of a
rectangle in a Heegaard diagram are, the map is unique up to translation, and so is the line
carrying the sides on each curve.

These are the holomorphic strips of Heegaard Floer homology whose domain is an embedded
rectangle, in the cylindrical formulation: a holomorphic disc in `Sym²(Σ)` from the generator
`{x₁, x₂}` to `{y₁, y₂}` whose domain is the rectangle corresponds to the inclusion of `Ω` into
`Σ` together with the double cover `u` of the strip, the two preimages of a point `ζ` being the
two points of the disc at `ζ`. In the bigon case the corresponding map is the inverse of a
biholomorphic strip parametrization of `Ω`
(`TauCeti.exists_continuousOn_bijOn_strip_of_isJordanCurve_frontier`); here it has degree two.

## Main results

* `TauCeti.exists_mapsTo_strip_ncard_inter_preimage_of_isJordanCurve_frontier`: **existence**.
  There is a map `u`, holomorphic on `Ω` and continuous on `closure Ω` away from the corners, which
  maps `Ω` into the open strip and the frontier away from the corners into the two boundary lines,
  whose real part tends to `-∞` at `x₁` and `x₂` and to `+∞` at `y₁` and `y₂`, and for which there
  is a point `b ∈ Ω` such that every point of the strip other than `u b` has exactly two
  preimages in `Ω` and `u b` has exactly one.
  Over every point of a boundary line of the strip, the closure of `Ω` away from the corners has
  exactly two points, one on a side ending at `x₁` and one on a side ending at `x₂`.
* `TauCeti.exists_mapsTo_frontier_diff_setOf_im_eq_of_isJordanCurve_frontier`: **the sides**. If
  closed sets `A` and `B`, such as the `α`- and `β`-curves of a Heegaard diagram, cover the
  frontier, meet on it exactly at the corners, and at each corner a side on `A` meets a side on
  `B`, then such a map `u` sends the two sides on `A` to one boundary line of the strip and the two
  sides on `B` to the other.
* `TauCeti.exists_eqOn_add_of_mapsTo_strip`: **uniqueness up to translation**. Two holomorphic maps
  of a bounded domain into the strip, continuous on the closure away from a finite set, whose
  imaginary parts agree on the frontier away from that set, differ by a real translation on the
  closure away from that set.
* `TauCeti.not_forall_mem_frontier_im_add_im_eq_one`: **orientation**. Two such maps whose real
  parts tend to `-∞` at the same point do not send the frontier to opposite boundary lines.
* `TauCeti.exists_eqOn_add_of_mapsTo_frontier_diff`: hence two such maps which each send the sides
  on `A` to one line and the sides on `B` to the other differ by a real translation. So the line
  carrying the sides on `A` is decided by `Ω`, `A`, `B` and the corners.

The map is obtained from Carathéodory's theorem on the closed upper half-plane,
`TauCeti.exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_frontier`, with `∞` sent to
`y₂`: if `a₁`, `c` and `a₂` are the real prevertices of `x₁`, `y₁` and `x₂`, the separation
hypothesis says that `c` lies between `a₁` and `a₂`, and `u` is the inverse of the Carathéodory
map followed by the upper half-plane model `w ↦ log ((w - a₁) * (w - a₂) / (w - c)) / π` of
`TauCeti.ncard_inter_preimage_log_sub_mul_sub_div_sub_div_pi`. Over a boundary line of the strip
the model has two real preimages, one on the side of `a₁` and one on the side of `a₂`
(`TauCeti.exists_inter_preimage_log_sub_mul_sub_div_sub_div_pi_eq_pair`), and the Carathéodory map
carries the real parameters between them and `a₁`, `a₂` to arcs of the frontier ending at `x₁` and
`x₂`. Uniqueness is the maximum principle
with finitely many exceptional boundary points,
`Complex.exists_eqOn_add_ofReal_of_forall_mem_frontier_im_eq`, applied to the bounded imaginary
parts.

On the real line the model sends the four intervals cut out by `a₁`, `c`, `a₂` alternately to the
two boundary lines, according to the sign of `(t - a₁) * (t - a₂) / (t - c)`
(`TauCeti.im_log_sub_mul_sub_div_sub_div_pi_ofReal`). The Carathéodory map carries these intervals
to the four sides. Each side lies on `A` or on `B`, being connected and avoiding `A ∩ B`, and the
hypothesis at the corners makes the sides alternate between `A` and `B` as well, which gives the
labelling. For the orientation statement, if `u` and `v` sent the frontier to opposite lines, then
`v` would be a translate of `i - u`, by the uniqueness statement, so `re u + re v` would be
constant, whereas it tends to `-∞` at the common corner.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. 159 (2004), 1027--1158.
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. 10 (2006),
  955--1097.
* L. Ahlfors, *Complex Analysis*, Ch. 6.
-/

public section

open Bornology Complex Filter Function Set Topology
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Real

namespace TauCeti

/-! ### Uniqueness up to translation -/

/-- **Strip maps with the same boundary lines are unique up to translation.** Let `Ω` be a bounded,
preconnected open set and `F` a finite set, and let `u` and `v` be holomorphic maps of `Ω` into the
strip `0 < z.im < 1`, continuous on `closure Ω` away from `F`. If `u` and `v` send each point of
`frontier Ω \ F` to the same boundary line of the strip, that is `(u z).im = (v z).im` there, then
`u` and `v` differ by a real translation on `closure Ω \ F`. -/
theorem exists_eqOn_add_of_mapsTo_strip {Ω F : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩb : IsBounded Ω) (hF : F.Finite) {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u Ω)
    (hv : DifferentiableOn ℂ v Ω) (huc : ContinuousOn u (closure Ω \ F))
    (hvc : ContinuousOn v (closure Ω \ F)) (huΩ : MapsTo u Ω {z | z.im ∈ Ioo 0 1})
    (hvΩ : MapsTo v Ω {z | z.im ∈ Ioo 0 1})
    (him : ∀ z ∈ frontier Ω \ F, (u z).im = (v z).im) :
    ∃ c : ℝ, EqOn u (fun z => v z + c) (closure Ω \ F) := by
  refine Complex.exists_eqOn_add_ofReal_of_forall_mem_frontier_im_eq hΩo hΩc hΩb hF hu hv huc hvc
    (Metric.isBounded_Ioo (-1 : ℝ) 1 |>.subset ?_) him
  rintro _ ⟨z, hz, rfl⟩
  have h₁ := huΩ hz
  have h₂ := hvΩ hz
  simp only [mem_ofPred_eq, mem_Ioo] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- **Strip maps with the same negative end do not exchange the boundary lines.** Let `Ω` be a
bounded, preconnected open set and `F` a finite set, and let `u` and `v` be holomorphic maps of `Ω`
into the strip `0 < z.im < 1`, continuous on `closure Ω` away from `F`, whose real parts both tend
to `-∞` at a point `x` of the closure of `closure Ω \ F`. Then `u` and `v` cannot send every point
of `frontier Ω \ F` to opposite boundary lines of the strip. -/
theorem not_forall_mem_frontier_im_add_im_eq_one {Ω F : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hΩb : IsBounded Ω) (hF : F.Finite) {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u Ω) (hv : DifferentiableOn ℂ v Ω)
    (huc : ContinuousOn u (closure Ω \ F)) (hvc : ContinuousOn v (closure Ω \ F))
    (huΩ : MapsTo u Ω {z | z.im ∈ Ioo 0 1}) (hvΩ : MapsTo v Ω {z | z.im ∈ Ioo 0 1}) {x : ℂ}
    (hx : x ∈ closure (closure Ω \ F)) (hux : Tendsto u (𝓝[closure Ω \ F] x) (comap re atBot))
    (hvx : Tendsto v (𝓝[closure Ω \ F] x) (comap re atBot)) :
    ¬∀ z ∈ frontier Ω \ F, (u z).im + (v z).im = 1 := by
  intro him
  -- `I - u` sends each boundary point to the line of `v`, so it is a translate of `v`
  obtain ⟨c, hc⟩ := exists_eqOn_add_of_mapsTo_strip (v := fun z => I - u z) hΩo hΩc hΩb hF hv
    ((differentiableOn_const I).sub hu) hvc (continuousOn_const.sub huc) hvΩ
    (fun z hz => by
      have h := huΩ hz
      simp only [mem_ofPred_eq, mem_Ioo, sub_im, I_im] at h ⊢
      constructor <;> linarith)
    (fun z hz => by simp only [sub_im, I_im]; linarith [him z hz])
  -- so `re u + re v` is constant near `x`, although it tends to `-∞` there
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  refine not_tendsto_const_atBot c (𝓝[closure Ω \ F] x) <|
    (tendsto_comap_iff.mp hux).atBot_add_atBot (tendsto_comap_iff.mp hvx) |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp [hc hz]

/-- **Strip maps with the same sides on the same lines are unique up to translation.** Let `Ω` be
a bounded, preconnected open set, `F` a finite set, and `A`, `B` sets meeting on `frontier Ω` only
inside `F`, such as the `α`- and `β`-curves along the sides of a domain of a Heegaard diagram. Let
`u` and `v` be holomorphic maps of `Ω` into the strip `0 < z.im < 1`, continuous on `closure Ω` away
from `F`, whose real parts tend to `-∞` at a point `x` of the closure of `closure Ω \ F`, and each
of which sends the points of `frontier Ω \ F` outside `B` to one boundary line of the strip and
those outside `A` to the other. Then `u` and `v` differ by a real translation on `closure Ω \ F`;
in particular, the boundary line carrying the points outside `B` is the same for both. -/
theorem exists_eqOn_add_of_mapsTo_frontier_diff {Ω F A B : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hΩb : IsBounded Ω) (hF : F.Finite)
    (hAB : frontier Ω ∩ (A ∩ B) ⊆ F) {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u Ω)
    (hv : DifferentiableOn ℂ v Ω) (huc : ContinuousOn u (closure Ω \ F))
    (hvc : ContinuousOn v (closure Ω \ F)) (huΩ : MapsTo u Ω {z | z.im ∈ Ioo 0 1})
    (hvΩ : MapsTo v Ω {z | z.im ∈ Ioo 0 1}) {x : ℂ} (hx : x ∈ closure (closure Ω \ F))
    (hux : Tendsto u (𝓝[closure Ω \ F] x) (comap re atBot))
    (hvx : Tendsto v (𝓝[closure Ω \ F] x) (comap re atBot))
    (hu' : (MapsTo u ((frontier Ω \ F) \ B) {z | z.im = 0} ∧
        MapsTo u ((frontier Ω \ F) \ A) {z | z.im = 1}) ∨
      (MapsTo u ((frontier Ω \ F) \ B) {z | z.im = 1} ∧
        MapsTo u ((frontier Ω \ F) \ A) {z | z.im = 0}))
    (hv' : (MapsTo v ((frontier Ω \ F) \ B) {z | z.im = 0} ∧
        MapsTo v ((frontier Ω \ F) \ A) {z | z.im = 1}) ∨
      (MapsTo v ((frontier Ω \ F) \ B) {z | z.im = 1} ∧
        MapsTo v ((frontier Ω \ F) \ A) {z | z.im = 0})) :
    ∃ c : ℝ, EqOn u (fun z => v z + c) (closure Ω \ F) := by
  -- every point of `frontier Ω \ F` lies outside `A` or outside `B`
  have hside (z : ℂ) (hz : z ∈ frontier Ω \ F) :
      z ∈ (frontier Ω \ F) \ B ∨ z ∈ (frontier Ω \ F) \ A :=
    by_contra fun h => hz.2 <| hAB ⟨hz.1, not_not.mp fun hA => h (.inr ⟨hz, hA⟩),
      not_not.mp fun hB => h (.inl ⟨hz, hB⟩)⟩
  -- the labellings are either the same or swapped
  have hlab : (∀ z ∈ frontier Ω \ F, (u z).im = (v z).im) ∨
      ∀ z ∈ frontier Ω \ F, (u z).im + (v z).im = 1 := by
    rcases hu' with ⟨hu₁, hu₂⟩ | ⟨hu₁, hu₂⟩ <;> rcases hv' with ⟨hv₁, hv₂⟩ | ⟨hv₁, hv₂⟩ <;>
      [left; right; right; left] <;>
      · intro z hz
        rcases hside z hz with h | h
        · norm_num [mem_ofPred_eq.mp (hu₁ h), mem_ofPred_eq.mp (hv₁ h)]
        · norm_num [mem_ofPred_eq.mp (hu₂ h), mem_ofPred_eq.mp (hv₂ h)]
  -- swapped labellings would exchange the boundary lines, which the ends forbid
  exact exists_eqOn_add_of_mapsTo_strip hΩo hΩc hΩb hF hu hv huc hvc huΩ hvΩ <| hlab.resolve_right
    (not_forall_mem_frontier_im_add_im_eq_one hΩo hΩc hΩb hF hu hv huc hvc huΩ hvΩ hx hux hvx)

/-! ### Existence -/

/-- **The separation hypothesis interlaces the prevertices.** Let `f` be continuous and injective
on the closed upper half-plane, mapping the real line into a set `T` and tending to `y₂` at
infinity. If `f a₁ = x₁`, `f a₂ = x₂` and `f c = y₁` for real `a₁`, `a₂`, `c` with `c ≠ a₁, a₂`, and
`x₁` and `x₂` separate `y₁` from `y₂ ∈ T` in `T`, then `c` lies strictly between `a₁` and `a₂`:
otherwise the image of a real half-line, together with its limit `y₂`, would join `y₁` to `y₂` in
`T \ {x₁, x₂}`. -/
private theorem mul_pos_of_notMem_connectedComponentIn {T : Set ℂ} {f : ℂ → ℂ}
    {x₁ x₂ y₁ y₂ : ℂ} {a₁ a₂ c : ℝ} (hfc : ContinuousOn f {z | 0 ≤ z.im})
    (hinj : InjOn f {z | 0 ≤ z.im}) (hfT : ∀ t : ℝ, f t ∈ T)
    (hfy : Tendsto f (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 y₂)) (hy₂ : y₂ ∈ T \ {x₁, x₂})
    (hfa₁ : f a₁ = x₁) (hfa₂ : f a₂ = x₂) (hfc₁ : f c = y₁) (ha₁c : a₁ ≠ c) (ha₂c : a₂ ≠ c)
    (hsep : y₂ ∉ connectedComponentIn (T \ {x₁, x₂}) y₁) : 0 < (c - a₁) * (a₂ - c) := by
  have hreal (t : ℝ) : (t : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
  set fr : ℝ → ℂ := fun t => f t
  have hfrc : Continuous fr := hfc.comp_continuous continuous_ofReal hreal
  -- a preconnected set of reals containing `c` but not `a₁`, `a₂`, with `y₂` as a limit point
  have hsepI (I : Set ℝ) (hI : IsPreconnected I) (hcI : c ∈ I) (h₁ : a₁ ∉ I) (h₂ : a₂ ∉ I)
      (hcl : y₂ ∈ closure (fr '' I)) : False := by
    have hC : IsPreconnected (insert y₂ (fr '' I)) :=
      (hI.image fr hfrc.continuousOn).subset_closure (subset_insert _ _)
        (insert_subset_iff.mpr ⟨hcl, subset_closure⟩)
    have hfx (t a : ℝ) (ht : t ∈ I) (ha : a ∉ I) : fr t ≠ f a := fun h =>
      ha (ofReal_injective (hinj (hreal t) (hreal a) h) ▸ ht)
    have hCsub : insert y₂ (fr '' I) ⊆ T \ {x₁, x₂} := by
      refine insert_subset_iff.mpr ⟨hy₂, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨hfT t, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hfa₁ ▸ hfx t a₁ ht h₁, hfa₂ ▸ hfx t a₂ ht h₂⟩
    exact hsep (hC.subset_connectedComponentIn (mem_insert_of_mem _ ⟨c, hcI, hfc₁⟩) hCsub
      (mem_insert _ _))
  have hend (l : Filter ℝ) (hl : Tendsto (fun t : ℝ => (t : ℂ)) l (cobounded ℂ)) :
      Tendsto fr l (𝓝 y₂) :=
    hfy.comp (tendsto_inf.mpr ⟨hl, tendsto_principal.mpr (Eventually.of_forall hreal)⟩)
  rcases ha₁c.lt_or_gt with h₁ | h₁ <;> rcases ha₂c.lt_or_gt with h₂ | h₂
  · refine (hsepI (Ioi (max a₁ a₂)) isPreconnected_Ioi (max_lt h₁ h₂) (by simp) (by simp)
      (mem_closure_of_tendsto (hend _ ?_)
        ((eventually_gt_atTop _).mono fun t ht => mem_image_of_mem fr ht))).elim
    exact tendsto_norm_atTop_iff_cobounded.mp (by simpa using tendsto_abs_atTop_atTop)
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · refine (hsepI (Iio (min a₁ a₂)) isPreconnected_Iio (lt_min h₁ h₂) (by simp) (by simp)
      (mem_closure_of_tendsto (hend _ ?_)
        ((eventually_lt_atBot _).mono fun t ht => mem_image_of_mem fr ht))).elim
    exact tendsto_norm_atTop_iff_cobounded.mp (by simpa using tendsto_abs_atBot_atTop)

/-- Real prevertices `a₁`, `a₂` and `c` of the corners `x₁`, `x₂` and `y₁` under a Carathéodory map
`f` sending infinity to `y₂`, with `c` strictly between `a₁` and `a₂`. -/
private theorem exists_prevertices_mul_pos {Ω : Set ℂ} {f : ℂ → ℂ} {x₁ y₁ x₂ y₂ : ℂ}
    (hfc : ContinuousOn f {z | 0 ≤ z.im}) (hinj : InjOn f {z | 0 ≤ z.im})
    (hfR : BijOn f {z | z.im = 0} (frontier Ω \ {y₂}))
    (hfy : Tendsto f (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 y₂)) (hx₁ : x₁ ∈ frontier Ω)
    (hx₂ : x₂ ∈ frontier Ω) (hy₁ : y₁ ∈ frontier Ω \ {x₁, x₂}) (hy₂ : y₂ ∈ frontier Ω \ {x₁, x₂})
    (hsep : y₂ ∉ connectedComponentIn (frontier Ω \ {x₁, x₂}) y₁) :
    ∃ a₁ a₂ c : ℝ, f a₁ = x₁ ∧ f a₂ = x₂ ∧ f c = y₁ ∧ a₁ ≠ c ∧ a₂ ≠ c ∧
      0 < (c - a₁) * (a₂ - c) := by
  have hy₁y₂ : y₁ ≠ y₂ := fun h => hsep (h ▸ mem_connectedComponentIn hy₁)
  have hy₂' := hy₂
  simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hy₁ hy₂
  have hpre (z : ℂ) (hz : z ∈ frontier Ω) (hzy : z ≠ y₂) : ∃ a : ℝ, f a = z := by
    obtain ⟨w, hw, hfw⟩ := hfR.surjOn ⟨hz, hzy⟩
    exact ⟨w.re, by rw [← hfw]; congr 1; exact RCLike.re_eq_self_of_im_eq_zero hw⟩
  obtain ⟨a₁, hfa₁⟩ := hpre x₁ hx₁ (Ne.symm hy₂.2.1)
  obtain ⟨a₂, hfa₂⟩ := hpre x₂ hx₂ (Ne.symm hy₂.2.2)
  obtain ⟨c, hfc₁⟩ := hpre y₁ hy₁.1 hy₁y₂
  have hne {s t : ℝ} (h : f s ≠ f t) : s ≠ t := fun hst => h (by rw [hst])
  have ha₁c : a₁ ≠ c := hne (by rw [hfa₁, hfc₁]; exact Ne.symm hy₁.2.1)
  have ha₂c : a₂ ≠ c := hne (by rw [hfa₂, hfc₁]; exact Ne.symm hy₁.2.2)
  exact ⟨a₁, a₂, c, hfa₁, hfa₂, hfc₁, ha₁c, ha₂c, mul_pos_of_notMem_connectedComponentIn hfc hinj
    (fun t => (hfR.mapsTo (show (t : ℂ) ∈ {z : ℂ | z.im = 0} by simp)).1) hfy hy₂' hfa₁ hfa₂
    hfc₁ ha₁c ha₂c hsep⟩

/-- The inverse `invFunOn f {z | 0 ≤ z.im}` of a Carathéodory map `f` of the closed upper
half-plane onto `closure Ω \ {y₂}`, with `f` tending to `y₂` at infinity, is continuous on
`closure Ω \ {y₂}`, tends to infinity at `y₂`, is holomorphic on `Ω` with values in the upper
half-plane, maps the frontier to the real line, and inverts `f` on both sides. -/
private theorem invFunOn_caratheodory {Ω : Set ℂ} {f : ℂ → ℂ} {y₂ : ℂ}
    (hfc : ContinuousOn f {z | 0 ≤ z.im})
    (hfd : DifferentiableOn ℂ f upperHalfPlaneSet) (hfH : BijOn f upperHalfPlaneSet Ω)
    (hfcl : BijOn f {z | 0 ≤ z.im} (closure Ω \ {y₂}))
    (hfR : BijOn f {z | z.im = 0} (frontier Ω \ {y₂}))
    (hfy : Tendsto f (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 y₂)) :
    ContinuousOn (invFunOn f {z | 0 ≤ z.im}) (closure Ω \ {y₂}) ∧
      Tendsto (invFunOn f {z | 0 ≤ z.im}) (𝓝[closure Ω \ {y₂}] y₂) (cobounded ℂ) ∧
      DifferentiableOn ℂ (invFunOn f {z | 0 ≤ z.im}) Ω ∧
      MapsTo (invFunOn f {z | 0 ≤ z.im}) Ω upperHalfPlaneSet ∧
      MapsTo (invFunOn f {z | 0 ≤ z.im}) (frontier Ω \ {y₂}) {z | z.im = 0} ∧
      MapsTo (invFunOn f {z | 0 ≤ z.im}) (closure Ω \ {y₂}) {z | 0 ≤ z.im} ∧
      (∀ z ∈ closure Ω \ {y₂}, f (invFunOn f {z | 0 ≤ z.im} z) = z) ∧
      ∀ w ∈ {z : ℂ | 0 ≤ z.im}, invFunOn f {z | 0 ≤ z.im} (f w) = w := by
  have hH₀ : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const continuous_im
  have himage : f '' {z | 0 ≤ z.im} = closure Ω \ {y₂} := hfcl.image_eq
  have hφf : ∀ w ∈ {z : ℂ | 0 ≤ z.im}, invFunOn f {z | 0 ≤ z.im} (f w) = w :=
    fun w hw => hfcl.injOn.leftInvOn_invFunOn hw
  have hφH : MapsTo (invFunOn f {z | 0 ≤ z.im}) Ω upperHalfPlaneSet := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hfH.surjOn hz
    rw [hφf w (upperHalfPlaneSet_subset_im_nonneg hw)]
    exact hw
  rw [Metric.cobounded_eq_cocompact] at hfy ⊢
  refine ⟨himage ▸ hfc.continuousOn_invFunOn_image_of_tendsto_cocompact hH₀ hfcl.injOn hfy
      (by simp [himage]), himage ▸ hfc.tendsto_invFunOn_cocompact hH₀ (by simp [himage]), ?_,
    hφH, fun z hz => ?_, fun z hz => hfcl.surjOn.mapsTo_invFunOn hz,
    fun z hz => hfcl.surjOn.rightInvOn_invFunOn hz, hφf⟩
  · -- on `Ω` the inverse agrees with the holomorphic inverse of `f` on the upper half-plane
    have hinv := hfd.invFunOn UpperHalfPlane.isOpen_upperHalfPlaneSet hfH.injOn
    rw [hfH.image_eq] at hinv
    refine hinv.congr fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := hfH.surjOn hz
    rw [hφf w (upperHalfPlaneSet_subset_im_nonneg hw), hfH.injOn.leftInvOn_invFunOn hw]
  · obtain ⟨w, hw, rfl⟩ := hfR.surjOn hz
    rw [hφf w hw.out.ge]
    exact hw

/-- For `φ` an inverse of a bijection `f` of the upper half-plane onto `Ω`, the fibres of `Λ ∘ φ`
on `Ω` are the images under `f` of the fibres of `Λ` on the upper half-plane, and have the same
cardinality. -/
private theorem ncard_inter_preimage_comp {Ω : Set ℂ} {f φ Λ : ℂ → ℂ}
    (hfH : BijOn f upperHalfPlaneSet Ω) (hφH : MapsTo φ Ω upperHalfPlaneSet)
    (hfφ : ∀ z ∈ Ω, f (φ z) = z) (hφf : ∀ w ∈ upperHalfPlaneSet, φ (f w) = w) (ζ : ℂ) :
    (Ω ∩ (Λ ∘ φ) ⁻¹' {ζ}).ncard = (upperHalfPlaneSet ∩ Λ ⁻¹' {ζ}).ncard := by
  have hfib : Ω ∩ (Λ ∘ φ) ⁻¹' {ζ} = f '' (upperHalfPlaneSet ∩ Λ ⁻¹' {ζ}) := by
    ext z
    constructor
    · rintro ⟨hz, hζz⟩
      exact ⟨φ z, ⟨hφH hz, hζz⟩, hfφ z hz⟩
    · rintro ⟨w, ⟨hw, hζw⟩, rfl⟩
      exact ⟨hfH.mapsTo hw, by simpa [comp_apply, hφf w hw] using hζw⟩
  rw [hfib, (hfH.injOn.mono inter_subset_left).ncard_image]

/-- For a Carathéodory map `f`, continuous on the closed upper half-plane, if the real parameters
between `a` and `t ≠ a`, other than `a`, are sent into `frontier Ω \ C`, then `f a` lies in the
closure of the component of `frontier Ω \ C` containing `f t`: the image of those parameters is a
connected arc from `f t` towards `f a`. -/
private theorem mem_closure_connectedComponentIn_of_continuousOn {Ω C : Set ℂ} {f : ℂ → ℂ}
    (hfc : ContinuousOn f {z | 0 ≤ z.im}) {a t : ℝ} (hta : t ≠ a)
    (hI : ∀ s ∈ uIcc a t, s ≠ a → f s ∈ frontier Ω \ C) :
    f a ∈ closure (connectedComponentIn (frontier Ω \ C) (f t)) := by
  have hFc : Continuous fun s : ℝ => f s := hfc.comp_continuous continuous_ofReal fun _ => by simp
  obtain ⟨hpre, hcl⟩ : IsPreconnected (uIcc a t \ {a}) ∧ a ∈ closure (uIcc a t \ {a}) := by
    rcases hta.lt_or_gt with h | h
    · rw [uIcc_of_ge h.le, Icc_sdiff_right]
      exact ⟨isPreconnected_Ico, closure_Ico h.ne ▸ right_mem_Icc.2 h.le⟩
    · rw [uIcc_of_le h.le, Icc_sdiff_left]
      exact ⟨isPreconnected_Ioc, closure_Ioc h.ne ▸ left_mem_Icc.2 h.le⟩
  refine closure_mono ((hpre.image _ hFc.continuousOn).subset_connectedComponentIn
    ⟨t, ⟨right_mem_uIcc, hta⟩, rfl⟩ ?_) (hFc.continuousAt.continuousWithinAt.mem_closure_image hcl)
  rintro _ ⟨s, ⟨hs, hsa⟩, rfl⟩
  exact hI s hs hsa

/-- **The fibres over the boundary lines, read through a Carathéodory map.** Let `f` be a
Carathéodory map of the closed upper half-plane onto `closure Ω \ {y₂}`, with inverse `φ`, sending
the real prevertices `a₁`, `a₂`, `c` to the corners `x₁`, `x₂`, `y₁`. Over a point `ζ` of a
boundary line of the strip, the map `Λ ∘ φ` of the rectangle has exactly two preimages `w₁ ≠ w₂`
in the closure of `Ω` away from the corners. They are the images of the two real preimages of `ζ`
under `Λ`, and `w₁` lies on a side of the rectangle ending at `x₁`, `w₂` on one ending at `x₂`:
the parameters between `a₁` and the preimage of `w₁` avoid the other prevertices, and so are sent
to a connected arc of the frontier, away from the corners, from `w₁` to `x₁`. -/
private theorem exists_inter_preimage_eq_pair_of_caratheodory {Ω : Set ℂ} {f φ : ℂ → ℂ}
    {x₁ y₁ x₂ y₂ : ℂ} {a₁ a₂ c : ℝ} (hfc : ContinuousOn f {z | 0 ≤ z.im})
    (hfR : BijOn f {z | z.im = 0} (frontier Ω \ {y₂}))
    (hφH₀ : MapsTo φ (closure Ω \ {y₂}) {z | 0 ≤ z.im})
    (hfφ : ∀ z ∈ closure Ω \ {y₂}, f (φ z) = z) (hφf : ∀ w ∈ {z : ℂ | 0 ≤ z.im}, φ (f w) = w)
    (hfa₁ : f a₁ = x₁) (hfa₂ : f a₂ = x₂) (hfc₁ : f c = y₁) (hq : 0 < (c - a₁) * (a₂ - c))
    {ζ : ℂ} (hζ : ζ.im = 0 ∨ ζ.im = 1) :
    ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧
      (closure Ω \ {x₁, y₁, x₂, y₂}) ∩
          ((fun w : ℂ => log ((w - a₁) * (w - a₂) / (w - c)) / π) ∘ φ) ⁻¹' {ζ} = {w₁, w₂} ∧
      x₁ ∈ closure (connectedComponentIn (frontier Ω \ {x₁, y₁, x₂, y₂}) w₁) ∧
      x₂ ∈ closure (connectedComponentIn (frontier Ω \ {x₁, y₁, x₂, y₂}) w₂) := by
  set C : Set ℂ := {x₁, y₁, x₂, y₂}
  obtain ⟨t₁, t₂, hne, hc₁, ha₂₁, ha₁₂, hc₂, hfib⟩ :=
    exists_inter_preimage_log_sub_mul_sub_div_sub_div_pi_eq_pair hq hζ
  have hH (t : ℝ) : (t : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
  have hinj {s t : ℝ} (h : f s = f t) : s = t := by
    have := (hφf s (hH s)).symm.trans (h ▸ hφf t (hH t))
    exact_mod_cast this
  -- real parameters other than the three prevertices go to the frontier away from the corners
  have hF {t : ℝ} (ha₁ : t ≠ a₁) (hc : t ≠ c) (ha₂ : t ≠ a₂) : f t ∈ frontier Ω \ C := by
    obtain ⟨hfr, hy₂⟩ := hfR.mapsTo (show (t : ℂ) ∈ {z : ℂ | z.im = 0} by simp)
    refine ⟨hfr, ?_⟩
    simp only [C, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => ha₁ (hinj (h.trans hfa₁.symm)), fun h => hc (hinj (h.trans hfc₁.symm)),
      fun h => ha₂ (hinj (h.trans hfa₂.symm)), hy₂⟩
  -- the two real preimages of `ζ` avoid the prevertices
  have hmem {t : ℝ} (ht : t = t₁ ∨ t = t₂) : t ≠ a₁ ∧ t ≠ c ∧ t ≠ a₂ := by
    have : (t : ℂ) ∈ ({(t₁ : ℂ), (t₂ : ℂ)} : Set ℂ) := by rcases ht with rfl | rfl <;> simp
    rw [← hfib] at this
    simp only [mem_inter_iff, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at this
    exact ⟨fun h => this.1.2.1 (by rw [h]), fun h => this.1.2.2.1 (by rw [h]),
      fun h => this.1.2.2.2 (by rw [h])⟩
  obtain ⟨ha₁, -, -⟩ := hmem (.inl rfl)
  obtain ⟨-, -, ha₂⟩ := hmem (.inr rfl)
  refine ⟨f t₁, f t₂, fun h => hne (hinj h), ?_,
    hfa₁ ▸ mem_closure_connectedComponentIn_of_continuousOn hfc ha₁ fun s hs hsa =>
      hF hsa (fun h => hc₁ (h ▸ hs)) fun h => ha₂₁ (h ▸ hs),
    hfa₂ ▸ mem_closure_connectedComponentIn_of_continuousOn hfc ha₂ fun s hs hsa =>
      hF (fun h => ha₁₂ (h ▸ hs)) (fun h => hc₂ (h ▸ hs)) hsa⟩
  ext z
  constructor
  · rintro ⟨⟨hzcl, hzC⟩, hz⟩
    have hzy : z ∈ closure Ω \ {y₂} := ⟨hzcl, fun h => hzC (by simp [C, mem_singleton_iff.1 h])⟩
    have hφz : φ z ∈ ({w : ℂ | 0 ≤ w.im} \ {(a₁ : ℂ), (c : ℂ), (a₂ : ℂ)}) ∩
        (fun w : ℂ => log ((w - a₁) * (w - a₂) / (w - c)) / π) ⁻¹' {ζ} := by
      refine ⟨⟨hφH₀ hzy, ?_⟩, hz⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨fun h => hzC ?_, fun h => hzC ?_, fun h => hzC ?_⟩ <;> rw [← hfφ z hzy, h]
      exacts [hfa₁ ▸ by simp [C], hfc₁ ▸ by simp [C], hfa₂ ▸ by simp [C]]
    rw [hfib] at hφz
    rcases hφz with h | h <;> rw [← hfφ z hzy, h] <;> simp
  · have hfib' {t : ℝ} (ht : t = t₁ ∨ t = t₂) : f t ∈ (closure Ω \ C) ∩
        ((fun w : ℂ => log ((w - a₁) * (w - a₂) / (w - c)) / π) ∘ φ) ⁻¹' {ζ} := by
      obtain ⟨h₁, h₂, h₃⟩ := hmem ht
      have hΛ : (t : ℂ) ∈ ({(t₁ : ℂ), (t₂ : ℂ)} : Set ℂ) := by rcases ht with rfl | rfl <;> simp
      rw [← hfib] at hΛ
      exact ⟨⟨frontier_subset_closure (hF h₁ h₂ h₃).1, (hF h₁ h₂ h₃).2⟩, by
        simpa [comp_apply, hφf t (hH t)] using hΛ.2⟩
    rintro (rfl | rfl)
    exacts [hfib' (.inl rfl), hfib' (.inr rfl)]

/-! ### The sides of the rectangle -/

/-- If `φ` is continuous on a set `S` at a point `f t₀` of its closure, with `φ (f t₀) = t₀`, and
sends each point `z` of `S` to a real parameter with `f (φ z) = z`, then points of `S` come from
real parameters arbitrarily close to `t₀`. -/
private theorem exists_abs_sub_lt_and_mem {S : Set ℂ} {f φ : ℂ → ℂ} {t₀ δ : ℝ}
    (hφc : ContinuousWithinAt φ S (f t₀)) (hφt₀ : φ (f t₀) = t₀) (hmem : f t₀ ∈ closure S)
    (hS : ∀ z ∈ S, (φ z).im = 0 ∧ f (φ z) = z) (hδ : 0 < δ) :
    ∃ t : ℝ, |t - t₀| < δ ∧ f t ∈ S := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have ht := hφc.tendsto
  rw [hφt₀] at ht
  obtain ⟨z, hzδ, hzS⟩ :=
    ((ht.eventually (Metric.ball_mem_nhds _ hδ)).and self_mem_nhdsWithin).exists
  obtain ⟨him, hfz⟩ := hS z hzS
  have hre : ((φ z).re : ℂ) = φ z := RCLike.re_eq_self_of_im_eq_zero him
  refine ⟨(φ z).re, ?_, by rwa [hre, hfz]⟩
  rw [dist_of_im_eq (by simpa using him), ofReal_re, Real.dist_eq] at hzδ
  exact hzδ

/-- The data of a Carathéodory parametrization `f` of the frontier of `Ω` by the real line, with
inverse `φ`, the point `y₂` at infinity, and the parameters `p < c < r` of the other three corners
of the rectangle, all four corners lying on both of the closed sets `A` and `B` that cover the
frontier and meet on it only at the corners. -/
private structure SideData (Ω A B : Set ℂ) (f φ : ℂ → ℂ) (y₂ : ℂ) (p c r : ℝ) : Prop where
  hpc : p < c
  hcr : c < r
  hA : IsClosed A
  hB : IsClosed B
  hAB : frontier Ω ⊆ A ∪ B
  hcorners : frontier Ω ∩ (A ∩ B) = {f p, f c, f r, y₂}
  hfc : Continuous fun t : ℝ => f t
  hfF : ∀ t : ℝ, f t ∈ frontier Ω \ {y₂}
  hφc : ContinuousOn φ (closure Ω \ {y₂})
  hφR : MapsTo φ (frontier Ω \ {y₂}) {z | z.im = 0}
  hfφ : ∀ z ∈ closure Ω \ {y₂}, f (φ z) = z
  hφf : ∀ t : ℝ, φ (f t) = t

namespace SideData

variable {Ω A B : Set ℂ} {f φ : ℂ → ℂ} {y₂ : ℂ} {p c r : ℝ}

/-- The corners lie on both `A` and `B`. -/
private theorem mem_inter (h : SideData Ω A B f φ y₂ p c r) {z : ℂ}
    (hz : z ∈ ({f p, f c, f r, y₂} : Set ℂ)) : z ∈ A ∩ B :=
  (h.hcorners.symm ▸ hz : z ∈ frontier Ω ∩ (A ∩ B)).2

/-- A real parameter other than `p`, `c` and `r` is sent outside `A ∩ B`. -/
private theorem notMem_inter (h : SideData Ω A B f φ y₂ p c r) {t : ℝ} (hp : t ≠ p) (hc : t ≠ c)
    (hr : t ≠ r) : f t ∉ A ∩ B := by
  have hinj (s : ℝ) (hs : f t = f s) : t = s := by
    have := (h.hφf t).symm.trans (hs ▸ h.hφf s)
    exact_mod_cast this
  intro hAB
  have hmem : f t ∈ ({f p, f c, f r, y₂} : Set ℂ) := h.hcorners ▸ ⟨(h.hfF t).1, hAB⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h' | h' | h' | h'
  exacts [hp (hinj _ h'), hc (hinj _ h'), hr (hinj _ h'), (h.hfF t).2 h']

/-- A preconnected set of parameters avoiding `p`, `c` and `r` is sent entirely outside `B` or
entirely outside `A`. -/
private theorem side (h : SideData Ω A B f φ y₂ p c r) {I : Set ℝ} (hI : IsPreconnected I)
    (hIp : p ∉ I) (hIc : c ∉ I) (hIr : r ∉ I) : (∀ t ∈ I, f t ∉ B) ∨ ∀ t ∈ I, f t ∉ A := by
  have hnot (t : ℝ) (ht : t ∈ I) : f t ∉ A ∩ B :=
    h.notMem_inter (fun e => hIp (e ▸ ht)) (fun e => hIc (e ▸ ht)) fun e => hIr (e ▸ ht)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (hI.image _ h.hfc.continuousOn) A B h.hA
    h.hB (by rintro _ ⟨t, -, rfl⟩; exact h.hAB (h.hfF t).1)
    (eq_empty_of_forall_notMem (by rintro _ ⟨⟨t, ht, rfl⟩, hAB⟩; exact hnot t ht hAB)) with hs | hs
  · exact .inl fun t ht hB => hnot t ht ⟨hs ⟨t, ht, rfl⟩, hB⟩
  · exact .inr fun t ht hA => hnot t ht ⟨hA, hs ⟨t, ht, rfl⟩⟩

/-- At a corner `f t₀` that is a limit both of points of the frontier outside `A` and of points
outside `B`, the two intervals of parameters on either side of `t₀` are not both sent outside the
same one of `A` and `B`. -/
private theorem corner (h : SideData Ω A B f φ y₂ p c r) {t₀ δ : ℝ}
    (ht₀ : t₀ ∈ ({p, c, r} : Set ℝ)) (hδ : 0 < δ) {I J : Set ℝ} (hI : Ioo (t₀ - δ) t₀ ⊆ I)
    (hJ : Ioo t₀ (t₀ + δ) ⊆ J)
    (halt : f t₀ ∈ closure (frontier Ω \ A) ∩ closure (frontier Ω \ B)) :
    ¬((∀ t ∈ I, f t ∉ B) ∧ ∀ t ∈ J, f t ∉ B) ∧ ¬((∀ t ∈ I, f t ∉ A) ∧ ∀ t ∈ J, f t ∉ A) := by
  have hft₀ : f t₀ ∈ A ∩ B := h.mem_inter (by rcases ht₀ with rfl | rfl | rfl <;> simp)
  have hy₂ : y₂ ∈ A ∩ B := h.mem_inter (by simp)
  -- points of the frontier outside `A` or `B` near `f t₀` have parameters in `I ∪ J`
  have key (S : Set ℂ) (hS : S ⊆ frontier Ω \ (A ∩ B)) (hmem : f t₀ ∈ closure S) :
      ∃ t ∈ I ∪ J, f t ∈ S := by
    have hSy : S ⊆ frontier Ω \ {y₂} := fun z hz =>
      ⟨(hS hz).1, fun e => (hS hz).2 ((mem_singleton_iff.mp e) ▸ hy₂)⟩
    have hSc : S ⊆ closure Ω \ {y₂} := fun z hz => ⟨frontier_subset_closure (hSy hz).1, (hSy hz).2⟩
    obtain ⟨t, htδ, htS⟩ := exists_abs_sub_lt_and_mem
      ((h.hφc (f t₀) ⟨frontier_subset_closure (h.hfF t₀).1, (h.hfF t₀).2⟩).mono hSc)
      (h.hφf t₀) hmem (fun z hz => ⟨h.hφR (hSy hz), h.hfφ z (hSc hz)⟩) hδ
    have hne : t ≠ t₀ := fun e => (hS htS).2 (e ▸ hft₀)
    rcases abs_lt.mp htδ with ⟨h₁, h₂⟩
    rcases hne.lt_or_gt with hlt | hlt
    · exact ⟨t, .inl (hI ⟨by linarith, hlt⟩), htS⟩
    · exact ⟨t, .inr (hJ ⟨hlt, by linarith⟩), htS⟩
  constructor
  · rintro ⟨hIB, hJB⟩
    obtain ⟨t, ht, hfA⟩ := key (frontier Ω \ A) (sdiff_subset_sdiff_right inter_subset_left) halt.1
    exact (h.hAB hfA.1).elim hfA.2 (ht.elim (hIB t) (hJB t))
  · rintro ⟨hIA, hJA⟩
    obtain ⟨t, ht, hfB⟩ := key (frontier Ω \ B) (sdiff_subset_sdiff_right inter_subset_right) halt.2
    exact (h.hAB hfB.1).elim (ht.elim (hIA t) (hJA t)) hfB.2

/-- **The boundary lines for one assignment of sides.** Let `{S, T} = {A, B}`. If the parameter
intervals `t < p` and `c < t < r` are sent outside `T`, and `p < t < c` and `r < t` outside `S`,
then a map `u` whose imaginary part at a frontier point `z` is `1` where
`(t - p) * (t - r) / (t - c)` is negative, for the parameter `t` of `z`, and `0` elsewhere sends
the frontier outside `T` to the line `z.im = 1` and the frontier outside `S` to `z.im = 0`. -/
private theorem mapsTo_of_side (h : SideData Ω A B f φ y₂ p c r) {S T : Set ℂ} {u : ℂ → ℂ}
    (hST : frontier Ω ⊆ S ∪ T) (hSTAB : S ∩ T = A ∩ B)
    (hu : ∀ z ∈ frontier Ω \ {y₂},
      (u z).im = if ((φ z).re - p) * ((φ z).re - r) / ((φ z).re - c) < 0 then 1 else 0)
    (h₀ : ∀ t ∈ Iio p, f t ∉ T) (h₁ : ∀ t ∈ Ioo p c, f t ∉ S) (h₂ : ∀ t ∈ Ioo c r, f t ∉ T)
    (h₃ : ∀ t ∈ Ioi r, f t ∉ S) :
    MapsTo u (frontier Ω \ T) {z | z.im = 1} ∧ MapsTo u (frontier Ω \ S) {z | z.im = 0} := by
  -- a frontier point off `A ∩ B` is `f t` for a parameter `t` other than `p`, `c` and `r`
  have hpar (z : ℂ) (hz : z ∈ frontier Ω) (hzST : z ∉ S ∩ T) : ∃ t : ℝ, f t = z ∧
      (u z).im = (if (t - p) * (t - r) / (t - c) < 0 then 1 else 0) ∧
      (t < p ∨ p < t ∧ t < c ∨ c < t ∧ t < r ∨ r < t) := by
    rw [hSTAB] at hzST
    have hy₂ : z ≠ y₂ := fun e => hzST (e ▸ h.mem_inter (by simp))
    have hre : ((φ z).re : ℂ) = φ z := RCLike.re_eq_self_of_im_eq_zero (h.hφR ⟨hz, hy₂⟩)
    have hft : f (φ z).re = z := by rw [hre, h.hfφ z ⟨frontier_subset_closure hz, hy₂⟩]
    have hne (s : ℝ) (hs : f s ∈ A ∩ B) : (φ z).re ≠ s := fun e => hzST (hft ▸ e ▸ hs)
    refine ⟨(φ z).re, hft, hu z ⟨hz, hy₂⟩, ?_⟩
    rcases (hne p (h.mem_inter (by simp))).lt_or_gt with h1 | h1
    · exact .inl h1
    rcases (hne c (h.mem_inter (by simp))).lt_or_gt with h2 | h2
    · exact .inr (.inl ⟨h1, h2⟩)
    rcases (hne r (h.mem_inter (by simp))).lt_or_gt with h3 | h3
    exacts [.inr (.inr (.inl ⟨h2, h3⟩)), .inr (.inr (.inr h3))]
  have hpc := h.hpc
  have hcr := h.hcr
  constructor
  · rintro z ⟨hz, hzT⟩
    obtain ⟨t, rfl, him, ht⟩ := hpar z hz fun e => hzT e.2
    have hzS : f t ∈ S := (hST hz).resolve_right hzT
    rw [mem_ofPred_eq, him, ite_eq_left]
    rcases ht with ht | ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩ | ht
    · exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        (by linarith)
    · exact (h₁ t ⟨ht₁, ht₂⟩ hzS).elim
    · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (by linarith)
    · exact (h₃ t ht hzS).elim
  · rintro z ⟨hz, hzS⟩
    obtain ⟨t, rfl, him, ht⟩ := hpar z hz fun e => hzS e.1
    have hzT : f t ∈ T := (hST hz).resolve_left hzS
    rw [mem_ofPred_eq, him, ite_eq_right]
    rcases ht with ht | ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩ | ht
    · exact (h₀ t ht hzT).elim
    · exact lt_asymm (div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (by linarith))
    · exact (h₂ t ⟨ht₁, ht₂⟩ hzT).elim
    · exact lt_asymm (div_pos (mul_pos (by linarith) (by linarith)) (by linarith))

/-- **The sides of the rectangle alternate between the two boundary lines.** If the corners `f p`,
`f c` and `f r` are each a limit both of points of the frontier outside `A` and of points outside
`B`, a map `u` as in `mapsTo_of_side` sends the frontier outside `B` to one boundary line of the
strip and the frontier outside `A` to the other. -/
private theorem mapsTo_or (h : SideData Ω A B f φ y₂ p c r) {u : ℂ → ℂ}
    (hu : ∀ z ∈ frontier Ω \ {y₂},
      (u z).im = if ((φ z).re - p) * ((φ z).re - r) / ((φ z).re - c) < 0 then 1 else 0)
    (halt : ∀ t ∈ ({p, c, r} : Set ℝ),
      f t ∈ closure (frontier Ω \ A) ∩ closure (frontier Ω \ B)) :
    (MapsTo u (frontier Ω \ B) {z | z.im = 0} ∧ MapsTo u (frontier Ω \ A) {z | z.im = 1}) ∨
      (MapsTo u (frontier Ω \ B) {z | z.im = 1} ∧ MapsTo u (frontier Ω \ A) {z | z.im = 0}) := by
  have hpc := h.hpc
  have hcr := h.hcr
  -- each of the four parameter intervals is sent outside `B` or outside `A`
  have s₁ := h.side (I := Ioo p c) isPreconnected_Ioo (fun h => lt_irrefl _ h.1)
    (fun h => lt_irrefl _ h.2) fun h => by linarith [h.2]
  have s₂ := h.side (I := Ioo c r) isPreconnected_Ioo (fun h => by linarith [h.1])
    (fun h => lt_irrefl _ h.1) fun h => lt_irrefl _ h.2
  have s₃ := h.side (I := Ioi r) isPreconnected_Ioi (fun h => by linarith [mem_Ioi.mp h])
    (fun h => by linarith [mem_Ioi.mp h]) fun h => lt_irrefl _ (mem_Ioi.mp h)
  -- and neighbouring intervals are sent to different sides
  have kp := h.corner (I := Iio p) (J := Ioo p c) (by simp) (sub_pos.mpr hpc)
    (fun t ht => ht.2) (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (halt p (by simp))
  have kc := h.corner (I := Ioo p c) (J := Ioo c r) (by simp)
    (lt_min (sub_pos.mpr hpc) (sub_pos.mpr hcr))
    (fun t ht => ⟨by linarith [ht.1, min_le_left (c - p) (r - c)], ht.2⟩)
    (fun t ht => ⟨ht.1, by linarith [ht.2, min_le_right (c - p) (r - c)]⟩) (halt c (by simp))
  have kr := h.corner (I := Ioo c r) (J := Ioi r) (by simp) (sub_pos.mpr hcr)
    (fun t ht => ⟨by linarith [ht.1], ht.2⟩) (fun t ht => ht.1) (halt r (by simp))
  rcases h.side (I := Iio p) isPreconnected_Iio (lt_irrefl p) (not_lt.mpr hpc.le)
    (not_lt.mpr (hpc.trans hcr).le) with h₀ | h₀
  · have h₁ : ∀ t ∈ Ioo p c, f t ∉ A := s₁.resolve_left fun h₁ => kp.1 ⟨h₀, h₁⟩
    have h₂ : ∀ t ∈ Ioo c r, f t ∉ B := s₂.resolve_right fun h₂ => kc.2 ⟨h₁, h₂⟩
    have h₃ : ∀ t ∈ Ioi r, f t ∉ A := s₃.resolve_left fun h₃ => kr.1 ⟨h₂, h₃⟩
    exact .inr (h.mapsTo_of_side h.hAB rfl hu h₀ h₁ h₂ h₃)
  · have h₁ : ∀ t ∈ Ioo p c, f t ∉ B := s₁.resolve_right fun h₁ => kp.2 ⟨h₀, h₁⟩
    have h₂ : ∀ t ∈ Ioo c r, f t ∉ A := s₂.resolve_left fun h₂ => kc.1 ⟨h₁, h₂⟩
    have h₃ : ∀ t ∈ Ioi r, f t ∉ B := s₃.resolve_right fun h₃ => kr.2 ⟨h₂, h₃⟩
    exact .inl (h.mapsTo_of_side (union_comm A B ▸ h.hAB) (inter_comm B A) hu h₀ h₁ h₂ h₃).symm

end SideData

/-- **The sides of a Jordan rectangle, read through a Carathéodory map.** Let `f` be continuous on
the closed upper half-plane, mapping the real line bijectively onto `frontier Ω \ {y₂}`, with an
inverse `φ` continuous on `closure Ω \ {y₂}`, and let `a₁`, `c` and `a₂` be real prevertices of
the corners `x₁`, `y₁` and `x₂`, with `c` between `a₁` and `a₂`. If the sides of the rectangle are
labelled by closed sets `A` and `B` as in
`TauCeti.exists_mapsTo_frontier_diff_setOf_im_eq_of_isJordanCurve_frontier`, the map
`log ((φ z - a₁) * (φ z - a₂) / (φ z - c)) / π` sends the frontier outside `B` to one boundary line
of the strip and the frontier outside `A` to the other. -/
private theorem mapsTo_or_of_caratheodory {Ω A B : Set ℂ} {f : ℂ → ℂ} {x₁ y₁ x₂ y₂ : ℂ}
    {a₁ a₂ c : ℝ} (hfc : ContinuousOn f {z | 0 ≤ z.im})
    (hfR : BijOn f {z | z.im = 0} (frontier Ω \ {y₂}))
    (hφc : ContinuousOn (invFunOn f {z | 0 ≤ z.im}) (closure Ω \ {y₂}))
    (hφR : MapsTo (invFunOn f {z | 0 ≤ z.im}) (frontier Ω \ {y₂}) {z | z.im = 0})
    (hfφ : ∀ z ∈ closure Ω \ {y₂}, f (invFunOn f {z | 0 ≤ z.im} z) = z)
    (hφf : ∀ w ∈ {z : ℂ | 0 ≤ z.im}, invFunOn f {z | 0 ≤ z.im} (f w) = w) (hfa₁ : f a₁ = x₁)
    (hfa₂ : f a₂ = x₂) (hfc₁ : f c = y₁) (hq : 0 < (c - a₁) * (a₂ - c)) (hA : IsClosed A)
    (hB : IsClosed B) (hAB : frontier Ω ⊆ A ∪ B)
    (hcorners : frontier Ω ∩ (A ∩ B) = {x₁, y₁, x₂, y₂})
    (halt : ∀ q ∈ ({x₁, y₁, x₂} : Set ℂ), q ∈ closure (frontier Ω \ A) ∩ closure (frontier Ω \ B)) :
    letI u := (fun w : ℂ => log ((w - a₁) * (w - a₂) / (w - c)) / π) ∘ invFunOn f {z | 0 ≤ z.im}
    (MapsTo u (frontier Ω \ B) {z | z.im = 0} ∧ MapsTo u (frontier Ω \ A) {z | z.im = 1}) ∨
      (MapsTo u (frontier Ω \ B) {z | z.im = 1} ∧ MapsTo u (frontier Ω \ A) {z | z.im = 0}) := by
  set φ := invFunOn f {z : ℂ | 0 ≤ z.im}
  have hfR' (t : ℝ) : f t ∈ frontier Ω \ {y₂} :=
    hfR.mapsTo (show (t : ℂ) ∈ {z : ℂ | z.im = 0} by simp)
  have hfc' : Continuous fun t : ℝ => f t :=
    hfc.comp_continuous continuous_ofReal fun _ => by simp
  -- the imaginary part of `u` at a frontier point, in terms of the parameter `(φ z).re`
  have hu (p r : ℝ) (hpr : ∀ t : ℝ, (t - a₁) * (t - a₂) = (t - p) * (t - r)) (z : ℂ)
      (hz : z ∈ frontier Ω \ {y₂}) :
      (((fun w : ℂ => log ((w - a₁) * (w - a₂) / (w - c)) / π) ∘ φ) z).im =
        if ((φ z).re - p) * ((φ z).re - r) / ((φ z).re - c) < 0 then 1 else 0 := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, φ z = t := ⟨_, (RCLike.re_eq_self_of_im_eq_zero (hφR hz)).symm⟩
    simp only [comp_apply, ht, ofReal_re]
    rw [im_log_sub_mul_sub_div_sub_div_pi_ofReal, hpr]
  have halt' (p r : ℝ) (hpr : ({f p, f c, f r} : Set ℂ) = {x₁, y₁, x₂}) :
      ∀ t ∈ ({p, c, r} : Set ℝ), f t ∈ closure (frontier Ω \ A) ∩ closure (frontier Ω \ B) := by
    rintro t (rfl | rfl | rfl) <;> exact halt _ (hpr ▸ by simp)
  rcases mul_pos_iff.mp hq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hD : SideData Ω A B f φ y₂ a₁ c a₂ := ⟨by linarith, by linarith, hA, hB, hAB,
      by rw [hcorners, hfa₁, hfc₁, hfa₂], hfc', hfR', hφc, hφR, hfφ, fun t => hφf t (by simp)⟩
    exact hD.mapsTo_or (hu a₁ a₂ fun _ => rfl) (halt' a₁ a₂ (by rw [hfa₁, hfc₁, hfa₂]))
  · have hD : SideData Ω A B f φ y₂ a₂ c a₁ := ⟨by linarith, by linarith, hA, hB, hAB,
      by rw [hcorners, hfa₁, hfc₁, hfa₂]; ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto,
      hfc', hfR', hφc, hφR, hfφ, fun t => hφf t (by simp)⟩
    exact hD.mapsTo_or (hu a₂ a₁ fun t => mul_comm _ _) (halt' a₂ a₁ (by
      rw [hfa₁, hfc₁, hfa₂]; ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

/-- The construction behind
`TauCeti.exists_mapsTo_strip_ncard_inter_preimage_of_isJordanCurve_frontier` and
`TauCeti.exists_mapsTo_frontier_diff_setOf_im_eq_of_isJordanCurve_frontier`: the double cover
of the strip, together with the boundary lines of the sides for every labelling of the sides by
two closed sets `A` and `B`. -/
private theorem exists_mapsTo_strip_core {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω))
    {x₁ y₁ x₂ y₂ : ℂ} (hx₁ : x₁ ∈ frontier Ω) (hx₂ : x₂ ∈ frontier Ω)
    (hy₁ : y₁ ∈ frontier Ω \ {x₁, x₂}) (hy₂ : y₂ ∈ frontier Ω \ {x₁, x₂})
    (hsep : y₂ ∉ connectedComponentIn (frontier Ω \ {x₁, x₂}) y₁) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u Ω ∧ ContinuousOn u (closure Ω \ {x₁, y₁, x₂, y₂}) ∧
      MapsTo u Ω {z | z.im ∈ Ioo 0 1} ∧
      MapsTo u (frontier Ω \ {x₁, y₁, x₂, y₂}) {z | z.im = 0 ∨ z.im = 1} ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₁) (comap re atBot) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₂) (comap re atBot) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₁) (comap re atTop) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₂) (comap re atTop) ∧
      (∃ b ∈ Ω, ∀ ζ ∈ {z : ℂ | z.im ∈ Ioo 0 1},
        (Ω ∩ u ⁻¹' {ζ}).ncard = if ζ = u b then 1 else 2) ∧
      (∀ ζ : ℂ, ζ.im = 0 ∨ ζ.im = 1 → ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧
        (closure Ω \ {x₁, y₁, x₂, y₂}) ∩ u ⁻¹' {ζ} = {w₁, w₂} ∧
        x₁ ∈ closure (connectedComponentIn (frontier Ω \ {x₁, y₁, x₂, y₂}) w₁) ∧
        x₂ ∈ closure (connectedComponentIn (frontier Ω \ {x₁, y₁, x₂, y₂}) w₂)) ∧
      ∀ A B : Set ℂ, IsClosed A → IsClosed B → frontier Ω ⊆ A ∪ B →
        frontier Ω ∩ (A ∩ B) = {x₁, y₁, x₂, y₂} →
        (∀ q ∈ ({x₁, y₁, x₂} : Set ℂ), q ∈ closure (frontier Ω \ A) ∩ closure (frontier Ω \ B)) →
        (MapsTo u (frontier Ω \ B) {z | z.im = 0} ∧ MapsTo u (frontier Ω \ A) {z | z.im = 1}) ∨
          (MapsTo u (frontier Ω \ B) {z | z.im = 1} ∧
            MapsTo u (frontier Ω \ A) {z | z.im = 0}) := by
  obtain ⟨f, hfc, hfd, hfH, hfcl, hfR, hfy⟩ :=
    exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_frontier hΩo hΩc hΩb hΩJ hy₂.1
  obtain ⟨a₁, a₂, c, hfa₁, hfa₂, hfc₁, ha₁c, ha₂c, hq⟩ :=
    exists_prevertices_mul_pos hfc hfcl.injOn hfR hfy hx₁ hx₂ hy₁ hy₂ hsep
  -- the inverse `φ` of `f`, and its behaviour at the corners
  obtain ⟨hφc, hφy, hφd, hφH, hφR, hφH₀, hfφ, hφf⟩ :=
    invFunOn_caratheodory hfc hfd hfH hfcl hfR hfy
  set φ := invFunOn f {z : ℂ | 0 ≤ z.im}
  set corners : Set ℂ := {x₁, y₁, x₂, y₂}
  have hsub : closure Ω \ corners ⊆ closure Ω \ {y₂} :=
    sdiff_subset_sdiff_right (by simp [corners])
  have hφa (z : ℂ) (hz : z ∈ closure Ω \ corners) (a : ℝ) (ha : f a ∈ corners) : φ z ≠ a :=
    fun h => hz.2 (by rw [← hfφ z (hsub hz), h]; exact ha)
  have hmaps : MapsTo φ (closure Ω \ corners) ({z | 0 ≤ z.im} \ {(a₁ : ℂ), (c : ℂ), (a₂ : ℂ)}) :=
    fun z hz => ⟨hφH₀ (hsub hz), by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hφa z hz a₁ (by simp [corners, hfa₁]), hφa z hz c (by simp [corners, hfc₁]),
        hφa z hz a₂ (by simp [corners, hfa₂])⟩⟩
  have hcorner (a : ℝ) (ha : f a ∈ corners) :
      Tendsto φ (𝓝[closure Ω \ corners] (f a)) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun w hw =>
      hφa w hw a ha⟩
    have := ((hφc _ (hfcl.mapsTo (show (a : ℂ) ∈ {z : ℂ | 0 ≤ z.im} by simp))).mono hsub).tendsto
    rwa [hφf a (by simp)] at this
  -- the map `u` is the model double cover composed with `φ`; `f bH` is the branch point
  set bH : ℂ := (c : ℂ) + (√((c - a₁) * (a₂ - c)) : ℝ) * I
  have hbH : bH ∈ upperHalfPlaneSet := by simp [bH, upperHalfPlaneSet, Real.sqrt_pos.mpr hq]
  refine ⟨_ ∘ φ, (differentiableOn_log_sub_mul_sub_div_sub_div_pi hq).comp hφd hφH,
    (continuousOn_log_sub_mul_sub_div_sub_div_pi hq).comp (hφc.mono hsub) hmaps,
    (mapsTo_log_sub_mul_sub_div_sub_div_pi hq).comp hφH, fun z hz => ?_,
    (tendsto_log_sub_mul_sub_div_sub_div_pi_comap_re_atBot (.inl rfl) ha₁c).comp
      (hfa₁ ▸ hcorner a₁ (by simp [corners, hfa₁])),
    (tendsto_log_sub_mul_sub_div_sub_div_pi_comap_re_atBot (.inr rfl) ha₂c).comp
      (hfa₂ ▸ hcorner a₂ (by simp [corners, hfa₂])),
    (tendsto_log_sub_mul_sub_div_sub_div_pi_comap_re_atTop ha₁c ha₂c.symm).comp
      (hfc₁ ▸ hcorner c (by simp [corners, hfc₁])),
    (tendsto_log_sub_mul_sub_div_sub_div_pi_cobounded_comap_re_atTop a₁ c a₂).comp
      (hφy.mono_left (nhdsWithin_mono _ hsub)), ⟨f bH, hfH.mapsTo hbH, fun ζ hζ => ?_⟩,
    fun ζ hζ => exists_inter_preimage_eq_pair_of_caratheodory hfc hfR hφH₀ hfφ hφf hfa₁ hfa₂
      hfc₁ hq hζ,
    fun A B hA hB hAB hAB' halt => mapsTo_or_of_caratheodory hfc hfR hφc hφR hfφ hφf hfa₁ hfa₂
      hfc₁ hq hA hB hAB hAB' halt⟩
  · exact mapsTo_log_sub_mul_sub_div_sub_div_pi_boundary a₁ c a₂
      (hφR ⟨hz.1, fun h => hz.2 (by simp [corners, h])⟩)
  · rw [ncard_inter_preimage_comp hfH hφH (fun z hz => hfφ z ⟨subset_closure hz, fun h =>
      hΩo.inter_frontier_eq.subset ⟨hz, h ▸ hy₂.1⟩⟩)
      (fun w hw => hφf w (upperHalfPlaneSet_subset_im_nonneg hw)),
      ncard_inter_preimage_log_sub_mul_sub_div_sub_div_pi hq hζ, comp_apply,
      hφf bH (upperHalfPlaneSet_subset_im_nonneg hbH)]

/-- **A Jordan rectangle is a branched double cover of the strip.** Let `Ω` be a bounded, connected
open subset of `ℂ` whose frontier is a Jordan curve, and let `x₁`, `y₁`, `x₂` and `y₂` be points
of that frontier, with `y₁` and `y₂` different from `x₁` and `x₂` and separated from each other by
them on the frontier (so that the four points are distinct). Then there is a map `u`,
holomorphic on `Ω` and continuous on `closure Ω` away from the four corners, which maps `Ω` into
the open strip `0 < z.im < 1` and the frontier away from the corners into the two boundary lines,
whose real part tends to `-∞` at `x₁` and `x₂` and to `+∞` at `y₁` and `y₂` within the closure,
and which is a double cover with one branch point: for some `b ∈ Ω`, every point of the strip
other than `u b` has exactly two preimages in `Ω`, and `u b` has exactly one. Every point of a
boundary line of the strip has exactly two preimages `w₁ ≠ w₂` in the closure of `Ω` away from the
corners, `x₁` lying in the closure of the side of the frontier through `w₁` (its component away
from the corners) and `x₂` in the closure of the side through `w₂`. -/
theorem exists_mapsTo_strip_ncard_inter_preimage_of_isJordanCurve_frontier {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω))
    {x₁ y₁ x₂ y₂ : ℂ} (hx₁ : x₁ ∈ frontier Ω) (hx₂ : x₂ ∈ frontier Ω)
    (hy₁ : y₁ ∈ frontier Ω \ {x₁, x₂}) (hy₂ : y₂ ∈ frontier Ω \ {x₁, x₂})
    (hsep : y₂ ∉ connectedComponentIn (frontier Ω \ {x₁, x₂}) y₁) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u Ω ∧ ContinuousOn u (closure Ω \ {x₁, y₁, x₂, y₂}) ∧
      MapsTo u Ω {z | z.im ∈ Ioo 0 1} ∧
      MapsTo u (frontier Ω \ {x₁, y₁, x₂, y₂}) {z | z.im = 0 ∨ z.im = 1} ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₁) (comap re atBot) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₂) (comap re atBot) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₁) (comap re atTop) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₂) (comap re atTop) ∧
      (∃ b ∈ Ω, ∀ ζ ∈ {z : ℂ | z.im ∈ Ioo 0 1},
        (Ω ∩ u ⁻¹' {ζ}).ncard = if ζ = u b then 1 else 2) ∧
      ∀ ζ : ℂ, ζ.im = 0 ∨ ζ.im = 1 → ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧
        (closure Ω \ {x₁, y₁, x₂, y₂}) ∩ u ⁻¹' {ζ} = {w₁, w₂} ∧
        x₁ ∈ closure (connectedComponentIn (frontier Ω \ {x₁, y₁, x₂, y₂}) w₁) ∧
        x₂ ∈ closure (connectedComponentIn (frontier Ω \ {x₁, y₁, x₂, y₂}) w₂) := by
  obtain ⟨u, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, -⟩ :=
    exists_mapsTo_strip_core hΩo hΩc hΩb hΩJ hx₁ hx₂ hy₁ hy₂ hsep
  exact ⟨u, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩

/-- **A Jordan rectangle is a branched double cover of the strip with its sides on alternate
lines.** Let `Ω` be a bounded, connected open subset of `ℂ` whose frontier is a Jordan curve, with
four corners `x₁`, `y₁`, `x₂`, `y₂` on it, `y₁` and `y₂` different from `x₁` and `x₂` and separated
from each other by them on the frontier. Let `A` and `B` be closed sets covering the frontier and
meeting on it exactly at the four corners, such as the `α`- and `β`-curves along the sides of a
rectangle of a Heegaard diagram, and suppose that each of the corners `x₁`, `y₁` and `x₂` is a
limit both of points of the frontier outside `A` and of points outside `B`: at each of these
corners a side on `A` meets a side on `B`, which then also holds at `y₂`. Then the double cover
`u` of `TauCeti.exists_mapsTo_strip_ncard_inter_preimage_of_isJordanCurve_frontier`, with its
fibres over the boundary lines, can be chosen to send the two sides on `A`, the frontier outside
`B`, to one boundary line of the strip and the two sides on `B`, the frontier outside `A`, to the
other. Which of the two lines carries the sides
on `A` is decided by `Ω`, `A`, `B` and the corners
(`TauCeti.exists_eqOn_add_of_mapsTo_frontier_diff`). -/
theorem exists_mapsTo_frontier_diff_setOf_im_eq_of_isJordanCurve_frontier {Ω A B : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω))
    {x₁ y₁ x₂ y₂ : ℂ} (hy₁ : y₁ ∉ ({x₁, x₂} : Set ℂ)) (hy₂ : y₂ ∉ ({x₁, x₂} : Set ℂ))
    (hsep : y₂ ∉ connectedComponentIn (frontier Ω \ {x₁, x₂}) y₁) (hA : IsClosed A)
    (hB : IsClosed B) (hAB : frontier Ω ⊆ A ∪ B)
    (hcorners : frontier Ω ∩ (A ∩ B) = {x₁, y₁, x₂, y₂})
    (halt : ∀ q ∈ ({x₁, y₁, x₂} : Set ℂ), q ∈ closure (frontier Ω \ A) ∩ closure (frontier Ω \ B)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u Ω ∧ ContinuousOn u (closure Ω \ {x₁, y₁, x₂, y₂}) ∧
      MapsTo u Ω {z | z.im ∈ Ioo 0 1} ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₁) (comap re atBot) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₂) (comap re atBot) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₁) (comap re atTop) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₂) (comap re atTop) ∧
      (∃ b ∈ Ω, ∀ ζ ∈ {z : ℂ | z.im ∈ Ioo 0 1},
        (Ω ∩ u ⁻¹' {ζ}).ncard = if ζ = u b then 1 else 2) ∧
      (∀ ζ : ℂ, ζ.im = 0 ∨ ζ.im = 1 → ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧
        (closure Ω \ {x₁, y₁, x₂, y₂}) ∩ u ⁻¹' {ζ} = {w₁, w₂} ∧
        x₁ ∈ closure (connectedComponentIn (frontier Ω \ {x₁, y₁, x₂, y₂}) w₁) ∧
        x₂ ∈ closure (connectedComponentIn (frontier Ω \ {x₁, y₁, x₂, y₂}) w₂)) ∧
      ((MapsTo u (frontier Ω \ B) {z | z.im = 0} ∧ MapsTo u (frontier Ω \ A) {z | z.im = 1}) ∨
        (MapsTo u (frontier Ω \ B) {z | z.im = 1} ∧
          MapsTo u (frontier Ω \ A) {z | z.im = 0})) := by
  have hmem (q : ℂ) (hq : q ∈ ({x₁, y₁, x₂, y₂} : Set ℂ)) : q ∈ frontier Ω :=
    (hcorners.symm ▸ hq : q ∈ frontier Ω ∩ (A ∩ B)).1
  obtain ⟨u, h₁, h₂, h₃, -, h₅, h₆, h₇, h₈, h₉, h₁₀, h⟩ := exists_mapsTo_strip_core hΩo hΩc hΩb
    hΩJ (hmem x₁ (by simp)) (hmem x₂ (by simp)) ⟨hmem y₁ (by simp), hy₁⟩ ⟨hmem y₂ (by simp), hy₂⟩
    hsep
  exact ⟨u, h₁, h₂, h₃, h₅, h₆, h₇, h₈, h₉, h₁₀, h A B hA hB hAB hcorners halt⟩

end TauCeti
