/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.HolomorphicCover
public import TauCeti.Analysis.Complex.Conformal.Koebe
public import TauCeti.Analysis.Complex.Conformal.PointedCover.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.UnitDisc.Basic
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Covering.Homeomorph

/-!
# Existence of pointed covers of plane domains

Every bounded plane domain `Ω` has a pointed holomorphic universal cover by the unit disc at each
of its points. More generally, existence of a pointed cover passes from a plane set to all its
connected open subsets, and to every plane domain that has a holomorphic cover by a bounded set.

The construction is Koebe's, in the form given by Fisher, Hubbard and Wittner. It takes place inside
the plane and uses neither the Riemann mapping theorem nor the abstract universal covering space.

## The argument

Fix a bounded open set `Ω` and `a ∈ Ω`, and consider the holomorphic covers `p : U → Ω` with `U` a
subset of the unit disc containing the origin and `p 0 = a`. The restriction of an affine map to the
preimage of `Ω` is one of them.

* If `U` misses a point `-b ^ 2` of the disc, then `p` can be composed with the Koebe map
  `TauCeti.koebeMap b`, which is a covering of the punctured disc `ball 0 1 \ {-b ^ 2}`. The result
  is again such a cover, and its derivative at the origin is smaller by the factor
  `2 * ‖b‖ / (1 + ‖b‖ ^ 2) < 1`.
* The numbers `‖deriv p 0‖` are bounded below by the radius of any disc about `a` contained in `Ω`,
  by the Schwarz lemma for a section of `p`. A cover for which `‖deriv p 0‖` is close to the infimum
  therefore has a source containing a prescribed disc `ball 0 r` with `r < 1`.
* Letting `r → 1`, Montel's theorem gives a limit on the whole unit disc. It is nonconstant by the
  same lower bound, so it is a holomorphic cover of `Ω`
  (`TauCeti.IsHolomorphicCoverOn.of_tendstoLocallyUniformlyOn`).

## Main declarations

* `TauCeti.exists_isHolomorphicCoverOn_ball`: a bounded open set, connected or not, has a
  holomorphic cover by the unit disc with any prescribed value at the origin.
* `TauCeti.PointedCover.isHolomorphicCoverOn` and `TauCeti.PointedCover.ofIsHolomorphicCoverOn`:
  pointed covers of a domain are the same as holomorphic covers of it by the unit disc.
* `TauCeti.PointedCover.nonempty_of_isHolomorphicCoverOn`: a domain with a holomorphic cover by a
  bounded set has a pointed cover.
* `TauCeti.PointedCover.nonempty_of_subset`: a subdomain of a set with a pointed cover has a pointed
  cover.
* `TauCeti.PointedCover.nonempty_of_isBounded`: a bounded domain has a pointed cover.

## References

* Y. Fisher, J. H. Hubbard, B. S. Wittner, *A proof of the uniformization theorem for arbitrary
  plane domains*, Proc. Amer. Math. Soc. 104 (1988), 413–418.
-/

public section

namespace TauCeti

open _root_.Complex Metric Set Filter Bornology
open scoped Topology

variable {Ω : Set ℂ} {a : ℂ}

namespace PointedCover

/-- A pointed cover is a holomorphic cover of `Ω` by the unit disc. -/
theorem isHolomorphicCoverOn (F : PointedCover Ω a) :
    IsHolomorphicCoverOn F.toFun (ball 0 1) Ω where
  differentiableOn := F.differentiableOn
  mapsTo := F.mapsTo
  exists_lift c r f hf hfΩ w z hw hz hzw := by
    obtain ⟨l, hl, hlm, hlw, he⟩ := F.exists_differentiableOn_lift isOpen_ball
      ((convex_ball c r).isSimplyConnected ⟨w, hw⟩) hf hfΩ hw hz hzw
    exact ⟨l, hl, hlm, he, hlw⟩

open scoped Classical in
/-- A holomorphic cover `p` of a preconnected open set `Ω` by the unit disc with `p 0 = a` is a
pointed cover of `Ω` at `a`, once its values off the unit disc are replaced by `a`. -/
noncomputable def ofIsHolomorphicCoverOn {p : ℂ → ℂ} (hp : IsHolomorphicCoverOn p (ball 0 1) Ω)
    (hpa : p 0 = a) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) : PointedCover Ω a :=
  have he : EqOn ((ball 0 1).piecewise p fun _ => a) p (ball 0 1) := piecewise_eqOn _ _ _
  { toFun := (ball 0 1).piecewise p fun _ => a
    differentiableOn := hp.differentiableOn.congr he
    mapsTo := hp.mapsTo.congr he.symm
    map_zero := (he (mem_ball_self one_pos)).trans hpa
    isCoveringMap := by
      convert (hp.isCoveringMap hΩ).comp_homeomorph UnitDisc.homeomorphBall using 1
      funext z
      refine Subtype.ext ((he (mem_ball_zero_iff.2 z.norm_lt_one)).trans ?_)
      simp
    surjOn := (hp.surjOn hΩ hΩc ⟨0, mem_ball_self one_pos⟩).congr he.symm
    toFun_of_notMem _ hz := piecewise_eq_of_notMem _ _ _ hz }

/-- On the unit disc, `PointedCover.ofIsHolomorphicCoverOn` is the given holomorphic cover. -/
@[simp]
theorem ofIsHolomorphicCoverOn_toFun {p : ℂ → ℂ} (hp : IsHolomorphicCoverOn p (ball 0 1) Ω)
    (hpa : p 0 = a) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (ofIsHolomorphicCoverOn hp hpa hΩ hΩc).toFun z = p z := by
  classical
  simp only [ofIsHolomorphicCoverOn]
  exact piecewise_eq_of_mem _ _ _ hz

end PointedCover

/-- The Koebe map is a holomorphic cover of the unit disc minus its branch value. -/
theorem isHolomorphicCoverOn_koebeMap {b : ℂ} (hb : ‖b‖ < 1) :
    IsHolomorphicCoverOn (koebeMap b) (ball 0 1 ∩ koebeMap b ⁻¹' {-b ^ 2}ᶜ)
      (ball 0 1 \ {-b ^ 2}) where
  differentiableOn := (differentiableOn_koebeMap hb).mono inter_subset_left
  mapsTo _ hz := ⟨mapsTo_koebeMap hb hz.1, hz.2⟩
  exists_lift c r f hf hfm w z hw hz hzw := by
    obtain ⟨g, hg, hgm, he, hgw⟩ := exists_lift_koebeMap
      (((convex_ball c r).isSimplyConnected ⟨w, hw⟩).hasHolomorphicSquareRoots isOpen_ball) hb hf
      (fun x hx => (hfm hx).1) (fun x hx => (hfm hx).2) hw hz.1 hzw
    refine ⟨g, hg, fun x hx => ⟨hgm hx, ?_⟩, he, hgw⟩
    rw [mem_preimage, show koebeMap b (g x) = f x from he hx]
    exact (hfm hx).2

/-- A *stage* of the construction: a holomorphic cover of `Ω` by a subset of the unit disc
containing the origin, which is sent to `a`. -/
private structure IsStage (p : ℂ → ℂ) (U Ω : Set ℂ) (a : ℂ) : Prop where
  cover : IsHolomorphicCoverOn p U Ω
  subset_ball : U ⊆ ball 0 1
  zero_mem : (0 : ℂ) ∈ U
  map_zero : p 0 = a

/-- **The square-root step.** If the source of a stage misses the point `-b ^ 2` of the unit disc,
then composing with the Koebe map gives a stage whose derivative at the origin is smaller by the
factor `2 * ‖b‖ / (1 + ‖b‖ ^ 2)`. -/
private theorem IsStage.exists_norm_deriv_eq {p : ℂ → ℂ} {U : Set ℂ} (h : IsStage p U Ω a)
    (hΩ : IsOpen Ω) {b : ℂ} (hb : ‖b‖ < 1) (hbU : -b ^ 2 ∉ U) :
    ∃ q V, IsStage q V Ω a ∧ ‖deriv q 0‖ = ‖deriv p 0‖ * (2 * ‖b‖ / (1 + ‖b‖ ^ 2)) := by
  have h₀ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hUb : U ⊆ ball 0 1 \ {-b ^ 2} := fun x hx =>
    ⟨h.subset_ball hx, fun hxb => hbU (mem_of_eq_of_mem (Eq.symm hxb) hx)⟩
  have hV : ball 0 1 ∩ koebeMap b ⁻¹' {-b ^ 2}ᶜ ∩ koebeMap b ⁻¹' U =
      ball 0 1 ∩ koebeMap b ⁻¹' U := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, (hUb hx.2).2⟩, hx.2⟩⟩
  have hc := (isHolomorphicCoverOn_koebeMap hb).restrict hUb
  rw [hV] at hc
  refine ⟨p ∘ koebeMap b, ball 0 1 ∩ koebeMap b ⁻¹' U, ⟨h.cover.comp hc,
    inter_subset_left, ⟨h₀, by simpa using h.zero_mem⟩, by simpa using h.map_zero⟩, ?_⟩
  have hp : HasDerivAt p (deriv p 0) (koebeMap b 0) := by
    rw [koebeMap_zero]
    exact (h.cover.differentiableOn.differentiableAt 
      ((h.cover.isOpen_source hΩ).mem_nhds h.zero_mem)).hasDerivAt
  rw [(hp.comp 0 (hasDerivAt_koebeMap_zero hb.ne).differentiableAt.hasDerivAt).deriv, norm_mul,
    norm_deriv_koebeMap_zero hb.ne]

/-- The derivative of a stage at the origin is at least the radius of any disc about `a` contained
in `Ω`. -/
private theorem IsStage.le_norm_deriv {p : ℂ → ℂ} {U : Set ℂ} (h : IsStage p U Ω a) {δ : ℝ}
    (hδΩ : ball a δ ⊆ Ω) : δ ≤ ‖deriv p 0‖ := by
  simpa using h.cover.div_le_norm_deriv h.zero_mem
    (h.subset_ball.trans ball_subset_closedBall) (by rwa [h.map_zero])

/-- **Exhaustion.** If there is a stage at all, then there are stages whose sources contain any
prescribed disc `ball 0 r` with `r < 1`: a stage whose derivative at the origin is close enough to
the infimum over all stages cannot be improved by a point of `ball 0 r`. -/
private theorem IsStage.exists_ball_subset {p₀ : ℂ → ℂ} {U₀ : Set ℂ} (h₀ : IsStage p₀ U₀ Ω a)
    (hΩ : IsOpen Ω) {r : ℝ} (hr₀ : 0 < r) (hr : r < 1) :
    ∃ p U, IsStage p U Ω a ∧ ball 0 r ⊆ U := by
  let S : Set ℝ := {d | ∃ p U, IsStage p U Ω a ∧ ‖deriv p 0‖ = d}
  have hSne : S.Nonempty := ⟨_, p₀, U₀, h₀, rfl⟩
  have hSb : BddBelow S := ⟨0, by rintro _ ⟨p, -, -, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.mp hΩ a (h₀.map_zero ▸ h₀.cover.mapsTo h₀.zero_mem)
  have hm : 0 < sInf S := hδ.trans_le <| le_csInf hSne <| by
    rintro _ ⟨p, U, h, rfl⟩
    exact h.le_norm_deriv hδΩ
  -- `k` bounds the contraction factor of the Koebe maps whose branch value lies in `ball 0 r`.
  set k : ℝ := 2 * √r / (1 + r) with hk
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr₀.le
  have hsr : √r < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hr)
  have hk₀ : 0 < k := by positivity
  have hk₁ : k < 1 := by
    rw [hk, div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hsr)]
  obtain ⟨_, ⟨p, U, h, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSne
    ((lt_div_iff₀ hk₀).mpr (mul_lt_of_lt_one_right hm hk₁))
  refine ⟨p, U, h, fun c hc => by_contra fun hcU => ?_⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-c) two_pos
  obtain rfl : c = -b ^ 2 := by rw [hb, neg_neg]
  have hbr : ‖b‖ < √r := by
    rw [Real.lt_sqrt (norm_nonneg b), ← norm_pow, ← norm_neg]
    exact mem_ball_zero_iff.mp hc
  obtain ⟨q, V, hq, hqd⟩ := h.exists_norm_deriv_eq hΩ (hbr.trans hsr) hcU
  have hle : 2 * ‖b‖ / (1 + ‖b‖ ^ 2) ≤ k := by
    rw [hk, show 1 + r = 1 + √r ^ 2 by rw [hsq], div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ‖b‖ * √r ≤ 1 := by nlinarith [norm_nonneg b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbr.le) (sub_nonneg.mpr h1)]
  refine (csInf_le hSb ⟨q, V, hq, rfl⟩).not_gt ?_
  rw [hqd]
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_lt ((lt_div_iff₀ hk₀).mp hlt)

/-- Rescaling the source of a stage containing `ball 0 r` gives a holomorphic cover whose source
contains the unit disc. -/
private theorem IsStage.comp_mul {p : ℂ → ℂ} {U : Set ℂ} (h : IsStage p U Ω a) {r : ℝ}
    (hr₀ : 0 < r) (hrU : ball 0 r ⊆ U) :
    ∃ V, IsHolomorphicCoverOn (fun z => p (r * z)) V Ω ∧ ball 0 1 ⊆ V ∧
      V ⊆ closedBall 0 r⁻¹ := by
  have hr : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr₀.ne'
  have hscale : IsHolomorphicCoverOn (fun z : ℂ => r * z) ((fun z : ℂ => r * z) ⁻¹' U) U :=
    .of_leftInvOn (g := fun z => (r : ℂ)⁻¹ * z) (by fun_prop) (mapsTo_preimage _ _) (by fun_prop)
      (fun z hz => by simpa [hr] using hz) (fun z _ => by simp [hr]) (fun z _ => by simp [hr])
  refine ⟨_, h.cover.comp hscale, fun z hz => hrU ?_, fun z hz => ?_⟩
  · rw [mem_ball_zero_iff] at hz ⊢
    simpa [abs_of_pos hr₀] using mul_lt_of_lt_one_right hr₀ hz
  · have hz' := mem_ball_zero_iff.mp (h.subset_ball hz)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr₀.le] at hz'
    rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀' hr₀]
    exact hz'.le

/-- If there is a stage over a bounded open set, then there is one whose source is the whole unit
disc. -/
private theorem IsStage.exists_isHolomorphicCoverOn_ball {p₀ : ℂ → ℂ} {U₀ : Set ℂ}
    (h₀ : IsStage p₀ U₀ Ω a) (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) :
    ∃ p : ℂ → ℂ, IsHolomorphicCoverOn p (ball 0 1) Ω ∧ p 0 = a := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.mp hΩ a (h₀.map_zero ▸ h₀.cover.mapsTo h₀.zero_mem)
  obtain ⟨r, -, hr, hrlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  -- Rescaled stages `q n`, with sources `V n` containing the unit disc and shrinking to it.
  choose p U hp hrU using fun n => h₀.exists_ball_subset hΩ (hr n).1 (hr n).2
  choose V hV hVb hVr using fun n => (hp n).comp_mul (hr n).1 (hrU n)
  have hqd := fun n => (hV n).differentiableOn.mono (hVb n)
  have hrinv : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 1) := by
    simpa using hrlim.inv₀ one_ne_zero
  obtain ⟨C, hC⟩ := hΩb.exists_norm_le
  obtain ⟨φ, F, hφ, -, hF⟩ := montel isOpen_ball hqd (isLocallyBoundedOn_of_forall_norm_le
    fun n z hz => hC _ ((hV n).mapsTo (hVb n hz)))
  have hq0 : ∀ n, p n (r n * 0) = a := fun n => by rw [mul_zero, (hp n).map_zero]
  -- The derivatives at the origin stay away from zero, so the limit is not constant.
  have hFδ : δ ≤ ‖deriv F 0‖ := by
    have hderiv := (_root_.TendstoLocallyUniformlyOn.deriv hF (.of_forall fun n => hqd (φ n))
      isOpen_ball).tendsto_at h0
    refine le_of_tendsto_of_tendsto' (by simpa using hrlim.const_mul δ |>.comp hφ.tendsto_atTop)
      hderiv.norm fun n => ?_
    simpa using (hV (φ n)).div_le_norm_deriv (hVb _ h0) (hVr _) (by rwa [hq0])
  refine ⟨F, .of_tendstoLocallyUniformlyOn (fun n => hV (φ n)) (fun n => hVb _) (fun n => hVr _)
    (hrinv.comp hφ.tendsto_atTop) hF ?_, tendsto_nhds_unique (hF.tendsto_at h0) ?_⟩
  · rintro ⟨v, hv⟩
    have hev : F =ᶠ[𝓝 0] fun _ => v := eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) hv
    rw [hev.deriv_eq, deriv_const, norm_zero] at hFδ
    exact hFδ.not_gt hδ
  · simp only [hq0]
    exact tendsto_const_nhds

/-- **Universal covers of bounded plane sets.** Every point `a` of a bounded open plane set `Ω` is
the image of the origin under a holomorphic cover of `Ω` by the unit disc. -/
theorem exists_isHolomorphicCoverOn_ball (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) (ha : a ∈ Ω) :
    ∃ p : ℂ → ℂ, IsHolomorphicCoverOn p (ball 0 1) Ω ∧ p 0 = a := by
  obtain ⟨M, hM, hΩM⟩ := hΩb.subset_ball_lt 0 a
  -- Start from the affine map of the unit disc onto a disc about `a` containing `Ω`.
  let F := PointedCover.ofBall a hM
  exact IsStage.exists_isHolomorphicCoverOn_ball
    ⟨F.isHolomorphicCoverOn.restrict hΩM, inter_subset_left, ⟨mem_ball_self one_pos,
      by simpa using ha⟩, F.map_zero⟩ hΩ hΩb

namespace PointedCover

/-- **Existence of pointed covers from a bounded cover.** If a connected open set `Ω` has a
holomorphic cover `q` by a bounded set `V`, then `Ω` has a pointed cover at every point `q z`
with `z ∈ V`. -/
theorem nonempty_of_isHolomorphicCoverOn {q : ℂ → ℂ} {V : Set ℂ} (hq : IsHolomorphicCoverOn q V Ω)
    (hVb : IsBounded V) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) {z : ℂ}
    (hz : z ∈ V) : Nonempty (PointedCover Ω (q z)) := by
  obtain ⟨p, hp, rfl⟩ := exists_isHolomorphicCoverOn_ball (hq.isOpen_source hΩ) hVb hz
  exact ⟨ofIsHolomorphicCoverOn (hq.comp hp) rfl hΩ hΩc⟩

/-- **Existence of pointed covers of subdomains.** If a plane set has a pointed cover, then so does
every connected open subset of it, at every base point. -/
theorem nonempty_of_subset {Ω₀ : Set ℂ} {a₀ : ℂ} (F : PointedCover Ω₀ a₀) (hΩ₀ : Ω ⊆ Ω₀)
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (ha : a ∈ Ω) : Nonempty (PointedCover Ω a) := by
  obtain ⟨z, hz, rfl⟩ := F.surjOn (hΩ₀ ha)
  exact nonempty_of_isHolomorphicCoverOn (F.isHolomorphicCoverOn.restrict hΩ₀)
    (isBounded_ball.subset inter_subset_left) hΩ hΩc ⟨hz, ha⟩

/-- **Uniformization of bounded plane domains.** A bounded connected open plane set has a pointed
cover at each of its points. -/
theorem nonempty_of_isBounded (hΩb : IsBounded Ω) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (ha : a ∈ Ω) : Nonempty (PointedCover Ω a) := by
  obtain ⟨M, hM, hΩM⟩ := hΩb.subset_ball_lt 0 a
  exact (ofBall a hM).nonempty_of_subset hΩM hΩ hΩc ha

end PointedCover

end TauCeti
