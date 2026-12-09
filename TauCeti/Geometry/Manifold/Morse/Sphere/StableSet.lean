/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Sphere.Meridian
import TauCeti.Dynamics.Flow.FixedLevel

/-!
# Stable and unstable sets of the critical points of a function of the height

Let `h` be the height function on the unit sphere `Sⁿ` in the direction of a unit vector `v`
(`TauCeti.sphereHeight`), `φ : ℝ → ℝ` a `C²` function, and `Φ` a flow whose orbits are the
negative gradient trajectories of `φ ∘ h` for a metric invariant under the reflections in the
hyperplanes containing `v`. The critical points of `φ ∘ h` are the two poles and the points of
the latitudes `h = c` at the critical points `c` of `φ`. This file computes the stable and unstable
sets (`Flow.stableSet`, `Flow.unstableSet`) of the poles and of the points of a latitude at a strict
local extremum of `φ`, when `φ'` has a fixed sign between that level and each of the neighbouring
critical levels, from the trajectories across a band of
`TauCeti.Geometry.Manifold.Morse.Sphere.Meridian`.

* **A latitude at a local maximum of `φ`.** Let `c₁ < c < c₂` be consecutive critical levels with
  `φ' > 0` on `(c₁, c)` and `φ' < 0` on `(c, c₂)`. Every trajectory leaves the level `h = c`
  along its meridian, so the unstable set of the point `p` of direction `u` on the level `h = c`
  is the open arc of the meridian of direction `u` between the levels `c₁` and `c₂`, and its
  stable set is `{p}`. At a local minimum of `φ` the roles are exchanged, by reversing time.
* **A pole.** If `φ' > 0` on `(c₁, 1)`, the trajectories leave the north pole `v`: its unstable set
  is the cap `c₁ < h ≤ 1` and its stable set is `{v}`. Symmetrically at the south pole, and with
  the roles exchanged when the sign of `φ'` is reversed.

The descending manifold of a critical point is its unstable set. For the two test functions of
Morse–Bott complexes on the sphere these results give the complete pattern of trajectories.

* **Two caps, `f = h²`.** The unstable sets of the poles are the open hemispheres, whose closures
  are the closed hemispheres, discs bounded by the equator (`TauCeti.hemisphereHomeomorph`). The
  stable set of a point of the equator is the open half great circle from `-v` to `v` through it,
  and nothing flows into the poles or out of the equator.
* **Four critical levels, `f = b h - h³`** with `0 < b < 3` and `a = √(b / 3)`. The critical
  components are the latitude `C₀ : h = -a`, the south pole `S`, the north pole `N` and the latitude
  `C₃ : h = a`. The unstable set of `S` is the cap `h < -a`, the stable set of `N` the cap `h > a`,
  the stable set of a point of `C₀` the open meridian arc through it below the level `a`, and the
  unstable set of a point of `C₃` the open meridian arc through it above the level `-a`. Nothing
  flows into `S` or `C₃` and nothing flows out of `C₀` or `N`: the stable sets of `S` and of the
  points of `C₃`, and the unstable sets of `N` and of the points of `C₀`, are singletons. So no
  critical component both receives and emits trajectories, which is the pattern assumed of the
  pushforwards in the reduction of the Bott complex of this sphere to its finite model
  (`TauCeti.BottChainData.transfer_eq_fourComponentSphere`).

## Main results

* `TauCeti.unstableSet_latitude_eq_image_of_deriv_pos_of_deriv_neg`,
  `TauCeti.stableSet_latitude_eq_singleton_of_deriv_pos_of_deriv_neg`: the unstable and stable sets
  of a point of a latitude at a local maximum of `φ`.
* `TauCeti.stableSet_latitude_eq_image_of_deriv_neg_of_deriv_pos`,
  `TauCeti.unstableSet_latitude_eq_singleton_of_deriv_neg_of_deriv_pos`: the same at a local
  minimum of `φ`.
* `TauCeti.unstableSet_eq_preimage_sphereHeight_Ioc_of_deriv_pos`,
  `TauCeti.stableSet_eq_preimage_sphereHeight_Ioc_of_deriv_neg`,
  `TauCeti.unstableSet_neg_eq_preimage_sphereHeight_Ico_of_deriv_neg`,
  `TauCeti.stableSet_neg_eq_preimage_sphereHeight_Ico_of_deriv_pos` and the corresponding
  singleton statements: the stable and unstable sets of the poles.
* `TauCeti.unstableSet_eq_preimage_sphereHeight_Ioc_zero_one_sq`,
  `TauCeti.closure_unstableSet_eq_setOf_inner_nonneg_sq`,
  `TauCeti.stableSet_latitude_zero_eq_image_sq` and their companions: the pattern for `h²`.
* `TauCeti.unstableSet_neg_eq_preimage_sphereHeight_Ico_mul_sub_pow_three`,
  `TauCeti.stableSet_latitude_neg_sqrt_eq_image_mul_sub_pow_three`,
  `TauCeti.unstableSet_latitude_sqrt_eq_image_mul_sub_pow_three`,
  `TauCeti.stableSet_eq_preimage_sphereHeight_Ioc_mul_sub_pow_three` and their singleton
  companions: the pattern for `b h - h³`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (Morse–Bott trajectory spaces).
-/

public section

open Bundle Filter Function Metric Module Set Submodule Topology TauCeti.Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] [RiemannianBundle (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
    (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y)]
  {v : sphere (0 : E) 1} {φ : ℝ → ℝ} {c c₁ c₂ : ℝ} {Φ : Flow ℝ (sphere (0 : E) 1)}

/-! ### Preliminaries -/

/-- If `φ'` changes sign at `c`, then `φ'(c) = 0`. -/
private theorem deriv_eq_zero_of_deriv_pos_of_deriv_neg (hφ : ContDiff ℝ 2 φ) (hc₁ : c₁ < c)
    (hc₂ : c < c₂) (hpos : ∀ s ∈ Ioo c₁ c, 0 < deriv φ s)
    (hneg : ∀ s ∈ Ioo c c₂, deriv φ s < 0) : deriv φ c = 0 := by
  have hcont := ((hφ.continuous_deriv (by norm_num)).tendsto c)
  refine le_antisymm (le_of_tendsto (hcont.mono_left (nhdsWithin_le_nhds (s := Ioi c))) ?_)
    (ge_of_tendsto (hcont.mono_left (nhdsWithin_le_nhds (s := Iio c))) ?_)
  · filter_upwards [Ioo_mem_nhdsGT hc₂] with s hs using (hneg s hs).le
  · filter_upwards [Ioo_mem_nhdsLT hc₁] with s hs using (hpos s hs).le

/-- An orbit converging, forwards or backwards, to a point above a critical level `h = c₁` starts
above that level: an orbit starting at or below it stays there. -/
private theorem lt_sphereHeight_of_tendsto
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hφ : ContDiff ℝ 2 φ) (hcrit₁ : c₁ = -1 ∨ deriv φ c₁ = 0) {x p : sphere (0 : E) 1}
    {l : Filter ℝ} [l.NeBot] (hx : Tendsto (fun t ↦ Φ t x) l (𝓝 p))
    (hp : c₁ < sphereHeight v p) : c₁ < sphereHeight v x := by
  have hcont := (contMDiff_sphereHeight (n := n) (m := 0) v).continuous
  refine lt_of_not_ge fun hle ↦ (le_of_tendsto' ((hcont.tendsto p).comp hx)
    (Flow.apply_flow_le_of_le hcont (flow_apply_eq_of_sphereHeight_eq hΦ hφ ?_) hle)).not_gt hp
  exact hcrit₁.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)

/-- An orbit converging, forwards or backwards, to a point below a critical level `h = c₂` starts
below that level: an orbit starting at or above it stays there. -/
private theorem sphereHeight_lt_of_tendsto
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hφ : ContDiff ℝ 2 φ) (hcrit₂ : c₂ = 1 ∨ deriv φ c₂ = 0) {x p : sphere (0 : E) 1}
    {l : Filter ℝ} [l.NeBot] (hx : Tendsto (fun t ↦ Φ t x) l (𝓝 p))
    (hp : sphereHeight v p < c₂) : sphereHeight v x < c₂ := by
  have hcont := (contMDiff_sphereHeight (n := n) (m := 0) v).continuous
  refine lt_of_not_ge fun hle ↦ (ge_of_tendsto' ((hcont.tendsto p).comp hx)
    (Flow.le_apply_flow_of_le hcont (flow_apply_eq_of_sphereHeight_eq hΦ hφ ?_) hle)).not_gt hp
  exact hcrit₂.elim .inl fun h ↦ .inr (.inr h)

/-- A point of a band on which `φ' < 0` lies over a direction `u` of the equator, and its orbit
runs from the point of direction `u` on the lower level to the point of direction `u` on the upper
level. -/
private theorem exists_latitude_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₁ : -1 ≤ c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ ≤ 1)
    (hderiv : ∀ s ∈ Ioo c₁ c₂, deriv φ s < 0) (hcrit₁ : c₁ = -1 ∨ deriv φ c₁ = 0)
    (hcrit₂ : c₂ = 1 ∨ deriv φ c₂ = 0) {x : sphere (0 : E) 1}
    (hx : sphereHeight v x ∈ Ioo c₁ c₂) :
    ∃ u, latitude v u (sphereHeight v x) = x ∧
      Tendsto (fun t ↦ Φ t x) atBot (𝓝 (latitude v u c₁)) ∧
      Tendsto (fun t ↦ Φ t x) atTop (𝓝 (latitude v u c₂)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_quotient_orbitRelOn_preimage_sphereHeight_Ioo_of_deriv_neg
    hΦ hsymm hφ hc₁ hc₁₂ hc₂ hderiv hcrit₁ hcrit₂
  exact ⟨_, hΨ ⟨x, hx⟩⟩

/-- A point of a band on which `φ' > 0` lies over a direction `u` of the equator, and its orbit
runs from the point of direction `u` on the upper level to the point of direction `u` on the lower
level. -/
private theorem exists_latitude_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₁ : -1 ≤ c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ ≤ 1)
    (hderiv : ∀ s ∈ Ioo c₁ c₂, 0 < deriv φ s) (hcrit₁ : c₁ = -1 ∨ deriv φ c₁ = 0)
    (hcrit₂ : c₂ = 1 ∨ deriv φ c₂ = 0) {x : sphere (0 : E) 1}
    (hx : sphereHeight v x ∈ Ioo c₁ c₂) :
    ∃ u, latitude v u (sphereHeight v x) = x ∧
      Tendsto (fun t ↦ Φ t x) atBot (𝓝 (latitude v u c₂)) ∧
      Tendsto (fun t ↦ Φ t x) atTop (𝓝 (latitude v u c₁)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_quotient_orbitRelOn_preimage_sphereHeight_Ioo_of_deriv_pos
    hΦ hsymm hφ hc₁ hc₁₂ hc₂ hderiv hcrit₁ hcrit₂
  exact ⟨_, hΨ ⟨x, hx⟩⟩

/-- A critical level of `φ`, or a pole height `d`, is a critical level of `-φ`, or `d`. -/
private theorem eq_or_deriv_neg_eq_zero {d : ℝ} (hcrit : c = d ∨ deriv φ c = 0) :
    c = d ∨ deriv (-φ) c = 0 :=
  hcrit.imp_right fun h ↦ by rw [deriv.neg, h, neg_zero]

/-! ### Latitudes at the extrema of `φ` -/

/-- **The descending manifold of a point of a latitude at a local maximum of `φ`.** Let the metric
be invariant under the reflections in the hyperplanes containing `v`, let `Φ` be a flow whose orbits
are the negative gradient trajectories of `φ ∘ h`, and let `-1 ≤ c₁ < c < c₂ ≤ 1` with `φ' > 0`
on `(c₁, c)` and `φ' < 0` on `(c, c₂)`, where `c₁` and `c₂` are critical points of `φ` or pole
heights. Then the unstable set of the point of direction `u` on the level `h = c` is the open arc
of the meridian of direction `u` between the levels `c₁` and `c₂`. -/
theorem unstableSet_latitude_eq_image_of_deriv_pos_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₁ : -1 ≤ c₁) (hc₁c : c₁ < c) (hcc₂ : c < c₂) (hc₂ : c₂ ≤ 1)
    (hpos : ∀ s ∈ Ioo c₁ c, 0 < deriv φ s) (hneg : ∀ s ∈ Ioo c c₂, deriv φ s < 0)
    (hcrit₁ : c₁ = -1 ∨ deriv φ c₁ = 0) (hcrit₂ : c₂ = 1 ∨ deriv φ c₂ = 0)
    (u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :
    Φ.unstableSet (latitude v u c) = latitude v u '' Ioo c₁ c₂ := by
  have hc : c ∈ Ioo (-1 : ℝ) 1 := ⟨hc₁.trans_lt hc₁c, hcc₂.trans_le hc₂⟩
  have hcrit := deriv_eq_zero_of_deriv_pos_of_deriv_neg hφ hc₁c hcc₂ hpos hneg
  have hfix := flow_apply_eq_of_sphereHeight_eq hΦ hφ (c := c) (.inr (.inr hcrit))
  have hp := sphereHeight_latitude_of_mem v u (Ioo_subset_Icc_self hc)
  ext x
  constructor
  · intro hx
    rw [Flow.mem_unstableSet] at hx
    have h₁ := lt_sphereHeight_of_tendsto hΦ hφ hcrit₁ hx (by rwa [hp])
    have h₂ := sphereHeight_lt_of_tendsto hΦ hφ hcrit₂ hx (by rwa [hp])
    refine ⟨sphereHeight v x, ⟨h₁, h₂⟩, ?_⟩
    rcases lt_trichotomy (sphereHeight v x) c with hlt | heq | hgt
    · -- Below the level `c` the orbit comes up from the meridian point of the level `c`.
      obtain ⟨u', hu', hbot, -⟩ := exists_latitude_of_deriv_pos hΦ hsymm hφ hc₁ hc₁c hc.2.le hpos
        hcrit₁ (.inr hcrit) ⟨h₁, hlt⟩
      obtain ⟨rfl, -⟩ := eq_and_eq_of_latitude_eq v hc (tendsto_nhds_unique hbot hx)
      exact hu'
    · -- On the level `c` the point is fixed, so it is the limit itself.
      have hxp : x = latitude v u c :=
        tendsto_const_nhds_iff.1 (by simpa only [hfix x heq] using hx)
      rw [heq, hxp]
    · -- Above the level `c` the orbit comes down from the meridian point of the level `c`.
      obtain ⟨u', hu', hbot, -⟩ := exists_latitude_of_deriv_neg hΦ hsymm hφ hc.1.le hcc₂ hc₂ hneg
        (.inr hcrit) hcrit₂ ⟨hgt, h₂⟩
      obtain ⟨rfl, -⟩ := eq_and_eq_of_latitude_eq v hc (tendsto_nhds_unique hbot hx)
      exact hu'
  · rintro ⟨t, ht, rfl⟩
    rw [Flow.mem_unstableSet]
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨hc₁.trans_lt ht.1, ht.2.trans_le hc₂⟩
    have hts := sphereHeight_latitude_of_mem v u (Ioo_subset_Icc_self ht')
    rcases lt_trichotomy t c with hlt | rfl | hgt
    · obtain ⟨u', hu', hbot, -⟩ := exists_latitude_of_deriv_pos hΦ hsymm hφ hc₁ hc₁c hc.2.le hpos
        hcrit₁ (.inr hcrit) (x := latitude v u t) (by rw [hts]; exact ⟨ht.1, hlt⟩)
      rw [hts] at hu'
      obtain ⟨rfl, -⟩ := eq_and_eq_of_latitude_eq v ht' hu'
      exact hbot
    · simpa only [hfix _ hp] using tendsto_const_nhds
    · obtain ⟨u', hu', hbot, -⟩ := exists_latitude_of_deriv_neg hΦ hsymm hφ hc.1.le hcc₂ hc₂ hneg
        (.inr hcrit) hcrit₂ (x := latitude v u t) (by rw [hts]; exact ⟨hgt, ht.2⟩)
      rw [hts] at hu'
      obtain ⟨rfl, -⟩ := eq_and_eq_of_latitude_eq v ht' hu'
      exact hbot

/-- **Nothing flows into a latitude at a local maximum of `φ`.** Under the hypotheses of
`TauCeti.unstableSet_latitude_eq_image_of_deriv_pos_of_deriv_neg`, the stable set of the point of
direction `u` on the level `h = c` is that point alone. -/
theorem stableSet_latitude_eq_singleton_of_deriv_pos_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₁ : -1 ≤ c₁) (hc₁c : c₁ < c) (hcc₂ : c < c₂) (hc₂ : c₂ ≤ 1)
    (hpos : ∀ s ∈ Ioo c₁ c, 0 < deriv φ s) (hneg : ∀ s ∈ Ioo c c₂, deriv φ s < 0)
    (hcrit₁ : c₁ = -1 ∨ deriv φ c₁ = 0) (hcrit₂ : c₂ = 1 ∨ deriv φ c₂ = 0)
    (u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :
    Φ.stableSet (latitude v u c) = {latitude v u c} := by
  have hc : c ∈ Ioo (-1 : ℝ) 1 := ⟨hc₁.trans_lt hc₁c, hcc₂.trans_le hc₂⟩
  have hcrit := deriv_eq_zero_of_deriv_pos_of_deriv_neg hφ hc₁c hcc₂ hpos hneg
  have hfix := flow_apply_eq_of_sphereHeight_eq hΦ hφ (c := c) (.inr (.inr hcrit))
  have hp := sphereHeight_latitude_of_mem v u (Ioo_subset_Icc_self hc)
  refine Subset.antisymm (fun x hx ↦ ?_)
    (singleton_subset_iff.2 (Flow.self_mem_stableSet_iff.2 (hfix _ hp)))
  rw [Flow.mem_stableSet] at hx
  have h₁ := lt_sphereHeight_of_tendsto hΦ hφ hcrit₁ hx (by rwa [hp])
  have h₂ := sphereHeight_lt_of_tendsto hΦ hφ hcrit₂ hx (by rwa [hp])
  rcases lt_trichotomy (sphereHeight v x) c with hlt | heq | hgt
  · -- Below the level `c` the orbit converges to the level `c₁`.
    obtain ⟨u', -, -, htop⟩ := exists_latitude_of_deriv_pos hΦ hsymm hφ hc₁ hc₁c hc.2.le hpos
      hcrit₁ (.inr hcrit) ⟨h₁, hlt⟩
    have h := congrArg (sphereHeight v) (tendsto_nhds_unique htop hx)
    rw [sphereHeight_latitude_of_mem v u' ⟨hc₁, by linarith⟩, hp] at h
    exact absurd h hc₁c.ne
  · exact tendsto_const_nhds_iff.1 (by simpa only [hfix x heq] using hx)
  · -- Above the level `c` the orbit converges to the level `c₂`.
    obtain ⟨u', -, -, htop⟩ := exists_latitude_of_deriv_neg hΦ hsymm hφ hc.1.le hcc₂ hc₂ hneg
      (.inr hcrit) hcrit₂ ⟨hgt, h₂⟩
    have h := congrArg (sphereHeight v) (tendsto_nhds_unique htop hx)
    rw [sphereHeight_latitude_of_mem v u' ⟨by linarith, hc₂⟩, hp] at h
    exact absurd h hcc₂.ne'

/-- **The ascending manifold of a point of a latitude at a local minimum of `φ`.** Let the metric
be invariant under the reflections in the hyperplanes containing `v`, let `Φ` be a flow whose orbits
are the negative gradient trajectories of `φ ∘ h`, and let `-1 ≤ c₁ < c < c₂ ≤ 1` with `φ' < 0`
on `(c₁, c)` and `φ' > 0` on `(c, c₂)`, where `c₁` and `c₂` are critical points of `φ` or pole
heights. Then the stable set of the point of direction `u` on the level `h = c` is the open arc
of the meridian of direction `u` between the levels `c₁` and `c₂`. -/
theorem stableSet_latitude_eq_image_of_deriv_neg_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₁ : -1 ≤ c₁) (hc₁c : c₁ < c) (hcc₂ : c < c₂) (hc₂ : c₂ ≤ 1)
    (hneg : ∀ s ∈ Ioo c₁ c, deriv φ s < 0) (hpos : ∀ s ∈ Ioo c c₂, 0 < deriv φ s)
    (hcrit₁ : c₁ = -1 ∨ deriv φ c₁ = 0) (hcrit₂ : c₂ = 1 ∨ deriv φ c₂ = 0)
    (u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :
    Φ.stableSet (latitude v u c) = latitude v u '' Ioo c₁ c₂ := by
  -- Reversing time turns the flow into one along `-grad ((-φ) ∘ h)`, at a local maximum of `-φ`.
  rw [← Flow.unstableSet_reverse]
  exact unstableSet_latitude_eq_image_of_deriv_pos_of_deriv_neg
    (isMIntegralCurve_reverse_neg_mgradient_comp_sphereHeight hΦ) hsymm hφ.neg hc₁ hc₁c hcc₂ hc₂
    (fun s hs ↦ by rw [deriv.neg, neg_pos]; exact hneg s hs)
    (fun s hs ↦ by rw [deriv.neg, neg_lt_zero]; exact hpos s hs)
    (eq_or_deriv_neg_eq_zero hcrit₁) (eq_or_deriv_neg_eq_zero hcrit₂) u

/-- **Nothing flows out of a latitude at a local minimum of `φ`.** Under the hypotheses of
`TauCeti.stableSet_latitude_eq_image_of_deriv_neg_of_deriv_pos`, the unstable set of the point of
direction `u` on the level `h = c` is that point alone. -/
theorem unstableSet_latitude_eq_singleton_of_deriv_neg_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₁ : -1 ≤ c₁) (hc₁c : c₁ < c) (hcc₂ : c < c₂) (hc₂ : c₂ ≤ 1)
    (hneg : ∀ s ∈ Ioo c₁ c, deriv φ s < 0) (hpos : ∀ s ∈ Ioo c c₂, 0 < deriv φ s)
    (hcrit₁ : c₁ = -1 ∨ deriv φ c₁ = 0) (hcrit₂ : c₂ = 1 ∨ deriv φ c₂ = 0)
    (u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :
    Φ.unstableSet (latitude v u c) = {latitude v u c} := by
  rw [← Flow.stableSet_reverse]
  exact stableSet_latitude_eq_singleton_of_deriv_pos_of_deriv_neg
    (isMIntegralCurve_reverse_neg_mgradient_comp_sphereHeight hΦ) hsymm hφ.neg hc₁ hc₁c hcc₂ hc₂
    (fun s hs ↦ by rw [deriv.neg, neg_pos]; exact hneg s hs)
    (fun s hs ↦ by rw [deriv.neg, neg_lt_zero]; exact hpos s hs)
    (eq_or_deriv_neg_eq_zero hcrit₁) (eq_or_deriv_neg_eq_zero hcrit₂) u

/-! ### The poles -/

/-- **The descending manifold of the north pole.** Let the metric be invariant under the
reflections in the hyperplanes containing `v`, let `Φ` be a flow whose orbits are the negative
gradient trajectories of `φ ∘ h`, and let `-1 ≤ c₁ < 1` with `φ' > 0` on `(c₁, 1)`, where `c₁` is a
critical point of `φ` or `-1`. Then the unstable set of the north pole `v` is the cap
`c₁ < h ≤ 1`. -/
theorem unstableSet_eq_preimage_sphereHeight_Ioc_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₁ : -1 ≤ c₁) (hc₁₁ : c₁ < 1)
    (hpos : ∀ s ∈ Ioo c₁ 1, 0 < deriv φ s) (hcrit₁ : c₁ = -1 ∨ deriv φ c₁ = 0) :
    Φ.unstableSet v = sphereHeight v ⁻¹' Ioc c₁ 1 := by
  have hfix := flow_apply_eq_of_sphereHeight_eq hΦ hφ (c := 1) (.inl rfl) v (sphereHeight_self v)
  ext x
  refine ⟨fun hx ↦ ⟨lt_sphereHeight_of_tendsto hΦ hφ hcrit₁ (Flow.mem_unstableSet.1 hx)
    (by rwa [sphereHeight_self]),
    sphereHeight_le_one v x⟩, fun hx ↦ ?_⟩
  rcases hx.2.lt_or_eq with hlt | heq
  · obtain ⟨u, -, hbot, -⟩ := exists_latitude_of_deriv_pos hΦ hsymm hφ hc₁ hc₁₁ le_rfl hpos hcrit₁
      (.inl rfl) ⟨hx.1, hlt⟩
    rw [latitude_of_one_le v u le_rfl] at hbot
    exact Flow.mem_unstableSet.2 hbot
  · rw [sphereHeight_eq_one_iff.1 heq]
    exact Flow.self_mem_unstableSet_iff.2 hfix

/-- **Nothing flows into the north pole.** Under the hypotheses of
`TauCeti.unstableSet_eq_preimage_sphereHeight_Ioc_of_deriv_pos`, the stable set of the north pole
`v` is `{v}`. -/
theorem stableSet_eq_singleton_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₁ : -1 ≤ c₁) (hc₁₁ : c₁ < 1)
    (hpos : ∀ s ∈ Ioo c₁ 1, 0 < deriv φ s) (hcrit₁ : c₁ = -1 ∨ deriv φ c₁ = 0) :
    Φ.stableSet v = {v} := by
  have hfix := flow_apply_eq_of_sphereHeight_eq hΦ hφ (c := 1) (.inl rfl) v (sphereHeight_self v)
  refine Subset.antisymm (fun x hx ↦ ?_)
    (singleton_subset_iff.2 (Flow.self_mem_stableSet_iff.2 hfix))
  rw [Flow.mem_stableSet] at hx
  have h₁ := lt_sphereHeight_of_tendsto hΦ hφ hcrit₁ hx (by rwa [sphereHeight_self])
  rcases (sphereHeight_le_one v x).lt_or_eq with hlt | heq
  · -- Below the pole the orbit converges to the level `c₁`.
    obtain ⟨u, -, -, htop⟩ := exists_latitude_of_deriv_pos hΦ hsymm hφ hc₁ hc₁₁ le_rfl hpos hcrit₁
      (.inl rfl) ⟨h₁, hlt⟩
    have h := congrArg (sphereHeight v) (tendsto_nhds_unique htop hx)
    rw [sphereHeight_latitude_of_mem v u ⟨hc₁, hc₁₁.le⟩, sphereHeight_self] at h
    exact absurd h hc₁₁.ne
  · exact sphereHeight_eq_one_iff.1 heq

/-- **The ascending manifold of the north pole.** Let the metric be invariant under the reflections
in the hyperplanes containing `v`, let `Φ` be a flow whose orbits are the negative gradient
trajectories of `φ ∘ h`, and let `-1 ≤ c₁ < 1` with `φ' < 0` on `(c₁, 1)`, where `c₁` is a critical
point of `φ` or `-1`. Then the stable set of the north pole `v` is the cap `c₁ < h ≤ 1`. -/
theorem stableSet_eq_preimage_sphereHeight_Ioc_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₁ : -1 ≤ c₁) (hc₁₁ : c₁ < 1)
    (hneg : ∀ s ∈ Ioo c₁ 1, deriv φ s < 0) (hcrit₁ : c₁ = -1 ∨ deriv φ c₁ = 0) :
    Φ.stableSet v = sphereHeight v ⁻¹' Ioc c₁ 1 := by
  rw [← Flow.unstableSet_reverse]
  exact unstableSet_eq_preimage_sphereHeight_Ioc_of_deriv_pos
    (isMIntegralCurve_reverse_neg_mgradient_comp_sphereHeight hΦ) hsymm hφ.neg hc₁ hc₁₁
    (fun s hs ↦ by rw [deriv.neg, neg_pos]; exact hneg s hs) (eq_or_deriv_neg_eq_zero hcrit₁)

/-- **Nothing flows out of the north pole.** Under the hypotheses of
`TauCeti.stableSet_eq_preimage_sphereHeight_Ioc_of_deriv_neg`, the unstable set of the north pole
`v` is `{v}`. -/
theorem unstableSet_eq_singleton_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₁ : -1 ≤ c₁) (hc₁₁ : c₁ < 1)
    (hneg : ∀ s ∈ Ioo c₁ 1, deriv φ s < 0) (hcrit₁ : c₁ = -1 ∨ deriv φ c₁ = 0) :
    Φ.unstableSet v = {v} := by
  rw [← Flow.stableSet_reverse]
  exact stableSet_eq_singleton_of_deriv_pos
    (isMIntegralCurve_reverse_neg_mgradient_comp_sphereHeight hΦ) hsymm hφ.neg hc₁ hc₁₁
    (fun s hs ↦ by rw [deriv.neg, neg_pos]; exact hneg s hs) (eq_or_deriv_neg_eq_zero hcrit₁)

/-- **The descending manifold of the south pole.** Let the metric be invariant under the
reflections in the hyperplanes containing `v`, let `Φ` be a flow whose orbits are the negative
gradient trajectories of `φ ∘ h`, and let `-1 < c₂ ≤ 1` with `φ' < 0` on `(-1, c₂)`, where `c₂` is a
critical point of `φ` or `1`. Then the unstable set of the south pole `-v` is the cap
`-1 ≤ h < c₂`. -/
theorem unstableSet_neg_eq_preimage_sphereHeight_Ico_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₂₁ : -1 < c₂) (hc₂ : c₂ ≤ 1)
    (hneg : ∀ s ∈ Ioo (-1) c₂, deriv φ s < 0) (hcrit₂ : c₂ = 1 ∨ deriv φ c₂ = 0) :
    Φ.unstableSet (-v) = sphereHeight v ⁻¹' Ico (-1) c₂ := by
  have hfix := flow_apply_eq_of_sphereHeight_eq hΦ hφ (c := -1) (.inr (.inl rfl)) (-v)
    (sphereHeight_neg_self v)
  ext x
  refine ⟨fun hx ↦ ⟨neg_one_le_sphereHeight v x,
    sphereHeight_lt_of_tendsto hΦ hφ hcrit₂ (Flow.mem_unstableSet.1 hx)
      (by rwa [sphereHeight_neg_self])⟩, fun hx ↦ ?_⟩
  rcases hx.1.lt_or_eq with hlt | heq
  · obtain ⟨u, -, hbot, -⟩ := exists_latitude_of_deriv_neg hΦ hsymm hφ le_rfl hc₂₁ hc₂ hneg
      (.inl rfl) hcrit₂ ⟨hlt, hx.2⟩
    rw [latitude_of_le_neg_one v u le_rfl] at hbot
    exact Flow.mem_unstableSet.2 hbot
  · rw [sphereHeight_eq_neg_one_iff.1 heq.symm]
    exact Flow.self_mem_unstableSet_iff.2 hfix

/-- **Nothing flows into the south pole.** Under the hypotheses of
`TauCeti.unstableSet_neg_eq_preimage_sphereHeight_Ico_of_deriv_neg`, the stable set of the south
pole `-v` is `{-v}`. -/
theorem stableSet_neg_eq_singleton_of_deriv_neg
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₂₁ : -1 < c₂) (hc₂ : c₂ ≤ 1)
    (hneg : ∀ s ∈ Ioo (-1) c₂, deriv φ s < 0) (hcrit₂ : c₂ = 1 ∨ deriv φ c₂ = 0) :
    Φ.stableSet (-v) = {-v} := by
  have hfix := flow_apply_eq_of_sphereHeight_eq hΦ hφ (c := -1) (.inr (.inl rfl)) (-v)
    (sphereHeight_neg_self v)
  refine Subset.antisymm (fun x hx ↦ ?_)
    (singleton_subset_iff.2 (Flow.self_mem_stableSet_iff.2 hfix))
  rw [Flow.mem_stableSet] at hx
  have h₂ := sphereHeight_lt_of_tendsto hΦ hφ hcrit₂ hx (by rwa [sphereHeight_neg_self])
  rcases (neg_one_le_sphereHeight v x).lt_or_eq with hlt | heq
  · -- Above the pole the orbit converges to the level `c₂`.
    obtain ⟨u, -, -, htop⟩ := exists_latitude_of_deriv_neg hΦ hsymm hφ le_rfl hc₂₁ hc₂ hneg
      (.inl rfl) hcrit₂ ⟨hlt, h₂⟩
    have h := congrArg (sphereHeight v) (tendsto_nhds_unique htop hx)
    rw [sphereHeight_latitude_of_mem v u ⟨hc₂₁.le, hc₂⟩, sphereHeight_neg_self] at h
    exact absurd h hc₂₁.ne'
  · exact sphereHeight_eq_neg_one_iff.1 heq.symm

/-- **The ascending manifold of the south pole.** Let the metric be invariant under the reflections
in the hyperplanes containing `v`, let `Φ` be a flow whose orbits are the negative gradient
trajectories of `φ ∘ h`, and let `-1 < c₂ ≤ 1` with `φ' > 0` on `(-1, c₂)`, where `c₂` is a critical
point of `φ` or `1`. Then the stable set of the south pole `-v` is the cap `-1 ≤ h < c₂`. -/
theorem stableSet_neg_eq_preimage_sphereHeight_Ico_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₂₁ : -1 < c₂) (hc₂ : c₂ ≤ 1)
    (hpos : ∀ s ∈ Ioo (-1) c₂, 0 < deriv φ s) (hcrit₂ : c₂ = 1 ∨ deriv φ c₂ = 0) :
    Φ.stableSet (-v) = sphereHeight v ⁻¹' Ico (-1) c₂ := by
  rw [← Flow.unstableSet_reverse]
  exact unstableSet_neg_eq_preimage_sphereHeight_Ico_of_deriv_neg
    (isMIntegralCurve_reverse_neg_mgradient_comp_sphereHeight hΦ) hsymm hφ.neg hc₂₁ hc₂
    (fun s hs ↦ by rw [deriv.neg, neg_lt_zero]; exact hpos s hs) (eq_or_deriv_neg_eq_zero hcrit₂)

/-- **Nothing flows out of the south pole.** Under the hypotheses of
`TauCeti.stableSet_neg_eq_preimage_sphereHeight_Ico_of_deriv_pos`, the unstable set of the south
pole `-v` is `{-v}`. -/
theorem unstableSet_neg_eq_singleton_of_deriv_pos
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) (-mgradient (𝓡 n) (φ ∘ sphereHeight v)))
    (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
      IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
    (hφ : ContDiff ℝ 2 φ) (hc₂₁ : -1 < c₂) (hc₂ : c₂ ≤ 1)
    (hpos : ∀ s ∈ Ioo (-1) c₂, 0 < deriv φ s) (hcrit₂ : c₂ = 1 ∨ deriv φ c₂ = 0) :
    Φ.unstableSet (-v) = {-v} := by
  rw [← Flow.stableSet_reverse]
  exact stableSet_neg_eq_singleton_of_deriv_neg
    (isMIntegralCurve_reverse_neg_mgradient_comp_sphereHeight hΦ) hsymm hφ.neg hc₂₁ hc₂
    (fun s hs ↦ by rw [deriv.neg, neg_lt_zero]; exact hpos s hs) (eq_or_deriv_neg_eq_zero hcrit₂)

/-! ### Two caps: the function `h²` -/

section Square

/-- `t ↦ t²` increases on the positive reals. -/
private theorem deriv_sq_pos {s : ℝ} (hs : 0 < s) : 0 < deriv (fun t : ℝ ↦ t ^ 2) s := by
  simpa using mul_pos two_pos hs

/-- `t ↦ t²` decreases on the negative reals. -/
private theorem deriv_sq_neg {s : ℝ} (hs : s < 0) : deriv (fun t : ℝ ↦ t ^ 2) s < 0 := by
  simpa using mul_neg_of_pos_of_neg two_pos hs

variable
  (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x)
    (-mgradient (𝓡 n) ((fun t : ℝ ↦ t ^ 2) ∘ sphereHeight v)))
  (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
    IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
include hΦ hsymm

/-- **The descending manifold of the north pole for `h²`.** For a metric invariant under the
reflections in the hyperplanes containing `v` and a flow `Φ` along `-grad h²`, the unstable set of
the north pole is the open northern hemisphere `0 < h`. -/
theorem unstableSet_eq_preimage_sphereHeight_Ioc_zero_one_sq :
    Φ.unstableSet v = sphereHeight v ⁻¹' Ioc 0 1 :=
  unstableSet_eq_preimage_sphereHeight_Ioc_of_deriv_pos hΦ hsymm (by fun_prop) (by norm_num)
    one_pos (fun _ hs ↦ deriv_sq_pos hs.1) (.inr (by simp))

/-- **The descending compactification of the north pole for `h²` is a hemispherical disc.** For a
metric invariant under the reflections in the hyperplanes containing `v` and a flow `Φ` along
`-grad h²`, the closure of the unstable set of the north pole is the closed northern hemisphere,
which `TauCeti.hemisphereHomeomorph v` identifies with the closed unit ball of `(ℝ ∙ v)ᗮ`, its
boundary the equator. -/
theorem closure_unstableSet_eq_setOf_inner_nonneg_sq :
    closure (Φ.unstableSet v) = {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), (v : E)⟫} := by
  rw [unstableSet_eq_preimage_sphereHeight_Ioc_zero_one_sq hΦ hsymm, ← closure_setOf_inner_pos]
  congr 1
  ext x
  simp only [mem_preimage, mem_Ioc, mem_ofPred_eq, ← sphereHeight_apply, and_iff_left_iff_imp]
  exact fun _ ↦ sphereHeight_le_one v x

/-- **Nothing flows into the north pole for `h²`.** For a metric invariant under the reflections in
the hyperplanes containing `v` and a flow `Φ` along `-grad h²`, the stable set of the north pole is
the pole alone. -/
theorem stableSet_eq_singleton_sq : Φ.stableSet v = {v} :=
  stableSet_eq_singleton_of_deriv_pos hΦ hsymm (by fun_prop) (by norm_num) one_pos
    (fun _ hs ↦ deriv_sq_pos hs.1) (.inr (by simp))

/-- **The descending manifold of the south pole for `h²`.** For a metric invariant under the
reflections in the hyperplanes containing `v` and a flow `Φ` along `-grad h²`, the unstable set of
the south pole is the open southern hemisphere `h < 0`. -/
theorem unstableSet_neg_eq_preimage_sphereHeight_Ico_neg_one_zero_sq :
    Φ.unstableSet (-v) = sphereHeight v ⁻¹' Ico (-1) 0 :=
  unstableSet_neg_eq_preimage_sphereHeight_Ico_of_deriv_neg (c₂ := 0) hΦ hsymm (by fun_prop)
    (by norm_num) (by norm_num) (fun _ hs ↦ deriv_sq_neg hs.2) (.inr (by simp))

/-- **The descending compactification of the south pole for `h²` is a hemispherical disc.** For a
metric invariant under the reflections in the hyperplanes containing `v` and a flow `Φ` along
`-grad h²`, the closure of the unstable set of the south pole is the closed southern hemisphere,
which `TauCeti.hemisphereHomeomorph (-v)` identifies with the closed unit ball of `(ℝ ∙ -v)ᗮ`, its
boundary the equator. -/
theorem closure_unstableSet_neg_eq_setOf_inner_nonneg_sq :
    closure (Φ.unstableSet (-v)) =
      {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), ((-v : sphere (0 : E) 1) : E)⟫} := by
  rw [unstableSet_neg_eq_preimage_sphereHeight_Ico_neg_one_zero_sq hΦ hsymm,
    ← closure_setOf_inner_pos]
  congr 1
  ext x
  simp only [mem_preimage, mem_Ico, mem_ofPred_eq, coe_neg_sphere, inner_neg_right, neg_pos,
    ← sphereHeight_apply, and_iff_right_iff_imp]
  exact fun _ ↦ neg_one_le_sphereHeight v x

/-- **Nothing flows into the south pole for `h²`.** For a metric invariant under the reflections in
the hyperplanes containing `v` and a flow `Φ` along `-grad h²`, the stable set of the south pole is
the pole alone. -/
theorem stableSet_neg_eq_singleton_sq : Φ.stableSet (-v) = {-v} :=
  stableSet_neg_eq_singleton_of_deriv_neg (c₂ := 0) hΦ hsymm (by fun_prop) (by norm_num)
    (by norm_num)
    (fun _ hs ↦ deriv_sq_neg hs.2) (.inr (by simp))

/-- **The ascending manifold of a point of the equator for `h²`.** For a metric invariant under the
reflections in the hyperplanes containing `v` and a flow `Φ` along `-grad h²`, the stable set of the
point of direction `u` on the equator is the open half great circle from `-v` to `v` through it. -/
theorem stableSet_latitude_zero_eq_image_sq (u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :
    Φ.stableSet (latitude v u 0) = latitude v u '' Ioo (-1) 1 :=
  stableSet_latitude_eq_image_of_deriv_neg_of_deriv_pos hΦ hsymm (by fun_prop) le_rfl
    (by norm_num) one_pos le_rfl (fun _ hs ↦ deriv_sq_neg hs.2)
    (fun _ hs ↦ deriv_sq_pos hs.1) (.inl rfl) (.inl rfl) u

/-- **Nothing flows out of the equator for `h²`.** For a metric invariant under the reflections in
the hyperplanes containing `v` and a flow `Φ` along `-grad h²`, the unstable set of a point of the
equator is that point alone. -/
theorem unstableSet_latitude_zero_eq_singleton_sq (u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :
    Φ.unstableSet (latitude v u 0) = {latitude v u 0} :=
  unstableSet_latitude_eq_singleton_of_deriv_neg_of_deriv_pos hΦ hsymm (by fun_prop) le_rfl
    (by norm_num) one_pos le_rfl (fun _ hs ↦ deriv_sq_neg hs.2)
    (fun _ hs ↦ deriv_sq_pos hs.1) (.inl rfl) (.inl rfl) u

end Square

/-! ### Four critical levels: the function `b h - h³` -/

section Cubic

variable {b : ℝ}

omit [Fact (finrank ℝ E = n + 1)]
  [RiemannianBundle (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
    (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y)] in
/-- The signs of the derivative `b - 3 t²` of `b t - t³` around its zeros `±√(b / 3)`. -/
private theorem deriv_mul_sub_pow_three_signs (hb : 0 ≤ b) :
    (∀ s < -√(b / 3), deriv (fun t : ℝ ↦ b * t - t ^ 3) s < 0) ∧
      (∀ s ∈ Ioo (-√(b / 3)) √(b / 3), 0 < deriv (fun t : ℝ ↦ b * t - t ^ 3) s) ∧
      (∀ s, √(b / 3) < s → deriv (fun t : ℝ ↦ b * t - t ^ 3) s < 0) := by
  have ha := Real.sq_sqrt (div_nonneg hb (by norm_num : (0 : ℝ) ≤ 3))
  have ha₀ := Real.sqrt_nonneg (b / 3)
  simp only [deriv_mul_sub_pow_three]
  exact ⟨fun s hs ↦ by nlinarith, fun s hs ↦ by nlinarith [hs.1, hs.2], fun s hs ↦ by nlinarith⟩

omit [Fact (finrank ℝ E = n + 1)]
  [RiemannianBundle (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
    (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y)] in
/-- The zeros `±√(b / 3)` of the derivative of `b t - t³`, and their position in `(-1, 1)` for
`0 < b < 3`. -/
private theorem deriv_mul_sub_pow_three_zeros (hb₀ : 0 < b) (hb₃ : b < 3) :
    deriv (fun t : ℝ ↦ b * t - t ^ 3) √(b / 3) = 0 ∧
      deriv (fun t : ℝ ↦ b * t - t ^ 3) (-√(b / 3)) = 0 ∧ 0 < √(b / 3) ∧ √(b / 3) < 1 := by
  have ha := Real.sq_sqrt (div_nonneg hb₀.le (by norm_num : (0 : ℝ) ≤ 3))
  refine ⟨deriv_mul_sub_pow_three_eq_zero_of_sq_eq ha,
    deriv_mul_sub_pow_three_eq_zero_of_sq_eq (by rw [neg_sq, ha]), Real.sqrt_pos.2 (by positivity),
    (Real.sqrt_lt_sqrt (by positivity) (show b / 3 < 1 by linarith)).trans_eq Real.sqrt_one⟩

variable
  (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x)
    (-mgradient (𝓡 n) ((fun t : ℝ ↦ b * t - t ^ 3) ∘ sphereHeight v)))
  (hsymm : ∀ u : E, ⟪u, (v : E)⟫ = 0 →
    IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (ℝ ∙ u)ᗮ.reflection.unitSphereEquiv)
  (hb₀ : 0 < b) (hb₃ : b < 3)
include hΦ hsymm hb₀ hb₃

/-- **The descending manifold of the south pole for `b h - h³`.** For `0 < b < 3` put
`a = √(b / 3)`. For a metric invariant under the reflections in the hyperplanes containing `v` and a
flow `Φ` along `-grad (b h - h³)`, the unstable set of the south pole `S` is the cap `h < -a`: the
south pole flows down to the latitude `C₀ : h = -a`. -/
theorem unstableSet_neg_eq_preimage_sphereHeight_Ico_mul_sub_pow_three :
    Φ.unstableSet (-v) = sphereHeight v ⁻¹' Ico (-1) (-√(b / 3)) := by
  obtain ⟨-, h₀, ha₀, ha₁⟩ := deriv_mul_sub_pow_three_zeros hb₀ hb₃
  exact unstableSet_neg_eq_preimage_sphereHeight_Ico_of_deriv_neg hΦ hsymm (by fun_prop)
    (by linarith) (by linarith) (fun s hs ↦ (deriv_mul_sub_pow_three_signs hb₀.le).1 s hs.2)
    (.inr h₀)

/-- **Nothing flows into the south pole for `b h - h³`.** For `0 < b < 3`, a metric invariant under
the reflections in the hyperplanes containing `v` and a flow `Φ` along `-grad (b h - h³)`, the
stable set of the south pole is the pole alone. -/
theorem stableSet_neg_eq_singleton_mul_sub_pow_three : Φ.stableSet (-v) = {-v} := by
  obtain ⟨-, h₀, ha₀, ha₁⟩ := deriv_mul_sub_pow_three_zeros hb₀ hb₃
  exact stableSet_neg_eq_singleton_of_deriv_neg hΦ hsymm (by fun_prop) (by linarith)
    (by linarith) (fun s hs ↦ (deriv_mul_sub_pow_three_signs hb₀.le).1 s hs.2) (.inr h₀)

/-- **The ascending manifold of a point of the lower critical latitude for `b h - h³`.** For
`0 < b < 3` put `a = √(b / 3)`. For a metric invariant under the reflections in the hyperplanes
containing `v` and a flow `Φ` along `-grad (b h - h³)`, the stable set of the point of direction
`u` on the latitude `C₀ : h = -a` is the open arc of its meridian below the level `a`: it receives
the trajectories from the south pole and from the latitude `C₃ : h = a`. -/
theorem stableSet_latitude_neg_sqrt_eq_image_mul_sub_pow_three
    (u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :
    Φ.stableSet (latitude v u (-√(b / 3))) = latitude v u '' Ioo (-1) √(b / 3) := by
  obtain ⟨h₁, -, ha₀, ha₁⟩ := deriv_mul_sub_pow_three_zeros hb₀ hb₃
  obtain ⟨hneg, hpos, -⟩ := deriv_mul_sub_pow_three_signs hb₀.le
  exact stableSet_latitude_eq_image_of_deriv_neg_of_deriv_pos hΦ hsymm (by fun_prop) le_rfl
    (by linarith) (by linarith) ha₁.le (fun s hs ↦ hneg s hs.2) hpos (.inl rfl) (.inr h₁) u

/-- **Nothing flows out of the lower critical latitude for `b h - h³`.** For `0 < b < 3`, a metric
invariant under the reflections in the hyperplanes containing `v` and a flow `Φ` along
`-grad (b h - h³)`, the unstable set of a point of the latitude `C₀ : h = -√(b / 3)` is that point
alone. -/
theorem unstableSet_latitude_neg_sqrt_eq_singleton_mul_sub_pow_three
    (u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :
    Φ.unstableSet (latitude v u (-√(b / 3))) = {latitude v u (-√(b / 3))} := by
  obtain ⟨h₁, -, ha₀, ha₁⟩ := deriv_mul_sub_pow_three_zeros hb₀ hb₃
  obtain ⟨hneg, hpos, -⟩ := deriv_mul_sub_pow_three_signs hb₀.le
  exact unstableSet_latitude_eq_singleton_of_deriv_neg_of_deriv_pos hΦ hsymm (by fun_prop) le_rfl
    (by linarith) (by linarith) ha₁.le (fun s hs ↦ hneg s hs.2) hpos (.inl rfl) (.inr h₁) u

/-- **The descending manifold of a point of the upper critical latitude for `b h - h³`.** For
`0 < b < 3` put `a = √(b / 3)`. For a metric invariant under the reflections in the hyperplanes
containing `v` and a flow `Φ` along `-grad (b h - h³)`, the unstable set of the point of direction
`u` on the latitude `C₃ : h = a` is the open arc of its meridian above the level `-a`: it emits
trajectories to the latitude `C₀ : h = -a` and to the north pole. -/
theorem unstableSet_latitude_sqrt_eq_image_mul_sub_pow_three
    (u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :
    Φ.unstableSet (latitude v u √(b / 3)) = latitude v u '' Ioo (-√(b / 3)) 1 := by
  obtain ⟨-, h₀, ha₀, ha₁⟩ := deriv_mul_sub_pow_three_zeros hb₀ hb₃
  obtain ⟨-, hpos, hneg⟩ := deriv_mul_sub_pow_three_signs hb₀.le
  exact unstableSet_latitude_eq_image_of_deriv_pos_of_deriv_neg hΦ hsymm (by fun_prop)
    (by linarith) (by linarith) ha₁ le_rfl hpos (fun s hs ↦ hneg s hs.1) (.inr h₀) (.inl rfl) u

/-- **Nothing flows into the upper critical latitude for `b h - h³`.** For `0 < b < 3`, a metric
invariant under the reflections in the hyperplanes containing `v` and a flow `Φ` along
`-grad (b h - h³)`, the stable set of a point of the latitude `C₃ : h = √(b / 3)` is that point
alone. -/
theorem stableSet_latitude_sqrt_eq_singleton_mul_sub_pow_three
    (u : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :
    Φ.stableSet (latitude v u √(b / 3)) = {latitude v u √(b / 3)} := by
  obtain ⟨-, h₀, ha₀, ha₁⟩ := deriv_mul_sub_pow_three_zeros hb₀ hb₃
  obtain ⟨-, hpos, hneg⟩ := deriv_mul_sub_pow_three_signs hb₀.le
  exact stableSet_latitude_eq_singleton_of_deriv_pos_of_deriv_neg hΦ hsymm (by fun_prop)
    (by linarith) (by linarith) ha₁ le_rfl hpos (fun s hs ↦ hneg s hs.1) (.inr h₀) (.inl rfl) u

/-- **The ascending manifold of the north pole for `b h - h³`.** For `0 < b < 3` put
`a = √(b / 3)`. For a metric invariant under the reflections in the hyperplanes containing `v` and a
flow `Φ` along `-grad (b h - h³)`, the stable set of the north pole `N` is the cap `h > a`: the
north pole receives the trajectories from the latitude `C₃ : h = a`. -/
theorem stableSet_eq_preimage_sphereHeight_Ioc_mul_sub_pow_three :
    Φ.stableSet v = sphereHeight v ⁻¹' Ioc √(b / 3) 1 := by
  obtain ⟨h₁, -, ha₀, ha₁⟩ := deriv_mul_sub_pow_three_zeros hb₀ hb₃
  exact stableSet_eq_preimage_sphereHeight_Ioc_of_deriv_neg hΦ hsymm (by fun_prop) (by linarith)
    ha₁ (fun s hs ↦ (deriv_mul_sub_pow_three_signs hb₀.le).2.2 s hs.1) (.inr h₁)

/-- **Nothing flows out of the north pole for `b h - h³`.** For `0 < b < 3`, a metric invariant
under the reflections in the hyperplanes containing `v` and a flow `Φ` along `-grad (b h - h³)`,
the unstable set of the north pole is the pole alone. -/
theorem unstableSet_eq_singleton_mul_sub_pow_three : Φ.unstableSet v = {v} := by
  obtain ⟨h₁, -, ha₀, ha₁⟩ := deriv_mul_sub_pow_three_zeros hb₀ hb₃
  exact unstableSet_eq_singleton_of_deriv_neg hΦ hsymm (by fun_prop) (by linarith) ha₁
    (fun s hs ↦ (deriv_mul_sub_pow_three_signs hb₀.le).2.2 s hs.1) (.inr h₁)

end Cubic

end TauCeti
