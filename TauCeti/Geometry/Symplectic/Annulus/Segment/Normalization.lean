/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Geometry.Symplectic.Annulus.Segment.JetRemoval
import TauCeti.Geometry.Symplectic.Annulus.Segment.Straightening
import TauCeti.Topology.Instances.Real.Strip

/-!
# Normalizing a diffeomorphism of the strip near the segments `ℤ × [0, 1]`

Let `h` be a diffeomorphism of the closed strip `S = ℝ × [0, 1]` commuting with the deck
translation `(x, y) ↦ (x + 1, y)`, equal to the identity on collars `ℝ × [0, δ]` and
`ℝ × [1 - δ, 1]` of the two boundary lines, and fixing the segment `{0} × [0, 1]` pointwise, such
as the lift of a diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]` which is the identity near
both boundary circles and fixes an arc joining them. Such a map fixes every segment `{k} × [0, 1]`,
`k ∈ ℤ`, and maps the square `[0, 1] × [0, 1]` onto itself
(`TauCeti.bijOn_Icc_prod_Icc_of_add_int_of_bijOn`), fixing its boundary pointwise. This file deforms
`h`, through diffeomorphisms of the strip of the same kind, into a map equal to the identity near
the segments `ℤ × [0, 1]` as well
(`TauCeti.exists_isotopy_eq_self_near_strip_segments_of_eq_self_on_collars`). The restriction of
the final map to the square is then the identity near the whole boundary of the square. The
deformation does not move `h` away from the segments: for a prescribed `η > 0`, every map of the
family agrees with `h` at the points `(x, y)` at distance at least `η` from the integers.

The deformation runs in two stages, joined by smooth changes of time (`Real.smoothTransition`), so
that the whole family is `C^n` jointly in the time and the point.

* **Jet removal.** Along the segment the differential of `h` is lower triangular,
  `Dh (0, y) = [[b(y), 0], [c(y), 1]]` with `b > 0`. Precomposing with the segment jet corrections
  `K_t` of `TauCeti.exists_stripSegmentJetCorrection_hasFDerivAt_comp_one`, which are the identity
  on the collars, fix the segments and commute with the deck translations, deforms `h` into the
  map `h ∘ K_1`, tangent to the identity along the segment.
* **Straightening.** The segment straightening `TauCeti.stripSegmentStraightening` with a smooth
  bump as profile, injective on the strip by
  `TauCeti.exists_pos_forall_injOn_stripSegmentStraightening`, deforms `h ∘ K_1` into a map equal to
  the identity near the segments. It fixes every point that `h ∘ K_1` fixes, so the collars stay
  fixed.

Each stage consists of maps commuting with the deck translations, fixing the segment and the
collars pointwise, injective on the strip with invertible differential there; such a continuous
map maps the strip onto itself (`TauCeti.bijOn_univ_prod_Icc_of_add_int_of_injOn`) and the square
onto itself.

In the proof that a diffeomorphism of the closed annulus preserving orientation and each boundary
component is isotopic to the identity, this is the step between
`TauCeti.exists_isotopy_eq_self_on_strip_collars`, which makes the map the identity near the
boundary circles, together with the isotopy of an arc to a radial segment, and Smale's theorem,
which applies to diffeomorphisms of the square equal to the identity near the boundary.

## Main results

* `TauCeti.exists_isotopy_eq_self_near_strip_segments_of_eq_self_on_collars`: the deformation of a
  diffeomorphism of the strip fixing the collars and the segment `{0} × [0, 1]` into one equal to
  the identity near the segments and the collars, through maps restricting to bijections of the
  square.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626
  (diffeomorphisms of the square that are the identity near the boundary).
* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107.
-/

public section

noncomputable section

open Set Function

namespace TauCeti

/-! ### Maps of the strip fixing the collars and the segment -/

/-- The maps through which the deformation runs: maps of the plane commuting with the deck
translations, fixing the segment `{0} × [0, 1]` and the collars `y ≤ δ`, `y ≥ 1 - δ` of the strip
pointwise, mapping the strip injectively into itself, with invertible differential at every point
of the strip. -/
private structure IsSegmentStripMap (δ : ℝ) (f : ℝ × ℝ → ℝ × ℝ) : Prop where
  add_int : ∀ (p : ℝ × ℝ) (k : ℤ), f (p + ((k : ℝ), 0)) = f p + ((k : ℝ), 0)
  mk_seg : ∀ y ∈ Icc (0 : ℝ) 1, f (0, y) = (0, y)
  collar : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → f p = p
  mapsTo : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)
  injOn : InjOn f (univ ×ˢ Icc 0 1)
  isInvertible : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ f p).IsInvertible

private theorem IsSegmentStripMap.comp {δ : ℝ} {f g : ℝ × ℝ → ℝ × ℝ} (hf : IsSegmentStripMap δ f)
    (hg : IsSegmentStripMap δ g) (hfd : Differentiable ℝ f) (hgd : Differentiable ℝ g) :
    IsSegmentStripMap δ (f ∘ g) where
  add_int p k := by simp only [comp_apply, hg.add_int, hf.add_int]
  mk_seg y hy := by simp only [comp_apply, hg.mk_seg y hy, hf.mk_seg y hy]
  collar p hp hp' := by simp only [comp_apply, hg.collar p hp hp', hf.collar p hp hp']
  mapsTo := hf.mapsTo.comp hg.mapsTo
  injOn := hf.injOn.comp hg.injOn hg.mapsTo
  isInvertible p hp := by
    rw [fderiv_comp p (hfd _) (hgd p)]
    exact (hf.isInvertible _ (hg.mapsTo hp)).comp (hg.isInvertible p hp)

/-- A continuous map with the properties of `IsSegmentStripMap` maps the strip onto itself. -/
private theorem IsSegmentStripMap.bijOn {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ × ℝ → ℝ × ℝ}
    (hf : IsSegmentStripMap δ f) (hfc : Continuous f) :
    BijOn f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) :=
  bijOn_univ_prod_Icc_of_add_int_of_injOn hfc hf.add_int
    (fun x ↦ hf.collar _ ⟨mem_univ _, le_rfl, zero_le_one⟩ (Or.inl hδ))
    (fun x ↦ hf.collar _ ⟨mem_univ _, zero_le_one, le_rfl⟩ (Or.inr (by simpa using hδ)))
    hf.mapsTo hf.injOn

/-- A slice of a jointly `C^n` family of maps is `C^n`. -/
private theorem contDiff_slice {n : WithTop ℕ∞} {F : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2) (t : ℝ) : ContDiff ℝ n (F t) :=
  hF.comp (contDiff_prodMk_right t)

/-! ### Jet removal along the segment -/

/-- Jet removal along the segment `{0} × [0, 1]`: a jointly `C^n` family of maps `K_s` of the
kind `IsSegmentStripMap`, equal to the identity at distance at least `η` from the integers, such
that `h ∘ K_1` is tangent to the identity along the segment. -/
private theorem exists_isSegmentStripMap_jetCorrection {n : ℕ∞} (hn : 1 ≤ n)
    {h : ℝ × ℝ → ℝ × ℝ} (hh : ContDiff ℝ (n + 1) h) {δ : ℝ} (hδ : 0 < δ)
    (hhs : IsSegmentStripMap δ h) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ K q.1 q.2) ∧ K 0 = id ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsSegmentStripMap δ (K s) ∧
        ∀ p : ℝ × ℝ, η ≤ |p.1 - round p.1| → K s p = p) ∧
      ∀ y ∈ Icc (0 : ℝ) 1,
        HasFDerivAt (h ∘ K 1) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, y) := by
  obtain ⟨α, β, P, hα, hβ, hP, hPp, hP0, hK, hjet⟩ :=
    exists_stripSegmentJetCorrection_hasFDerivAt_comp_one (n := n) (by exact_mod_cast hn) hh
      hhs.mk_seg hδ
      hhs.collar (fun y hy ↦ hhs.isInvertible _ ⟨mem_univ _, hy⟩) hη
  refine ⟨stripSegmentJetCorrection α β P, contDiff_stripSegmentJetCorrection hα hβ
    (hP.of_le (by exact_mod_cast le_top)), stripSegmentJetCorrection_zero α β P,
    fun s hs ↦ ?_, hjet⟩
  obtain ⟨hbij, hpre, hid, hinv⟩ := hK s hs
  exact ⟨{ add_int := stripSegmentJetCorrection_add_int hPp
           mk_seg y _ := stripSegmentJetCorrection_of_eq_zero hP0
           collar p _ hp := hid p (Or.inr hp)
           mapsTo p hp := by rwa [← hpre] at hp
           injOn := hbij.injective.injOn
           isInvertible p _ := hinv p }, fun p hp ↦ hid p (Or.inl hp)⟩

/-! ### Straightening near the segments -/

/-- The cut-off profile of the segment straightening: a smooth bump on `ℝ`, equal to `1` on
`[-1, 1]` and to `0` outside `(-2, 2)`. -/
private def segmentProfile : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

private theorem segmentProfile_mem_Icc (u : ℝ) : segmentProfile u ∈ Icc (0 : ℝ) 1 :=
  ⟨segmentProfile.nonneg, segmentProfile.le_one⟩

private theorem segmentProfile_eq_one {u : ℝ} (hu : |u| ≤ 1) : segmentProfile u = 1 :=
  segmentProfile.one_of_mem_closedBall (by
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])

private theorem segmentProfile_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : segmentProfile u = 0 :=
  segmentProfile.zero_of_le_dist (by rwa [dist_zero_right, Real.norm_eq_abs])

/-- Straightening near the segments a map tangent to the identity along the segment
`{0} × [0, 1]`, through maps of the kind `IsSegmentStripMap`, within distance `η` of the
integers. -/
private theorem exists_pos_forall_isSegmentStripMap_stripSegmentStraightening {δ : ℝ}
    {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ 1 g) (hgs : IsSegmentStripMap δ g)
    (hedge : ∀ y ∈ Icc (0 : ℝ) 1, HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, y))
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, 2 * ε ≤ η ∧ 2 * ε < 1 / 2 ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        IsSegmentStripMap δ (stripSegmentStraightening g segmentProfile ε s) := by
  obtain ⟨ε₀, hε₀, H⟩ := exists_pos_forall_injOn_stripSegmentStraightening hg hgs.add_int
    hgs.mk_seg (fun y hy ↦ (hedge y hy).fderiv) hgs.mapsTo hgs.injOn segmentProfile.contDiff
    segmentProfile.hasCompactSupport segmentProfile_mem_Icc
  have hε : 0 < min (min ε₀ (η / 2)) (1 / 8) := by positivity
  have hε₁ : min (min ε₀ (η / 2)) (1 / 8) ≤ min ε₀ (η / 2) := min_le_left _ _
  have hε₂ : min (min ε₀ (η / 2)) (1 / 8) ≤ 1 / 8 := min_le_right _ _
  refine ⟨_, hε, by linarith [hε₁.trans (min_le_right ε₀ (η / 2))], by linarith,
    fun s hs ↦ ?_⟩
  obtain ⟨hinj, hinv⟩ := H _ ⟨hε, hε₁.trans (min_le_left _ _)⟩ s hs
  exact
    { add_int := stripSegmentStraightening_add_int hgs.add_int
      mk_seg y hy := stripSegmentStraightening_of_apply_eq (hgs.mk_seg y hy)
      collar p hp hp' := stripSegmentStraightening_of_apply_eq (hgs.collar p hp hp')
      mapsTo := mapsTo_stripSegmentStraightening hgs.mapsTo segmentProfile_mem_Icc hs
      injOn := hinj
      isInvertible p hp := hinv p hp (hgs.isInvertible p hp) }

/-! ### The deformation -/

/-- The change of time of the jet removal, running from `0` to `1` while `t` runs from `0` to
`1 / 2`. -/
private def jetTime (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t)

/-- The change of time of the straightening, running from `0` to `1` while `t` runs from `1 / 2`
to `1`. -/
private def straighteningTime (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1)

private theorem contDiff_jetTime {n : ℕ∞} : ContDiff ℝ n jetTime :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem contDiff_straighteningTime {n : ℕ∞} : ContDiff ℝ n straighteningTime :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem jetTime_mem_Icc (t : ℝ) : jetTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem straighteningTime_mem_Icc (t : ℝ) : straighteningTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The jet removal has finished once the straightening has started. -/
private theorem jetTime_eq_one_of_ne_zero {t : ℝ} (h : straighteningTime t ≠ 0) :
    jetTime t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  by_contra hlt
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith))

/-- At every time the deformation is in one of its two stages, each running through maps of
the kind `IsSegmentStripMap`. -/
private theorem isSegmentStripMap_stripSegmentStraightening_time {δ ε : ℝ}
    {G : ℝ → ℝ × ℝ → ℝ × ℝ} (hG : ∀ s ∈ Icc (0 : ℝ) 1, IsSegmentStripMap δ (G s))
    (hT : ∀ s ∈ Icc (0 : ℝ) 1,
      IsSegmentStripMap δ (stripSegmentStraightening (G 1) segmentProfile ε s)) (t : ℝ) :
    IsSegmentStripMap δ
      (stripSegmentStraightening (G (jetTime t)) segmentProfile ε (straighteningTime t)) := by
  rcases eq_or_ne (straighteningTime t) 0 with h | h
  · rw [h, stripSegmentStraightening_zero]
    exact hG _ (jetTime_mem_Icc t)
  · rw [jetTime_eq_one_of_ne_zero h]
    exact hT _ (straighteningTime_mem_Icc t)

/-- **Normalizing a diffeomorphism of the strip near the segments `ℤ × [0, 1]`.** Let `h` be a
`C^(n + 1)` map of the plane, `n ≥ 1`, commuting with the deck translations
`(x, y) ↦ (x + k, y)`, fixing the segment `{0} × [0, 1]` pointwise, equal to the identity on the
collars `ℝ × [0, δ]` and `ℝ × [1 - δ, 1]` of the strip `ℝ × [0, 1]`, mapping the strip injectively
into itself with invertible differential at every point of the strip. For every `η > 0` there is a
family `H_t` of maps, jointly `C^n` in the time and the point, from `H_0 = h` to a map `H_1` equal
to the identity at the points `(x, y)` of the strip with `|x - round x| ≤ δ'`, for some `δ' > 0`,
such that every `H_t`, `t ∈ [0, 1]`, commutes with the deck translations, fixes the segment
`{0} × [0, 1]` and the collars pointwise, maps the strip and the square `[0, 1] × [0, 1]`
bijectively onto themselves, has invertible differential at every point of the strip, and agrees
with `h` at the points with `|x - round x| ≥ η`. In particular the restriction of `H_1` to the
square is the identity near the boundary of the square. -/
theorem exists_isotopy_eq_self_near_strip_segments_of_eq_self_on_collars {n : ℕ∞} (hn : 1 ≤ n)
    {h : ℝ × ℝ → ℝ × ℝ} (hh : ContDiff ℝ (n + 1) h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) {δ : ℝ} (hδ : 0 < δ)
    (hcollar : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → h p = p)
    (hmaps : MapsTo h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn h (univ ×ˢ Icc 0 1))
    (hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ h p).IsInvertible) {η : ℝ} (hη : 0 < η) :
    ∃ (H : ℝ → ℝ × ℝ → ℝ × ℝ) (δ' : ℝ), 0 < δ' ∧ (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2) ∧
      H 0 = h ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∀ (p : ℝ × ℝ) (k : ℤ), H t (p + ((k : ℝ), 0)) = H t p + ((k : ℝ), 0)) ∧
        (∀ y ∈ Icc (0 : ℝ) 1, H t (0, y) = (0, y)) ∧
        (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → H t p = p) ∧
        BijOn (H t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) ∧
        BijOn (H t) (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) ∧
        (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (H t) p).IsInvertible) ∧
        ∀ p : ℝ × ℝ, η ≤ |p.1 - round p.1| → H t p = h p) ∧
      ∀ p ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)), |p.1 - round p.1| ≤ δ' → H 1 p = p := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le hn1).ne'
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  have hh' : ContDiff ℝ n h := hh.of_le le_self_add
  have hhs : IsSegmentStripMap δ h := ⟨hper, hseg, hcollar, hmaps, hinj, hinv⟩
  -- First remove the jet of `h` along the segment, then straighten `h ∘ K_1` near the segments.
  obtain ⟨K, hKc, hK0, hK, hjet⟩ := exists_isSegmentStripMap_jetCorrection hn hh hδ hhs hη
  have hG (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : IsSegmentStripMap δ (h ∘ K s) :=
    hhs.comp (hK s hs).1 hhd ((contDiff_slice hKc s).differentiable hn0)
  have hGc : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ (h ∘ K q.1) q.2 := hh'.comp hKc
  obtain ⟨ε, hε, hεη, hε8, hT⟩ := exists_pos_forall_isSegmentStripMap_stripSegmentStraightening
    ((contDiff_slice (F := fun s ↦ h ∘ K s) hGc 1).of_le hn1) (hG 1 ⟨zero_le_one, le_rfl⟩) hjet hη
  have hHc : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ stripSegmentStraightening (h ∘ K (jetTime q.1))
      segmentProfile ε (straighteningTime q.1) q.2 :=
    contDiff_stripSegmentStraightening (F := fun t ↦ h ∘ K (jetTime t))
      (hGc.comp ((contDiff_jetTime.comp contDiff_fst).prodMk contDiff_snd))
      segmentProfile.contDiff contDiff_straighteningTime (fun _ ↦ segmentProfile_eq_zero) hε
      (by linarith)
  refine ⟨fun t ↦ stripSegmentStraightening (h ∘ K (jetTime t)) segmentProfile ε
    (straighteningTime t), ε, hε, hHc, ?_, fun t _ ↦ ?_, fun p _ hp ↦ ?_⟩
  · ext1 p
    simp [jetTime, straighteningTime, Real.smoothTransition.zero_of_nonpos, hK0]
  · have hs := isSegmentStripMap_stripSegmentStraightening_time hG hT t
    have hcont := (contDiff_slice (F := fun t ↦ stripSegmentStraightening (h ∘ K (jetTime t))
      segmentProfile ε (straighteningTime t)) hHc t).continuous
    have hbij := hs.bijOn hδ.le hcont
    refine ⟨hs.add_int, hs.mk_seg, hs.collar, hbij,
      bijOn_Icc_prod_Icc_of_add_int_of_bijOn hcont hs.add_int hs.mk_seg hbij, hs.isInvertible,
      fun p hp ↦ ?_⟩
    -- Far from the segments both stages leave `h` unchanged.
    beta_reduce
    rw [stripSegmentStraightening_of_eq_zero (segmentProfile_eq_zero (by
      rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]; linarith)), comp_apply,
      (hK _ (jetTime_mem_Icc t)).2 p hp]
  · -- At time `1` both stages are complete.
    have h₁ : jetTime 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h₂ : straighteningTime 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h₁, h₂]
    exact stripSegmentStraightening_one_of_eq_one (segmentProfile_eq_one (by
      rwa [abs_div, abs_of_pos hε, div_le_one hε]))

end TauCeti
