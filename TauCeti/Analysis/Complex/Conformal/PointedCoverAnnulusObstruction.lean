/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cauchy.Homotopy
public import TauCeti.Analysis.Contour.Primitive
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Order.IntermediateValue

/-!
# An annulus obstruction for the punctured disc

Let `U ⊆ ℂ` be an open set contained in a finite round annulus `{r < ‖w‖ < R}` (`0 < r`), and
suppose `U` is the image of the punctured unit disc `𝔻 \ {0}` under a biholomorphism
`φ : ℂ → ℂ` (with inverse `ψ` on `U`). Then every loop in `U` has winding number `0` about `0`.

Indeed, `φ` is bounded near `0`, hence extends holomorphically across `0` to a map `Φ` on the unit
disk. Since `U` is bounded away from `0`, `Φ(0) ≠ 0`, so `Φ` is nonvanishing on the disk. A loop
in `U` lifts through `ψ` to a loop in the disk; the disk is contractible, so that lifted loop is
null-homotopic in the disk, and applying `Φ` gives a null-homotopy in `ℂ \ {0}`. Hence the winding
number about `0` vanishes.

Consequently, a loop in `U` with nonzero winding about `0` cannot exist. This is the elementary
obstruction needed to rule out a bounded-height invariant component over a punctured disc.
-/

public noncomputable section

open Set Topology Filter
open scoped unitInterval

namespace TauCeti

namespace PointedCover

/-- A removable extension of a map into `U ⊆ {r < ‖w‖ < R}` (`0 < r`) is nonvanishing on the unit
disc. -/
private lemma removable_extension_nonvanishing {r R : ℝ} (hr : 0 < r)
    {U : Set ℂ} (hU : U ⊆ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R})
    {φ : ℂ → ℂ} (hφU : MapsTo φ (Metric.ball (0 : ℂ) 1 \ {0}) U)
    {Φ : ℂ → ℂ} (hΦd : DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) 1))
    (hΦφ : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, Φ z = φ z) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, Φ z ≠ 0 := by
  let B : Set ℂ := Metric.ball (0 : ℂ) 1
  let Dstar : Set ℂ := B \ {0}
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    by_contra h0
    have h0eq : Φ 0 = 0 := by simpa using h0
    have hcont : ContinuousAt Φ 0 :=
      (hΦd.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt
    have hlim : Tendsto Φ (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      have hcont' : Tendsto Φ (𝓝 (0 : ℂ)) (𝓝 (Φ 0)) := hcont
      rwa [h0eq] at hcont'
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ‖Φ z‖ < r := by
      have h := hlim (Metric.ball_mem_nhds (0 : ℂ) hr)
      rw [Filter.mem_map] at h
      filter_upwards [h] with z hz
      simpa [Metric.mem_ball, dist_zero_right] using hz
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hev
    let t : ℝ := min (1 / 2) (δ / 2)
    have htpos : 0 < t := lt_min (by norm_num) (half_pos hδpos)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z' : ℂ := (t : ℂ)
    have hz'D : z' ∈ Dstar := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos htpos]
        exact ht1
      · simp [z', htpos.ne']
    have hdist : dist z' 0 < δ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
      have htδ : t ≤ δ / 2 := min_le_right _ _
      linarith
    have hlt : ‖Φ z'‖ < r := hδ hdist
    have hz'U : φ z' ∈ U := hφU hz'D
    have hz'Φ : Φ z' = φ z' := hΦφ z' hz'D
    have hgt : r < ‖φ z'‖ := (hU hz'U).1
    rw [hz'Φ] at hlt
    linarith
  · have hzD : z ∈ Dstar := ⟨hz, hz0⟩
    have hzU : φ z ∈ U := hφU hzD
    rw [hΦφ z hzD]
    exact norm_pos_iff.mp (hr.trans (hU hzU).1)

/-- The removable extension of a bounded holomorphic map on the punctured unit disc,
together with the facts that it agrees with the original map off `0` and is nonvanishing. -/
private theorem exists_removable_extension
    {r R : ℝ} (hr : 0 < r) {U : Set ℂ} (hU : U ⊆ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R})
    {φ : ℂ → ℂ} (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1 \ {0}))
    (hφU : MapsTo φ (Metric.ball (0 : ℂ) 1 \ {0}) U) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, Φ z = φ z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Φ z ≠ 0) := by
  let B : Set ℂ := Metric.ball (0 : ℂ) 1
  let Dstar : Set ℂ := B \ {0}
  have hbdd : BddAbove (norm ∘ φ '' Dstar) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hU (hφU hz)).2.le
  let Φ : ℂ → ℂ := Function.update φ 0 (limUnder (𝓝[≠] 0) φ)
  have hΦd : DifferentiableOn ℂ Φ B := by
    have hball : B ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
    have hd : DifferentiableOn ℂ φ (B \ {0}) := hφd
    simpa [Φ] using Complex.differentiableOn_update_limUnder_of_bddAbove hball hd hbdd
  have hΦφ : ∀ z ∈ Dstar, Φ z = φ z := by
    intro z hz
    exact Function.update_of_ne hz.2 (limUnder (𝓝[≠] 0) φ) φ
  have hΦnonvan : ∀ z ∈ B, Φ z ≠ 0 := by
    simpa [B] using removable_extension_nonvanishing hr hU hφU hΦd hΦφ
  exact ⟨Φ, hΦd, hΦφ, hΦnonvan⟩

/-- A loop in `U` lifts to a loop in the unit disc through a continuous inverse `ψ`. -/
private theorem exists_liftPath
    {U : Set ℂ} {ψ : ℂ → ℂ} (hψcont : ContinuousOn ψ U)
    (hψmem : MapsTo ψ U (Metric.ball (0 : ℂ) 1 \ {0}))
    {x : ℂ} {p : Path x x} (hpU : ∀ t, p t ∈ U) :
    ∃ (z0 : Metric.ball (0 : ℂ) 1) (pLift : Path z0 z0),
      (z0 : ℂ) = ψ x ∧ ∀ t, (pLift t : ℂ) = ψ (p t) := by
  have hxU : x ∈ U := by simpa [p.source] using hpU 0
  have hψp_cont : Continuous (fun t : I => ψ (p t)) :=
    hψcont.comp_continuous p.continuous (fun t => hpU t)
  let z0 : Metric.ball (0 : ℂ) 1 := ⟨ψ x, (hψmem hxU).1⟩
  let pLift : Path z0 z0 :=
    { toFun := fun t : I => ⟨ψ (p t), (hψmem (hpU t)).1⟩
      continuous_toFun := hψp_cont.subtype_mk (fun t => (hψmem (hpU t)).1)
      source' := by
        apply Subtype.ext
        change ψ (p 0) = ψ x
        rw [p.source]
      target' := by
        apply Subtype.ext
        change ψ (p 1) = ψ x
        rw [p.target] }
  exact ⟨z0, pLift, rfl, fun t => rfl⟩

/-- **No biholomorphic punctured disc inside a finite round annulus can carry a winding loop.**
If `U ⊆ {r < ‖w‖ < R}` with `r > 0`, `φ` is holomorphic on the punctured unit disc and maps it
into `U`, and `ψ` is a continuous inverse on `U` taking values in the punctured disc, then a loop
in `U` cannot have nonzero winding number about `0`. -/
theorem not_biholo_puncturedDisc_to_annulus_subset
    {r R : ℝ} (hr : 0 < r) (_hR : r < R)
    {U : Set ℂ} (hU : U ⊆ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R})
    {φ ψ : ℂ → ℂ}
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1 \ {0}))
    (hφU : MapsTo φ (Metric.ball (0 : ℂ) 1 \ {0}) U)
    (hψcont : ContinuousOn ψ U)
    (hψmem : MapsTo ψ U (Metric.ball (0 : ℂ) 1 \ {0}))
    (hψφ : ∀ w ∈ U, φ (ψ w) = w)
    {x : ℂ} (p : Path x x) (hpU : ∀ t, p t ∈ U)
    (hpac : AbsolutelyContinuousOnInterval p.extend 0 1)
    (hwind : Contour.windingNumber p.extend 0 1 0 ≠ 0) : False := by
  let B : Set ℂ := Metric.ball (0 : ℂ) 1
  obtain ⟨Φ, hΦd, hΦφ, hΦnonvan⟩ := exists_removable_extension hr hU hφd hφU
  -- lift the loop through ψ to the disk
  have hxU : x ∈ U := by
    simpa [p.source] using hpU 0
  obtain ⟨z0, pLift, hz0, hpLift⟩ := exists_liftPath hψcont hψmem hpU
  have : ContractibleSpace B :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self one_pos⟩
  have hhom : Path.Homotopic pLift (Path.refl z0) :=
    SimplyConnectedSpace.paths_homotopic pLift (Path.refl z0)
  obtain ⟨H⟩ := hhom
  let ΦB : C(B, ℂ) := ⟨Set.domRestrict B Φ, hΦd.continuousOn.domRestrict⟩
  have hΦz0 : ΦB z0 = x := by
    change Φ (z0 : ℂ) = x
    rw [hz0, hΦφ _ (hψmem hxU), hψφ x hxU]
  have hmap_p : (pLift.map ΦB.continuous).cast hΦz0.symm hΦz0.symm = p := by
    ext t
    change Φ (pLift t : ℂ) = p t
    rw [hpLift t, hΦφ _ (hψmem (hpU t)), hψφ (p t) (hpU t)]
  have hmap_refl : ((Path.refl z0).map ΦB.continuous).cast hΦz0.symm hΦz0.symm =
      Path.refl x := by
    ext t
    change Φ (z0 : ℂ) = x
    rw [hz0, hΦφ _ (hψmem hxU), hψφ x hxU]
  let Hcast0 : ((pLift.map ΦB.continuous).cast hΦz0.symm hΦz0.symm).Homotopy
      (((Path.refl z0).map ΦB.continuous).cast hΦz0.symm hΦz0.symm) :=
    Path.Homotopy.pathCast (H.map ΦB) hΦz0.symm hΦz0.symm
  let Hcast : p.Homotopy (Path.refl x) :=
    Path.Homotopy.cast Hcast0 hmap_p hmap_refl
  have havoid : ∀ st : I × I, Hcast st ≠ 0 := by
    intro st
    have hval : Hcast st = ΦB (H st) := by
      dsimp only [Hcast, Hcast0, Path.Homotopy.cast, Path.Homotopy.pathCast,
        Path.Homotopy.map, ContinuousMap.HomotopyRel.cast, ContinuousMap.Homotopy.cast]
      change (⇑ΦB ∘ ⇑H) st = ΦB (H st)
      rfl
    rw [hval]
    exact hΦnonvan (H st).val (H st).property
  have hzero : Contour.windingNumber p.extend 0 1 0 = 0 :=
    hpac.windingNumber_eq_zero_of_pathHomotopy_refl Hcast havoid
  exact hwind hzero

/-- **Two continuous logarithms of the same loop differ by a constant.** If `u` and `w` are
continuous complex functions on `[0, 1]` with the same exponential and `w 1 = w 0`, then
`u 1 - u 0 = 0`. -/
theorem sub_eq_zero_of_continuous_exp_eq {u w : I → ℂ} (hu : Continuous u) (hw : Continuous w)
    (hexp : ∀ t, Complex.exp (u t) = Complex.exp (w t)) (hw10 : w 1 = w 0) :
    u 1 - u 0 = 0 := by
  let c : ℂ := 2 * Real.pi * Complex.I
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp 0)
  have hkexp : Complex.exp (k * c) = 1 := Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩
  let g₁ : I → ℂ := fun t => u t
  let g₂ : I → ℂ := fun t => w t + k * c
  have hcomp : (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ∘ g₁ =
      (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ∘ g₂ := by
    funext t
    apply Subtype.ext
    simp [g₁, g₂, hexp t, Complex.exp_add, hkexp]
  have h0 : g₁ 0 = g₂ 0 := by
    simpa [g₁, g₂, c] using hk
  have hEq := Complex.isCoveringMap_exp.eq_of_comp_eq hu (hw.add continuous_const) hcomp 0 h0
  have h1 : u 1 = w 1 + k * c := by simpa [g₁, g₂] using congrFun hEq 1
  have h0' : u 0 = w 0 + k * c := by simpa [g₁, g₂] using congrFun hEq 0
  rw [h1, h0', hw10]
  ring

/-! ## A continuous-argument version -/

/-- **Continuous-argument form of the annulus obstruction.** If `p` is a continuous loop in
`U ⊆ {r < ‖w‖ < R}` (`r > 0`) with a continuous complex argument lift `u` (`exp (u t) = p t`)
whose total change is nonzero, then `U` cannot carry a biholomorphic model of the punctured unit
disc. This version does not require `p` to be absolutely continuous or to have a winding number;
the argument lift alone suffices. -/
theorem not_biholo_puncturedDisc_to_annulus_subset_of_ne_zero
    {r R : ℝ} (hr : 0 < r) (_hR : r < R)
    {U : Set ℂ} (hU : U ⊆ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R})
    {φ ψ : ℂ → ℂ}
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1 \ {0}))
    (hφU : MapsTo φ (Metric.ball (0 : ℂ) 1 \ {0}) U)
    (hψcont : ContinuousOn ψ U)
    (hψmem : MapsTo ψ U (Metric.ball (0 : ℂ) 1 \ {0}))
    (hψφ : ∀ w ∈ U, φ (ψ w) = w)
    {x : ℂ} (p : Path x x) (hpU : ∀ t, p t ∈ U)
    {u : I → ℂ} (hucont : Continuous u)
    (huexp : ∀ t, Complex.exp (u t) = p t)
    (hudiff : u 1 - u 0 ≠ 0) : False := by
  let B : Set ℂ := Metric.ball (0 : ℂ) 1
  obtain ⟨Φ, hΦd, hΦφ, hΦnonvan⟩ := exists_removable_extension hr hU hφd hφU
  -- a holomorphic logarithm of `Φ` on the disk
  have hexact : Complex.IsExactOn (logDeriv Φ) B := by
    refine TauCeti.Contour.isExactOn_of_starConvex (x := (0 : ℂ)) Metric.isOpen_ball ?_ ?_
    · simpa [B] using
        ((convex_ball (0 : ℂ) 1).starConvex (Metric.mem_ball_self one_pos))
    · intro z hz
      have hzB : z ∈ B := hz
      have hzd : DifferentiableAt ℂ Φ z :=
        (hΦd z hzB).differentiableAt (Metric.isOpen_ball.mem_nhds hzB)
      have hderivd : DifferentiableAt ℂ (deriv Φ) z :=
        (hΦd.deriv Metric.isOpen_ball z hzB).differentiableAt
          (Metric.isOpen_ball.mem_nhds hzB)
      have hdiv : DifferentiableAt ℂ (fun w => deriv Φ w / Φ w) z :=
        hderivd.div hzd (hΦnonvan z hzB)
      have heq : logDeriv Φ = fun w => deriv Φ w / Φ w := by
        funext w
        rw [logDeriv_apply]
      rw [heq]
      exact hdiv.differentiableWithinAt
  obtain ⟨L, hLd, hLeq⟩ :=
    TauCeti.Contour.exists_differentiableOn_eqOn_exp_comp_of_isExactOn
      (U := B) Metric.isOpen_ball hΦd (by
        rintro ⟨z, hz, h0⟩
        exact hΦnonvan z hz h0) hexact
  -- lift the loop through ψ into the disk, then through `L`
  obtain ⟨_, pLift, _, hpLift⟩ := exists_liftPath hψcont hψmem hpU
  let w : I → ℂ := fun t => L (pLift t)
  have hpLiftC : Continuous (fun t : I => ((pLift t : B) : ℂ)) :=
    continuous_subtypeVal.comp pLift.continuous
  have hwcont : Continuous w :=
    hLd.continuousOn.comp_continuous hpLiftC (fun t => (pLift t).property)
  have hwexp : ∀ t, Complex.exp (w t) = p t := by
    intro t
    have h := hLeq (pLift t).property
    have hΦp : Φ (pLift t).val = p t := by
      rw [hpLift t, hΦφ _ (hψmem (hpU t)), hψφ (p t) (hpU t)]
    simpa [w, hΦp] using h
  have hw10 : w 1 = w 0 := by
    have h10 : pLift 1 = pLift 0 := by rw [pLift.target, pLift.source]
    simp [w, h10]
  have hzero : u 1 - u 0 = 0 :=
    sub_eq_zero_of_continuous_exp_eq hucont hwcont (fun t => by rw [huexp t, hwexp t]) hw10
  exact hudiff hzero

/-- **Continuous-argument form of the annulus obstruction, for a total change of `2πi`.** This is
`not_biholo_puncturedDisc_to_annulus_subset_of_ne_zero` specialized to an argument lift whose
total change is one full turn. -/
theorem not_biholo_puncturedDisc_to_annulus_subset_of_arg
    {r R : ℝ} (hr : 0 < r) (_hR : r < R)
    {U : Set ℂ} (hU : U ⊆ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R})
    {φ ψ : ℂ → ℂ}
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1 \ {0}))
    (hφU : MapsTo φ (Metric.ball (0 : ℂ) 1 \ {0}) U)
    (hψcont : ContinuousOn ψ U)
    (hψmem : MapsTo ψ U (Metric.ball (0 : ℂ) 1 \ {0}))
    (hψφ : ∀ w ∈ U, φ (ψ w) = w)
    {x : ℂ} (p : Path x x) (hpU : ∀ t, p t ∈ U)
    {u : I → ℂ} (hucont : Continuous u)
    (huexp : ∀ t, Complex.exp (u t) = p t)
    (hudiff : u 1 - u 0 = 2 * Real.pi * Complex.I) : False :=
  not_biholo_puncturedDisc_to_annulus_subset_of_ne_zero hr _hR hU hφd hφU hψcont hψmem hψφ p hpU
    hucont huexp (by rw [hudiff]; exact Complex.two_pi_I_ne_zero)

end PointedCover

end TauCeti
