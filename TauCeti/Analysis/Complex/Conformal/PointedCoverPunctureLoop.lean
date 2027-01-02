/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cauchy.Homotopy
public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
public import TauCeti.Analysis.Contour.Winding.Number.Reparam
public import TauCeti.Analysis.Complex.Conformal.PointedCoverDeck
public import TauCeti.Analysis.Complex.Conformal.PointedCoverQuotient
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Loops around punctures and deck transformations

For a pointed cover `F : 𝔻 → Ω` of a plane domain with a puncture `s`, a small positively oriented
circle around `s` is not null-homotopic in `Ω` (its winding number about `s` is `1`, while a
null-homotopic loop has winding number `0`). Lifting this loop through the covering map gives a
deck transformation: if the lift did not return to its starting point, its endpoint determines a
nonidentity deck transformation. This is the first step in relating cusps of the deck group to
punctures of the base.
-/

public noncomputable section

open Set Topology Filter
open scoped ContDiff MatrixGroups Pointwise unitInterval

namespace TauCeti

namespace PointedCover

/-! ## The standard circular loop -/

/-- The positively oriented circle of centre `c` and radius `R`, parametrized by `[0, 1]`, as a
loop based at `c + R`. The definition is exposed so that its values can be computed in other
modules (`circleLoop_apply`). -/
@[expose] def circleLoop (c : ℂ) (R : ℝ) : Path (circleMap c R 0) (circleMap c R 0) where
  toFun t := circleMap c R (2 * Real.pi * (t : ℝ))
  continuous_toFun :=
    (continuous_circleMap c R).comp (continuous_const.mul continuous_subtypeVal)
  source' := by
    simp [circleMap]
  target' := by
    change circleMap c R (2 * Real.pi * (1 : ℝ)) = circleMap c R 0
    rw [show 2 * Real.pi * (1 : ℝ) = 0 + 2 * Real.pi by ring, periodic_circleMap]

/-- The circular loop is the parametrized circle, run through once. -/
theorem circleLoop_apply (c : ℂ) (R : ℝ) (t : unitInterval) :
    circleLoop c R t = circleMap c R (2 * Real.pi * (t : ℝ)) := rfl

/-- The winding number of the circular loop about its centre is `1`. -/
theorem windingNumber_circleLoop_extend (c : ℂ) {R : ℝ} (hR : 0 < R) :
    Contour.windingNumber (circleLoop c R).extend 0 1 c = 1 := by
  have hcongr : Contour.windingNumber (circleLoop c R).extend 0 1 c =
      Contour.windingNumber (fun t : ℝ => circleMap c R (2 * Real.pi * t)) 0 1 c := by
    refine Contour.windingNumber_congr_curve ?_
    intro t ht
    have htI : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [Set.uIoo] using ht
    rw [Path.extend_apply (circleLoop c R) (Set.Ioo_subset_Icc_self htI)]
    rfl
  rw [hcongr]
  have hfun : (fun t : ℝ => circleMap c R (2 * Real.pi * t)) =
      circleMap c R ∘ fun t : ℝ => 2 * Real.pi * t + 0 := by
    funext t
    simp
  rw [hfun, Contour.windingNumber_comp_mul_add (γ := circleMap c R) (a := 0) (b := 1)
    (z₀ := c) (r := 2 * Real.pi) (s := 0)]
  simpa using Contour.windingNumber_circleMap_eq_one_of_dist_lt (c := c) (w := c) (R := R)
    (by simpa using hR)

/-- The circular loop around a puncture is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_circleLoop_extend (c : ℂ) (R : ℝ) :
    AbsolutelyContinuousOnInterval (circleLoop c R).extend 0 1 := by
  have hsm : AbsolutelyContinuousOnInterval
      (fun t : ℝ => circleMap c R (2 * Real.pi * t)) 0 1 := by
    have hcd : ContDiff ℝ 1 (fun t : ℝ => circleMap c R (2 * Real.pi * t)) :=
      (contDiff_circleMap c R).comp (contDiff_const.mul contDiff_id)
    exact hcd.contDiffOn.absolutelyContinuousOnInterval
  refine hsm.congr fun t ht => ?_
  have htI : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc] using ht
  rw [Path.extend_apply (circleLoop c R) htI]
  rfl

/-- **A small circle around a puncture is not null-homotopic in the punctured domain.** -/
theorem circleLoop_not_nullhomotopic {Ω : Set ℂ} {c : ℂ} (hc : c ∉ Ω) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ φ : (circleLoop c R).Homotopy (Path.refl (circleMap c R 0)),
        ∀ st, φ st ∈ Ω := by
  rintro ⟨φ, hφ⟩
  have havoid : ∀ st, φ st ≠ c := fun st hst => hc (hst ▸ hφ st)
  have hzero : Contour.windingNumber (circleLoop c R).extend 0 1 c = 0 := by
    have h := absolutelyContinuousOnInterval_circleLoop_extend c R
    exact h.windingNumber_eq_zero_of_pathHomotopy_refl φ havoid
  have hone := windingNumber_circleLoop_extend c hR
  rw [hone] at hzero
  exact one_ne_zero hzero

/-- The circular loop around `c`, viewed as a loop in the domain `Ω` when the whole circle lies in
`Ω`. -/
noncomputable def circleLoopIn {Ω : Set ℂ} {c : ℂ} (R : ℝ)
    (hbase : circleMap c R 0 ∈ Ω) (hp : ∀ t, circleLoop c R t ∈ Ω) :
    Path (⟨circleMap c R 0, hbase⟩ : Ω) (⟨circleMap c R 0, hbase⟩ : Ω) where
  toFun t := ⟨circleLoop c R t, hp t⟩
  source' := by
    apply Subtype.ext
    exact (circleLoop c R).source
  target' := by
    apply Subtype.ext
    exact (circleLoop c R).target

/-- **The circular loop around a puncture, viewed in `Ω`, is not null-homotopic.** This turns
`circleLoop_not_nullhomotopic` into the loop hypothesis used for the lift theorems below. -/
theorem circleLoopIn_not_homotopic_refl {Ω : Set ℂ} {c : ℂ} (hc : c ∉ Ω) {R : ℝ} (hR : 0 < R)
    (hbase : circleMap c R 0 ∈ Ω) (hp : ∀ t, circleLoop c R t ∈ Ω) :
    ¬ (circleLoopIn R hbase hp).Homotopic
        (Path.refl (⟨circleMap c R 0, hbase⟩ : Ω)) := by
  rintro ⟨H⟩
  let H' : (circleLoop c R).Homotopy (Path.refl (circleMap c R 0)) :=
    { toFun := fun st => ((H st : Ω) : ℂ)
      continuous_toFun := continuous_subtypeVal.comp H.continuous
      map_zero_left := fun t => congrArg (fun z : Ω => (z : ℂ)) (H.map_zero_left t)
      map_one_left := fun t => by simp
      prop' := fun t x hx => congrArg (fun z : Ω => (z : ℂ)) (H.prop' t x hx) }
  exact circleLoop_not_nullhomotopic hc hR ⟨H', fun st => (H st).property⟩

/-! ## The lift of a loop as a deck transformation -/

variable {Ω : Set ℂ} {a : ℂ} (F : PointedCover Ω a)

/-- **Lifting a loop through the pointed cover gives a deck transformation** carrying the chosen
lift of the base point to the endpoint of the lifted path. -/
theorem exists_deckSubgroup_smul_eq_liftPath_end {x : Ω} {z0 : Complex.UnitDisc}
    (hz0 : F.coverMap z0 = x) (p : Path x x) :
    ∃ g : deckSubgroup F,
      (((g : deckSubgroup F) : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z0 =
        (F.isCoveringMap_coverMap.liftPath p.toContinuousMap z0
          (by simp [hz0])) 1 := by
  let h0 : p.toContinuousMap 0 = F.coverMap z0 := by simp [hz0]
  let l := (F.isCoveringMap_coverMap).liftPath p.toContinuousMap z0 h0
  have hl1 : F.coverMap (l 1) = F.coverMap z0 := by
    have h1 : F.coverMap (l 1) = p 1 := by
      have := congrFun
        ((F.isCoveringMap_coverMap).liftPath_lifts p.toContinuousMap z0 h0)
        (1 : I)
      simpa [l] using this
    exact h1.trans (p.target.trans hz0.symm)
  have hxy : F.toFun (z0 : ℂ) = F.toFun (l 1 : ℂ) := by
    simpa using congrArg Subtype.val hl1.symm
  obtain ⟨g, hg⟩ := F.exists_deckSubgroup_smul_eq hxy
  exact ⟨g, by simpa [l] using hg⟩

/-- **A non-null-homotopic loop lifts to a different point.** If the lift of a loop returned to its
starting point, contracting it in the simply connected unit disc would give a null-homotopy of the
loop in `Ω` (and hence in the base). -/
theorem liftPath_end_ne_of_not_nullhomotopic {x : Ω} {z0 : Complex.UnitDisc}
    (hz0 : F.coverMap z0 = x) {p : Path x x}
    (hnot : ¬ p.Homotopic (Path.refl x)) :
    (F.isCoveringMap_coverMap.liftPath p.toContinuousMap z0
      (by simp [hz0])) 1 ≠ z0 := by
  intro h1
  let h0 : p.toContinuousMap 0 = F.coverMap z0 := by simp [hz0]
  let l := (F.isCoveringMap_coverMap).liftPath p.toContinuousMap z0 h0
  have hl0 : l 0 = z0 := (F.isCoveringMap_coverMap).liftPath_zero p.toContinuousMap z0 h0
  have hl1 : l 1 = z0 := by simpa [l] using h1
  let lpath : Path z0 z0 := ⟨l, hl0, hl1⟩
  let Fcont : C(Complex.UnitDisc, Ω) := ⟨F.coverMap, F.isCoveringMap_coverMap.continuous⟩
  have hhom : Path.Homotopic lpath (Path.refl z0) :=
    SimplyConnectedSpace.paths_homotopic lpath (Path.refl z0)
  obtain ⟨H⟩ := hhom
  have hmap_path : (lpath.map Fcont.continuous).cast hz0.symm hz0.symm = p := by
    ext t
    have hlift : F.coverMap (l t) = p t := by
      have := congrFun
        ((F.isCoveringMap_coverMap).liftPath_lifts p.toContinuousMap z0 h0) t
      simpa [l] using this
    have hcoe : ((F.coverMap (l t) : Ω) : ℂ) = ((p t : Ω) : ℂ) :=
      congrArg Subtype.val hlift
    rw [coe_coverMap] at hcoe
    simpa [lpath, Fcont, l, Path.cast] using hcoe
  have hrefl : ((Path.refl z0).map Fcont.continuous).cast hz0.symm hz0.symm = Path.refl x := by
    ext t
    simp [Fcont, hz0]
  have Hcast : ((lpath.map Fcont.continuous).cast hz0.symm hz0.symm).Homotopy
      (((Path.refl z0).map Fcont.continuous).cast hz0.symm hz0.symm) :=
    Path.Homotopy.pathCast (H.map Fcont) hz0.symm hz0.symm
  have Hmap : p.Homotopy (Path.refl x) := by
    rw [← hmap_path, ← hrefl]
    exact Hcast
  exact hnot ⟨Hmap⟩

/-- For a non-null-homotopic loop based at `x` and a lift `z0` of `x`, the endpoint of the lifted
path determines a nonidentity deck transformation carrying `z0` to that endpoint. -/
theorem exists_ne_one_deckSubgroup_of_liftPath_end_ne {x : Ω} {z0 : Complex.UnitDisc}
    (hz0 : F.coverMap z0 = x) {p : Path x x}
    (hnot : ¬ p.Homotopic (Path.refl x)) :
    ∃ g : deckSubgroup F, g ≠ 1 ∧
      (((g : deckSubgroup F) : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z0 =
        (F.isCoveringMap_coverMap.liftPath p.toContinuousMap z0
          (by simp [hz0])) 1 := by
  obtain ⟨g, hg⟩ := F.exists_deckSubgroup_smul_eq_liftPath_end hz0 p
  have hne : (F.isCoveringMap_coverMap.liftPath p.toContinuousMap z0
      (by simp [hz0])) 1 ≠ z0 :=
    F.liftPath_end_ne_of_not_nullhomotopic hz0 hnot
  refine ⟨g, ?_, hg⟩
  intro hg1
  apply hne
  rw [← hg, hg1]
  simp

/-- If a loop stays in `V`, its lift starting at `z0` ends in the connected component of `F⁻¹(V)`
containing `z0`. -/
private lemma liftPath_end_mem_connectedComponentIn {V : Set Ω} {x : Ω}
    {z0 : Complex.UnitDisc} (hz0 : F.coverMap z0 = x) {p : Path x x} (hpV : ∀ t, p t ∈ V) :
    (F.isCoveringMap_coverMap.liftPath p.toContinuousMap z0 (by simp [hz0])) 1 ∈
      connectedComponentIn (F.coverMap ⁻¹' V) z0 := by
  let h0 : p.toContinuousMap 0 = F.coverMap z0 := by simp [hz0]
  let l := (F.isCoveringMap_coverMap).liftPath p.toContinuousMap z0 h0
  let C := connectedComponentIn (F.coverMap ⁻¹' V) z0
  have hlimg : l '' Set.univ ⊆ F.coverMap ⁻¹' V := by
    rintro _ ⟨t, -, rfl⟩
    change F.coverMap (l t) ∈ V
    have hlt : F.coverMap (l t) = p t := by
      have := congrFun
        ((F.isCoveringMap_coverMap).liftPath_lifts p.toContinuousMap z0 h0) t
      simpa [l] using this
    rw [hlt]
    exact hpV t
  have hl1C : l 1 ∈ C := by
    have hpre : IsPreconnected (l '' Set.univ) :=
      isPreconnected_univ.image l l.continuous.continuousOn
    have hz0_img : z0 ∈ l '' Set.univ := by
      rw [← (F.isCoveringMap_coverMap).liftPath_zero p.toContinuousMap z0 h0]
      exact mem_image_of_mem l (mem_univ 0)
    exact (hpre.subset_connectedComponentIn hz0_img hlimg) (mem_image_of_mem l (mem_univ 1))
  simpa [l, C] using hl1C

/-- **The lifted deck transformation preserves the component over a punctured neighbourhood.**
If a loop `p` stays in an open set `V ⊆ Ω`, its lift starting at `z0` lies in the connected
component `C` of `F⁻¹(V)` containing `z0`. The deck transformation `g` produced by the lifted loop
carries `z0` to the lifted endpoint in `C`, and therefore maps `C` to itself. -/
theorem exists_ne_one_deckSubgroup_mapsTo_connectedComponentIn
    {V : Set Ω} {x : Ω} (hxV : x ∈ V) {z0 : Complex.UnitDisc}
    (hz0 : F.coverMap z0 = x) {p : Path x x} (hpV : ∀ t, p t ∈ V)
    (hnot : ¬ p.Homotopic (Path.refl x)) :
    ∃ g : deckSubgroup F, g ≠ 1 ∧
      (((g : deckSubgroup F) : unitDiscAut) • z0) =
        (F.isCoveringMap_coverMap.liftPath p.toContinuousMap z0
          (by simp [hz0])) 1 ∧
      MapsTo (fun z : Complex.UnitDisc => ((g : deckSubgroup F) : unitDiscAut) • z)
        (connectedComponentIn (F.coverMap ⁻¹' V) z0)
        (connectedComponentIn (F.coverMap ⁻¹' V) z0) := by
  let h0 : p.toContinuousMap 0 = F.coverMap z0 := by simp [hz0]
  let l := (F.isCoveringMap_coverMap).liftPath p.toContinuousMap z0 h0
  let C := connectedComponentIn (F.coverMap ⁻¹' V) z0
  have hz0pre : z0 ∈ F.coverMap ⁻¹' V := by
    change F.coverMap z0 ∈ V
    rw [hz0]
    exact hxV
  have hz0C : z0 ∈ C := mem_connectedComponentIn hz0pre
  have hl1C : l 1 ∈ C := liftPath_end_mem_connectedComponentIn F hz0 hpV
  obtain ⟨g, hgne, hgz⟩ := F.exists_ne_one_deckSubgroup_of_liftPath_end_ne hz0 hnot
  let gS : unitDiscAut := (g : deckSubgroup F)
  have hgz_smul : gS • z0 = l 1 := by
    simpa [gS, l, Subgroup.smul_def] using hgz
  have hgzC : gS • z0 ∈ C := by
    rw [hgz_smul]
    exact hl1C
  refine ⟨g, hgne, by simpa [gS] using hgz_smul, ?_⟩
  intro z hz
  have hpre : IsPreconnected ((fun w : Complex.UnitDisc => gS • w) '' C) :=
    (isPreconnected_connectedComponentIn.image (fun w : Complex.UnitDisc => gS • w)
      (continuous_const_smul gS).continuousOn)
  have hsub_pre : (fun w : Complex.UnitDisc => gS • w) '' C ⊆ F.coverMap ⁻¹' V := by
    rintro _ ⟨w, hw, rfl⟩
    change F.coverMap (gS • w) ∈ V
    have hwagree : F.coverMap (gS • w) = F.coverMap w := by
      apply Subtype.ext
      rw [coe_coverMap, coe_coverMap]
      have hfun := (mem_deckSubgroup_iff F (g : unitDiscAut)).mp g.property w
      simpa [gS, Subgroup.smul_def] using hfun
    rw [hwagree]
    simpa using connectedComponentIn_subset (F.coverMap ⁻¹' V) z0 hw
  have hmapC : (fun w : Complex.UnitDisc => gS • w) '' C ⊆
      connectedComponentIn (F.coverMap ⁻¹' V) (gS • z0) :=
    hpre.subset_connectedComponentIn (mem_image_of_mem _ hz0C) hsub_pre
  have hCeq : C = connectedComponentIn (F.coverMap ⁻¹' V) (gS • z0) :=
    connectedComponentIn_eq hgzC
  have hmem : gS • z ∈ connectedComponentIn (F.coverMap ⁻¹' V) (gS • z0) :=
    hmapC ⟨z, hz, rfl⟩
  rw [← hCeq] at hmem
  exact hmem

end PointedCover

end TauCeti
