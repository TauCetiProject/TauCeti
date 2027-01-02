/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.Plumbing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# The plumbed sphere and its two charts

Plumbing the output end of a second pair of pants into the end `q ≠ ∞` of a first one, with neck
length `L`, gives the plumbed sphere `ℂ ∖ {c_q, ψ_L(1), c_r}`, in the real coordinates `ℝ × ℝ ≃ ℂ`
the set `movingEndsDomain ![c_q, ψ_L(1), c_r]`, where `ψ_L` is the plumbing map
(`TauCeti.ThricePuncturedSphere.Puncture.plumbingMap`) and `r` is the other input end. It has two
charts by the pair of pants `S = ℂ ∖ {0, 1}`: the identity on the receiving pair of pants, and the
plumbing map on the inserted one. This file describes which parts of the two pairs of pants these
charts cover, and how the heights along the glued ends correspond, and records the regularity of the
plumbed Floer data on the plumbed sphere.

## Main results

* `TauCeti.Floer.mem_movingEndsDomain_plumbingMap_of_fst_positiveEndCoord_le`,
  `TauCeti.Floer.realChart_plumbingMap_mem_movingEndsDomain`: the parts of the receiving and of the
  inserted pair of pants up to, respectively below, the height `L` of the glued ends lie in the
  plumbed sphere.
* `TauCeti.Floer.fst_positiveEndCoord_inf_realChart_sub_endCenter_div_plumbingFactor`: the heights
  of a point on the two glued ends add up to the neck length.
* `TauCeti.Floer.contDiffOn_fst_positiveEndCoord_lt_of_movingEndsDomain_plumbingMap`,
  `TauCeti.Floer.contDiffOn_comp_realChart_plumbingMap`: maps on the plumbed sphere, read in the
  two charts, keep their regularity below the neck length.
* `TauCeti.Floer.eventually_contDiffOn_fst_positiveEndCoord_lt_of_movingEndsDomain_plumbingMap`,
  `TauCeti.Floer.eventually_contDiffOn_comp_realChart_plumbingMap`: as the neck lengths tend to
  infinity, they are eventually regular below any fixed height of the glued ends.
* `TauCeti.Floer.contDiff_toContinuousLinearMap_of_eventually_contDiffOn_plumbed`: the end
  structure at the glued end is as regular as the almost complex structures on the plumbed spheres
  of long necks it is read off.
* `TauCeti.Floer.contDiffOn_uncurry_plumbedPerturbation_movingEndsDomain`: the plumbed perturbation
  is as regular as the Hamiltonians on the plumbed sphere.
* `TauCeti.SymplecticForm.continuousOn_floerConformalZerothOrder_plumbedPerturbation`: the zeroth
  order term of the plumbed Floer data is continuous on the plumbed sphere.
* `TauCeti.Floer.contDiffOn_toContinuousLinearMap_of_plumbed`,
  `TauCeti.SymplecticForm.tames_of_plumbed`: almost complex structures on the plumbed sphere glued
  from `Cⁿ`, respectively tame, ones on the two pairs of pants are `Cⁿ`, respectively tame.
-/

public section

open Filter Set Function
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart)

namespace TauCeti.Floer

variable {q r : Puncture}

section Charts

variable (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {L : ℝ} {z : ℝ × ℝ}
include hq hrq hr

/-- **The receiving part of the plumbed sphere.** A point of the receiving pair of pants whose
height on the end `q` is at most the neck length `L` lies in the plumbed sphere. -/
theorem mem_movingEndsDomain_plumbingMap_of_fst_positiveEndCoord_le
    (hz : z ∈ thricePuncturedSphereReal) (h : (positiveEndCoord q z).1 ≤ L) :
    z ∈ movingEndsDomain ![q.endCenter, q.plumbingMap L 1, r.endCenter] := by
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h
  exact (forall_ne_endCenter_plumbingMap_endCenter_iff hq hrq hr).2
    ⟨hz, q.ne_plumbingMap_one_of_re_endCoord_le h⟩

/-- **The inserted part of the plumbed sphere.** The plumbing map of neck length `L` sends a point
of the inserted pair of pants whose height on the end at `∞` is less than `L` into the plumbed
sphere. -/
theorem realChart_plumbingMap_mem_movingEndsDomain (hz : z ∈ thricePuncturedSphereReal)
    (h : (positiveEndCoord inf z).1 < L) :
    realChart (q.plumbingMap L) z ∈
      movingEndsDomain ![q.endCenter, q.plumbingMap L 1, r.endCenter] := by
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul] at h
  refine (forall_ne_endCenter_plumbingMap_endCenter_iff hq hrq hr).2 ?_
  rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart]
  exact mapsTo_plumbingMap hq ⟨mem_thricePuncturedSphereReal_iff.1 hz, by linarith⟩

end Charts

/-- The height on the end at `∞` of the inserted pair of pants and the height on the end `q` of the
receiving one add up to the neck length, away from the center of the end `q`. -/
theorem fst_positiveEndCoord_inf_realChart_sub_endCenter_div_plumbingFactor (hq : q ≠ inf) {L : ℝ}
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    (positiveEndCoord inf
      (realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor L) z)).1 =
        L - (positiveEndCoord q z).1 := by
  rw [fst_positiveEndCoord, fst_positiveEndCoord, endSign_inf, endSign_eq_one hq,
    equivRealProdCLM_symm_realChart, re_endCoord_inf_sub_endCenter_div q L hz]
  ring

/-! ### Regularity of maps on the plumbed sphere in the two charts -/

section Regularity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hq : q ≠ inf) (hrq : r ≠ q)
  (hr : r ≠ inf) {n : WithTop ℕ∞}
include hq hrq hr

/-- A map which is `Cⁿ` on the plumbed sphere is `Cⁿ` on the part of the receiving pair of pants
below any height of the end `q` which is at most the neck length. -/
theorem contDiffOn_fst_positiveEndCoord_lt_of_movingEndsDomain_plumbingMap {L a : ℝ}
    {w : ℝ × ℝ → V}
    (hw : ContDiffOn ℝ n w (movingEndsDomain ![q.endCenter, q.plumbingMap L 1, r.endCenter]))
    (ha : a ≤ L) :
    ContDiffOn ℝ n w (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Iio a) :=
  hw.mono fun _ hz ↦
    mem_movingEndsDomain_plumbingMap_of_fst_positiveEndCoord_le hq hrq hr hz.1 (hz.2.le.trans ha)

/-- A map which is `Cⁿ` on the plumbed sphere, read through the plumbing map, is `Cⁿ` on the part of
the inserted pair of pants below any height of the end at `∞` which is at most the neck length. -/
theorem contDiffOn_comp_realChart_plumbingMap {L a : ℝ} {w : ℝ × ℝ → V}
    (hw : ContDiffOn ℝ n w (movingEndsDomain ![q.endCenter, q.plumbingMap L 1, r.endCenter]))
    (ha : a ≤ L) :
    ContDiffOn ℝ n (w ∘ realChart (q.plumbingMap L))
      (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord inf z).1) ⁻¹' Iio a) :=
  hw.comp (contDiff_realChart_plumbingMap q L).contDiffOn fun _ hz ↦
    realChart_plumbingMap_mem_movingEndsDomain hq hrq hr hz.1 (hz.2.trans_le ha)

variable {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
  (hw : ∀ᶠ k in l, ContDiffOn ℝ n (w k)
    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
include hR hw

/-- As the neck lengths `2R_k` tend to infinity, `Cⁿ` maps on the plumbed spheres are eventually
`Cⁿ` on the part of the receiving pair of pants below a fixed height of the end `q`. -/
theorem eventually_contDiffOn_fst_positiveEndCoord_lt_of_movingEndsDomain_plumbingMap (a : ℝ) :
    ∀ᶠ k in l, ContDiffOn ℝ n (w k)
      (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Iio a) :=
  (hw.and (hR.eventually_ge_atTop (a / 2))).mono fun _ hk ↦
    contDiffOn_fst_positiveEndCoord_lt_of_movingEndsDomain_plumbingMap hq hrq hr hk.1
      (by linarith [hk.2])

/-- As the neck lengths `2R_k` tend to infinity, `Cⁿ` maps on the plumbed spheres, read through the
plumbing maps, are eventually `Cⁿ` on the part of the inserted pair of pants below a fixed height of
the end at `∞`. -/
theorem eventually_contDiffOn_comp_realChart_plumbingMap (a : ℝ) :
    ∀ᶠ k in l, ContDiffOn ℝ n (w k ∘ realChart (q.plumbingMap (2 * R k)))
      (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord inf z).1) ⁻¹' Iio a) :=
  (hw.and (hR.eventually_ge_atTop (a / 2))).mono fun _ hk ↦
    contDiffOn_comp_realChart_plumbingMap hq hrq hr hk.1 (by linarith [hk.2])

omit hR hw in
/-- **End structures read off structures on the plumbed spheres are as regular.** Let `J_R` be
almost complex structures on the plumbed spheres of neck lengths `2R` which are the structures `J_b`
of the receiving pair of pants up to the height `2R - 2` of the end `q`, and let `J_b` be the end
structure `J_e(t)` beyond the height `T` of that end. If `J_R(z, y)` is `Cⁿ` jointly in `(z, y)` for
large `R`, then `J_e` is `Cⁿ` jointly in `(t, y)`: at a fixed height of the end `q`, the structures
`J_R` of a long neck are the end structures. This is the counterpart on the plumbed spheres of
`TauCeti.Floer.contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq`. -/
theorem contDiff_toContinuousLinearMap_of_eventually_contDiffOn_plumbed [FiniteDimensional ℝ V]
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V} {Jb : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {T : ℝ}
    (hJ : ∀ᶠ R in atTop,
      ContDiffOn ℝ n (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
        (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] ×ˢ univ))
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2) :
    ContDiff ℝ n (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) := by
  obtain ⟨R, hR, hTR⟩ := (hJ.and (eventually_ge_atTop (max T 1 + 2))).exists
  have hT1 := le_max_right T 1
  have hs (t : ℝ) := fst_positiveEndCoord_positiveEndChart q (max T 1, t)
  refine contDiff_uncurry_of_comp_eq (χ := fun t ↦ positiveEndChart q (max T 1, t)) hR
    ((contDiff_positiveEndChart q n).comp (contDiff_const.prodMk contDiff_id)) (fun t ↦ ?_)
    fun t ↦ ?_
  · exact mem_movingEndsDomain_plumbingMap_of_fst_positiveEndCoord_le hq hrq hr
      (positiveEndChart_mem_thricePuncturedSphereReal (zero_lt_one.trans_le hT1))
      (by rw [hs]; linarith)
  · have h := hs t
    rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h
    rw [hJb R _ (by rw [h]; linarith), hJbe _ (le_max_left T 1)]

end Regularity

/-! ### Regularity of the plumbed Floer data -/

/-- In the real coordinates, the components of the plumbed perturbation of Hamiltonians of class
`C^n` are `C^n` on the sphere with the three moving input ends `c_q`, `ψ(1)` and `c_r`, times the
target. This is `TauCeti.Floer.contDiffOn_uncurry_plumbedPerturbation`, for the description of the
plumbed four-punctured sphere by the centers of its ends. -/
theorem contDiffOn_uncurry_plumbedPerturbation_movingEndsDomain {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ha Hb : Puncture → ℝ → V → ℝ} {n : ℕ∞} (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ n (uncurry (Ha p))) (hHbs : ∀ p, ContDiff ℝ n (uncurry (Hb p)))
    (hab : Hb q = Ha inf) {L : ℝ} (hL : 4 < L) (v : ℂ) :
    ContDiffOn ℝ n
      (uncurry fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x v)
      (movingEndsDomain ![q.endCenter, q.plumbingMap L 1, r.endCenter] ×ˢ univ) := by
  rw [movingEndsDomain, ← Puncture.plumbedCenters_def,
    setOf_forall_ne_endCenter_plumbingMap_endCenter hq hrq hr]
  exact contDiffOn_uncurry_plumbedPerturbation hq hHa hHb hHas hHbs hab hL v

/-! ### Structures glued on the plumbed sphere -/

section Glued

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {L : ℝ}
  {J Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V}

/-- **Structures glued from `Cⁿ` ones are `Cⁿ`.** If the structures on the plumbed sphere of neck
length `L > 4` are `J_b` on the receiving pair of pants up to the height `L - 2` of the end `q`, and
`J_a`, read through the plumbing map, on the inserted one up to the height `L - 2` of the end `∞`,
for `J_a` and `J_b` of class `Cⁿ`, then they are of class `Cⁿ`. -/
theorem contDiffOn_toContinuousLinearMap_of_plumbed {n : WithTop ℕ∞} (hq : q ≠ inf) (hL : 4 < L)
    (hJas : ContDiffOn ℝ n
      (fun p : (ℝ × ℝ) × V ↦ (Ja p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJbs : ContDiffOn ℝ n
      (fun p : (ℝ × ℝ) × V ↦ (Jb p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJa : ∀ w ∈ thricePuncturedSphereReal,
      2 - L ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap L) w) = Ja w)
    (hJb : ∀ z ∈ thricePuncturedSphereReal,
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L - 2 → J z = Jb z) :
    ContDiffOn ℝ n (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ({z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} ×ˢ univ) := by
  have hS := isOpen_thricePuncturedSphereReal.prod (isOpen_univ (X := V))
  rintro ⟨z, y⟩ ⟨hz, -⟩
  have hzS : z ∈ thricePuncturedSphereReal := mem_thricePuncturedSphereReal_iff.2 hz.1
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge (positiveEndCoord q z).1 (L - 2) with h | h
  · refine (hJbs.contDiffAt (hS.mem_nhds ⟨hzS, mem_univ y⟩)).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_fst_positiveEndCoord_lt q (L - 2)).preimage
      continuous_fst).mem_nhds ⟨hzS, h⟩] with p hp
    have hp' : (q.endCoord (Complex.equivRealProdCLM.symm p.1)).re < L - 2 := by
      simpa only [mem_preimage, mem_Iio, fst_positiveEndCoord, endSign_eq_one hq, one_mul] using
        hp.2
    rw [hJb p.1 hp.1 hp'.le]
  · -- Beyond the height `L - 2`, read the structures through the inverse of the plumbing map.
    set g : ℝ × ℝ → ℝ × ℝ := realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor L
    have hg : ContDiff ℝ n g := by
      rw [show g = _ from (funext fun z ↦ (q.inv_re_plumbingFactor_smul_add L z).symm)]
      exact (contDiff_const_smul _).add contDiff_const
    have hgz : g z ∈
        thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord inf z).1) ⁻¹' Iio (L - 2) := by
      refine ⟨(realChart_sub_endCenter_div_mem_thricePuncturedSphereReal_iff q L z).2
        ⟨ne_endCenter hz.1 q, hz.2⟩, ?_⟩
      rw [mem_preimage, mem_Iio, fst_positiveEndCoord_inf_realChart_sub_endCenter_div_plumbingFactor
        hq (ne_endCenter hz.1 q)]
      linarith
    refine ((hJas.contDiffAt (hS.mem_nhds ⟨hgz.1, mem_univ y⟩)).comp (z, y)
      ((hg.comp contDiff_fst).prodMk contDiff_snd).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_fst_positiveEndCoord_lt inf (L - 2)).preimage
      (hg.continuous.comp continuous_fst)).mem_nhds hgz] with p hp
    have hp' := hp.2
    rw [mem_preimage, mem_Iio, fst_positiveEndCoord, endSign_inf] at hp'
    have h := hJa _ hp.1 (by linarith)
    rw [comp_apply, rightInverse_realChart_plumbingMap] at h
    rw [h]
    rfl

end Glued

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

section Glued

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : SymplecticForm V} {B : Set V}
  {q : Puncture} {L : ℝ} {J Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V}

/-- **Structures glued from tame ones are tame.** If the structures on the plumbed sphere of neck
length `L > 4` are `J_b` on the receiving pair of pants up to the height `L - 2` of the end `q`, and
`J_a`, read through the plumbing map, on the inserted one up to the height `L - 2` of the end `∞`,
for `J_a` and `J_b` tamed by `ω` on `B`, then they are tamed by `ω` on `B`. -/
theorem tames_of_plumbed (hq : q ≠ inf) (hL : 4 < L)
    (hJat : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ B, ω.Tames (Ja z y))
    (hJbt : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ B, ω.Tames (Jb z y))
    (hJa : ∀ w ∈ thricePuncturedSphereReal,
      2 - L ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap L) w) = Ja w)
    (hJb : ∀ z ∈ thricePuncturedSphereReal,
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L - 2 → J z = Jb z) (z : ℝ × ℝ)
    (hz : (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1) (y : V) (hy : y ∈ B) :
    ω.Tames (J z y) := by
  have hz' : z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := hz
  rw [plumbedSphere_eq_union hq (by linarith)] at hz'
  obtain ⟨hzS, h⟩ | ⟨w, ⟨hwS, h⟩, rfl⟩ := hz'
  · rw [mem_ofPred_eq, endSign_eq_one hq, one_mul] at h
    rw [hJb z hzS (by linarith)]
    exact hJbt z hzS y hy
  · rw [mem_ofPred_eq, endSign_inf, neg_one_mul] at h
    rw [hJa w hwS (by linarith)]
    exact hJat w hwS y hy

end Glued

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {q r : Puncture} {Ha Hb : Puncture → ℝ → V → ℝ}

/-- The zeroth order term of the plumbed Floer data, read in the orthonormal frame of the metric, is
continuous on the plumbed sphere of neck length `L > 4`, for continuous almost complex structures
and Hamiltonians of class `C¹`. -/
theorem continuousOn_floerConformalZerothOrder_plumbedPerturbation (ω : SymplecticForm V)
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ 1 (uncurry (Ha p))) (hHbs : ∀ p, ContDiff ℝ 1 (uncurry (Hb p))) {L : ℝ}
    (hL : 4 < L) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (movingEndsDomain ![q.endCenter, q.plumbingMap L 1, r.endCenter] ×ˢ univ)) :
    ContinuousOn (uncurry (ω.floerConformalZerothOrder
      (movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter])
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x
        Complex.I)))
      (movingEndsDomain ![q.endCenter, q.plumbingMap L 1, r.endCenter] ×ˢ univ) := by
  have hK (v : ℂ) := contDiffOn_uncurry_plumbedPerturbation_movingEndsDomain (n := 1) hq hrq hr hHa
    hHb hHas hHbs hab hL v
  have hρ := isWeight_movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter]
  exact ω.continuousOn_floerConformalZerothOrder hρ.continuousOn hρ.pos
    (ω.contDiffOn_uncurry_floerZerothOrder (isOpen_movingEndsDomain _) (contDiffOn_zero.2 hJ)
      (by simpa using hK 1) (by simpa using hK Complex.I)).continuousOn

end TauCeti.SymplecticForm
