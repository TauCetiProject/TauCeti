/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PairMap.Basic
public import TauCeti.Dynamics.HardSphere.PositionSpace.Measure
import TauCeti.Dynamics.HardSphere.TwoBody.Measure
import TauCeti.Dynamics.HardSphere.TwoBody.ExceptionalNull
import TauCeti.MeasureTheory.Measure.Restrict.Basic
import TauCeti.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Volume of the hard-sphere pair step

In relative coordinates the pair step is the product of the Euclidean two-body
map and a translation of the second position and keeps the mean velocity.
The position difference uses the local volume identity for the cover, and
difference and mean velocity coordinates are implemented by two shears.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.HardSphere

open FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => X × E
local notation "C" => (E × E) × P

/-- The isolated pair step is measurable on the whole pair phase space. -/
@[fun_prop]
theorem measurable_pairStep (ε s : ℝ) : Measurable (pairStep (d := d) (X := X) ε s) := by
  have hc := (lipschitzWith_cover (d := d) (X := X)).continuous.measurable
  simp only [funext (pairStep_apply (d := d) (X := X) ε s)]
  fun_prop

/-- The ambient pair map is measurable. -/
@[fun_prop]
theorem measurable_pairMap (ε s : ℝ) (i j : Fin N) :
    Measurable (pairMap (d := d) (X := X) ε s i j) := by
  refine Measurable.of_eval fun k ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp only [pairMap_same]
    exact measurable_pi_apply k
  rcases eq_or_ne k i with rfl | hki
  · simp only [pairMap_apply_left _ _ hij]
    fun_prop
  rcases eq_or_ne k j with rfl | hkj
  · simp only [pairMap_apply_right _ _ hij]
    fun_prop
  · simp only [pairMap_apply_of_ne _ _ hki hkj]
    exact measurable_pi_apply k

private def decode (p : (X × E) × P) : P × P :=
  ((p.1.1 + p.2.1, p.2.2 + (1 / 2 : ℝ) • p.1.2),
    (p.2.1, p.2.2 - (1 / 2 : ℝ) • p.1.2))

private theorem measurePreserving_decode : MeasurePreserving (decode (d := d) (X := X))
    volume volume := by
  have := sigmaFinite_volume (d := d) (X := X)
  have := isAddLeftInvariant_volume (d := d) (X := X)
  have hv : MeasurePreserving
      (fun p : E × E ↦ (p.2 + (1 / 2 : ℝ) • p.1, p.2 - (1 / 2 : ℝ) • p.1))
      ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) := by
    have hshift := TauCeti.measurePreserving_skew_add_right (volume : Measure E) volume 0
      (g := fun u ↦ -(1 / 2 : ℝ) • u) (by fun_prop)
    convert (measurePreserving_add_prod (volume : Measure E) volume).comp hshift using 1
    funext p
    simp only [comp_apply, add_zero, Prod.mk.injEq]
    constructor <;> module
  have hpos := measurePreserving_add_prod (volume : Measure X) volume
  simp only [Measure.volume_eq_prod]
  exact (measurePreserving_prodProdProdComm volume volume volume volume).comp
    ((hpos.prod hv).comp (measurePreserving_prodProdProdComm volume volume volume volume))

private def decodeLift (p : C) : P × P :=
  decode ((cover p.1.1, p.1.2), p.2)

private def encodeLift (p : P × P) : C :=
  ((shortLift (p.1.1 - p.2.1), p.1.2 - p.2.2),
    (p.2.1, (1 / 2 : ℝ) • (p.1.2 + p.2.2)))

private theorem encodeLift_decodeLift {p : C} (h : ‖p.1.1‖ₑ < radius d X) :
    encodeLift (decodeLift p) = p := by
  unfold encodeLift decodeLift decode
  simp only [add_sub_cancel_right, shortLift_cover h]
  exact Prod.ext (Prod.ext rfl (by module)) (Prod.ext rfl (by module))

private theorem decodeLift_encodeLift {p : P × P} (h : ‖p.1.1 - p.2.1‖ₑ < radius d X) :
    decodeLift (encodeLift p) = p := by
  unfold encodeLift decodeLift decode
  simp only [cover_shortLift h, sub_add_cancel]
  exact Prod.ext (Prod.ext rfl (by module)) (Prod.ext rfl (by module))

private theorem measurePreserving_decodeLift :
    MeasurePreserving (decodeLift (d := d) (X := X))
      (volume.restrict {p : C | ‖p.1.1‖ₑ < radius d X})
      (volume.restrict {p : P × P | ‖p.1.1 - p.2.1‖ₑ < radius d X}) := by
  have := sigmaFinite_volume (d := d) (X := X)
  let B : Set X := Metric.eball 0 (radius d X)
  have hpre : decode (d := d) (X := X) ⁻¹'
      {p : P × P | ‖p.1.1 - p.2.1‖ₑ < radius d X} = (B ×ˢ univ) ×ˢ univ := by
    ext p
    simp [decode, B, Metric.mem_eball, edist_dist, dist_eq_norm, ofReal_norm]
  have hres := (measurePreserving_decode (d := d) (X := X)).restrict_preimage
    (measurableSet_lt (by fun_prop) measurable_const :
      MeasurableSet {p : P × P | ‖p.1.1 - p.2.1‖ₑ < radius d X})
  rw [hpre, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
    Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hres
  have hc := ((measurePreserving_cover_restrict (d := d) (X := X)).prod
    (MeasurePreserving.id (volume : Measure E))).prod (MeasurePreserving.id (volume : Measure P))
  have he : {p : C | ‖p.1.1‖ₑ < radius d X} =
      (Metric.eball (0 : E) (radius d X) ×ˢ univ) ×ˢ univ := by
    ext p
    simp [Metric.mem_eball, edist_dist, dist_eq_norm, ofReal_norm]
  rw [he, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
    Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  exact hres.comp hc

private def evolve (ε s : ℝ) (p : C) : C :=
  let q := twoBodyMap ε s p.1.1 p.1.2
  (q, (p.2.1 + cover (s • p.2.2 - (1 / 2 : ℝ) • (q.1 - p.1.1)), p.2.2))

private theorem measurePreserving_evolve {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) :
    MeasurePreserving (evolve (d := d) (X := X) ε s)
      (volume.restrict {p : C | ε ≤ ‖p.1.1‖}) (volume.restrict {p : C | ε ≤ ‖p.1.1‖}) := by
  have := sigmaFinite_volume (d := d) (X := X)
  have := isAddLeftInvariant_volume (d := d) (X := X)
  let μ := (volume : Measure (E × E)).restrict {p | ε ≤ ‖p.1‖}
  let f (p : E × E) := twoBodyMap ε s p.1 p.2
  let g (p : E × E) (z : P) : P :=
    (z.1 + cover (s • z.2 - (1 / 2 : ℝ) • ((f p).1 - p.1)), z.2)
  have hm : Measurable (uncurry g) := by
    have hcov := (lipschitzWith_cover (d := d) (X := X)).continuous.measurable
    have hf : Measurable f := measurable_twoBodyMap _ _
    unfold uncurry g
    fun_prop
  have hg (p : E × E) : (volume : Measure P).map (g p) = volume := by
    rw [Measure.volume_eq_prod]
    have ht : Measurable (fun v : E ↦
        cover (s • v - (1 / 2 : ℝ) • ((f p).1 - p.1)) : E → X) := by
      have hcov := (lipschitzWith_cover (d := d) (X := X)).continuous
      exact (hcov.comp (by fun_prop)).measurable
    have hskew := (MeasurePreserving.id (volume : Measure E)).skew_product
      (g := fun v (x : X) ↦ x + cover (s • v - (1 / 2 : ℝ) • ((f p).1 - p.1)))
      (measurable_snd.add (ht.comp measurable_fst))
      (Filter.Eventually.of_forall fun v ↦ (measurePreserving_add_right (volume : Measure X)
        (cover (s • v - (1 / 2 : ℝ) • ((f p).1 - p.1)))).map_eq)
    exact ((Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap).map_eq
  have : (volume : Measure (E × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hbase : MeasurePreserving f μ μ :=
    measurePreserving_twoBodyMap (μ := (volume : Measure (E × E))) hε hs
  have he : {p : C | ε ≤ ‖p.1.1‖} = ({q : E × E | ε ≤ ‖q.1‖} ×ˢ univ) := by
    ext p
    simp
  simp only [he, Measure.volume_eq_prod (E × E) P, ← Measure.restrict_prod_eq_prod_univ]
  exact hbase.skew_product hm (Filter.Eventually.of_forall hg)

private theorem pairStep_decodeLift (ε s : ℝ) {p : C} (h : ‖p.1.1‖ₑ < radius d X) :
    pairStep ε s (decodeLift p) = decodeLift (evolve ε s p) := by
  have he := encodeLift_decodeLift h
  have ha := congrArg (fun p : C ↦ p.1.1) he
  have hu := congrArg (fun p : C ↦ p.1.2) he
  have hw := congrArg (fun p : C ↦ p.2.2) he
  simp only [encodeLift] at ha hu hw
  rw [pairStep_apply]
  rw [ha, hu, hw]
  unfold evolve decodeLift decode
  simp only
  congr 2
  let b := (twoBodyMap ε s p.1.1 p.1.2).1
  let h := (1 / 2 : ℝ) • (b - p.1.1)
  calc
    _ = p.2.1 + cover (p.1.1 + (s • p.2.2 + h)) := by
      simp only [map_add]
      abel
    _ = p.2.1 + cover (b + (s • p.2.2 - h)) := by
      apply congrArg (fun v : E ↦ p.2.1 + cover v)
      dsimp [h]
      module
    _ = _ := by simp only [map_add]; abel

private theorem injOn_decodeLift :
    InjOn (decodeLift (d := d) (X := X)) {p : C | ‖p.1.1‖ₑ < radius d X} :=
  Set.LeftInvOn.injOn (f₁' := encodeLift) fun _ h ↦ encodeLift_decodeLift h

private theorem injOn_evolve {ε s : ℝ} (hε : 0 ≤ ε) :
    InjOn (evolve (d := d) (X := X) ε s)
      {p : C | ε ≤ ‖p.1.1‖ ∧ ¬ HasCollisionBy ε 0 p.1.1 p.1.2} := by
  intro p hp q hq h
  have hf : p.1 = q.1 := injOn_twoBodyMap hε
    ⟨hp.1, mt ((hasCollisionBy_zero_iff hε hp.1).2) hp.2⟩
    ⟨hq.1, mt ((hasCollisionBy_zero_iff hε hq.1).2) hq.2⟩ (congrArg Prod.fst h)
  have hw := congrArg (fun z : C ↦ z.2.2) h
  simp only [evolve] at hw
  have hx := congrArg (fun z : C ↦ z.2.1) h
  simp only [evolve] at hx
  rw [hf, hw, add_right_cancel_iff] at hx
  exact Prod.ext hf (Prod.ext hx hw)

private theorem ae_mem_evolve_injective {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ᵐ p ∂(volume : Measure C).restrict {p : C | ε ≤ ‖p.1.1‖},
      p ∈ {p : C | ε ≤ ‖p.1.1‖ ∧ ¬ HasCollisionBy ε 0 p.1.1 p.1.2} := by
  have hm : MeasurableSet {p : C | ε ≤ ‖p.1.1‖} :=
    measurableSet_le measurable_const (by fun_prop)
  by_cases hz : ε = 0
  · filter_upwards [ae_restrict_mem hm] with p hp
    refine ⟨hp, fun hc ↦ ?_⟩
    obtain ⟨hn, hi⟩ := (hasCollisionBy_zero_iff hε hp).1 hc
    have hzero : p.1.1 = 0 := norm_eq_zero.mp (hn.trans hz)
    simp [hzero] at hi
  have := sigmaFinite_volume (d := d) (X := X)
  have : (volume : Measure (E × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hnull : (volume : Measure (E × E)) {p | ‖p.1‖ = ε} = 0 := by
    simpa using addHaar_freeContact_atTime_eq_zero (volume : Measure (E × E)) hz 0
  have ha : ∀ᵐ p ∂(volume : Measure C), ‖p.1.1‖ ≠ ε := by
    rw [Measure.volume_eq_prod]
    have h : ∀ᵐ p ∂(volume : Measure (E × E)), ‖p.1‖ ≠ ε := by
      rw [ae_iff]
      simpa only [not_not] using hnull
    exact Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae ha] with p hp hn
  exact ⟨hp, fun hc ↦ hn ((hasCollisionBy_zero_iff hε hp).1 hc).1⟩

/-- Initial pairs for a short right-continuous step. The displacement budget
keeps the relative coordinate inside the injectivity radius. Incoming contacts
are excluded, since the outgoing velocity is the state at the time of contact. -/
def pairStepDomain (ε s : ℝ) : Set (P × P) :=
  {p | ε ≤ ‖p.1.1 - p.2.1‖ ∧
    ENNReal.ofReal (‖p.1.1 - p.2.1‖ + s * ‖p.1.2 - p.2.2‖) < radius d X ∧
    ¬ HasCollisionBy ε 0 (shortLift (p.1.1 - p.2.1)) (p.1.2 - p.2.2)}

/-- Membership in the pair step domain is hard-core separation, the short-step
bound and exclusion of initial incoming contacts. -/
theorem mem_pairStepDomain {ε s : ℝ} {p : P × P} :
    p ∈ pairStepDomain ε s ↔ ε ≤ ‖p.1.1 - p.2.1‖ ∧
      ENNReal.ofReal (‖p.1.1 - p.2.1‖ + s * ‖p.1.2 - p.2.2‖) < radius d X ∧
      ¬ HasCollisionBy ε 0 (shortLift (p.1.1 - p.2.1)) (p.1.2 - p.2.2) := Iff.rfl

/-- The domain of a short right-continuous step is Borel. -/
theorem measurableSet_pairStepDomain (ε s : ℝ) :
    MeasurableSet (pairStepDomain (d := d) (X := X) ε s) := by
  have hrel : Measurable (fun p : P × P ↦
      (shortLift (p.1.1 - p.2.1), p.1.2 - p.2.2) : (P × P) → (E × E)) := by fun_prop
  have hc : MeasurableSet {q : E × E | HasCollisionBy ε 0 q.1 q.2} :=
    measurableSet_hasCollisionBy ε 0
  simp only [pairStepDomain, Set.ofPred_and]
  exact (measurableSet_le measurable_const (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) measurable_const).inter
      (hc.preimage hrel).compl)

private theorem enorm_lt_radius_of_mem_pairStepDomain {ε s : ℝ} {p : P × P}
    (hs : 0 ≤ s) (hp : p ∈ pairStepDomain ε s) : ‖p.1.1 - p.2.1‖ₑ < radius d X := by
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (mul_nonneg hs (norm_nonneg _)))).trans_lt hp.2.1

private theorem evolve_bounds {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) {p : C}
    (hp : ‖p.1.1‖ₑ < radius d X) (hm : decodeLift p ∈ pairStepDomain ε s) :
    ε ≤ ‖p.1.1‖ ∧ ‖(evolve ε s p).1.1‖ₑ < radius d X ∧
      ¬ HasCollisionBy ε 0 p.1.1 p.1.2 := by
  have hn := norm_cover_eq (by simpa only [ofReal_norm] using hp)
  have he := encodeLift_decodeLift hp
  have hu := congrArg (fun z : C ↦ z.1.2) he
  rw [mem_pairStepDomain] at hm
  simp only [encodeLift] at hu
  rw [hu] at hm
  simp only [decodeLift, decode, add_sub_cancel_right, hn, shortLift_cover hp] at hm
  refine ⟨hm.1, ?_, hm.2.2⟩
  simp only [evolve, ← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal (norm_twoBodyMap_fst_le hε hm.1 hs)).trans_lt hm.2.1

/-- The isolated pair step is injective on its short-step domain. -/
theorem injOn_pairStep {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ≥0) :
    InjOn (pairStep (d := d) (X := X) ε s) (pairStepDomain ε s) := by
  have hs : 0 ≤ (s : ℝ) := s.property
  intro p hp q hq he
  have hshort (z : P × P) (hz : z ∈ pairStepDomain ε s) :
      ‖(encodeLift z).1.1‖ₑ < radius d X := by
    have h := enorm_lt_radius_of_mem_pairStepDomain hs hz
    simpa only [encodeLift, ← ofReal_norm, norm_shortLift h] using h
  have hdecode (z : P × P) (hz : z ∈ pairStepDomain ε s) :
      decodeLift (encodeLift z) = z :=
    decodeLift_encodeLift (enorm_lt_radius_of_mem_pairStepDomain hs hz)
  have hb (z : P × P) (hz : z ∈ pairStepDomain ε s) :=
    evolve_bounds hε hs (hshort z hz) ((hdecode z hz).symm ▸ hz)
  rw [← hdecode p hp, ← hdecode q hq, pairStep_decodeLift ε s (hshort p hp),
    pairStep_decodeLift ε s (hshort q hq)] at he
  have hE := injOn_decodeLift (hb p hp).2.1 (hb q hq).2.1 he
  have hI := injOn_evolve hε ⟨(hb p hp).1, (hb p hp).2.2⟩
    ⟨(hb q hq).1, (hb q hq).2.2⟩ hE
  rw [← hdecode p hp, hI, hdecode q hq]

private theorem measurePreserving_decodeLift_restrict {S : Set C} (hS : MeasurableSet S)
    (hshort : S ⊆ {p | ‖p.1.1‖ₑ < radius d X}) :
    MeasurePreserving decodeLift (volume.restrict S) (volume.restrict (decodeLift '' S)) := by
  let _ : SecondCountableTopology X := secondCountableTopology_of_cover (d := d)
  let _ : StandardBorelSpace X := standardBorel_of_polish
  let _ : StandardBorelSpace E := standardBorel_of_polish
  let _ : StandardBorelSpace P := StandardBorelSpace.prod
  let _ : StandardBorelSpace (E × E) := StandardBorelSpace.prod
  let _ : StandardBorelSpace C := StandardBorelSpace.prod
  let _ : StandardBorelSpace (P × P) := StandardBorelSpace.prod
  let _ : MeasurableSpace.CountablySeparated (P × P) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  have hd := measurePreserving_decodeLift (d := d) (X := X)
  have him := hS.image_of_measurable_injOn hd.measurable (injOn_decodeLift.mono hshort)
  have hmaps : MapsTo decodeLift S {p : P × P | ‖p.1.1 - p.2.1‖ₑ < radius d X} := fun p hp ↦ by
    have h : ‖p.1.1‖ₑ < radius d X := hshort hp
    simp only [mem_ofPred_eq, decodeLift, decode, add_sub_cancel_right, ← ofReal_norm]
    rw [norm_cover_eq (by simpa only [ofReal_norm] using h), ofReal_norm]
    exact h
  have hA : MeasurableSet {p : C | ‖p.1.1‖ₑ < radius d X} :=
    measurableSet_lt (by fun_prop) measurable_const
  have ht := hd.restrict_image_of_ae_mem (ae_restrict_mem hA) injOn_decodeLift hshort him
  rw [← Measure.restrict_restrict_of_subset hshort,
    ← Measure.restrict_restrict_of_subset hmaps.image_subset]
  exact ht

private theorem decodeLift_image_preimage_inter {S : Set (P × P)}
    (hS : S ⊆ {p | ‖p.1.1 - p.2.1‖ₑ < radius d X}) :
    decodeLift '' (decodeLift ⁻¹' S ∩ {p : C | ‖p.1.1‖ₑ < radius d X}) = S := by
  refine subset_antisymm (image_subset_iff.2 fun _ hp ↦ hp.1) ?_
  intro p hp
  have h : ‖p.1.1 - p.2.1‖ₑ < radius d X := hS hp
  refine ⟨encodeLift p, ⟨?_, ?_⟩, decodeLift_encodeLift h⟩
  · exact mem_preimage.mpr ((decodeLift_encodeLift h).symm ▸ hp)
  · simpa only [mem_ofPred_eq, encodeLift, ← ofReal_norm, norm_shortLift h] using h

private theorem measurePreserving_decodeLift_preimage_inter {S : Set (P × P)}
    (hm : MeasurableSet S) (hS : S ⊆ {p | ‖p.1.1 - p.2.1‖ₑ < radius d X}) :
    MeasurePreserving decodeLift
      (volume.restrict (decodeLift ⁻¹' S ∩ {p : C | ‖p.1.1‖ₑ < radius d X}))
      (volume.restrict S) := by
  have ht := (measurePreserving_decodeLift (d := d) (X := X)).restrict_preimage hm
  rw [Measure.restrict_restrict ((measurePreserving_decodeLift (d := d)).measurable hm)] at ht
  rw [← Measure.restrict_restrict_of_subset hS]
  exact ht

/-- A Borel subset of the short-step domain retains its pair phase volume. -/
theorem measurePreserving_pairStep_restrict {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ≥0)
    {S : Set (P × P)} (hS : MeasurableSet S) (hstep : S ⊆ pairStepDomain ε s) :
    MeasurePreserving (pairStep ε s) (volume.restrict S) (volume.restrict (pairStep ε s '' S)) := by
  have hs : 0 ≤ (s : ℝ) := s.property
  let A : Set C := {p | ‖p.1.1‖ₑ < radius d X}
  let B : Set (P × P) := {p | ‖p.1.1 - p.2.1‖ₑ < radius d X}
  let D := decodeLift ⁻¹' S ∩ A
  let hdecode := measurePreserving_decodeLift (d := d) (X := X)
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have hSsub : S ⊆ B := fun _ hp ↦ enorm_lt_radius_of_mem_pairStepDomain hs (hstep hp)
  have hD : MeasurableSet D := (hdecode.measurable hS).inter hA
  have hDstep (p : C) (hp : p ∈ D) := evolve_bounds hε hs hp.2 (hstep hp.1)
  have hsource := measurePreserving_decodeLift_preimage_inter hS hSsub
  let D' := evolve ε s '' D
  have hrelative := measurePreserving_evolve (d := d) (X := X) hε hs
  have hinj := injOn_evolve (d := d) (X := X) (s := s) hε
  have hDinj : D ⊆ {p | ε ≤ ‖p.1.1‖ ∧ ¬ HasCollisionBy ε 0 p.1.1 p.1.2} :=
    fun p hp ↦ ⟨(hDstep p hp).1, (hDstep p hp).2.2⟩
  let _ : SecondCountableTopology X := secondCountableTopology_of_cover (d := d)
  let _ : StandardBorelSpace X := standardBorel_of_polish
  let _ : StandardBorelSpace E := standardBorel_of_polish
  let _ : StandardBorelSpace (E × E) := StandardBorelSpace.prod
  let _ : StandardBorelSpace P := StandardBorelSpace.prod
  let _ : StandardBorelSpace C := StandardBorelSpace.prod
  let _ : MeasurableSpace.CountablySeparated C :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  have hD'm : MeasurableSet D' :=
    hD.image_of_measurable_injOn hrelative.measurable (hinj.mono hDinj)
  have hD'hard : D' ⊆ {p : C | ε ≤ ‖p.1.1‖} := by
    rintro _ ⟨p, hp, rfl⟩
    exact le_norm_twoBodyMap_fst (hDstep p hp).1 hs
  have hDhard : D ⊆ {p : C | ε ≤ ‖p.1.1‖} := fun p hp ↦ (hDstep p hp).1
  have hmove : MeasurePreserving (evolve ε s) (volume.restrict D) (volume.restrict D') := by
    have hf := hrelative.restrict_image_of_ae_mem (ae_mem_evolve_injective hε) hinj hDinj hD'm
    rw [← Measure.restrict_restrict_of_subset hDhard,
      ← Measure.restrict_restrict_of_subset hD'hard]
    exact hf
  have hD'short : D' ⊆ A := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hDstep p hp).2.1
  have htarget := measurePreserving_decodeLift_restrict hD'm hD'short
  have himage : decodeLift '' D = S := decodeLift_image_preimage_inter hSsub
  have htargetImage : decodeLift '' D' = pairStep ε s '' S := by
    rw [image_image, ← himage, image_image]
    exact image_congr fun q hq ↦ (pairStep_decodeLift ε s hq.2).symm
  rw [← htargetImage, ← hsource.map_eq]
  exact MeasurePreserving.map_of_comp
    ((htarget.comp hmove).congr ((measurable_pairStep ε s).comp hsource.measurable)
      (ae_restrict_of_forall_mem hD fun _ hp ↦ (pairStep_decodeLift ε s hp.2).symm))
    (measurable_pairStep ε s) hsource.measurable

/-- The ambient map is injective on configurations whose selected pair lies in
the short-step domain. -/
theorem injOn_pairMap {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ≥0) {i j : Fin N} (hij : i ≠ j) :
    InjOn (pairMap (d := d) (X := X) ε s i j)
      {Z | (Z i, Z j) ∈ pairStepDomain ε s} := by
  intro Z hZ W hW he
  have hi := congrFun he i
  have hj := congrFun he j
  simp only [pairMap_apply_left _ _ hij, pairMap_apply_right _ _ hij] at hi hj
  have hpair := injOn_pairStep hε s hZ hW (Prod.ext hi hj)
  funext k
  rcases eq_or_ne k i with rfl | hki
  · exact congrArg Prod.fst hpair
  rcases eq_or_ne k j with rfl | hkj
  · exact congrArg Prod.snd hpair
  simpa only [pairMap_apply_of_ne _ _ hki hkj] using congrFun he k

private theorem measurePreserving_pairMap_cylinder {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ≥0)
    {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) {S : Set (P × P)}
    (hS : MeasurableSet S) (hstep : S ⊆ pairStepDomain ε s) :
    let k := i.succAbove j
    let T := {Z : Fin (n + 2) → P | (Z i, Z k) ∈ S}
    MeasurePreserving (pairMap ε s i k) (volume.restrict T)
      (volume.restrict (pairMap ε s i k '' T)) := by
  have := sigmaFinite_volume (d := d) (X := X)
  let k := i.succAbove j
  let e : (Fin (n + 2) → P) ≃ᵐ (P × P) × (Fin n → P) := MeasurableEquiv.piFinPair i j
  have hsplit : MeasurePreserving e volume ((volume : Measure (P × P)).prod volume) := by
    rw [volume_pi, Measure.volume_eq_prod, volume_pi]
    exact measurePreserving_piFinPair (fun _ ↦ (volume : Measure P)) i j
  have hconj (Z : Fin (n + 2) → P) :
      e (pairMap ε s i k Z) = Prod.map (pairStep ε s) id (e Z) := by
    have hik : i ≠ k := (Fin.succAbove_ne i j).symm
    dsimp [e, k] at hik ⊢
    simp only [MeasurableEquiv.piFinPair_apply, Prod.map_apply, id_eq,
      pairMap_apply_left _ _ hik, pairMap_apply_right _ _ hik]
    congr 1
    funext l
    exact pairMap_apply_of_ne ε s (Fin.succAbove_ne _ _)
      (fun h ↦ Fin.succAbove_ne j l (Fin.succAbove_right_injective h)) Z
  have hsource := hsplit.restrict_preimage (hS.prod MeasurableSet.univ)
  have hblock := (measurePreserving_pairStep_restrict hε s hS hstep).prod
    (MeasurePreserving.id (volume : Measure (Fin n → P)))
  have ht := (hsplit.symm e).restrict_image_emb e.symm.measurableEmbedding
    ((pairStep ε s '' S) ×ˢ univ)
  rw [← Measure.restrict_prod_eq_prod_univ] at ht hsource
  have hsem : Semiconj e.symm (Prod.map (pairStep ε s) id) (pairMap ε s i k) := by
    intro p
    apply e.injective
    rw [hconj, e.apply_symm_apply, e.apply_symm_apply]
  have hpreimage : e.symm '' (S ×ˢ univ) = e ⁻¹' (S ×ˢ univ) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [mem_preimage, e.apply_symm_apply] using hq
    · exact fun hp ↦ ⟨e p, hp, e.symm_apply_apply p⟩
  have hT : e.symm '' ((pairStep ε s '' S) ×ˢ univ) =
      pairMap ε s i k '' (e ⁻¹' (S ×ˢ univ)) := by
    calc
      _ = e.symm '' (Prod.map (pairStep ε s) id '' (S ×ˢ univ)) := by
        rw [prodMap_image_prod, image_id]
      _ = _ := by
        rw [← hpreimage, image_image, image_image]
        exact image_congr fun p _ ↦ hsem p
  have hmain := (ht.comp hblock).comp hsource
  rw [hT] at hmain
  have hpre : e ⁻¹' (S ×ˢ univ) = {Z | (Z i, Z k) ∈ S} := by
    ext Z
    simp [e, k]
  rw [hpre] at hmain
  exact hmain.congr (measurable_pairMap ε s i k) (Filter.Eventually.of_forall fun Z ↦ by
    simp only [comp_apply, ← hconj, e.symm_apply_apply]
    rfl)

/-- The pair map preserves phase volume from any Borel set of configurations
whose selected pair admits a short step onto the image of that set. -/
theorem measurePreserving_pairMap_restrict {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ≥0)
    {i j : Fin N} (hij : i ≠ j) {S : Set (Fin N → P)} (hS : MeasurableSet S)
    (hstep : S ⊆ {Z | (Z i, Z j) ∈ pairStepDomain ε s}) :
    MeasurePreserving (pairMap ε s i j) (volume.restrict S)
      (volume.restrict (pairMap ε s i j '' S)) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N =>
    cases N with
    | zero => exact (hij (Fin.ext (by omega))).elim
    | succ n =>
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij.symm
      have h := measurePreserving_pairMap_cylinder hε s i l
        (measurableSet_pairStepDomain (d := d) (X := X) ε s) subset_rfl
      let U := {Z : Fin (n + 2) → P | (Z i, Z (i.succAbove l)) ∈ pairStepDomain ε s}
      have hU : MeasurableSet U := (measurableSet_pairStepDomain ε s).preimage (by fun_prop)
      have hinj := injOn_pairMap (d := d) (X := X) hε s hij
      let _ : SecondCountableTopology X := secondCountableTopology_of_cover (d := d)
      let _ : StandardBorelSpace X := standardBorel_of_polish
      let _ : StandardBorelSpace E := standardBorel_of_polish
      let _ : StandardBorelSpace P := StandardBorelSpace.prod
      let _ : StandardBorelSpace (Fin (n + 2) → P) := StandardBorelSpace.pi_countable
      let _ : MeasurableSpace.CountablySeparated (Fin (n + 2) → P) :=
        MeasurableSpace.countablySeparated_of_separatesPoints
      have himage := hS.image_of_measurable_injOn h.measurable (hinj.mono hstep)
      have hmap : MapsTo (pairMap ε s i (i.succAbove l)) S (pairMap ε s i (i.succAbove l) '' U) :=
        fun Z hZ ↦ mem_image_of_mem _ (hstep hZ)
      have hr := h.restrict_image_of_ae_mem (ae_restrict_mem hU) hinj hstep himage
      rw [← Measure.restrict_restrict_of_subset hstep,
        ← Measure.restrict_restrict_of_subset hmap.image_subset]
      exact hr

end TauCeti.HardSphere
