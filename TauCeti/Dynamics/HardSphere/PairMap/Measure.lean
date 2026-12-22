/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.SignedContact
public import TauCeti.Dynamics.HardSphere.PairMap.Basic
import TauCeti.Dynamics.Ergodic.MeasurePreserving.Image
import TauCeti.Dynamics.HardSphere.Configurations.CollisionNull
import TauCeti.Dynamics.HardSphere.FreeFlow.Measure
import TauCeti.Dynamics.HardSphere.TwoBody.Measure
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The pair map preserves volume

For distinct particles `i ≠ j`, a diameter `0 ≤ ε` and a time `0 ≤ s`, the pair map `P^{ij}_s`
(`TauCeti.HardSphere.pairMap`) is, on its domain `TauCeti.HardSphere.pairMapDomain`,

* injective off the configurations in which `i` and `j` are at an incoming contact
  (`TauCeti.HardSphere.injOn_pairMap`), which form a null set
  (`TauCeti.HardSphere.volume_pairMapDomain_inter_contact_normalVelocity_neg_eq_zero`);
* volume preserving: every measurable subset of the domain has the volume of its image
  (`TauCeti.HardSphere.volume_image_pairMap`), and for every measurable subset `A` of the domain
  `P^{ij}_s` is measure preserving from the volume restricted to `A` to the volume restricted to
  `P^{ij}_s(A)` (`TauCeti.HardSphere.measurePreserving_pairMap`).

In the coordinates given by the relative state `r = z_i − z_j` in the group `X × E` and the states
of the particles other than `i`, a measure-preserving change of coordinates
(`TauCeti.measurePreserving_piSplitAtSub`), the pair map is a skew product. Its base map is the
two-body map, read through the short lift of the relative position. Its fibre maps move `x_j` by a
displacement depending on `r` and `v_j`, and `v_j` by a displacement depending on `r`. The two-body
map preserves volume (`TauCeti.HardSphere.addHaar_image_twoBodyMap`),
the cover preserves the volume of sets inside the injectivity ball, and the fibre maps preserve
volume since that of `X` is translation invariant. The contact states are treated separately: free
motion backwards from the image of a contact state leads to a contact, so these images form a null
set.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the pair step in the proof of Proposition 4.1.1).
-/

public section

open Function MeasureTheory Set

namespace TauCeti.HardSphere

open FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε s : ℝ} {i j : Fin N}

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### Measurability -/

/-- The relative motion of a pair at a fixed time is a Borel function of the configuration. -/
@[fun_prop]
theorem measurable_relativeMotion (ε s : ℝ) (i j : Fin N) :
    Measurable (relativeMotion (X := X) d ε s i j) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  simp only [funext (relativeMotion_def (X := X) (d := d) ε s i j)]
  fun_prop

/-- The pair map is Borel. -/
@[fun_prop]
theorem measurable_pairMap (ε s : ℝ) (i j : Fin N) :
    Measurable (pairMap (X := X) d ε s i j) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  refine measurable_pi_iff.2 fun k ↦ ?_
  by_cases hki : k = i
  · subst hki
    simp only [pairMap_apply_left]
    fun_prop
  by_cases hkj : k = j
  · subst hkj
    simp only [pairMap_apply_right]
    fun_prop
  simp only [pairMap_apply_of_ne _ _ hki hkj]
  fun_prop

/-- The domain of the pair map is a Borel set. -/
theorem measurableSet_pairMapDomain (ε s : ℝ) (i j : Fin N) :
    MeasurableSet (pairMapDomain (X := X) d ε s i j) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have h : pairMapDomain (X := X) d ε s i j = {Z | ε ≤ dist (Z i).1 (Z j).1} ∩
      {Z | ENNReal.ofReal (dist (Z i).1 (Z j).1 + s * ‖(Z i).2 - (Z j).2‖) < radius d X} := by
    ext Z
    rw [mem_pairMapDomain_iff, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq]
  rw [h]
  exact MeasurableSet.inter
    (measurableSet_le (by fun_prop) (by fun_prop)) (measurableSet_lt (by fun_prop) (by fun_prop))

/-! ### Injectivity -/

/-- **The pair map is injective off the incoming contacts**: for `0 ≤ ε` and `0 ≤ s`, the pair map
`P^{ij}_s` is injective on its domain with the configurations removed in which `i` and `j` are at
contact with negative normal relative velocity. -/
theorem injOn_pairMap (hε : 0 ≤ ε) (hs : 0 ≤ s) :
    InjOn (pairMap (X := X) d ε s i j) (pairMapDomain (X := X) d ε s i j \
      {Z | dist (Z i).1 (Z j).1 = ε ∧ normalVelocity d ε Z i j < 0}) := by
  -- The relative state of a configuration of this set is not an incoming contact state.
  have hmem {Z : Fin N → X × E[d]} (hZ : Z ∈ pairMapDomain (X := X) d ε s i j \
      {Z | dist (Z i).1 (Z j).1 = ε ∧ normalVelocity d ε Z i j < 0}) :
      ((shortLift ((Z i).1 - (Z j).1), (Z i).2 - (Z j).2) : E[d] × E[d]) ∈
        {p : E[d] × E[d] | ε ≤ ‖p.1‖} \ {p | ‖p.1‖ = ε ∧ inner ℝ p.1 p.2 < 0} := by
    have hn := norm_shortLift (enorm_sub_lt_radius_of_mem_pairMapDomain hs hZ.1)
    rw [← dist_eq_norm] at hn
    refine ⟨le_norm_shortLift_of_mem_pairMapDomain hs hZ.1,
      fun h ↦ hZ.2 ⟨hn.symm.trans h.1, ?_⟩⟩
    have hε' : 0 < ε := hε.lt_of_ne fun h0 ↦ by
      have ha : shortLift (d := d) ((Z i).1 - (Z j).1) = 0 :=
        norm_eq_zero.1 (h.1.trans h0.symm)
      have hneg := h.2
      simp [ha] at hneg
    rw [normalVelocity_def, contactNormal_def, inner_smul_right, real_inner_comm]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hε') h.2
  intro Z hZ Z' hZ' h
  have hrel : relativeMotion d ε s i j Z = relativeMotion d ε s i j Z' := by
    refine Prod.ext ?_ ?_
    · rw [← shortLift_pairMap hε hs hZ.1, ← shortLift_pairMap hε hs hZ'.1, h]
    · rw [← pairMap_snd_sub, ← pairMap_snd_sub, h]
  have hp := injOn_twoBodyMap (s := s) hε (hmem hZ) (hmem hZ')
    (by simpa only [relativeMotion_def] using hrel)
  obtain ⟨ha, hu⟩ := Prod.ext_iff.1 hp
  simp only at ha hu
  have hw : (Z i).2 + (Z j).2 = (Z' i).2 + (Z' j).2 := by
    rw [← pairMap_snd_add ε s i j Z, h, pairMap_snd_add]
  have hi := congrArg Prod.fst (congrFun h i)
  have hj := congrArg Prod.fst (congrFun h j)
  rw [pairMap_apply_left, pairMap_apply_left, hrel, ha, hw] at hi
  rw [pairMap_apply_right, pairMap_apply_right, hrel, ha, hw] at hj
  funext k
  by_cases hki : k = i
  · subst hki
    refine Prod.ext (add_right_cancel hi) ?_
    linear_combination (norm := module) (2 : ℝ)⁻¹ • hw + (2 : ℝ)⁻¹ • hu
  by_cases hkj : k = j
  · subst hkj
    refine Prod.ext (add_right_cancel hj) ?_
    linear_combination (norm := module) (2 : ℝ)⁻¹ • hw - (2 : ℝ)⁻¹ • hu
  rw [← pairMap_apply_of_ne ε s hki hkj Z, h, pairMap_apply_of_ne _ _ hki hkj]

/-! ### The relative motion as a map of relative states -/

/-- The two-body map on the relative states `(x_i − x_j, v_i − v_j) ∈ X × E`, read through the
short lift and the cover. -/
private noncomputable def relativeMap (ε s : ℝ) (r : X × E[d]) : X × E[d] :=
  Prod.map cover id (twoBodyMap ε s (shortLift r.1) r.2)

/-- The relative states off contact whose relative motion stays below the injectivity radius. -/
private def relativeDomain (d : ℕ) (X : Type*) [NormedAddCommGroup X] [ProperSpace X]
    [MeasureSpace X] [BorelSpace X] [FlatPositionSpace d X] (ε s : ℝ) : Set (X × E[d]) :=
  {r | ε < ‖r.1‖ ∧ ENNReal.ofReal (‖r.1‖ + s * ‖r.2‖) < radius d X}

private theorem measurable_relativeMap (ε s : ℝ) :
    Measurable (relativeMap (X := X) (d := d) ε s) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  exact (measurable_cover.prodMap measurable_id).comp (by fun_prop)

private theorem measurableSet_relativeDomain (ε s : ℝ) :
    MeasurableSet (relativeDomain d X ε s) :=
  MeasurableSet.inter (s₁ := {r : X × E[d] | ε < ‖r.1‖})
    (s₂ := {r : X × E[d] | ENNReal.ofReal (‖r.1‖ + s * ‖r.2‖) < radius d X})
    (measurableSet_lt (by fun_prop) (by fun_prop)) (measurableSet_lt (by fun_prop) (by fun_prop))

/-- The states of `E × E` whose position lies in the injectivity ball. -/
private noncomputable def liftedStates (d : ℕ) (X : Type*) [NormedAddCommGroup X] [ProperSpace X]
    [MeasureSpace X] [BorelSpace X] [FlatPositionSpace d X] : Set (E[d] × E[d]) :=
  Metric.eball 0 (radius d X) ×ˢ univ

private theorem mem_liftedStates {p : E[d] × E[d]} :
    p ∈ liftedStates d X ↔ ‖p.1‖ₑ < radius d X := by
  simp [liftedStates, Metric.mem_eball]

/-- The cover of positions preserves the volume of the states in the injectivity ball. -/
private theorem measurePreserving_cover_prodMap :
    MeasurePreserving (Prod.map cover id : E[d] × E[d] → X × E[d])
      (volume.restrict (liftedStates d X))
      (volume.restrict (Metric.eball 0 (radius d X) ×ˢ univ)) := by
  have := sigmaFinite_volume (d := d) (X := X)
  have h := (measurePreserving_cover_restrict_eball (d := d) (X := X)).prod
    (MeasurePreserving.id (volume.restrict (univ : Set E[d])))
  rwa [Measure.prod_restrict, Measure.prod_restrict] at h

/-- The cover of positions preserves the volume of the image of a measurable set of states in the
injectivity ball. -/
private theorem volume_image_cover_prodMap {C : Set (E[d] × E[d])} (hC : MeasurableSet C)
    (hCU : C ⊆ liftedStates d X) :
    volume ((Prod.map cover id : E[d] × E[d] → X × E[d]) '' C) = volume C := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have hmaps : MapsTo (cover (d := d) (X := X)) (Metric.eball 0 (radius d X))
      (Metric.eball 0 (radius d X)) := by
    rw [mapsTo_iff_image_subset, image_eball_cover 0 le_rfl, map_zero]
  exact measurePreserving_cover_prodMap.measure_image_of_injOn
    ((injOn_cover.mono (eball_zero_eq d X).subset).prodMap (injOn_id univ)) hCU hC
    ((hmaps.prodMap (mapsTo_univ id univ)).mono_left hCU)

/-- Off contact, the two-body map sends measurable sets to measurable sets of the same volume. -/
private theorem measurableSet_and_volume_image_twoBodyMap (hε : 0 ≤ ε) (s : ℝ)
    {A : Set (E[d] × E[d])} (hA : MeasurableSet A) (hAε : ∀ p ∈ A, ε < ‖p.1‖) :
    MeasurableSet ((fun p : E[d] × E[d] ↦ twoBodyMap ε s p.1 p.2) '' A) ∧
      volume ((fun p : E[d] × E[d] ↦ twoBodyMap ε s p.1 p.2) '' A) = volume A := by
  have : (volume : Measure (E[d] × E[d])).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure E[d]).prod volume).IsAddHaarMeasure
  have hsub : A ⊆ {p | ε ≤ ‖p.1‖} \ {p | ‖p.1‖ = ε ∧ inner ℝ p.1 p.2 < 0} := fun p hp ↦
    ⟨(hAε p hp).le, fun h ↦ (hAε p hp).ne' h.1⟩
  exact ⟨hA.image_of_measurable_injOn (measurable_twoBodyMap ε s)
    ((injOn_twoBodyMap hε).mono hsub), addHaar_image_twoBodyMap hε hAε⟩

/-- The two-body map, read on relative states in `X × E`, preserves the volume of the measurable
sets of states off contact whose motion stays below the injectivity radius. -/
private theorem volume_image_relativeMap (hε : 0 ≤ ε) (hs : 0 ≤ s) {A : Set (X × E[d])}
    (hAU : A ⊆ relativeDomain d X ε s) (hA : MeasurableSet A) :
    volume (relativeMap ε s '' A) = volume A := by
  let c : E[d] × E[d] → X × E[d] := Prod.map cover id
  let B : E[d] × E[d] → E[d] × E[d] := fun p ↦ twoBodyMap ε s p.1 p.2
  have hρ : ∀ r ∈ A, ‖r.1‖ₑ < radius d X := fun r hr ↦ by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))).trans_lt (hAU hr).2
  -- The states of `A` are the images of their lifts `A'`.
  let A' : Set (E[d] × E[d]) := c ⁻¹' A ∩ liftedStates d X
  have hA' : MeasurableSet A' := (measurePreserving_cover_prodMap.measurable hA).inter
    (Metric.isOpen_eball.measurableSet.prod .univ)
  have hlift : ∀ r ∈ A, ((shortLift r.1, r.2) : E[d] × E[d]) ∈ A' := fun r hr ↦ by
    refine ⟨?_, mem_liftedStates.2 ?_⟩
    · simpa [c, cover_shortLift (hρ r hr)] using hr
    · rw [← ofReal_norm, norm_shortLift (hρ r hr), ofReal_norm]
      exact hρ r hr
  have hcA' : c '' A' = A := by
    refine (image_subset_iff.2 inter_subset_left).antisymm fun r hr ↦ ⟨_, hlift r hr, ?_⟩
    simp [c, cover_shortLift (hρ r hr)]
  have himage : relativeMap ε s '' A = c '' (B '' A') := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨_, ⟨_, hlift r hr, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨c p, hp.1, by simp [relativeMap, c, B, shortLift_cover (mem_liftedStates.1 hp.2)]⟩
  have hdom : ∀ p ∈ A', ε < ‖p.1‖ ∧ ENNReal.ofReal (‖p.1‖ + s * ‖p.2‖) < radius d X := by
    intro p hp
    have hn : ‖(cover (X := X)) p.1‖ = ‖p.1‖ :=
      norm_cover_eq (by simpa only [ofReal_norm] using mem_liftedStates.1 hp.2)
    have h : ε < ‖(cover (X := X)) p.1‖ ∧
      ENNReal.ofReal (‖(cover (X := X)) p.1‖ + s * ‖p.2‖) < radius d X := hAU hp.1
    rwa [hn] at h
  -- The relative motion starts off contact and stays in the injectivity ball.
  have hBU : B '' A' ⊆ liftedStates d X := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_liftedStates, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_lt (hdom p hp).2
    exact (norm_le_norm_add_norm_sub' _ p.1).trans
      (add_le_add_right (norm_twoBodyMap_fst_sub_le hε (hdom p hp).1.le hs) _)
  obtain ⟨hBA', hvol⟩ :=
    measurableSet_and_volume_image_twoBodyMap hε s hA' fun p hp ↦ (hdom p hp).1
  rw [himage, volume_image_cover_prodMap hBA' hBU, hvol,
    ← volume_image_cover_prodMap (X := X) hA' inter_subset_right, hcA']

/-! ### Relative coordinates -/

/-- The state of the second particle after the pair map, as a function of its state `z` and of the
relative state `r` of the pair. -/
private noncomputable def fibreMap (ε s : ℝ) (r z : X × E[d]) : X × E[d] :=
  (z.1 + cover ((2 : ℝ)⁻¹ • (s • (r.2 + (2 : ℝ) • z.2) -
      ((twoBodyMap ε s (shortLift r.1) r.2).1 - shortLift r.1))),
    z.2 + (2 : ℝ)⁻¹ • (r.2 - (twoBodyMap ε s (shortLift r.1) r.2).2))

private theorem measurable_fibreMap (ε s : ℝ) :
    Measurable (uncurry (fibreMap (X := X) (d := d) ε s)) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  unfold fibreMap uncurry
  fun_prop

/-- The fibre maps of the pair map preserve volume: they translate the velocity by a constant and
the position by a function of the velocity. -/
private theorem measurePreserving_fibreMap (ε s : ℝ) (r : X × E[d]) :
    MeasurePreserving (fibreMap ε s r) volume volume := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have := isAddLeftInvariant_volume (d := d) (X := X)
  have hskew := (measurePreserving_add_right (volume : Measure E[d])
    ((2 : ℝ)⁻¹ • (r.2 - (twoBodyMap ε s (shortLift r.1) r.2).2))).skew_product
    (μc := (volume : Measure X)) (μd := volume)
    (g := fun v x ↦ x + cover ((2 : ℝ)⁻¹ • (s • (r.2 + (2 : ℝ) • v) -
      ((twoBodyMap ε s (shortLift r.1) r.2).1 - shortLift r.1)))) (by fun_prop)
    (.of_forall fun v ↦ (measurePreserving_add_right volume _).map_eq)
  exact (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap

/-- The pair map in relative coordinates: a skew product over the relative motion. -/
private noncomputable def skewMap (ε s : ℝ) (i j : Fin N)
    (p : (X × E[d]) × ({k : Fin N // k ≠ i} → X × E[d])) :
    (X × E[d]) × ({k : Fin N // k ≠ i} → X × E[d]) :=
  (relativeMap ε s p.1, fun k ↦ if k.val = j then fibreMap ε s p.1 (p.2 k) else p.2 k)

private theorem measurePreserving_skewMap (hε : 0 ≤ ε) (hs : 0 ≤ s) (i j : Fin N) :
    MeasurePreserving (skewMap (X := X) (d := d) ε s i j)
      (volume.restrict (relativeDomain d X ε s ×ˢ univ))
      (volume.restrict ((relativeMap ε s '' relativeDomain d X ε s) ×ˢ univ)) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have hbase := (measurable_relativeMap ε s).measurePreserving_restrict_image
    (μ := (volume : Measure (X × E[d]))) (ν := volume) (measurableSet_relativeDomain ε s)
    fun _ ↦ volume_image_relativeMap hε hs
  have h := hbase.skew_product
    (μc := (volume : Measure ({k : Fin N // k ≠ i} → X × E[d]))) (μd := volume)
    (g := fun r q k ↦ if k.val = j then fibreMap ε s r (q k) else q k)
    (by
      refine measurable_pi_iff.2 fun k ↦ ?_
      by_cases hk : k.val = j
      · simp only [uncurry_def, hk, ↓reduceIte]
        exact (measurable_fibreMap ε s).comp
          (f := fun p : (X × E[d]) × ({k : Fin N // k ≠ i} → X × E[d]) ↦ (p.1, p.2 k))
          (by fun_prop)
      · simp only [uncurry_def, hk, ↓reduceIte]
        fun_prop)
    (.of_forall fun r ↦ by
      refine (measurePreserving_pi (fun _ ↦ volume) (fun _ ↦ volume)
        (f := fun (k : {k : Fin N // k ≠ i}) z ↦ if k.val = j then fibreMap ε s r z else z)
        fun k ↦ ?_).map_eq
      by_cases hk : k.val = j
      · simp only [hk, ↓reduceIte]
        exact measurePreserving_fibreMap ε s r
      · simp only [hk, ↓reduceIte]
        exact MeasurePreserving.id _)
  rw [← Measure.restrict_univ (μ := (volume : Measure ({k : Fin N // k ≠ i} → X × E[d]))),
    Measure.prod_restrict, Measure.prod_restrict] at h
  exact h

/-- In relative coordinates the pair map is the skew product `skewMap`, as long as the relative
position has a short lift. -/
private theorem piSplitAtSub_pairMap (hij : i ≠ j)
    (s : ℝ) {Z : Fin N → X × E[d]} (hρ : ‖(Z i).1 - (Z j).1‖ₑ < radius d X) :
    MeasurableEquiv.piSplitAtSub hij (pairMap d ε s i j Z) =
      skewMap ε s i j (MeasurableEquiv.piSplitAtSub hij Z) := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun k ↦ ?_)
  · simp only [MeasurableEquiv.piSplitAtSub_apply, skewMap, relativeMap, Prod.fst_sub,
      Prod.snd_sub, pairMap_fst_sub hρ s, relativeMotion_def, Prod.map_fst]
  · simp only [MeasurableEquiv.piSplitAtSub_apply, skewMap, relativeMap, Prod.fst_sub,
      Prod.snd_sub, pairMap_snd_sub ε s Z, relativeMotion_def, Prod.map_snd, id_eq]
  · by_cases hk : k.val = j
    · obtain ⟨k, hki⟩ := k
      subst hk
      simp only [MeasurableEquiv.piSplitAtSub_apply, skewMap, fibreMap, ↓reduceIte,
        pairMap_apply_right, relativeMotion_def, Prod.fst_sub, Prod.snd_sub]
      refine Prod.ext ?_ ?_
      · simp only
        congr 3
        module
      · simp only
        module
    · simp [skewMap, hk, pairMap_apply_of_ne _ _ k.property hk]

/-! ### Volume preservation -/

/-- The configurations with `i` and `j` at contact are null, for `0 ≤ ε`. -/
private theorem volume_pairContact_eq_zero (hd : 0 < d) (hε : 0 ≤ ε)
    (hρ : ENNReal.ofReal ε < radius d X) (hij : i ≠ j) :
    volume {Z : Fin N → X × E[d] | dist (Z i).1 (Z j).1 = ε} = 0 := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [volume_pi_prod_eq_pi]
  refine Measure.pi_pairContact_eq_zero volume volume (fun x ↦ ?_) hij
  rcases hε.eq_or_lt with rfl | hε
  · refine measure_mono_null Metric.sphere_subset_closedBall ?_
    rw [volume_closedBall_eq x hρ, Metric.closedBall_zero]
    exact measure_singleton _
  · exact volume_sphere_eq_zero x hε hρ

/-- A diameter `ε` with a configuration in the domain of the pair map at a time `0 ≤ s` is below the
injectivity radius. -/
private theorem ofReal_lt_radius_of_mem_pairMapDomain (hs : 0 ≤ s) {Z : Fin N → X × E[d]}
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) : ENNReal.ofReal ε < radius d X := by
  have h := mem_pairMapDomain_iff.1 hZ
  exact (ENNReal.ofReal_le_ofReal (h.1.trans (le_add_of_nonneg_right (by positivity)))).trans_lt h.2

/-- **The exceptional set of `injOn_pairMap` is null**: for distinct particles `i ≠ j`, a diameter
`0 ≤ ε` and a time `0 ≤ s`, the configurations of the domain of the pair map `P^{ij}_s` in which
`i` and `j` are at contact with negative normal relative velocity have volume zero. -/
theorem volume_pairMapDomain_inter_contact_normalVelocity_neg_eq_zero (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hij : i ≠ j) :
    volume (pairMapDomain (X := X) d ε s i j ∩
      {Z | dist (Z i).1 (Z j).1 = ε ∧ normalVelocity d ε Z i j < 0}) = 0 := by
  rcases (pairMapDomain (X := X) d ε s i j ∩
      {Z | dist (Z i).1 (Z j).1 = ε ∧ normalVelocity d ε Z i j < 0}).eq_empty_or_nonempty with
    h | ⟨Z₀, hZ₀, -, hn⟩
  · rw [h, measure_empty]
  rcases d.eq_zero_or_pos with rfl | hd
  · -- In dimension zero the velocities vanish, so the normal velocity is zero.
    rw [normalVelocity_def, Subsingleton.elim ((Z₀ i).2 - (Z₀ j).2) 0, inner_zero_left] at hn
    exact absurd hn (lt_irrefl 0)
  exact measure_mono_null (fun Z hZ ↦ hZ.2.1)
    (volume_pairContact_eq_zero hd hε (ofReal_lt_radius_of_mem_pairMapDomain hs hZ₀) hij)

/-- The images under the pair map of the configurations with `i` and `j` at contact are null: free
motion backwards from such an image leads to a contact. -/
private theorem volume_image_pairMap_contact_eq_zero (hd : 0 < d) (hε : 0 ≤ ε)
    (hρ : ENNReal.ofReal ε < radius d X) (hij : i ≠ j) (s : ℝ) :
    volume (pairMap (X := X) d ε s i j '' {Z | dist (Z i).1 (Z j).1 = ε}) = 0 := by
  have h := (measurePreserving_freeFlow (d := d) (X := X) (N := N) (-s)).preimage_null
    (volume_pairContact_eq_zero hd hε hρ hij)
  refine measure_mono_null ?_ h
  rintro _ ⟨Z, hZ, rfl⟩
  rw [mem_ofPred_eq, dist_eq_norm] at hZ
  have hlt : ‖(Z i).1 - (Z j).1‖ₑ < radius d X := by rwa [← ofReal_norm, hZ]
  -- Free motion backwards for time `s` moves the relative position back by `s` times the final
  -- relative velocity.
  have hback : (freeFlow d X N (-s) (pairMap d ε s i j Z) i).1 -
      (freeFlow d X N (-s) (pairMap d ε s i j Z) j).1 =
        cover ((relativeMotion d ε s i j Z).1 - s • (relativeMotion d ε s i j Z).2) := by
    rw [freeFlow_apply, freeFlow_apply, add_sub_add_comm, pairMap_fst_sub hlt, ← map_sub,
      ← smul_sub, pairMap_snd_sub, ← map_add, neg_smul, ← sub_eq_add_neg]
  -- From a contact state, this undoes the motion back to the contact.
  rw [mem_preimage, mem_ofPred_eq, dist_eq_norm, hback, relativeMotion_def,
    twoBodyMap_fst_sub_smul_snd_of_norm_eq s ((norm_shortLift hlt).trans hZ), cover_shortLift hlt,
    hZ]

/-- Off contact, the pair map preserves the volume of the measurable subsets of its domain. -/
private theorem volume_image_pairMap_of_lt (hε : 0 ≤ ε) (hs : 0 ≤ s) (hij : i ≠ j)
    {A : Set (Fin N → X × E[d])} (hAD : A ⊆ pairMapDomain (X := X) d ε s i j)
    (hAε : ∀ Z ∈ A, ε < dist (Z i).1 (Z j).1) (hA : MeasurableSet A) :
    volume (pairMap d ε s i j '' A) = volume A := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have := isAddLeftInvariant_volume (d := d) (X := X)
  have : (volume : Measure (X × E[d])).IsAddRightInvariant :=
    inferInstanceAs ((volume : Measure X).prod (volume : Measure E[d])).IsAddRightInvariant
  let T := MeasurableEquiv.piSplitAtSub (β := X × E[d]) hij
  have hT : MeasurePreserving T volume volume := measurePreserving_piSplitAtSub volume hij
  let U := relativeDomain d X ε s ×ˢ (univ : Set ({k : Fin N // k ≠ i} → X × E[d]))
  let V := (relativeMap (X := X) (d := d) ε s '' relativeDomain d X ε s) ×ˢ
    (univ : Set ({k : Fin N // k ≠ i} → X × E[d]))
  have hU : ∀ Z ∈ T ⁻¹' U, Z ∈ pairMapDomain (X := X) d ε s i j ∧ ε < dist (Z i).1 (Z j).1 := by
    intro Z hZ
    have h : ε < ‖(Z i).1 - (Z j).1‖ ∧ ENNReal.ofReal
        (‖(Z i).1 - (Z j).1‖ + s * ‖(Z i).2 - (Z j).2‖) < radius d X := by
      simpa only [T, U, relativeDomain, mem_ofPred_eq, mem_preimage, mem_prod,
        MeasurableEquiv.piSplitAtSub_apply, Prod.fst_sub, Prod.snd_sub, mem_univ, and_true] using hZ
    rw [← dist_eq_norm] at h
    exact ⟨mem_pairMapDomain_iff.2 ⟨h.1.le, h.2⟩, h.1⟩
  have hAU : A ⊆ T ⁻¹' U := fun Z hZ ↦ by
    have h : ε < dist (Z i).1 (Z j).1 ∧ ENNReal.ofReal
        (dist (Z i).1 (Z j).1 + s * ‖(Z i).2 - (Z j).2‖) < radius d X :=
      ⟨hAε Z hZ, (mem_pairMapDomain_iff.1 (hAD hZ)).2⟩
    rw [dist_eq_norm] at h
    simpa only [T, U, relativeDomain, mem_ofPred_eq, mem_preimage, mem_prod,
      MeasurableEquiv.piSplitAtSub_apply, Prod.fst_sub, Prod.snd_sub, mem_univ, and_true] using h
  have hcomm : ∀ Z ∈ T ⁻¹' U, T (pairMap d ε s i j Z) = skewMap ε s i j (T Z) := fun Z hZ ↦
    piSplitAtSub_pairMap hij s (enorm_sub_lt_radius_of_mem_pairMapDomain hs (hU Z hZ).1)
  -- The pair map is measure preserving, being the skew product read in relative coordinates.
  have hP : MeasurePreserving (pairMap (X := X) d ε s i j) (volume.restrict (T ⁻¹' U))
      (volume.restrict (T ⁻¹' V)) := by
    have h₁ := hT.restrict_preimage_emb T.measurableEmbedding U
    have h₂ := (hT.restrict_preimage_emb T.measurableEmbedding V).symm
    have hUm : MeasurableSet U := (measurableSet_relativeDomain ε s).prod .univ
    refine (h₂.comp ((measurePreserving_skewMap hε hs i j).comp h₁)).congr
      (measurable_pairMap ε s i j) ?_
    filter_upwards [ae_restrict_mem (T.measurable hUm)] with Z hZ
    rw [comp_apply, comp_apply, ← hcomm Z hZ, MeasurableEquiv.symm_apply_apply]
  have : BorelSpace (X × E[d]) := Prod.borelSpace
  have : BorelSpace (Fin N → X × E[d]) := Pi.borelSpace
  have : MeasurableSpace.CountablySeparated (Fin N → X × E[d]) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  refine hP.measure_image_of_injOn ((injOn_pairMap hε hs).mono fun Z hZ ↦ ?_) hAU hA
    fun Z hZ ↦ ?_
  · exact ⟨(hU Z hZ).1, fun h ↦ (hU Z hZ).2.ne' h.1⟩
  · rw [mem_preimage, hcomm Z (hAU hZ)]
    exact ⟨mem_image_of_mem _ (hAU hZ).1, mem_univ _⟩

/-- **The pair map preserves volume.** For distinct particles `i ≠ j`, a diameter `0 ≤ ε` and a
time `0 ≤ s`, the image under the pair map `P^{ij}_s` of a measurable subset of its domain has the
volume of that subset. -/
theorem volume_image_pairMap (hε : 0 ≤ ε) (hs : 0 ≤ s) (hij : i ≠ j)
    {A : Set (Fin N → X × E[d])} (hAD : A ⊆ pairMapDomain (X := X) d ε s i j)
    (hA : MeasurableSet A) : volume (pairMap d ε s i j '' A) = volume A := by
  rcases d.eq_zero_or_pos with rfl | hd
  · -- In dimension zero the phase space is a point.
    have : Subsingleton X := (surjective_cover (d := 0) (X := X)).subsingleton
    rw [show pairMap (X := X) 0 ε s i j = id from funext fun _ ↦ Subsingleton.elim _ _, image_id]
  have := secondCountableTopology_of_cover (d := d) (X := X)
  rcases A.eq_empty_or_nonempty with rfl | ⟨Z₀, hZ₀⟩
  · rw [image_empty]
  have hρ : ENNReal.ofReal ε < radius d X := ofReal_lt_radius_of_mem_pairMapDomain hs (hAD hZ₀)
  let C : Set (Fin N → X × E[d]) := {Z | dist (Z i).1 (Z j).1 = ε}
  have hC : MeasurableSet C := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hC₀ : volume C = 0 := volume_pairContact_eq_zero hd hε hρ hij
  have hCP : volume (pairMap (X := X) d ε s i j '' (A ∩ C)) = 0 :=
    measure_mono_null (image_mono inter_subset_right)
      (volume_image_pairMap_contact_eq_zero hd hε hρ hij s)
  have hlt : ∀ Z ∈ A \ C, ε < dist (Z i).1 (Z j).1 := fun Z hZ ↦
    (mem_pairMapDomain_iff.1 (hAD hZ.1)).1.lt_of_ne fun h ↦ hZ.2 h.symm
  calc volume (pairMap d ε s i j '' A)
      = volume (pairMap (X := X) d ε s i j '' (A \ C) ∪ pairMap d ε s i j '' (A ∩ C)) := by
        rw [← image_union, sdiff_union_inter]
    _ = volume (pairMap (X := X) d ε s i j '' (A \ C)) :=
        le_antisymm ((measure_union_le _ _).trans_eq (by rw [hCP, add_zero]))
          (measure_mono subset_union_left)
    _ = volume (A \ C) :=
        volume_image_pairMap_of_lt hε hs hij (sdiff_subset.trans hAD) hlt (hA.diff hC)
    _ = volume A := measure_sdiff_null hC₀

/-- **The pair map is measure preserving onto its image.** For distinct particles `i ≠ j`, a
diameter `0 ≤ ε`, a time `0 ≤ s` and a measurable subset `A` of the domain of the pair map
`P^{ij}_s`, for instance the whole domain, `P^{ij}_s` is measure preserving from the volume
restricted to `A` to the volume restricted to the image of `A`. -/
theorem measurePreserving_pairMap (hε : 0 ≤ ε) (hs : 0 ≤ s) (hij : i ≠ j)
    {A : Set (Fin N → X × E[d])} (hAD : A ⊆ pairMapDomain (X := X) d ε s i j)
    (hA : MeasurableSet A) :
    MeasurePreserving (pairMap d ε s i j) (volume.restrict A)
      (volume.restrict (pairMap d ε s i j '' A)) :=
  (measurable_pairMap ε s i j).measurePreserving_restrict_image hA fun _ hB hBm ↦
    volume_image_pairMap hε hs hij (hB.trans hAD) hBm

end TauCeti.HardSphere
