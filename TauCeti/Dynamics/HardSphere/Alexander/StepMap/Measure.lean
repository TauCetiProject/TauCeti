/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Alexander.StepMap.Basic
import TauCeti.Dynamics.Ergodic.MeasurePreserving.Image
import TauCeti.Dynamics.HardSphere.FreeFlow.Measure
import TauCeti.Dynamics.HardSphere.PairMap.Measure

/-!
# The step map preserves volume

The step map `Φ_t` (`TauCeti.HardSphere.stepMap`) of the set `S_{δ,R}`
(`TauCeti.HardSphere.shortTimeSet`) is Borel (`TauCeti.HardSphere.measurable_stepMap`). For
`ε + 4 R δ` below the injectivity radius and `t ∈ [0, δ]`, every measurable subset of `S_{δ,R}` has
the volume of its image (`TauCeti.HardSphere.volume_image_stepMap`), and for a measurable
`A ⊆ S_{δ,R}` the step map is measure preserving from the volume restricted to `A` to the volume
restricted to `Φ_t(A)` (`TauCeti.HardSphere.measurePreserving_stepMap`).

On the piece of `S_{δ,R}` with a given matching of the near pairs, the step map is the composition
of the free motion of the particles without near partner and of the pair maps of the near pairs.
Each of them preserves volume. The images of the pieces are disjoint, since the step map is
injective on `S_{δ,R}`.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the proof of Proposition 4.1.1).
-/

public section

open Function MeasureTheory Set

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

/-! ### Measurability -/

/-- The near partner is a Borel function of the configuration. -/
@[fun_prop]
theorem measurable_nearPartner {N : ℕ} {X V : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [MeasurableSpace V] (r : ℝ) :
    Measurable (nearPartner r : (Fin N → X × V) → Fin N → Fin N) := by
  -- The near partners are a function of the finite matrix of the near pairs.
  let F (M : Fin N → Fin N → Prop) : Fin N → Fin N :=
    Set.pairPartner {p | ∃ i j, p = s(i, j) ∧ i ≠ j ∧ M i j}
  have hF : (nearPartner r : (Fin N → X × V) → Fin N → Fin N) =
      F ∘ fun Z i j ↦ dist (Z i).1 (Z j).1 ≤ r := by
    funext Z i
    rw [nearPartner_def]
    refine congrArg (fun P : Set (Sym2 (Fin N)) ↦ P.pairPartner i) ?_
    ext p
    induction p using Sym2.ind with
    | mk a b =>
      refine ⟨fun h ↦ ⟨a, b, rfl, mk_mem_nearPairs.1 h⟩, ?_⟩
      rintro ⟨i, j, hp, h⟩
      exact hp ▸ mk_mem_nearPairs.2 h
  rw [hF]
  refine (Measurable.of_discrete (f := F)).comp (measurable_pi_iff.2 fun i ↦
    measurable_pi_iff.2 fun j ↦ measurableSet_setOfPred.1 (measurableSet_le ?_ ?_)) <;> fun_prop

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε δ R s t : ℝ}

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The free flow of one particle is a Borel function of the configuration. -/
private theorem measurable_freeFlow_apply (s : ℝ) (i : Fin N) :
    Measurable fun Z : Fin N → X × E[d] ↦ freeFlow d X N s Z i :=
  (measurable_pi_apply i).comp (measurePreserving_freeFlow s).measurable

/-- The state of one particle after a pair map is a Borel function of the configuration. -/
private theorem measurable_pairMap_apply (ε s : ℝ) (i j k : Fin N) :
    Measurable fun Z : Fin N → X × E[d] ↦ pairMap d ε s i j Z k :=
  (measurable_pi_apply k).comp (measurable_pairMap ε s i j)

/-- The step map is Borel. -/
@[fun_prop]
theorem measurable_stepMap (ε r s : ℝ) : Measurable (stepMap (N := N) (X := X) d ε r s) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  refine measurable_pi_iff.2 fun i ↦ ?_
  -- Only the finitely many values of the near partner of `i` occur.
  have h : Measurable fun p : (Fin N → X × E[d]) × Fin N ↦
      if p.2 = i then freeFlow d X N s p.1 i else pairMap d ε s i p.2 p.1 i := by
    refine measurable_from_prod_countable_left fun j ↦ ?_
    by_cases hj : j = i
    · simpa only [hj, ↓reduceIte] using measurable_freeFlow_apply s i
    · simpa only [hj, ↓reduceIte] using measurable_pairMap_apply ε s i j i
  convert h.comp (measurable_id.prodMk ((measurable_pi_apply i).comp (measurable_nearPartner r)))
    using 1
  funext Z
  by_cases hi : nearPartner r Z i = i
  · simp [stepMap_apply_of_nearPartner_eq_self hi, hi]
  · simp [stepMap_apply_of_nearPartner_ne_self hi, hi]

/-! ### The step map for a given matching -/

section Block

variable {e : Fin N → Fin N} {P : Finset (Fin N)}

/-- The motion for the time `s` in which the particles fixed by `e` move freely, the pairs
`{i, e i}` with a member in `P` move by their pair maps, and the other particles stay. -/
private noncomputable def blockStep (d : ℕ) [FlatPositionSpace d X] (ε s : ℝ) (e : Fin N → Fin N)
    (P : Finset (Fin N)) (Z : Fin N → X × E[d]) : Fin N → X × E[d] :=
  fun k ↦ if e k = k then freeFlow d X N s Z k
    else if k ∈ P ∨ e k ∈ P then pairMap d ε s k (e k) Z k else Z k

private theorem blockStep_of_fixed {k : Fin N} (hk : e k = k) (ε s : ℝ) (P : Finset (Fin N))
    (Z : Fin N → X × E[d]) : blockStep d ε s e P Z k = freeFlow d X N s Z k := by
  simp only [blockStep, hk, ↓reduceIte]

private theorem blockStep_of_mem {k : Fin N} (hk : e k ≠ k) (hP : k ∈ P ∨ e k ∈ P) (ε s : ℝ)
    (Z : Fin N → X × E[d]) : blockStep d ε s e P Z k = pairMap d ε s k (e k) Z k := by
  simp only [blockStep, hk, hP, ↓reduceIte]

private theorem blockStep_of_notMem {k : Fin N} (hk : e k ≠ k) (hP : ¬ (k ∈ P ∨ e k ∈ P))
    (ε s : ℝ) (Z : Fin N → X × E[d]) : blockStep d ε s e P Z k = Z k := by
  simp only [blockStep, hk, hP, ↓reduceIte]

private theorem measurable_blockStep (ε s : ℝ) (e : Fin N → Fin N) (P : Finset (Fin N)) :
    Measurable (blockStep (X := X) d ε s e P) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  by_cases hk : e k = k
  · simpa only [blockStep_of_fixed hk] using measurable_freeFlow_apply s k
  by_cases hP : k ∈ P ∨ e k ∈ P
  · simpa only [blockStep_of_mem hk hP] using
      measurable_pairMap_apply ε s k (e k) k
  · simpa only [blockStep_of_notMem hk hP] using measurable_pi_apply k

/-- Adding a new pair to `P` composes the motion with the pair map of this pair. -/
private theorem blockStep_insert (he : Involutive e) {i : Fin N} (hi : e i ≠ i)
    (hP : ¬ (i ∈ P ∨ e i ∈ P)) (ε s : ℝ) (Z : Fin N → X × E[d]) :
    blockStep d ε s e (insert i P) Z = pairMap d ε s i (e i) (blockStep d ε s e P Z) := by
  have hei : e (e i) ≠ e i := fun h ↦ hi (he.injective h)
  have hP' : ¬ (e i ∈ P ∨ e (e i) ∈ P) := by rwa [he i, or_comm]
  obtain ⟨h₁, h₂⟩ := pairMap_congr (d := d) ε s (blockStep_of_notMem hi hP ε s Z)
    (blockStep_of_notMem hei hP' ε s Z)
  funext k
  by_cases hki : k = i
  · subst hki
    rw [h₁, blockStep_of_mem hi (.inl (Finset.mem_insert_self _ _))]
  by_cases hke : k = e i
  · subst hke
    rw [h₂, blockStep_of_mem hei (.inr (by rw [he i]; exact Finset.mem_insert_self _ _)), he i,
      pairMap_swap]
  rw [pairMap_apply_of_ne _ _ hki hke]
  have hek : e k ≠ i := fun h ↦ hke (by rw [← h, he k])
  simp only [blockStep, Finset.mem_insert, hki, hek, false_or]

/-- Adding a fixed particle or a pair that is already present does not change the motion. -/
private theorem blockStep_insert_of_mem (he : Involutive e) {i : Fin N}
    (hi : e i ≠ i → i ∈ P ∨ e i ∈ P) (ε s : ℝ) :
    blockStep (X := X) d ε s e (insert i P) = blockStep d ε s e P := by
  funext Z k
  by_cases hk : e k = k
  · rw [blockStep_of_fixed hk, blockStep_of_fixed hk]
  have h : (k ∈ insert i P ∨ e k ∈ insert i P) ↔ (k ∈ P ∨ e k ∈ P) := by
    simp only [Finset.mem_insert]
    refine ⟨?_, by tauto⟩
    rintro ((rfl | h) | (rfl | h))
    · exact hi hk
    · exact .inl h
    · have := hi (by rw [he k]; exact Ne.symm hk)
      rwa [he k, or_comm] at this
    · exact .inr h
  simp only [blockStep, h]

/-- The free motion of the particles fixed by `e` preserves the volume of sets. -/
private theorem volume_image_blockStep_empty (ε s : ℝ) (e : Fin N → Fin N)
    {A : Set (Fin N → X × E[d])} (hA : MeasurableSet A) :
    volume (blockStep d ε s e ∅ '' A) = volume A := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have : BorelSpace (X × E[d]) := Prod.borelSpace
  have : BorelSpace (Fin N → X × E[d]) := Pi.borelSpace
  have : MeasurableSpace.CountablySeparated (Fin N → X × E[d]) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  have h0 (k : Fin N) : ¬ (k ∈ (∅ : Finset (Fin N)) ∨ e k ∈ (∅ : Finset (Fin N))) := by simp
  have hinj : Injective (blockStep (X := X) d ε s e ∅) := by
    intro Z Z' h
    funext k
    have hk := congrFun h k
    by_cases hek : e k = k
    · rw [blockStep_of_fixed hek, blockStep_of_fixed hek, freeFlow_apply, freeFlow_apply,
        Prod.mk.injEq] at hk
      have hx := hk.1
      rw [hk.2, add_left_inj] at hx
      exact Prod.ext hx hk.2
    · rwa [blockStep_of_notMem hek (h0 k), blockStep_of_notMem hek (h0 k)] at hk
  have hP : MeasurePreserving (blockStep (X := X) d ε s e ∅) volume volume := by
    have h (k : Fin N) : MeasurePreserving (fun z : X × E[d] ↦
        if e k = k then (z.1 + cover (s • z.2), z.2) else z) volume volume := by
      by_cases hek : e k = k
      · simp only [hek, ↓reduceIte]
        rw [Measure.volume_eq_prod]
        exact measurePreserving_add_cover_smul s volume
      · simp only [hek, ↓reduceIte]
        exact MeasurePreserving.id _
    convert volume_preserving_pi h using 1
    funext Z k
    by_cases hek : e k = k
    · simp only [blockStep_of_fixed hek, hek, ↓reduceIte, freeFlow_apply]
    · simp only [blockStep_of_notMem hek (h0 k), hek, ↓reduceIte]
  exact MeasurePreserving.measure_image_of_injOn (U := univ) (V := univ) (A := A)
    (by simpa only [Measure.restrict_univ] using hP) hinj.injOn (subset_univ A) hA
    (mapsTo_univ _ _)

/-- **The motion for a given matching preserves the volume** of a set of configurations whose pairs
are in the domains of their pair maps, when the motion of all pairs is injective on it. -/
private theorem volume_image_blockStep (hε : 0 ≤ ε) (hs : 0 ≤ s) (he : Involutive e)
    {A : Set (Fin N → X × E[d])} (hA : MeasurableSet A)
    (hdom : ∀ Z ∈ A, ∀ i, e i ≠ i → Z ∈ pairMapDomain (X := X) d ε s i (e i))
    (hinj : InjOn (blockStep d ε s e Finset.univ) A) (P : Finset (Fin N)) :
    volume (blockStep d ε s e P '' A) = volume A := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have : BorelSpace (X × E[d]) := Prod.borelSpace
  have : BorelSpace (Fin N → X × E[d]) := Pi.borelSpace
  have : MeasurableSpace.CountablySeparated (Fin N → X × E[d]) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  -- The motion of the pairs of `P` determines the motion of all pairs.
  have hinjP (P : Finset (Fin N)) : InjOn (blockStep d ε s e P) A := by
    intro Z hZ Z' hZ' h
    refine hinj hZ hZ' (funext fun k ↦ ?_)
    have hk := congrFun h k
    by_cases hek : e k = k
    · rw [blockStep_of_fixed hek, blockStep_of_fixed hek] at hk ⊢
      exact hk
    rw [blockStep_of_mem hek (.inl (Finset.mem_univ k)),
      blockStep_of_mem hek (.inl (Finset.mem_univ k))]
    by_cases hP : k ∈ P ∨ e k ∈ P
    · rwa [blockStep_of_mem hek hP, blockStep_of_mem hek hP] at hk
    have hek' : e (e k) ≠ e k := fun h ↦ hek (he.injective h)
    have hP' : ¬ (e k ∈ P ∨ e (e k) ∈ P) := by rwa [he k, or_comm]
    have hk' := congrFun h (e k)
    rw [blockStep_of_notMem hek hP, blockStep_of_notMem hek hP] at hk
    rw [blockStep_of_notMem hek' hP', blockStep_of_notMem hek' hP'] at hk'
    exact (pairMap_congr ε s hk hk').1
  induction P using Finset.induction_on with
  | empty => exact volume_image_blockStep_empty ε s e hA
  | insert i P _ ih =>
    by_cases hi : e i ≠ i ∧ ¬ (i ∈ P ∨ e i ∈ P)
    · have hei : e (e i) ≠ e i := fun h ↦ hi.1 (he.injective h)
      have hP' : ¬ (e i ∈ P ∨ e (e i) ∈ P) := by rw [he i, or_comm]; exact hi.2
      have hcomp : blockStep (X := X) d ε s e (insert i P) =
          pairMap d ε s i (e i) ∘ blockStep d ε s e P :=
        funext fun Z ↦ blockStep_insert he hi.1 hi.2 ε s Z
      rw [hcomp, image_comp, volume_image_pairMap hε hs (Ne.symm hi.1) ?_
        (hA.image_of_measurable_injOn (measurable_blockStep ε s e P) (hinjP P)), ih]
      rintro _ ⟨Z, hZ, rfl⟩
      rw [mem_pairMapDomain_iff, blockStep_of_notMem hi.1 hi.2, blockStep_of_notMem hei hP']
      exact mem_pairMapDomain_iff.1 (hdom Z hZ i hi.1)
    · rw [blockStep_insert_of_mem he (fun h ↦ not_not.1 fun h' ↦ hi ⟨h, h'⟩), ih]

end Block

/-! ### Volume preservation -/

/-- **The step map preserves volume**: for `t ∈ [0, δ]`, the image under `Φ_t` of a measurable
subset of `S_{δ,R}` has the volume of that subset. -/
theorem volume_image_stepMap (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X) (ht : t ∈ Icc 0 δ)
    {A : Set (Fin N → X × E[d])} (hAS : A ⊆ shortTimeSet d ε δ R N) (hA : MeasurableSet A) :
    volume (stepMap d ε (ε + 2 * R * δ) t '' A) = volume A := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have : BorelSpace (X × E[d]) := Prod.borelSpace
  have : BorelSpace (Fin N → X × E[d]) := Pi.borelSpace
  have : MeasurableSpace.CountablySeparated (Fin N → X × E[d]) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  have hinj := (injOn_stepMap hε hR hρ ht).mono hAS
  -- Cut `A` into the finitely many pieces with given near partners.
  let B (e : Fin N → Fin N) : Set (Fin N → X × E[d]) := A ∩ nearPartner (ε + 2 * R * δ) ⁻¹' {e}
  have hB (e) : MeasurableSet (B e) :=
    hA.inter (measurable_nearPartner _ (measurableSet_singleton e))
  have hBA (e) : B e ⊆ A := inter_subset_left
  have hAB : A = ⋃ e, B e := by
    ext Z
    simp [B]
  have hdisj : Pairwise (Disjoint on B) := fun e e' h ↦
    disjoint_left.2 fun Z hZ hZ' ↦ h (hZ.2.symm.trans hZ'.2)
  have hpiece (e) : volume (stepMap d ε (ε + 2 * R * δ) t '' B e) = volume (B e) := by
    rcases (B e).eq_empty_or_nonempty with h | ⟨Z₀, hZ₀⟩
    · rw [h, image_empty]
    have he : Involutive e := hZ₀.2 ▸ nearPartner_involutive
      (pairwise_nearPairs_of_mem_shortTimeSet (hAS hZ₀.1))
    have hstep : EqOn (stepMap d ε (ε + 2 * R * δ) t) (blockStep d ε t e Finset.univ) (B e) := by
      rintro Z ⟨-, rfl⟩
      funext k
      by_cases hk : nearPartner (ε + 2 * R * δ) Z k = k
      · rw [stepMap_apply_of_nearPartner_eq_self hk, blockStep_of_fixed hk]
      · rw [stepMap_apply_of_nearPartner_ne_self hk, blockStep_of_mem hk (.inl (Finset.mem_univ k))]
    rw [hstep.image_eq]
    refine volume_image_blockStep hε ht.1 he (hB e) ?_ ((hinj.mono (hBA e)).congr hstep) _
    rintro Z ⟨hZ, rfl⟩ i hi
    exact pairMapDomain_anti ht.2 (mem_pairMapDomain_of_mem_shortTimeSet hR (ht.1.trans ht.2) hρ
      (hAS hZ) (Ne.symm hi) (dist_nearPartner_le hi))
  calc volume (stepMap d ε (ε + 2 * R * δ) t '' A)
      = volume (⋃ e, stepMap d ε (ε + 2 * R * δ) t '' B e) := by rw [← image_iUnion, ← hAB]
    _ = ∑' e, volume (stepMap d ε (ε + 2 * R * δ) t '' B e) :=
        measure_iUnion (fun e e' h ↦ disjoint_image_image fun Z hZ Z' hZ' hZZ ↦
          disjoint_left.1 (hdisj h) hZ (hinj (hBA e hZ) (hBA e' hZ') hZZ ▸ hZ'))
          fun e ↦ (hB e).image_of_measurable_injOn (measurable_stepMap _ _ _) (hinj.mono (hBA e))
    _ = ∑' e, volume (B e) := by simp only [hpiece]
    _ = volume A := by rw [← measure_iUnion hdisj hB, ← hAB]

/-- **The step map is measure preserving onto its image**: for `t ∈ [0, δ]` and a measurable subset
`A` of `S_{δ,R}`, for instance `A = S_{δ,R}`, `Φ_t` is measure preserving from the volume restricted
to `A` to the volume restricted to `Φ_t(A)`. -/
theorem measurePreserving_stepMap (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X) (ht : t ∈ Icc 0 δ)
    {A : Set (Fin N → X × E[d])} (hAS : A ⊆ shortTimeSet d ε δ R N) (hA : MeasurableSet A) :
    MeasurePreserving (stepMap d ε (ε + 2 * R * δ) t) (volume.restrict A)
      (volume.restrict (stepMap d ε (ε + 2 * R * δ) t '' A)) :=
  (measurable_stepMap _ _ _).measurePreserving_restrict_image hA fun _ hB hBm ↦
    volume_image_stepMap hε hR hρ ht (hB.trans hAS) hBm

end TauCeti.HardSphere
