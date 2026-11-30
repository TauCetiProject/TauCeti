/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Measurable
public import TauCeti.Dynamics.HardSphere.Configurations.SignedContact
import TauCeti.Dynamics.HardSphere.Configurations.Measure
public import TauCeti.Dynamics.HardSphere.Scattering
public import TauCeti.Dynamics.HardSphere.PositionSpace.Measure

/-!
# Hard-sphere contact scattering and time reversal

Simultaneous scattering applies the pair collision rule on the matching of unordered contacts, with
positions fixed. Time reversal is scattering followed by velocity negation. Both maps are
involutions and preserve the native phase volume. At single contacts, scattering exchanges the two
strict normal-velocity signs and time reversal preserves each sign.
-/

public section

open MeasureTheory Metric Set
open scoped BigOperators

namespace TauCeti.HardSphere

open _root_.HardSphere

noncomputable section

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
    [BorelSpace X] [FlatPositionSpace d X]

/-- Scatter all matching contact pairs simultaneously, leaving all positions fixed. -/
def contactScatter (d : ℕ) [FlatPositionSpace d X] (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    Fin N → X × EuclideanSpace ℝ (Fin d) := by
  classical
  exact if IsContactMatching ε Z then
    fun i ↦ ((Z i).1, (Z i).2 + ∑ j : Fin N,
      if s(i, j) ∈ contactPairs ε Z then
        (scatter (contactNormal d ε (Z i).1 (Z j).1) ((Z i).2, (Z j).2)).1 - (Z i).2
      else 0)
  else Z

@[simp] theorem contactScatter_fst (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (i : Fin N) : (contactScatter d ε Z i).1 = (Z i).1 := by
  classical
  by_cases h : IsContactMatching ε Z <;> simp [contactScatter, h]

/-- Scattering leaves the contact pairs unchanged. -/
@[simp] theorem contactPairs_contactScatter (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactPairs ε (contactScatter d ε Z) = contactPairs ε Z :=
  contactPairs_congr_fst (contactScatter_fst ε Z)

/-- Scattering preserves and reflects the contact-matching condition. -/
@[simp] theorem isContactMatching_contactScatter (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    IsContactMatching ε (contactScatter d ε Z) ↔ IsContactMatching ε Z :=
  isContactMatching_congr_fst (contactScatter_fst ε Z)

/-- Scattering preserves and reflects membership in the closed hard-core set. -/
theorem contactScatter_mem_hardCoreSet_iff (ε δ : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε Z ∈ hardCoreSet δ N ↔ Z ∈ hardCoreSet δ N :=
  mem_hardCoreSet_congr_fst (contactScatter_fst ε Z)

theorem contactScatter_eq_of_not_isContactMatching {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (h : ¬ IsContactMatching ε Z) :
    contactScatter d ε Z = Z := by
  classical
  simp [contactScatter, h]

theorem contactScatter_snd_of_no_partner {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    {i : Fin N} (hi : ∀ j, s(i, j) ∉ contactPairs ε Z) :
    (contactScatter d ε Z i).2 = (Z i).2 := by
  classical
  by_cases h : IsContactMatching ε Z <;> simp [contactScatter, h, hi]

/-- At a matched contact, a particle's scattered velocity is its coordinate of the pair rule. -/
theorem contactScatter_snd_of_partner {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hm : IsContactMatching ε Z) {i j : Fin N} (hj : s(i, j) ∈ contactPairs ε Z) :
    (contactScatter d ε Z i).2 =
      (scatter (contactNormal d ε (Z i).1 (Z j).1) ((Z i).2, (Z j).2)).1 := by
  classical
  simp only [contactScatter, hm, ite_true]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ ite_eq_right (fun hk ↦
    hkj (hm.partner_unique hk hj))) (by simp), ite_eq_left hj]
  abel

/-- The two velocities at a matched contact agree with the oriented pair scattering rule. -/
theorem contactScatter_pair_of_partner {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hm : IsContactMatching ε Z) {i j : Fin N} (hj : s(i, j) ∈ contactPairs ε Z) :
    ((contactScatter d ε Z i).2, (contactScatter d ε Z j).2) =
      scatter (contactNormal d ε (Z i).1 (Z j).1) ((Z i).2, (Z j).2) := by
  have hj' : s(j, i) ∈ contactPairs ε Z := by simpa only [Sym2.eq_swap] using hj
  rw [contactScatter_snd_of_partner hm hj, contactScatter_snd_of_partner hm hj',
    contactNormal_swap ε (Z i).1 (Z j).1, scatter_neg]
  have hswap := congrArg Prod.fst (scatter_swap
    (contactNormal d ε (Z i).1 (Z j).1) ((Z i).2, (Z j).2))
  simp only [Prod.fst_swap] at hswap
  exact Prod.ext rfl hswap

private theorem scatter_contactNormal_scatter {ε : ℝ} {x y : X} (hdist : dist x y = ε)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    scatter (contactNormal d ε x y) (scatter (contactNormal d ε x y) p) = p := by
  by_cases h : 0 < ε ∧ ENNReal.ofReal ε < FlatPositionSpace.radius d X
  · exact scatter_scatter _ (norm_contactNormal h.1 h.2 hdist) _
  · rw [contactNormal_eq_zero_of_invalid hdist h, scatter_zero, LinearMap.id_apply,
      LinearMap.id_apply]

/-- Simultaneous contact scattering is an involution at every diameter. -/
theorem contactScatter_involutive (ε : ℝ) :
    Function.Involutive (contactScatter (X := X) (N := N) d ε) := by
  intro Z
  by_cases hm : IsContactMatching ε Z
  · funext i
    apply Prod.ext (by simp)
    by_cases h : ∃ j, s(i, j) ∈ contactPairs ε Z
    · obtain ⟨j, hj⟩ := h
      have hm' := (isContactMatching_contactScatter ε Z).2 hm
      have hj' : s(i, j) ∈ contactPairs ε (contactScatter d ε Z) := by simpa using hj
      rw [contactScatter_snd_of_partner hm' hj', contactScatter_fst, contactScatter_fst,
        contactScatter_pair_of_partner hm hj,
        scatter_contactNormal_scatter (mk_mem_contactPairs.mp hj).2]
    · have hi j : s(i, j) ∉ contactPairs ε Z := fun hj ↦ h ⟨j, hj⟩
      rw [contactScatter_snd_of_no_partner (fun j ↦ by simpa using hi j),
        contactScatter_snd_of_no_partner hi]
  · rw [contactScatter_eq_of_not_isContactMatching hm,
      contactScatter_eq_of_not_isContactMatching hm]

/-- Two simultaneous scatterings at the same diameter cancel. -/
@[simp]
theorem contactScatter_contactScatter (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε (contactScatter d ε Z) = Z :=
  contactScatter_involutive ε Z

/-- Contact time reversal scatters and then reverses the velocities. -/
def reversal (d : ℕ) [FlatPositionSpace d X] (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    Fin N → X × EuclideanSpace ℝ (Fin d) :=
  negateVelocities (contactScatter d ε Z)

/-- Time reversal is velocity negation after contact scattering. -/
theorem reversal_def (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    reversal d ε Z = negateVelocities (contactScatter d ε Z) := (rfl)

/-- Contact time reversal leaves each position fixed. -/
@[simp] theorem reversal_fst (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (reversal d ε Z i).fst = (Z i).fst := by
  rw [reversal_def, negateVelocities_fst, contactScatter_fst]

/-- Contact time reversal negates each scattered velocity. -/
@[simp] theorem reversal_snd (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (reversal d ε Z i).snd = -(contactScatter d ε Z i).snd := by
  rw [reversal_def, negateVelocities_snd]

/-- Time reversal leaves the contact pairs unchanged. -/
@[simp] theorem contactPairs_reversal (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactPairs ε (reversal d ε Z) = contactPairs ε Z :=
  contactPairs_congr_fst (reversal_fst ε Z)

/-- Time reversal preserves and reflects the contact-matching condition. -/
@[simp] theorem isContactMatching_reversal (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    IsContactMatching ε (reversal d ε Z) ↔ IsContactMatching ε Z :=
  isContactMatching_congr_fst (reversal_fst ε Z)

/-- Time reversal preserves and reflects membership in the closed hard-core set. -/
theorem reversal_mem_hardCoreSet_iff (ε δ : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    reversal d ε Z ∈ hardCoreSet δ N ↔ Z ∈ hardCoreSet δ N :=
  mem_hardCoreSet_congr_fst (reversal_fst ε Z)

/-- Simultaneous contact scattering commutes with negation of all velocities. -/
theorem contactScatter_negateVelocities (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε (negateVelocities Z) = negateVelocities (contactScatter d ε Z) := by
  have hm' := isContactMatching_negateVelocities ε Z
  by_cases hm : IsContactMatching ε Z
  · funext i
    apply Prod.ext (by simp only [negateVelocities_fst, contactScatter_fst])
    by_cases h : ∃ j, s(i, j) ∈ contactPairs ε Z
    · obtain ⟨j, hj⟩ := h
      have hj' : s(i, j) ∈ contactPairs ε (negateVelocities Z) := by simpa using hj
      rw [contactScatter_snd_of_partner (hm'.2 hm) hj']
      simp only [negateVelocities_fst, negateVelocities_snd, contactScatter_snd_of_partner hm hj]
      exact congrArg Prod.fst ((scatter (contactNormal d ε (Z i).1 (Z j).1)).map_neg
        ((Z i).2, (Z j).2))
    · have hi j : s(i, j) ∉ contactPairs ε Z := fun hj ↦ h ⟨j, hj⟩
      rw [contactScatter_snd_of_no_partner (fun j ↦ by simpa using hi j)]
      simp only [negateVelocities_snd, contactScatter_snd_of_no_partner hi]
  · rw [contactScatter_eq_of_not_isContactMatching (fun h ↦ hm (hm'.1 h)),
      contactScatter_eq_of_not_isContactMatching hm]

/-- Contact time reversal is an involution at every diameter. -/
theorem reversal_involutive (ε : ℝ) :
    Function.Involutive (reversal (X := X) (N := N) d ε) := by
  intro Z
  rw [reversal_def, reversal_def, contactScatter_negateVelocities, contactScatter_contactScatter,
    negateVelocities_negateVelocities]

/-- Applying contact time reversal twice returns the original phase point. -/
@[simp]
theorem reversal_reversal (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    reversal d ε (reversal d ε Z) = Z :=
  reversal_involutive ε Z

/-- Scattering reverses the normal relative velocity at a matched contact. Outside the
positive injectivity-radius regime the normal velocity is zero on both sides. -/
theorem normalVelocity_contactScatter {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (hm : IsContactMatching ε Z)
    {i j : Fin N} (hij : s(i, j) ∈ contactPairs ε Z) :
    normalVelocity d ε (contactScatter d ε Z) i j = -normalVelocity d ε Z i j := by
  let ν := contactNormal d ε (Z i).1 (Z j).1
  have hpair := contactScatter_pair_of_partner hm hij
  have hf : (contactScatter d ε Z i).2 =
      (scatter ν ((Z i).2, (Z j).2)).1 := congrArg Prod.fst hpair
  have hs : (contactScatter d ε Z j).2 =
      (scatter ν ((Z i).2, (Z j).2)).2 := congrArg Prod.snd hpair
  rw [normalVelocity_def, contactScatter_fst, contactScatter_fst, hf, hs, normalVelocity_def]
  have hdist := (mk_mem_contactPairs.mp hij).right
  by_cases h : 0 < ε ∧ ENNReal.ofReal ε < FlatPositionSpace.radius d X
  · exact scatter_inner_sub ν (norm_contactNormal h.left h.right hdist) ((Z i).2, (Z j).2)
  · have hz := contactNormal_eq_zero_of_invalid (d := d) hdist h
    simp [ν, hz]

/-- Reversal preserves the normal velocity at a matched contact. -/
theorem normalVelocity_reversal {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (hm : IsContactMatching ε Z)
    {i j : Fin N} (hij : s(i, j) ∈ contactPairs ε Z) :
    normalVelocity d ε (reversal d ε Z) i j = normalVelocity d ε Z i j := by
  rw [reversal_def, normalVelocity_negateVelocities, normalVelocity_contactScatter hm hij, neg_neg]

/-- Scattering maps any signed single-contact piece to the opposite piece. -/
theorem mapsTo_contactScatter_signedContact {ε : ℝ} (sign : ℝ) (i j : Fin N) :
    MapsTo (contactScatter d ε) (signedContact (X := X) d ε sign i j)
      (signedContact d ε (-sign) i j) := by
  intro Z hz
  obtain ⟨hweak, hsingle, hsign⟩ := mem_signedContact_iff.mp hz
  have hmem : s(i, j) ∈ contactPairs ε Z := hsingle ▸ mem_singleton _
  rw [mem_signedContact_iff, contactPairs_contactScatter,
    normalVelocity_contactScatter (isContactMatching_of_mem_signedContact hz) hmem, neg_mul_neg]
  exact ⟨(contactScatter_mem_hardCoreSet_iff ε ε Z).2 hweak, hsingle, hsign⟩

/-- Time reversal preserves the sign of every signed single-contact piece. -/
theorem mapsTo_reversal_signedContact {ε : ℝ} (sign : ℝ) (i j : Fin N) :
    MapsTo (reversal d ε) (signedContact (X := X) d ε sign i j)
      (signedContact d ε sign i j) := by
  intro Z hz
  obtain ⟨hweak, hsingle, hsign⟩ := mem_signedContact_iff.mp hz
  have hmem : s(i, j) ∈ contactPairs ε Z := hsingle ▸ mem_singleton _
  rw [mem_signedContact_iff, contactPairs_reversal,
    normalVelocity_reversal (isContactMatching_of_mem_signedContact hz) hmem]
  exact ⟨(reversal_mem_hardCoreSet_iff ε ε Z).2 hweak, hsingle, hsign⟩

/-- Scattering commutes with relabelling the particles. -/
theorem contactScatter_comp (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (e : Equiv.Perm (Fin N)) :
    contactScatter d ε (Z ∘ e) = contactScatter d ε Z ∘ e := by
  have hm_iff := isContactMatching_comp ε Z e
  by_cases hm : IsContactMatching ε Z
  · funext i
    apply Prod.ext (by simp only [Function.comp_apply, contactScatter_fst])
    simp only [Function.comp_apply]
    by_cases h : ∃ j, s(i, j) ∈ contactPairs ε (Z ∘ e)
    · obtain ⟨j, hj⟩ := h
      rw [contactScatter_snd_of_partner (hm_iff.2 hm) hj,
        contactScatter_snd_of_partner hm ((mk_mem_contactPairs_comp ε Z e).1 hj)]
      rfl
    · have hi j : s(i, j) ∉ contactPairs ε (Z ∘ e) := fun hj ↦ h ⟨j, hj⟩
      have hi' (j : Fin N) : s(e i, j) ∉ contactPairs ε Z := by
        obtain ⟨k, rfl⟩ := e.surjective j
        exact fun hk ↦ hi k ((mk_mem_contactPairs_comp ε Z e).2 hk)
      rw [contactScatter_snd_of_no_partner hi, contactScatter_snd_of_no_partner hi']
      rfl
  · rw [contactScatter_eq_of_not_isContactMatching (fun h ↦ hm (hm_iff.1 h)),
      contactScatter_eq_of_not_isContactMatching hm]

/-- Time reversal commutes with relabelling the particles. -/
theorem reversal_comp (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (e : Equiv.Perm (Fin N)) :
    reversal d ε (Z ∘ e) = reversal d ε Z ∘ e := by
  rw [reversal_def, contactScatter_comp, reversal_def]
  funext i
  exact Prod.ext (by simp only [negateVelocities_fst, Function.comp_apply])
    (by simp only [negateVelocities_snd, Function.comp_apply])

/-- The phase-space scattering map is Borel measurable. -/
theorem measurable_contactScatter (ε : ℝ) :
    Measurable (contactScatter (X := X) (N := N) d ε) := by
  classical
  have hpos (i j : Fin N) :
      Measurable fun Z : Fin N → X × EuclideanSpace ℝ (Fin d) ↦
        contactNormal d ε (Z i).1 (Z j).1 := by
    simp only [contactNormal_def]
    have hd : Continuous fun Z : Fin N → X × EuclideanSpace ℝ (Fin d) ↦
        (Z i).1 - (Z j).1 := by fun_prop
    have hc : Measurable (fun _ : Fin N → X × EuclideanSpace ℝ (Fin d) ↦ ε⁻¹) := measurable_const
    exact hc.smul ((FlatPositionSpace.measurable_shortLift (d := d)).comp hd.measurable)
  have hterm (i j : Fin N) :
      Measurable fun Z : Fin N → X × EuclideanSpace ℝ (Fin d) ↦
        if s(i, j) ∈ contactPairs ε Z then
          (scatter (contactNormal d ε (Z i).1 (Z j).1) ((Z i).2, (Z j).2)).1 - (Z i).2
        else 0 := by
    refine Measurable.ite (measurableSet_isContactPair ε i j) ?_ measurable_const
    simp only [scatter_apply]
    have hn := hpos i j
    fun_prop
  have hbranch : Measurable fun (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) i ↦
      ((Z i).1, (Z i).2 + ∑ j : Fin N,
        if s(i, j) ∈ contactPairs ε Z then
          (scatter (contactNormal d ε (Z i).1 (Z j).1) ((Z i).2, (Z j).2)).1 - (Z i).2
        else 0) := by
    apply Measurable.of_eval
    intro i
    fun_prop
  exact Measurable.ite (measurableSet_isContactMatching ε) hbranch measurable_id


/-- A phase point with no contacts is fixed by scattering. -/
theorem contactScatter_eq_of_contactPairs_eq_empty {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (h : contactPairs ε Z = ∅) :
    contactScatter d ε Z = Z := by
  funext i
  refine Prod.ext (contactScatter_fst ε Z i) (contactScatter_snd_of_no_partner fun j ↦ ?_)
  rw [h]
  exact notMem_empty _

/-- Scattering is the identity when the normal is zero at every contact. -/
theorem contactScatter_eq_of_invalid_diameter {ε : ℝ}
    (h : ¬ (0 < ε ∧ ENNReal.ofReal ε < FlatPositionSpace.radius d X))
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε Z = Z := by
  by_cases hm : IsContactMatching ε Z
  · funext i
    refine Prod.ext (contactScatter_fst ε Z i) ?_
    by_cases hpart : ∃ j, s(i, j) ∈ contactPairs ε Z
    · obtain ⟨j, hj⟩ := hpart
      rw [contactScatter_snd_of_partner hm hj,
        contactNormal_eq_zero_of_invalid (mk_mem_contactPairs.mp hj).2 h, scatter_zero,
        LinearMap.id_apply]
    · exact contactScatter_snd_of_no_partner fun j hj ↦ hpart ⟨j, hj⟩
  · exact contactScatter_eq_of_not_isContactMatching hm

/-- Away from contacts, time reversal simply negates velocities. -/
theorem reversal_eq_negateVelocities_of_contactPairs_eq_empty {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (h : contactPairs ε Z = ∅) :
    reversal d ε Z = negateVelocities Z := by
  rw [reversal, contactScatter_eq_of_contactPairs_eq_empty h]

/-- The scattering map agrees almost everywhere with identity for the native phase volume. -/
theorem contactScatter_ae_eq_id (ε : ℝ) :
    contactScatter (X := X) (N := N) d ε =ᵐ[
      Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))] id := by
  by_cases h : 0 < ε ∧ ENNReal.ofReal ε < FlatPositionSpace.radius d X
  · let _ : SigmaFinite (volume : Measure X) := FlatPositionSpace.sigmaFinite_volume (d := d)
    rw [Filter.EventuallyEq, ae_iff]
    apply measure_mono_null _ (Measure.pi_anyContact_eq_zero
      (volume : Measure X) (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ FlatPositionSpace.volume_sphere_eq_zero x h.1 h.2) N)
    intro Z hZ
    by_contra ha
    exact hZ (contactScatter_eq_of_contactPairs_eq_empty (contactPairs_eq_empty_iff.mpr ha))
  · exact Filter.Eventually.of_forall (contactScatter_eq_of_invalid_diameter h)

/-- Scattering preserves the native phase volume. -/
theorem measurePreserving_contactScatter (ε : ℝ) :
    MeasurePreserving (contactScatter (X := X) (N := N) d ε)
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (MeasurePreserving.id _).congr (measurable_contactScatter ε)
    (contactScatter_ae_eq_id ε).symm

/-- Contact time reversal equals plain velocity negation almost everywhere. -/
theorem reversal_ae_eq_negateVelocities (ε : ℝ) :
    reversal (X := X) (N := N) d ε =ᵐ[
      Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))] negateVelocities := by
  filter_upwards [contactScatter_ae_eq_id (X := X) (d := d) (N := N) ε] with Z hZ
  rw [reversal, hZ]
  rfl

/-- Contact time reversal preserves the native phase volume. -/
theorem measurePreserving_reversal (ε : ℝ) :
    MeasurePreserving (reversal (X := X) (N := N) d ε)
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  let _ : SigmaFinite (volume : Measure X) := FlatPositionSpace.sigmaFinite_volume (d := d)
  let _ : (volume : Measure (EuclideanSpace ℝ (Fin d))).IsNegInvariant := ⟨by
    rw [Measure.neg_def]
    exact (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).measurePreserving.map_eq⟩
  exact (measurePreserving_negateVelocities _ _).comp (measurePreserving_contactScatter ε)


/-- Scattering preserves the phase volume restricted to closed hard-core configurations. -/
theorem measurePreserving_contactScatter_hardCoreSet (ε : ℝ) :
    MeasurePreserving (contactScatter (X := X) (N := N) d ε)
      (volume.restrict (hardCoreSet ε N)) (volume.restrict (hardCoreSet ε N)) := by
  simpa only [volume_pi, Measure.volume_eq_prod] using
    (measurePreserving_contactScatter ε).restrict_hardCoreSet (contactScatter_fst ε)

/-- Time reversal preserves the phase volume restricted to closed hard-core configurations. -/
theorem measurePreserving_reversal_hardCoreSet (ε : ℝ) :
    MeasurePreserving (reversal (X := X) (N := N) d ε)
      (volume.restrict (hardCoreSet ε N)) (volume.restrict (hardCoreSet ε N)) := by
  simpa only [volume_pi, Measure.volume_eq_prod] using
    (measurePreserving_reversal ε).restrict_hardCoreSet (reversal_fst ε)

end

end TauCeti.HardSphere
