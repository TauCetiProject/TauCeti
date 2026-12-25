/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Basic
public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Normal
public import TauCeti.Dynamics.HardSphere.Scattering.Matching

/-!
# Contact scattering and time reversal

For a phase point `Z = (X, V)` of `N` hard spheres of diameter `ε` in a flat position space,
the **partner normal** of a particle `i` (`TauCeti.HardSphere.partnerNormal`) is the contact
normal between `i` and its contact partner (`TauCeti.HardSphere.contactPartner`), a particle `j`
at contact with `i` (`‖x_i − x_j‖ = ε`, `j ≠ i`), or `i` itself when there is none.

The **contact scattering** `σ_M(X, V)` (`TauCeti.HardSphere.contactScatter`) keeps the positions
and, when the contact pairs form a matching, replaces each pair of velocities `(v_i, v_j)` of
particles at contact by `σ_{ν_ij}(v_i, v_j)`, where `ν_ij` is the contact normal; particles without
contact keep their velocities. When the contacts are not a matching it is the identity. The
**reversal** is `ℛ(X, V) = (X, −σ_M V)` (`TauCeti.HardSphere.reversal`).

For every diameter `ε`, `σ_M` and `ℛ` are involutions
(`TauCeti.HardSphere.contactScatter_contactScatter`, `TauCeti.HardSphere.reversal_reversal`): when
`0 < ε` and `ε` is below the injectivity radius the contact normals are unit vectors and each `σ_ν`
is an involution; otherwise every contact normal is `0`, since the displacement at contact is `0`
(`ε = 0`) or has no short lift (`ε` at least the injectivity radius), and `σ_0` is the identity.
Hence `σ_M` commutes with the change of sign of the velocities
(`TauCeti.HardSphere.contactScatter_negVelocities`). Without contacts `σ_M` is the identity and
`ℛ(X, V) = (X, −V)` (`TauCeti.HardSphere.contactScatter_of_contactPairs_eq_empty`,
`TauCeti.HardSphere.reversal_of_contactPairs_eq_empty`), and particles added without contacts do not
change the scattering of the others (`TauCeti.HardSphere.contactScatter_append`). A common
translation of the positions and a common boost of the velocities change no difference of positions
or of velocities, so they commute with `σ_M`
(`TauCeti.HardSphere.contactScatter_translatePositions`,
`TauCeti.HardSphere.contactScatter_boostVelocities`).

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  p. 33 (the pre-image of a post-collisional configuration).
-/

public section

open Function

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- The contact normal `ν_{i, e i}` of each particle `i` and its contact partner `e i`. -/
noncomputable def partnerNormal (d : ℕ) [FlatPositionSpace d X] (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  contactNormal d ε (Z i).1 (Z (contactPartner ε Z i)).1

theorem partnerNormal_def (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    partnerNormal d ε Z i = contactNormal d ε (Z i).1 (Z (contactPartner ε Z i)).1 :=
  (rfl)

/-- The partner normals depend only on the positions. -/
theorem partnerNormal_congr {ε : ℝ} {Z Z' : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, (Z i).1 = (Z' i).1) : partnerNormal d ε Z = partnerNormal d ε Z' := by
  funext i
  simp only [partnerNormal, contactPartner_congr h, h]

/-- For a contact matching, the two members of a contact pair have opposite normals, so they
give the same scattering map. -/
theorem scatter_partnerNormal_contactPartner {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hM : IsContactMatching ε Z) (i : Fin N) :
    scatter (partnerNormal d ε Z (contactPartner ε Z i)) = scatter (partnerNormal d ε Z i) := by
  rw [partnerNormal, contactPartner_involutive hM i, contactNormal_swap, scatter_neg,
    partnerNormal]

/-- The normal of a particle at contact with its partner is `0` or a unit vector, for every
diameter `ε`. -/
theorem partnerNormal_eq_zero_or_norm_eq_one {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    {i : Fin N} (hi : contactPartner ε Z i ≠ i) :
    partnerNormal d ε Z i = 0 ∨ ‖partnerNormal d ε Z i‖ = 1 := by
  have hdist := (mk_mem_contactPairs.1 (mk_contactPartner_mem_contactPairs_of_ne hi)).2
  rcases lt_or_ge 0 ε with hε | hε
  · rcases lt_or_ge (ENNReal.ofReal ε) (radius d X) with hρ | hρ
    · exact Or.inr (norm_contactNormal hε hρ hdist)
    · refine Or.inl ?_
      rw [partnerNormal, contactNormal_def, shortLift_eq_zero_of_radius_le, smul_zero]
      rwa [← ofReal_norm, ← dist_eq_norm, hdist]
  · have hε0 : ε = 0 := le_antisymm hε (hdist ▸ dist_nonneg)
    refine Or.inl ?_
    rw [partnerNormal, contactNormal_def, hε0, inv_zero, zero_smul]

/-- The velocities `(σ_{ν_{i, e i}}(v_i, v_{e i}))_1`, where `e i` is the contact partner of `i`.
When the contacts form a matching, this scatters every contact pair along its contact normal. -/
noncomputable def contactVelocity (d : ℕ) [FlatPositionSpace d X] (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) : Fin N → EuclideanSpace ℝ (Fin d) :=
  matchingVelocityScatter (contactPartner ε Z) (partnerNormal d ε Z) fun i ↦ (Z i).2

theorem contactVelocity_def (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactVelocity d ε Z =
      matchingVelocityScatter (contactPartner ε Z) (partnerNormal d ε Z) fun i ↦ (Z i).2 :=
  (rfl)

open Classical in
/-- The **contact scattering** `σ_M(X, V)`: the positions are kept, and when the contact pairs
form a matching each pair of velocities at contact is scattered along its contact normal. It is
the identity when the contacts are not a matching. -/
noncomputable def contactScatter (d : ℕ) [FlatPositionSpace d X] (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) : Fin N → X × EuclideanSpace ℝ (Fin d) :=
  if IsContactMatching ε Z then fun i ↦ ((Z i).1, contactVelocity d ε Z i) else Z

/-- The **reversal** `ℛ(X, V) = (X, −σ_M V)`. -/
noncomputable def reversal (d : ℕ) [FlatPositionSpace d X] (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) : Fin N → X × EuclideanSpace ℝ (Fin d) :=
  fun i ↦ ((Z i).1, -(contactScatter d ε Z i).2)

theorem contactScatter_of_isContactMatching {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hM : IsContactMatching ε Z) :
    contactScatter d ε Z = fun i ↦ ((Z i).1, contactVelocity d ε Z i) := by
  simp only [contactScatter, hM, ↓reduceIte]

/-- When the contacts are not a matching, the contact scattering is the identity. -/
theorem contactScatter_of_not_isContactMatching {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (hM : ¬ IsContactMatching ε Z) :
    contactScatter d ε Z = Z := by
  simp only [contactScatter, hM, ↓reduceIte]

/-- For a contact matching, the contact scattering replaces each velocity by its contact
velocity. -/
theorem contactScatter_snd_of_isContactMatching {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (hM : IsContactMatching ε Z) (i : Fin N) :
    (contactScatter d ε Z i).2 = contactVelocity d ε Z i := by
  rw [contactScatter_of_isContactMatching hM]

/-- When the contacts are not a matching, the contact scattering keeps every velocity. -/
theorem contactScatter_snd_of_not_isContactMatching {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (hM : ¬ IsContactMatching ε Z) (i : Fin N) :
    (contactScatter d ε Z i).2 = (Z i).2 := by
  rw [contactScatter_of_not_isContactMatching hM]

theorem reversal_apply (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    reversal d ε Z i = ((Z i).1, -(contactScatter d ε Z i).2) :=
  (rfl)

/-- The contact scattering keeps the positions. -/
@[simp]
theorem contactScatter_fst (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (contactScatter d ε Z i).1 = (Z i).1 := by
  by_cases hM : IsContactMatching ε Z
  · rw [contactScatter_of_isContactMatching hM]
  · rw [contactScatter_of_not_isContactMatching hM]

/-- The reversal is the velocity negation after the contact scattering. -/
theorem reversal_eq_negVelocities_comp (ε : ℝ) :
    reversal (N := N) (X := X) d ε = negVelocities ∘ contactScatter d ε := by
  funext Z i
  rw [comp_apply, reversal_apply, negVelocities_apply, contactScatter_fst]

/-- The reversal keeps the positions. -/
@[simp]
theorem reversal_fst (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (reversal d ε Z i).1 = (Z i).1 :=
  (rfl)

/-- The reversal negates the scattered velocities. -/
@[simp]
theorem reversal_snd (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (reversal d ε Z i).2 = -(contactScatter d ε Z i).2 :=
  (rfl)

/-- The contact velocities of a phase point `Z'` with the positions of `Z` scatter the velocities
of `Z'` along the contacts of `Z`. -/
theorem contactVelocity_eq_of_fst_eq {ε : ℝ} {Z Z' : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, (Z i).1 = (Z' i).1) :
    contactVelocity d ε Z' =
      matchingVelocityScatter (contactPartner ε Z) (partnerNormal d ε Z) fun i ↦ (Z' i).2 := by
  rw [contactVelocity, contactPartner_congr h, partnerNormal_congr h]

/-- For a contact matching, scattering the contact pairs is an involution of the velocities. -/
theorem matchingVelocityScatter_contactPartner_involutive {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (hM : IsContactMatching ε Z) :
    Involutive (matchingVelocityScatter (contactPartner ε Z) (partnerNormal d ε Z)) :=
  matchingVelocityScatter_involutive _ (contactPartner_involutive hM) _
    (fun i _ ↦ scatter_partnerNormal_contactPartner hM i)
    fun _ hi ↦ partnerNormal_eq_zero_or_norm_eq_one hi

/-- **The contact scattering is an involution**, for every diameter `ε`. -/
@[simp]
theorem contactScatter_contactScatter (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε (contactScatter d ε Z) = Z := by
  by_cases hM : IsContactMatching ε Z
  · have hpos : ∀ i, (Z i).1 = (contactScatter d ε Z i).1 := fun i ↦ (contactScatter_fst ε Z i).symm
    rw [contactScatter_of_isContactMatching ((isContactMatching_congr hpos).1 hM),
      contactVelocity_eq_of_fst_eq hpos]
    funext i
    rw [contactScatter_of_isContactMatching hM]
    simp only [contactVelocity_def]
    rw [matchingVelocityScatter_contactPartner_involutive hM]
  · rw [contactScatter_of_not_isContactMatching hM, contactScatter_of_not_isContactMatching hM]

theorem contactScatter_involutive (ε : ℝ) :
    Involutive (contactScatter (N := N) (X := X) d ε) :=
  contactScatter_contactScatter ε

/-- **The reversal is an involution**, for every diameter `ε`. -/
@[simp]
theorem reversal_reversal (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    reversal d ε (reversal d ε Z) = Z := by
  have hpos : ∀ i, (Z i).1 = (reversal d ε Z i).1 := fun i ↦ rfl
  funext i
  by_cases hM : IsContactMatching ε Z
  · have hM' := (isContactMatching_congr hpos).1 hM
    rw [reversal_apply, contactScatter_of_isContactMatching hM', contactVelocity_eq_of_fst_eq hpos]
    have hv : (fun j ↦ (reversal d ε Z j).2) =
        -matchingVelocityScatter (contactPartner ε Z) (partnerNormal d ε Z) fun j ↦ (Z j).2 := by
      funext j
      simp [contactScatter_snd_of_isContactMatching hM, contactVelocity_def]
    simp only [hv, matchingVelocityScatter_neg, Pi.neg_apply, neg_neg]
    rw [matchingVelocityScatter_contactPartner_involutive hM, reversal_fst]
  · have hM' : ¬ IsContactMatching ε (reversal d ε Z) := (isContactMatching_congr hpos).not.1 hM
    simp [reversal_apply, contactScatter_of_not_isContactMatching hM,
      contactScatter_of_not_isContactMatching hM']

theorem reversal_involutive (ε : ℝ) : Involutive (reversal (N := N) (X := X) d ε) :=
  reversal_reversal ε

/-- **The contact scattering commutes with the change of sign of the velocities.** -/
theorem contactScatter_negVelocities (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε (negVelocities Z) = negVelocities (contactScatter d ε Z) := by
  -- The reversal `ℛ = −σ_M` is an involution, so `σ_M(−σ_M W) = −W`; take `W = σ_M Z`.
  have h := reversal_reversal (d := d) ε (contactScatter d ε Z)
  simp only [reversal_eq_negVelocities_comp, Function.comp_apply,
    contactScatter_contactScatter] at h
  rw [← h, negVelocities_negVelocities]

/-- **Without contacts the contact scattering is the identity.** -/
theorem contactScatter_of_contactPairs_eq_empty {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (h : contactPairs ε Z = ∅) :
    contactScatter d ε Z = Z := by
  rw [contactScatter_of_isContactMatching
    (isContactMatching_of_subsingleton (h ▸ Set.subsingleton_empty))]
  funext i
  rw [contactVelocity_def, matchingVelocityScatter_apply_of_fixed _ _ _
    (contactPartner_of_contactPairs_eq_empty h i)]

/-- If the normals of all contacts are zero, the contact scattering is the identity. -/
private theorem contactScatter_eq_self {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (h : ∀ i j, s(i, j) ∈ contactPairs ε Z → contactNormal d ε (Z i).1 (Z j).1 = 0) :
    contactScatter d ε Z = Z := by
  by_cases hM : IsContactMatching ε Z
  · rw [contactScatter_of_isContactMatching hM]
    funext i
    by_cases hi : ∃ j, s(i, j) ∈ contactPairs ε Z
    · simp [contactVelocity_def, matchingVelocityScatter_apply, partnerNormal_def,
        h _ _ (mk_contactPartner_mem_contactPairs hi)]
    · simp [contactVelocity_def,
        matchingVelocityScatter_apply_of_fixed _ _ _ (contactPartner_of_not_exists hi)]
  · exact contactScatter_of_not_isContactMatching hM

/-- For a diameter `ε ≤ 0` the contact scattering is the identity: there is no contact, or the
contact normals are zero. -/
theorem contactScatter_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε Z = Z := by
  refine contactScatter_eq_self fun i j h ↦ ?_
  have hε0 : ε = 0 := le_antisymm hε ((mk_mem_contactPairs.1 h).2 ▸ dist_nonneg)
  rw [contactNormal_def, hε0, inv_zero, zero_smul]

/-- For a diameter that is not below the injectivity radius the contact scattering is the identity,
since the short lift that defines the contact normals is then zero. -/
theorem contactScatter_of_radius_le {ε : ℝ} (hρ : radius d X ≤ ENNReal.ofReal ε)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) : contactScatter d ε Z = Z := by
  refine contactScatter_eq_self fun i j h ↦ ?_
  rw [contactNormal_def, shortLift_eq_zero_of_radius_le, smul_zero]
  rwa [← ofReal_norm, ← dist_eq_norm, (mk_mem_contactPairs.1 h).2]

/-- **Without contacts the reversal reverses every velocity**: `ℛ(X, V) = (X, −V)`. -/
theorem reversal_of_contactPairs_eq_empty {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (h : contactPairs ε Z = ∅) (i : Fin N) :
    reversal d ε Z i = ((Z i).1, -(Z i).2) := by
  rw [reversal_apply, contactScatter_of_contactPairs_eq_empty h]

/-- For a contact matching, the velocities of a pair at contact are scattered together:
`((σ_M V)_i, (σ_M V)_j) = σ_{ν_ij}(v_i, v_j)`. -/
theorem contactScatter_pair {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hM : IsContactMatching ε Z) {i j : Fin N} (h : s(i, j) ∈ contactPairs ε Z) :
    ((contactScatter d ε Z i).2, (contactScatter d ε Z j).2) =
      scatter (contactNormal d ε (Z i).1 (Z j).1) ((Z i).2, (Z j).2) := by
  have hj := contactPartner_eq_of_mem hM h
  have := matchingVelocityScatter_pair (contactPartner ε Z) (partnerNormal d ε Z)
    (fun k ↦ (Z k).2) (contactPartner_involutive hM i)
    fun _ ↦ scatter_partnerNormal_contactPartner hM i
  rw [hj] at this
  rw [contactScatter_of_isContactMatching hM]
  simpa [contactVelocity_def, partnerNormal_def, hj] using this

/-- **The contact scattering commutes with relabelling.** -/
theorem contactScatter_comp (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (e : Equiv.Perm (Fin N)) :
    contactScatter d ε (Z ∘ e) = contactScatter d ε Z ∘ e := by
  by_cases hM : IsContactMatching ε Z
  · rw [contactScatter_of_isContactMatching hM, contactScatter_of_isContactMatching (hM.comp e)]
    funext i
    simp [contactVelocity_def, matchingVelocityScatter_apply, partnerNormal_def,
      contactPartner_comp hM e]
  · have hM' : ¬ IsContactMatching ε (Z ∘ e) := fun h ↦ hM <| by
      simpa [Function.comp_assoc] using h.comp e.symm
    rw [contactScatter_of_not_isContactMatching hM, contactScatter_of_not_isContactMatching hM']

/-- **Added particles without contacts do not change the contact scattering**: if the contact pairs
are those of the given particles, it scatters these as before and keeps the added ones. -/
theorem contactScatter_append {ε : ℝ} {s m : ℕ} {Z : Fin s → X × EuclideanSpace ℝ (Fin d)}
    {Z' : Fin m → X × EuclideanSpace ℝ (Fin d)}
    (h : contactPairs ε (Fin.append Z Z') = Sym2.map (Fin.castAdd m) '' contactPairs ε Z) :
    contactScatter d ε (Fin.append Z Z') = Fin.append (contactScatter d ε Z) Z' := by
  by_cases hM : IsContactMatching ε Z
  · have hM' := (isContactMatching_append_iff h).2 hM
    have hp (i : Fin s) : contactPartner ε (Fin.append Z Z') (Fin.castAdd m i) =
        Fin.castAdd m (contactPartner ε Z i) := by
      by_cases hi : ∃ j, s(i, j) ∈ contactPairs ε Z
      · exact contactPartner_eq_of_mem hM' (mk_castAdd_mem_contactPairs_append.2
          (mk_contactPartner_mem_contactPairs hi))
      · rw [contactPartner_of_not_exists hi, contactPartner_of_not_exists]
        rintro ⟨a, ha⟩
        rw [h] at ha
        obtain ⟨q, hq, hqa⟩ := ha
        induction q using Sym2.ind with
        | mk k l =>
          have hinj := Fin.castAdd_injective s m
          rw [Sym2.map_mk, Sym2.eq_iff] at hqa
          rcases hqa with ⟨hk, -⟩ | ⟨-, hl⟩
          · exact hi ⟨l, hinj hk ▸ hq⟩
          · exact hi ⟨k, Sym2.eq_swap ▸ hinj hl ▸ hq⟩
    have hq (k : Fin m) : contactPartner ε (Fin.append Z Z') (Fin.natAdd s k) =
        Fin.natAdd s k := by
      refine contactPartner_of_not_exists ?_
      rintro ⟨a, ha⟩
      exact natAdd_notMem_of_mem_image (h ▸ ha) (Sym2.mem_mk_left _ _)
    funext a
    rw [contactScatter_of_isContactMatching hM', contactScatter_of_isContactMatching hM]
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) a
    · simp [contactVelocity_def, matchingVelocityScatter_apply, partnerNormal_def, hp]
    · simp [contactVelocity_def, matchingVelocityScatter_apply_of_fixed _ _ _ (hq k)]
  · rw [contactScatter_of_not_isContactMatching hM,
      contactScatter_of_not_isContactMatching fun h' ↦ hM ((isContactMatching_append_iff h).1 h')]

/-- **The reversal commutes with relabelling.** -/
theorem reversal_comp (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (e : Equiv.Perm (Fin N)) :
    reversal d ε (Z ∘ e) = reversal d ε Z ∘ e := by
  funext i
  simp [reversal_apply, contactScatter_comp]

/-- **The contact scattering commutes with common translations of the positions.** -/
theorem contactScatter_translatePositions (ε : ℝ) (y : X)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε (translatePositions y Z) = translatePositions y (contactScatter d ε Z) := by
  by_cases hM : IsContactMatching ε Z
  · have hp := contactPartner_eq_of_contactPairs_eq (contactPairs_translatePositions ε y Z)
    rw [contactScatter_of_isContactMatching hM,
      contactScatter_of_isContactMatching ((isContactMatching_translatePositions y Z).2 hM)]
    funext i
    simp only [contactVelocity_def, matchingVelocityScatter_apply, partnerNormal_def, hp,
      translatePositions_apply, contactNormal_add]
  · rw [contactScatter_of_not_isContactMatching hM, contactScatter_of_not_isContactMatching
      ((isContactMatching_translatePositions y Z).not.2 hM)]

/-- **The contact scattering commutes with common boosts of the velocities.** -/
theorem contactScatter_boostVelocities (ε : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε (boostVelocities c Z) = boostVelocities c (contactScatter d ε Z) := by
  by_cases hM : IsContactMatching ε Z
  · have hpos : ∀ i, (Z i).1 = (boostVelocities c Z i).1 := fun i ↦ by rw [boostVelocities_apply]
    rw [contactScatter_of_isContactMatching hM,
      contactScatter_of_isContactMatching ((isContactMatching_boostVelocities c Z).2 hM),
      contactVelocity_eq_of_fst_eq hpos]
    funext i
    simp only [contactVelocity_def, matchingVelocityScatter_apply, boostVelocities_apply]
    rw [← Prod.mk_add_mk, scatter_add_diag, Prod.fst_add]
  · rw [contactScatter_of_not_isContactMatching hM, contactScatter_of_not_isContactMatching
      ((isContactMatching_boostVelocities c Z).not.2 hM)]

end TauCeti.HardSphere
