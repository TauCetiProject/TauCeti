/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.ContactNormal
public import TauCeti.Dynamics.HardSphere.Configurations.Contacts
public import TauCeti.Dynamics.HardSphere.Scattering.Matching

/-!
# Contact scattering and time reversal

For a phase point `Z = (X, V)` of `N` hard spheres of diameter `ε` in a flat position space,
the **contact partner** of a particle `i` (`TauCeti.HardSphere.contactPartner`) is a particle `j`
at contact with `i` (`‖x_i − x_j‖ = ε`, `j ≠ i`), or `i` itself when there is none. When the contact
pairs of `X` form a matching, the partner is the unique particle at contact with `i`, and the
partner function is an involution (`TauCeti.HardSphere.contactPartner_involutive`).

The **contact scattering** `σ_M(X, V)` (`TauCeti.HardSphere.contactScatter`) keeps the positions
and, when the contact pairs form a matching, replaces each pair of velocities `(v_i, v_j)` of
particles at contact by `σ_{ν_ij}(v_i, v_j)`, where `ν_ij` is the contact normal; particles without
contact keep their velocities. When the contacts are not a matching it is the identity. The
**reversal** is `ℛ(X, V) = (X, −σ_M V)` (`TauCeti.HardSphere.reversal`).

For every diameter `ε`, `σ_M` and `ℛ` are involutions
(`TauCeti.HardSphere.contactScatter_contactScatter`, `TauCeti.HardSphere.reversal_reversal`):
when `0 < ε` and `ε` is below the injectivity radius the contact normals are unit vectors and each
`σ_ν` is an involution; otherwise every contact normal is `0`, since the displacement at contact
is `0` (`ε = 0`) or has no short lift (`ε` at least the injectivity radius), and `σ_0` is the
identity. Without contacts `σ_M` is the identity and `ℛ(X, V) = (X, −V)`
(`TauCeti.HardSphere.contactScatter_of_contactPairs_eq_empty`,
`TauCeti.HardSphere.reversal_of_contactPairs_eq_empty`).

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  p. 33 (the pre-image of a post-collisional configuration).
-/

public section

open Function

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

section Partner

variable {X V : Type*} [PseudoMetricSpace X] {N : ℕ}

open Classical in
/-- A partner of `i` for a set `P` of unordered pairs: some `j` with `{i, j} ∈ P`, or `i` itself
if there is none. -/
noncomputable def pairPartner (P : Set (Sym2 (Fin N))) (i : Fin N) : Fin N :=
  if h : ∃ j, s(i, j) ∈ P then h.choose else i

/-- The **contact partner** of `i`: a particle at contact with `i`, or `i` itself if there is
none. When the contact pairs form a matching it is the unique particle at contact with `i`. -/
noncomputable def contactPartner (ε : ℝ) (Z : Fin N → X × V) : Fin N → Fin N :=
  pairPartner (contactPairs ε Z)

/-- A particle with a contact is at contact with its partner. -/
theorem mk_contactPartner_mem_contactPairs {ε : ℝ} {Z : Fin N → X × V} {i : Fin N}
    (h : ∃ j, s(i, j) ∈ contactPairs ε Z) : s(i, contactPartner ε Z i) ∈ contactPairs ε Z := by
  rw [contactPartner, pairPartner]
  split_ifs
  exact h.choose_spec

/-- A particle without contacts is its own partner. -/
theorem contactPartner_of_not_exists {ε : ℝ} {Z : Fin N → X × V} {i : Fin N}
    (h : ¬ ∃ j, s(i, j) ∈ contactPairs ε Z) : contactPartner ε Z i = i := by
  rw [contactPartner, pairPartner]
  split_ifs
  rfl

/-- A particle different from its partner is at contact with it. -/
theorem mk_contactPartner_mem_contactPairs_of_ne {ε : ℝ} {Z : Fin N → X × V} {i : Fin N}
    (h : contactPartner ε Z i ≠ i) : s(i, contactPartner ε Z i) ∈ contactPairs ε Z := by
  by_contra h'
  exact h (contactPartner_of_not_exists fun hex ↦ h' (mk_contactPartner_mem_contactPairs hex))

/-- For a contact matching, the partner of `i` is the particle at contact with `i`. -/
theorem contactPartner_eq_of_mem {ε : ℝ} {Z : Fin N → X × V} (hM : IsContactMatching ε Z)
    {i j : Fin N} (h : s(i, j) ∈ contactPairs ε Z) : contactPartner ε Z i = j := by
  have hk := mk_contactPartner_mem_contactPairs ⟨j, h⟩
  by_contra hne
  have hpq : s(i, contactPartner ε Z i) ≠ s(i, j) := fun he ↦ hne (Sym2.congr_right.1 he)
  exact (isContactMatching_iff ε Z).1 hM hk h hpq i (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)

/-- For a contact matching, the partner function is an involution. -/
theorem contactPartner_involutive {ε : ℝ} {Z : Fin N → X × V} (hM : IsContactMatching ε Z) :
    Involutive (contactPartner ε Z) := by
  intro i
  by_cases h : ∃ j, s(i, j) ∈ contactPairs ε Z
  · have hk := mk_contactPartner_mem_contactPairs h
    exact contactPartner_eq_of_mem hM (Sym2.eq_swap ▸ hk)
  · rw [contactPartner_of_not_exists h, contactPartner_of_not_exists h]

/-- Without contacts every particle is its own partner. -/
theorem contactPartner_of_contactPairs_eq_empty {ε : ℝ} {Z : Fin N → X × V}
    (h : contactPairs ε Z = ∅) (i : Fin N) : contactPartner ε Z i = i :=
  contactPartner_of_not_exists fun ⟨j, hj⟩ ↦ by simp [h] at hj

/-- Contact pairs depend only on the positions. -/
theorem contactPairs_congr {ε : ℝ} {Z Z' : Fin N → X × V} (h : ∀ i, (Z i).1 = (Z' i).1) :
    contactPairs ε Z = contactPairs ε Z' := by
  ext q
  induction q using Sym2.ind with
  | h i j => simp only [mk_mem_contactPairs, h]

/-- Being a contact matching depends only on the positions. -/
theorem isContactMatching_congr {ε : ℝ} {Z Z' : Fin N → X × V} (h : ∀ i, (Z i).1 = (Z' i).1) :
    IsContactMatching ε Z ↔ IsContactMatching ε Z' := by
  rw [isContactMatching_iff, isContactMatching_iff, contactPairs_congr h]

/-- The contact partner depends only on the positions. -/
theorem contactPartner_congr {ε : ℝ} {Z Z' : Fin N → X × V} (h : ∀ i, (Z i).1 = (Z' i).1) :
    contactPartner ε Z = contactPartner ε Z' := by
  rw [contactPartner, contactPartner, contactPairs_congr h]

/-- Relabelling preserves contact matchings. -/
theorem IsContactMatching.comp {ε : ℝ} {Z : Fin N → X × V} (hM : IsContactMatching ε Z)
    (e : Equiv.Perm (Fin N)) : IsContactMatching ε (Z ∘ e) := by
  rw [isContactMatching_iff, contactPairs_comp]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq a ha haq
  have hne : p ≠ q := fun h ↦ hpq (h ▸ rfl)
  obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.1 ha
  obtain ⟨c, hc, hcb⟩ := Sym2.mem_map.1 haq
  rw [e.symm.injective hcb] at hc
  exact (isContactMatching_iff ε Z).1 hM hp hq hne b hb hc

/-- For a contact matching, relabelling by `e` conjugates the partner function by `e`. -/
theorem contactPartner_comp {ε : ℝ} {Z : Fin N → X × V} (hM : IsContactMatching ε Z)
    (e : Equiv.Perm (Fin N)) (i : Fin N) :
    contactPartner ε (Z ∘ e) i = e.symm (contactPartner ε Z (e i)) := by
  by_cases h : ∃ j, s(e i, j) ∈ contactPairs ε Z
  · refine contactPartner_eq_of_mem (hM.comp e) ?_
    have hk := mk_mem_contactPairs.1 (mk_contactPartner_mem_contactPairs h)
    rw [mk_mem_contactPairs]
    refine ⟨fun hi ↦ hk.1 ?_, by simpa using hk.2⟩
    have := congrArg e hi
    rwa [Equiv.apply_symm_apply] at this
  · rw [contactPartner_of_not_exists h, Equiv.symm_apply_apply]
    refine contactPartner_of_not_exists fun ⟨j, hj⟩ ↦ h ⟨e j, ?_⟩
    simpa [mk_mem_contactPairs, e.injective.ne_iff] using hj

end Partner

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

/-- The velocities after scattering every contact pair along its normal. -/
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

/-- The reversal keeps the positions. -/
@[simp]
theorem reversal_fst (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (reversal d ε Z i).1 = (Z i).1 :=
  (rfl)

/-- The contact velocities of a phase point `Z'` with the positions of `Z` scatter the velocities
of `Z'` along the contacts of `Z`. -/
theorem contactVelocity_congr {ε : ℝ} {Z Z' : Fin N → X × EuclideanSpace ℝ (Fin d)}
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
      contactVelocity_congr hpos]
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
    rw [reversal_apply, contactScatter_of_isContactMatching hM', contactVelocity_congr hpos]
    have hv : (fun j ↦ (reversal d ε Z j).2) =
        -matchingVelocityScatter (contactPartner ε Z) (partnerNormal d ε Z) fun j ↦ (Z j).2 := by
      funext j
      simp [reversal_apply, contactScatter_of_isContactMatching hM, contactVelocity_def]
    simp only [hv, matchingVelocityScatter_neg, Pi.neg_apply, neg_neg]
    rw [matchingVelocityScatter_contactPartner_involutive hM, reversal_fst]
  · have hM' : ¬ IsContactMatching ε (reversal d ε Z) := (isContactMatching_congr hpos).not.1 hM
    simp [reversal_apply, contactScatter_of_not_isContactMatching hM,
      contactScatter_of_not_isContactMatching hM']

theorem reversal_involutive (ε : ℝ) : Involutive (reversal (N := N) (X := X) d ε) :=
  reversal_reversal ε

/-- **Without contacts the contact scattering is the identity.** -/
theorem contactScatter_of_contactPairs_eq_empty {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (h : contactPairs ε Z = ∅) :
    contactScatter d ε Z = Z := by
  rw [contactScatter_of_isContactMatching (isContactMatching_of_contactPairs_eq_empty h)]
  funext i
  rw [contactVelocity_def, matchingVelocityScatter_apply_of_fixed _ _ _
    (contactPartner_of_contactPairs_eq_empty h i)]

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

/-- **The reversal commutes with relabelling.** -/
theorem reversal_comp (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (e : Equiv.Perm (Fin N)) :
    reversal d ε (Z ∘ e) = reversal d ε Z ∘ e := by
  funext i
  simp [reversal_apply, contactScatter_comp]

end TauCeti.HardSphere
