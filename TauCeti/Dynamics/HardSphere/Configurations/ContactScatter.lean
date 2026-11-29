/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.SignedContact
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

@[simp] theorem contactPairs_contactScatter (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactPairs ε (contactScatter d ε Z) = contactPairs ε Z := by
  ext q
  induction q using Sym2.ind with
  | h i j => simp

@[simp] theorem isContactMatching_contactScatter (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    IsContactMatching ε (contactScatter d ε Z) ↔ IsContactMatching ε Z := by
  simp only [isContactMatching_iff]
  rw [contactPairs_contactScatter]

omit [ProperSpace X] [MeasureSpace X] [BorelSpace X] [FlatPositionSpace d X] in
private theorem contact_partner_unique {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hm : IsContactMatching ε Z) {i j k : Fin N}
    (hj : s(i, j) ∈ contactPairs ε Z) (hk : s(i, k) ∈ contactPairs ε Z) : j = k := by
  have hp : (s(i, j) : Sym2 (Fin N)) = s(i, k) := by
    by_contra h
    have hm' := (isContactMatching_iff ε Z).mp hm
    exact hm' hj hk h i (by simp) (by simp)
  rcases Sym2.eq_iff.mp hp with ⟨_, h⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact h₂.trans h₁

omit [ProperSpace X] [MeasureSpace X] [BorelSpace X] [FlatPositionSpace d X] in
private theorem contactMatching_iff_partner_unique {ε : ℝ}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} :
    IsContactMatching ε Z ↔ ∀ i j k : Fin N, s(i, j) ∈ contactPairs ε Z →
      s(i, k) ∈ contactPairs ε Z → j = k := by
  constructor
  · intro hm i j k
    exact contact_partner_unique hm
  · intro h
    apply (isContactMatching_iff ε Z).mpr
    intro p hp q hq hpq i hp_i hq_i
    obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp hp_i
    obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.mp hq_i
    exact hpq (congrArg (fun l ↦ s(i, l)) (h i j k hp hq))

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

theorem contactScatter_snd_of_partner {ε : ℝ} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hm : IsContactMatching ε Z) {i j : Fin N} (hj : s(i, j) ∈ contactPairs ε Z) :
    (contactScatter d ε Z i).2 =
      (scatter (contactNormal d ε (Z i).1 (Z j).1) ((Z i).2, (Z j).2)).1 := by
  classical
  simp only [contactScatter, hm, ite_true]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ ite_eq_right (fun hk ↦
    hkj (contact_partner_unique hm hk hj))) (by simp), ite_eq_left hj]
  abel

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

private theorem contactNormal_eq_zero_of_invalid {ε : ℝ} {x y : X} (hdist : dist x y = ε)
    (h : ¬ (0 < ε ∧ ENNReal.ofReal ε < FlatPositionSpace.radius d X)) :
    contactNormal d ε x y = 0 := by
  by_cases hε : 0 < ε
  · have hn : FlatPositionSpace.radius d X ≤ ‖x - y‖ₑ := by
      rw [← ofReal_norm, ← dist_eq_norm, hdist]
      exact le_of_not_gt fun hρ ↦ h ⟨hε, hρ⟩
    rw [contactNormal_def, FlatPositionSpace.shortLift_eq_zero_of_radius_le hn, smul_zero]
  · have he : ε = 0 := le_antisymm (le_of_not_gt hε) (hdist ▸ dist_nonneg)
    simp [he, contactNormal_def]

private theorem scatter_contactNormal_scatter {ε : ℝ} {x y : X} (hdist : dist x y = ε)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    scatter (contactNormal d ε x y) (scatter (contactNormal d ε x y) p) = p := by
  by_cases h : 0 < ε ∧ ENNReal.ofReal ε < FlatPositionSpace.radius d X
  · exact scatter_scatter _ (norm_contactNormal h.1 h.2 hdist) _
  · have hzero (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
        scatter 0 q = q := scatter_eq_self_of_inner_sub_eq_zero 0 q (by simp)
    rw [contactNormal_eq_zero_of_invalid hdist h, hzero, hzero]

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

/-- Negate all velocities without moving any position. -/
def negateVelocities (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    Fin N → X × EuclideanSpace ℝ (Fin d) := fun i ↦ ((Z i).1, -(Z i).2)

/-- Contact time reversal scatters and then reverses the velocities. -/
def reversal (d : ℕ) [FlatPositionSpace d X] (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    Fin N → X × EuclideanSpace ℝ (Fin d) :=
  negateVelocities (contactScatter d ε Z)

omit [ProperSpace X] [MeasureSpace X] [BorelSpace X] [FlatPositionSpace d X] in
@[simp] theorem contactPairs_negateVelocities (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactPairs ε (negateVelocities Z) = contactPairs ε Z := by
  ext q
  induction q using Sym2.ind with
  | h i j => simp [negateVelocities]

theorem contactScatter_negateVelocities (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε (negateVelocities Z) = negateVelocities (contactScatter d ε Z) := by
  have hm' : IsContactMatching ε (negateVelocities Z) ↔ IsContactMatching ε Z := by
    simp only [isContactMatching_iff]
    rw [contactPairs_negateVelocities]
  by_cases hm : IsContactMatching ε Z
  · funext i
    apply Prod.ext (by simp only [negateVelocities, contactScatter_fst])
    by_cases h : ∃ j, s(i, j) ∈ contactPairs ε Z
    · obtain ⟨j, hj⟩ := h
      have hj' : s(i, j) ∈ contactPairs ε (negateVelocities Z) := by simpa using hj
      rw [contactScatter_snd_of_partner (hm'.2 hm) hj']
      simp only [negateVelocities, contactScatter_snd_of_partner hm hj]
      exact congrArg Prod.fst ((scatter (contactNormal d ε (Z i).1 (Z j).1)).map_neg
        ((Z i).2, (Z j).2))
    · have hi j : s(i, j) ∉ contactPairs ε Z := fun hj ↦ h ⟨j, hj⟩
      rw [contactScatter_snd_of_no_partner (fun j ↦ by simpa using hi j)]
      simp only [negateVelocities, contactScatter_snd_of_no_partner hi]
  · rw [contactScatter_eq_of_not_isContactMatching (fun h ↦ hm (hm'.1 h)),
      contactScatter_eq_of_not_isContactMatching hm]

/-- Contact time reversal is an involution at every diameter. -/
theorem reversal_involutive (ε : ℝ) :
    Function.Involutive (reversal (X := X) (N := N) d ε) := by
  intro Z
  rw [reversal, reversal, contactScatter_negateVelocities, contactScatter_involutive ε Z]
  funext i
  simp [negateVelocities]

/-- Only the velocities change, so scattering preserves weak separation. -/
theorem contactScatter_mem_hardCoreSet_iff (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    contactScatter d ε Z ∈ hardCoreSet ε N ↔ Z ∈ hardCoreSet ε N := by
  simp only [mem_hardCoreSet_iff, contactScatter_fst]

/-- Time reversal preserves weak separation. -/
theorem reversal_mem_hardCoreSet_iff (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    reversal d ε Z ∈ hardCoreSet ε N ↔ Z ∈ hardCoreSet ε N := by
  simp only [reversal, negateVelocities, mem_hardCoreSet_iff, contactScatter_fst]

private theorem signedContact_matching {ε sign : ℝ} {i j : Fin N}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hZ : Z ∈ signedContact d ε sign i j) : IsContactMatching ε Z := by
  simp only [isContactMatching_iff]
  rw [(mem_signedContact_iff.mp hZ).2.1]
  exact Set.pairwise_singleton _ _

/-- For genuine unit-normal contacts, scattering reverses the normal relative velocity. -/
theorem normalVelocity_contactScatter {ε : ℝ} (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε < FlatPositionSpace.radius d X)
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} (hm : IsContactMatching ε Z)
    {i j : Fin N} (hij : s(i, j) ∈ contactPairs ε Z) :
    normalVelocity d ε (contactScatter d ε Z) i j = -normalVelocity d ε Z i j := by
  let ν := contactNormal d ε (Z i).1 (Z j).1
  have hν : ‖ν‖ = 1 := norm_contactNormal hε hρ (mk_mem_contactPairs.mp hij).2
  have hpair := contactScatter_pair_of_partner hm hij
  have hf : (contactScatter d ε Z i).2 =
      (scatter ν ((Z i).2, (Z j).2)).1 := congrArg Prod.fst hpair
  have hs : (contactScatter d ε Z j).2 =
      (scatter ν ((Z i).2, (Z j).2)).2 := congrArg Prod.snd hpair
  rw [normalVelocity_def, contactScatter_fst, contactScatter_fst, hf, hs, normalVelocity_def]
  exact scatter_inner_sub ν hν ((Z i).2, (Z j).2)

/-- Scattering maps any signed single-contact piece to the opposite piece. -/
theorem mapsTo_contactScatter_signedContact {ε : ℝ} (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε < FlatPositionSpace.radius d X) (sign : ℝ) (i j : Fin N) :
    MapsTo (contactScatter d ε) (signedContact (X := X) d ε sign i j)
      (signedContact d ε (-sign) i j) := by
  intro Z hz
  obtain ⟨hweak, hsingle, hsign⟩ := mem_signedContact_iff.mp hz
  have hmem : s(i, j) ∈ contactPairs ε Z := hsingle ▸ mem_singleton _
  rw [mem_signedContact_iff, contactScatter_mem_hardCoreSet_iff, contactPairs_contactScatter,
    normalVelocity_contactScatter hε hρ (signedContact_matching hz) hmem, neg_mul_neg]
  exact ⟨hweak, hsingle, hsign⟩

/-- Time reversal preserves the sign of every signed single-contact piece. -/
theorem mapsTo_reversal_signedContact {ε : ℝ} (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε < FlatPositionSpace.radius d X) (sign : ℝ) (i j : Fin N) :
    MapsTo (reversal d ε) (signedContact (X := X) d ε sign i j)
      (signedContact d ε sign i j) := by
  intro Z hz
  obtain ⟨hweak, hsingle, hsign⟩ := mem_signedContact_iff.mp hz
  have hmem : s(i, j) ∈ contactPairs ε Z := hsingle ▸ mem_singleton _
  rw [mem_signedContact_iff, reversal_mem_hardCoreSet_iff, reversal, contactPairs_negateVelocities,
    contactPairs_contactScatter]
  refine ⟨hweak, hsingle, ?_⟩
  have hneg (W : Fin N → X × EuclideanSpace ℝ (Fin d)) :
      normalVelocity d ε (negateVelocities W) i j = -normalVelocity d ε W i j := by
    simp only [normalVelocity_def, negateVelocities, neg_sub_neg, ← neg_sub (W i).2 (W j).2,
      inner_neg_left]
  rwa [hneg, normalVelocity_contactScatter hε hρ (signedContact_matching hz) hmem, neg_neg]


omit [FlatPositionSpace d X] in
private theorem measurableSet_isContactPair (ε : ℝ) (i j : Fin N) :
    MeasurableSet {Z : Fin N → X × EuclideanSpace ℝ (Fin d) | s(i, j) ∈ contactPairs ε Z} := by
  by_cases hne : i ≠ j
  · have hd : Continuous fun Z : Fin N → X × EuclideanSpace ℝ (Fin d) ↦
        dist (Z i).1 (Z j).1 := by fun_prop
    simpa [mk_mem_contactPairs, hne] using
      (isClosed_eq hd (continuous_const (y := ε))).measurableSet
  · simp [mk_mem_contactPairs, hne]

omit [FlatPositionSpace d X] in
private theorem measurableSet_isContactMatching (ε : ℝ) :
    MeasurableSet {Z : Fin N → X × EuclideanSpace ℝ (Fin d) | IsContactMatching ε Z} := by
  have h (i j k : Fin N) : MeasurableSet {Z : Fin N → X × EuclideanSpace ℝ (Fin d) |
      s(i, j) ∈ contactPairs ε Z → s(i, k) ∈ contactPairs ε Z → j = k} := by
    by_cases he : j = k
    · simp [he]
    · have hi := (measurableSet_isContactPair (X := X) (d := d) ε i j).inter
        (measurableSet_isContactPair (X := X) (d := d) ε i k)
      convert hi.compl using 1
      ext Z
      simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, he]
      tauto
  have hset : {Z : Fin N → X × EuclideanSpace ℝ (Fin d) | IsContactMatching ε Z} =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ k : Fin N, {Z | s(i, j) ∈ contactPairs ε Z →
        s(i, k) ∈ contactPairs ε Z → j = k} := by
    ext Z
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using
      (contactMatching_iff_partner_unique (Z := Z) (ε := ε))
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun k ↦ h i j k

private theorem measurable_shortLift :
    Measurable (FlatPositionSpace.shortLift (d := d) : X → EuclideanSpace ℝ (Fin d)) := by
  classical
  have hs : (Metric.eball (0 : X) (FlatPositionSpace.radius d X)).piecewise
      (FlatPositionSpace.shortLift (d := d)) (fun _ ↦ 0) =
      (FlatPositionSpace.shortLift (d := d) : X → EuclideanSpace ℝ (Fin d)) := by
    funext x
    by_cases hx : x ∈ Metric.eball (0 : X) (FlatPositionSpace.radius d X)
    · simp [Set.piecewise_eq_of_mem, hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      symm
      apply FlatPositionSpace.shortLift_eq_zero_of_radius_le
      simpa only [Metric.mem_eball, edist_zero_right, not_lt] using hx
  rw [← hs]
  exact FlatPositionSpace.continuousOn_shortLift.measurable_piecewise continuousOn_const
    Metric.isOpen_eball.measurableSet


/-- Scattering commutes with relabelling the particles. -/
theorem contactScatter_comp (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (e : Equiv.Perm (Fin N)) :
    contactScatter d ε (Z ∘ e) = contactScatter d ε Z ∘ e := by
  have hpair (i j : Fin N) :
      s(i, j) ∈ contactPairs ε (Z ∘ e) ↔ s(e i, e j) ∈ contactPairs ε Z := by
    simp only [mk_mem_contactPairs, Function.comp_apply, e.injective.ne_iff]
  have hm_iff : IsContactMatching ε (Z ∘ e) ↔ IsContactMatching ε Z := by
    rw [contactMatching_iff_partner_unique, contactMatching_iff_partner_unique]
    constructor
    · intro h i j k hj hk
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      obtain ⟨k, rfl⟩ := e.surjective k
      exact congrArg e (h i j k ((hpair i j).2 hj) ((hpair i k).2 hk))
    · intro h i j k hj hk
      exact e.injective (h _ _ _ ((hpair i j).1 hj) ((hpair i k).1 hk))
  by_cases hm : IsContactMatching ε Z
  · funext i
    apply Prod.ext (by simp only [Function.comp_apply, contactScatter_fst])
    simp only [Function.comp_apply]
    by_cases h : ∃ j, s(i, j) ∈ contactPairs ε (Z ∘ e)
    · obtain ⟨j, hj⟩ := h
      rw [contactScatter_snd_of_partner (hm_iff.2 hm) hj,
        contactScatter_snd_of_partner hm ((hpair _ _).1 hj)]
      rfl
    · have hi j : s(i, j) ∉ contactPairs ε (Z ∘ e) := fun hj ↦ h ⟨j, hj⟩
      have hi' (j : Fin N) : s(e i, j) ∉ contactPairs ε Z := by
        obtain ⟨k, rfl⟩ := e.surjective j
        exact fun hk ↦ hi k ((hpair i k).2 hk)
      rw [contactScatter_snd_of_no_partner hi, contactScatter_snd_of_no_partner hi']
      rfl
  · rw [contactScatter_eq_of_not_isContactMatching (fun h ↦ hm (hm_iff.1 h)),
      contactScatter_eq_of_not_isContactMatching hm]

/-- Time reversal commutes with relabelling the particles. -/
theorem reversal_comp (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (e : Equiv.Perm (Fin N)) :
    reversal d ε (Z ∘ e) = reversal d ε Z ∘ e := by
  rw [reversal, contactScatter_comp, reversal]
  rfl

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
    exact hc.smul ((measurable_shortLift (d := d)).comp hd.measurable)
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
        contactNormal_eq_zero_of_invalid (mk_mem_contactPairs.mp hj).2 h]
      exact congrArg Prod.fst (scatter_eq_self_of_inner_sub_eq_zero 0 _ (by simp))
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

/-- Reversing all velocities without moving positions preserves the native phase volume. -/
theorem measurePreserving_negateVelocities :
    MeasurePreserving (negateVelocities (X := X) (N := N) (d := d))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  let _ : SigmaFinite (volume : Measure X) := FlatPositionSpace.sigmaFinite_volume (d := d)
  have hneg : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin d) ↦ -v) volume volume :=
    (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin d)).measurePreserving
  exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ (MeasurePreserving.id _).prod hneg

/-- Contact time reversal preserves the native phase volume. -/
theorem measurePreserving_reversal (ε : ℝ) :
    MeasurePreserving (reversal (X := X) (N := N) d ε)
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure X).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  measurePreserving_negateVelocities.comp (measurePreserving_contactScatter ε)


/-- Scattering preserves the phase volume restricted to closed hard-core configurations. -/
theorem measurePreserving_contactScatter_hardCoreSet (ε : ℝ) :
    MeasurePreserving (contactScatter (X := X) (N := N) d ε)
      (volume.restrict (hardCoreSet ε N)) (volume.restrict (hardCoreSet ε N)) := by
  have hpre : contactScatter (X := X) d ε ⁻¹' hardCoreSet ε N = hardCoreSet ε N := by
    ext Z
    exact contactScatter_mem_hardCoreSet_iff ε Z
  simpa only [hpre, volume_pi, Measure.volume_eq_prod X (EuclideanSpace ℝ (Fin d))] using
    (measurePreserving_contactScatter (d := d) (X := X) (N := N) ε).restrict_preimage
      (isClosed_hardCoreSet ε N).measurableSet

/-- Time reversal preserves the phase volume restricted to closed hard-core configurations. -/
theorem measurePreserving_reversal_hardCoreSet (ε : ℝ) :
    MeasurePreserving (reversal (X := X) (N := N) d ε)
      (volume.restrict (hardCoreSet ε N)) (volume.restrict (hardCoreSet ε N)) := by
  have hpre : reversal (X := X) d ε ⁻¹' hardCoreSet ε N = hardCoreSet ε N := by
    ext Z
    exact reversal_mem_hardCoreSet_iff ε Z
  simpa only [hpre, volume_pi, Measure.volume_eq_prod X (EuclideanSpace ℝ (Fin d))] using
    (measurePreserving_reversal (d := d) (X := X) (N := N) ε).restrict_preimage
      (isClosed_hardCoreSet ε N).measurableSet

end

end TauCeti.HardSphere
