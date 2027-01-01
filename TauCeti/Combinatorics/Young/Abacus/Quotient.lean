/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Abacus.Basic

/-!
# The ordered core and quotient of a Young diagram

The levels on each runner are themselves beta-numbers. They encode a quotient diagram,
whose rows record how far the beads lie above the packed levels. Adding a multiple of the
number of runners to the bead count pads each runner without permuting the runner labels.
The ordered quotient is independent of the choice of display covering all rows with bead
count divisible by the number of runners. The core recovers the bead counts for any
sufficiently large display, so the core and ordered quotient together recover the original
diagram via `YoungDiagram.coreQuotientEquiv`. The sum of the sizes of the quotient diagrams
is the weight of the original diagram.

This is the abacus construction of James and Kerber, *The Representation Theory of the
Symmetric Group*, §2.7. We use `YoungDiagram.runnerLevels` for the displayed levels and
`YoungDiagram.ofBetaSet` for their interpretation as a diagram.
-/

public section

namespace YoungDiagram

open Finset

variable {μ ν κ : YoungDiagram} {p r : ℕ}

/-- The quotient on runner `i` of the display with `r` beads. -/
noncomputable def runnerQuotientAt (μ : YoungDiagram) (r : ℕ) (i : Fin p) : YoungDiagram :=
  ofBetaSet (μ.runnerLevels r i)

/-- The displayed runner quotient is the diagram encoded by the levels on that runner. -/
theorem runnerQuotientAt_def (μ : YoungDiagram) (r : ℕ) (i : Fin p) :
    μ.runnerQuotientAt r i = ofBetaSet (μ.runnerLevels r i) := (rfl)

/-- The displayed runner has enough beads for the rows of its quotient. -/
theorem colLen_zero_runnerQuotientAt_le (μ : YoungDiagram) (r : ℕ) (i : Fin p) :
    (μ.runnerQuotientAt r i).colLen 0 ≤ (μ.runnerLevels r i).card :=
  colLen_zero_ofBetaSet_le _

/-- The levels on a runner are the beta-set of its quotient with the same bead count. -/
@[simp] theorem betaSet_runnerQuotientAt (μ : YoungDiagram) (r : ℕ) (i : Fin p) :
    (μ.runnerQuotientAt r i).betaSet (μ.runnerLevels r i).card = μ.runnerLevels r i :=
  betaSet_ofBetaSet _

/-- Padding an abacus by a whole number of beads per runner preserves each runner's quotient. -/
theorem runnerQuotientAt_add_mul (hμ : μ.colLen 0 ≤ r) (k : ℕ) (i : Fin p) :
    μ.runnerQuotientAt (r + p * k) i = μ.runnerQuotientAt r i := by
  have hq := colLen_zero_runnerQuotientAt_le μ r i
  rw [runnerQuotientAt, runnerLevels_add_mul hμ, ← betaSet_runnerQuotientAt μ r i,
    ← betaSet_add hq, ofBetaSet_betaSet (hq.trans (Nat.le_add_right _ _))]

/-- The ordered `p`-quotient, indexed by runner residues in a display with bead count
divisible by `p`. -/
noncomputable def runnerQuotient (μ : YoungDiagram) (i : Fin p) : YoungDiagram :=
  μ.runnerQuotientAt (p * μ.colLen 0) i

/-- The ordered quotient can be read from any display that covers the rows and whose bead
count is divisible by the number of runners. -/
theorem runnerQuotient_eq_runnerQuotientAt (hμ : μ.colLen 0 ≤ r) (hr : p ∣ r) (i : Fin p) :
    μ.runnerQuotient i = μ.runnerQuotientAt r i := by
  have hbase : μ.colLen 0 ≤ p * μ.colLen 0 :=
    Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨k, rfl⟩ := hr
  rw [runnerQuotient, ← runnerQuotientAt_add_mul hbase k i, Nat.add_comm,
    runnerQuotientAt_add_mul hμ]

/-- The ordered quotient of a `p`-core consists entirely of empty diagrams. -/
@[simp] theorem runnerQuotient_core (p : ℕ) (μ : YoungDiagram) :
    (core p μ).runnerQuotient = fun _ : Fin p ↦ ⊥ := by
  funext i
  have hrows : (core p μ).colLen 0 ≤ p * (core p μ).colLen 0 :=
    Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt)
  rw [runnerQuotient, runnerQuotientAt_def,
    (terminal_iff_runnerLevels_eq_range hrows).mp (isCoreOf_core p μ).terminal i,
    ofBetaSet_range]

private theorem runnerQuotients_inj (hcore : core p μ = core p ν)
    (hq : ∀ i : Fin p, μ.runnerQuotient i = ν.runnerQuotient i) : μ = ν := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using hcore
  let r := p * (μ.colLen 0 + ν.colLen 0)
  have hrows : μ.colLen 0 + ν.colLen 0 ≤ r := Nat.le_mul_of_pos_left _ hp
  have hμ : μ.colLen 0 ≤ r := (Nat.le_add_right _ _).trans hrows
  have hν : ν.colLen 0 ≤ r := (Nat.le_add_left _ _).trans hrows
  have hr : p ∣ r := dvd_mul_right _ _
  apply eq_of_runnerLevels_eq hp hμ hν
  intro i
  have hc := (core_eq_iff_card_runnerLevels_eq hp hμ hν).mp hcore i
  rw [← betaSet_runnerQuotientAt μ r i, ← betaSet_runnerQuotientAt ν r i, hc,
    ← runnerQuotient_eq_runnerQuotientAt hμ hr, ← runnerQuotient_eq_runnerQuotientAt hν hr, hq]

/-- With a positive number of runners, some display with bead count divisible by `p`
covers all rows of `κ` and has enough beads on each runner for the rows of its quotient. -/
theorem exists_sufficient_runnerLevels (hp : 0 < p) (κ : YoungDiagram)
    (q : Fin p → YoungDiagram) :
    ∃ r, κ.colLen 0 ≤ r ∧ p ∣ r ∧ ∀ i, (q i).colLen 0 ≤ (κ.runnerLevels r i).card := by
  let r := p * κ.colLen 0
  let k := univ.sup fun i : Fin p ↦ (q i).colLen 0
  have hκ : κ.colLen 0 ≤ r := Nat.le_mul_of_pos_left _ hp
  refine ⟨r + p * k, hκ.trans (Nat.le_add_right _ _),
    dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _), fun i ↦ ?_⟩
  rw [card_runnerLevels_add_mul hκ]
  exact (le_sup (f := fun i ↦ (q i).colLen 0) (mem_univ i)).trans (Nat.le_add_left _ _)

private theorem exists_core_runnerQuotient_at (hκ : core p κ = κ)
    (hrows : κ.colLen 0 ≤ r) (hr : p ∣ r) (q : Fin p → YoungDiagram)
    (hq : ∀ i, (q i).colLen 0 ≤ (κ.runnerLevels r i).card) :
    ∃ μ, μ.colLen 0 ≤ r ∧ core p μ = κ ∧ (∀ i, μ.runnerQuotient i = q i) ∧
      ∀ i, μ.runnerLevels r i = (q i).betaSet (κ.runnerLevels r i).card := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨κ, hrows, hκ, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  let levels := fun i ↦ (q i).betaSet (κ.runnerLevels r i).card
  have hcard : ∑ i, (levels i).card = r := by
    simp only [levels, card_betaSet]
    exact sum_card_runnerLevels hp κ r
  obtain ⟨μ, hμ, hlevels⟩ := exists_runnerLevels_eq levels hcard
  refine ⟨μ, hμ, ?_, fun i ↦ ?_, hlevels⟩
  · rw [← hκ]
    exact (core_eq_iff_card_runnerLevels_eq hp hμ hrows).mpr fun i ↦ by
      simp [hlevels i, levels]
  · rw [runnerQuotient_eq_runnerQuotientAt hμ hr, runnerQuotientAt, hlevels i]
    exact ofBetaSet_betaSet (hq i)

private theorem exists_core_runnerQuotient (hκ : core p κ = κ) (q : Fin p → YoungDiagram) :
    ∃ μ, core p μ = κ ∧ ∀ i, μ.runnerQuotient i = q i := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨κ, hκ, fun i ↦ i.elim0⟩
  obtain ⟨r, hrows, hr, hq⟩ := exists_sufficient_runnerLevels hp κ q
  obtain ⟨μ, _, hc, hquot, _⟩ := exists_core_runnerQuotient_at hκ hrows hr q hq
  exact ⟨μ, hc, hquot⟩

/-- The bijection between Young diagrams and pairs of a `p`-core diagram and an ordered
`p`-tuple of quotient diagrams. The inverse assembles the runner displays of the quotients
using the bead counts of the core. -/
noncomputable def coreQuotientEquiv (p : ℕ) :
    YoungDiagram ≃ {κ : YoungDiagram // core p κ = κ} × (Fin p → YoungDiagram) :=
  Equiv.ofBijective (fun μ ↦ (⟨core p μ, core_core p μ⟩, μ.runnerQuotient))
    ⟨fun _ _ h ↦ runnerQuotients_inj (congrArg (fun x ↦ x.1.val) h)
      (congrFun (congrArg Prod.snd h)),
      fun ⟨⟨κ, hκ⟩, q⟩ ↦ by
        obtain ⟨μ, hc, hq⟩ := exists_core_runnerQuotient hκ q
        exact ⟨μ, Prod.ext (Subtype.ext hc) (funext hq)⟩⟩

/-- The forward core–quotient map reads the core and the ordered runner quotients. -/
theorem coreQuotientEquiv_apply (p : ℕ) (μ : YoungDiagram) :
    coreQuotientEquiv p μ = (⟨core p μ, core_core p μ⟩, μ.runnerQuotient) := (rfl)

/-- The first component of the core–quotient map is the core. -/
@[simp] theorem coreQuotientEquiv_apply_fst (p : ℕ) (μ : YoungDiagram) :
    (coreQuotientEquiv p μ).1 = ⟨core p μ, core_core p μ⟩ := (rfl)

/-- The second component of the core–quotient map is the ordered runner quotient. -/
@[simp] theorem coreQuotientEquiv_apply_snd (p : ℕ) (μ : YoungDiagram) :
    (coreQuotientEquiv p μ).2 = μ.runnerQuotient := (rfl)

/-- Reconstruction from a core and quotient diagrams has the prescribed core. -/
@[simp] theorem core_coreQuotientEquiv_symm
    (data : {κ : YoungDiagram // core p κ = κ} × (Fin p → YoungDiagram)) :
    core p ((coreQuotientEquiv p).symm data) = data.1.val := by
  simpa only [coreQuotientEquiv_apply] using
    congrArg (fun x ↦ x.1.val) ((coreQuotientEquiv p).apply_symm_apply data)

/-- Reconstruction from a core and quotient diagrams has the prescribed quotient on each runner. -/
@[simp] theorem runnerQuotient_coreQuotientEquiv_symm
    (data : {κ : YoungDiagram // core p κ = κ} × (Fin p → YoungDiagram)) (i : Fin p) :
    ((coreQuotientEquiv p).symm data).runnerQuotient i = data.2 i := by
  simpa only [coreQuotientEquiv_apply] using
    congrArg (fun x ↦ x.2 i) ((coreQuotientEquiv p).apply_symm_apply data)

/-- For a display of the core with a multiple of `p` beads, if every runner has enough beads
for its quotient, replacing the core's runner levels by the beta-sets of the quotients gives
the display of the reconstructed diagram. -/
theorem runnerLevels_coreQuotientEquiv_symm (hr : p ∣ r)
    (data : {κ : YoungDiagram // core p κ = κ} × (Fin p → YoungDiagram))
    (hκ : data.1.val.colLen 0 ≤ r)
    (hq : ∀ i, (data.2 i).colLen 0 ≤ (data.1.val.runnerLevels r i).card) :
    ((coreQuotientEquiv p).symm data).colLen 0 ≤ r ∧
      ∀ i, ((coreQuotientEquiv p).symm data).runnerLevels r i =
        (data.2 i).betaSet (data.1.val.runnerLevels r i).card := by
  obtain ⟨μ, hμ, hc, hquot, hlevels⟩ :=
    exists_core_runnerQuotient_at data.1.property hκ hr data.2 hq
  have h : (coreQuotientEquiv p).symm data = μ := by
    apply runnerQuotients_inj
    · rw [core_coreQuotientEquiv_symm, hc]
    · intro i
      rw [runnerQuotient_coreQuotientEquiv_symm, hquot]
  rw [h]
  exact ⟨hμ, hlevels⟩

private theorem sum_runnerLevels_eq (hμ : μ.colLen 0 ≤ r) (hr : p ∣ r) (i : Fin p) :
    ∑ x ∈ μ.runnerLevels r i, x =
      (μ.runnerQuotient i).card + ∑ x ∈ (core p μ).runnerLevels r i, x := by
  have hpacked := (isCoreOf_core p μ).runnerLevels_eq_range hμ i
  rw [runnerQuotient_eq_runnerQuotientAt hμ hr, hpacked]
  simpa only [betaSet_runnerQuotientAt] using sum_betaSet (colLen_zero_runnerQuotientAt_le μ r i)

/-- The size of a Young diagram is the size of its core plus `p` times the sum of the
sizes of its ordered quotient diagrams. -/
theorem card_eq_card_core_add_mul_sum_card_runnerQuotient (p : ℕ) (μ : YoungDiagram) :
    μ.card = (core p μ).card + p * ∑ i : Fin p, (μ.runnerQuotient i).card := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  let r := p * μ.colLen 0
  have hμ : μ.colLen 0 ≤ r := Nat.le_mul_of_pos_left _ hp
  have hκ : (core p μ).colLen 0 ≤ r :=
    (colLen_le_of_le (isCoreOf_core p μ).reachable.le_of_removesHook 0).trans hμ
  have hr : p ∣ r := dvd_mul_right _ _
  have hcounts (i : Fin p) :=
    ((isCoreOf_core p μ).reachable.card_runnerLevels_eq_of_removesHook hμ i).symm
  have hsum : ∑ b ∈ μ.betaSet r, b =
      (∑ b ∈ (core p μ).betaSet r, b) + p * ∑ i : Fin p, (μ.runnerQuotient i).card := by
    rw [sum_betaSet_eq_sum_runnerLevels hp, sum_betaSet_eq_sum_runnerLevels hp, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hcounts i, sum_runnerLevels_eq hμ hr, mul_add]
    omega
  rw [sum_betaSet hμ, sum_betaSet hκ] at hsum
  omega

/-- The weight of a Young diagram is the sum of the sizes of its ordered quotient diagrams. -/
theorem weight_eq_sum_card_runnerQuotient (p : ℕ) (μ : YoungDiagram) :
    weight p μ = ∑ i : Fin p, (μ.runnerQuotient i).card := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  apply Nat.eq_of_mul_eq_mul_left hp
  have hweight := card_eq_card_core_add_mul_weight p μ
  have hquot := card_eq_card_core_add_mul_sum_card_runnerQuotient p μ
  omega

end YoungDiagram
