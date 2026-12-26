/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.GameTheory.Regret.Matching.Plus
public import TauCeti.GameTheory.SequenceForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterfactual values, laminar regret decomposition, and CFR

In a tree-form sequential decision process with parent map `parent : J → Option (Σ j, A j)` and
rank `ρ : J → ℕ`, a player with behavioral weights `b t` plays the sequence form `x t` and earns
linear utility `∑ s, ℓ t s * x t s` in round `t`. The *counterfactual values* `V t`
(`TauCeti.IsCounterfactualValue`) propagate `ℓ t` from the leaves up via `b t`, and the *local
regret* `TauCeti.localRegret b V T j a` equals `TauCeti.regret` at `j` against `V · ⟨j, ·⟩`.

The *laminar regret decomposition* (`TauCeti.sum_sub_eq_sum_mul_localRegret`) expresses the
sequence-form regret against any vector `y` satisfying `y none = 1` and flow conservation as the
`y`-weighted sum of the local regrets, without assuming `y ≥ 0`, simplex weights, or a rank. For
`y ∈ sequenceFormPolytope parent`, the rank bounds `y (parent j) ≤ 1` and yields
`TauCeti.laminar_regret_le`.

*Counterfactual regret minimization* (`TauCeti.IsCFR`) and *CFR+* (`TauCeti.IsCFRPlus`) run regret
matching and regret matching+ at every decision point on the counterfactual values. Both achieve
regret at most `∑ j, w j * √(|A j| * T)` for local value ranges `w j` (`TauCeti.cfr_regret_le`,
`TauCeti.cfrPlus_regret_le`), and explicit `O(√T)` bounds from `|ℓ t (some s)| ≤ L` via subtree
sizes (`TauCeti.subtreePoints`, `TauCeti.subtreeSeqs`).

## References

* M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
  incomplete information*, NeurIPS 2007, Theorems 3 and 4.
* O. Tammelin, *Solving large imperfect information games using CFR+*, 2014, Section 2.
* G. Farina, C. Kroer and T. Sandholm, *Online convex optimization for sequential decision
  processes and extensive-form games*, AAAI 2019, Section "Laminar regret decomposition",
  Theorems 1 and 2.
-/

public section

open Finset Matrix

namespace TauCeti

variable {J : Type*} {A : J → Type*}

/-! ### Counterfactual values -/

section CounterfactualValue

private theorem sub_rank_lt [Fintype J] {parent : J → Option (Σ j, A j)} {ρ : J → ℕ}
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    {j j' : J} {a : A j} (h : parent j' = some ⟨j, a⟩) :
    univ.sup ρ + 1 - ρ j' < univ.sup ρ + 1 - ρ j := by
  have hlt := hρ j' j a h; have hle : ρ j' ≤ univ.sup ρ := le_sup (mem_univ j'); omega

/-- Leaves-up induction over decision points in a finite ranked decision process. -/
@[elab_as_elim]
theorem decisionPoint_induction_rev [Finite J] {parent : J → Option (Σ j, A j)} {ρ : J → ℕ}
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    {P : J → Prop} (step : ∀ j, (∀ j' a, parent j' = some ⟨j, a⟩ → P j') → P j) (j : J) :
    P j := by
  have : Fintype J := Fintype.ofFinite J
  let N := univ.sup ρ + 1
  induction j using (InvImage.wf (fun k ↦ N - ρ k) wellFounded_lt).induction with
  | _ j ih => exact step j fun j' a hj' ↦ ih j' (sub_rank_lt hρ hj')

variable [Fintype J] [DecidableEq J] [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
  {parent : J → Option (Σ j, A j)} {ρ : J → ℕ}
  {ℓ : Option (Σ j, A j) → ℝ} {b : ∀ j, A j → ℝ} {x : Option (Σ j, A j) → ℝ}
  {V V₁ V₂ : (Σ j, A j) → ℝ}

/-- `V` satisfies the counterfactual-value recursion for utility `ℓ` and weights `b`: each value
`V ⟨j, a⟩` is `ℓ (some ⟨j, a⟩)` plus the sum over direct children `j'` of the `b j'`-expected
counterfactual value at `j'`. -/
def IsCounterfactualValue (parent : J → Option (Σ j, A j)) (ℓ : Option (Σ j, A j) → ℝ)
    (b : ∀ j, A j → ℝ) (V : (Σ j, A j) → ℝ) : Prop :=
  ∀ s : Σ j, A j, V s = ℓ (some s) +
    ∑ j' with parent j' = some s, ∑ a', b j' a' * V ⟨j', a'⟩

/-- Unfolding `IsCounterfactualValue`. -/
theorem isCounterfactualValue_iff :
    IsCounterfactualValue parent ℓ b V ↔
      ∀ s : Σ j, A j, V s = ℓ (some s) +
        ∑ j' with parent j' = some s, ∑ a', b j' a' * V ⟨j', a'⟩ := Iff.rfl

/-- Constructive leaves-up definition of counterfactual values from a strictly increasing rank. -/
noncomputable def counterfactualValue (parent : J → Option (Σ j, A j)) (ρ : J → ℕ)
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) (ℓ : Option (Σ j, A j) → ℝ)
    (b : ∀ j, A j → ℝ) : (Σ j, A j) → ℝ :=
  let N := univ.sup ρ + 1
  let F : ∀ j : J, (∀ j' : J, InvImage (· < ·) (fun k ↦ N - ρ k) j' j → A j' → ℝ) → A j → ℝ :=
    fun j ih a ↦ ℓ (some ⟨j, a⟩) +
      ∑ j', if h : parent j' = some ⟨j, a⟩ then ∑ a', b j' a' * ih j' (sub_rank_lt hρ h) a' else 0
  fun ⟨j, a⟩ ↦ (InvImage.wf (fun k ↦ N - ρ k) wellFounded_lt).fix F j a

/-- `counterfactualValue` satisfies `IsCounterfactualValue`. -/
theorem isCounterfactualValue_counterfactualValue
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) (ℓ : Option (Σ j, A j) → ℝ)
    (b : ∀ j, A j → ℝ) :
    IsCounterfactualValue parent ℓ b (counterfactualValue parent ρ hρ ℓ b) := by
  intro ⟨j, a⟩; simp only [counterfactualValue]; rw [WellFounded.fix_eq]; simp [sum_filter]

/-- Counterfactual values exist for every utility vector and family of weights. -/
theorem exists_isCounterfactualValue (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (ℓ : Option (Σ j, A j) → ℝ) (b : ∀ j, A j → ℝ) : ∃ V, IsCounterfactualValue parent ℓ b V :=
  ⟨counterfactualValue parent ρ hρ ℓ b, isCounterfactualValue_counterfactualValue hρ ℓ b⟩

/-- In a ranked decision process, counterfactual values are unique. -/
theorem IsCounterfactualValue.unique (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (hV₁ : IsCounterfactualValue parent ℓ b V₁) (hV₂ : IsCounterfactualValue parent ℓ b V₂) :
    V₁ = V₂ := by
  have hpoint (j : J) : ∀ a : A j, V₁ ⟨j, a⟩ = V₂ ⟨j, a⟩ :=
    decisionPoint_induction_rev hρ (fun j ih a ↦ by
      rw [hV₁ ⟨j, a⟩, hV₂ ⟨j, a⟩]; congr 1
      exact sum_congr rfl fun j' hj' ↦ sum_congr rfl fun a' _ ↦ by
        rw [ih j' a (mem_filter.mp hj').right a']) j
  exact funext fun ⟨j, a⟩ ↦ hpoint j a

/-- Any counterfactual values for `ℓ` and `b` coincide with `counterfactualValue`. -/
theorem IsCounterfactualValue.eq_counterfactualValue
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (hV : IsCounterfactualValue parent ℓ b V) : V = counterfactualValue parent ρ hρ ℓ b :=
  hV.unique hρ (isCounterfactualValue_counterfactualValue hρ ℓ b)

/-- Algebraic identity relating `∑ s, ℓ s * z s` to counterfactual values `V` for any vector `z`. -/
theorem IsCounterfactualValue.sum_mul_add_sum_eq (hV : IsCounterfactualValue parent ℓ b V)
    (z : Option (Σ j, A j) → ℝ) :
    ∑ s, ℓ s * z s + ∑ j, (∑ a, b j a * V ⟨j, a⟩) * z (parent j) =
      (ℓ none + ∑ j with parent j = none, ∑ a, b j a * V ⟨j, a⟩) * z none +
        ∑ s : Σ j, A j, V s * z (some s) := by
  have hfib : ∑ j, (∑ a, b j a * V ⟨j, a⟩) * z (parent j) =
      ∑ s, z s * ∑ j with parent j = s, ∑ a, b j a * V ⟨j, a⟩ := by
    rw [← sum_fiberwise univ parent]
    exact sum_congr rfl fun s _ ↦ by
      rw [mul_sum]; exact sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).right, mul_comm]
  have hV' (s : Σ j, A j) : V s * z (some s) = ℓ (some s) * z (some s) +
      z (some s) * ∑ j with parent j = some s, ∑ a, b j a * V ⟨j, a⟩ := by rw [hV s]; ring
  rw [hfib, Fintype.sum_option, Fintype.sum_option]; simp_rw [hV', sum_add_distrib]; ring

/-- The utility of the sequence form `x` of `b` equals `ℓ none` plus the sum over root decision
points of their expected counterfactual values. -/
theorem IsSequenceForm.sum_mul_eq_of_isCounterfactualValue (hx : IsSequenceForm parent b x)
    (hV : IsCounterfactualValue parent ℓ b V) :
    ∑ s, ℓ s * x s = ℓ none + ∑ j with parent j = none, ∑ a, b j a * V ⟨j, a⟩ := by
  have heq : ∑ s : Σ j, A j, V s * x (some s) = ∑ j, (∑ a, b j a * V ⟨j, a⟩) * x (parent j) := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ ↦ by
      simp_rw [hx.apply_some, sum_mul]; exact sum_congr rfl fun a _ ↦ by ring
  have h := hV.sum_mul_add_sum_eq x; rw [hx.apply_none, mul_one] at h; linarith

end CounterfactualValue

/-! ### Local regrets and laminar regret decomposition -/

section Laminar

variable [∀ j, Fintype (A j)]

/-- Cumulative local regret at decision point `j` against action `a` after `T` rounds. -/
def localRegret (b : ℕ → ∀ j, A j → ℝ) (V : ℕ → (Σ j, A j) → ℝ) (T : ℕ) (j : J) (a : A j) : ℝ :=
  ∑ t ∈ range T, (V t ⟨j, a⟩ - ∑ a', b t j a' * V t ⟨j, a'⟩)

/-- Unfolding `localRegret`. -/
theorem localRegret_def (b : ℕ → ∀ j, A j → ℝ) (V : ℕ → (Σ j, A j) → ℝ) (T : ℕ) (j : J)
    (a : A j) :
    localRegret b V T j a = ∑ t ∈ range T, (V t ⟨j, a⟩ - ∑ a', b t j a' * V t ⟨j, a'⟩) := (rfl)

/-- `localRegret` at decision point `j` equals `TauCeti.regret` of `b · j` against `V · ⟨j, ·⟩`. -/
theorem localRegret_eq_regret (b : ℕ → ∀ j, A j → ℝ) (V : ℕ → (Σ j, A j) → ℝ) (T : ℕ) (j : J)
    (a : A j) : localRegret b V T j a = regret (fun t ↦ b t j) (fun t a' ↦ V t ⟨j, a'⟩) T a := by
  rw [localRegret_def, regret_def]; rfl

/-- Before any round, every local regret is `0`. -/
@[simp] theorem localRegret_zero (b : ℕ → ∀ j, A j → ℝ) (V : ℕ → (Σ j, A j) → ℝ) (j : J)
    (a : A j) : localRegret b V 0 j a = 0 := by simp [localRegret_def]

/-- Advancing one round adds the instantaneous local regret at `j`. -/
theorem localRegret_succ (b : ℕ → ∀ j, A j → ℝ) (V : ℕ → (Σ j, A j) → ℝ) (T : ℕ) (j : J)
    (a : A j) : localRegret b V (T + 1) j a =
      localRegret b V T j a + (V T ⟨j, a⟩ - ∑ a', b T j a' * V T ⟨j, a'⟩) := by
  simp only [localRegret_def, sum_range_succ]

/-- Local regret after `T` rounds depends only on rounds `t < T`. -/
theorem localRegret_congr {b₁ b₂ : ℕ → ∀ j, A j → ℝ} {V₁ V₂ : ℕ → (Σ j, A j) → ℝ} {T : ℕ}
    (hb : ∀ t < T, b₁ t = b₂ t) (hV : ∀ t < T, V₁ t = V₂ t) (j : J) (a : A j) :
    localRegret b₁ V₁ T j a = localRegret b₂ V₂ T j a :=
  sum_congr rfl fun t ht ↦ by rw [hb t (mem_range.mp ht), hV t (mem_range.mp ht)]

variable [Fintype J] [DecidableEq J] [∀ j, DecidableEq (A j)]
  {parent : J → Option (Σ j, A j)} {ρ : J → ℕ}
  {ℓ : ℕ → Option (Σ j, A j) → ℝ} {b : ℕ → ∀ j, A j → ℝ}
  {x : ℕ → Option (Σ j, A j) → ℝ} {V : ℕ → (Σ j, A j) → ℝ}
  {y : Option (Σ j, A j) → ℝ} {T : ℕ}

/-- **Single-round laminar identity**: for any `y` with `y none = 1` and flow conservation, the
single-round sequence-form regret against `y` is the `y`-weighted sum of instantaneous local
regrets. Neither `y ≥ 0`, simplex weights, nor a rank is needed. -/
theorem sum_sub_eq_sum_mul_instRegret {ℓ₀ : Option (Σ j, A j) → ℝ} {b₀ : ∀ j, A j → ℝ}
    {x₀ : Option (Σ j, A j) → ℝ} {V₀ : (Σ j, A j) → ℝ}
    (hx : IsSequenceForm parent b₀ x₀) (hV : IsCounterfactualValue parent ℓ₀ b₀ V₀)
    (hy1 : y none = 1) (hysum : ∀ j, ∑ a, y (some ⟨j, a⟩) = y (parent j)) :
    ∑ s, ℓ₀ s * (y s - x₀ s) =
      ∑ j, ∑ a, y (some ⟨j, a⟩) * (V₀ ⟨j, a⟩ - ∑ a', b₀ j a' * V₀ ⟨j, a'⟩) := by
  have hy := hV.sum_mul_add_sum_eq y
  have hxval := hx.sum_mul_eq_of_isCounterfactualValue hV
  rw [hy1, mul_one] at hy
  have hdiff : ∑ s, ℓ₀ s * (y s - x₀ s) =
      ∑ s : Σ j, A j, V₀ s * y (some s) - ∑ j, (∑ a', b₀ j a' * V₀ ⟨j, a'⟩) * y (parent j) := by
    simp_rw [mul_sub, sum_sub_distrib]; linarith
  rw [hdiff, Fintype.sum_sigma, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← hysum j, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ ↦ by ring

/-- **Laminar regret identity**: over `T` rounds, the sequence-form regret against any `y`
satisfying `y none = 1` and flow conservation equals the `y`-weighted sum of the local regrets.
Neither `y ≥ 0`, simplex weights, nor a rank is needed. -/
theorem sum_sub_eq_sum_mul_localRegret (hx : ∀ t < T, IsSequenceForm parent (b t) (x t))
    (hV : ∀ t < T, IsCounterfactualValue parent (ℓ t) (b t) (V t))
    (hy1 : y none = 1) (hysum : ∀ j, ∑ a, y (some ⟨j, a⟩) = y (parent j)) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) =
      ∑ j, ∑ a, y (some ⟨j, a⟩) * localRegret b V T j a := by
  have hstep : ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) =
      ∑ t ∈ range T, ∑ j, ∑ a,
        y (some ⟨j, a⟩) * (V t ⟨j, a⟩ - ∑ a', b t j a' * V t ⟨j, a'⟩) :=
    sum_congr rfl fun t ht ↦
      sum_sub_eq_sum_mul_instRegret (hx t (mem_range.mp ht)) (hV t (mem_range.mp ht)) hy1 hysum
  rw [hstep, sum_comm]
  exact sum_congr rfl fun j _ ↦ by
    rw [sum_comm]; exact sum_congr rfl fun a _ ↦ by rw [localRegret_def, mul_sum]

/-- For every `y ∈ sequenceFormPolytope parent`, the sequence-form regret against `y` is at most
`∑ j, y (parent j) * ⨆ a, localRegret b V T j a`. No rank is needed here. -/
theorem sum_sub_le_sum_mul_ciSup_localRegret (hx : ∀ t < T, IsSequenceForm parent (b t) (x t))
    (hV : ∀ t < T, IsCounterfactualValue parent (ℓ t) (b t) (V t))
    (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤
      ∑ j, y (parent j) * ⨆ a, localRegret b V T j a := by
  obtain ⟨hy1, hy0, hysum⟩ := mem_sequenceFormPolytope.mp hy
  rw [sum_sub_eq_sum_mul_localRegret hx hV hy1 hysum]
  refine sum_le_sum fun j _ ↦ ?_
  calc ∑ a, y (some ⟨j, a⟩) * localRegret b V T j a
      ≤ ∑ a, y (some ⟨j, a⟩) * ⨆ a', localRegret b V T j a' := sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (Finite.le_ciSup (localRegret b V T j) a) (hy0 _)
    _ = y (parent j) * ⨆ a', localRegret b V T j a' := by rw [← sum_mul, hysum j]

/-- If every local regret is nonpositive, sequence-form regret against every `y ∈ Q` is `≤ 0`. -/
theorem sum_sub_nonpos_of_localRegret_nonpos (hx : ∀ t < T, IsSequenceForm parent (b t) (x t))
    (hV : ∀ t < T, IsCounterfactualValue parent (ℓ t) (b t) (V t))
    (hR : ∀ j a, localRegret b V T j a ≤ 0) (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤ 0 := by
  obtain ⟨hy1, hy0, hysum⟩ := mem_sequenceFormPolytope.mp hy
  rw [sum_sub_eq_sum_mul_localRegret hx hV hy1 hysum]
  exact sum_nonpos fun j _ ↦ sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy0 _) (hR j a)

/-- **Laminar regret bound**: in a ranked decision process, the sequence-form regret against every
`y ∈ sequenceFormPolytope parent` is at most `∑ j, max (⨆ a, localRegret b V T j a) 0`. -/
theorem laminar_regret_le (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (hx : ∀ t < T, IsSequenceForm parent (b t) (x t))
    (hV : ∀ t < T, IsCounterfactualValue parent (ℓ t) (b t) (V t))
    (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤
      ∑ j, max (⨆ a, localRegret b V T j a) 0 := by
  have hyIcc := sequenceFormPolytope_subset_Icc hρ hy
  refine (sum_sub_le_sum_mul_ciSup_localRegret hx hV hy).trans (sum_le_sum fun j _ ↦ ?_)
  calc y (parent j) * ⨆ a, localRegret b V T j a
      ≤ y (parent j) * max (⨆ a, localRegret b V T j a) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hyIcc.left (parent j))
    _ ≤ 1 * max (⨆ a, localRegret b V T j a) 0 :=
        mul_le_mul_of_nonneg_right (hyIcc.right (parent j)) (le_max_right _ _)
    _ = max (⨆ a, localRegret b V T j a) 0 := one_mul _

/-- If every local regret at `j` is at most a nonnegative bound `R j`, then the sequence-form
regret against every `y ∈ sequenceFormPolytope parent` is at most `∑ j, R j`. -/
theorem laminar_regret_le_of_localRegret_le (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    {R : J → ℝ} (hx : ∀ t < T, IsSequenceForm parent (b t) (x t))
    (hV : ∀ t < T, IsCounterfactualValue parent (ℓ t) (b t) (V t))
    (hR0 : ∀ j, 0 ≤ R j) (hR : ∀ j a, localRegret b V T j a ≤ R j)
    (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤ ∑ j, R j := by
  refine (laminar_regret_le hρ hx hV hy).trans (sum_le_sum fun j _ ↦ max_le ?_ (hR0 j))
  by_cases hne : Nonempty (A j)
  · exact ciSup_le (hR j)
  · have : IsEmpty (A j) := not_nonempty_iff.mp hne; rw [Real.iSup_of_isEmpty]; exact hR0 j

end Laminar

/-! ### Subtrees and counterfactual value bounds -/

section Subtree

variable {parent : J → Option (Σ j, A j)} {ρ : J → ℕ}

/-- `InSubtree parent j j'` means `j'` lies in the subtree rooted at `j`. -/
def InSubtree (parent : J → Option (Σ j, A j)) (j j' : J) : Prop :=
  Relation.ReflTransGen (fun u v ↦ ∃ a, parent v = some ⟨u, a⟩) j j'

/-- Every decision point lies in its own subtree. -/
theorem InSubtree.refl (parent : J → Option (Σ j, A j)) (j : J) : InSubtree parent j j :=
  Relation.ReflTransGen.refl

/-- Any decision point in the subtree of `j` has rank at least `ρ j`. -/
theorem InSubtree.rank_le (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) {j j' : J}
    (h : InSubtree parent j j') : ρ j ≤ ρ j' := by
  induction h with
  | refl => exact le_rfl
  | @tail u v _ huv ih => obtain ⟨a, ha⟩ := huv; exact ih.trans (hρ v u a ha).le

private theorem InSubtree.ne_of_parent_eq (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    {j j₁ : J} {a : A j} (hj₁ : parent j₁ = some ⟨j, a⟩) : ¬ InSubtree parent j₁ j := fun h ↦
  (hρ j₁ j a hj₁).not_ge (h.rank_le hρ)

private theorem InSubtree.eq_of_parent_eq (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    {j j₁ j₂ j' : J} (hj₁ : ∃ a, parent j₁ = some ⟨j, a⟩) (hj₂ : ∃ a, parent j₂ = some ⟨j, a⟩)
    (h₁ : InSubtree parent j₁ j') (h₂ : InSubtree parent j₂ j') : j₁ = j₂ := by
  have hbase {p q u : J} {a : A u} (hp : ∃ c, parent p = some ⟨j, c⟩)
      (hq : ∃ c, parent q = some ⟨j, c⟩) (hqu : InSubtree parent q u)
      (hpu : parent p = some ⟨u, a⟩) : False := by
    obtain ⟨_, hpa⟩ := hp; obtain ⟨_, hqb⟩ := hq
    exact InSubtree.ne_of_parent_eq hρ hqb
      ((Sigma.mk.inj_iff.mp (Option.some.inj (hpu.symm.trans hpa))).left ▸ hqu)
  induction j' using (InvImage.wf ρ wellFounded_lt).induction with
  | _ j' ih =>
    rcases Relation.ReflTransGen.cases_tail h₁ with rfl | ⟨u₁, hu₁, ⟨a₁, ha₁⟩⟩
    · rcases Relation.ReflTransGen.cases_tail h₂ with rfl | ⟨_, hu₂, ⟨_, ha₂⟩⟩
      · rfl
      · exact False.elim (hbase hj₁ hj₂ hu₂ ha₂)
    · rcases Relation.ReflTransGen.cases_tail h₂ with rfl | ⟨u₂, hu₂, ⟨_, ha₂⟩⟩
      · exact False.elim (hbase hj₂ hj₁ hu₁ ha₁)
      · exact ih u₁ (hρ j' u₁ a₁ ha₁) hu₁
          ((Sigma.mk.inj_iff.mp (Option.some.inj (ha₁.symm.trans ha₂))).left ▸ hu₂)

variable [Fintype J]

/-- The finset of decision points in the subtree rooted at `j`. -/
noncomputable def subtreePoints (parent : J → Option (Σ j, A j)) (j : J) : Finset J := by
  classical exact univ.filter (InSubtree parent j)

/-- Membership in `subtreePoints parent j`. -/
@[simp] theorem mem_subtreePoints {j j' : J} :
    j' ∈ subtreePoints parent j ↔ InSubtree parent j j' := by classical simp [subtreePoints]

/-- The finset of sequences `⟨j', a⟩` whose decision point `j'` lies in the subtree of `j`. -/
noncomputable def subtreeSeqs [∀ j, Fintype (A j)] (parent : J → Option (Σ j, A j)) (j : J) :
    Finset (Σ j', A j') := by classical exact univ.filter fun s ↦ InSubtree parent j s.fst

/-- Membership in `subtreeSeqs parent j`. -/
@[simp] theorem mem_subtreeSeqs [∀ j, Fintype (A j)] {j : J} {s : Σ j', A j'} :
    s ∈ subtreeSeqs parent j ↔ InSubtree parent j s.fst := by classical simp [subtreeSeqs]

/-- The number of sequences in the subtree of `j` is `∑ j' ∈ subtreePoints parent j, |A j'|`. -/
theorem card_subtreeSeqs_eq [∀ j, Fintype (A j)] (parent : J → Option (Σ j, A j)) (j : J) :
    (subtreeSeqs parent j).card = ∑ j' ∈ subtreePoints parent j, Fintype.card (A j') := by
  classical
  have h : subtreeSeqs parent j =
      (subtreePoints parent j).sigma fun j' ↦ (univ : Finset (A j')) := by ext ⟨j', a⟩; simp
  rw [h, card_sigma]; simp

/-- With nonempty action sets, every subtree has at least as many sequences as decision points. -/
theorem card_subtreePoints_le_card_subtreeSeqs [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (parent : J → Option (Σ j, A j)) (j : J) :
    (subtreePoints parent j).card ≤ (subtreeSeqs parent j).card := by
  rw [card_subtreeSeqs_eq]
  calc (subtreePoints parent j).card = ∑ _j' ∈ subtreePoints parent j, 1 := by simp
    _ ≤ ∑ j' ∈ subtreePoints parent j, Fintype.card (A j') :=
        sum_le_sum fun j' _ ↦ Fintype.card_pos

private theorem subtreePoints_eq_insert_biUnion [DecidableEq J] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (parent : J → Option (Σ j, A j)) (j : J) :
    subtreePoints parent j =
      insert j ((univ.filter fun j₁ ↦ ∃ a : A j, parent j₁ = some ⟨j, a⟩).biUnion
        (subtreePoints parent)) := by
  ext j'
  simp only [mem_subtreePoints, mem_insert, mem_biUnion, mem_filter, mem_univ, true_and]
  exact ⟨fun h ↦ (Relation.ReflTransGen.cases_head h).imp Eq.symm id,
    fun h ↦ h.elim (fun h ↦ h ▸ InSubtree.refl parent j) fun ⟨_, hj₁, hj₁'⟩ ↦
      Relation.ReflTransGen.head hj₁ hj₁'⟩

private theorem sum_children_card_subtreePoints [DecidableEq J] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (parent : J → Option (Σ j, A j)) (j : J) :
    ∑ j₁ ∈ univ.filter (fun j₁ ↦ ∃ a : A j, parent j₁ = some ⟨j, a⟩),
        (subtreePoints parent j₁).card =
      ∑ a : A j, ∑ j' with parent j' = some ⟨j, a⟩, (subtreePoints parent j').card := by
  rw [← sum_biUnion]
  · refine sum_congr (by ext j₁; simp) fun _ _ ↦ rfl
  · intro a₁ _ a₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro j₁ h₁ h₂
    rw [mem_filter] at h₁ h₂
    exact hne (eq_of_heq (Sigma.mk.inj_iff.mp <|
      Option.some.inj (h₁.right.symm.trans h₂.right)).right)

/-- Leaves-up recurrence for the number of decision points in the subtree rooted at `j`. -/
theorem card_subtreePoints_eq [DecidableEq J] [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) (j : J) :
    (subtreePoints parent j).card =
      1 + ∑ a : A j, ∑ j' with parent j' = some ⟨j, a⟩, (subtreePoints parent j').card := by
  let children : Finset J := univ.filter fun j₁ ↦ ∃ a : A j, parent j₁ = some ⟨j, a⟩
  have hjnot : j ∉ children.biUnion (subtreePoints parent) := by
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_subtreePoints, not_exists, not_and,
      children]
    exact fun _ ⟨_, ha⟩ h ↦ InSubtree.ne_of_parent_eq hρ ha h
  have hdisj : (children : Set J).PairwiseDisjoint (subtreePoints parent) := by
    intro j₁ hj₁ j₂ hj₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro j' hj'₁ hj'₂
    rw [mem_coe, mem_filter] at hj₁ hj₂; rw [mem_subtreePoints] at hj'₁ hj'₂
    exact hne (InSubtree.eq_of_parent_eq hρ hj₁.right hj₂.right hj'₁ hj'₂)
  rw [subtreePoints_eq_insert_biUnion parent j, card_insert_of_notMem hjnot, card_biUnion hdisj,
    sum_children_card_subtreePoints, add_comm]

private theorem abs_sum_mul_le_of_weights {ι : Type*} [Fintype ι] {w v : ι → ℝ} {B : ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a ≤ 1) (hB : 0 ≤ B) (hv : ∀ a, |v a| ≤ B) :
    |∑ a, w a * v a| ≤ B :=
  calc |∑ a, w a * v a|
      ≤ ∑ a, |w a * v a| := abs_sum_le_sum_abs _ _
    _ = ∑ a, w a * |v a| := sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg (hw0 a)]
    _ ≤ ∑ a, w a * B := sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hv a) (hw0 a)
    _ ≤ 1 * B := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hw1 hB
    _ = B := one_mul B

variable [DecidableEq J] [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
  {ℓ : Option (Σ j, A j) → ℝ} {b : ∀ j, A j → ℝ} {V : (Σ j, A j) → ℝ} {L : ℝ}

/-- If `|ℓ (some s)| ≤ L` for all nonempty sequences `s` and every decision point uses nonnegative
weights summing to at most `1`, then `|V ⟨j, a⟩| ≤ L * (subtreePoints parent j).card`. -/
theorem IsCounterfactualValue.abs_le_mul_card_subtreePoints
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (hV : IsCounterfactualValue parent ℓ b V)
    (hb0 : ∀ j a, 0 ≤ b j a) (hb1 : ∀ j, ∑ a, b j a ≤ 1)
    (hℓ : ∀ s : Σ j, A j, |ℓ (some s)| ≤ L) (j : J) (a : A j) :
    |V ⟨j, a⟩| ≤ L * (subtreePoints parent j).card := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hℓ ⟨j, a⟩)
  have hmain (k : J) : ∀ c : A k, |V ⟨k, c⟩| ≤ L * (subtreePoints parent k).card := by
    induction k using decisionPoint_induction_rev hρ with
    | step k ih =>
      intro c
      have hsum : ∑ j' with parent j' = some ⟨k, c⟩, (subtreePoints parent j').card ≤
          ∑ c' : A k, ∑ j' with parent j' = some ⟨k, c'⟩, (subtreePoints parent j').card :=
        single_le_sum (f := fun c' ↦ ∑ j' with parent j' = some ⟨k, c'⟩,
          (subtreePoints parent j').card) (fun _ _ ↦ Nat.zero_le _) (mem_univ c)
      calc |V ⟨k, c⟩|
          ≤ |ℓ (some ⟨k, c⟩)| +
            |∑ j' with parent j' = some ⟨k, c⟩, ∑ a', b j' a' * V ⟨j', a'⟩| := by
              rw [hV ⟨k, c⟩]; exact abs_add_le _ _
        _ ≤ L + ∑ j' with parent j' = some ⟨k, c⟩, |∑ a', b j' a' * V ⟨j', a'⟩| :=
            add_le_add (hℓ ⟨k, c⟩) (abs_sum_le_sum_abs _ _)
        _ ≤ L + ∑ j' with parent j' = some ⟨k, c⟩, L * (subtreePoints parent j').card :=
            add_le_add le_rfl (sum_le_sum fun j' hj' ↦ abs_sum_mul_le_of_weights (hb0 j')
              (hb1 j') (by positivity) (ih j' c (mem_filter.mp hj').right))
        _ = L * (1 + ∑ j' with parent j' = some ⟨k, c⟩, (subtreePoints parent j').card : ℕ) := by
            push_cast; rw [mul_add, mul_one, mul_sum]
        _ ≤ L * (subtreePoints parent k).card := by
            rw [card_subtreePoints_eq hρ k]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_left hsum 1) hL
  exact hmain j a

/-- Under the hypotheses of `abs_le_mul_card_subtreePoints` and nonempty action sets,
`|V ⟨j, a⟩| ≤ L * (subtreeSeqs parent j).card`. -/
theorem IsCounterfactualValue.abs_le_mul_card_subtreeSeqs [∀ j, Nonempty (A j)]
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (hV : IsCounterfactualValue parent ℓ b V)
    (hb0 : ∀ j a, 0 ≤ b j a) (hb1 : ∀ j, ∑ a, b j a ≤ 1)
    (hℓ : ∀ s : Σ j, A j, |ℓ (some s)| ≤ L) (j : J) (a : A j) :
    |V ⟨j, a⟩| ≤ L * (subtreeSeqs parent j).card :=
  (hV.abs_le_mul_card_subtreePoints hρ hb0 hb1 hℓ j a).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast card_subtreePoints_le_card_subtreeSeqs parent j)
      ((abs_nonneg _).trans (hℓ ⟨j, a⟩)))

end Subtree

/-! ### Counterfactual regret minimization (CFR and CFR+) -/

section CFR

private theorem const_range_bound_eq [∀ j, Fintype (A j)] {V : ℕ → (Σ j, A j) → ℝ} {w : J → ℝ}
    {c : ℕ → J → ℝ} {T : ℕ}
    (hw : ∀ t < T, ∀ j a, c t j ≤ V t ⟨j, a⟩ ∧ V t ⟨j, a⟩ ≤ c t j + w j) (j : J) :
    √((Fintype.card (A j) : ℝ) * ∑ _t ∈ range T, w j ^ 2) =
      w j * √((Fintype.card (A j) : ℝ) * T) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  by_cases hne : Nonempty (A j)
  · obtain ⟨a⟩ := hne; have h0 := hw 0 (Nat.pos_of_ne_zero hT) j a
    exact sqrt_mul_sum_range_const_sq (by linarith [h0.left, h0.right]) _ _
  · simp [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]

private theorem sum_subtreePoints_sqrt_le_subtreeSeqs [Fintype J] [∀ j, Fintype (A j)]
    [∀ j, Nonempty (A j)] {parent : J → Option (Σ j, A j)} {ℓ : ℕ → Option (Σ j, A j) → ℝ}
    {L : ℝ} {T : ℕ} (hℓ : ∀ t < T, ∀ s : Σ j, A j, |ℓ t (some s)| ≤ L) :
    ∑ j, (2 * L * (subtreePoints parent j).card) * √((Fintype.card (A j) : ℝ) * T) ≤
      ∑ j, (2 * L * (subtreeSeqs parent j).card) * √((Fintype.card (A j) : ℝ) * T) :=
  sum_le_sum fun j _ ↦ by
    rcases eq_or_ne T 0 with rfl | hT
    · simp
    obtain ⟨a⟩ := ‹∀ k, Nonempty (A k)› j
    have hL : 0 ≤ L := (abs_nonneg _).trans (hℓ 0 (Nat.pos_of_ne_zero hT) ⟨j, a⟩)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_subtreePoints_le_card_subtreeSeqs parent j) (by positivity))
      (Real.sqrt_nonneg _)

variable [Fintype J] [DecidableEq J] [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

/-- **Counterfactual regret minimization (CFR)**: `x t` is the sequence form of `b t`, `V t` are
the counterfactual values for `ℓ t` and `b t`, and each `j` plays the regret-matching strategy of
its cumulative local regrets. -/
structure IsCFR (parent : J → Option (Σ j, A j)) (ℓ : ℕ → Option (Σ j, A j) → ℝ)
    (b : ℕ → ∀ j, A j → ℝ) (x : ℕ → Option (Σ j, A j) → ℝ) (V : ℕ → (Σ j, A j) → ℝ) : Prop where
  /-- Sequence form at each round. -/
  isSequenceForm (t : ℕ) : IsSequenceForm parent (b t) (x t)
  /-- Counterfactual values at each round. -/
  isCounterfactualValue (t : ℕ) : IsCounterfactualValue parent (ℓ t) (b t) (V t)
  /-- Regret-matching update at each decision point. -/
  strategy_eq (t : ℕ) (j : J) : b t j = regretMatchingStrategy (localRegret b V t j)

/-- **CFR+**: `x t` is the sequence form of `b t`, `V t` are the counterfactual values for `ℓ t`
and `b t`, and each `j` plays the regret-matching+ strategy on its counterfactual values. -/
structure IsCFRPlus (parent : J → Option (Σ j, A j)) (ℓ : ℕ → Option (Σ j, A j) → ℝ)
    (b : ℕ → ∀ j, A j → ℝ) (x : ℕ → Option (Σ j, A j) → ℝ) (V : ℕ → (Σ j, A j) → ℝ) : Prop where
  /-- Sequence form at each round. -/
  isSequenceForm (t : ℕ) : IsSequenceForm parent (b t) (x t)
  /-- Counterfactual values at each round. -/
  isCounterfactualValue (t : ℕ) : IsCounterfactualValue parent (ℓ t) (b t) (V t)
  /-- Regret-matching+ update at each decision point. -/
  strategy_eq (t : ℕ) (j : J) :
    b t j = regretMatchingStrategy (regretMatchingPlusState (fun s a ↦ V s ⟨j, a⟩) t)

variable {parent : J → Option (Σ j, A j)} {ρ : J → ℕ}
  {ℓ : ℕ → Option (Σ j, A j) → ℝ} {b b₁ b₂ : ℕ → ∀ j, A j → ℝ}
  {x x₁ x₂ : ℕ → Option (Σ j, A j) → ℝ} {V V₁ V₂ : ℕ → (Σ j, A j) → ℝ}
  {y : Option (Σ j, A j) → ℝ} {T : ℕ}

/-- In CFR, cumulative local regret at `j` equals `regretMatchingRegret` on `V · ⟨j, ·⟩`. -/
theorem IsCFR.localRegret_eq_regretMatchingRegret (hcfr : IsCFR parent ℓ b x V) (t : ℕ) (j : J) :
    localRegret b V t j = regretMatchingRegret (fun s a ↦ V s ⟨j, a⟩) t :=
  Nat.rec (funext fun _ ↦ by simp) (fun t ih ↦ funext fun a ↦ by
    rw [localRegret_succ, regretMatchingRegret_succ, ih, hcfr.strategy_eq t j, ih]; rfl) t

/-- In CFR, decision point `j` runs `regretMatching` on its counterfactual values. -/
theorem IsCFR.strategy_eq_play (hcfr : IsCFR parent ℓ b x V) (t : ℕ) (j : J) :
    b t j = regretMatching.play (fun s a ↦ V s ⟨j, a⟩) t := by
  rw [regretMatching_play, hcfr.strategy_eq, hcfr.localRegret_eq_regretMatchingRegret]

/-- In round `0`, CFR plays the uniform strategy at every decision point. -/
theorem IsCFR.strategy_zero (hcfr : IsCFR parent ℓ b x V) (j : J) :
    b 0 j = fun _ ↦ (Fintype.card (A j) : ℝ)⁻¹ :=
  hcfr.strategy_eq 0 j ▸ regretMatchingStrategy_of_forall_nonpos fun _ ↦ by simp

/-- In CFR+, decision point `j` runs `regretMatchingPlus` on its counterfactual values. -/
theorem IsCFRPlus.strategy_eq_play (hcfr : IsCFRPlus parent ℓ b x V) (t : ℕ) (j : J) :
    b t j = regretMatchingPlus.play (fun s a ↦ V s ⟨j, a⟩) t :=
  (hcfr.strategy_eq t j).trans (regretMatchingPlus_play _ t).symm

/-- In round `0`, CFR+ plays the uniform strategy at every decision point. -/
theorem IsCFRPlus.strategy_zero (hcfr : IsCFRPlus parent ℓ b x V) (j : J) :
    b 0 j = fun _ ↦ (Fintype.card (A j) : ℝ)⁻¹ := by
  rw [hcfr.strategy_eq 0 j, regretMatchingPlusState_zero]
  exact regretMatchingStrategy_of_forall_nonpos fun _ ↦ by simp

/-- At every round of CFR, each decision point with nonempty actions plays a mixed strategy. -/
theorem IsCFR.mem_simplex (hcfr : IsCFR parent ℓ b x V) (t : ℕ) (j : J) [Nonempty (A j)] :
    b t j ∈ simplex (A j) := hcfr.strategy_eq t j ▸ regretMatchingStrategy_mem_simplex _

/-- At every round of CFR, the sequence form `x t` lies in `sequenceFormPolytope parent`. -/
theorem IsCFR.mem_sequenceFormPolytope [∀ j, Nonempty (A j)]
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) (hcfr : IsCFR parent ℓ b x V) (t : ℕ) :
    x t ∈ sequenceFormPolytope parent :=
  (hcfr.isSequenceForm t).mem_sequenceFormPolytope hρ fun j ↦
    simplex_def (A j) ▸ hcfr.mem_simplex t j

/-- At every round of CFR+, each decision point with nonempty actions plays a mixed strategy. -/
theorem IsCFRPlus.mem_simplex (hcfr : IsCFRPlus parent ℓ b x V) (t : ℕ) (j : J) [Nonempty (A j)] :
    b t j ∈ simplex (A j) := hcfr.strategy_eq t j ▸ regretMatchingStrategy_mem_simplex _

/-- At every round of CFR+, the sequence form `x t` lies in `sequenceFormPolytope parent`. -/
theorem IsCFRPlus.mem_sequenceFormPolytope [∀ j, Nonempty (A j)]
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) (hcfr : IsCFRPlus parent ℓ b x V)
    (t : ℕ) : x t ∈ sequenceFormPolytope parent :=
  (hcfr.isSequenceForm t).mem_sequenceFormPolytope hρ fun j ↦
    simplex_def (A j) ▸ hcfr.mem_simplex t j

private theorem regretMatchingStrategy_nonneg {ι : Type*} [Fintype ι] (R : ι → ℝ) (a : ι) :
    0 ≤ regretMatchingStrategy R a :=
  have : Nonempty ι := ⟨a⟩
  (mem_simplex_iff.mp (regretMatchingStrategy_mem_simplex R)).left a

private theorem sum_regretMatchingStrategy_le_one {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    ∑ a, regretMatchingStrategy R a ≤ 1 := by
  by_cases h : Nonempty ι
  · exact (mem_simplex_iff.mp (regretMatchingStrategy_mem_simplex R)).right.le
  · rw [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), sum_empty]; exact zero_le_one

/-! #### Existence and uniqueness of CFR and CFR+ trajectories -/

private noncomputable def treePlayValues (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (alg : ∀ j, OnlineAlgorithm (A j)) (ℓ : ℕ → Option (Σ j, A j) → ℝ) (t : ℕ) :
    (Σ j, A j) → ℝ :=
  counterfactualValue parent ρ hρ (ℓ t) fun j ↦
    alg j t fun s a ↦ treePlayValues hρ alg ℓ s ⟨j, a⟩
termination_by t
decreasing_by exact s.isLt

/-- Any family of online algorithms at the decision points of a ranked decision process generates
a sequence-form trajectory `(b, x, V)` on the counterfactual values. -/
theorem exists_online_treePlay (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (alg : ∀ j, OnlineAlgorithm (A j)) (ℓ : ℕ → Option (Σ j, A j) → ℝ) :
    ∃ (b : ℕ → ∀ j, A j → ℝ) (x : ℕ → Option (Σ j, A j) → ℝ) (V : ℕ → (Σ j, A j) → ℝ),
      (∀ t, IsSequenceForm parent (b t) (x t)) ∧
      (∀ t, IsCounterfactualValue parent (ℓ t) (b t) (V t)) ∧
      ∀ t j, b t j = (alg j).play (fun s a ↦ V s ⟨j, a⟩) t := by
  let V := treePlayValues hρ alg ℓ
  let b (t : ℕ) (j : J) : A j → ℝ := (alg j).play (fun s a ↦ V s ⟨j, a⟩) t
  choose x hx using fun t ↦ exists_isSequenceForm hρ (b t)
  refine ⟨b, x, V, hx, fun t ↦ ?_, fun _ _ ↦ rfl⟩
  have hVt : V t = counterfactualValue parent ρ hρ (ℓ t) (b t) := by
    simp only [V, b, OnlineAlgorithm.play_def]; rw [treePlayValues]
  rw [hVt]; exact isCounterfactualValue_counterfactualValue hρ (ℓ t) (b t)

private theorem online_treePlay_unique (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    {alg : ∀ j, OnlineAlgorithm (A j)}
    (hx₁ : ∀ t, IsSequenceForm parent (b₁ t) (x₁ t))
    (hV₁ : ∀ t, IsCounterfactualValue parent (ℓ t) (b₁ t) (V₁ t))
    (hb₁ : ∀ t j, b₁ t j = (alg j).play (fun s a ↦ V₁ s ⟨j, a⟩) t)
    (hx₂ : ∀ t, IsSequenceForm parent (b₂ t) (x₂ t))
    (hV₂ : ∀ t, IsCounterfactualValue parent (ℓ t) (b₂ t) (V₂ t))
    (hb₂ : ∀ t j, b₂ t j = (alg j).play (fun s a ↦ V₂ s ⟨j, a⟩) t) :
    b₁ = b₂ ∧ x₁ = x₂ ∧ V₁ = V₂ := by
  have hall (t : ℕ) : b₁ t = b₂ t ∧ x₁ t = x₂ t ∧ V₁ t = V₂ t :=
    Nat.strong_induction_on t fun t ih ↦ by
      have hb : b₁ t = b₂ t := funext fun j ↦ by
        rw [hb₁ t j, hb₂ t j]
        exact (alg j).play_congr fun s hs ↦ funext fun a ↦ congrFun (ih s hs).right.right ⟨j, a⟩
      exact ⟨hb, (hx₁ t).unique hρ (hb ▸ hx₂ t), (hV₁ t).unique hρ (hb ▸ hV₂ t)⟩
  exact ⟨funext fun t ↦ (hall t).left, funext fun t ↦ (hall t).right.left,
    funext fun t ↦ (hall t).right.right⟩

/-- Every ranked decision process and utility sequence admits a CFR trajectory. -/
theorem exists_isCFR (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (ℓ : ℕ → Option (Σ j, A j) → ℝ) : ∃ b x V, IsCFR parent ℓ b x V := by
  obtain ⟨b, x, V, hx, hV, hb⟩ := exists_online_treePlay hρ (fun _ ↦ regretMatching) ℓ
  have hR (t : ℕ) (j : J) : localRegret b V t j = regretMatchingRegret (fun s a ↦ V s ⟨j, a⟩) t :=
    Nat.rec (funext fun _ ↦ by simp) (fun t ih ↦ funext fun a ↦ by
      rw [localRegret_succ, regretMatchingRegret_succ, ih, hb t j, regretMatching_play]; rfl) t
  exact ⟨b, x, V, hx, hV, fun t j ↦ by rw [hb t j, regretMatching_play, hR t j]⟩

/-- In a ranked decision process, the CFR trajectory for a utility sequence is unique. -/
theorem IsCFR.unique (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (h₁ : IsCFR parent ℓ b₁ x₁ V₁) (h₂ : IsCFR parent ℓ b₂ x₂ V₂) :
    b₁ = b₂ ∧ x₁ = x₂ ∧ V₁ = V₂ :=
  online_treePlay_unique hρ h₁.isSequenceForm h₁.isCounterfactualValue h₁.strategy_eq_play
    h₂.isSequenceForm h₂.isCounterfactualValue h₂.strategy_eq_play

/-- Every ranked decision process and utility sequence admits a CFR+ trajectory. -/
theorem exists_isCFRPlus (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (ℓ : ℕ → Option (Σ j, A j) → ℝ) : ∃ b x V, IsCFRPlus parent ℓ b x V := by
  obtain ⟨b, x, V, hx, hV, hb⟩ := exists_online_treePlay hρ (fun _ ↦ regretMatchingPlus) ℓ
  exact ⟨b, x, V, hx, hV, fun t j ↦ by rw [hb t j, regretMatchingPlus_play]⟩

/-- In a ranked decision process, the CFR+ trajectory for a utility sequence is unique. -/
theorem IsCFRPlus.unique (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (h₁ : IsCFRPlus parent ℓ b₁ x₁ V₁) (h₂ : IsCFRPlus parent ℓ b₂ x₂ V₂) :
    b₁ = b₂ ∧ x₁ = x₂ ∧ V₁ = V₂ :=
  online_treePlay_unique hρ h₁.isSequenceForm h₁.isCounterfactualValue h₁.strategy_eq_play
    h₂.isSequenceForm h₂.isCounterfactualValue h₂.strategy_eq_play

/-! #### Regret bounds for CFR and CFR+ -/

private theorem interval_of_abs_le (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) {L : ℝ}
    (hV : ∀ t, IsCounterfactualValue parent (ℓ t) (b t) (V t))
    (hb : ∀ t j, ∃ R, b t j = regretMatchingStrategy R)
    (hℓ : ∀ t < T, ∀ s : Σ j, A j, |ℓ t (some s)| ≤ L) :
    ∀ t < T, ∀ j a, -(L * (subtreePoints parent j).card) ≤ V t ⟨j, a⟩ ∧
      V t ⟨j, a⟩ ≤ -(L * (subtreePoints parent j).card) +
        2 * L * (subtreePoints parent j).card := fun t ht j a ↦ by
  have hb0 (k : J) (c : A k) : 0 ≤ b t k c :=
    let ⟨R, hR⟩ := hb t k; hR ▸ regretMatchingStrategy_nonneg R c
  have hb1 (k : J) : ∑ c, b t k c ≤ 1 :=
    let ⟨R, hR⟩ := hb t k; hR ▸ sum_regretMatchingStrategy_le_one R
  have hmem := abs_le.mp ((hV t).abs_le_mul_card_subtreePoints hρ hb0 hb1 (hℓ t ht) j a)
  exact ⟨hmem.left, by linarith [hmem.right]⟩

/-- **CFR regret bound with time-varying local ranges**. -/
theorem cfr_regret_le_of_ranges (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (hcfr : IsCFR parent ℓ b x V) {w : ℕ → J → ℝ}
    (hw : ∀ t < T, ∀ j a a', V t ⟨j, a⟩ - V t ⟨j, a'⟩ ≤ w t j)
    (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤
      ∑ j, √((Fintype.card (A j) : ℝ) * ∑ t ∈ range T, w t j ^ 2) :=
  laminar_regret_le_of_localRegret_le hρ (fun t _ ↦ hcfr.isSequenceForm t)
    (fun t _ ↦ hcfr.isCounterfactualValue t) (fun _ ↦ Real.sqrt_nonneg _) (fun j a ↦ by
      have hb : (fun t ↦ b t j) =
          fun t ↦ regretMatchingStrategy (regretMatchingRegret (fun s a' ↦ V s ⟨j, a'⟩) t) :=
        funext fun t ↦ by rw [hcfr.strategy_eq_play t j, regretMatching_play]
      rw [localRegret_eq_regret, hb]
      exact regret_regretMatchingStrategy_regretMatchingRegret_le_of_ranges
        (fun s a' ↦ V s ⟨j, a'⟩) (fun t ↦ w t j) (fun t ht a' b' ↦ hw t ht j a' b') a) hy

/-- **CFR regret bound**: if `V t ⟨j, a⟩ ∈ [c t j, c t j + w j]` for `t < T`, regret against every
`y ∈ sequenceFormPolytope parent` is at most `∑ j, w j * √(|A j| * T)`. -/
theorem cfr_regret_le (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (hcfr : IsCFR parent ℓ b x V) {w : J → ℝ} {c : ℕ → J → ℝ}
    (hw : ∀ t < T, ∀ j a, c t j ≤ V t ⟨j, a⟩ ∧ V t ⟨j, a⟩ ≤ c t j + w j)
    (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤ ∑ j, w j * √((Fintype.card (A j) : ℝ) * T) :=
  (cfr_regret_le_of_ranges hρ hcfr (w := fun _ j ↦ w j) (fun t ht j a a' ↦ by
    linarith [(hw t ht j a).right, (hw t ht j a').left]) hy).trans_eq
    (sum_congr rfl fun j _ ↦ const_range_bound_eq hw j)

/-- **Global utility-range bound for CFR** using decision-point subtree counts. -/
theorem cfr_regret_le_of_abs_le (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (hcfr : IsCFR parent ℓ b x V) {L : ℝ}
    (hℓ : ∀ t < T, ∀ s : Σ j, A j, |ℓ t (some s)| ≤ L) (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤
      ∑ j, (2 * L * (subtreePoints parent j).card) * √((Fintype.card (A j) : ℝ) * T) :=
  cfr_regret_le hρ hcfr
    (interval_of_abs_le hρ hcfr.isCounterfactualValue (fun t j ↦ ⟨_, hcfr.strategy_eq t j⟩) hℓ) hy

/-- **Global utility-range bound for CFR** using subtree sequence counts. -/
theorem cfr_regret_le_of_abs_le_subtreeSeqs [∀ j, Nonempty (A j)]
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) (hcfr : IsCFR parent ℓ b x V) {L : ℝ}
    (hℓ : ∀ t < T, ∀ s : Σ j, A j, |ℓ t (some s)| ≤ L) (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤
      ∑ j, (2 * L * (subtreeSeqs parent j).card) * √((Fintype.card (A j) : ℝ) * T) :=
  (cfr_regret_le_of_abs_le hρ hcfr hℓ hy).trans (sum_subtreePoints_sqrt_le_subtreeSeqs hℓ)

/-- **CFR+ regret bound with time-varying local ranges**. -/
theorem cfrPlus_regret_le_of_ranges (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (hcfr : IsCFRPlus parent ℓ b x V) {w : ℕ → J → ℝ}
    (hw : ∀ t < T, ∀ j a a', V t ⟨j, a⟩ - V t ⟨j, a'⟩ ≤ w t j)
    (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤
      ∑ j, √((Fintype.card (A j) : ℝ) * ∑ t ∈ range T, w t j ^ 2) :=
  laminar_regret_le_of_localRegret_le hρ (fun t _ ↦ hcfr.isSequenceForm t)
    (fun t _ ↦ hcfr.isCounterfactualValue t) (fun _ ↦ Real.sqrt_nonneg _) (fun j a ↦ by
      have hb : (fun t ↦ b t j) =
          fun t ↦ regretMatchingStrategy (regretMatchingPlusState (fun s a' ↦ V s ⟨j, a'⟩) t) :=
        funext fun t ↦ hcfr.strategy_eq t j
      rw [localRegret_eq_regret, hb]
      exact regret_regretMatchingStrategy_regretMatchingPlusState_le_of_ranges
        (fun s a' ↦ V s ⟨j, a'⟩) (fun t ↦ w t j) (fun t ht a' b' ↦ hw t ht j a' b') a) hy

/-- **CFR+ regret bound**: if `V t ⟨j, a⟩ ∈ [c t j, c t j + w j]` for `t < T`, regret against
every `y ∈ sequenceFormPolytope parent` is at most `∑ j, w j * √(|A j| * T)`. -/
theorem cfrPlus_regret_le (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (hcfr : IsCFRPlus parent ℓ b x V) {w : J → ℝ} {c : ℕ → J → ℝ}
    (hw : ∀ t < T, ∀ j a, c t j ≤ V t ⟨j, a⟩ ∧ V t ⟨j, a⟩ ≤ c t j + w j)
    (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤ ∑ j, w j * √((Fintype.card (A j) : ℝ) * T) :=
  (cfrPlus_regret_le_of_ranges hρ hcfr (w := fun _ j ↦ w j) (fun t ht j a a' ↦ by
    linarith [(hw t ht j a).right, (hw t ht j a').left]) hy).trans_eq
    (sum_congr rfl fun j _ ↦ const_range_bound_eq hw j)

/-- **Global utility-range bound for CFR+** using decision-point subtree counts. -/
theorem cfrPlus_regret_le_of_abs_le (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j)
    (hcfr : IsCFRPlus parent ℓ b x V) {L : ℝ}
    (hℓ : ∀ t < T, ∀ s : Σ j, A j, |ℓ t (some s)| ≤ L) (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤
      ∑ j, (2 * L * (subtreePoints parent j).card) * √((Fintype.card (A j) : ℝ) * T) :=
  cfrPlus_regret_le hρ hcfr
    (interval_of_abs_le hρ hcfr.isCounterfactualValue (fun t j ↦ ⟨_, hcfr.strategy_eq t j⟩) hℓ) hy

/-- **Global utility-range bound for CFR+** using subtree sequence counts. -/
theorem cfrPlus_regret_le_of_abs_le_subtreeSeqs [∀ j, Nonempty (A j)]
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) (hcfr : IsCFRPlus parent ℓ b x V) {L : ℝ}
    (hℓ : ∀ t < T, ∀ s : Σ j, A j, |ℓ t (some s)| ≤ L) (hy : y ∈ sequenceFormPolytope parent) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) ≤
      ∑ j, (2 * L * (subtreeSeqs parent j).card) * √((Fintype.card (A j) : ℝ) * T) :=
  (cfrPlus_regret_le_of_abs_le hρ hcfr hℓ hy).trans (sum_subtreePoints_sqrt_le_subtreeSeqs hℓ)

end CFR

/-! ### Special cases and sharpness checks -/

section Checks

/-- Single decision point: counterfactual values equal the utilities on its sequences. -/
theorem isCounterfactualValue_unit_iff {α : Type*} [Fintype α] [DecidableEq α]
    (ℓ : Option (Σ _ : Unit, α) → ℝ) (b : ∀ _ : Unit, α → ℝ) (V : (Σ _ : Unit, α) → ℝ) :
    IsCounterfactualValue (fun _ : Unit ↦ (none : Option (Σ _ : Unit, α))) ℓ b V ↔
      ∀ a, V ⟨(), a⟩ = ℓ (some ⟨(), a⟩) := by
  simp only [IsCounterfactualValue, reduceCtorEq, filter_false, sum_empty, add_zero]
  exact ⟨fun h a ↦ h ⟨(), a⟩, fun h ⟨(), a⟩ ↦ h a⟩

/-- Single decision point: CFR reduces to plain regret matching on the sequence utilities. -/
theorem IsCFR.strategy_unit_eq_play {α : Type*} [Fintype α] [DecidableEq α]
    {ℓ : ℕ → Option (Σ _ : Unit, α) → ℝ} {b : ℕ → ∀ _ : Unit, α → ℝ}
    {x : ℕ → Option (Σ _ : Unit, α) → ℝ} {V : ℕ → (Σ _ : Unit, α) → ℝ}
    (hcfr : IsCFR (fun _ : Unit ↦ (none : Option (Σ _ : Unit, α))) ℓ b x V) (t : ℕ) :
    b t () = regretMatching.play (fun s a ↦ ℓ s (some ⟨(), a⟩)) t := by
  rw [hcfr.strategy_eq_play t ()]; congr 1; funext s a
  exact (isCounterfactualValue_unit_iff (ℓ s) (b s) (V s)).mp (hcfr.isCounterfactualValue s) a

/-- Single decision point: the laminar identity reduces to `sum_sub_eq_sum_mul_regret`. -/
example {α : Type*} [Fintype α] [DecidableEq α] (ℓ : ℕ → Option (Σ _ : Unit, α) → ℝ)
    (b : ℕ → ∀ _ : Unit, α → ℝ) (x : ℕ → Option (Σ _ : Unit, α) → ℝ)
    (V : ℕ → (Σ _ : Unit, α) → ℝ) (T : ℕ)
    (hx : ∀ t < T, IsSequenceForm (fun _ : Unit ↦ (none : Option (Σ _ : Unit, α))) (b t) (x t))
    (hV : ∀ t < T,
      IsCounterfactualValue (fun _ : Unit ↦ (none : Option (Σ _ : Unit, α))) (ℓ t) (b t) (V t))
    {y : Option (Σ _ : Unit, α) → ℝ} (hy1 : y none = 1) (hysum : ∑ a, y (some ⟨(), a⟩) = 1) :
    ∑ t ∈ range T, ∑ s, ℓ t s * (y s - x t s) =
      ∑ a, y (some ⟨(), a⟩) * regret (fun t ↦ b t ()) (fun t a' ↦ ℓ t (some ⟨(), a'⟩)) T a := by
  rw [sum_sub_eq_sum_mul_localRegret hx hV hy1 fun () ↦ by rw [hy1]; exact hysum,
    Fintype.sum_unique]
  refine sum_congr rfl fun a _ ↦ congrArg _ ?_
  rw [localRegret_eq_regret, regret_def, regret_def]
  exact sum_congr rfl fun t ht ↦ by
    simp [dotProduct, (isCounterfactualValue_unit_iff ..).mp (hV t (mem_range.mp ht))]

/-- Two-level decision process: `V ⟨false, true⟩` adds `∑ a, b true a * ℓ (some ⟨true, a⟩)` to
`ℓ (some ⟨false, true⟩)` and `V ⟨false, false⟩ = ℓ (some ⟨false, false⟩)`, independent of
`b false`. -/
example (ℓ : Option (Σ _ : Bool, Bool) → ℝ) (b : ∀ _ : Bool, Bool → ℝ)
    (V : (Σ _ : Bool, Bool) → ℝ)
    (hV : IsCounterfactualValue (fun j : Bool ↦ if j then some ⟨false, true⟩ else none) ℓ b V) :
    V ⟨false, true⟩ = ℓ (some ⟨false, true⟩) + ∑ a, b true a * ℓ (some ⟨true, a⟩) ∧
      V ⟨false, false⟩ = ℓ (some ⟨false, false⟩) := by
  have htrue (a : Bool) : V ⟨true, a⟩ = ℓ (some ⟨true, a⟩) := by simpa using hV ⟨true, a⟩
  refine ⟨?_, by simpa using hV ⟨false, false⟩⟩
  have h0 := hV ⟨false, true⟩
  simp only [sum_filter, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, htrue] at h0
  simpa [Fintype.sum_bool] using h0

/-- Sharpness of rank acyclicity (`hρ`) in `laminar_regret_le`: on a self-loop
`parent () = some ⟨(), true⟩`, `y ∈ sequenceFormPolytope parent` achieves regret `2 > 1`. -/
example :
    let parent : Unit → Option (Σ _ : Unit, Bool) := fun _ ↦ some ⟨(), true⟩
    let ℓ : ℕ → Option (Σ _ : Unit, Bool) → ℝ := fun _ s ↦ if s = some ⟨(), true⟩ then 1 else 0
    let b : ℕ → ∀ _ : Unit, Bool → ℝ := fun _ _ a ↦ if a then 0 else 1
    let x : ℕ → Option (Σ _ : Unit, Bool) → ℝ := fun _ s ↦ if s = none then 1 else 0
    let V : ℕ → (Σ _ : Unit, Bool) → ℝ := fun _ s ↦ if s.snd then 1 else 0
    let y : Option (Σ _ : Unit, Bool) → ℝ := fun s ↦
      if s = none then 1 else if s = some ⟨(), true⟩ then 2 else 0
    (∀ t, IsSequenceForm parent (b t) (x t)) ∧
      (∀ t, IsCounterfactualValue parent (ℓ t) (b t) (V t)) ∧ y ∈ sequenceFormPolytope parent ∧
      ∑ j, max (⨆ a, localRegret b V 1 j a) 0 < ∑ t ∈ range 1, ∑ s, ℓ t s * (y s - x t s) := by
  intro parent ℓ b x V y
  refine ⟨fun _ ↦ ⟨rfl, fun () a ↦ by cases a <;> simp [x, b, parent]⟩,
    fun _ ⟨(), a⟩ ↦ by cases a <;> simp [V, ℓ, b, parent], ?_, ?_⟩
  · rw [mem_sequenceFormPolytope]
    exact ⟨rfl, fun s ↦ by rcases s with _ | ⟨⟨⟩, _ | _⟩ <;> norm_num [y],
      fun () ↦ by simp [y, parent]⟩
  · have hsup : (⨆ a : Bool, localRegret b V 1 () a) = 1 :=
      le_antisymm (ciSup_le fun a ↦ by cases a <;> norm_num [localRegret, V, b])
        (le_trans (by norm_num [localRegret, V, b]) (Finite.le_ciSup (localRegret b V 1 ()) true))
    rw [Fintype.sum_unique, hsup]; simp [ℓ, y, x]

/-- Sharpness of nonnegativity (`0 ≤ y`) in `laminar_regret_le`: a signed vector `y` satisfying
`y none = 1` and flow conservation can exceed `∑ j, max (⨆ a, localRegret b V 1 j a) 0`. -/
example :
    let parent : Unit → Option (Σ _ : Unit, Bool) := fun _ ↦ none
    let ℓ : ℕ → Option (Σ _ : Unit, Bool) → ℝ := fun _ s ↦ if s = some ⟨(), false⟩ then 2 else 0
    let b : ℕ → ∀ _ : Unit, Bool → ℝ := fun _ _ _ ↦ 1 / 2
    let x : ℕ → Option (Σ _ : Unit, Bool) → ℝ := fun _ s ↦ if s = none then 1 else 1 / 2
    let V : ℕ → (Σ _ : Unit, Bool) → ℝ := fun _ s ↦ if s.snd then 0 else 2
    let y : Option (Σ _ : Unit, Bool) → ℝ := fun s ↦
      if s = none then 1 else if s = some ⟨(), true⟩ then -2 else 3
    (∀ t, IsSequenceForm parent (b t) (x t)) ∧
      (∀ t, IsCounterfactualValue parent (ℓ t) (b t) (V t)) ∧
      y none = 1 ∧ (∀ j, ∑ a, y (some ⟨j, a⟩) = y (parent j)) ∧
      ∑ j, max (⨆ a, localRegret b V 1 j a) 0 < ∑ t ∈ range 1, ∑ s, ℓ t s * (y s - x t s) := by
  intro parent ℓ b x V y
  refine ⟨fun _ ↦ ⟨rfl, fun () a ↦ by cases a <;> simp [x, b, parent]⟩,
    fun _ ⟨(), a⟩ ↦ by cases a <;> simp [V, ℓ, parent], rfl, fun () ↦ by norm_num [y, parent], ?_⟩
  have hsup : (⨆ a : Bool, localRegret b V 1 () a) = 1 :=
    le_antisymm (ciSup_le fun a ↦ by cases a <;> norm_num [localRegret, V, b])
      (le_trans (by norm_num [localRegret, V, b]) (Finite.le_ciSup (localRegret b V 1 ()) false))
  rw [Fintype.sum_unique, hsup]; simp [ℓ, y, x]; norm_num

/-- Sharpness of flow conservation in `sum_sub_eq_sum_mul_localRegret`: violating
`∑ a, y (some ⟨j, a⟩) = y (parent j)` breaks the identity even when `y none = 1` and `0 ≤ y`. -/
example :
    let parent : Unit → Option (Σ _ : Unit, Unit) := fun _ ↦ none
    let ℓ : ℕ → Option (Σ _ : Unit, Unit) → ℝ := fun _ _ ↦ 1
    let b : ℕ → ∀ _ : Unit, Unit → ℝ := fun _ _ _ ↦ 1
    let x : ℕ → Option (Σ _ : Unit, Unit) → ℝ := fun _ _ ↦ 1
    let V : ℕ → (Σ _ : Unit, Unit) → ℝ := fun _ _ ↦ 1
    let y : Option (Σ _ : Unit, Unit) → ℝ := fun s ↦ if s = none then 1 else 2
    (∀ t, IsSequenceForm parent (b t) (x t)) ∧
      (∀ t, IsCounterfactualValue parent (ℓ t) (b t) (V t)) ∧ y none = 1 ∧ (∀ s, 0 ≤ y s) ∧
      ∑ t ∈ range 1, ∑ s, ℓ t s * (y s - x t s) ≠
        ∑ j, ∑ a, y (some ⟨j, a⟩) * localRegret b V 1 j a := by
  intro parent ℓ b x V y
  refine ⟨fun _ ↦ ⟨rfl, fun () () ↦ by simp [x, b, parent]⟩,
    fun _ ⟨(), ()⟩ ↦ by simp [V, ℓ, parent], rfl,
    fun s ↦ by rcases s with _ | ⟨⟨⟩, ⟨⟩⟩ <;> norm_num [y],
    by simp [ℓ, y, x, localRegret, V, b, Fintype.sum_option]⟩

end Checks

end TauCeti
