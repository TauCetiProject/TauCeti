/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomRecursiveTree.History
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Kernel.PMF
import TauCeti.MeasureTheory.Integral.Bochner.Fintype

/-!
# The growth law of random recursive trees with affine attachment

Fix parameters `0 ≤ α < 1` and `θ > -α`. A random recursive tree grows from the edge joining the
root `0` to the vertex `1`. At time `n ≥ 1` the tree has the labels `0, …, n`; the root carries
the weight `θ + α d₀(n)` and every other label `i` the weight `1 - α + α dᵢ(n)`, where `dᵢ(n)`
is its number of children. These weights add up to `n + θ`, and the parent of the new vertex
`n + 1` is chosen with probability proportional to them. Uniform attachment is `(α, θ) = (0, 1)`,
and for `δ > -1` the parameters `(1 / (2 + δ), δ / (2 + δ))` attach proportionally to the graph
degree plus `δ`.

A growth is recorded by its history (`TauCeti.RandomRecursiveTree.History`), so a random tree
model is a probability measure on histories. The predicate
`TauCeti.RandomRecursiveTree.History.FollowsGrowth μ α θ` says that the mass of the
cylinder `stem (n + 1) h` of histories sharing the first `n + 1` entries of `h` is the mass of
`stem n h` times the chance `h.chance α θ n (h n)` of the `n`-th attachment. We construct such a
probability measure with Mathlib's Ionescu--Tulcea theorem and show that it is unique; this works
as long as the chances are nonnegative, which also allows the boundary values `α = 1` and
`θ = -α`, provided `θ > -1`. The cylinder masses are then the products of the successive chances;
under uniform attachment every stem of length `n` has mass `1 / n!`. The plane-oriented trees of
Drmota, in which a new vertex chooses one of the `2n + 1` insertion slots of a plane tree with
`n` edges, give `(α, θ) = (1 / 2, 1 / 2)`. Finally, integrals of functions of finitely many
entries are computed one step at a time by averaging the last entry over its chances, the
form in which mean increments of statistics of the growing tree are evaluated.

## Main definitions

* `TauCeti.RandomRecursiveTree.History.weight`: the weight of a label at time `n`.
* `TauCeti.RandomRecursiveTree.History.chance`: the probability that the vertex `n + 1` attaches
  to the label `i`, the first edge being forced.
* `TauCeti.RandomRecursiveTree.History.stem`: the histories sharing the first `n` entries of `h`.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth`: the cylinder recursion of the growth law.

## Main results

* `TauCeti.RandomRecursiveTree.History.sum_weight`: the weights at time `n` add up to `n + θ`.
* `TauCeti.RandomRecursiveTree.History.chance_pos`,
  `TauCeti.RandomRecursiveTree.History.sum_chance`: the chances form a probability vector, with
  positive entries for `0 ≤ α < 1` and `θ > -α`.
* `TauCeti.RandomRecursiveTree.History.existsUnique_followsGrowth`: **the growth law exists and
  is unique**.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.measureReal_stem`: the mass of a stem is
  the product of the chances along it.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.measureReal_stem_eq_inv_factorial`: under
  uniform attachment every stem of length `n` has mass `1 / n!`.
* `TauCeti.RandomRecursiveTree.History.dependsOn_sum_chance_mul`: averaging the last of the first
  `n + 1` entries over its chances gives a function of the first `n` entries.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.integral_eq_integral_sum_chance_mul`: the
  integral of a function of the first `n + 1` entries is the integral of its average over the
  possible entries at position `n`, weighted by their chances.
* `TauCeti.RandomRecursiveTree.History.chance_eq_degree_add_div`: the affine-degree
  specialization, with chance `(deg i + δ) / (2n + (n + 1)δ)`.
* `TauCeti.RandomRecursiveTree.History.chance_zero_one`,
  `TauCeti.RandomRecursiveTree.History.chance_half_half`: uniform attachment and the
  plane-oriented rule.

## References

* N. Curien, *A random walk among random graphs*, version 1 (2024), Definitions 10.1 and 13.1.
* M. Drmota, *Random Trees. An Interplay between Combinatorics and Probability*, Springer, 2009,
  §§1.3.1–1.3.2.
-/

public section

open Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace TauCeti.RandomRecursiveTree

namespace History

variable {α θ : ℝ} {g h : History} {n : ℕ}

/-! ### Weights and chances -/

/-- The weight of the label `i` at time `n`: `θ + α d` for the root and `1 - α + α d` for any
other label, where `d` is the number of children of `i` at time `n`. -/
def weight (α θ : ℝ) (h : History) (n i : ℕ) : ℝ :=
  (if i = 0 then θ else 1 - α) + α * h.children n i

/-- The weight of the root at time `n`. -/
@[simp]
theorem weight_zero_right (α θ : ℝ) (h : History) (n : ℕ) :
    h.weight α θ n 0 = θ + α * h.children n 0 := by
  simp [weight]

/-- The weight of a label other than the root at time `n`. -/
theorem weight_of_ne_zero (α θ : ℝ) (h : History) (n : ℕ) {i : ℕ} (hi : i ≠ 0) :
    h.weight α θ n i = 1 - α + α * h.children n i := by
  simp [weight, hi]

/-- Step `n + 1` adds `α` to the weight of the parent `h n` of the new label. -/
theorem weight_succ (α θ : ℝ) (h : History) (n i : ℕ) :
    h.weight α θ (n + 1) i = h.weight α θ n i + if (h n : ℕ) = i then α else 0 := by
  simp only [weight, children_succ]
  split_ifs <;> push_cast <;> ring

/-- The weights of the labels `0, …, n` at time `n` add up to `n + θ`. -/
theorem sum_weight (α θ : ℝ) (h : History) (n : ℕ) :
    ∑ i ∈ range (n + 1), h.weight α θ n i = n + θ := by
  have hc : ∑ i ∈ range (n + 1), (h.children n i : ℝ) = n := by
    exact_mod_cast h.sum_children n
  simp only [weight, sum_add_distrib, ← mul_sum, hc,
    sum_range_succ' (fun i ↦ if i = 0 then θ else 1 - α), Nat.succ_ne_zero, ite_false, ite_true,
    sum_const, card_range, nsmul_eq_mul]
  ring

/-- From the first step on, every label has positive weight. -/
theorem weight_pos (hα : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ) (h : History) (hn : n ≠ 0)
    (i : ℕ) : 0 < h.weight α θ n i := by
  rcases eq_or_ne i 0 with rfl | hi
  · have : (1 : ℝ) ≤ h.children n 0 := by exact_mod_cast h.one_le_children_zero_right hn
    rw [weight_zero_right]
    nlinarith
  · rw [weight_of_ne_zero _ _ _ _ hi]
    have : (0 : ℝ) ≤ h.children n i := Nat.cast_nonneg _
    nlinarith

/-- From the first step on, every label has nonnegative weight, also at the boundary parameters
`α = 1` and `θ = -α`. -/
theorem weight_nonneg (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hθ : -α ≤ θ) (h : History) (hn : n ≠ 0)
    (i : ℕ) : 0 ≤ h.weight α θ n i := by
  rcases eq_or_ne i 0 with rfl | hi
  · have : (1 : ℝ) ≤ h.children n 0 := by exact_mod_cast h.one_le_children_zero_right hn
    rw [weight_zero_right]
    nlinarith
  · rw [weight_of_ne_zero _ _ _ _ hi]
    have : (0 : ℝ) ≤ h.children n i := Nat.cast_nonneg _
    nlinarith

/-- The weight of a label at time `n` depends only on the first `n` entries of the history. -/
theorem dependsOn_weight (α θ : ℝ) (n i : ℕ) :
    DependsOn (fun h : History ↦ h.weight α θ n i) (Set.Iio n) := by
  intro g h hgh
  simp only [weight, dependsOn_children n i hgh]

/-- The probability that the vertex `n + 1` attaches to the label `i ≤ n`. The first edge, from
`1` to the root, is forced; from time `n ≥ 1` on, the chance is the weight of `i` divided by the
total weight `n + θ`. -/
noncomputable def chance (α θ : ℝ) (h : History) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  if n = 0 then 1 else h.weight α θ n i / (n + θ)

/-- The first attachment is certain. -/
@[simp]
theorem chance_zero (α θ : ℝ) (h : History) (i : Fin 1) : h.chance α θ 0 i = 1 := by
  simp [chance]

/-- From time `n ≥ 1` on, the chance of a label is its weight divided by `n + θ`. -/
theorem chance_of_ne_zero (α θ : ℝ) (h : History) (hn : n ≠ 0) (i : Fin (n + 1)) :
    h.chance α θ n i = h.weight α θ n i / (n + θ) := by
  simp [chance, hn]

/-- The chance of an attachment at time `n` depends only on the first `n` entries of the
history. -/
theorem dependsOn_chance (α θ : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    DependsOn (fun h : History ↦ h.chance α θ n i) (Set.Iio n) := by
  intro g h hgh
  simp only [chance, dependsOn_weight α θ n i hgh]

/-- Every attachment has positive chance. -/
theorem chance_pos (hα : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ) (h : History) (n : ℕ)
    (i : Fin (n + 1)) : 0 < h.chance α θ n i := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [chance_of_ne_zero _ _ _ hn]
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact div_pos (h.weight_pos hα hα₁ hθ hn i) (by linarith)

/-- Every attachment has nonnegative chance, also at the boundary parameters `α = 1` and
`θ = -α`. -/
theorem chance_nonneg (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hθ : -α ≤ θ) (h : History) (n : ℕ)
    (i : Fin (n + 1)) : 0 ≤ h.chance α θ n i := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [chance_of_ne_zero _ _ _ hn]
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact div_nonneg (h.weight_nonneg hα hα₁ hθ hn i) (by linarith)

/-- The chances at time `n` add up to one when the total weight `n + θ` does not vanish. -/
theorem sum_chance (α : ℝ) (h : History) (hθ : (n : ℝ) + θ ≠ 0) :
    ∑ i : Fin (n + 1), h.chance α θ n i = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [chance_of_ne_zero _ _ _ hn, ← sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ h.weight α θ n i), sum_weight, div_self hθ]

/-- The probability that the vertex `2` attaches to the root is `(θ + α) / (1 + θ)`. -/
theorem chance_one_root (α θ : ℝ) (h : History) : h.chance α θ 1 0 = (θ + α) / (1 + θ) := by
  have : h.children 1 0 = 1 := by simp [children_succ]
  simp [chance_of_ne_zero _ _ _ one_ne_zero, this]

/-- **Uniform attachment.** At `(α, θ) = (0, 1)` every label is chosen with chance
`1 / (n + 1)`. -/
theorem chance_zero_one (h : History) (n : ℕ) (i : Fin (n + 1)) :
    h.chance 0 1 n i = 1 / (n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [chance_of_ne_zero _ _ _ hn]
    by_cases hi : (i : ℕ) = 0 <;> simp [weight, hi]

/-- **Affine degree attachment.** For `δ ≠ -2` and `n ≥ 1`, at the parameters
`(1 / (2 + δ), δ / (2 + δ))` the chance of the label `i` is its degree in the tree at time `n`
plus `δ`, divided by `2n + (n + 1)δ`. For `δ > -1` these are admissible parameters, and `δ = 0`
is attachment proportional to the degree. -/
theorem chance_eq_degree_add_div {δ : ℝ} (hδ : 2 + δ ≠ 0) (h : History) (hn : n ≠ 0)
    (i : Fin (n + 1)) :
    h.chance (1 / (2 + δ)) (δ / (2 + δ)) n i =
      ((h.tree n).degree i + δ) / (2 * n + (n + 1) * δ) := by
  have hden : (n : ℝ) + δ / (2 + δ) = (2 * n + (n + 1) * δ) / (2 + δ) := by
    field_simp
    ring
  have hw : h.weight (1 / (2 + δ)) (δ / (2 + δ)) n i =
      ((h.children n i + if i = 0 then 0 else 1 : ℕ) + δ) / (2 + δ) := by
    by_cases hi : i = 0
    · subst hi
      simp only [Fin.val_zero, weight_zero_right, ite_true, add_zero]
      field_simp
      ring
    · rw [weight_of_ne_zero _ _ _ _ (Fin.val_ne_zero_iff.mpr hi)]
      simp only [hi, ↓reduceIte]
      push_cast
      field_simp
      ring
  rw [chance_of_ne_zero _ _ _ hn, degree_tree, hw, hden, div_div_div_cancel_right₀ hδ]

/-- **The plane-oriented rule.** At `(α, θ) = (1 / 2, 1 / 2)` the chance of the label `i` at
time `n` is its number of children plus one, divided by `2n + 1`: the number of insertion
slots below `i` among the `2n + 1` slots of a plane tree with `n` edges. -/
theorem chance_half_half (h : History) (n : ℕ) (i : Fin (n + 1)) :
    h.chance (1 / 2) (1 / 2) n i = (h.children n i + 1) / (2 * n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [chance_of_ne_zero _ _ _ hn]
  by_cases hi : (i : ℕ) = 0
  · simp only [weight, hi, ↓reduceIte]
    field_simp
    ring
  · simp only [weight, hi, ↓reduceIte]
    field_simp
    ring

/-! ### Stems and the cylinder recursion -/

/-- The stem of length `n` of a history `h`: the histories whose first `n` entries agree with
those of `h`. -/
def stem (n : ℕ) (h : History) : Set History :=
  {g | ∀ k < n, g k = h k}

/-- A history lies in the stem of length `n` of `h` when its first `n` entries are those of
`h`. -/
@[simp]
theorem mem_stem : g ∈ stem n h ↔ ∀ k < n, g k = h k := (Iff.rfl)

/-- Every history lies in its own stems. -/
theorem mem_stem_self (n : ℕ) (h : History) : h ∈ stem n h := fun _ _ ↦ rfl

/-- The empty stem is the set of all histories. -/
@[simp]
theorem stem_zero (h : History) : stem 0 h = Set.univ := by
  ext; simp

/-- The first entry of a history is forced, so the stem of length one is everything. -/
@[simp]
theorem stem_one (h : History) : stem 1 h = Set.univ := by
  ext g
  simp only [mem_stem, Nat.lt_one_iff, forall_eq, Set.mem_univ, iff_true]
  exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm

/-- The stem of length `n + 1` of `h` is its stem of length `n` cut down to the histories whose
entry `n` is that of `h`. -/
theorem stem_succ (n : ℕ) (h : History) : stem (n + 1) h = stem n h ∩ {g | g n = h n} := by
  ext g
  simp only [mem_stem, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun hg ↦ ⟨fun k hk ↦ hg k (.inl hk), hg n (.inr rfl)⟩,
    fun ⟨hg, hgn⟩ k hk ↦ hk.elim (hg k) fun hk ↦ hk ▸ hgn⟩

/-- Longer stems are smaller. -/
theorem stem_antitone (h : History) : Antitone fun n ↦ stem n h :=
  fun _ _ hmn _ hg k hk ↦ hg k (lt_of_lt_of_le hk hmn)

/-- Stems are measurable. -/
@[measurability]
theorem measurableSet_stem (n : ℕ) (h : History) : MeasurableSet (stem n h) := by
  have : stem n h = ⋂ k, ⋂ (_ : k < n), (fun g : History ↦ g k) ⁻¹' {h k} := by
    ext; simp
  rw [this]
  exact .iInter fun k ↦ .iInter fun _ ↦ measurable_pi_apply k (measurableSet_singleton _)

/-- A history agrees with `h` up to the entry `n` exactly when it lies in the stem of length
`n + 1` of `h`. -/
theorem frestrictLe_eq_frestrictLe_iff :
    frestrictLe n g = frestrictLe n h ↔ g ∈ stem (n + 1) h := by
  simp only [funext_iff, Subtype.forall, mem_Iic, mem_stem, Nat.lt_succ_iff, frestrictLe_apply]

/-- The **growth law** with parameters `(α, θ)`: the mass of the stem of length `n + 1` of `h`
is the mass of its stem of length `n` times the chance that the vertex `n + 1` attaches to its
parent `h n` in `h`. -/
def FollowsGrowth (μ : Measure History) (α θ : ℝ) : Prop :=
  ∀ (n : ℕ) (h : History), μ.real (stem (n + 1) h) = μ.real (stem n h) * h.chance α θ n (h n)

/-- A measure follows the growth law when each stem of length `n + 1` has the mass of the
stem of length `n` times the chance of the `n`-th attachment. -/
theorem followsGrowth_iff {μ : Measure History} :
    FollowsGrowth μ α θ ↔
      ∀ (n : ℕ) (h : History), μ.real (stem (n + 1) h) = μ.real (stem n h) * h.chance α θ n (h n) :=
  Iff.rfl

/-- Under a growth law, the mass of a stem is the product of the chances along it. -/
theorem FollowsGrowth.measureReal_stem {μ : Measure History} [IsProbabilityMeasure μ]
    (hμ : FollowsGrowth μ α θ) (n : ℕ) (h : History) :
    μ.real (stem n h) = ∏ k ∈ range n, h.chance α θ k (h k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [hμ, ih, prod_range_succ]

/-- A probability measure follows the growth law exactly when the mass of every stem is the
product of the chances along it. -/
theorem followsGrowth_iff_measureReal_stem {μ : Measure History} [IsProbabilityMeasure μ] :
    FollowsGrowth μ α θ ↔
      ∀ (n : ℕ) (h : History), μ.real (stem n h) = ∏ k ∈ range n, h.chance α θ k (h k) := by
  refine ⟨fun hμ ↦ hμ.measureReal_stem, fun hμ n h ↦ ?_⟩
  rw [hμ, hμ, prod_range_succ]

/-- **Uniform stems.** Under the growth law at `(α, θ) = (0, 1)`, every stem of length `n` has
mass `1 / n!`. -/
theorem FollowsGrowth.measureReal_stem_eq_inv_factorial {μ : Measure History}
    [IsProbabilityMeasure μ] (hμ : FollowsGrowth μ 0 1) (n : ℕ) (h : History) :
    μ.real (stem n h) = ((n.factorial : ℕ) : ℝ)⁻¹ := by
  simp only [hμ.measureReal_stem, chance_zero_one, one_div, prod_inv_distrib,
    ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Nat.cast_add, Nat.cast_one]

/-! ### Existence and uniqueness -/

/-- The history continuing a prefix of entries `0, …, n` with zeros. -/
private noncomputable def ofPrefix {n : ℕ} (y : (i : Iic n) → Fin (i + 1)) : History :=
  updateFinset 0 (Iic n) y

/-- Every prefix and next entry come from a history. -/
private theorem exists_frestrictLe_eq (y : (i : Iic n) → Fin (i + 1)) (j : Fin (n + 1 + 1)) :
    ∃ g : History, frestrictLe n g = y ∧ g (n + 1) = j := by
  refine ⟨update (ofPrefix y) (n + 1) j, ?_, by simp⟩
  ext ⟨k, hk⟩
  have hk' : k ≠ n + 1 := by rw [mem_Iic] at hk; omega
  simp [ofPrefix, frestrictLe_apply, update_of_ne hk', updateFinset, hk]

/-- The law of the entry `n + 1` given the entries `0, …, n`, for nonnegative chances and
`θ > -1`. -/
private noncomputable abbrev growthKernel (hc : ∀ (h : History) n i, 0 ≤ h.chance α θ n i)
    (hθ₁ : -1 < θ) (n : ℕ) : Kernel ((i : Iic n) → Fin (i + 1)) (Fin (n + 1 + 1)) :=
  Kernel.ofPMF fun y ↦ PMF.ofFintype (fun i ↦ ENNReal.ofReal ((ofPrefix y).chance α θ (n + 1) i))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hc (ofPrefix y) _ i,
        sum_chance _ _ (ne_of_gt (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])),
        ENNReal.ofReal_one])

/-- The growth kernel gives the next entry its chance, which depends only on the prefix. -/
private theorem growthKernel_apply_singleton (hc : ∀ (h : History) n i, 0 ≤ h.chance α θ n i)
    (hθ₁ : -1 < θ) (g : History) (n : ℕ) (j : Fin (n + 1 + 1)) :
    growthKernel hc hθ₁ n (frestrictLe n g) {j} = ENNReal.ofReal (g.chance α θ (n + 1) j) := by
  rw [growthKernel, Kernel.ofPMF_apply_singleton, PMF.ofFintype_apply]
  congr 1
  refine dependsOn_chance α θ (n + 1) j fun k hk ↦ ?_
  have hk' : k ∈ Iic n := by rw [mem_Iic]; exact Nat.lt_succ_iff.mp hk
  simp [ofPrefix, updateFinset, hk', frestrictLe_apply]

/-- The joint mass of a prefix and the next entry is the mass of a stem. -/
private theorem map_frestrictLe_apply_singleton (μ : Measure History) (g : History) (n : ℕ) :
    μ.map (fun x ↦ (frestrictLe n x, x (n + 1))) {(frestrictLe n g, g (n + 1))} =
      μ (stem (n + 1 + 1) g) := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  rw [stem_succ]
  congr 1
  ext x
  simp [frestrictLe_eq_frestrictLe_iff]

/-- The composition-product of a prefix law with the growth kernel, on a singleton. -/
private theorem compProd_growthKernel_apply_singleton
    (hc : ∀ (h : History) n i, 0 ≤ h.chance α θ n i) (hθ₁ : -1 < θ)
    (μ : Measure History) (g : History) (n : ℕ) :
    (μ.map (frestrictLe n) ⊗ₘ growthKernel hc hθ₁ n) {(frestrictLe n g, g (n + 1))} =
      μ (stem (n + 1) g) * ENNReal.ofReal (g.chance α θ (n + 1) (g (n + 1))) := by
  rw [← Set.singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton _)
    (measurableSet_singleton _), lintegral_singleton, growthKernel_apply_singleton,
    Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _), mul_comm]
  congr 2
  ext x
  exact frestrictLe_eq_frestrictLe_iff

/-- For a finite measure, the cylinder recursion of the growth law is the Ionescu--Tulcea
recursion for the growth kernels. -/
private theorem followsGrowth_iff_compProd (hc : ∀ (h : History) n i, 0 ≤ h.chance α θ n i)
    (hθ₁ : -1 < θ)
    (μ : Measure History) [IsFiniteMeasure μ] :
    FollowsGrowth μ α θ ↔ ∀ n, μ.map (fun x ↦ (frestrictLe n x, x (n + 1))) =
      μ.map (frestrictLe n) ⊗ₘ growthKernel hc hθ₁ n := by
  constructor
  · intro hμ n
    refine Measure.ext_of_singleton fun ⟨y, j⟩ ↦ ?_
    obtain ⟨g, rfl, rfl⟩ := exists_frestrictLe_eq y j
    rw [map_frestrictLe_apply_singleton, compProd_growthKernel_apply_singleton hc hθ₁,
      ← ofReal_measureReal, hμ, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  · intro hμ n g
    rcases n with _ | n
    · simp
    have := congrArg (· {(frestrictLe n g, g (n + 1))}) (hμ n)
    simp only [map_frestrictLe_apply_singleton,
      compProd_growthKernel_apply_singleton hc hθ₁] at this
    rw [measureReal_def, this, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (hc g _ _), measureReal_def]

/-- **The growth law exists and is unique.** For `0 ≤ α ≤ 1`, `θ ≥ -α` and `θ > -1` there is
exactly one probability measure on histories following the growth law with parameters `(α, θ)`.
This covers the range `0 ≤ α < 1`, `θ > -α`, in which every attachment has positive chance. -/
theorem existsUnique_followsGrowth (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hθ : -α ≤ θ) (hθ₁ : -1 < θ) :
    ∃! μ : Measure History, IsProbabilityMeasure μ ∧ FollowsGrowth μ α θ := by
  have hc := chance_nonneg hα hα₁ hθ
  let μ₀ : Measure (Fin 1) := Measure.dirac 0
  refine ⟨Kernel.trajMeasure μ₀ (growthKernel hc hθ₁), ⟨inferInstance, ?_⟩, ?_⟩
  · rw [followsGrowth_iff_compProd hc hθ₁]
    intro n
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  · rintro ν ⟨hν, hνg⟩
    refine Kernel.eq_trajMeasure ?_ fun n ↦ (followsGrowth_iff_compProd hc hθ₁ ν).mp hνg n
    refine Measure.ext_of_singleton fun a ↦ ?_
    have h1 : ({a} : Set (Fin 1)) = Set.univ :=
      Set.eq_univ_of_forall fun b ↦ (Fin.fin_one_eq_zero b).trans (Fin.fin_one_eq_zero a).symm
    rw [h1, Measure.map_apply (by fun_prop) .univ, Set.preimage_univ, measure_univ,
      measure_univ]

/-! ### Conditioning on the past -/

/-- The fibre of the first `n` entries over a prefix `y` is the stem of length `n` of the
history extending `y` by zeros. -/
private theorem preimage_restrict_range_singleton (y : (k : range n) → Fin (k + 1)) :
    (range n).restrict (π := fun k ↦ Fin (k + 1)) ⁻¹' {y} =
      stem n (updateFinset (0 : History) (range n) y) := by
  ext g
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Subtype.forall, restrict_def,
    mem_stem, updateFinset, mem_range]
  exact forall₂_congr fun k hk ↦ by simp [hk]

/-- Changing the entry `n` of a history does not change its stem of length `n`. -/
private theorem stem_update (h : History) (i : Fin (n + 1)) : stem n (update h n i) = stem n h :=
  Set.ext fun _ ↦ forall₂_congr fun _ hk ↦ by rw [update_of_ne hk.ne]

/-- The fibre of the first `n + 1` entries over a prefix `y` and an entry `i` at position `n` is
the stem of length `n + 1` of the history extending them by zeros. -/
private theorem preimage_restrict_range_prod_singleton (y : (k : range n) → Fin (k + 1))
    (i : Fin (n + 1)) :
    (fun g : History ↦ ((range n).restrict g, g n)) ⁻¹' {(y, i)} =
      stem (n + 1) (update (updateFinset (0 : History) (range n) y) n i) := by
  ext g
  have := Set.ext_iff.mp (preimage_restrict_range_singleton y) g
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, this, stem_succ, stem_update,
    Set.mem_inter_iff, Set.mem_ofPred_eq, update_self]

/-- The average over the possible parents of the vertex `n + 1` depends only on the first `n`
entries of the history. -/
theorem dependsOn_sum_chance_mul (α θ : ℝ) {f : History → ℝ}
    (hf : DependsOn f (Set.Iio (n + 1))) :
    DependsOn (fun g : History ↦ ∑ i : Fin (n + 1), g.chance α θ n i * f (update g n i))
      (Set.Iio n) := by
  intro g h hgh
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show chance α θ g n i = chance α θ h n i from dependsOn_chance α θ n i hgh]
  congr 1
  refine hf fun k hk ↦ ?_
  rcases eq_or_ne k n with rfl | hkn
  · simp
  · rw [update_of_ne hkn, update_of_ne hkn, hgh k (by grind)]

/-- **One step of the growth law.** For a finite measure following the growth law, the integral
of a function of the first `n + 1` entries of the history is the integral of its conditional
mean given the first `n` entries: the average of its values at the possible entries `i` at
position `n`, weighted by their chances. -/
theorem FollowsGrowth.integral_eq_integral_sum_chance_mul {μ : Measure History}
    [IsFiniteMeasure μ] (hμ : FollowsGrowth μ α θ) {f : History → ℝ}
    (hf : DependsOn f (Set.Iio (n + 1))) :
    ∫ g, f g ∂μ = ∫ g, ∑ i : Fin (n + 1), g.chance α θ n i * f (update g n i) ∂μ := by
  set e : ((k : range n) → Fin (k + 1)) → History := updateFinset (0 : History) (range n)
  have he {g : History} {k : ℕ} (hk : k < n) : e ((range n).restrict g) k = g k := by
    simp [e, updateFinset, hk]
  -- the integrand on the right only depends on the first `n` entries
  have hG (g : History) : ∑ i : Fin (n + 1), g.chance α θ n i * f (update g n i) =
      ∑ i : Fin (n + 1), (e ((range n).restrict g)).chance α θ n i *
        f (update (e ((range n).restrict g)) n i) :=
    dependsOn_sum_chance_mul α θ hf fun k hk ↦ (he hk).symm
  have hf' (g : History) : f g = f (update (e ((range n).restrict g)) n (g n)) :=
    hf fun k hk ↦ by
      rcases eq_or_ne k n with rfl | hkn
      · simp
      · rw [update_of_ne hkn, he (by grind)]
  -- both integrands factor through finitely many entries, so both integrals are finite sums
  rw [integral_congr_ae (Filter.Eventually.of_forall hf'),
    integral_congr_ae (Filter.Eventually.of_forall hG),
    integral_comp_eq_sum_measureReal_preimage_singleton (μ := μ)
      ((Finset.measurable_restrict _).prodMk (measurable_pi_apply n)).aemeasurable
      fun q ↦ f (update (e q.1) n q.2),
    integral_comp_eq_sum_measureReal_preimage_singleton (μ := μ)
      (Finset.measurable_restrict _).aemeasurable
      fun y ↦ ∑ i, (e y).chance α θ n i * f (update (e y) n i),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [smul_eq_mul]
  rw [preimage_restrict_range_singleton, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [preimage_restrict_range_prod_singleton, hμ, stem_update, update_self,
    show chance α θ (update (e y) n i) n i = chance α θ (e y) n i from
      dependsOn_chance α θ n i fun k hk ↦ update_of_ne (Set.mem_Iio.mp hk).ne _ _, mul_assoc]

/-- Under a growth law, the total weight `n + θ` does not vanish from the first step on: otherwise
all chances at time `n` would vanish, and so would the total mass. -/
theorem FollowsGrowth.natCast_add_ne_zero {μ : Measure History} [IsProbabilityMeasure μ]
    (hμ : FollowsGrowth μ α θ) (hn : n ≠ 0) : (n : ℝ) + θ ≠ 0 := by
  intro h0
  have := hμ.integral_eq_integral_sum_chance_mul (n := n) (f := fun _ ↦ (1 : ℝ))
    fun _ _ _ ↦ rfl
  simp [chance_of_ne_zero _ _ _ hn, h0] at this

/-- For `α < 1`, a probability measure can only follow the growth law if `θ ≥ -α`: otherwise one of
the two possible parents of the vertex `2` would have negative chance. -/
theorem FollowsGrowth.neg_le_of_lt_one {μ : Measure History} [IsProbabilityMeasure μ]
    (hμ : FollowsGrowth μ α θ) (hα : α < 1) : -α ≤ θ := by
  have hchance (h : History) : 0 ≤ h.chance α θ 1 (h 1) := by
    simpa using (hμ 1 h).symm.trans_ge measureReal_nonneg
  have h1 : 0 ≤ (1 - α) / (1 + θ) := by
    simpa [chance_of_ne_zero _ _ _ one_ne_zero, weight_of_ne_zero _ _ _ _ one_ne_zero,
      children_eq_zero_of_le] using hchance (update 0 1 1)
  have h0 : 0 ≤ (θ + α) / (1 + θ) := by
    simpa [chance_one_root] using hchance (update 0 1 0)
  have hθ : 1 + θ ≠ 0 := by simpa using hμ.natCast_add_ne_zero one_ne_zero
  have hpos : 0 < 1 + θ := by
    refine lt_of_le_of_ne (not_lt.mp fun hneg ↦ ?_) hθ.symm
    exact h1.not_gt (div_neg_of_pos_of_neg (by linarith) hneg)
  linarith [(le_div_iff₀ hpos).mp h0]

end History

end TauCeti.RandomRecursiveTree
