/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.IsometricSMul
import TauCeti.GroupTheory.GroupAction.Orbit.Infimum
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Stability of sets for evolution equations

This file defines the stability of a set for a general evolution equation, the notion behind
orbital stability of solitary waves and Lyapunov stability of equilibria.

The setting is deliberately bare. `X` is a type with two functions `d₀ d : X → X → ℝ≥0∞`: `d₀`
measures the size of a perturbation of the data, and `d` measures distances along solutions. They
need not be symmetric or satisfy the triangle inequality. The distance from `x` to a set `A` is the
infimum `⨅ a ∈ A, d x a`, which is `Metric.infEDist x A` when `d = edist`. The evolution is a
predicate `sol : Set ℝ → (ℝ → X) → Prop`, read as "`u` is a solution on the time set `I`"; it is
meant to hold only for intervals `I` containing `0`, with `u` meaningful on `I` only, and such a
`u` starts at `u 0`. Solutions need not be unique or exist for all times. The time range `T` is
typically `Set.Ici 0` (stability forward in time) or `Set.univ`, and data are taken from a set
`X₀` of admissible data.

* `TauCeti.IsLyapunovStableSet sol T X₀ d₀ d A`: for every `ε > 0` there is `δ > 0` such that from
  every admissible `x` within `δ` of `A` some solution on `T` starts, and every solution on a time
  set `I ⊆ T` that starts at `x` stays within `ε` of `A`.
* `TauCeti.IsLipschitzStableSet sol T X₀ d₀ d A`: the distance of such solutions to `A` is at most
  `C` times the initial distance.
* `TauCeti.IsComparisonStableSet sol T X₀ d₀ d A B`: each such `x` has a comparison solution
  on `T` with values in `B`, from which every solution that starts at `x` stays within `C` times
  the initial distance of `x` to `A`.

## Main statements

* `TauCeti.IsComparisonStableSet.isLipschitzStableSet` and
  `TauCeti.IsLipschitzStableSet.isLyapunovStableSet`: stability of `A` with comparison solutions in
  `A` itself implies Lipschitz stability, which implies stability. Comparison solutions in another
  set `B` give only the bound `TauCeti.IsComparisonStableSet.exists_iInf_le` on the distance to `B`,
  and Lipschitz stability when `B` lies in the closure of `A` for a pseudo-emetric
  (`TauCeti.IsComparisonStableSet.isLipschitzStableSet_of_subset_closure`).
* `TauCeti.IsLyapunovStableSet.iInf_eq_zero` and `TauCeti.IsLyapunovStableSet.mem_closure`: a
  stable set is invariant, in the sense that solutions starting at a point `a ∈ A ∩ X₀` with
  `d₀ a a = 0` stay at distance `0` from `A`, and in the closure of `A` when `d` is a
  pseudo-emetric. In particular, for an emetric, if `{a}` is stable then such solutions stay at `a`
  (`TauCeti.IsLyapunovStableSet.eq_of_singleton`).
* `TauCeti.isLyapunovStableSet_orbit_iff`: for the orbit of `φ` under a group of symmetries of the
  equation, it suffices to perturb `φ` itself.
* `TauCeti.isLyapunovStableSet_edist_iff`: in a pseudometric space with `d₀ = d = edist`,
  stability of a nonempty set is the usual `ε`–`δ` condition with `Metric.infDist`.
  `TauCeti.isLipschitzStableSet_edist_iff` and `TauCeti.isLyapunovStableSet_orbit_edist_iff` are
  the corresponding forms of Lipschitz stability and of the criterion for orbits.

## References

* T. Cazenave, *Semilinear Schrödinger equations*, Courant Lecture Notes 10, AMS, 2003, §8.3.
* M. Grillakis, J. Shatah, W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. 74 (1987), 160–197, §3.
-/

public section

open Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*}

/-- A set `A` is **stable** (in the sense of Lyapunov) for the evolution `sol` on the time range
`T`, with admissible data `X₀`, data distance `d₀` and distance `d`, if for every `ε > 0` there is
`δ > 0` such that every `x ∈ X₀` with `⨅ a ∈ A, d₀ x a < δ` is the initial value of some solution
on `T`, and every solution `u` on a time set `I ⊆ T` with `u 0 = x` satisfies
`⨅ a ∈ A, d (u t) a < ε` for every `t ∈ I`. For `A` the orbit of a point under a group of
symmetries this is orbital stability. -/
def IsLyapunovStableSet (sol : Set ℝ → (ℝ → X) → Prop) (T : Set ℝ) (X₀ : Set X)
    (d₀ d : X → X → ℝ≥0∞) (A : Set X) : Prop :=
  ∀ ε > (0 : ℝ≥0∞), ∃ δ > (0 : ℝ≥0∞), ∀ x ∈ X₀, (⨅ a ∈ A, d₀ x a) < δ →
    (∃ u, sol T u ∧ u 0 = x) ∧
      ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I, (⨅ a ∈ A, d (u t) a) < ε

/-- A set `A` is **Lipschitz stable** for the evolution `sol` if there are `C, δ > 0` such that
every `x ∈ X₀` with `⨅ a ∈ A, d₀ x a < δ` is the initial value of some solution on `T`, and every
solution `u` on a time set `I ⊆ T` with `u 0 = x` satisfies
`⨅ a ∈ A, d (u t) a ≤ C * ⨅ a ∈ A, d₀ x a` for every `t ∈ I`. -/
def IsLipschitzStableSet (sol : Set ℝ → (ℝ → X) → Prop) (T : Set ℝ) (X₀ : Set X)
    (d₀ d : X → X → ℝ≥0∞) (A : Set X) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∃ δ > (0 : ℝ≥0∞), ∀ x ∈ X₀, (⨅ a ∈ A, d₀ x a) < δ →
    (∃ u, sol T u ∧ u 0 = x) ∧
      ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I,
        (⨅ a ∈ A, d (u t) a) ≤ C * ⨅ a ∈ A, d₀ x a

/-- A set `A` is **stable with comparison solutions in `B`** for the evolution `sol` if there are
`C, δ > 0` such that every `x ∈ X₀` with `⨅ a ∈ A, d₀ x a < δ` is the initial value of some
solution on `T`, and some solution `U` on `T` with values in `B` satisfies
`d (u t) (U t) ≤ C * ⨅ a ∈ A, d₀ x a` for every solution `u` on a time set `I ⊆ T` with `u 0 = x`
and every `t ∈ I`. The comparison solution `U` need not start at `x`, and `B` is usually a set
containing `A`, although no relation between them is imposed. -/
def IsComparisonStableSet (sol : Set ℝ → (ℝ → X) → Prop) (T : Set ℝ) (X₀ : Set X)
    (d₀ d : X → X → ℝ≥0∞) (A B : Set X) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∃ δ > (0 : ℝ≥0∞), ∀ x ∈ X₀, (⨅ a ∈ A, d₀ x a) < δ →
    (∃ u, sol T u ∧ u 0 = x) ∧
      ∃ U, sol T U ∧ (∀ t ∈ T, U t ∈ B) ∧
        ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I, d (u t) (U t) ≤ C * ⨅ a ∈ A, d₀ x a

variable {sol : Set ℝ → (ℝ → X) → Prop} {T I : Set ℝ} {X₀ : Set X} {d₀ d : X → X → ℝ≥0∞}
  {A B B' : Set X}

-- Keep this out of the simp set so simplification does not expand stability into quantifiers.
/-- Unfolding lemma for `TauCeti.IsLyapunovStableSet`. -/
theorem isLyapunovStableSet_iff :
    IsLyapunovStableSet sol T X₀ d₀ d A ↔
      ∀ ε > (0 : ℝ≥0∞), ∃ δ > (0 : ℝ≥0∞), ∀ x ∈ X₀, (⨅ a ∈ A, d₀ x a) < δ →
        (∃ u, sol T u ∧ u 0 = x) ∧
          ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I, (⨅ a ∈ A, d (u t) a) < ε :=
  Iff.rfl

-- Keep this out of the simp set so simplification does not expand stability into quantifiers.
/-- Unfolding lemma for `TauCeti.IsLipschitzStableSet`. -/
theorem isLipschitzStableSet_iff :
    IsLipschitzStableSet sol T X₀ d₀ d A ↔
      ∃ C : ℝ≥0, 0 < C ∧ ∃ δ > (0 : ℝ≥0∞), ∀ x ∈ X₀, (⨅ a ∈ A, d₀ x a) < δ →
        (∃ u, sol T u ∧ u 0 = x) ∧
          ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I,
            (⨅ a ∈ A, d (u t) a) ≤ C * ⨅ a ∈ A, d₀ x a :=
  Iff.rfl

-- Keep this out of the simp set so simplification does not expand stability into quantifiers.
/-- Unfolding lemma for `TauCeti.IsComparisonStableSet`. -/
theorem isComparisonStableSet_iff :
    IsComparisonStableSet sol T X₀ d₀ d A B ↔
      ∃ C : ℝ≥0, 0 < C ∧ ∃ δ > (0 : ℝ≥0∞), ∀ x ∈ X₀, (⨅ a ∈ A, d₀ x a) < δ →
        (∃ u, sol T u ∧ u 0 = x) ∧
          ∃ U, sol T U ∧ (∀ t ∈ T, U t ∈ B) ∧
            ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I, d (u t) (U t) ≤ C * ⨅ a ∈ A, d₀ x a :=
  Iff.rfl

/-! ### The three forms of stability -/

/-- Stability with comparison solutions in `B` implies it in every larger set `B'`. -/
theorem IsComparisonStableSet.mono (h : IsComparisonStableSet sol T X₀ d₀ d A B)
    (hB : B ⊆ B') : IsComparisonStableSet sol T X₀ d₀ d A B' := by
  obtain ⟨C, hC, δ, hδ, H⟩ := isComparisonStableSet_iff.mp h
  refine isComparisonStableSet_iff.mpr ⟨C, hC, δ, hδ, fun x hx hxA ↦ ?_⟩
  obtain ⟨hex, U, hU, hUB, hle⟩ := H x hx hxA
  exact ⟨hex, U, hU, fun t ht ↦ hB (hUB t ht), hle⟩

/-- If `A` is stable with comparison solutions in `B`, then from every admissible `x` near `A` some
solution on `T` starts, and the distance to `B` of every solution that starts at `x` is bounded
linearly in the initial distance of `x` to `A`. -/
theorem IsComparisonStableSet.exists_iInf_le (h : IsComparisonStableSet sol T X₀ d₀ d A B) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ δ > (0 : ℝ≥0∞), ∀ x ∈ X₀, (⨅ a ∈ A, d₀ x a) < δ →
      (∃ u, sol T u ∧ u 0 = x) ∧
        ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I,
          (⨅ b ∈ B, d (u t) b) ≤ C * ⨅ a ∈ A, d₀ x a := by
  obtain ⟨C, hC, δ, hδ, H⟩ := isComparisonStableSet_iff.mp h
  refine ⟨C, hC, δ, hδ, fun x hx hxA ↦ ?_⟩
  obtain ⟨hex, U, -, hUB, hle⟩ := H x hx hxA
  exact ⟨hex, fun I hI u hu hu0 t ht ↦
    (biInf_le _ (hUB t (hI ht))).trans (hle I hI u hu hu0 t ht)⟩

/-- If `A` is stable with comparison solutions in `B`, and the distance to `A` is at most the
distance to `B`, then `A` is Lipschitz stable. -/
theorem IsComparisonStableSet.isLipschitzStableSet_of_iInf_le
    (h : IsComparisonStableSet sol T X₀ d₀ d A B)
    (hAB : ∀ y, (⨅ a ∈ A, d y a) ≤ ⨅ b ∈ B, d y b) : IsLipschitzStableSet sol T X₀ d₀ d A := by
  obtain ⟨C, hC, δ, hδ, H⟩ := h.exists_iInf_le
  exact isLipschitzStableSet_iff.mpr ⟨C, hC, δ, hδ, fun x hx hxA ↦
    (H x hx hxA).imp_right fun hle I hI u hu hu0 t ht ↦ (hAB _).trans (hle I hI u hu hu0 t ht)⟩

/-- Stability with comparison solutions in `A` itself implies Lipschitz stability. -/
theorem IsComparisonStableSet.isLipschitzStableSet
    (h : IsComparisonStableSet sol T X₀ d₀ d A A) : IsLipschitzStableSet sol T X₀ d₀ d A :=
  h.isLipschitzStableSet_of_iInf_le fun _ ↦ le_rfl

/-- For a pseudo-emetric, stability with comparison solutions in a subset `B` of the closure of
`A` implies Lipschitz stability. -/
theorem IsComparisonStableSet.isLipschitzStableSet_of_subset_closure [PseudoEMetricSpace X]
    (h : IsComparisonStableSet sol T X₀ d₀ edist A B)
    (hB : B ⊆ closure A) : IsLipschitzStableSet sol T X₀ d₀ edist A := by
  refine h.isLipschitzStableSet_of_iInf_le fun y ↦ ?_
  have hle : Metric.infEDist y A ≤ Metric.infEDist y B := by
    rw [← Metric.infEDist_closure (s := A)]
    exact Metric.infEDist_anti hB
  simpa only [Metric.infEDist] using hle

/-- Lipschitz stability implies stability. -/
theorem IsLipschitzStableSet.isLyapunovStableSet (h : IsLipschitzStableSet sol T X₀ d₀ d A) :
    IsLyapunovStableSet sol T X₀ d₀ d A := by
  obtain ⟨C, -, δ, hδ, H⟩ := isLipschitzStableSet_iff.mp h
  refine isLyapunovStableSet_iff.mpr fun ε hε ↦ ⟨min δ (ε / C), ?_, fun x hx hxA ↦ ?_⟩
  · exact lt_min hδ (ENNReal.div_pos hε.ne' ENNReal.coe_ne_top)
  obtain ⟨hex, hle⟩ := H x hx (hxA.trans_le (min_le_left _ _))
  refine ⟨hex, fun I hI u hu hu0 t ht ↦ (hle I hI u hu hu0 t ht).trans_lt ?_⟩
  exact ENNReal.mul_lt_of_lt_div' (hxA.trans_le (min_le_right _ _))

/-! ### Invariance -/

/-- A point of `A` is within every positive distance `δ` of `A` when `d₀` vanishes there. -/
private theorem iInf_lt_of_mem {a : X} (ha : a ∈ A) (h₀ : d₀ a a = 0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    (⨅ b ∈ A, d₀ a b) < δ :=
  (biInf_le _ ha).trans_lt (h₀ ▸ hδ)

/-- If `A` is stable, some solution on `T` starts at each admissible point `a` of `A` at which
`d₀ a a = 0`. -/
theorem IsLyapunovStableSet.exists_of_mem (h : IsLyapunovStableSet sol T X₀ d₀ d A) {a : X}
    (ha : a ∈ A) (haX₀ : a ∈ X₀) (h₀ : d₀ a a = 0) : ∃ u, sol T u ∧ u 0 = a := by
  obtain ⟨δ, hδ, H⟩ := isLyapunovStableSet_iff.mp h 1 one_pos
  exact (H a haX₀ (iInf_lt_of_mem ha h₀ hδ)).1

/-- **Invariance of a stable set.** If `A` is stable, every solution that starts at an admissible
point `a` of `A` with `d₀ a a = 0` stays at distance `0` from `A`. -/
theorem IsLyapunovStableSet.iInf_eq_zero (h : IsLyapunovStableSet sol T X₀ d₀ d A) {a : X}
    (ha : a ∈ A) (haX₀ : a ∈ X₀) (h₀ : d₀ a a = 0) (hI : I ⊆ T) {u : ℝ → X} (hu : sol I u)
    (hu0 : u 0 = a) {t : ℝ} (ht : t ∈ I) : (⨅ b ∈ A, d (u t) b) = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, H⟩ := isLyapunovStableSet_iff.mp h _ (pos_iff_ne_zero.mpr hne)
  exact lt_irrefl _ ((H a haX₀ (iInf_lt_of_mem ha h₀ hδ)).2 I hI u hu hu0 t ht)

/-- **Invariance of a stable set.** For a pseudo-emetric `d`, if `A` is stable, every solution
that starts at an admissible point `a` of `A` with `d₀ a a = 0` takes its values in the closure
of `A`. -/
theorem IsLyapunovStableSet.mem_closure [PseudoEMetricSpace X]
    (h : IsLyapunovStableSet sol T X₀ d₀ edist A) {a : X} (ha : a ∈ A) (haX₀ : a ∈ X₀)
    (h₀ : d₀ a a = 0) (hI : I ⊆ T) {u : ℝ → X} (hu : sol I u) (hu0 : u 0 = a) {t : ℝ}
    (ht : t ∈ I) : u t ∈ closure A := by
  rw [Metric.mem_closure_iff_infEDist_zero, Metric.infEDist]
  exact h.iInf_eq_zero ha haX₀ h₀ hI hu hu0 ht

/-- **Invariance of a stable point.** For an emetric `d`, if `{a}` is stable, `a` is admissible and
`d₀ a a = 0`, every solution that starts at `a` stays at `a`. -/
theorem IsLyapunovStableSet.eq_of_singleton [EMetricSpace X] {a : X}
    (h : IsLyapunovStableSet sol T X₀ d₀ edist {a}) (haX₀ : a ∈ X₀) (h₀ : d₀ a a = 0)
    (hI : I ⊆ T) {u : ℝ → X} (hu : sol I u) (hu0 : u 0 = a) {t : ℝ} (ht : t ∈ I) : u t = a := by
  simpa only [closure_singleton, mem_singleton_iff] using
    h.mem_closure (mem_singleton a) haX₀ h₀ hI hu hu0 ht

/-! ### Symmetries -/

/-- **Orbital stability.** Let a group act on `X` by maps that preserve `X₀`, are isometries for
`d₀` and `d`, and map solutions on each time set `I ⊆ T` to solutions on `I`. Then the orbit of `φ`
is stable exactly when, for every `ε > 0`, there is `δ > 0` such that every `x ∈ X₀` with
`d₀ x φ < δ` is the initial value of some solution on `T`, and every solution on a time set `I ⊆ T`
that starts at `x` stays within `ε` of the orbit. -/
theorem isLyapunovStableSet_orbit_iff {G : Type*} [Group G] [MulAction G X]
    (hX₀ : ∀ g : G, ∀ x ∈ X₀, g • x ∈ X₀) (hd₀ : ∀ (g : G) x y, d₀ (g • x) (g • y) = d₀ x y)
    (hd : ∀ (g : G) x y, d (g • x) (g • y) = d x y)
    (hsol : ∀ g : G, ∀ I ⊆ T, ∀ u, sol I u → sol I fun t ↦ g • u t) (φ : X) :
    IsLyapunovStableSet sol T X₀ d₀ d (MulAction.orbit G φ) ↔
      ∀ ε > (0 : ℝ≥0∞), ∃ δ > (0 : ℝ≥0∞), ∀ x ∈ X₀, d₀ x φ < δ →
        (∃ u, sol T u ∧ u 0 = x) ∧
          ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I,
            (⨅ a ∈ MulAction.orbit G φ, d (u t) a) < ε := by
  rw [isLyapunovStableSet_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, H⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx hxφ ↦
      H x hx ((biInf_le _ (MulAction.mem_orbit_self φ)).trans_lt hxφ)⟩
  · obtain ⟨δ, hδ, H⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx hxA ↦ ?_⟩
    -- Choose a point `g • φ` of the orbit within `δ` of `x`, and move `x` back by `g⁻¹`.
    simp only [iInf_lt_iff] at hxA
    obtain ⟨_, ha, hxa⟩ := hxA
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp ha
    have hxφ : d₀ (g⁻¹ • x) φ < δ := by rwa [← hd₀ g, smul_inv_smul]
    obtain ⟨⟨u, hu, hu0⟩, hall⟩ := H _ (hX₀ g⁻¹ x hx) hxφ
    refine ⟨⟨fun t ↦ g • u t, hsol g T subset_rfl u hu, by simp only [hu0, smul_inv_smul]⟩,
      fun I hI v hv hv0 t ht ↦ ?_⟩
    have hlt := hall I hI (fun t ↦ g⁻¹ • v t) (hsol g⁻¹ I hI v hv) (by simp only [hv0]) t ht
    rwa [MulAction.iInf_orbit_smul fun a _ ↦ hd _ _ a] at hlt

/-! ### Pseudometric spaces -/

section PseudoMetricSpace

variable [PseudoMetricSpace X]

/-- The `ε`–`δ` condition of stability with extended distances agrees with the one with real
distances. The initial distance is `e x` in the first and `r x` in the second. -/
private theorem forall_exists_iInf_edist_lt_iff (hA : A.Nonempty) {e : X → ℝ≥0∞} {r : X → ℝ}
    (her : ∀ x s, e x < ENNReal.ofReal s ↔ r x < s) :
    (∀ ε > (0 : ℝ≥0∞), ∃ δ > (0 : ℝ≥0∞), ∀ x ∈ X₀, e x < δ →
        (∃ u, sol T u ∧ u 0 = x) ∧
          ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I, (⨅ a ∈ A, edist (u t) a) < ε) ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ X₀, r x < δ →
        (∃ u, sol T u ∧ u 0 = x) ∧
          ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I, Metric.infDist (u t) A < ε := by
  have key (y : X) (s : ℝ) : (⨅ a ∈ A, edist y a) < ENNReal.ofReal s ↔ Metric.infDist y A < s := by
    simpa only [Metric.infEDist] using Metric.infEDist_lt_ofReal_iff (x := y) hA
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, H⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨δ', -, hδ', hδ'δ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
    refine ⟨δ', ENNReal.ofReal_pos.mp hδ', fun x hx hxA ↦ ?_⟩
    obtain ⟨hex, hlt⟩ := H x hx (((her x δ').mpr hxA).trans hδ'δ)
    exact ⟨hex, fun I hI u hu hu0 t ht ↦ (key _ _).mp (hlt I hI u hu hu0 t ht)⟩
  · obtain ⟨ε', -, hε', hε'ε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨δ, hδ, H⟩ := h ε' (ENNReal.ofReal_pos.mp hε')
    refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, fun x hx hxA ↦ ?_⟩
    obtain ⟨hex, hlt⟩ := H x hx ((her x δ).mp hxA)
    exact ⟨hex, fun I hI u hu hu0 t ht ↦ ((key _ _).mpr (hlt I hI u hu hu0 t ht)).trans hε'ε⟩

/-- In a pseudometric space, with `edist` as both distances, stability of a nonempty set is the
usual `ε`–`δ` condition with real `ε`, `δ` and `Metric.infDist`. -/
theorem isLyapunovStableSet_edist_iff (hA : A.Nonempty) :
    IsLyapunovStableSet sol T X₀ edist edist A ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ X₀, Metric.infDist x A < δ →
        (∃ u, sol T u ∧ u 0 = x) ∧
          ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I, Metric.infDist (u t) A < ε := by
  rw [isLyapunovStableSet_iff]
  exact forall_exists_iInf_edist_lt_iff hA fun x s ↦ by
    simpa only [Metric.infEDist] using Metric.infEDist_lt_ofReal_iff (x := x) hA

/-- In a pseudometric space, with `edist` as both distances, Lipschitz stability of a nonempty set
is the bound `infDist (u t) A ≤ C * infDist (u 0) A` with real `C`, for solutions that start at
admissible points within a real distance `δ` of `A`. -/
theorem isLipschitzStableSet_edist_iff (hA : A.Nonempty) :
    IsLipschitzStableSet sol T X₀ edist edist A ↔
      ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ X₀, Metric.infDist x A < δ →
        (∃ u, sol T u ∧ u 0 = x) ∧
          ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I,
            Metric.infDist (u t) A ≤ C * Metric.infDist x A := by
  have hdist (y : X) : (⨅ a ∈ A, edist y a) = Metric.infEDist y A := by rw [Metric.infEDist]
  have key (y x : X) (C : ℝ≥0) :
      Metric.infEDist y A ≤ C * Metric.infEDist x A ↔
        Metric.infDist y A ≤ C * Metric.infDist x A := by
    rw [← ENNReal.toReal_le_toReal (Metric.infEDist_ne_top hA)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (Metric.infEDist_ne_top hA)), ENNReal.toReal_mul,
      ENNReal.coe_toReal, Metric.infDist, Metric.infDist]
  simp only [isLipschitzStableSet_iff, hdist]
  refine ⟨fun ⟨C, hC, δ, hδ, H⟩ ↦ ?_, fun ⟨C, hC, δ, hδ, H⟩ ↦ ?_⟩
  · obtain ⟨δ', -, hδ', hδ'δ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
    refine ⟨C, NNReal.coe_pos.mpr hC, δ', ENNReal.ofReal_pos.mp hδ', fun x hx hxA ↦ ?_⟩
    obtain ⟨hex, hle⟩ := H x hx (((Metric.infEDist_lt_ofReal_iff hA).mpr hxA).trans hδ'δ)
    exact ⟨hex, fun I hI u hu hu0 t ht ↦ (key _ _ C).mp (hle I hI u hu hu0 t ht)⟩
  · lift C to ℝ≥0 using hC.le
    refine ⟨C, NNReal.coe_pos.mp hC, ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ,
      fun x hx hxA ↦ ?_⟩
    obtain ⟨hex, hle⟩ := H x hx ((Metric.infEDist_lt_ofReal_iff hA).mp hxA)
    exact ⟨hex, fun I hI u hu hu0 t ht ↦ (key _ _ C).mpr (hle I hI u hu hu0 t ht)⟩

/-- **Orbital stability in a pseudometric space.** Let a group act on `X` by isometries that
preserve `X₀` and map solutions on each time set `I ⊆ T` to solutions on `I`. With `edist` as both
distances, the orbit of `φ` is stable exactly when, for every real `ε > 0`, there is `δ > 0` such
that every `x ∈ X₀` with `dist x φ < δ` is the initial value of some solution on `T`, and every
solution on a time set `I ⊆ T` that starts at `x` stays within `ε` of the orbit. -/
theorem isLyapunovStableSet_orbit_edist_iff {G : Type*} [Group G] [MulAction G X]
    [IsIsometricSMul G X] (hX₀ : ∀ g : G, ∀ x ∈ X₀, g • x ∈ X₀)
    (hsol : ∀ g : G, ∀ I ⊆ T, ∀ u, sol I u → sol I fun t ↦ g • u t) (φ : X) :
    IsLyapunovStableSet sol T X₀ edist edist (MulAction.orbit G φ) ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ X₀, dist x φ < δ →
        (∃ u, sol T u ∧ u 0 = x) ∧
          ∀ I ⊆ T, ∀ u, sol I u → u 0 = x → ∀ t ∈ I,
            Metric.infDist (u t) (MulAction.orbit G φ) < ε := by
  rw [isLyapunovStableSet_orbit_iff hX₀ edist_smul_left edist_smul_left hsol]
  exact forall_exists_iInf_edist_lt_iff (MulAction.nonempty_orbit φ) fun _ _ ↦ edist_lt_ofReal

end PseudoMetricSpace

end TauCeti
