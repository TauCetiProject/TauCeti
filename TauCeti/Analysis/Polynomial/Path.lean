/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Polynomial paths with bounded degree

Each coordinate has degree at most the same natural number. Rescaling the
time parameter preserves this bound. A nonconstant polynomial path
is proper. A path with arbitrarily late bounded returns is constant.

`HasPolynomialTranslates` asks for one degree bound on all two-sided translates
of a path in given coordinates. The proof of minimal algebraic support uses
this bound to test each fixed polynomial equation with the same number of
return times for every translate.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable {ι : Type*} {d : ℕ} {P : ℝ → ι → ℝ}

/-- A path with polynomial coordinates, each of degree at most `d`. -/
structure IsPolynomialPath (d : ℕ) (Q : ℝ → ι → ℝ) : Prop where
  /-- Each coordinate agrees with a polynomial of degree at most `d`. -/
  exists_polynomial (i : ι) : ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = Q t i

/-- Constant coordinates have degree zero. -/
theorem IsPolynomialPath.const (v : ι → ℝ) : IsPolynomialPath 0 (fun _ ↦ v) :=
  ⟨fun i ↦ ⟨C (v i), (natDegree_C _).le, fun _ ↦ eval_C⟩⟩

/-- A polynomial path also satisfies any larger degree bound. -/
theorem IsPolynomialPath.mono {d' : ℕ} (hp : IsPolynomialPath d P) (h : d ≤ d') :
    IsPolynomialPath d' P := by
  refine ⟨fun i ↦ ?_⟩
  obtain ⟨p, hd, he⟩ := hp.exists_polynomial i
  exact ⟨p, hd.trans h, he⟩

/-- A polynomial path is continuous in the product topology. -/
theorem IsPolynomialPath.continuous {f : ℝ → ι → ℝ} (h : IsPolynomialPath d f) :
    Continuous f := by
  apply continuous_pi
  intro i
  obtain ⟨p, _, he⟩ := h.exists_polynomial i
  exact p.continuous.congr he

/-- Rescaling time does not increase the degree. -/
theorem IsPolynomialPath.rescale (hp : IsPolynomialPath d P) (a : ℝ) :
    IsPolynomialPath d (fun t ↦ P (a * t)) := by
  refine ⟨fun j ↦ ?_⟩
  obtain ⟨p, hdeg, h⟩ := hp.exists_polynomial j
  refine ⟨p.comp (C a * X), ?_, fun t ↦ by simp [h]⟩
  exact (natDegree_comp_C_mul_X_le a p).trans hdeg

end TauCeti.Polynomial

namespace TauCeti

variable {G ι : Type*} [Mul G]

/-- One degree bound applies to the coordinates of every two-sided translate of a path. -/
def HasPolynomialTranslates (c : G → ι → ℝ) (u : ℝ → G) : Prop :=
  ∃ d, ∀ a b : G, Polynomial.IsPolynomialPath d (fun t ↦ c (a * u t * b))

/-- It suffices to give a degree bound independent of the two translating elements. -/
theorem hasPolynomialTranslates_iff {c : G → ι → ℝ} {u : ℝ → G} :
    HasPolynomialTranslates c u ↔
      ∃ d, ∀ a b : G, Polynomial.IsPolynomialPath d (fun t ↦ c (a * u t * b)) := Iff.rfl

end TauCeti

open Filter Set Topology TauCeti.Polynomial

section

variable {ι : Type*} [Fintype ι] {d : ℕ} {Q : ℝ → ι → ℝ}

namespace TauCeti.Polynomial.IsPolynomialPath

omit [Fintype ι] in
/-- Two distinct values detect a coordinate of positive degree. -/
theorem exists_positive_degree {s t : ℝ} (hQ : IsPolynomialPath d Q) (hst : Q s ≠ Q t) :
    ∃ (i : ι) (p : ℝ[X]), 0 < p.degree ∧ ∀ x, p.eval x = Q x i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
  obtain ⟨p, _, hp⟩ := hQ.exists_polynomial i
  refine ⟨i, p, ?_, hp⟩
  by_contra! h
  apply hi
  rw [← hp, ← hp, eq_C_of_degree_le_zero h, eval_C, eval_C]

/-- A nonconstant polynomial path diverges along every sequence whose
absolute times tend to infinity. -/
theorem tendsto_norm_of_ne {s t : ℝ} (hQ : IsPolynomialPath d Q) (hst : Q s ≠ Q t)
    {α : Type*} {l : Filter α} {z : α → ℝ}
    (hz : Tendsto (fun x ↦ ‖z x‖) l atTop) :
    Tendsto (fun x ↦ ‖Q (z x)‖) l atTop := by
  obtain ⟨i, p, hp, he⟩ := hQ.exists_positive_degree hst
  apply tendsto_atTop_mono _ (p.tendsto_norm_atTop hp hz)
  intro x
  rw [he]
  exact norm_le_pi_norm _ _

/-- Arbitrarily late bounded returns force all values to agree. -/
theorem eq_of_frequently_bounded (hQ : IsPolynomialPath d Q) {R : ℝ}
    (hb : ∃ᶠ t in atTop, ‖Q t‖ ≤ R) (s t : ℝ) : Q s = Q t := by
  by_contra h
  have hd := hQ.tendsto_norm_of_ne h (z := id) tendsto_norm_atTop_atTop
  obtain ⟨x, hx, hx'⟩ := (hb.and_eventually (hd.eventually_gt_atTop R)).exists
  exact hx.not_gt hx'

omit [Fintype ι] in
/-- A nonzero period of a polynomial path forces all values to agree. -/
theorem eq_of_periodic (hQ : IsPolynomialPath d Q) {r : ℝ} (hr : r ≠ 0)
    (hper : Function.Periodic Q r) (s t : ℝ) : Q s = Q t := by
  funext i
  obtain ⟨p, _, hp⟩ := hQ.exists_polynomial i
  have he : p = C (Q 0 i) := by
    apply eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun n : ℕ ↦ (n : ℝ) * r) :=
      fun _ _ h ↦ Nat.cast_injective (mul_right_cancel₀ hr h)
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨n, rfl⟩
    rw [Set.mem_ofPred_eq]
    have h := hper.nat_mul n 0
    rw [zero_add] at h
    rw [hp, h, eval_C]
  rw [← hp, ← hp, he, eval_C, eval_C]

omit [Fintype ι] in
/-- A nonconstant polynomial coordinate makes the entire map proper. -/
theorem isProperMap_of_ne {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {u : ℝ → Y} {F : Y → ι → ℝ} (hQ : IsPolynomialPath d (F ∘ u))
    (hu : Continuous u) (hF : Continuous F) {s t : ℝ} (hst : F (u s) ≠ F (u t)) :
    IsProperMap u := by
  obtain ⟨i, p, hp, he⟩ := hQ.exists_positive_degree (s := s) (t := t) hst
  apply isProperMap_of_comp_of_t2 hu ((continuous_apply i).comp hF)
  have eq : ((fun v : ι → ℝ ↦ v i) ∘ F) ∘ u = fun x ↦ p.eval x := (_root_.funext he).symm
  rw [eq]
  exact p.isProperMap_eval hp

omit [Fintype ι] in
/-- Polynomial coordinates in an injective representation suffice to prove
that a trajectory has closed image. -/
theorem isClosedMap_of_injective {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {u : ℝ → Y} {F : Y → ι → ℝ} (hQ : IsPolynomialPath d (F ∘ u))
    (hu : Continuous u) (hF : Continuous F) (hi : Function.Injective F) : IsClosedMap u := by
  by_cases h : ∃ s, u s ≠ u 0
  · obtain ⟨s, hs⟩ := h
    exact (hQ.isProperMap_of_ne hu hF (s := s) (t := 0) (hi.ne hs)).isClosedMap
  push Not at h
  rw [show u = fun _ ↦ u 0 from _root_.funext h]
  exact isClosedMap_const

omit [Fintype ι] in
/-- Every polynomial path has closed image, including the constant case. -/
theorem isClosedMap (hQ : IsPolynomialPath d Q) : IsClosedMap Q :=
  isClosedMap_of_injective (F := id) hQ hQ.continuous continuous_id Function.injective_id

end TauCeti.Polynomial.IsPolynomialPath

end
