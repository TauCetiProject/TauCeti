/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Matrix.Flow
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates

/-!
# Bounded returns of unipotent trajectories

A nonconstant polynomial path leaves every bounded set in both time directions.
Thus a return to a bounded set at arbitrarily large times forces the trajectory
to be constant.
-/

public section

open Filter Polynomial Set Topology TauCeti.Polynomial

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
    change p.eval _ = _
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

namespace Polynomial

variable [DecidableEq ι] {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {u : ℝ → G}

omit [TopologicalSpace G] in
private theorem injective_entries (hi : Function.Injective ρ) :
    Function.Injective (fun g ↦ Function.uncurry (ρ g : Matrix ι ι ℝ)) := by
  intro a b h
  apply hi
  apply Units.ext
  exact Matrix.ext fun i j ↦ congrFun h (i, j)

private theorem continuous_entries (hρ : Continuous ρ) :
    Continuous (fun g ↦ Function.uncurry (ρ g : Matrix ι ι ℝ)) := by
  apply continuous_pi
  rintro ⟨i, j⟩
  exact (Units.continuous_val.comp hρ).matrix_elem i j

variable (hρ : Continuous ρ) (hc : Continuous u)
  (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s) : Matrix ι ι ℝ) - 1))

omit [TopologicalSpace G] in
include hm in
private theorem flow_zero : u 0 = 1 :=
  mul_left_cancel (a := u 0) (by rw [← hm, add_zero, mul_one])

include hρ hc hm hn

/-- Arbitrarily late bounded returns of a linear orbit imply that the vector
is fixed by the entire flow. -/
theorem fixed_of_frequently_bounded_unipotent {v : ι → ℝ} {R : ℝ}
    (hb : ∃ᶠ t in atTop, ‖(ρ (u t) : Matrix ι ι ℝ).mulVec v‖ ≤ R) (s : ℝ) :
    (ρ (u s) : Matrix ι ι ℝ).mulVec v = v := by
  have hp := isPolynomialPath_matrixCoordinates_of_unipotent_flow (hρ.comp hc) hm hn
  simp only [TauCeti.matrixCoordinates_def] at hp
  have he :=
    (hp.mulVec (M := fun t ↦ (ρ (u t)).val) v).eq_of_frequently_bounded hb s 0
  simpa [flow_zero hm] using he

/-- A one-parameter unipotent group has closed linear orbits. -/
theorem isClosed_range_unipotent_mulVec (v : ι → ℝ) :
    IsClosed (range (fun t ↦ (ρ (u t) : Matrix ι ι ℝ).mulVec v)) := by
  have hp := isPolynomialPath_matrixCoordinates_of_unipotent_flow (hρ.comp hc) hm hn
  simp only [TauCeti.matrixCoordinates_def] at hp
  exact (hp.mulVec (M := fun t ↦ (ρ (u t)).val) v).isClosedMap.isClosed_range

/-- A matrix whose conjugates return to a bounded set at arbitrarily large
times commutes with the flow. The norm is the maximum of the absolute entries. -/
theorem commute_of_frequently_bounded_conj_matrix {B : Matrix ι ι ℝ} {R : ℝ}
    (hb : ∃ᶠ t in atTop,
      ‖Function.uncurry ((ρ (u t) : Matrix ι ι ℝ) * B * (ρ (u (-t)) : Matrix ι ι ℝ))‖ ≤ R)
    (s : ℝ) : Commute (ρ (u s) : Matrix ι ι ℝ) B := by
  have hp := isPolynomialPath_uncurry_conj_of_unipotent_flow (hρ.comp hc) hm hn B
  have he := hp.eq_of_frequently_bounded hb s 0
  have hh : (ρ (u s) : Matrix ι ι ℝ) * B * (ρ (u (-s)) : Matrix ι ι ℝ) = B := by
    ext i j
    simpa [flow_zero hm, Function.uncurry] using congrFun he (i, j)
  have hi : (ρ (u (-s)) : Matrix ι ι ℝ) * (ρ (u s) : Matrix ι ι ℝ) = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, ← map_mul, ← hm, neg_add_cancel, flow_zero hm, map_one]
    rfl
  calc
    _ = (ρ (u s) : Matrix ι ι ℝ) * B *
        ((ρ (u (-s)) : Matrix ι ι ℝ) * (ρ (u s) : Matrix ι ι ℝ)) := by rw [hi, mul_one]
    _ = _ := by rw [← mul_assoc, hh]

variable (hi : Function.Injective ρ)
include hi

/-- If conjugates of a group element return to a fixed compact set at
arbitrarily large times then the element centralizes the whole flow. -/
theorem commute_of_frequently_mem_compact_conj {g : G} {K : Set G} (hK : IsCompact K)
    (hb : ∃ᶠ t in atTop, u t * g * (u t)⁻¹ ∈ K) (s : ℝ) : Commute (u s) g := by
  obtain ⟨R, hR⟩ := hK.bddAbove_image (continuous_entries hρ).norm.continuousOn
  have hp := isPolynomialPath_matrixCoordinates_conj_of_unipotent_flow (hρ.comp hc) hm hn g
  simp only [TauCeti.matrixCoordinates_def] at hp
  have he := hp.eq_of_frequently_bounded (R := R)
    (hb.mono fun t ht ↦ hR (mem_image_of_mem _ ht)) s 0
  have hh := injective_entries hi he
  rw [flow_zero hm, one_mul, inv_one, mul_one] at hh
  exact mul_inv_eq_iff_eq_mul.mp hh

/-- Nontrivial unipotent flows have no nonzero periods in the ambient group. -/
theorem injective_of_unipotent (hne : ∃ t, u t ≠ 1) : Function.Injective u := by
  obtain ⟨t, ht⟩ := hne
  intro a b he
  by_contra hne
  have hp : Function.Periodic u (a - b) := by
    intro s
    rw [hm]
    have h : u (a - b) = 1 := by
      apply mul_right_cancel (b := u b)
      rw [← hm, sub_add_cancel, one_mul, he]
    rw [h, mul_one]
  have hq := isPolynomialPath_matrixCoordinates_of_unipotent_flow (hρ.comp hc) hm hn
  simp only [TauCeti.matrixCoordinates_def] at hq
  apply ht
  rw [← flow_zero hm]
  apply injective_entries hi
  exact hq.eq_of_periodic (sub_ne_zero.mpr hne)
    (fun s ↦ congrArg (fun g ↦ Function.uncurry (ρ g : Matrix ι ι ℝ)) (hp s)) t 0

/-- Conjugation by a one-parameter unipotent group has closed orbits
in the ambient group. -/
theorem isClosed_range_unipotent_conj [T2Space G] [IsTopologicalGroup G] (g : G) :
    IsClosed (range (fun t ↦ u t * g * (u t)⁻¹)) := by
  apply IsClosedMap.isClosed_range
  apply IsPolynomialPath.isClosedMap_of_injective
    (d := 2 * (Fintype.card ι - 1)) _ (by fun_prop) (continuous_entries hρ)
    (injective_entries hi)
  simpa only [TauCeti.matrixCoordinates_def, Function.comp_def] using
    isPolynomialPath_matrixCoordinates_conj_of_unipotent_flow (hρ.comp hc) hm hn g

/-- A nontrivial unipotent parameter is a closed embedding into the group.
This only requires continuity and injectivity of the representation. -/
theorem isClosedEmbedding_of_unipotent [T2Space G] (hne : ∃ t, u t ≠ 1) :
    IsClosedEmbedding u := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap hc
    (injective_of_unipotent hρ hc hm hn hi hne)
  obtain ⟨s, hs⟩ := hne
  have hp := isPolynomialPath_matrixCoordinates_of_unipotent_flow (hρ.comp hc) hm hn
  simp only [TauCeti.matrixCoordinates_def] at hp
  apply IsProperMap.isClosedMap
  apply IsPolynomialPath.isProperMap_of_ne (u := u)
    (F := fun g ↦ Function.uncurry (ρ g : Matrix ι ι ℝ)) (s := s) (t := 0) hp hc
    (continuous_entries hρ)
  rw [flow_zero hm]
  exact (injective_entries hi).ne hs

/-- The range is closed also when the flow is trivial. -/
theorem isClosed_range_of_unipotent [T2Space G] : IsClosed (range u) := by
  by_cases hne : ∃ t, u t ≠ 1
  · exact (isClosedEmbedding_of_unipotent hρ hc hm hn hi hne).isClosed_range
  push Not at hne
  have he : u = fun _ ↦ 1 := _root_.funext hne
  rw [he, range_const]
  exact isClosed_singleton

end Polynomial
