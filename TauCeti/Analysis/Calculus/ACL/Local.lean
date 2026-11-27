/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ACL.Fubini
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Topology.UnitInterval

/-!
# Locality of `ACL` and `ACL^p` maps

A map which is `ACL` near every point of a set `Ω ⊆ ℝⁿ` is `ACL` on `Ω`
(`TauCeti.isACLOn_of_forall_exists_isOpen`), and likewise for `ACL^p`
(`TauCeti.isACLpOn_of_forall_exists_isOpen`). Together with `TauCeti.IsACLOn.mono`, this is the
locality of QuasiregularMaps §5.1.

The proof for a closed box `Q = Π_j [a_j, b_j] ⊆ Ω` and a direction `i` cuts `Q` into a grid of
`Nᵐ` congruent boxes, fine enough (by the Lebesgue number lemma) that each lies in an open set on
which the map is `ACL`. On each grid box the line functions are absolutely continuous on its
`i`-th edge through almost every point. The line function through a point depends only on the
coordinates other than the `i`-th, so by Fubini over the common face
(`TauCeti.ae_restrict_coordinateBox_iff_ae_face`) the same holds through almost every point of
each grid box in the same column. Gluing the `N` edges of a column
(`AbsolutelyContinuousOnInterval.of_subdivision`) gives absolute continuity on `[aᵢ, bᵢ]`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace TauCeti

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- A point of `[a, b]` lies in one of the `N` cells `[a + m w, a + (m + 1) w]`, `w = (b - a) / N`,
of the uniform subdivision. -/
private theorem exists_mem_Icc_grid {a b t : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (ht : t ∈ Icc a b) :
    ∃ m : Fin N, t ∈ Icc (a + m * ((b - a) / N)) (a + (m + 1) * ((b - a) / N)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hw : 0 ≤ (b - a) / N := div_nonneg hba.le (Nat.cast_nonneg N)
  -- The cell of `t` is the arc of the unit interval containing `(t - a) / (b - a)`.
  let s : unitInterval := ⟨(t - a) / (b - a), div_nonneg (sub_nonneg.2 ht.1) hba.le,
    (div_le_one hba).2 (by linarith [ht.2])⟩
  have hs : (N : ℝ) * s * ((b - a) / N) = t - a := by
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    simp only [s]
    field_simp
  refine ⟨⟨unitInterval.arcIndex N s, unitInterval.arcIndex_lt hN s⟩, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (unitInterval.arcIndex_le_mul N s) hw]
  · linarith [mul_le_mul_of_nonneg_right (unitInterval.mul_le_arcIndex_add_one hN s) hw]

/-- **Fubini across a common face.** Two boxes with the same sides in every direction but the
`i`-th have, for a property `P` depending only on the coordinates other than the `i`-th, the same
almost-everywhere statements. -/
private theorem ae_restrict_coordinateBox_iff_of_face {a b a' b' : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} (hab : a i < b i) (hab' : a' i < b' i) (ha : ∀ j ≠ i, a' j = a j)
    (hb : ∀ j ≠ i, b' j = b j) {P : EuclideanSpace ℝ (Fin (n + 1)) → Prop}
    (hP : ∀ x (t : ℝ), P (x + (t - x i) • EuclideanSpace.single i 1) ↔ P x) :
    (∀ᵐ x ∂volume.restrict (coordinateBox a b), P x) ↔
      ∀ᵐ x ∂volume.restrict (coordinateBox a' b'), P x := by
  rw [ae_restrict_coordinateBox_iff_ae_face hab hP 0,
    ae_restrict_coordinateBox_iff_ae_face hab' hP 0]
  have h₁ : (fun k ↦ a' (i.succAbove k)) = fun k ↦ a (i.succAbove k) :=
    funext fun k ↦ ha _ (Fin.succAbove_ne i k)
  have h₂ : (fun k ↦ b' (i.succAbove k)) = fun k ↦ b (i.succAbove k) :=
    funext fun k ↦ hb _ (Fin.succAbove_ne i k)
  rw [h₁, h₂]

/-- **A fine grid.** If every point of a closed box `Q = Π_j [a_j, b_j]` has an open neighbourhood
on which `u` is `ACL`, then for some `N > 0` each cell `Π_j [a_j + β_j w_j, a_j + (β_j + 1) w_j]`,
`w_j = (b_j - a_j) / N`, `β_j < N`, of the uniform grid lies in a set on which `u` is `ACL`. -/
private theorem exists_grid_of_forall_exists_isOpen {u : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {a b : Fin (n + 1) → ℝ} (hab : ∀ j, a j < b j)
    (h : ∀ x ∈ coordinateBox a b, ∃ U, IsOpen U ∧ x ∈ U ∧ IsACLOn u U) :
    ∃ N : ℕ, 0 < N ∧ ∀ β : Fin (n + 1) → ℕ, (∀ j, β j < N) → ∃ V, IsACLOn u V ∧
      coordinateBox (fun j ↦ a j + β j * ((b j - a j) / N))
        (fun j ↦ a j + (β j + 1) * ((b j - a j) / N)) ⊆ V := by
  choose! U hUo hxU hU using h
  let e := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  have hQ : coordinateBox a b = e ⁻¹' Icc a b := coordinateBox_eq_preimage_Icc a b
  -- A Lebesgue number for the cover of `Icc a b` by the sets `U`, in the sup metric.
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc : IsCompact (Icc a b))
    (c := fun x : coordinateBox a b ↦ e.symm ⁻¹' U x)
    (fun x ↦ (hUo x x.property).preimage e.symm.continuous) (fun y hy ↦ by
      have hy' : e.symm y ∈ coordinateBox a b := by rw [hQ]; simpa using hy
      exact mem_iUnion.2 ⟨⟨e.symm y, hy'⟩, hxU _ hy'⟩)
  -- `N` cells in each direction, of width `w j < δ`.
  have hsum : 0 < ∑ j, (b j - a j) :=
    Finset.sum_pos (fun j _ ↦ sub_pos.2 (hab j)) Finset.univ_nonempty
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ j, (b j - a j)) / δ)
  have hN0 : 0 < N := by exact_mod_cast (div_pos hsum hδ).trans hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  refine ⟨N, hN0, fun β hβ ↦ ?_⟩
  have hw (j : Fin (n + 1)) : 0 < (b j - a j) / N := div_pos (sub_pos.2 (hab j)) hN'
  have hwδ (j : Fin (n + 1)) : (b j - a j) / N < δ := by
    rw [div_lt_iff₀ hN']
    rw [div_lt_iff₀ hδ] at hN
    have : b j - a j ≤ ∑ j, (b j - a j) :=
      Finset.single_le_sum (fun j _ ↦ (sub_pos.2 (hab j)).le) (Finset.mem_univ j)
    linarith
  have hlo_mem : (fun j ↦ a j + β j * ((b j - a j) / N)) ∈ Icc a b := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · nlinarith [hw j, (Nat.cast_nonneg (β j) : (0 : ℝ) ≤ β j)]
    · have hβj : (β j : ℝ) + 1 ≤ N := by exact_mod_cast hβ j
      have hNw : (N : ℝ) * ((b j - a j) / N) = b j - a j := by field_simp
      have : (β j : ℝ) * ((b j - a j) / N) ≤ N * ((b j - a j) / N) - (b j - a j) / N := by
        nlinarith [hw j]
      linarith [hw j]
  obtain ⟨x, hx⟩ := hball _ hlo_mem
  refine ⟨U x, hU x x.property, fun z hz ↦ ?_⟩
  have hz' : e z ∈ ball (fun j ↦ a j + β j * ((b j - a j) / N)) δ := by
    rw [mem_ball, dist_pi_lt_iff hδ]
    intro j
    have := mem_coordinateBox.1 hz j
    change dist (z j) _ < δ
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [hwδ j, this.1, this.2]
  simpa using hx hz'

/-- **Locality of the line condition.** If every point of a closed box `Q = Π_j [a_j, b_j]` has an
open neighbourhood on which `u` is `ACL`, then, in each direction `i`, the line function of `u`
is absolutely continuous on `[aᵢ, bᵢ]` through almost every point of `Q`. -/
theorem ae_absolutelyContinuousOnInterval_lineFunction_of_forall_exists_isOpen
    {u : EuclideanSpace ℝ (Fin (n + 1)) → F} {a b : Fin (n + 1) → ℝ} (hab : ∀ j, a j < b j)
    (h : ∀ x ∈ coordinateBox a b, ∃ U, IsOpen U ∧ x ∈ U ∧ IsACLOn u U) (i : Fin (n + 1)) :
    ∀ᵐ x ∂volume.restrict (coordinateBox a b),
      AbsolutelyContinuousOnInterval (lineFunction u x i) (a i) (b i) := by
  classical
  obtain ⟨N, hN0, hcell⟩ := exists_grid_of_forall_exists_isOpen hab h
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set w : Fin (n + 1) → ℝ := fun j ↦ (b j - a j) / N with hw_def
  set lo : (Fin (n + 1) → ℕ) → Fin (n + 1) → ℝ := fun β j ↦ a j + β j * w j with hlo
  set hi : (Fin (n + 1) → ℕ) → Fin (n + 1) → ℝ := fun β j ↦ a j + (β j + 1) * w j with hhi
  have hlohi (β : Fin (n + 1) → ℕ) (j : Fin (n + 1)) : lo β j < hi β j := by
    simp only [hlo, hhi]
    linarith [div_pos (sub_pos.2 (hab j)) hN']
  -- On each cell, the line functions are absolutely continuous along the `i`-th edges of all the
  -- cells of its column, by Fubini across their common face.
  have hcol (β : Fin (n + 1) → ℕ) (hβ : ∀ j, β j < N) (m : Fin N) :
      ∀ᵐ x ∂volume.restrict (coordinateBox (lo β) (hi β)),
        AbsolutelyContinuousOnInterval (lineFunction u x i) (a i + (m : ℕ) * w i)
          (a i + ((m : ℕ) + 1) * w i) := by
    set α := Function.update β i (m : ℕ)
    have hα (j : Fin (n + 1)) : α j < N := by
      rcases eq_or_ne j i with rfl | hj
      · simp [α]
      · simp [α, hj, hβ j]
    obtain ⟨V, hV, hαV⟩ := hcell α hα
    have h := hV.ae_absolutelyContinuousOnInterval (lo α) (hi α) (hlohi α) hαV i
    refine (ae_restrict_coordinateBox_iff_of_face (hlohi α i) (hlohi β i) (fun j hj ↦ ?_)
      (fun j hj ↦ ?_) (fun x t ↦ by rw [lineFunction_add_smul_single])).1 ?_
    · simp [hlo, α, hj]
    · simp [hhi, α, hj]
    · simpa [hlo, hhi, α] using h
  -- Gluing the `N` edges of a column gives absolute continuity on `[aᵢ, bᵢ]`.
  have hcell_ae (β : Fin (n + 1) → Fin N) :
      ∀ᵐ x ∂volume.restrict (coordinateBox (lo fun j ↦ β j) (hi fun j ↦ β j)),
        AbsolutelyContinuousOnInterval (lineFunction u x i) (a i) (b i) := by
    filter_upwards [ae_all_iff.2 (hcol (fun j ↦ β j) (fun j ↦ (β j).isLt))] with x hx
    have hsub := AbsolutelyContinuousOnInterval.of_subdivision
      (s := fun m : Fin (N + 1) ↦ a i + (m : ℕ) * w i) (γ := lineFunction u x i) (fun m ↦ by
        simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hx m)
    have hb : a i + (N : ℝ) * w i = b i := by simp only [hw_def]; field_simp; ring
    simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Fin.val_last, hb] using hsub
  -- The grid cells cover the box.
  have hcover : coordinateBox a b ⊆
      ⋃ β : Fin (n + 1) → Fin N, coordinateBox (lo fun j ↦ β j) (hi fun j ↦ β j) := by
    intro x hx
    choose β hβ using fun j ↦ exists_mem_Icc_grid (hab j) hN0 (mem_coordinateBox.1 hx j)
    exact mem_iUnion.2 ⟨β, mem_coordinateBox.2 fun j ↦ by simpa [hlo, hhi, hw_def] using hβ j⟩
  exact ae_restrict_of_ae_restrict_of_subset hcover ((ae_restrict_iUnion_iff _ _).2 hcell_ae)

/-- **Locality of `ACL`.** If every point of `Ω ⊆ ℝⁿ` has an open neighbourhood on which `u` is
`ACL`, then `u` is `ACL` on `Ω`. -/
theorem isACLOn_of_forall_exists_isOpen {u : EuclideanSpace ℝ (Fin n) → F}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : ∀ x ∈ Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ IsACLOn u U) :
    IsACLOn u Ω where
  continuousOn x hx := by
    obtain ⟨U, hUo, hxU, hU⟩ := h x hx
    exact (hU.continuousOn.continuousAt (hUo.mem_nhds hxU)).continuousWithinAt
  ae_absolutelyContinuousOnInterval a b hab hQ i := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      exact ae_absolutelyContinuousOnInterval_lineFunction_of_forall_exists_isOpen hab
        (fun x hx ↦ h x (hQ hx)) i

/-- **Locality of `ACL^p`.** If every point of `Ω ⊆ ℝⁿ` has an open neighbourhood on which `u` is
`ACL^p`, then `u` is `ACL^p` on `Ω`. -/
theorem isACLpOn_of_forall_exists_isOpen [NormedSpace ℝ F] {u : EuclideanSpace ℝ (Fin n) → F}
    {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : ∀ x ∈ Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ IsACLpOn u p U) : IsACLpOn u p Ω where
  isACLOn := isACLOn_of_forall_exists_isOpen fun x hx ↦
    (h x hx).imp fun _ hU ↦ ⟨hU.1, hU.2.1, hU.2.2.isACLOn⟩
  memLp_formalDeriv K hKΩ hK := hK.memLp_restrict_of_forall_nhdsWithin fun x hx ↦ by
    obtain ⟨U, hUo, hxU, hU⟩ := h x (hKΩ hx)
    obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hxU)
    exact ⟨K ∩ closedBall x r, inter_mem_nhdsWithin K (closedBall_mem_nhds x hr),
      hU.memLp_formalDeriv _ (inter_subset_right.trans hrU) (hK.inter_right isClosed_closedBall)⟩

end TauCeti
