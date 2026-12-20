/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LocalLattice.Commuting
public import TauCeti.NumberTheory.Height.LocalLattice.PolynomialPath
public import TauCeti.MeasureTheory.Polynomial.Norm

/-!
# Nondivergence for vectors that commute with every short vector

At a marked time, a short vector cannot commute with the entire flag.
Inside a flag element every vector does commute with the whole flag.
This gives a lower length bound there. By the determinant estimate,
a bounded set of short vectors then spans each flag element. A vector
that commutes with all those short vectors commutes with the flag.

## References

The choice of heights controls the lengths of vectors that commute with all short vectors.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Module Submodule MeasureTheory
open scoped ENNReal

namespace TauCeti.Polynomial.LocalLattice.Family

open TauCeti.Polynomial

variable {ι : Type*} [Fintype ι] {A : Family ι}
  {F : Submodule ℝ (ι → ℝ) → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ}
  {Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {δ ε t : ℝ} {x : ι → ℝ}

/-- If the family can be marked within the centralizer of a nonzero
vector, that vector has a lower length bound. -/
theorem norm_ge_of_marked_centralizer [LinearOrder ι] (hδ : δ ∈ Ioo 0 1)
    (hF : ∀ W ∈ A.subspaces, IsHeight A.vectors W (F W))
    (hx : x ∈ A.vectors) (hne : x ≠ 0)
    (h : TauCeti.IsMarked {W ∈ A.subspaces | W ≤ A.centralizer x}
      (fun W u ↦ F W (Q u)) δ 1 t) :
    δ / (2 * (Fintype.card ι + 1 : ℝ)) ≤ ‖Q t x‖ := by
  by_contra! hsmall
  have hm := (lt_div_iff₀ (by positivity)).mp hsmall
  have h1 : ℝ ∙ x ≤ A.centralizer x := (span_singleton_le_iff_mem _ _).mpr (A.refl x)
  have hl := A.mem_line hx hne
  have hs : F (ℝ ∙ x) (Q t) < δ := by
    apply ((hF _ hl).line_le hx hne _).trans_lt
    apply lt_of_le_of_lt _ hm
    rw [← mul_assoc, mul_comm ‖Q t x‖]
    exact le_mul_of_one_le_right (by positivity) (by simp)
  refine hs.not_ge (h.le_of_sup hδ.2.le (j := ℝ ∙ x) ⟨hl, h1⟩ ?_)
  rintro W ⟨hW, hc⟩ hFW hn
  have hu := A.mem_sup_line hW hx hc hn
  refine ⟨⟨hu, sup_le hc h1⟩, ?_⟩
  apply ((hF _ hW).sup_line_le (hF _ hu) hx hn _).trans_lt
  apply lt_of_le_of_lt _ hm
  rw [← mul_assoc, mul_comm ‖Q t x‖ (2 * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_right (norm_nonneg _) hFW.2

/-- A single cutoff for the short vectors suffices for all marked flags
in a fixed dimension. -/
theorem exists_bound_of_marked (ι : Type*) [Fintype ι] [LinearOrder ι] (hδ : δ ∈ Ioo 0 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (A : Family ι)
      (F : Submodule ℝ (ι → ℝ) → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ)
      (Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (t : ℝ), Function.Injective (Q t) →
      (∀ W ∈ A.subspaces, IsHeight A.vectors W (F W)) →
      TauCeti.IsMarked A.subspaces (fun W u ↦ F W (Q u)) δ 1 t →
      ∀ x ∈ A.vectors, x ≠ 0 → (∀ y ∈ A.vectors, ‖Q t y‖ ≤ M → y ∈ A.centralizer x) →
        δ / (2 * (Fintype.card ι + 1 : ℝ)) ≤ ‖Q t x‖ := by
  have hpos := hδ.1
  obtain ⟨M, hM, hh⟩ := exists_bound_on_generators ι
    (show 0 < δ / (2 * (Fintype.card ι + 1 : ℝ)) by positivity)
  refine ⟨M, hM, ?_⟩
  intro A F Q t hi hF hmark x hx hne hx'
  obtain ⟨C, hs, hc, hC, hlarge⟩ := TauCeti.isMarked_iff.mp hmark
  have hbound (y : ι → ℝ) (hy : y ∈ A.vectors) (hne' : y ≠ 0)
      (hcent : ∀ W ∈ C, W ≤ A.centralizer y) :
      δ / (2 * (Fintype.card ι + 1 : ℝ)) ≤ ‖Q t y‖ := by
    apply norm_ge_of_marked_centralizer (Q := Q) (t := t) hδ hF hy hne'
    apply TauCeti.isMarked_iff.mpr
    exact ⟨C, fun W hW ↦ ⟨hs hW, hcent W hW⟩, hc, hC, fun U hu ↦ hlarge U hu.1⟩
  apply hbound x hx hne
  intro W hW
  apply hh A W (hs hW) (F W) (hF W (hs hW)) (Q t) hi (hC W hW).2
  · intro y hy hyW hne'
    apply hbound y hy hne'
    intro U hU
    rcases hc.total hU hW with hle | hle
    · exact hle.trans ((A.mem_subspaces_iff.mp (hs hW)).1 y hyW)
    exact (A.mem_subspaces_iff.mp (hs hU)).1 y (hle hyW)
  exact fun y hy _ ↦ hx' y hy

/-- The measure of times with an exceptionally short vector commuting
with all the short vectors is small. The first length bound is normalized
to depend on the dimension alone. -/
theorem exists_normalized_bound (ι : Type*) [Fintype ι] (d : ℕ) (hε : 0 < ε) :
    ∃ α M : ℝ, 0 < α ∧ 0 < M ∧ ∀ (A : Family ι) (Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      (∀ t, Function.Injective (Q t)) → (∀ x, IsPolynomialPath d (fun t ↦ Q t x)) →
      ∀ {a b : ℝ}, a < b →
      (∃ s ∈ Icc a b, ∀ x ∈ A.vectors, x ≠ 0 → (Fintype.card ι + 1 : ℝ) ≤ ‖Q s x‖) →
      volume {t ∈ Icc a b | ∃ x ∈ A.vectors, x ≠ 0 ∧ ‖Q t x‖ < α ∧
        ∀ y ∈ A.vectors, ‖Q t y‖ ≤ M → y ∈ A.centralizer x} ≤
        ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨δ, hδ, hu⟩ := (uniformSublevelBounds_isPolynomialNorm
    (Fintype.card ι * d)).exists_unmarked_bound (Fintype.card ι) hε zero_lt_one
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨M, hm, hh⟩ := exists_bound_of_marked ι hδ
  have hd := hδ.1
  refine ⟨δ / (2 * (Fintype.card ι + 1 : ℝ)), M, by positivity, hm, ?_⟩
  rintro A Q hi hQ a b hab ⟨s, hs, h⟩
  obtain ⟨F, hF⟩ := A.exists_heights (hi s) h
  apply (measure_mono _).trans (hu A.subspaces (fun W t ↦ F W (Q t)) A.chainHeight_subspaces_le
    (fun W hW ↦ (hF W hW).1.isPolynomialNorm hQ) hab (fun W hW ↦ ⟨s, hs, (hF W hW).2⟩))
  rintro t ⟨ht, x, hx, hne, hsmall, hc⟩
  exact ⟨ht, fun hmark ↦ hsmall.not_ge
    (hh A F Q t (hi t) (fun W hW ↦ (hF W hW).1) hmark x hx hne hc)⟩

/-- The same estimate for any positive initial length bound and any
positive radius for the commutation condition. -/
theorem exists_central_bound (ι : Type*) [Fintype ι] (d : ℕ) {r R : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hR : 0 < R) :
    ∃ α : ℝ, 0 < α ∧ ∀ (A : Family ι) (Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      (∀ t, Function.Injective (Q t)) → (∀ x, IsPolynomialPath d (fun t ↦ Q t x)) →
      ∀ {a b : ℝ}, a < b →
      (∃ s ∈ Icc a b, ∀ x ∈ A.vectors, x ≠ 0 → r ≤ ‖Q s x‖) →
      volume {t ∈ Icc a b | ∃ x ∈ A.vectors, x ≠ 0 ∧ ‖Q t x‖ < α ∧
        ∀ y ∈ A.vectors, ‖Q t y‖ ≤ R → y ∈ A.centralizer x} ≤
        ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨α, M, ha, -, hh⟩ := exists_normalized_bound ι d hε
  let c := max ((Fintype.card ι + 1 : ℝ) / r) (M / R)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨α / c, by positivity, ?_⟩
  rintro A Q hi hQ a b hab ⟨s, hs, hs'⟩
  let P (t : ℝ) := c • Q t
  have hP (t) : Function.Injective (P t) := (smul_right_injective _ hc.ne').comp (hi t)
  have hp (x) : IsPolynomialPath d (fun t ↦ P t x) := by
    simpa only [P, LinearMap.smul_apply, map_smul] using hQ (c • x)
  have he (t x) : ‖P t x‖ = c * ‖Q t x‖ := by
    simp only [P, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
  have hb (x) (hx : x ∈ A.vectors) (hne : x ≠ 0) :
      (Fintype.card ι + 1 : ℝ) ≤ ‖P s x‖ := by
    rw [he]
    exact ((div_le_iff₀ hr).mp (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_left (hs' x hx hne) hc.le)
  apply (measure_mono _).trans (hh A P hP hp hab ⟨s, hs, hb⟩)
  rintro t ⟨ht, x, hx, hne, hsmall, hcomm⟩
  refine ⟨ht, x, hx, hne, ?_, ?_⟩
  · rw [he, mul_comm]
    exact (lt_div_iff₀ hc).mp hsmall
  intro y hy hsmall'
  rw [he] at hsmall'
  exact hcomm y hy (le_of_mul_le_mul_left
    (hsmall'.trans ((div_le_iff₀ hR).mp (le_max_right _ _))) hc)

end TauCeti.Polynomial.LocalLattice.Family
