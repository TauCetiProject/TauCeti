/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.Extr
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Polyhedron.Extreme
import TauCeti.Analysis.Convex.Polyhedron.IntegralVertex

/-!
# Maximising a linear objective over `{x | M x ≤ r}`

Let `M` be a matrix with rows indexed by a finite type `ι` and columns by `κ`, over a linearly
ordered field, and `r : ι → 𝕜`. This file proves the basic linear-programming facts about
maximising `x ↦ φ ⬝ᵥ x` over the polyhedron `{x | M *ᵥ x ≤ r}`, the *fibre* of `M` over `r`, in
matrix form.

* **Feasible directions.** From a point of the fibre, a direction that does not increase any
  active row stays in the fibre for a short positive time
  (`Matrix.exists_pos_mulVec_add_smul_le`).
* **Optimality conditions.** At a maximiser, `φ` is a nonnegative combination of the active rows
  (`Matrix.exists_nonneg_vecMul_eq_of_isMaxOn`), by the Farkas lemma.
* **Vertices dominate.** If `M *ᵥ u ≤ 0` forces `u = 0`, so that no fibre contains a ray, every
  point of a fibre is dominated by a vertex (`Matrix.exists_mem_extremePoints_dotProduct_le`), and
  the objective attains its maximum over every nonempty fibre (`Matrix.exists_isMaxOn`).

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapters 7 and 8
  (linear programming duality and vertices).
-/

public section

open Set

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype κ] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M : Matrix ι κ 𝕜}

/-- **Feasible directions.** Moving from a point of a fibre in a direction that does not increase
any active row stays in the fibre for a short positive time. -/
theorem exists_pos_mulVec_add_smul_le [Finite ι] {r : ι → 𝕜} {x u : κ → 𝕜}
    (hx : M *ᵥ x ≤ r) (hu : ∀ i, (M *ᵥ x) i = r i → (M *ᵥ u) i ≤ 0) :
    ∃ t : 𝕜, 0 < t ∧ M *ᵥ (x + t • u) ≤ r := by
  have hxP : x ∈ TauCeti.polyhedron (fun i ↦ -(LinearMap.proj i ∘ₗ M.mulVecLin)) (-r) := by
    rw [← setOf_mulVec_le_eq_polyhedron]
    exact hx
  obtain ⟨t, ht, hslack⟩ := TauCeti.exists_pos_forall_add_smul_mem_polyhedron hxP u
  refine ⟨t, ht, ?_⟩
  have hmem := hslack t (abs_of_pos ht).le fun j hj ↦ by
    have hj' : (M *ᵥ x) j = r j := by simpa using hj
    simpa using mul_nonneg ht.le (neg_nonneg.2 (hu j hj'))
  rw [← setOf_mulVec_le_eq_polyhedron] at hmem
  exact hmem

/-- **Optimality conditions.** If `x ↦ φ ⬝ᵥ x` attains its maximum over the fibre
`{x | M *ᵥ x ≤ r}` at `x`, then `φ` is a nonnegative combination `y ᵥ* M` of the rows of `M`
active at `x`. -/
theorem exists_nonneg_vecMul_eq_of_isMaxOn [Fintype ι] {r : ι → 𝕜} {φ x : κ → 𝕜}
    (hx : M *ᵥ x ≤ r) (hmax : IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} x) :
    ∃ y : ι → 𝕜, 0 ≤ y ∧ (∀ i, y i ≠ 0 → (M *ᵥ x) i = r i) ∧ y ᵥ* M = φ := by
  classical
  rw [setOf_mulVec_le_eq_polyhedron] at hmax
  have hxP : x ∈ TauCeti.polyhedron (fun i ↦ -(LinearMap.proj i ∘ₗ M.mulVecLin)) (-r) := by
    rw [← setOf_mulVec_le_eq_polyhedron]
    exact hx
  -- Minimizing `-φ` over the polyhedron gives the multipliers.
  have hmin : IsMinOn (-dotProductBilin 𝕜 𝕜 φ)
      (TauCeti.polyhedron (fun i ↦ -(LinearMap.proj i ∘ₗ M.mulVecLin)) (-r)) x :=
    isMinOn_iff.2 fun z hz ↦ by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, dotProductBilin_apply_apply,
        dotProductBilin_apply_apply, neg_le_neg_iff]
      exact isMaxOn_iff.1 hmax z hz
  obtain ⟨y, hy, hyact, hyφ⟩ := TauCeti.exists_nonneg_sum_smul_eq_of_isMinOn hxP hmin
  refine ⟨y, hy, fun i hi ↦ ?_, ?_⟩
  · by_contra h
    exact hi (hyact i (by simpa using h))
  · -- Test both sides against every `z`: `(y ᵥ* M) ⬝ᵥ z = y ⬝ᵥ (M *ᵥ z) = φ ⬝ᵥ z`.
    refine dotProduct_eq _ _ fun z ↦ ?_
    have h := LinearMap.congr_fun hyφ z
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, mulVecLin_apply, LinearMap.proj_apply, dotProductBilin_apply_apply,
      smul_neg, smul_eq_mul, Finset.sum_neg_distrib, neg_inj] at h
    rw [← dotProduct_mulVec, dotProduct, h]

/-- One step towards a vertex. Let `v` be a common zero of the rows active at a point `z` of a
fibre, along which some row increases. Moving from `z` along `v` up to the first row that becomes
active stays in the fibre and leaves strictly fewer rows inactive. -/
private theorem exists_add_smul_mem_card_lt [Fintype ι] {r : ι → 𝕜} {z v : κ → 𝕜}
    (hz : M *ᵥ z ≤ r) (hv : ∀ i, (M *ᵥ z) i = r i → (M *ᵥ v) i = 0) (hS : ∃ i, 0 < (M *ᵥ v) i) :
    ∃ t : 𝕜, 0 ≤ t ∧ M *ᵥ (z + t • v) ≤ r ∧
      (Finset.univ.filter fun i ↦ (M *ᵥ (z + t • v)) i < r i).card <
        (Finset.univ.filter fun i ↦ (M *ᵥ z) i < r i).card := by
  classical
  set S := Finset.univ.filter fun i ↦ 0 < (M *ᵥ v) i
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hS
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  -- The first row to become active along `v`.
  obtain ⟨i₀, hi₀S, hi₀⟩ := S.exists_min_image (fun i ↦ (r i - (M *ᵥ z) i) / (M *ᵥ v) i) hSne
  have hi₀pos : 0 < (M *ᵥ v) i₀ := (Finset.mem_filter.1 hi₀S).2
  set t := (r i₀ - (M *ᵥ z) i₀) / (M *ᵥ v) i₀
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 (hz i₀)) hi₀pos.le
  have hMz' (i : ι) : (M *ᵥ (z + t • v)) i = (M *ᵥ z) i + t * (M *ᵥ v) i := by
    simp [mulVec_add, mulVec_smul]
  have hz' : M *ᵥ (z + t • v) ≤ r := by
    intro i
    rw [hMz']
    rcases le_or_gt ((M *ᵥ v) i) 0 with h | h
    · nlinarith [hz i]
    · have := hi₀ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      rw [le_div_iff₀ h] at this
      linarith
  have hact₀ : (M *ᵥ (z + t • v)) i₀ = r i₀ := by
    rw [hMz', div_mul_cancel₀ _ hi₀pos.ne', add_sub_cancel]
  -- The row `i₀` becomes active, and the active rows of `z` stay active.
  refine ⟨t, ht, hz', Finset.card_lt_card ⟨fun i hi ↦ ?_, fun h ↦ ?_⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine lt_of_le_of_ne (hz i) fun h ↦ hi.ne' ?_
    rw [hMz', hv i h, mul_zero, add_zero, h]
  · have hi₀z : (M *ᵥ z) i₀ < r i₀ :=
      lt_of_le_of_ne (hz i₀) fun h' ↦ hi₀pos.ne' (hv i₀ h')
    have h₀ := h (Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀z⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀
    exact h₀.ne hact₀

/-- **Vertices dominate.** If the fibres of `M` are bounded, that is `M *ᵥ u ≤ 0` forces `u = 0`,
then for every point `z` of a fibre some vertex `x` of the fibre has `φ ⬝ᵥ z ≤ φ ⬝ᵥ x`. -/
theorem exists_mem_extremePoints_dotProduct_le [Finite ι] (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0)
    (φ : κ → 𝕜) {r : ι → 𝕜} {z : κ → 𝕜} (hz : M *ᵥ z ≤ r) :
    ∃ x ∈ extremePoints 𝕜 {x | M *ᵥ x ≤ r}, φ ⬝ᵥ z ≤ φ ⬝ᵥ x := by
  classical
  have := Fintype.ofFinite ι
  -- Induct on the number of rows inactive at `z`: unless `z` is a vertex, move from `z` along a
  -- common zero of its active rows, without decreasing the objective, until a further row becomes
  -- active.
  induction hn : (Finset.univ.filter fun i ↦ (M *ᵥ z) i < r i).card using Nat.strong_induction_on
    generalizing z with
  | _ n ih =>
  by_cases hvert : ∀ c : κ → 𝕜, (∀ i, (M *ᵥ z) i = r i → (M *ᵥ c) i = 0) → c = 0
  · exact ⟨z, (mem_extremePoints_iff_forall_tight hz).2 hvert, le_rfl⟩
  obtain ⟨c, hc, hc₀⟩ : ∃ c : κ → 𝕜, (∀ i, (M *ᵥ z) i = r i → (M *ᵥ c) i = 0) ∧ c ≠ 0 := by
    by_contra! h
    exact hvert h
  -- A common zero `v` of the active rows along which the objective does not decrease.
  obtain ⟨v, hv, hv₀, hφv⟩ : ∃ v : κ → 𝕜, (∀ i, (M *ᵥ z) i = r i → (M *ᵥ v) i = 0) ∧ v ≠ 0 ∧
      0 ≤ φ ⬝ᵥ v := by
    rcases le_total 0 (φ ⬝ᵥ c) with h | h
    · exact ⟨c, hc, hc₀, h⟩
    · exact ⟨-c, fun i hi ↦ by simp [mulVec_neg, hc i hi], neg_ne_zero.2 hc₀, by simpa using h⟩
  -- Some row increases strictly along `v`, since the fibres are bounded.
  obtain ⟨t, ht, hz', hlt⟩ := exists_add_smul_mem_card_lt hz hv <| by
    by_contra! h
    exact hv₀ (hM v h)
  obtain ⟨x, hx, hle⟩ := ih _ (hn ▸ hlt) hz' rfl
  refine ⟨x, hx, le_trans ?_ hle⟩
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith

/-- **Existence of a maximiser.** If the fibres of `M` are bounded, that is `M *ᵥ u ≤ 0` forces
`u = 0`, then every linear objective attains its maximum over every nonempty fibre. -/
theorem exists_isMaxOn [Finite ι] (hM : ∀ u, M *ᵥ u ≤ 0 → u = 0) (φ : κ → 𝕜) {r : ι → 𝕜}
    (hr : ∃ x, M *ᵥ x ≤ r) : ∃ x, M *ᵥ x ≤ r ∧ IsMaxOn (φ ⬝ᵥ ·) {x | M *ᵥ x ≤ r} x := by
  obtain ⟨z, hz⟩ := hr
  obtain ⟨x₀, hx₀, -⟩ := exists_mem_extremePoints_dotProduct_le hM φ hz
  have hfin : (extremePoints 𝕜 {x | M *ᵥ x ≤ r}).Finite := by
    rw [setOf_mulVec_le_eq_polyhedron]
    exact TauCeti.finite_extremePoints_polyhedron
  obtain ⟨x, hx, hxmax⟩ := Set.exists_max_image _ (φ ⬝ᵥ ·) hfin ⟨x₀, hx₀⟩
  refine ⟨x, hx.1, isMaxOn_iff.2 fun y hy ↦ ?_⟩
  obtain ⟨y', hy', hle⟩ := exists_mem_extremePoints_dotProduct_le hM φ hy
  exact hle.trans (hxmax y' hy')

end Matrix
