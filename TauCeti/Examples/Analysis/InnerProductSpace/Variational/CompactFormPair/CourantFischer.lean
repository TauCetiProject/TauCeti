/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer
public import TauCeti.Examples.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.Examples.Analysis.InnerProductSpace.Variational.CompactFormPair.Multiplicity

/-!
# Checks for Courant–Fischer in finite dimension

For real `d₀, …, d_{n-1}`, let `TauCeti.CompactFormPairExamples.diagPair d` be the compact form pair
on `𝕜ⁿ` with `j = id` and form `diag(d₀, …, d_{n-1})`. Its min–max values are the diagonal entries
in nondecreasing order (`TauCeti.CompactFormPairExamples.rayleighMinMax_diagPair`), and the largest
Rayleigh quotient on the span of some coordinate vectors is the largest of their diagonal entries
(`TauCeti.CompactFormPairExamples.iSup_rayleigh_span_single_diagPair`).

* `diag(1, 3, 5)` on `𝕜³`: the min–max values are `1, 3, 5`
  (`TauCeti.CompactFormPairExamples.rayleighMinMax_diagPair_one_three_five`). The largest Rayleigh
  quotient is `3` on the plane spanned by `e₀, e₁` and `5` on the plane spanned by `e₁, e₂`
  (`TauCeti.CompactFormPairExamples.iSup_rayleigh_diagPair_one_three_five`).
* **The obstacle count** (`TauCeti.CompactFormPairExamples.obstacle_count_diagPair_one_three_five`):
  in the plane spanned by `e₀, e₁`, the one condition `v ⊥ e₀` leaves `e₁`, with Rayleigh quotient
  `3 = λ₁`, while the two conditions `v ⊥ e₀, e₁` leave only `0`.
* **The junk value** (`TauCeti.CompactFormPairExamples.rayleighMinMax_diagPair_span_single`): the
  line spanned by `e₀` has no plane, so its min–max value of index `1` is `0`, which is not an
  eigenvalue of `diag(1, 3, 5)`.
* **Perturbation**
  (`TauCeti.CompactFormPairExamples.abs_rayleighMinMax_diagPair_sub`): the forms `diag(1, 3)` and
  `diag(3/2, 7/2)` on `𝕜²` differ by `‖u‖² / 2`, and both min–max values differ by exactly `1/2`.
-/

public section

noncomputable section

open RCLike Set
open scoped InnerProductSpace

namespace TauCeti.CompactFormPairExamples

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- **The min–max values of a diagonal form** are the diagonal entries in nondecreasing order. -/
theorem rayleighMinMax_diagPair (d : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (hd : Monotone (d ∘ σ))
    (i : Fin n) : (diagPair (𝕜 := 𝕜) d).rayleighMinMax ⊤ i = d (σ i) :=
  (CompactFormPair.eigenvalue_eq_rayleighMinMax_fin
    ((EuclideanSpace.basisFun (Fin n) 𝕜).reindex σ.symm)
    (u := fun k ↦ EuclideanSpace.single (σ k) 1) (by simp) hd
    (fun k ↦ single_mem_formEigenspace_diagPair d (σ k)) i).symm

/-- The largest Rayleigh quotient of a diagonal form on the span of some coordinate vectors is
the largest of the corresponding diagonal entries. -/
theorem iSup_rayleigh_span_single_diagPair {ι : Type*} (d : Fin n → ℝ) {f : ι → Fin n}
    {i : ι} (hi : ∀ k, d (f k) ≤ d (f i)) :
    ⨆ v : {v : EuclideanSpace 𝕜 (Fin n) //
        v ∈ Submodule.span 𝕜 (range fun k ↦ EuclideanSpace.single (f k) 1) ∧ v ≠ 0},
      (diagPair (𝕜 := 𝕜) d).energy v / ‖(diagPair (𝕜 := 𝕜) d).inclusion v‖ ^ 2 = d (f i) := by
  -- Index the coordinate vectors by the range of `f`, where they are distinct.
  have hrange : (range fun k ↦ (EuclideanSpace.single (f k) 1 : EuclideanSpace 𝕜 (Fin n))) =
      range fun m : range f ↦ EuclideanSpace.single m.val 1 := by
    ext v
    simp
  rw [hrange]
  exact CompactFormPair.iSup_rayleigh_span_eq (lam := fun m : range f ↦ d m)
    (i := ⟨f i, mem_range_self i⟩) (by rintro ⟨_, k, rfl⟩; exact hi k)
    (by simpa [Function.comp_def] using
      (EuclideanSpace.orthonormal_single (𝕜 := 𝕜)).comp _ Subtype.val_injective)
    fun m ↦ single_mem_formEigenspace_diagPair d m

/-- **`diag(1, 3, 5)` on `𝕜³`** has the min–max values `1, 3, 5`. -/
theorem rayleighMinMax_diagPair_one_three_five :
    (diagPair (𝕜 := 𝕜) ![1, 3, 5]).rayleighMinMax ⊤ 0 = 1 ∧
      (diagPair (𝕜 := 𝕜) ![1, 3, 5]).rayleighMinMax ⊤ 1 = 3 ∧
      (diagPair (𝕜 := 𝕜) ![1, 3, 5]).rayleighMinMax ⊤ 2 = 5 := by
  have h := rayleighMinMax_diagPair (𝕜 := 𝕜) ![1, 3, 5] (Equiv.refl _) (by
    refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
    fin_cases i <;> norm_num)
  exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩

/-- **Two test planes for `diag(1, 3, 5)`**: the largest Rayleigh quotient is `3`, the min–max value
of index `1`, on the plane spanned by `e₀, e₁`, and `5` on the plane spanned by `e₁, e₂`. -/
theorem iSup_rayleigh_diagPair_one_three_five :
    ⨆ v : {v : EuclideanSpace 𝕜 (Fin 3) //
        v ∈ Submodule.span 𝕜 (range fun k : Fin 2 ↦ EuclideanSpace.single k.castSucc 1) ∧ v ≠ 0},
      (diagPair (𝕜 := 𝕜) ![1, 3, 5]).energy v /
        ‖(diagPair (𝕜 := 𝕜) ![1, 3, 5]).inclusion v‖ ^ 2 = 3 ∧
    ⨆ v : {v : EuclideanSpace 𝕜 (Fin 3) //
        v ∈ Submodule.span 𝕜 (range fun k : Fin 2 ↦ EuclideanSpace.single k.succ 1) ∧ v ≠ 0},
      (diagPair (𝕜 := 𝕜) ![1, 3, 5]).energy v /
        ‖(diagPair (𝕜 := 𝕜) ![1, 3, 5]).inclusion v‖ ^ 2 = 5 := by
  constructor
  · refine (iSup_rayleigh_span_single_diagPair _ (f := Fin.castSucc) (i := (1 : Fin 2))
      fun k ↦ ?_).trans (by simp)
    fin_cases k <;> norm_num
  · refine (iSup_rayleigh_span_single_diagPair _ (f := Fin.succ) (i := (1 : Fin 2))
      fun k ↦ ?_).trans (by simp)
    fin_cases k <;> norm_num

/-- **The obstacle count.** In the plane spanned by `e₀, e₁` in `𝕜³`, the vector `e₁` satisfies the
one condition `e₁ ⊥ e₀` and has energy `3 ‖e₁‖²` for `diag(1, 3, 5)`; but only `0` satisfies the two
conditions `v ⊥ e₀` and `v ⊥ e₁`. -/
theorem obstacle_count_diagPair_one_three_five :
    (⟪EuclideanSpace.single 0 1, (EuclideanSpace.single 1 1 : EuclideanSpace 𝕜 (Fin 3))⟫_𝕜 = 0 ∧
      (diagPair (𝕜 := 𝕜) ![1, 3, 5]).energy (EuclideanSpace.single 1 1) =
        3 * ‖(EuclideanSpace.single 1 1 : EuclideanSpace 𝕜 (Fin 3))‖ ^ 2) ∧
    ∀ v ∈ Submodule.span 𝕜
        (range fun k : Fin 2 ↦ (EuclideanSpace.single k.castSucc 1 : EuclideanSpace 𝕜 (Fin 3))),
      (∀ k : Fin 2, ⟪EuclideanSpace.single k.castSucc 1, v⟫_𝕜 = 0) → v = 0 := by
  refine ⟨⟨by simp [EuclideanSpace.inner_single_left], ?_⟩, fun v hv h ↦ ?_⟩
  · simpa using CompactFormPair.energy_eq_of_mem_formEigenspace
      (single_mem_formEigenspace_diagPair (𝕜 := 𝕜) ![1, 3, 5] 1)
  · -- `v` is orthogonal to the plane that contains it.
    refine inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal (𝕜 := 𝕜) hv ?_)
    exact Submodule.mem_orthogonal_span_range_iff.2 h

/-- **The junk value.** The line spanned by `e₀` in `𝕜³` has no two-dimensional submodule, so its
min–max value of index `1` is `0`. This is not an eigenvalue of `diag(1, 3, 5)`: the variational
eigenspace at `0` is trivial. -/
theorem rayleighMinMax_diagPair_span_single :
    (diagPair (𝕜 := 𝕜) ![1, 3, 5]).rayleighMinMax
        (Submodule.span 𝕜 {EuclideanSpace.single 0 1}) 1 = 0 ∧
      (diagPair (𝕜 := 𝕜) ![1, 3, 5]).formEigenspace 0 = ⊥ := by
  constructor
  · refine CompactFormPair.rayleighMinMax_eq_zero fun M hM h ↦ ?_
    have h1 := (Submodule.finrank_mono hM).trans (finrank_span_le_card _)
    rw [Set.toFinset_singleton, Finset.card_singleton] at h1
    omega
  · refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
    have h (i : Fin 3) := CompactFormPair.inner_inclusion_eq_zero_of_mem_formEigenspace
      (lam := (![1, 3, 5] : Fin 3 → ℝ) i) (by fin_cases i <;> norm_num)
      (single_mem_formEigenspace_diagPair (𝕜 := 𝕜) ![1, 3, 5] i) hv
    ext i
    simpa [EuclideanSpace.inner_single_left] using h i

/-- **Perturbation.** The energies of `diag(1, 3)` and `diag(3/2, 7/2)` on `𝕜²` differ by
`‖u‖² / 2`, and their min–max values differ by exactly `1/2`. -/
theorem abs_rayleighMinMax_diagPair_sub :
    (∀ u, |(diagPair (𝕜 := 𝕜) ![1, 3]).energy u - (diagPair (𝕜 := 𝕜) ![3 / 2, 7 / 2]).energy u| =
      1 / 2 * ‖u‖ ^ 2) ∧
    ∀ i : Fin 2, |(diagPair (𝕜 := 𝕜) ![1, 3]).rayleighMinMax ⊤ i -
      (diagPair (𝕜 := 𝕜) ![3 / 2, 7 / 2]).rayleighMinMax ⊤ i| = 1 / 2 := by
  refine ⟨fun u ↦ ?_, fun i ↦ ?_⟩
  · have h : (diagPair (𝕜 := 𝕜) ![1, 3]).energy u - (diagPair (𝕜 := 𝕜) ![3 / 2, 7 / 2]).energy u =
        -(1 / 2 * ‖u‖ ^ 2) := by
      simp only [CompactFormPair.energy_def, diagPair_form, VariationalExamples.re_diagForm_self,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h, abs_neg, abs_of_nonneg (by positivity)]
  · have hmono (a b : ℝ) (hab : a ≤ b) : Monotone (![a, b] ∘ Equiv.refl (Fin 2)) :=
      Fin.monotone_iff_le_succ.2 fun k ↦ by fin_cases k; simpa
    rw [rayleighMinMax_diagPair _ _ (hmono 1 3 (by norm_num)),
      rayleighMinMax_diagPair _ _ (hmono (3 / 2) (7 / 2) (by norm_num))]
    fin_cases i <;> norm_num [abs_of_neg]

end TauCeti.CompactFormPairExamples
