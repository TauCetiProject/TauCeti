/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.SoundCone
import TauCeti.Analysis.InnerProductSpace.Dual.InnerSL

/-!
# Examples for the acoustical form

* On `ℝ × ℝ²` with speed `2` and velocity `(1, 0)`, the Gram matrix of the acoustical form is
  `[[-3, -1, 0], [-1, 1, 0], [0, 0, 1]]`, of determinant `-4`. The material direction has square
  `-4`, the vector `(1, 3, 0)` is null, `(1, 4, 0)` has square `5`, and `g⁻¹(dt, dt) = -1/4`.
* The covector `(-3, 1, 0)` is null and takes the value `-2` on the material direction, and its
  kernel contains the null vector `(1, 3, 0)`.
* The boost `(a, X) ↦ (a, X + a v)` by the velocity carries the vector `(1, 2, 0)`, which is null
  for the static form, to the null vector `(1, 3, 0)` of the moving form.
* On `ℝ × ℝ` with speed `1` and velocity `0`, the hyperplane `ker dx` is timelike, and the form is
  negative definite on it.
-/

public section

open LinearMap.BilinForm ContinuousLinearMap

namespace TauCeti.AcousticalFormExamples

/-- The velocity `(1, 0)`, the first unit vector of `ℝ²`. -/
noncomputable abbrev e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- The second unit vector of `ℝ²`. -/
noncomputable abbrev e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- The acoustical form of speed `2` and velocity `(1, 0)` on `ℝ × ℝ²`. -/
noncomputable abbrev g : LinearMap.BilinForm ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  acousticalForm (innerₗ _) 2 e₀

/-- The Gram matrix of `g` in the standard basis. -/
theorem gram_g :
    (Matrix.of fun i j : Fin 3 ↦
        g ((![(1, 0), (0, e₀), (0, e₁)] : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2)) i)
          ((![(1, 0), (0, e₀), (0, e₁)] : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2)) j)) =
      !![-3, -1, 0; -1, 1, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]

/-- The Gram determinant of `g` is `-4`, the negative of the squared speed. -/
theorem det_gram_g :
    (!![-3, -1, 0; -1, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = -2 ^ 2 := by
  rw [Matrix.det_fin_three]
  norm_num [Matrix.cons_val]

/-- The material direction has square `-4`. The form `-4 dt² + |dx|²` without the velocity would
give `-3`. -/
theorem g_velocity : g (1, e₀) (1, e₀) = -4 := by
  rw [acousticalForm_innerₗ_apply_self]
  norm_num

/-- The vector `(1, 3, 0)` is null. -/
theorem isNull_g : g.IsNull (1, (3 : ℝ) • e₀) := by
  refine isNull_iff.2 ⟨?_, by simp⟩
  rw [acousticalForm_innerₗ_apply_self, one_smul, show (3 : ℝ) • e₀ - e₀ = (2 : ℝ) • e₀ by module]
  norm_num [norm_smul]

/-- The vector `(1, 4, 0)` has square `5`. -/
theorem g_spacelike : g (1, (4 : ℝ) • e₀) (1, (4 : ℝ) • e₀) = 5 := by
  rw [acousticalForm_innerₗ_apply_self, one_smul, show (4 : ℝ) • e₀ - e₀ = (3 : ℝ) • e₀ by module]
  norm_num [norm_smul]

/-- The time differential has inverse square `-1/4`. -/
theorem dualForm_g_dt :
    g.dualForm (nondegenerate_acousticalForm nondegenerate_inner two_ne_zero)
      (fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
      (fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) = -(1 / 4) := by
  rw [dualForm_acousticalForm_apply_self two_ne_zero]
  norm_num

/-- The covector `(-3, 1, 0)`. -/
noncomputable abbrev ζ : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  (-3 : ℝ) • .fst ℝ ℝ _ + (innerSL ℝ e₀).comp (.snd ℝ ℝ _)

/-- The covector `(-3, 1, 0)` takes the value `-2` on the material direction: it is past. -/
theorem ζ_velocity : ζ (1, e₀) = -2 := by
  norm_num [EuclideanSpace.inner_single_left]

/-- The spatial part of `(-3, 1, 0)` is a unit covector. -/
theorem norm_ζ : ‖ζ.comp (.inr ℝ ℝ _)‖ = 1 := by
  rw [InnerProductSpace.norm_comp_inr_eq (g := e₀) fun x ↦ by simp]
  simp

/-- The covector `(-3, 1, 0)` is null. -/
theorem isNull_ζ :
    (g.dualForm (nondegenerate_acousticalForm nondegenerate_inner two_ne_zero)).IsNull ζ := by
  refine (isNull_dualForm_acousticalForm_iff two_pos fun h ↦ ?_).2 ?_
  · exact two_ne_zero (neg_eq_zero.1 (ζ_velocity.symm.trans (by rw [h, _root_.zero_apply])))
  · rw [ζ_velocity, norm_ζ]
    norm_num

/-- The kernel of `(-3, 1, 0)` contains the null vector `(1, 3, 0)`. -/
theorem ζ_apply_null : ζ (1, (3 : ℝ) • e₀) = 0 := by
  simp

/-- The boost `(a, X) ↦ (a, X + a v)` carries `(1, 2, 0)` to `(1, 3, 0)`, so the value of the static
form on `(1, 2, 0)` is the value of `g` on `(1, 3, 0)`, and `(1, 2, 0)` is null. -/
theorem isNull_static : (acousticalForm (innerₗ _) 2 0).IsNull (1, (2 : ℝ) • e₀) := by
  have h := acousticalForm_apply_mk_add_smul_mk_add_smul (innerₗ _) 2 e₀ e₀ (1, (2 : ℝ) • e₀)
    (1, (2 : ℝ) • e₀)
  rw [sub_self, one_smul, show (2 : ℝ) • e₀ + e₀ = (3 : ℝ) • e₀ by module] at h
  exact isNull_iff.2 ⟨h.symm.trans (isNull_iff.1 isNull_g).1, by simp⟩

/-- For one space dimension, the hyperplane `ker dx` is timelike for the form `-dt² + dx²`. -/
theorem exists_isTimelike_ker_dx :
    ∃ p, snd ℝ ℝ ℝ p = 0 ∧ (acousticalForm (innerₗ ℝ) 1 0).IsTimelike p := by
  refine (exists_isTimelike_ker_acousticalForm_iff one_pos fun h ↦ ?_).2 ?_
  · simpa using congrArg (· (0, 1)) h
  · rw [snd_comp_inr]
    simp

/-- The form `-dt² + dx²` is negative definite on the timelike hyperplane `ker dx`, not
indefinite. -/
theorem neg_of_mem_ker_dx {q : ℝ × ℝ} (hq : snd ℝ ℝ ℝ q = 0) (hq₀ : q ≠ 0) :
    acousticalForm (innerₗ ℝ) 1 0 q q < 0 := by
  obtain ⟨p, hp, hpt⟩ := exists_isTimelike_ker_dx
  refine acousticalForm_apply_self_neg_of_finrank_eq_one (Module.finrank_self ℝ) (fun h ↦ ?_)
    hp hpt hq hq₀
  simpa using congrArg (· (0, 1)) h

/-- On `ker dx` the form takes the values `-1` and `-4` at times `1` and `2`. -/
theorem values_ker_dx : acousticalForm (innerₗ ℝ) 1 0 (1, 0) (1, 0) = -1 ∧
    acousticalForm (innerₗ ℝ) 1 0 (2, 0) (2, 0) = -4 := by
  constructor <;> norm_num [acousticalForm_innerₗ_apply_self]

end TauCeti.AcousticalFormExamples
