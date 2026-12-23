/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.LinearityTest
public import TauCeti.Examples.Analysis.Fourier.BooleanCube.Subcube

/-!
# The conjunction of two bits

On the square `Fin 2 → ZMod 2`, the function `conjunction` is `-1` at the point `(1, 1)` and `1`
at the three other points; reading the sign `-1` as *true*, it is the conjunction of the two bits.
It is the sign function of the subcube `{(1, 1)}` of codimension two, so its influences,
variance and noise stability are special cases of the subcube formulas.

* *Walsh expansion.* `conjunction = (1 + walsh {0} + walsh {1} - walsh univ) / 2`: its
  coefficients are `1/2` at `∅`, `{0}`, `{1}` and `-1/2` at `{0, 1}`; the mean is `1/2`, not the
  sum `2` of the values (`walshCoeff_conjunction`, `expect_conjunction`).
* *Variance and influences.* The variance is `3/4 = 4 · (1/4) · (3/4)`, each influence is `1/2`
  and the total influence is `1`, so the Poincaré inequality reads `3/4 ≤ 1`.
* *Noise stability.* `1/4 + ρ/2 + ρ²/4`, which is `9/16` at `ρ = 1/2`.
* *Linearity test.* The cubes of the coefficients sum to `1/4`, so the Blum–Luby–Rubinfeld test
  rejects `3/8` of the pairs, and the function differs from the character `walsh ∅` on `1/4` of
  the square (`dens_mul_ne_add_conjunction`, `dens_ne_walsh_empty_conjunction`).

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Chapters 1 and 2.
-/

public section

open Finset Real
open scoped BigOperators

namespace TauCeti.Examples.BooleanCube

/-- The conjunction of two bits as a sign: `-1` at the point `(1, 1)` and `1` elsewhere. -/
noncomputable def conjunction (x : Fin 2 → ZMod 2) : ℝ :=
  if x = 1 then -1 else 1

lemma conjunction_def (x : Fin 2 → ZMod 2) : conjunction x = if x = 1 then -1 else 1 := (rfl)

@[simp] lemma conjunction_eq_neg_one_iff {x : Fin 2 → ZMod 2} : conjunction x = -1 ↔ x = 1 := by
  rw [conjunction_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

@[simp] lemma conjunction_eq_one_iff {x : Fin 2 → ZMod 2} : conjunction x = 1 ↔ x ≠ 1 := by
  rw [conjunction_def]
  split_ifs with h
  · exact iff_of_false (by norm_num) (not_not_intro h)
  · exact iff_of_true rfl h

/-- The conjunction is the sign function of the subcube `{(1, 1)}`. -/
theorem conjunction_eq_subcubeSign : conjunction = subcubeSign univ 1 := by
  ext x
  have hx : x = 1 ↔ ∀ i ∈ (univ : Finset (Fin 2)), x i = (1 : Fin 2 → ZMod 2) i := by
    simp [funext_iff]
  rw [conjunction_def, subcubeSign_def]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (hx.1 h₁) h₂
  · exact absurd (hx.2 h₂) h₁
  · rfl

lemma conjunction_eq_one_or_eq_neg_one (x : Fin 2 → ZMod 2) :
    conjunction x = 1 ∨ conjunction x = -1 := by
  rw [conjunction_eq_subcubeSign]
  exact subcubeSign_eq_one_or_eq_neg_one univ 1 x

/-- The Walsh coefficients of the conjunction are `1/2` at `∅`, `{0}` and `{1}`, and `-1/2` at
`{0, 1}`. -/
@[simp] theorem walshCoeff_conjunction (S : Finset (Fin 2)) :
    walshCoeff conjunction S = if #S = 2 then -1 / 2 else 1 / 2 := by
  have hw : walsh S (1 : Fin 2 → ZMod 2) = (-1) ^ #S := by
    simp [walsh_def, ZMod.val_one]
  rw [conjunction_eq_subcubeSign, walshCoeff_subcubeSign, card_univ, Fintype.card_fin, hw]
  simp_rw [subset_univ, ite_true, ← card_eq_zero]
  have : #S ≤ 2 := card_finset_fin_le S
  interval_cases #S <;> norm_num

/-- The mean of the conjunction is `1/2`: it is `-1` on one of the four points of the square. -/
@[simp] theorem expect_conjunction : 𝔼 x, conjunction x = 1 / 2 := by
  rw [conjunction_eq_subcubeSign, expect_subcubeSign, card_univ, Fintype.card_fin]
  norm_num

/-- The variance of the conjunction is `3/4 = 4 · (1/4) · (3/4)`, from its density `1/4` of
values `-1`. -/
@[simp] theorem variance_conjunction : variance conjunction = 3 / 4 := by
  rw [conjunction_eq_subcubeSign, variance_subcubeSign]
  norm_num

/-- Each of the two coordinates has influence `1/2` on the conjunction. -/
@[simp] theorem influence_conjunction (i : Fin 2) : influence i conjunction = 1 / 2 := by
  rw [conjunction_eq_subcubeSign, influence_subcubeSign]
  norm_num

/-- The total influence of the conjunction is `1`, which bounds its variance `3/4` as in the
Poincaré inequality. -/
@[simp] theorem totalInfluence_conjunction : totalInfluence conjunction = 1 := by
  rw [conjunction_eq_subcubeSign, totalInfluence_subcubeSign]
  norm_num

/-- The noise stability of the conjunction is `1/4 + ρ/2 + ρ²/4 = ((1 + ρ) / 2) ^ 2`. -/
@[simp] theorem noiseStability_conjunction (ρ : ℝ) :
    noiseStability ρ conjunction = 1 / 4 + ρ / 2 + ρ ^ 2 / 4 := by
  rw [conjunction_eq_subcubeSign, noiseStability_subcubeSign, card_univ, Fintype.card_fin]
  ring

/-- The cubes of the Walsh coefficients of the conjunction sum to `1/4`. -/
theorem sum_walshCoeff_conjunction_pow_three : ∑ S, walshCoeff conjunction S ^ 3 = 1 / 4 := by
  simp_rw [walshCoeff_conjunction]
  rw [← powerset_univ,
    sum_powerset_apply_card (fun k ↦ (if k = 2 then -1 / 2 else 1 / 2 : ℝ) ^ 3)]
  norm_num [sum_range_succ]

/-- The Blum–Luby–Rubinfeld linearity test rejects the conjunction on `3/8` of the pairs. -/
theorem dens_mul_ne_add_conjunction :
    (({p | conjunction p.1 * conjunction p.2 ≠ conjunction (p.1 + p.2)} :
      Finset ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).dens : ℝ) = 3 / 8 := by
  rw [dens_mul_ne_add_eq conjunction_eq_one_or_eq_neg_one, sum_walshCoeff_conjunction_pow_three]
  norm_num

/-- The conjunction differs from the constant character `walsh ∅` on `1/4` of the square, which
is less than the rejection rate `3/8` of the linearity test. -/
theorem dens_ne_walsh_empty_conjunction :
    (({x | conjunction x ≠ walsh ∅ x} : Finset (Fin 2 → ZMod 2)).dens : ℝ) = 1 / 4 := by
  have h : ({x | conjunction x ≠ walsh ∅ x} : Finset (Fin 2 → ZMod 2)) =
      ({x | subcubeSign univ 1 x = -1} : Finset (Fin 2 → ZMod 2)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, conjunction_eq_subcubeSign, walsh_empty,
      Pi.one_apply]
    rcases subcubeSign_eq_one_or_eq_neg_one univ 1 x with h | h <;> rw [h] <;> norm_num
  rw [h, dens_subcubeSign_eq_neg_one]
  norm_num

end TauCeti.Examples.BooleanCube
