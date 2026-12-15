/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Algebra.BigOperators.Polarization

/-!
# The mixed volume of subsets of `ℝⁿ`

The mixed volume of `n` subsets `P₀, …, Pₙ₋₁` of `Fin n → ℝ` is defined by inclusion–exclusion
over the Minkowski sums of subfamilies:

`mixedVolume P = ∑_{I ⊆ {0, …, n-1}} (-1)^(n + |I|) vol(∑_{i ∈ I} Pᵢ)`,

the empty Minkowski sum being `{0}`. With this normalization the mixed volume of `n` copies of a
nonempty convex set `P` is `n! vol P` (`TauCeti.mixedVolume_const`). For nonempty polytopes,
Minkowski's theorem (not proved here) identifies it with the coefficient of `λ₁ ⋯ λₙ` in the
polynomial `vol(λ₁P₁ + ⋯ + λₙPₙ)`. The definition makes sense for all families of sets and is
symmetric in them (`TauCeti.mixedVolume_comp_perm`). It is the mixed volume of convex geometry for
families of nonempty bounded convex sets only: for families with an empty, an unbounded or a
non-convex member, for instance families of finite sets, the two need not agree.

## Main results

* `TauCeti.mixedVolume`: the mixed volume, with its defining formula `TauCeti.mixedVolume_def`.
* `TauCeti.mixedVolume_fin_zero`: the mixed volume of the empty family is `1`.
* `TauCeti.mixedVolume_comp_perm`: symmetry under permutations of the family.
* `TauCeti.mixedVolume_const`: `MV(P, …, P) = n! vol P` for nonempty convex `P`.
* `Convex.nsmul_eq_smul`: the Minkowski sum of `m` copies of a nonempty convex set `P` is the
  dilate `(m : 𝕜) • P`.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, arXiv:1806.05346v1 (2018), formula (6) and Theorem 3.2.
-/

public section

open Finset MeasureTheory
open scoped Pointwise

namespace TauCeti

/-- The mixed volume of `n` subsets of `Fin n → ℝ`, by inclusion–exclusion over the Minkowski sums
of subfamilies: `∑_I (-1)^(n + |I|) vol(∑_{i ∈ I} P i)`, the empty sum being `{0}`. With this
normalization the mixed volume of `n` copies of a nonempty convex set `P` is `n! · vol P`. -/
noncomputable def mixedVolume {n : ℕ} (P : Fin n → Set (Fin n → ℝ)) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
    (-1 : ℝ) ^ (n + I.card) * (volume (∑ i ∈ I, P i)).toReal

/-- The defining formula of the mixed volume, an alternating sum of the volumes of the Minkowski
sums of subfamilies. -/
theorem mixedVolume_def {n : ℕ} (P : Fin n → Set (Fin n → ℝ)) :
    mixedVolume P = ∑ I ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℝ) ^ (n + #I) * (volume (∑ i ∈ I, P i)).toReal :=
  (rfl)

/-- The mixed volume is symmetric in its arguments: for every family of sets and every
permutation `σ`, `MV(P ∘ σ) = MV(P)`. -/
@[simp]
theorem mixedVolume_comp_perm {n : ℕ} (P : Fin n → Set (Fin n → ℝ)) (σ : Equiv.Perm (Fin n)) :
    mixedVolume (P ∘ σ) = mixedVolume P := by
  simp only [mixedVolume_def, powerset_univ]
  -- reindex the subsets by their images under `σ`
  refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ fun I ↦ ?_
  simp [Equiv.finsetCongr_apply, sum_map]

/-- The Minkowski sum of `m` copies of a nonempty convex set `P` is the dilate
`(m : 𝕜) • P`. -/
theorem _root_.Convex.nsmul_eq_smul {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {P : Set E} (hP : Convex 𝕜 P)
    (hne : P.Nonempty) (m : ℕ) : m • P = (m : 𝕜) • P := by
  induction m with
  | zero => simp [Set.zero_smul_set hne]
  | succ m ih =>
    rw [succ_nsmul, ih, Nat.cast_succ, hP.add_smul (Nat.cast_nonneg m) zero_le_one, one_smul]

/-- **The diagonal of the mixed volume.** The mixed volume of `n` copies of a nonempty convex set
`P ⊆ ℝⁿ` is `n!` times its volume. -/
theorem mixedVolume_const {n : ℕ} {P : Set (Fin n → ℝ)} (hP : Convex ℝ P) (hne : P.Nonempty) :
    mixedVolume (fun _ : Fin n ↦ P) = (n.factorial : ℝ) * (volume P).toReal := by
  have hvol (I : Finset (Fin n)) :
      (volume (∑ _i ∈ I, P)).toReal = (#I : ℝ) ^ n * (volume P).toReal := by
    rw [sum_const, hP.nsmul_eq_smul hne, Measure.addHaar_smul]
    simp
  simp only [mixedVolume_def, hvol, ← mul_assoc, ← sum_mul, sum_powerset_neg_one_pow_mul_card_pow]

/-- The mixed volume of the empty family is `1`, the volume of the point `ℝ⁰`. -/
@[simp]
theorem mixedVolume_fin_zero (P : Fin 0 → Set (Fin 0 → ℝ)) : mixedVolume P = 1 := by
  rw [Subsingleton.elim P fun _ ↦ Set.univ, mixedVolume_const convex_univ Set.univ_nonempty,
    volume_pi, Measure.pi_of_empty _ 0]
  simp

end TauCeti
