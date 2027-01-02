/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Mixed volumes

The mixed volume of `n` subsets `P 0, …, P (n-1)` of `Fin n → ℝ` is defined by
inclusion–exclusion over the Minkowski sums of their subfamilies,

  `mixedVolume P = ∑_{I ⊆ {0, …, n-1}} (-1)^(n + #I) vol (∑_{i ∈ I} P i)`,

the empty Minkowski sum being `{0}`, where `vol` is `volume.real`, which sends infinite volumes to
`0`. It is normalized so that `n` copies of a nonempty convex set `P` have mixed volume `n!` times
`volume.real P` (`mixedVolume_const`), that is `n!` times the volume of `P` when `P` is bounded;
many texts on convex geometry divide by `n!`. In this normalization the mixed volume of the Newton
polytopes of `n` Laurent polynomials in `n` variables is the number of their common zeros on the
torus for generic coefficients (Bernstein's theorem).

The formula makes sense for arbitrary sets, and symmetry (`mixedVolume_comp_perm`) holds in that
generality. Its properties as a mixed volume (Minkowski's theorem, multiadditivity and
nonnegativity, in `TauCeti.Analysis.Convex.MixedVolume.Minkowski`) need nonempty bounded convex
sets: unbounded convex sets can have Minkowski sums of infinite volume, which `volume.real`
truncates to `0`; for `n ≥ 1` and finite point sets every Minkowski sum in the formula is null; and
with an empty argument every Minkowski sum containing it is empty. For `n = 0` the only subfamily is
the empty one and the mixed volume of the empty family is `vol {0} = 1` (`mixedVolume_fin_zero`).

## Main definitions

* `TauCeti.mixedVolume P`: the mixed volume of a family `P : Fin n → Set (Fin n → ℝ)`.

## Main results

* `Convex.nsmul_eq_smul`: the Minkowski sum of `k` copies of a nonempty convex set is its
  dilation by `k`.
* `TauCeti.mixedVolume_fin_zero`: the mixed volume of the empty family is `1`.
* `TauCeti.mixedVolume_comp_perm`: the mixed volume is symmetric in its arguments.
* `TauCeti.mixedVolume_const`: the mixed volume of `n` copies of a nonempty convex set `P` is
  `n!` times `volume.real P`.
* `AddMonoidHom.eq_mixedVolume_of_map_update_add`: a symmetric function of `n` sets that is additive
  in each argument and has the value `n! * volume.real P` at `(P, …, P)`, for every `P`, is the
  mixed volume.
* `TauCeti.mixedVolume_segment_zero`: the mixed volume of `n` segments `[0, v k]` is the volume of
  the parallelepiped they span.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  for the mixed volume: Theorem VII.2, equation (54) of arXiv v5; formula (6) of arXiv v1.
* The inclusion–exclusion definition over all subfamilies, the empty one included, is that of
  `Convex.mixedVolume` in google-deepmind/formal-papers (`PaperLib/Geometry/Convex/MixedVolume/`),
  which divides by `n!` and works in `EuclideanSpace ℝ (Fin n)`.
-/

public section

open MeasureTheory
open scoped Pointwise Finset

/-- The Minkowski sum of `k` copies of a nonempty convex set `s` is its dilation by `k`. -/
theorem Convex.nsmul_eq_smul {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {s : Set E} (hs : Convex 𝕜 s) (hne : s.Nonempty) (k : ℕ) :
    k • s = (k : 𝕜) • s := by
  induction k with
  | zero => simp [Set.zero_smul_set hne]
  | succ k ih => rw [succ_nsmul, ih, Nat.cast_succ, hs.add_smul k.cast_nonneg zero_le_one, one_smul]

namespace TauCeti

/-- The mixed volume of `n` subsets of `Fin n → ℝ`, by inclusion–exclusion over the Minkowski sums
of subfamilies: `∑_I (-1)^(n + #I) volume.real (∑_{i ∈ I} P i)`, the empty sum being `{0}`. With
this normalization the mixed volume of `n` copies of a nonempty convex set `P` is `n!` times
`volume.real P`. The mixed-volume properties need nonempty bounded convex sets; in particular
`volume.real` sends infinite volumes to `0`. -/
noncomputable def mixedVolume {n : ℕ} (P : Fin n → Set (Fin n → ℝ)) : ℝ :=
  ∑ I : Finset (Fin n), (-1 : ℝ) ^ (n + #I) * volume.real (∑ i ∈ I, P i)

theorem mixedVolume_def {n : ℕ} (P : Fin n → Set (Fin n → ℝ)) :
    mixedVolume P = ∑ I : Finset (Fin n), (-1 : ℝ) ^ (n + #I) * volume.real (∑ i ∈ I, P i) :=
  (rfl)

/-- The mixed volume of the empty family is `vol {0} = 1`. -/
@[simp]
theorem mixedVolume_fin_zero (P : Fin 0 → Set (Fin 0 → ℝ)) : mixedVolume P = 1 := by
  rw [mixedVolume_def, Fintype.sum_eq_single ∅ fun I hI => absurd (Subsingleton.elim I ∅) hI]
  simp [← Set.singleton_zero, Subsingleton.eq_univ_of_nonempty (Set.singleton_nonempty _),
    Measure.real, volume_pi]

/-- The mixed volume is symmetric in its arguments. This holds for all families of sets. -/
theorem mixedVolume_comp_perm {n : ℕ} (P : Fin n → Set (Fin n → ℝ)) (σ : Equiv.Perm (Fin n)) :
    mixedVolume (P ∘ σ) = mixedVolume P := by
  rw [mixedVolume_def, mixedVolume_def]
  exact Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ fun I => by
    simp [Equiv.finsetCongr_apply, Finset.sum_map]

/-- **The diagonal of the mixed volume.** The mixed volume of `n` copies of a nonempty convex set
`P` is `n!` times `volume.real P`, which is its volume when `P` is bounded. -/
theorem mixedVolume_const {n : ℕ} {P : Set (Fin n → ℝ)} (hP : Convex ℝ P) (hne : P.Nonempty) :
    mixedVolume (fun _ : Fin n => P) = n.factorial * volume.real P := by
  -- Polarizing `(t₁, …, tₙ) ↦ t₁ ⋯ tₙ` at `(1, …, 1)` gives `n! = ∑_I (-1)^(n + #I) #I^n`.
  have hpol := factorial_nsmul_eq_sum_neg_one_pow_zsmul (ι := Fin n) (K := ℝ) (N := ℝ)
    (fun t => ∏ i, t i) (fun t j a b => by
      simp only [Finset.prod_update_of_mem (Finset.mem_univ j), add_mul])
    (fun _ => 1) fun _ => rfl
  simp only [Finset.prod_const_one, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_const,
    Finset.prod_const, Finset.card_univ, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at hpol
  rw [mixedVolume_def, hpol, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp [hP.nsmul_eq_smul hne, Measure.real, Measure.addHaar_smul, mul_assoc]

/-- **The mixed volume is determined by its diagonal.** Let `P` send the elements of a commutative
additive monoid `M` to subsets of `Fin n → ℝ`, addition going to the Minkowski sum, for instance the
inclusion of an additive submonoid of convex sets. If a real function `ρ` of `n` elements of `M` is
additive in each argument and its diagonal values are `ρ (m, …, m) = n! * volume.real (P m)`, then
at every family `h` at which `ρ` is symmetric it is the mixed volume of the `P (h i)`. -/
theorem _root_.AddMonoidHom.eq_mixedVolume_of_map_update_add {n : ℕ} {M : Type*} [AddCommMonoid M]
    (P : M →+ Set (Fin n → ℝ)) (ρ : (Fin n → M) → ℝ)
    (hadd : ∀ (h : Fin n → M) (j : Fin n) (a b : M),
      ρ (Function.update h j (a + b)) = ρ (Function.update h j a) + ρ (Function.update h j b))
    (hdiag : ∀ m, ρ (fun _ => m) = n.factorial * volume.real (P m))
    (h : Fin n → M) (hsymm : ∀ σ : Equiv.Perm (Fin n), ρ (h ∘ σ) = ρ h) :
    ρ h = mixedVolume fun i => P (h i) := by
  have hpol := factorial_nsmul_eq_sum_neg_one_pow_zsmul ρ hadd h hsymm
  simp only [hdiag, map_sum, Fintype.card_fin, nsmul_eq_mul, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, mul_left_comm _ (n.factorial : ℝ), ← Finset.mul_sum] at hpol
  rw [mixedVolume_def]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) hpol

/-- The mixed volume of `n` segments `[0, v k]` in `ℝⁿ` is the volume of the parallelepiped spanned
by the `v k`. -/
theorem mixedVolume_segment_zero {n : ℕ} (v : Fin n → Fin n → ℝ) :
    mixedVolume (fun k => segment ℝ 0 (v k)) = volume.real (parallelepiped ℝ v) := by
  rw [mixedVolume_def, Fintype.sum_eq_single Finset.univ fun I hI => ?_]
  · rw [parallelepiped_eq_sum_segment, Finset.card_univ, Fintype.card_fin,
      Even.neg_one_pow ⟨n, rfl⟩, one_mul]
  -- A sum of fewer than `n` segments lies in a proper subspace, so it is null.
  have hspan : Submodule.span ℝ (I.image v : Set (Fin n → ℝ)) ≠ ⊤ :=
    (span_lt_top_of_card_lt_finrank <| by
      simpa using Finset.card_image_le.trans_lt ((Finset.card_lt_iff_ne_univ I).2 hI)).ne
  have hsub : ∑ i ∈ I, segment ℝ 0 (v i) ⊆ Submodule.span ℝ (I.image v : Set (Fin n → ℝ)) := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum _ _ _).1 hx
    exact Submodule.sum_mem _ fun i hi => (Submodule.convex _).segment_subset (zero_mem _)
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem v hi))) (hg hi)
  rw [measureReal_def, measure_mono_null hsub (Measure.addHaar_submodule volume _ hspan),
    ENNReal.toReal_zero, mul_zero]

end TauCeti
