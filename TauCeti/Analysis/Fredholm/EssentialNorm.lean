/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Calkin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The distance to the compact operators from Fredholm conditions

Let `T : H → K` be a bounded operator between complex Hilbert spaces and `c ≥ 0`. If `t - T† T` is
a Fredholm operator on `H` for every real `t > c²`, then some compact operator `L : H → K` satisfies
`‖T - L‖ ≤ c`
(`ContinuousLinearMap.exists_isCompactOperator_norm_sub_le_of_forall_isFredholm`). So the distance
from `T` to the compact operators, its *essential norm*, is at most `c`, and this bound is attained.

This turns the Fredholm theory of a class of operators into norm estimates modulo compact operators.
For instance, `t - P* P` is elliptic for a pseudodifferential operator `P` of order `0` as soon as
`t` exceeds the squared norms of the principal symbol of `P`.

For `c > 0` the compact operator is `L = T g(S)`, with `S = T† T` and
`g(t) = 1 - c / √(max t c²)`, a continuous function that vanishes for `t ≤ c²`. By Atkinson's
theorem (`TauCeti.CalkinAlgebra.isUnit_mk_iff`) the hypothesis says that the class of `S` in the
Calkin algebra has no spectrum beyond `c²`. There `g(S)` becomes `0`, that is, `g(S)` is compact
(`ContinuousLinearMap.isCompactOperator_cfc_of_forall_isFredholm`).
On the other hand `‖T (1 - g(S))‖²` is the norm of `(1 - g(S)) S (1 - g(S))`, which is at most the
supremum of `t c² / max t c² ≤ c²` over `t ≥ 0`. The case `c = 0` follows since the compact
operators are closed.

## Main results

* `ContinuousLinearMap.isCompactOperator_cfc_of_forall_isFredholm`: if `t - S` is Fredholm for every
  real `t > a` and `g` vanishes on `(-∞, a]`, then `g(S)` is compact.
* `ContinuousLinearMap.exists_isCompactOperator_norm_sub_le_of_forall_isFredholm`: if `t - T† T` is
  Fredholm for every real `t > c²`, some compact operator is at distance at most `c` from `T`.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer, 1990, Chapter XI, §2
  (Fredholm operators and the Calkin algebra).
-/

public section

open TauCeti
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Compactness of the functional calculus from Fredholm conditions.** Let `S` be a bounded
operator on a complex Hilbert space. If `t - S` is Fredholm for every real `t > a`, and `g` vanishes
on `(-∞, a]`, then `g(S)` is compact in the continuous functional calculus. This has content for
`S` self-adjoint and `g` continuous on its spectrum, as otherwise `cfc g S = 0`. -/
theorem isCompactOperator_cfc_of_forall_isFredholm {S : H →L[ℂ] H} {a : ℝ}
    (h : ∀ t : ℝ, a < t → ((t : ℂ) • (1 : H →L[ℂ] H) - S).IsFredholm) {g : ℝ → ℝ}
    (hg0 : ∀ t ≤ a, g t = 0) : IsCompactOperator (cfc g S : H →L[ℂ] H) := by
  by_cases hS : IsSelfAdjoint S
  swap
  · rw [cfc_apply_of_not_predicate S hS]
    exact isCompactOperator_zero
  by_cases hg : ContinuousOn g (spectrum ℝ S)
  swap
  · rw [cfc_apply_of_not_continuousOn S hg]
    exact isCompactOperator_zero
  have hπ : IsSelfAdjoint (CalkinAlgebra.mk ℂ H S) := by
    rw [isSelfAdjoint_iff, ← CalkinAlgebra.mk_star, hS.star_eq]
  have hgc : ContinuousOn (fun z : ℂ ↦ (g z.re : ℂ)) (spectrum ℂ S) :=
    Complex.continuous_ofReal.comp_continuousOn
      (hg.comp Complex.continuous_re.continuousOn fun _ ↦ hS.spectrumRestricts.apply_mem)
  have hmap := (CalkinAlgebra.mkStarAlgHom H).map_cfc (fun z : ℂ ↦ (g z.re : ℂ)) S
    hgc (by simpa using CalkinAlgebra.continuous_mk) hS.isStarNormal
    (by simpa using hπ.isStarNormal)
  rw [CalkinAlgebra.coe_mkStarAlgHom] at hmap
  rw [← CalkinAlgebra.mk_eq_zero_iff, cfc_real_eq_complex g hS, hmap,
    ← cfc_zero ℂ (CalkinAlgebra.mk ℂ H S)]
  refine cfc_congr fun z hz ↦ ?_
  -- The spectrum of the self-adjoint class of `S` is real, and beyond `a` the class of `t - S` is
  -- invertible.
  have hre : z = z.re := hπ.mem_spectrum_eq_re hz
  have hza : z.re ≤ a := not_lt.1 fun hat ↦ spectrum.mem_iff.1 hz <| by
    have hu := CalkinAlgebra.isUnit_mk_iff.2 (h z.re hat)
    rwa [map_sub, map_smul, map_one, ← hre, ← Algebra.algebraMap_eq_smul_one] at hu
  simp [hg0 _ hza]

/-- The case `0 < c` of
`ContinuousLinearMap.exists_isCompactOperator_norm_sub_le_of_forall_isFredholm`. -/
private theorem exists_isCompactOperator_norm_sub_le_of_pos (T : H →L[ℂ] K) {c : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, c ^ 2 < t → ((t : ℂ) • (1 : H →L[ℂ] H) - adjoint T ∘L T).IsFredholm) :
    ∃ L : H →L[ℂ] K, IsCompactOperator L ∧ ‖T - L‖ ≤ c := by
  set S := adjoint T ∘L T
  have hS : 0 ≤ S := nonneg_iff_isPositive.2 (isPositive_adjoint_comp_self T)
  have hSa : IsSelfAdjoint S := hS.isSelfAdjoint
  have hmax (t : ℝ) : 0 < max t (c ^ 2) := lt_max_of_lt_right (by positivity)
  let f : ℝ → ℝ := fun t ↦ c / √(max t (c ^ 2))
  have hf : Continuous f :=
    continuous_const.div (by fun_prop) fun t ↦ (Real.sqrt_pos.2 (hmax t)).ne'
  have hL : IsCompactOperator (cfc (fun t ↦ 1 - f t) S : H →L[ℂ] H) :=
    isCompactOperator_cfc_of_forall_isFredholm h fun t ht ↦ by
      simp [f, max_eq_right ht, Real.sqrt_sq hc.le, hc.ne']
  refine ⟨T ∘L cfc (fun t ↦ 1 - f t) S, hL.clm_comp T, ?_⟩
  -- `T - T (1 - f(S)) = T f(S)`, and `(T f(S))† (T f(S)) = f(S) S f(S)`.
  have hsub : T - T ∘L cfc (fun t ↦ 1 - f t) S = T ∘L cfc f S := by
    rw [cfc_sub (fun _ ↦ 1) f S, cfc_const_one ℝ S, comp_sub, one_def, comp_id, sub_sub_cancel]
  have hfa : adjoint (cfc f S) = cfc f S := IsSelfAdjoint.cfc.adjoint_eq
  have hprod : adjoint (T ∘L cfc f S) ∘L (T ∘L cfc f S) = cfc (fun t ↦ f t * t * f t) S := by
    rw [cfc_mul (fun t ↦ f t * t) f S, cfc_mul f (fun t ↦ t) S, cfc_id' ℝ S, adjoint_comp, hfa]
    simp only [S, mul_def, comp_assoc]
  rw [hsub, ← sq_le_sq₀ (norm_nonneg _) hc.le, sq, ← norm_adjoint_comp_self, hprod]
  refine norm_cfc_le (by positivity) fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hS ht
  have hval : f t * t * f t = c ^ 2 * (t / max t (c ^ 2)) := by
    have : f t * t * f t = c ^ 2 * (t / √(max t (c ^ 2)) ^ 2) := by simp only [f]; ring
    rw [this, Real.sq_sqrt (hmax t).le]
  rw [hval, Real.norm_of_nonneg (mul_nonneg (sq_nonneg c) (div_nonneg ht0 (hmax t).le))]
  exact mul_le_of_le_one_right (sq_nonneg c) (div_le_one_of_le₀ (le_max_left _ _) (hmax t).le)

/-- **Distance to the compact operators from Fredholm conditions.** Let `T : H → K` be a bounded
operator between complex Hilbert spaces and `c ≥ 0`. If `t - T† T` is Fredholm for every real
`t > c²`, there is a compact operator `L : H → K` with `‖T - L‖ ≤ c`. -/
theorem exists_isCompactOperator_norm_sub_le_of_forall_isFredholm (T : H →L[ℂ] K) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ t : ℝ, c ^ 2 < t → ((t : ℂ) • (1 : H →L[ℂ] H) - adjoint T ∘L T).IsFredholm) :
    ∃ L : H →L[ℂ] K, IsCompactOperator L ∧ ‖T - L‖ ≤ c := by
  rcases hc.eq_or_lt with rfl | hc
  · -- `T` is a limit of compact operators, so it is compact.
    refine ⟨T, ?_, by simp⟩
    refine isClosed_setOfPred_isCompactOperator.closure_subset
      (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
    obtain ⟨L, hL, hTL⟩ := exists_isCompactOperator_norm_sub_le_of_pos T (half_pos hε) fun t ht ↦
      h t (by simpa using (sq_nonneg _).trans_lt ht)
    exact ⟨L, hL, by rw [dist_eq_norm]; linarith⟩
  · exact exists_isCompactOperator_norm_sub_le_of_pos T hc h

end ContinuousLinearMap
