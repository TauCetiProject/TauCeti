/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Derivative of a multilinear map evaluated on a moving slot

The parameter derivative of a family of continuous multilinear maps evaluated
on a moving input has one term from the map and one term from the moving slot.
-/

public section

open Function

namespace HasDerivAt

/-- Differentiate a family of multilinear maps evaluated on one moving input,
while all other inputs remain fixed. -/
theorem continuousMultilinearMap_update {𝕜 E G ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [Finite ι] [DecidableEq ι]
    {A : 𝕜 → ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G}
    {S : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G} {c : 𝕜 → E} {c' : E} {t : 𝕜}
    (hA : HasDerivAt A S t) (hc : HasDerivAt c c' t) (u : ι → E) (i : ι) :
    HasDerivAt (fun s ↦ A s (update u i (c s)))
      (S (update u i (c t)) + A t (update u i c')) t := by
  let := Fintype.ofFinite ι
  have hInputs (j : ι) : HasDerivAt (fun s ↦ update u i (c s) j)
      (if j = i then c' else 0) t := by
    by_cases hj : j = i
    · subst j
      simpa using hc
    · simpa [update_of_ne hj, hj] using hasDerivAt_const t (u j)
  have hd := hA.hasFDerivAt.continuousMultilinearMap_apply (fun j ↦ (hInputs j).hasFDerivAt)
  apply hd.hasDerivAt.congr_deriv
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one, sum_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right hj]
    exact (A t).map_coord_zero j (update_self ..)
  · simp

end HasDerivAt
