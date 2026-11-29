/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Analysis.Sobolev.Local.Basic
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Examples
import TauCeti.Analysis.Sobolev.Local.W1p

/-!
# Critical inverse-norm and radial singularities in local Sobolev classes

On a finite-dimensional real inner product space of dimension `d ≥ 2`, the normalized radial map
`NormedSpace.normalize : E → E` (`x ↦ ‖x‖⁻¹ • x`) belongs to `TauCeti.MemWkpLoc p U 1` near the
origin if and only if `p < d` (`TauCeti.memWkpLoc_one_normalize_iff`), matching the critical local
`Lᵖ` threshold from `TauCeti.memW1pLoc_norm_inv_smul_iff`.

## Main declarations

* `TauCeti.memWkpLoc_one_normalize`: `NormedSpace.normalize` is in `W^{1,p}_loc` everywhere for
  `p < dim E` when `1 < dim E`.
* `TauCeti.not_memWkpLoc_one_normalize`: `NormedSpace.normalize` is not in `W^{1,p}_loc` near `0`
  for `dim E ≤ p` when `1 < dim E`.
* `TauCeti.memWkpLoc_one_normalize_iff`: characterization `MemWkpLoc p U 1 NormedSpace.normalize ↔
  p < dim E` near the origin for `1 < dim E`.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

section RadialSingularity

section Normalize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {p : ENNReal} {U : Set E}

/-- In dimension `d ≥ 2`, the normalized radial map `NormedSpace.normalize` (`x ↦ ‖x‖⁻¹ • x`)
lies in `MemWkpLoc p U 1` on every set whenever `p < d`. -/
theorem memWkpLoc_one_normalize (hd : 1 < Module.finrank ℝ E) (hp : p < Module.finrank ℝ E) :
    MemWkpLoc p U 1 (NormedSpace.normalize : E → E) :=
  (memWkpLoc_one_iff_memW1pLoc.2 <|
    (memW1pLoc_norm_inv_smul_iff (μ := volume) (Ω := (⊤ : Opens E)) hd
      (Set.mem_univ 0)).2 hp).mono (Set.subset_univ U)

/-- In dimension `d ≥ 2`, the normalized radial map `NormedSpace.normalize` is not in
`MemWkpLoc p U 1` for any `p ≥ d` when `0 ∈ interior U`. -/
theorem not_memWkpLoc_one_normalize (hd : 1 < Module.finrank ℝ E)
    (hp : Module.finrank ℝ E ≤ p) (h0 : (0 : E) ∈ interior U) :
    ¬ MemWkpLoc p U 1 (NormedSpace.normalize : E → E) := fun h =>
  not_lt.2 hp <|
    (memW1pLoc_norm_inv_smul_iff (μ := volume) (Ω := Opens.interior U) hd h0).1
      (memWkpLoc_one_iff_memW1pLoc.1 (h.mono interior_subset))

/-- **Critical exponent for `NormedSpace.normalize`.** On a finite-dimensional real inner product
space of dimension `d ≥ 2`, `NormedSpace.normalize` lies in `MemWkpLoc p U 1` on any set whose
interior contains the origin iff `p < d`. -/
theorem memWkpLoc_one_normalize_iff (hd : 1 < Module.finrank ℝ E) (h0 : (0 : E) ∈ interior U) :
    MemWkpLoc p U 1 (NormedSpace.normalize : E → E) ↔ p < Module.finrank ℝ E :=
  ⟨fun h => not_le.1 fun hp => not_memWkpLoc_one_normalize hd hp h0 h,
    fun hp => memWkpLoc_one_normalize hd hp⟩

end Normalize

end RadialSingularity

end TauCeti
