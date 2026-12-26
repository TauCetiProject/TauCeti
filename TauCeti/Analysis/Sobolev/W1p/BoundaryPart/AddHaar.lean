/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.AddHaar
public import TauCeti.Analysis.Sobolev.W1p.BoundaryPart

/-!
# `W^{1,p}_Γ(Ω)` does not depend on the choice of Haar measure

The space `W^{1,p}_Γ(Ω)` of Sobolev functions vanishing on `Γ`
(`TauCeti.w1pVanishingOnSubmodule`) is the closure in `W^{1,p}(Ω)` of the restrictions to `Ω` of
test functions on the whole space whose support is disjoint from `closure Γ`. For two additive
Haar measures `μ` and `ν`, the identity on functions `TauCeti.W1p.addHaarEquivL μ ν` is a
homeomorphism of the spaces `W^{1,p}(Ω)` built on `μ` and on `ν` which keeps every such
restriction, so it carries `W^{1,p}_Γ(Ω)` for `μ` onto `W^{1,p}_Γ(Ω)` for `ν`. No
regularity of `Ω` or of `Γ` is needed, and `p = ∞` is allowed.

## Main result

* `TauCeti.W1p.addHaarEquivL_mem_w1pVanishingOnSubmodule_iff`: the change of Haar measure
  preserves `W^{1,p}_Γ(Ω)` in both directions.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] (mu nu : Measure E) [mu.IsAddHaarMeasure]
  [nu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Γ : Set E}

/-- The change of Haar measure maps `W^{1,p}_Γ(Ω)` into `W^{1,p}_Γ(Ω)`. -/
private theorem addHaarEquivL_mem_w1pVanishingOnSubmodule {u : W1p mu Omega p}
    (hu : u ∈ w1pVanishingOnSubmodule mu Omega p Γ) :
    W1p.addHaarEquivL mu nu u ∈ w1pVanishingOnSubmodule nu Omega p Γ := by
  refine w1pVanishingOnSubmodule_subset_of_isClosed
    ((w1pVanishingOnSubmodule nu Omega p Γ).isClosed.preimage
      (W1p.addHaarEquivL mu nu).continuous) (fun φ hφ => ?_) hu
  rw [Set.mem_preimage, W1p.addHaarEquivL_restrictL, W1p.addHaarEquivL_ofTestFunctionₗ]
  exact W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule hφ

/-- **The change of Haar measure preserves vanishing on `Γ`**: `u` lies in `W^{1,p}_Γ(Ω)` for `μ`
exactly when its image lies in `W^{1,p}_Γ(Ω)` for `ν`. -/
@[simp]
theorem W1p.addHaarEquivL_mem_w1pVanishingOnSubmodule_iff {u : W1p mu Omega p} :
    W1p.addHaarEquivL mu nu u ∈ w1pVanishingOnSubmodule nu Omega p Γ ↔
      u ∈ w1pVanishingOnSubmodule mu Omega p Γ := by
  refine ⟨fun hu => ?_, addHaarEquivL_mem_w1pVanishingOnSubmodule mu nu⟩
  have h := addHaarEquivL_mem_w1pVanishingOnSubmodule nu mu hu
  rwa [← W1p.addHaarEquivL_symm, ContinuousLinearEquiv.symm_apply_apply] at h

end TauCeti
