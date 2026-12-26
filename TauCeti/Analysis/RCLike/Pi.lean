/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Normed.Operator.LinearIsometry.Pi

/-!
# Real coordinate inclusions into real or complex supremum spaces

The coordinatewise scalar inclusion is a real linear isometry from a finite real supremum
space into the corresponding supremum space over any `RCLike` field. It transports bounds
on real subspaces to complex coordinate spaces without changing the norm.
-/

public noncomputable section

namespace TauCeti

/-- Coordinatewise real scalar inclusion, as a linear isometry for the finite supremum norms. -/
def piOfRealLI (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] : (ι → ℝ) →ₗᵢ[ℝ] (ι → 𝕜) :=
  LinearIsometry.piMap fun _ ↦ RCLike.ofRealLI

@[simp]
theorem piOfRealLI_apply (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (x : ι → ℝ) (i : ι) :
    piOfRealLI 𝕜 ι x i = (x i : 𝕜) := by
  simp [piOfRealLI, RCLike.ofRealLI_apply]

end TauCeti
