/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Scalar inclusions into finite supremum spaces

The coordinatewise scalar inclusion is a real linear isometry from a finite real supremum
space into the corresponding supremum space over any `RCLike` field. It transports bounds
on real subspaces to complex coordinate spaces without changing the norm.
More generally, scalar families embed isometrically into families valued in any seminormed
space over the same field with nonzero seminorm.
-/

public noncomputable section

namespace TauCeti

/-- Coordinatewise real scalar inclusion, as a linear isometry for the finite supremum norms. -/
def piOfRealLI (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] : (ι → ℝ) →ₗᵢ[ℝ] (ι → 𝕜) :=
  { LinearMap.piMap (fun _ ↦ (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).toLinearMap) with
    norm_map' x := by simp [Pi.norm_def, RCLike.ofRealLI_apply] }

@[simp]
theorem piOfRealLI_apply (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (x : ι → ℝ) (i : ι) :
    piOfRealLI 𝕜 ι x i = (x i : 𝕜) :=
  (rfl)

/-- Finite scalar supremum spaces embed linearly isometrically into the corresponding
products of any real or complex seminormed space with nonzero seminorm. -/
theorem nonempty_linearIsometry_pi_scalar {𝕜 E ι : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NontrivialTopology E] [Fintype ι] :
    Nonempty ((ι → 𝕜) →ₗᵢ[𝕜] (ι → E)) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  let L := LinearIsometry.toSpanSingleton 𝕜 E hv
  exact ⟨(L.toLinearMap.compLeft ι).toLinearIsometry
    (Isometry.piMap (fun _ : ι ↦ ⇑L) fun _ ↦ L.isometry)⟩

end TauCeti
