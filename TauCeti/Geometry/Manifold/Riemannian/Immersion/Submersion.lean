/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal

/-!
# The second fundamental form at a submersion point

The second fundamental form vanishes wherever the differential is surjective, for every
ambient connection. In particular every local Riemannian isometry is a minimal immersion.
-/

public section

open Bundle Manifold
open scoped ContDiff

namespace TauCeti

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (TangentSpace J : N → Type _)} {f : M → N}

/-- At a point where the differential is surjective the second fundamental form vanishes. -/
theorem immersionSecondFundamentalFormAt_eq_zero_of_mfderiv_surjective {x : M}
    (hf : Function.Surjective (mfderiv I J f x)) :
    immersionSecondFundamentalFormAt (I := I) cov f x = 0 := by
  ext v w
  have h := immersionSecondFundamentalFormAt_mem (cov := cov) (f := f) (x := x) v w
  simpa only [orthogonalNormalSpace_def, LinearMap.range_eq_top.mpr hf,
    Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, zero_apply] using h

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- A local Riemannian isometry is minimal for every ambient Levi-Civita connection. -/
theorem IsLocalRiemannianIsometry.isMinimalImmersion (hf : IsLocalRiemannianIsometry I J f)
    (hcov : cov.IsLeviCivitaConnection) : IsMinimalImmersion I cov f :=
  isMinimalImmersion_of_secondFundamentalFormAt_eq_zero (I := I) hcov (hf.contMDiff.of_le (by simp))
    hf.inner_mfderiv (fun x ↦ immersionSecondFundamentalFormAt_eq_zero_of_mfderiv_surjective
      (hf.mfderiv_surjective x))

end TauCeti
