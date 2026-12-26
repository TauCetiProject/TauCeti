/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Holder.OpenSet.Const
import TauCeti.Analysis.Holder.OpenSet.Comp.Left
public import TauCeti.Analysis.Holder.OpenSet.FDeriv
public import TauCeti.Analysis.Holder.OpenSet.Zero
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The Laplacian on Hölder spaces

Let `Ω` be an open set of a finite-dimensional real inner product space `E`. The Laplacian
`Δu = ∑ᵢ D²u(eᵢ, eᵢ)`, for an orthonormal basis `(eᵢ)`, is the metric trace of the second
derivative, a fixed continuous linear function of `D²u`. This file packages it as a continuous
linear map `C^{k+2,α}(Ω, F) → C^{k,α}(Ω, F)` for every `k`, identifies its values with Mathlib's
Laplacian of the extension by zero, bounds its operator norm by `dim E` and shows that it vanishes
on constants.

At order `k = 0` the target is identified with the bounded `α`-Hölder functions on the subtype `Ω`
by `TauCeti.CkHolderSpaceOn.zeroEquivHolderSpace`. The resulting map
`C^{2,α}(Ω, F) → C^{0,α}(Ω, F)` is `TauCeti.CkHolderSpaceOn.laplacianL`, the form used by the
Schauder theory of second-order operators.

The Laplacian is the linearization at `0` of the minimal graph operator, which the
implicit-function argument for the small-data Dirichlet problem inverts together with the
boundary trace.

## Main declarations

* `TauCeti.CkHolderSpaceOn.laplacianCkL`: the Laplacian `C^{k+2,α}(Ω, F) →L[ℝ] C^{k,α}(Ω, F)`.
* `TauCeti.CkHolderSpaceOn.laplacianCkL_apply`: it is `Δ` of the extension by zero.
* `TauCeti.CkHolderSpaceOn.norm_laplacianCkL_le`: its operator norm is at most `dim E`.
* `TauCeti.CkHolderSpaceOn.laplacianL`: the Laplacian of order zero, from `C^{2,α}(Ω, F)` to the
  bounded `α`-Hölder functions on `Ω`.
* `TauCeti.CkHolderSpaceOn.laplacianL_apply`: it equals `Δ` of a representative of the germ.
* `TauCeti.CkHolderSpaceOn.norm_laplacianL_le`: its operator norm is at most `dim E`.
-/

public noncomputable section

open Filter InnerProductSpace TopologicalSpace
open scoped NNReal Laplacian Topology

namespace TauCeti.CkHolderSpaceOn

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ}

variable (α Ω F k) in
/-- The Laplacian from `C^{k+2,α}(Ω, F)` to `C^{k,α}(Ω, F)`, the metric trace of the second
derivative. -/
def laplacianCkL : CkHolderSpaceOn (k + 2) α Ω F →L[ℝ] CkHolderSpaceOn k α Ω F :=
  compLeftL TauCeti.traceL ∘L secondFDerivL k α Ω F

/-- The Hölder Laplacian acts pointwise by the Laplacian of the extension. -/
@[simp]
theorem laplacianCkL_apply (u : CkHolderSpaceOn (k + 2) α Ω F) (x : Ω) :
    laplacianCkL α Ω F k u x = Δ u.extend x := by
  rw [TauCeti.laplacian_eq_traceL]
  simp only [laplacianCkL, ContinuousLinearMap.comp_apply, compLeftL_apply, secondFDerivL_apply]

/-- The Laplacian `C^{k+2,α}(Ω) → C^{k,α}(Ω)` has operator norm at most `dim E`. -/
theorem norm_laplacianCkL_le : ‖laplacianCkL α Ω F k‖ ≤ Module.finrank ℝ E := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) norm_secondFDerivL_le_one).trans <|
      (norm_compLeftL_le _).trans ?_
  exact ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _)
    ContinuousLinearMap.norm_traceL_apply_le

/-- The Laplacian of a constant function is zero. -/
@[simp]
theorem laplacianCkL_const (c : F) : laplacianCkL α Ω F k (const (k + 2) α Ω c) = 0 := by
  ext x
  rw [laplacianCkL_apply,
    (laplacian_congr_nhds (extend_const_eventuallyEq c x.property)).eq_of_nhds, laplacian_const,
    coe_zero, Pi.zero_apply, Pi.zero_apply]

variable (α Ω F) in
/-- The Laplacian `Δu = ∑ᵢ D²u(eᵢ, eᵢ)` as a continuous linear map from `C^{2,α}(Ω, F)` to the
bounded `α`-Hölder functions on `Ω`: the map `laplacianCkL` of order zero, with values read
through `zeroEquivHolderSpace`. -/
def laplacianL : CkHolderSpaceOn 2 α Ω F →L[ℝ] HolderSpace α Ω F :=
  zeroEquivHolderSpace.toLinearIsometry.toContinuousLinearMap ∘L laplacianCkL α Ω F 0

/-- The order-zero identification recovers the bounded Hölder Laplacian. -/
@[simp]
theorem zeroEquivHolderSpace_laplacianCkL (u : CkHolderSpaceOn 2 α Ω F) :
    zeroEquivHolderSpace (laplacianCkL α Ω F 0 u) = laplacianL α Ω F u := by
  rw [laplacianL, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]

/-- The Laplacian of an element of `C^{2,α}(Ω)` agrees on `Ω` with the Laplacian of its zero
extension. -/
theorem laplacianL_apply_eq_laplacian_extend (u : CkHolderSpaceOn 2 α Ω F) (x : Ω) :
    laplacianL α Ω F u x = Δ u.extend x := by
  rw [← zeroEquivHolderSpace_laplacianCkL, zeroEquivHolderSpace_apply, laplacianCkL_apply]

/-- The Laplacian of an element of `C^{2,α}(Ω)` is determined by its germ at the evaluation
point. -/
theorem laplacianL_apply (u : CkHolderSpaceOn 2 α Ω F) (x : Ω) {g : E → F}
    (hg : u.extend =ᶠ[𝓝 (x : E)] g) :
    laplacianL α Ω F u x = Δ g x :=
  (laplacianL_apply_eq_laplacian_extend u x).trans (laplacian_congr_nhds hg).eq_of_nhds

/-- The Laplacian `C^{2,α}(Ω) → C^{0,α}(Ω)` has operator norm at most `dim E`. -/
theorem norm_laplacianL_le : ‖laplacianL α Ω F‖ ≤ Module.finrank ℝ E := by
  rw [laplacianL, LinearIsometry.norm_toContinuousLinearMap_comp]
  exact norm_laplacianCkL_le

/-- The Laplacian of a constant function is zero. -/
@[simp]
theorem laplacianL_const (c : F) : laplacianL α Ω F (const 2 α Ω c) = 0 := by
  rw [← zeroEquivHolderSpace_laplacianCkL, laplacianCkL_const, map_zero]

end TauCeti.CkHolderSpaceOn
