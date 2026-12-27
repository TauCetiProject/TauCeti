/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import Mathlib.Algebra.Order.Module.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.PointwiseNorm

/-!
# Truncations of local Sobolev functions

For every exponent `p`, the class `W^{1,p}_loc(Ω)` of real functions on an open subset `Ω` of a
finite-dimensional real normed space is a lattice: it contains `|u|`, `max u v`, `min u v`, `u⁺`,
`u⁻` and the bounded truncations `max a (min u b)` of its members `u` and `v`. The absolute value is
the case of real functions of the pointwise norm of a map into a real inner product space
(`TauCeti.MemW1pLoc.norm`), whose weak derivative is pointwise at most that of the map.

The weak derivatives of these functions are computed in
`TauCeti.Analysis.Sobolev.WeakDeriv.Truncation`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞}

/-- The pointwise norm of a member of `W^{1,p}_loc(Ω; F)`, for a real inner product space `F`, is a
member of `W^{1,p}_loc(Ω)`. -/
protected theorem MemW1pLoc.norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u : E → F} (hu : MemW1pLoc p Ω u μ) : MemW1pLoc p Ω (fun x ↦ ‖u x‖) μ := by
  obtain ⟨huL, Du, hDu, hDuL⟩ := memW1pLoc_iff.1 hu
  refine memW1pLoc_iff.2 ⟨memLpLoc_iff.2 fun K hK hKc ↦ (memLpLoc_iff.1 huL K hK hKc).norm,
    _, hDu.norm, hDuL.of_le hDu.norm.locallyIntegrableOn_deriv.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)⟩
  exact norm_inv_smul_innerSL_comp_le (u x) (Du x)

variable {u v : E → ℝ}

/-- The absolute value of a local Sobolev function is one. -/
protected theorem MemW1pLoc.abs (hu : MemW1pLoc p Ω u μ) : MemW1pLoc p Ω (fun x ↦ |u x|) μ := by
  simpa only [Real.norm_eq_abs] using hu.norm

/-- The maximum of two local Sobolev functions is one. -/
protected theorem MemW1pLoc.max (hu : MemW1pLoc p Ω u μ) (hv : MemW1pLoc p Ω v μ) :
    MemW1pLoc p Ω (fun x ↦ max (u x) (v x)) μ := by
  refine (((hu.add hv).add (hu.sub hv).abs).const_smul 2⁻¹).congr fun x _ ↦ ?_
  simpa only [abs_sub_comm (v x), Pi.smul_apply, Pi.add_apply, Pi.sub_apply] using
    sup_eq_half_smul_add_add_abs_sub' ℝ (u x) (v x)

/-- The minimum of two local Sobolev functions is one. -/
protected theorem MemW1pLoc.min (hu : MemW1pLoc p Ω u μ) (hv : MemW1pLoc p Ω v μ) :
    MemW1pLoc p Ω (fun x ↦ min (u x) (v x)) μ :=
  (hu.neg.max hv.neg).neg.congr fun x _ ↦ by simp [max_neg_neg]

/-- The positive part of a local Sobolev function is one. -/
protected theorem MemW1pLoc.posPart (hu : MemW1pLoc p Ω u μ) :
    MemW1pLoc p Ω (fun x ↦ (u x)⁺) μ := by
  simpa only [posPart_def] using hu.max (memW1pLoc_const 0)

/-- The negative part of a local Sobolev function is one. -/
protected theorem MemW1pLoc.negPart (hu : MemW1pLoc p Ω u μ) :
    MemW1pLoc p Ω (fun x ↦ (u x)⁻) μ := by
  simpa only [Pi.neg_apply, posPart_neg] using hu.neg.posPart

/-- The truncation `max a (min u b)` of a local Sobolev function at constant levels is one. -/
theorem MemW1pLoc.const_max_min_const (hu : MemW1pLoc p Ω u μ) (a b : ℝ) :
    MemW1pLoc p Ω (fun x ↦ max a (min (u x) b)) μ :=
  (memW1pLoc_const a).max (hu.min (memW1pLoc_const b))

end TauCeti
