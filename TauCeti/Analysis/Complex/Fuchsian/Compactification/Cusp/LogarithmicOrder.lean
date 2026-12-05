/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate
import TauCeti.Analysis.Meromorphic.LogarithmicOrder

/-!
# Cusp orders from logarithmic growth

For a meromorphic function on a compactified Fuchsian quotient, its order at a cusp of width
`w` is the limit of `log ‖f(σ⁻¹τ)‖ / log ‖exp(2πiτ/w)‖` as `Im τ → ∞`.
Thus a norm asymptotic in the cusp scaling determines the actual integer order, including its
width normalization. The statement uses the existing order valuation of meromorphic functions.
-/

public section

open Filter Function Topology UpperHalfPlane TauCeti.RiemannSurface
open TauCeti.Subgroup.CuspDatum
open scoped MatrixGroups

namespace Subgroup.CompactifiedQuotient

/-- The logarithmic slope in the local q-coordinate is the integer order at the cusp.
The hypothesis on the order excludes the zero function. -/
theorem tendsto_log_norm_finitePart_div_log_norm_qParam
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] (D : Γ.CuspDatum)
    (F : MeromorphicFunction Γ.CompactifiedQuotient) {n : ℤ}
    (hn : MeromorphicFunction.order (ofCusp D.cuspOrbit) F = n) :
    Tendsto (fun τ : ℍ ↦
      Real.log ‖F.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • τ)))‖ /
        Real.log ‖Periodic.qParam D.width τ‖) atImInfty (𝓝 (n : ℝ)) := by
  let f : ℍ → ℂ := fun z ↦ F.finitePart (ofQuotient (Quotient.mk _ z))
  have hm := (meromorphicAt_ofCusp_iff (F := F.finitePart) D fun _ ↦ rfl).mp
    (F.meromorphicAt_finitePart _)
  have ho : _root_.meromorphicOrderAt (cuspExtension D f) 0 = n := by
    rw [← meromorphicOrderAt_ofCusp (F := F.finitePart) D (fun _ ↦ rfl)]
    exact (MeromorphicFunction.order_apply _ F).symm.trans hn
  have h := (hm.tendsto_log_norm_div_log_norm_sub ho).comp
    (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty D.width_pos)
  have hinv (g : MulAction.stabilizer Γ D.cusp) (z : ℍ) : f (g • z) = f z := by
    exact congrArg (fun p ↦ F.finitePart (ofQuotient p))
      (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit z (g : Γ))))
  have heq (τ : ℍ) : cuspExtension D f (Periodic.qParam D.width τ) =
      f (D.scaling⁻¹ • τ) := by
    simpa only [coordinate_apply, smul_inv_smul] using
      cuspExtension_coordinate D f hinv (D.scaling⁻¹ • τ)
  exact h.congr (fun τ ↦ by rw [Function.comp_apply, sub_zero, heq])

end Subgroup.CompactifiedQuotient
