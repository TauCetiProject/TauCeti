/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Germ
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Basic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap

/-!
# Meromorphic germs in the uniformizing coordinate of a complex torus

`PeriodPair.uniformizingGerm` pulls a meromorphic function on `ℂ / Λ` back along the quotient
projection and takes its germ at `z : ℂ`. For the descent of an elliptic function this recovers
the original germ, so one can differentiate in the uniformizing coordinate even at a pole.
-/

public noncomputable section

open Filter TauCeti TauCeti.RiemannSurface

namespace PeriodPair

/-- The embedding of the meromorphic function field of `ℂ / Λ` into germs at `z` on its cover. -/
def uniformizingGerm (L : PeriodPair) (z : ℂ) :
    MeromorphicFunction (AddAction.orbitRel.Quotient L.lattice ℂ) →ₐ[ℂ]
      meromorphicGerms ℂ z := by
  have hz : chartAt ℂ z z = z := by simp
  refine (AlgEquiv.cast (R := ℂ) (A := fun b ↦ meromorphicGerms ℂ b) hz).toAlgHom.comp
    ((MeromorphicFunction.toChartGerm z).comp
      (MeromorphicFunction.comap _ (L.isLocalDiffeomorph_mk.mdifferentiable one_ne_zero) ?_))
  obtain ⟨x, hx⟩ :=
    ((tendsto_mk_nhdsNE (L := L) z).eventually eventually_mem_nhdsWithin).exists
  exact ⟨x, z, hx⟩

/-- Pulling the descent of an elliptic function back to the cover recovers its germ at `z`. -/
@[simp]
theorem IsEllipticFunction.uniformizingGerm_toMeromorphicFunction {L : PeriodPair}
    {f : ℂ → ℂ} (hf : L.IsEllipticFunction f) (z : ℂ) :
    L.uniformizingGerm z hf.toMeromorphicFunction =
      meromorphicGerms.mk f (hf.meromorphic z) := by
  rw [uniformizingGerm, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.comp_apply,
    MeromorphicFunction.cast_toChartGerm, meromorphicGerms.mk_eq_mk_iff,
    MeromorphicFunction.finitePart_comap]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, Function.comp_def]
  exact hf.eventuallyEq_finitePart_toMeromorphicFunction_comp_mk.symm.filter_mono
    (nhdsNE_le_codiscrete z)

end PeriodPair
