/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.SimpleFunc.SequenceSpace

/-!
# Finite representability of Bochner L¹ in ℓ¹

Every finite-dimensional real subspace of `L¹(μ; E)` embeds into `ℓ¹(ℕ; E)` with arbitrarily small
norm distortion, for an arbitrary measure `μ`. Thus estimates inherited under finite
representability can be transferred from the sequence space to the function space.

A finite family of integrable simple functions has one common finite partition. Weighting
its values by `μ.real` of the cells preserves the L¹ norm of every linear combination.
Infinite-mass cells contribute zero because integrability forces the functions to vanish there.
Approximating a finite-dimensional inclusion by a simple-function-valued operator gives the
finite representability theorem via `LinearIsometry.finitelyRepresentable_of_denseRange`.
No finiteness or σ-finiteness assumption on `μ` is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Chapter 4, Remark 4.2.4.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory.Measure

open TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bochner `L¹` over any measure, with values in a real normed space `E`, is finitely
representable over `ℝ` in `ℓ¹(ℕ; E)`. -/
theorem finitelyRepresentable_L1_lp (μ : Measure Ω) :
    FinitelyRepresentable ℝ (Lp E 1 μ) (lp (fun _ : ℕ ↦ E) 1) := by
  let : NormedSpace ℝ (Lp.simpleFunc E 1 μ) := Lp.simpleFunc.normedSpace
  let L : Lp.simpleFunc E 1 μ →L[ℝ] Lp E 1 μ := Lp.simpleFunc.coeToLp Ω E ℝ
  have hL (f : Lp.simpleFunc E 1 μ) : L f = (f : Lp E 1 μ) := rfl
  let I : Lp.simpleFunc E 1 μ →ₗᵢ[ℝ] Lp E 1 μ :=
    { L.toLinearMap with
      norm_map' := fun f ↦ by
        rw [ContinuousLinearMap.coe_coe, hL, AddSubgroup.norm_coe] }
  have hI : ⇑I = ((↑) : Lp.simpleFunc E 1 μ → Lp E 1 μ) := funext hL
  have hdense : DenseRange I := by
    rw [hI]
    exact Lp.simpleFunc.denseRange (by simp)
  apply (I.finitelyRepresentable_of_denseRange hdense).trans
  apply finitelyRepresentable_iff.2
  intro S _ ε hε
  -- Supply the subspace instance explicitly to align the inherited subtype structures.
  obtain ⟨T, hT⟩ := @ContinuousLinearMap.exists_lp_norm_apply_eq_of_simpleFunc
    Ω S E _ μ _ S.normedSpace _ _ _ (I.toContinuousLinearMap ∘L S.subtypeL) (fun x ↦ by
      rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hI]
      exact (x : Lp.simpleFunc E 1 μ).property)
  refine ⟨T, fun x ↦ ?_⟩
  rw [hT, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hI,
    AddSubgroup.norm_coe,
    Submodule.subtypeL_apply, Submodule.norm_coe]
  constructor <;> nlinarith [norm_nonneg x]

end MeasureTheory.Measure
