/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.MeasureTheory.Function.Lp.AeMem
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry

/-!
# Bochner spaces with values in a submodule

For a target submodule `S`, `Submodule.lp` is the submodule of ambient `Lᵖ` classes whose
values belong to `S` almost everywhere. `Submodule.lpEquiv` identifies it linearly and
isometrically with `Lp S p μ`. Neither this identification nor its representative formulas
requires `S` to be closed. When `S` is closed, so is `S.lp p μ`; when `S` is complete,
its Bochner subspace is complete.

This allows integration and approximation in a closed target subspace to use its native
Bochner space, while retaining the ambient representatives and norm.

For a closed subspace `S`, a class lies in `S.lp p μ` exactly when it vanishes in
`Lᵖ(μ; E ⧸ S)` (`Submodule.mkQL_compLp_eq_zero_iff`). Simple classes lift almost isometrically
from `Lᵖ(μ; E ⧸ S)` (`Submodule.exists_sub_mem_lp_norm_le`): a simple class `f` differs by an
element of `S.lp p μ` from a class whose norm is at most `1 + ε` times the norm of the image of
`f` in `Lᵖ(μ; E ⧸ S)`.

A finite-dimensional linear family of simple classes takes values almost everywhere in one
finite-dimensional fibre subspace (`LinearMap.exists_finiteDimensional_forall_mem_lp`).

## Implementation notes

The construction uses `LinearIsometry.compLpₗᵢ` for the subtype inclusion and Mathlib's
`LinearIsometry.equivRange`. The quotient lift is built value by value on the finitely many
values of a simple function.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 1.2 (Bochner spaces with values in a subspace) and Section 2.1
  (almost isometric lifts of simple functions to a quotient).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace Submodule

variable {α 𝕜 E : Type*} [MeasurableSpace α] [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (S : Submodule 𝕜 E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α)

/-- The ambient `Lᵖ` classes with values almost everywhere in a target submodule. -/
def lp : Submodule 𝕜 (Lp E p μ) :=
  (S.subtypeₗᵢ.compLpₗᵢ p μ).toLinearMap.range

variable {p μ}

/-- Membership in the target submodule of `Lᵖ` is exactly a.e. membership of the values. -/
@[simp]
theorem mem_lp_iff (f : Lp E p μ) :
    f ∈ S.lp p μ ↔ ∀ᵐ x ∂μ, f x ∈ S := by
  classical
  constructor
  · rintro ⟨g, rfl⟩
    filter_upwards [S.subtypeₗᵢ.coeFn_compLpₗᵢ g] with x hx
    simpa only [LinearIsometry.coe_toLinearMap, hx, coe_subtypeₗᵢ, subtype_apply] using
      (g x).property
  · intro hf
    let g : α → S := fun x ↦ if hx : f x ∈ S then ⟨f x, hx⟩ else 0
    have hg : (fun x ↦ (g x : E)) =ᵐ[μ] f := by
      filter_upwards [hf] with x hx
      simp [g, hx]
    have hgm : AEStronglyMeasurable g μ :=
      (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).1
        ((Lp.aestronglyMeasurable f).congr hg.symm)
    have hgp : MemLp g p μ := (Lp.memLp f).congr_norm hgm (by
      filter_upwards [hg] with x hx
      exact congrArg norm hx.symm)
    refine ⟨hgp.toLp g, Lp.ext ?_⟩
    filter_upwards [S.subtypeₗᵢ.coeFn_compLpₗᵢ (hgp.toLp g), hgp.coeFn_toLp, hg]
      with x hx₁ hx₂ hx₃
    exact hx₁.trans ((congrArg Subtype.val hx₂).trans hx₃)

/-- The class of an `Lᵖ` function lies in the target submodule exactly when the function takes
values in the submodule almost everywhere. -/
@[simp high]
theorem toLp_mem_lp_iff {f : α → E} (hf : MemLp f p μ) :
    hf.toLp f ∈ S.lp p μ ↔ ∀ᵐ x ∂μ, f x ∈ S := by
  rw [mem_lp_iff]
  refine Filter.eventually_congr ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- Closed target submodules give closed submodules of the ambient Bochner space. -/
theorem isClosed_lp (hS : IsClosed (S : Set E)) :
    IsClosed (S.lp p μ : Set (Lp E p μ)) := by
  convert Lp.isClosed_setOf_ae_mem (p := p) (μ := μ) hS using 1
  ext f
  exact S.mem_lp_iff f

variable (p μ)

/-- The native Bochner space of a target submodule is isometric to the ambient classes
whose values belong to that submodule almost everywhere. -/
def lpEquiv : Lp S p μ ≃ₗᵢ[𝕜] S.lp p μ :=
  (S.subtypeₗᵢ.compLpₗᵢ p μ).equivRange

variable {p μ}

/-- The ambient class of `lpEquiv` is postcomposition with the subtype inclusion. -/
@[simp]
theorem coe_lpEquiv_apply (f : Lp S p μ) :
    (S.lpEquiv p μ f : Lp E p μ) = S.subtypeₗᵢ.compLpₗᵢ p μ f :=
  (rfl)

/-- Representatives of `lpEquiv` agree a.e. with inclusion of the subspace-valued
representative. -/
theorem coeFn_lpEquiv (f : Lp S p μ) :
    ((S.lpEquiv p μ f : Lp E p μ) : α → E) =ᵐ[μ] fun x ↦ (f x : E) := by
  rw [coe_lpEquiv_apply]
  exact S.subtypeₗᵢ.coeFn_compLpₗᵢ f

/-- The inverse identification lifts the ambient representative almost everywhere. -/
theorem coeFn_lpEquiv_symm (f : S.lp p μ) :
    (fun x ↦ ((S.lpEquiv p μ).symm f x : E)) =ᵐ[μ] (f : Lp E p μ) := by
  have h := S.coeFn_lpEquiv ((S.lpEquiv p μ).symm f)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- A complete target subspace gives a complete subspace of ambient `Lᵖ`. -/
instance completeSpace_lp [CompleteSpace S] : CompleteSpace (S.lp p μ) :=
  (S.lpEquiv p μ).symm.toIsometryEquiv.completeSpace

section Quotient

variable {α 𝕜 E : Type*} [MeasurableSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}
  (S : Submodule 𝕜 E) [IsClosed (S : Set E)]

/-- A class in `Lᵖ(μ; E)` vanishes modulo a closed subspace `S` exactly when its values belong to
`S` almost everywhere. -/
theorem mkQL_compLp_eq_zero_iff (f : Lp E p μ) : S.mkQL.compLp f = 0 ↔ f ∈ S.lp p μ := by
  rw [mem_lp_iff, Lp.eq_zero_iff_ae_eq_zero]
  refine Filter.eventually_congr ?_
  filter_upwards [S.mkQL.coeFn_compLp f] with x hx
  rw [hx, Pi.zero_apply, mkQL_apply, mkQ_apply, Quotient.mk_eq_zero]

/-- **Almost isometric lifts from a quotient.** For a closed subspace `S`, every simple class `f`
in `Lᵖ(μ; E)` differs by a class with values in `S` from a class whose norm is at most `1 + ε`
times the norm of `f` modulo `S`, that is, of its image in `Lᵖ(μ; E ⧸ S)`. -/
theorem exists_sub_mem_lp_norm_le (f : Lp.simpleFunc E p μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Lp E p μ, (f : Lp E p μ) - g ∈ S.lp p μ ∧
      ‖g‖ ≤ (1 + ε) * ‖S.mkQL.compLp (f : Lp E p μ)‖ := by
  -- Lift each value of the quotient almost isometrically.
  have hlift (v : E ⧸ S) : ∃ w : E, Quotient.mk w = v ∧ ‖w‖ ≤ (1 + ε) * ‖v‖ := by
    rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨w, hw, hwv⟩ := Quotient.norm_mk_lt v (mul_pos hε (norm_pos_iff.2 hv))
    exact ⟨w, hw, by linarith⟩
  choose ℓ hℓS hℓ using hlift
  set g₀ := (Lp.simpleFunc.toSimpleFunc f).map fun y ↦ ℓ (Quotient.mk y)
  have hg₀ : MemLp g₀ p μ := (Lp.simpleFunc.memLp f).of_le_mul (c := 1 + ε)
    g₀.aestronglyMeasurable (.of_forall fun x ↦ by
      simp only [g₀, SimpleFunc.map_apply]
      exact (hℓ _).trans (by gcongr; exact Quotient.norm_mk_le (S := S) _))
  have hf := Lp.simpleFunc.toSimpleFunc_eq_toFun f
  refine ⟨hg₀.toLp g₀, (S.mem_lp_iff _).2 ?_, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  · filter_upwards [hf, hg₀.coeFn_toLp, Lp.coeFn_sub (f : Lp E p μ) (hg₀.toLp g₀)]
      with x hfx hgx hsub
    rw [hsub, Pi.sub_apply, ← hfx, hgx, ← Quotient.mk_eq_zero, Quotient.mk_sub]
    simp only [g₀, SimpleFunc.map_apply, hℓS, sub_self]
  · filter_upwards [hf, hg₀.coeFn_toLp, S.mkQL.coeFn_compLp (f : Lp E p μ)] with x hfx hgx hSx
    rw [hgx, hSx, ← hfx]
    simp only [g₀, SimpleFunc.map_apply, mkQL_apply, mkQ_apply]
    exact hℓ _

end Quotient

end Submodule

attribute [local instance] Lp.simpleFunc.normedSpace

namespace LinearMap

variable {𝕜 E V Ω : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] [MeasurableSpace Ω]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}

/-- A finite-dimensional linear family of simple Bochner functions has its values almost
everywhere in one finite-dimensional subspace of the fibre. The measure is arbitrary and the
exponent is any `1 ≤ p`, including `p = ∞`. -/
theorem exists_finiteDimensional_forall_mem_lp (U : V →ₗ[𝕜] Lp.simpleFunc E p μ) :
    ∃ S : Submodule 𝕜 E, FiniteDimensional 𝕜 S ∧
      ∀ x, (U x : Lp E p μ) ∈ S.lp p μ := by
  classical
  let b := Module.finBasis 𝕜 V
  let A : Set E := ⋃ i, Set.range (Lp.simpleFunc.toSimpleFunc (U (b i)))
  have hA : A.Finite :=
    Set.finite_iUnion fun i ↦ (Lp.simpleFunc.toSimpleFunc (U (b i))).finite_range
  let S := Submodule.span 𝕜 A
  refine ⟨S, FiniteDimensional.span_of_finite 𝕜 hA, ?_⟩
  have hb (i) : (U (b i) : Lp E p μ) ∈ S.lp p μ := by
    rw [Submodule.mem_lp_iff]
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (U (b i))] with ω hω
    rw [← hω]
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨ω, rfl⟩⟩)
  intro x
  rw [← b.sum_repr x, map_sum]
  simpa using (Submodule.sum_mem (S.lp p μ)
    (fun i _ ↦ Submodule.smul_mem _ (b.repr x i) (hb i)))

end LinearMap
