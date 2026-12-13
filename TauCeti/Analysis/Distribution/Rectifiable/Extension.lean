/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.IntegerRectifiable
import TauCeti.Analysis.Distribution.Rectifiable.Mass
public import TauCeti.Analysis.Distribution.TestFunction.Pullback
public import TauCeti.Analysis.Distribution.Support

/-!
# Extension by zero of integer-rectifiable currents

A cutoff pullback along the identity extends an integer-rectifiable current to another open
set when the cutoff equals one on its support. This supplies the rectifiable part of extension
by zero for integral currents, without imposing any condition on the boundary.

The construction uses `TestFunction.cutoffPullbackCLM`. The multiplicity can be restricted to
the support because `Distribution.ae_eq_zero_off_dsupport_frameCurrent` makes it vanish almost
everywhere elsewhere in the original domain.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set TestFunction TopologicalSpace
open scoped Distributions Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω Ω' : Opens E} {k : ℕ}

local notation "Form[" j "]" => E [⋀^Fin j]→L[ℝ] ℝ
local notation "𝒞[" U ", " j "]" => 𝓓(U, Form[j]) →L[ℝ] ℝ

/-- Extending an integer-rectifiable current by a cutoff along the identity preserves
integer rectifiability when the cutoff is one on its support. No domain inclusion is needed. -/
theorem IsIntegerRectifiable.comp_cutoffPullbackCLM_id {T : 𝒞[Ω', k]}
    (hT : IsIntegerRectifiable T) {χ : 𝓓(Ω', ℝ)} (hχ : ∀ x ∈ dsupport T, χ x = 1) :
    IsIntegerRectifiable (T ∘L
      (cutoffPullbackCLM χ id contDiffOn_id : 𝓓(Ω, Form[k]) →L[ℝ] _)) := by
  let K := dsupport T
  have hKχ : K ⊆ tsupport χ := fun x hx ↦ subset_tsupport χ (by simp [hχ x hx])
  have hK := χ.hasCompactSupport.of_isClosed_subset (isClosed_dsupport (f := T)) hKχ
  have hKΩ' := hKχ.trans χ.tsupport_subset
  obtain ⟨θ, τ, hθm, hτm, hθS, hθi, hτo, ht, rfl⟩ := isIntegerRectifiable_iff.mp hT
  let w := K.indicator θ
  have hw (x : E) (hx : w x ≠ 0) : x ∈ K ∧ θ x ≠ 0 :=
    Set.indicator_apply_ne_zero.mp hx
  have heq : (fun x ↦ (w x : ℝ)) = K.indicator (fun x ↦ (θ x : ℝ)) :=
    (Set.indicator_comp_of_zero (Int.cast_zero (R := ℝ))).symm
  have hwi : LocallyIntegrableOn (fun x ↦ (w x : ℝ)) Ω μHE[k] := by
    rw [heq]
    exact ((hθi.integrableOn_compact_subset hKΩ' hK).integrable_indicator hK.measurableSet)
      |>.locallyIntegrable.locallyIntegrableOn _
  have hwo (x : E) (hx : w x ≠ 0) : Orthonormal ℝ (τ x) := hτo x (hw x hx).2
  have hθo (x : E) (hx : (θ x : ℝ) ≠ 0) : Orthonormal ℝ (τ x) :=
    hτo x (by exact_mod_cast hx)
  refine isIntegerRectifiable_iff.mpr ⟨w, τ, hθm.indicator hK.measurableSet, hτm,
    hθS.mono (fun x hx ↦ (hw x hx).2), hwi, hwo, ?_, ?_⟩
  · exact ht.mono fun x hx _ hxw ↦ (hx (hKΩ' (hw x hxw).1) (hw x hxw).2).mono
      (fun y hy ↦ (hw y hy).2)
  · ext φ : 1
    rw [ContinuousLinearMap.comp_apply, frameCurrent_apply hθi hτm hθo,
      frameCurrent_apply hwi hτm (fun x hx ↦ hwo x (by exact_mod_cast hx))]
    apply integral_congr_ae
    filter_upwards [ae_eq_zero_off_dsupport_frameCurrent (n := ⊤) hθi hτm hθo] with x hx
    by_cases hxK : x ∈ K
    · simp [w, hxK, hχ x hxK]
    by_cases hxΩ' : x ∈ Ω'
    · simp [w, hxK, hx hxΩ' hxK]
    · simp [w, hxK, χ.zero_on_compl hxΩ']

end Distribution
