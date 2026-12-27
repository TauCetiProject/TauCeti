/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.AlgebraicIndependent.Topological
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Basic
import TauCeti.Analysis.Normed.Field.IsAlgClosed
import TauCeti.Analysis.Normed.Field.TopologicalTrdeg.Basic
import TauCeti.FieldTheory.IsAlgClosed.ULift

/-!
# Topological transcendence degree of the completed algebraic closure

A nonarchimedean normed field `E` embeds isometrically into a complete algebraically closed
nonarchimedean field `C` of topological transcendence degree zero over `E`: the completed algebraic
closure of the completion of `E`. By subadditivity in towers, for every subfield `K` of `E` the
topological transcendence degree of `C` over `K` is at most the one of `E`. So a bound that is known
for complete algebraically closed fields extends to all nonarchimedean normed fields.

## Main results

* `TauCeti.exists_isAlgClosed_topologicalTrdeg_eq_zero`: the extension `C` of `E`.
-/

public section

open UniformSpace

namespace TauCeti

universe u

/-- The case of `TauCeti.exists_isAlgClosed_topologicalTrdeg_eq_zero` in which all nonzero elements
of `E` have norm one: the algebraic closure carries the trivial absolute value. It is already
complete, and its completion is taken only to obtain the instances. -/
private theorem exists_isAlgClosed_topologicalTrdeg_eq_zero_of_norm_eq_one (E : Type u)
    [NormedField E] (h : ∀ x : E, x ≠ 0 → ‖x‖ = 1) :
    ∃ (C : Type u) (_ : NormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C)
      (_ : IsAlgClosed C) (_ : NormedAlgebra E C), topologicalTrdeg E C = 0 := by
  classical
  let v : AbsoluteValue (AlgebraicClosure E) ℝ := .trivial
  have : IsAlgClosed (WithAbs v) := .of_ringEquiv' (WithAbs.equiv v).symm
  have : Algebra.IsAlgebraic E (WithAbs v) := (WithAbs.algEquiv E v).symm.isAlgebraic
  have : IsUltrametricDist (WithAbs v) :=
    AbsoluteValue.isNonarchimedean_trivial.isUltrametricDist_withAbs
  let : NormedAlgebra E (WithAbs v) :=
    { norm_smul_le r x := by
        rcases eq_or_ne r 0 with rfl | hr
        · simp
        have hr' : (algebraMap E (WithAbs v) r).ofAbs ≠ 0 := by simpa using hr
        rw [Algebra.smul_def, norm_mul, WithAbs.norm_eq_apply_ofAbs v (algebraMap E _ r),
          AbsoluteValue.trivial_apply hr', h r hr] }
  exact ⟨Completion (WithAbs v), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, topologicalTrdeg_eq_zero_of_denseRange
      (IsScalarTower.toAlgHom E (WithAbs v) (Completion (WithAbs v))) Completion.denseRange_coe⟩

/-- Every nonarchimedean normed field `E` embeds isometrically into a complete algebraically closed
nonarchimedean field of topological transcendence degree zero over `E`, namely the completed
algebraic closure of the completion of `E`. -/
theorem exists_isAlgClosed_topologicalTrdeg_eq_zero (E : Type u) [NormedField E]
    [IsUltrametricDist E] :
    ∃ (C : Type u) (_ : NormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C)
      (_ : IsAlgClosed C) (_ : NormedAlgebra E C), topologicalTrdeg E C = 0 := by
  by_cases! h : ∀ x : E, x ≠ 0 → ‖x‖ = 1
  · exact exists_isAlgClosed_topologicalTrdeg_eq_zero_of_norm_eq_one E h
  obtain ⟨x, hx0, hx1⟩ := h
  let E' := Completion E
  let : NontriviallyNormedField E' := .ofNormNeOne
    ⟨algebraMap E E' x, (map_ne_zero _).mpr hx0, by rwa [norm_algebraMap']⟩
  let C := CompletedAlgClosure E'
  let : Algebra E C := Algebra.compHom C (algebraMap E E')
  have : IsScalarTower E E' C := .of_algebraMap_eq fun _ ↦ rfl
  let : NormedAlgebra E C :=
    { norm_smul_le r y := by
        rw [Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply E E' C, norm_algebraMap',
          norm_algebraMap'] }
  have h₁ : topologicalTrdeg E E' = 0 :=
    topologicalTrdeg_eq_zero_of_denseRange (Algebra.ofId E E') Completion.denseRange_coe
  have h₂ : topologicalTrdeg E' C = 0 :=
    topologicalTrdeg_eq_zero_of_denseRange (IsScalarTower.toAlgHom E' (SpectralAlgClosure E') C)
      Completion.denseRange_coe
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact nonpos_iff_eq_zero.mp <|
    (topologicalTrdeg_le_add (K := E) (algebraMap_isometry E' C).continuous).trans_eq <| by
      rw [h₁, h₂, add_zero]

end TauCeti
