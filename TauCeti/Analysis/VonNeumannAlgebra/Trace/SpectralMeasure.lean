/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Trace
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map

/-!
# Measuring spectral projections with a normal trace

For a projection-valued measure `P` taking values in a von Neumann algebra, the scalar
measure `P.traceMeasure τ hP` measures each spectral projection by the chosen normal trace.
Its mass can be infinite. For the spectral resolution of an operator modulus, its upper
tails are the distribution function used in Fack–Kosaki, *Generalized s-numbers of
τ-measurable operators*, §2. Mapping the spectral resolution transports the scalar measure.
-/

public section

open MeasureTheory VonNeumannAlgebra
open scoped ENNReal

namespace TauCeti.ProjValMeasure

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (P : ProjValMeasure X H) (τ : NormalTrace M)
  (hP : ∀ B hB, P.proj B hB ∈ M)

/-- The scalar measure assigning each measurable set the trace of its projection. -/
noncomputable def traceMeasure : Measure X :=
  Measure.ofMeasurable (fun B hB ↦
    τ (⟨P.proj B hB, P.isStarProjection_proj B hB, hP B hB⟩ : M.Projection).toNonneg)
    (by
      have h : (⟨P.proj ∅ .empty, P.isStarProjection_proj ∅ .empty, hP ∅ .empty⟩ :
          M.Projection) = ⊥ := by
        ext1
        exact P.proj_empty.trans Projection.coe_bot.symm
      rw [h, Projection.toNonneg_bot, map_zero])
    (by
      intro f hf hd
      refine (τ.hasSum_of_forall_hasSum_apply ?_).tsum_eq.symm
      intro ξ
      simp only [Projection.coe_toNonneg]
      exact hasSum_proj_of_pairwise_disjoint (P := P) hf hd ξ)

/-- Evaluation on measurable sets, in the positive cone of the algebra. -/
theorem traceMeasure_apply {B : Set X} (hB : MeasurableSet B) :
    P.traceMeasure τ hP B =
      τ (⟨P.proj B hB, P.isStarProjection_proj B hB, hP B hB⟩ : M.Projection).toNonneg :=
  Measure.ofMeasurable_apply B hB

@[simp]
theorem traceMeasure_univ : P.traceMeasure τ hP Set.univ = τ 1 := by
  rw [traceMeasure_apply _ _ _ .univ]
  congr 1
  apply Projection.toNonneg_eq_one.mpr
  ext1
  rw [Projection.coe_top]
  exact P.proj_univ.trans ContinuousLinearMap.one_def.symm

@[simp]
theorem traceMeasure_zero : P.traceMeasure (0 : NormalTrace M) hP = 0 := by
  ext B hB
  simp [P.traceMeasure_apply _ _ hB]

/-- Under a faithful trace a measurable spectral set is null exactly when its projection
vanishes. -/
theorem traceMeasure_apply_eq_zero_iff (hτ : τ.Faithful) {B : Set X} (hB : MeasurableSet B) :
    P.traceMeasure τ hP B = 0 ↔ P.proj B hB = 0 := by
  rw [traceMeasure_apply _ _ _ hB, hτ.map_eq_zero_iff, Projection.toNonneg_eq_zero]
  constructor
  · intro h
    exact (congrArg (fun p : M.Projection ↦ (p : H →L[ℂ] H)) h).trans Projection.coe_bot
  · intro h
    ext1
    exact h.trans Projection.coe_bot.symm

/-- Pushforward of the spectral resolution pushes forward its trace measure. -/
theorem traceMeasure_map (f : X → Y) (hf : Measurable f) :
    (P.map f hf).traceMeasure τ (fun B hB ↦ by
      rw [map_proj]
      exact hP _ _) = (P.traceMeasure τ hP).map f := by
  ext B hB
  rw [traceMeasure_apply _ _ _ hB, Measure.map_apply hf hB, traceMeasure_apply _ _ _ (hf hB)]
  congr 2
  ext1
  exact P.map_proj f hf B hB

end TauCeti.ProjValMeasure
