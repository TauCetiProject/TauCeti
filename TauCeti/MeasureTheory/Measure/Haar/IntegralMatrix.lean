/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Integral invertible matrices preserve the product measure

Let `F` be a second countable Hausdorff topological ring and `O` a compact open subring of `F`,
such as the integers of a finite product of non-archimedean local fields. Let `μ` be a left
invariant measure on `F` with `μ O = 1`. If `P` and `Q` are matrices with entries in `O` inverse to
each other, then `w ↦ P w` carries the product measure `μ^κ` on `κ → F` to the product measure
`μ^ι` on `ι → F`: the image of `μ^κ` is left invariant and gives the box `O^ι` mass one, as `P`
maps `O^κ` onto `O^ι`, so it is the Haar measure normalised on `O^ι`, as is `μ^ι`.

## Main results

* `MeasureTheory.measurePreserving_mulVec`: if `P` and `Q` are inverse matrices with entries in
  `O`, then `w ↦ P w` carries `μ^κ` to `μ^ι`.

## References

The change of variables by an integral frame is the step in the computation of the terms along a
line on standard data that the source carries out through the Kronecker form of the frame of one
composite splitting: `New.Exchange.exists_lineTerm_localDatum` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The statement and proof here are new.
-/

public section

open Matrix Set

namespace MeasureTheory

variable {F ι κ : Type*} [Ring F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] [Fintype ι] [Fintype κ]
  {O : Subring F}

omit [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] [Fintype ι] in
/-- The box `O^κ` is mapped into `O^ι` by a matrix with entries in `O`. -/
theorem mulVec_mem_univ_pi_of_mem {P : Matrix ι κ F} (hP : ∀ i j, P i j ∈ O) {w : κ → F}
    (hw : w ∈ univ.pi fun _ ↦ (O : Set F)) : P *ᵥ w ∈ univ.pi fun _ ↦ (O : Set F) := fun i _ ↦
  O.sum_mem fun j _ ↦ O.mul_mem (hP i j) (hw j (mem_univ j))

/-- **Integral invertible matrices preserve the product measure.** Let `O` be a compact open subring
of a second countable Hausdorff topological ring `F`, and `μ` a left invariant measure on `F` with
`μ O = 1`. If `P` and `Q` are matrices with entries in `O` that are inverse to each other,
then `w ↦ P w` carries the product measure `μ^κ` on `κ → F` to the product measure `μ^ι` on
`ι → F`. -/
theorem measurePreserving_mulVec [DecidableEq ι] [DecidableEq κ] (hO : IsCompact (O : Set F))
    (hO' : IsOpen (O : Set F)) (μ : Measure F) [μ.IsAddLeftInvariant] (hμ : μ O = 1)
    {P : Matrix ι κ F} {Q : Matrix κ ι F} (hP : ∀ i j, P i j ∈ O)
    (hQ : ∀ i j, Q i j ∈ O) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    MeasurePreserving (P *ᵥ ·) (Measure.pi fun _ : κ ↦ μ) (Measure.pi fun _ : ι ↦ μ) := by
  -- `μ` is σ-finite: it is locally finite, the translates of the open set `O` having mass one.
  have : IsLocallyFiniteMeasure μ :=
    isLocallyFiniteMeasure_of_vaddInvariant F hO' ⟨0, O.zero_mem⟩ (by simp [hμ])
  -- `w ↦ P w` is a continuous additive equivalence, with inverse `w ↦ Q w`.
  let φ : (κ → F) ≃ₜ+ (ι → F) :=
    { toFun w := P *ᵥ w
      invFun w := Q *ᵥ w
      left_inv w := by simp only [mulVec_mulVec, hQP, one_mulVec]
      right_inv w := by simp only [mulVec_mulVec, hPQ, one_mulVec]
      map_add' := mulVec_add P
      continuous_toFun := continuous_const.matrix_mulVec continuous_id
      continuous_invFun := continuous_const.matrix_mulVec continuous_id }
  have hφ : Measurable φ := φ.continuous.measurable
  -- The box `O^ι` is a compact set with nonempty interior, and `φ⁻¹ O^ι = O^κ`.
  let K : TopologicalSpace.PositiveCompacts (ι → F) :=
    ⟨⟨univ.pi fun _ ↦ (O : Set F), isCompact_univ_pi fun _ ↦ hO⟩, by
      rw [(isOpen_set_pi finite_univ fun _ _ ↦ hO').interior_eq]
      exact ⟨0, fun i _ ↦ O.zero_mem⟩⟩
  -- The carrier of `K` is `O^ι` by construction.
  have hK : (K : Set (ι → F)) = univ.pi fun _ ↦ (O : Set F) := (rfl)
  have h_pre : φ ⁻¹' K = univ.pi fun _ ↦ (O : Set F) := by
    refine Subset.antisymm (fun w hw ↦ ?_) fun w hw ↦ ?_
    · have hw' : Q *ᵥ (P *ᵥ w) = w := by rw [mulVec_mulVec, hQP, one_mulVec]
      rw [← hw']
      rw [hK] at hw
      exact mulVec_mem_univ_pi_of_mem hQ hw
    · rw [Set.mem_preimage, hK]
      exact mulVec_mem_univ_pi_of_mem hP hw
  have h_oneκ : Measure.pi (fun _ : κ ↦ μ) (univ.pi fun _ ↦ (O : Set F)) = 1 := by
    simp [Measure.pi_pi, hμ]
  have h_oneι : Measure.pi (fun _ : ι ↦ μ) K = 1 := by
    simp [hK, Measure.pi_pi, hμ]
  -- The image of `μ^κ` is left invariant and gives `O^ι` mass one, so it is the Haar measure
  -- normalised on `O^ι`, as is `μ^ι`.
  have : (Measure.map φ (Measure.pi fun _ : κ ↦ μ)).IsAddLeftInvariant :=
    isAddLeftInvariant_map (φ : (κ → F) →+ (ι → F)).toAddHom hφ φ.surjective
  have : SigmaFinite (Measure.map φ (Measure.pi fun _ : κ ↦ μ)) :=
    φ.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have h_map : Measure.map φ (Measure.pi fun _ : κ ↦ μ) K = 1 := by
    rw [Measure.map_apply hφ K.isCompact.measurableSet, h_pre, h_oneκ]
  exact ⟨hφ, ((Measure.addHaarMeasure_eq_iff K _).2 h_map).symm.trans
    ((Measure.addHaarMeasure_eq_iff K _).2 h_oneι)⟩

end MeasureTheory
