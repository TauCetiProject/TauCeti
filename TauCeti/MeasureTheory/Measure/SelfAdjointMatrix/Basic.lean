/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.SelfAdjoint
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Borel structure and volume on self-adjoint matrix subspaces

`TauCeti.Analysis.Matrix.SelfAdjoint` equips `selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)`
with the ambient Frobenius norm and real inner product. This file adds its Borel measurable
structure, so that the subspace carries `volume` from `measureSpaceOfInnerProductSpace`, and shows
that `Matrix.UnitaryGroup.selfAdjointConj` preserves `volume`.

## Main declarations

* `TauCeti.selfAdjointMatrixBorelSpace`.
* `TauCeti.SelfAdjointMatrix.posCone` and `TauCeti.SelfAdjointMatrix.closure_posCone`.
* `TauCeti.SelfAdjointMatrix.hdet`, the real determinant, continuous and positive on the cone.
* `Matrix.UnitaryGroup.measurePreserving_selfAdjointConj_volume`.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti
section instances
variable (p : ℕ) (𝕜 : Type*) [RCLike 𝕜]

attribute [local instance] selfAdjointMatrixNormedAddCommGroup selfAdjointMatrixInnerProductSpace

/-- Borel measurable structure on the self-adjoint matrix subspace over `𝕜`. -/
theorem selfAdjointMatrixBorelSpace [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    BorelSpace (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) 𝕜)) := Subtype.borelSpace _

namespace SelfAdjointMatrix
attribute [scoped instance] selfAdjointMatrixBorelSpace
end SelfAdjointMatrix
end instances
end TauCeti

open scoped TauCeti.SelfAdjointMatrix

namespace Matrix.UnitaryGroup

/-- Unitary conjugation preserves Frobenius `volume` on the self-adjoint matrix subspace. -/
theorem measurePreserving_selfAdjointConj_volume {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {p : ℕ} (U : Matrix.unitaryGroup (Fin p) 𝕜) :
    MeasurePreserving (selfAdjointConj U) volume volume := (selfAdjointConj U).measurePreserving

end Matrix.UnitaryGroup

namespace TauCeti.SelfAdjointMatrix

open Matrix
open scoped ComplexOrder

variable (𝕜 : Type*) [RCLike 𝕜] (m : ℕ)

/-- The cone of positive definite matrices, in the real space of self-adjoint matrices. -/
abbrev posCone : Set (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}

/-- The cone of positive definite matrices as a set. -/
theorem posCone_def :
    posCone 𝕜 m = {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
      (X : Matrix (Fin m) (Fin m) 𝕜).PosDef} :=
  (rfl)

variable {𝕜 m}

/-- Membership in the cone is positive definiteness. -/
@[simp]
theorem mem_posCone {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} :
    X ∈ posCone 𝕜 m ↔ (X : Matrix (Fin m) (Fin m) 𝕜).PosDef :=
  Iff.rfl

open Filter Set
open scoped Topology in
/-- The closure of the positive-definite cone in the self-adjoint subspace is the
positive-semidefinite cone, also in dimension zero. -/
theorem closure_posCone :
    closure (posCone 𝕜 m) =
      {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
        (A : Matrix (Fin m) (Fin m) 𝕜).PosSemidef} := by
  refine Subset.antisymm
    (closure_minimal (fun _ hA ↦ (mem_posCone.mp hA).posSemidef)
      (isClosed_setOfPred_posSemidef.preimage continuous_subtypeVal)) ?_
  intro A hA
  -- Add a positive multiple of the identity while staying in the self-adjoint subspace.
  let I : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
    ⟨1, IsSelfAdjoint.one _⟩
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t • I + A ∈ posCone 𝕜 m := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Matrix.PosDef.one.smul ht).add_posSemidef hA
  have hcont : Continuous (fun t : ℝ ↦ t • I + A) := by fun_prop
  exact mem_closure_of_tendsto
    ((hcont.tendsto' 0 A (by simp)).mono_left nhdsWithin_le_nhds) hmem

/-! ### The real determinant -/

/-- The determinant of a self-adjoint matrix, as a real number. -/
def hdet (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ :=
  RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det

/-- The defining formula of `hdet`. -/
theorem hdet_def (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    hdet X = RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det :=
  (rfl)

/-- Over the reals the determinant needs no projection. -/
@[simp]
theorem hdet_real (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    hdet X = (X : Matrix (Fin m) (Fin m) ℝ).det := by
  rw [hdet_def, RCLike.re_to_real]

/-- The determinant of a self-adjoint matrix is the real number `hdet X`. -/
@[simp]
theorem ofReal_hdet (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (hdet X : 𝕜) = (X : Matrix (Fin m) (Fin m) 𝕜).det :=
  (selfAdjoint.isHermitian_coe X).ofReal_re_det

/-- The norm of the determinant of a self-adjoint matrix. -/
theorem norm_det_coe (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    ‖(X : Matrix (Fin m) (Fin m) 𝕜).det‖ = |hdet X| := by
  rw [← ofReal_hdet, RCLike.norm_ofReal]

/-- The determinant is positive on the cone. -/
theorem hdet_pos {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : X ∈ posCone 𝕜 m) : 0 < hdet X := by
  rw [← RCLike.ofReal_pos (K := 𝕜), ofReal_hdet]
  exact (mem_posCone.1 hX).det_pos

/-- The determinant is continuous on the self-adjoint matrices. -/
@[fun_prop]
theorem continuous_hdet : Continuous (hdet (𝕜 := 𝕜) (m := m)) :=
  RCLike.continuous_re.comp continuous_subtypeVal.matrix_det

end TauCeti.SelfAdjointMatrix
