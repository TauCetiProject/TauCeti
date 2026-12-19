/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Vertex.WeightOne.Invariance
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Lie.InvariantForm

/-!
The scalar first-product pairing on the existing weight-one space via the nonzero vacuum line.
Prepared by jcguu95@gmail.com; aided by Muse Spark and Codex.
-/

public section
noncomputable section
open scoped VertexOperator
namespace TauCeti.GradedFormalVertexAxioms

variable {R V : Type*} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
  [Module.IsTorsionFree R V]
variable (A : TauCeti.GradedFormalVertexAxioms R V)

/-- The first product on weight one is bilinear with values in the existing vacuum line. -/
def vacuumFirstProduct : A.grading 1 →ₗ[R] A.grading 1 →ₗ[R] R ∙ A.vacuum :=
  LinearMap.mk₂ R
    (fun x y ↦ ⟨((A.field x)[[1]]) y,
      A.ncoeff_one_field_apply_mem_span_vacuum x.property y.property⟩)
    (fun x x' y ↦ Subtype.ext <| by simp)
    (fun r x y ↦ Subtype.ext <| by simp)
    (fun x y y' ↦ Subtype.ext <| by simp)
    (fun r x y ↦ Subtype.ext <| by simp)

omit [IsDomain R] [Module.IsTorsionFree R V] in
/-- The vacuum-line first product evaluated as a state is the normalized first coefficient. -/
theorem vacuumFirstProduct_apply (x y : A.grading 1) :
    (vacuumFirstProduct A x y : V) = ((A.field x)[[1]]) y := by
  simp [vacuumFirstProduct]

/-- The scalar first-product pairing is the coordinate along the nonzero vacuum. -/
def scalarPairing (hv : A.vacuum ≠ 0) : LinearMap.BilinForm R (A.grading 1) :=
  (vacuumFirstProduct A).compr₂ (LinearEquiv.coord R V A.vacuum hv).toLinearMap

/-- The scalar pairing recovers the first product by scalar multiplication of the vacuum. -/
theorem scalarPairing_smul_vacuum (hv : A.vacuum ≠ 0) (x y : A.grading 1) :
    scalarPairing A hv x y • A.vacuum = ((A.field x)[[1]]) y :=
  LinearEquiv.coord_apply_smul R V A.vacuum hv (vacuumFirstProduct A x y)

/-- The first-product scalar is uniquely characterized by its vacuum multiple. -/
theorem scalarPairing_eq_iff (hv : A.vacuum ≠ 0) (x y : A.grading 1) (r : R) :
    scalarPairing A hv x y = r ↔ ((A.field x)[[1]]) y = r • A.vacuum := by
  rw [← scalarPairing_smul_vacuum A hv x y]
  exact (smul_left_injective R hv).eq_iff.symm

variable [HasUniqueDiv V]

/-- The scalar first-product pairing is symmetric. -/
theorem scalarPairing_comm (hv : A.vacuum ≠ 0) (x y : A.grading 1) :
    scalarPairing A hv x y = scalarPairing A hv y x := by
  apply smul_left_injective R hv
  dsimp only
  rw [scalarPairing_smul_vacuum, scalarPairing_smul_vacuum]
  exact A.ncoeff_one_field_apply_comm x.property y.property

/-- The scalar first-product pairing is invariant under the canonical weight-one bracket. -/
theorem scalarPairing_ad_invariant (hv : A.vacuum ≠ 0) (x y z : A.grading 1) :
    scalarPairing A hv ⁅x, y⁆ z + scalarPairing A hv y ⁅x, z⁆ = 0 := by
  apply smul_left_injective R hv
  dsimp only
  rw [add_smul, scalarPairing_smul_vacuum, scalarPairing_smul_vacuum, zero_smul]
  exact A.firstProduct_lie_invariant x y z

/-- The scalar pairing satisfies the existing invariant bilinear-form API. -/
theorem scalarPairing_lieInvariant (hv : A.vacuum ≠ 0) :
    (scalarPairing A hv).lieInvariant (A.grading 1) := by
  intro x y z
  exact eq_neg_of_add_eq_zero_left (scalarPairing_ad_invariant A hv x y z)

end TauCeti.GradedFormalVertexAxioms
