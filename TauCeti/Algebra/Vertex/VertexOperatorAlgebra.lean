/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Graded
public import TauCeti.Algebra.Vertex.FieldDegree
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.Algebra.DirectSum.Internal
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.NormNum

/-!
# Vertex operator algebras on an existing native state space

A graded vertex operator algebra has an internal integer grading with finite-dimensional
pieces, bounded below, and a conformal state whose modes implement Virasoro symmetry,
weight and translation. The CFT extension additionally has only the vacuum line in degree
zero and no negative degrees. Both structures retain the native formal vertex algebra on
the same state space, hence its full Borcherds identity and its adjoint weak module.

The mathematical fields and the two-layer distinction follow Fedor Popov's
`VOA/Core/VertexOperatorAlgebra.lean`, revision faedf8eb9e3fe275d3ac09e645aac694e496e965.
General graded VOAs follow Frenkel–Lepowsky–Meurman, Section 8.10, and
Lepowsky–Li, Definition 3.1.22, as cited by the source. CFT type follows Gannon,
Definition 5.1.3(b), page 318. Leonardo Rastelli supplied the informal mathematics.
Native fields and their full identities
replace the source formal-distribution interface.
-/

public section
open scoped VertexOperator

namespace TauCeti

variable (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- A general integer-graded VOA, with finite pieces and a grading bounded below. -/
structure VertexOperatorAxioms extends FormalVertexAxioms K V where
  /-- The integer weight spaces on the existing state space. -/
  grading : ℤ → Submodule K V
  /-- Every state has a unique finite homogeneous decomposition. -/
  isInternal_grading : DirectSum.IsInternal grading
  /-- Every weight space is finite-dimensional. -/
  finiteDimensional_grading : ∀ n, FiniteDimensional K (grading n)
  /-- The vacuum is homogeneous of weight zero. -/
  vacuum_mem_grading_zero : vacuum ∈ grading 0
  /-- Fields have their state weights on every integer degree. -/
  hasWeight_field : ∀ {d : ℤ} {v : V}, v ∈ grading d →
    VertexOperator.HasWeight grading d (field v)
  /-- The conformal state. -/
  conformalVector : V
  /-- The conformal state has weight two. -/
  conformal_mem_grading_two : conformalVector ∈ grading 2
  /-- The Virasoro central charge. -/
  centralCharge : K
  /-- All integer Virasoro commutators, including their central term. -/
  virasoro : ∀ m n : ℤ,
    ⁅(field conformalVector)[[m + 1]], (field conformalVector)[[n + 1]]⁆ =
      ((m : K) - n) • (field conformalVector)[[m + n + 1]] +
        (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * centralCharge) • (1 : Module.End K V)
          else 0)
  /-- The zero Virasoro mode acts by the integer weight. -/
  conformal_one_apply : ∀ {d : ℤ} {v : V}, v ∈ grading d →
    ((field conformalVector)[[1]]) v = (d : K) • v
  /-- The minus-one Virasoro mode generates field translation. -/
  field_conformal_zero : ∀ v : V,
    field (((field conformalVector)[[0]]) v) = VertexOperator.derivative (field v)
  /-- All sufficiently negative weight spaces vanish. -/
  grading_bounded_below : ∃ N : ℤ, ∀ d : ℤ, d < N → grading d = ⊥

/-- A CFT-type VOA is a general bounded-below VOA with vacuum degree zero and no negative states. -/
structure CFTTypeVertexOperatorAxioms extends VertexOperatorAxioms K V where
  /-- The degree-zero space is exactly the vacuum line. -/
  grading_zero : grading 0 = K ∙ vacuum
  /-- Every negative degree vanishes. -/
  grading_negative : ∀ d : ℤ, d < 0 → grading d = ⊥
  grading_bounded_below := ⟨0, grading_negative⟩

omit [CharZero K]

namespace VertexOperatorAxioms

variable {K V} (A : VertexOperatorAxioms K V)

/-- A VOA is determined by its formal vertex algebra, grading, conformal state and charge. -/
@[ext]
theorem ext {A B : VertexOperatorAxioms K V}
    (h : A.toFormalVertexAxioms = B.toFormalVertexAxioms) (hg : A.grading = B.grading)
    (hc : A.conformalVector = B.conformalVector) (hk : A.centralCharge = B.centralCharge) :
    A = B := by
  cases A
  cases B
  simp_all

/-- The Virasoro mode with index n is the conformal-state mode with index n+1. -/
def L (n : ℤ) : Module.End K V := (A.field A.conformalVector)[[n + 1]]

/-- The mode accessor uses the native conformal-state coefficient. -/
theorem L_def (n : ℤ) : A.L n = (A.field A.conformalVector)[[n + 1]] := by
  simp only [L]

/-- The Virasoro modes satisfy the full integer commutator identity. -/
theorem lie_L (m n : ℤ) :
    ⁅A.L m, A.L n⁆ = ((m : K) - n) • A.L (m + n) +
      (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * A.centralCharge) • (1 : Module.End K V)
        else 0) :=
  A.virasoro m n

/-- L0 acts by the weight on every homogeneous state. -/
theorem L_zero_apply {d : ℤ} {v : V} (hv : v ∈ A.grading d) :
    A.L 0 v = (d : K) • v :=
  A.conformal_one_apply hv

/-- The integer grading is exactly the spectral grading of the zero Virasoro mode. -/
theorem grading_eq_eigenspace_L_zero [CharZero K] (d : ℤ) :
    A.grading d = Module.End.eigenspace (A.L 0) (d : K) := by
  have hle : ∀ q : ℤ, A.grading q ≤ Module.End.eigenspace (A.L 0) (q : K) := by
    intro q v hv
    exact Module.End.mem_eigenspace_iff.mpr (A.L_zero_apply hv)
  have hindep := (Module.End.eigenspaces_iSupIndep (A.L 0)).comp
    (show Function.Injective (fun q : ℤ ↦ (q : K)) from Int.cast_injective)
  exact congrFun ((hindep.le_iff_eq_of_iSup_eq_top
    A.isInternal_grading.submodule_iSup_eq_top).mp hle) d

/-- Injectivity of the native state-field map identifies L(-1) with the actual translation. -/
theorem L_neg_one_eq_translation : A.L (-1) = A.translation := by
  apply LinearMap.ext
  intro v
  apply A.field_injective
  rw [L_def]
  simpa only [neg_add_cancel] using
    (A.field_conformal_zero v).trans (A.field_translation v).symm

/-- In characteristic zero, the field, conformal state and charge determine the VOA. -/
theorem ext_of_formal_conformal_charge [CharZero K] {A B : VertexOperatorAxioms K V}
    (hF : A.toFormalVertexAxioms = B.toFormalVertexAxioms)
    (hc : A.conformalVector = B.conformalVector) (hk : A.centralCharge = B.centralCharge) :
    A = B := by
  have hf : A.field = B.field :=
    congrArg (fun C : FormalVertexAxioms K V ↦ C.field) hF
  have hL : A.L 0 = B.L 0 := by
    rw [A.L_def, B.L_def, hf, hc]
  have hg : A.grading = B.grading := by
    funext d
    rw [A.grading_eq_eigenspace_L_zero, B.grading_eq_eigenspace_L_zero, hL]
  exact VertexOperatorAxioms.ext hF hg hc hk

end VertexOperatorAxioms
namespace CFTTypeVertexOperatorAxioms

variable {K V}

/-- A CFT-type VOA is determined by its formal vertex algebra, grading, conformal state
and central charge. -/
@[ext]
theorem ext {A B : CFTTypeVertexOperatorAxioms K V}
    (h : A.toFormalVertexAxioms = B.toFormalVertexAxioms) (hg : A.grading = B.grading)
    (hc : A.conformalVector = B.conformalVector) (hk : A.centralCharge = B.centralCharge) :
    A = B := by
  have hp : A.toVertexOperatorAxioms = B.toVertexOperatorAxioms :=
    VertexOperatorAxioms.ext h hg hc hk
  cases A
  cases B
  cases hp
  rfl

/-- The CFT grading is the spectral grading of its zero Virasoro mode in characteristic zero. -/
theorem grading_eq_eigenspace_L_zero [CharZero K]
    (A : CFTTypeVertexOperatorAxioms K V) (d : ℤ) :
    A.grading d = Module.End.eigenspace (A.toVertexOperatorAxioms.L 0) (d : K) :=
  A.toVertexOperatorAxioms.grading_eq_eigenspace_L_zero d

/-- Characteristic-zero CFT bundles need no separate grading equality premise. -/
theorem ext_of_formal_conformal_charge [CharZero K] {A B : CFTTypeVertexOperatorAxioms K V}
    (hF : A.toFormalVertexAxioms = B.toFormalVertexAxioms)
    (hc : A.conformalVector = B.conformalVector) (hk : A.centralCharge = B.centralCharge) :
    A = B := by
  have hp : A.toVertexOperatorAxioms = B.toVertexOperatorAxioms :=
    VertexOperatorAxioms.ext_of_formal_conformal_charge hF hc hk
  cases A
  cases B
  cases hp
  rfl

variable (A : CFTTypeVertexOperatorAxioms K V)

/-- The nonnegative pieces of a CFT-type VOA give the canonical natural graded vertex algebra. -/
def toGradedFormalVertexAxioms : GradedFormalVertexAxioms K V :=
  GradedFormalVertexAxioms.ofIntGrading A.toFormalVertexAxioms A.grading
    A.isInternal_grading A.grading_zero A.grading_negative A.hasWeight_field

/-- The CFT projection retains its original formal vertex algebra. -/
@[simp]
theorem toGradedFormalVertexAxioms_toFormalVertexAxioms :
    A.toGradedFormalVertexAxioms.toFormalVertexAxioms = A.toFormalVertexAxioms := by
  unfold toGradedFormalVertexAxioms
  exact GradedFormalVertexAxioms.ofIntGrading_toFormalVertexAxioms
    A.toFormalVertexAxioms A.grading A.isInternal_grading A.grading_zero
      A.grading_negative A.hasWeight_field

/-- Natural grading in the CFT projection is integer grading restricted along the natural cast. -/
@[simp]
theorem toGradedFormalVertexAxioms_grading (n : ℕ) :
    A.toGradedFormalVertexAxioms.grading n = A.grading (n : ℤ) := by
  unfold toGradedFormalVertexAxioms
  exact GradedFormalVertexAxioms.ofIntGrading_grading
    A.toFormalVertexAxioms A.grading A.isInternal_grading A.grading_zero
      A.grading_negative A.hasWeight_field n

end CFTTypeVertexOperatorAxioms

end TauCeti

public section
namespace TauCeti
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [Nontrivial V]

namespace VertexOperatorAxioms

/-- On a nontrivial state space, the actual Virasoro modes determine the central charge. -/
theorem centralCharge_eq_of_same_L (A B : VertexOperatorAxioms K V)
    (hL : ∀ n : ℤ, A.L n = B.L n) : A.centralCharge = B.centralCharge := by
  have hA : ⁅A.L 2, A.L (-2)⁆ = (4 : K) • A.L 0 +
      ((2 : K)⁻¹ * A.centralCharge) • (1 : Module.End K V) := by
    have h := A.lie_L 2 (-2)
    norm_num at h
    simpa only [one_div] using h
  have hB : ⁅B.L 2, B.L (-2)⁆ = (4 : K) • B.L 0 +
      ((2 : K)⁻¹ * B.centralCharge) • (1 : Module.End K V) := by
    have h := B.lie_L 2 (-2)
    norm_num at h
    simpa only [one_div] using h
  rw [hL 2, hL (-2), hL 0] at hA
  have hcentral := add_left_cancel (hA.symm.trans hB)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hscalar : ((2 : K)⁻¹ * A.centralCharge) • v =
      ((2 : K)⁻¹ * B.centralCharge) • v := by
    simpa using congrArg (fun T : Module.End K V ↦ T v) hcentral
  have hcoeff := smul_left_injective K hv hscalar
  exact mul_left_cancel₀ (inv_ne_zero (by norm_num : (2 : K) ≠ 0)) hcoeff

/-- On a nontrivial characteristic-zero space, field and conformal state determine the VOA. -/
theorem ext_of_field_conformal {A B : VertexOperatorAxioms K V}
    (hf : A.field = B.field) (hc : A.conformalVector = B.conformalVector) : A = B := by
  have hF : A.toFormalVertexAxioms = B.toFormalVertexAxioms :=
    FormalVertexAxioms.ext hf
  have hL : ∀ n : ℤ, A.L n = B.L n := by
    intro n
    rw [A.L_def, B.L_def, hf, hc]
  exact VertexOperatorAxioms.ext_of_formal_conformal_charge hF hc
    (centralCharge_eq_of_same_L A B hL)

end VertexOperatorAxioms
namespace CFTTypeVertexOperatorAxioms

/-- The existing VOA parent modes determine the central charge of a nontrivial CFT bundle. -/
theorem centralCharge_eq_of_same_L (A B : CFTTypeVertexOperatorAxioms K V)
    (hL : ∀ n : ℤ, A.toVertexOperatorAxioms.L n = B.toVertexOperatorAxioms.L n) :
    A.centralCharge = B.centralCharge :=
  VertexOperatorAxioms.centralCharge_eq_of_same_L
    A.toVertexOperatorAxioms B.toVertexOperatorAxioms hL

/-- The CFT extension needs no grading or charge equality premise on a nontrivial space. -/
theorem ext_of_field_conformal {A B : CFTTypeVertexOperatorAxioms K V}
    (hf : A.field = B.field) (hc : A.conformalVector = B.conformalVector) : A = B := by
  have hF : A.toFormalVertexAxioms = B.toFormalVertexAxioms :=
    FormalVertexAxioms.ext hf
  have hL : ∀ n : ℤ,
      A.toVertexOperatorAxioms.L n = B.toVertexOperatorAxioms.L n := by
    intro n
    rw [A.toVertexOperatorAxioms.L_def, B.toVertexOperatorAxioms.L_def, hf, hc]
  exact CFTTypeVertexOperatorAxioms.ext_of_formal_conformal_charge hF hc
    (centralCharge_eq_of_same_L A B hL)

end CFTTypeVertexOperatorAxioms
end TauCeti
