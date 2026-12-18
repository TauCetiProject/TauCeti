/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.StdBasis

/-!
# Positive diagonal actions

The eigenspaces span the ambient space. The decomposition of invariant
subspaces into eigenspaces then splits each such subspace by any partition
of the weights.

The equivariant retraction for the transverse return argument follows by applying
`Module.End.IsSemisimple.exists_equivariant_retraction` to `C.isSemisimple`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Basic Lemma 7.5, pp. 372–376,
  Propositions 8.2–8.3, pp. 377–380, and §10, pp. 386–387.
-/

public section

namespace LinearMap

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
  {F : Module.End ℝ V} {D : Submodule ℝ V}

/-- Linear coordinates in which the action is diagonal with positive entries. -/
structure PositiveEigenbasis (F : Module.End ℝ V) (ι : Type*) [Fintype ι] where
  /-- The coordinate system. -/
  e : V ≃ₗ[ℝ] (ι → ℝ)
  /-- The eigenvalue of each coordinate. -/
  scale : ι → ℝ
  /-- Every eigenvalue is positive. -/
  scale_pos : ∀ i, 0 < scale i
  /-- The action multiplies each coordinate by its eigenvalue. -/
  diagonal : ∀ x i, e (F x) i = scale i * e x i

namespace PositiveEigenbasis

variable (C : PositiveEigenbasis F ι)

/-- The part of a subspace on which all coordinates have weights in `p`. -/
def part (D : Submodule ℝ V) (p : ℝ → Prop) : Submodule ℝ V where
  carrier := {x | x ∈ D ∧ ∀ i, ¬p (C.scale i) → C.e x i = 0}
  add_mem' := by
    intro x y hx hy
    refine ⟨D.add_mem hx.1 hy.1, fun i hi ↦ ?_⟩
    rw [map_add, Pi.add_apply, hx.2 i hi, hy.2 i hi, zero_add]
  zero_mem' := ⟨D.zero_mem, by simp⟩
  smul_mem' := by
    intro r x hx
    refine ⟨D.smul_mem r hx.1, fun i hi ↦ ?_⟩
    rw [map_smul, Pi.smul_apply, hx.2 i hi, smul_zero]

@[simp] theorem mem_part {p : ℝ → Prop} {x : V} :
    x ∈ C.part D p ↔ x ∈ D ∧ ∀ i, ¬p (C.scale i) → C.e x i = 0 := Iff.rfl

theorem part_invariant (hd : ∀ x ∈ D, F x ∈ D) (p : ℝ → Prop) :
    ∀ x ∈ C.part D p, F x ∈ C.part D p := by
  intro x hx
  refine ⟨hd x hx.1, fun i hi ↦ ?_⟩
  rw [C.diagonal, hx.2 i hi, mul_zero]

theorem disjoint_part (D : Submodule ℝ V) {p q : ℝ → Prop}
    (h : ∀ i, p (C.scale i) → ¬q (C.scale i)) : Disjoint (C.part D p) (C.part D q) := by
  refine Submodule.disjoint_def.mpr fun x hx hy ↦ C.e.injective ?_
  rw [map_zero]
  ext i
  by_cases hp : p (C.scale i)
  · exact hy.2 i (h i hp)
  · exact hx.2 i hp


include C in
/-- The coordinates give a finite basis. -/
theorem finiteDimensional : FiniteDimensional ℝ V :=
  FiniteDimensional.of_injective C.e.toLinearMap C.e.injective

/-- Equality of all coordinates determines an element of a subspace. -/
theorem subtype_ext {x y : D} (h : ∀ i, C.e x i = C.e y i) : x = y :=
  Subtype.ext (C.e.injective (funext h))

/-- A weight of a nonzero part is positive. -/
theorem pos_of_part_ne_bot {r : ℝ} (hne : C.part D (· = r) ≠ ⊥) : 0 < r := by
  by_contra! h
  apply hne
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  apply C.e.injective
  ext i
  rw [map_zero, Pi.zero_apply]
  exact (C.mem_part.mp hx).2 i (ne_of_gt (h.trans_lt (C.scale_pos i)))

theorem part_le (D : Submodule ℝ V) (p : ℝ → Prop) : C.part D p ≤ D :=
  fun _ hx ↦ hx.1

/-- A diagonal operator is scalar on each weight space of its coordinates. -/
theorem apply_eq_smul_of_diagonal {f : Module.End ℝ V} {a : ℝ → ℝ}
    (hf : ∀ x i, C.e (f x) i = a (C.scale i) * C.e x i) {r : ℝ} {x : V}
    (hx : ∀ i, C.scale i ≠ r → C.e x i = 0) : f x = a r • x := by
  apply C.e.injective
  ext i
  rw [hf, map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : C.scale i = r
  · rw [hi]
  · rw [hx i hi, mul_zero, mul_zero]

theorem apply_eq_smul_of_coord_eq_zero {r : ℝ} {x : V}
    (hx : ∀ i, C.scale i ≠ r → C.e x i = 0) : F x = r • x :=
  C.apply_eq_smul_of_diagonal (a := fun x ↦ x) C.diagonal hx

theorem coord_eq_zero_of_apply_eq_smul {r : ℝ} {x : V} (hx : F x = r • x) :
    ∀ i, C.scale i ≠ r → C.e x i = 0 := by
  intro i hi
  have h := C.diagonal x i
  rw [hx, map_smul, Pi.smul_apply, smul_eq_mul] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left (Ne.symm hi)

include C in
/-- The images of the coordinate vectors form an eigenbasis. -/
theorem iSup_eigenspace_eq_top : (⨆ r : ℝ, F.eigenspace r) = ⊤ := by
  classical
  let b := (Pi.basisFun ℝ ι).map C.e.symm
  rw [← top_le_iff, ← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply (le_iSup (fun r ↦ F.eigenspace r) (C.scale i))
  apply Module.End.mem_eigenspace_iff.mpr
  apply C.apply_eq_smul_of_coord_eq_zero
  intro j hj
  have hji : j ≠ i := fun h ↦ hj (congrArg _ h)
  simp [b, hji]

include C in
/-- The endomorphism is semisimple because its eigenspaces span the space. -/
theorem isSemisimple : F.IsSemisimple :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top C.iSup_eigenspace_eq_top

/-- To prove that a subspace contains an invariant subspace, it is sufficient
to check this on vectors of a single weight. -/
theorem le_of_weight_vectors (hd : ∀ x ∈ D, F x ∈ D) {U : Submodule ℝ V}
    (h : ∀ r : ℝ, ∀ x ∈ D, (∀ i, C.scale i ≠ r → C.e x i = 0) → x ∈ U) :
    D ≤ U := by
  have := C.finiteDimensional
  have he := Submodule.eq_iSup_inf_genEigenspace 1 hd C.iSup_eigenspace_eq_top
  refine he.le.trans (iSup_le fun r x hx ↦ ?_)
  exact h r x hx.1 (C.coord_eq_zero_of_apply_eq_smul (Module.End.mem_eigenspace_iff.mp hx.2))

/-- If two predicates cover all coordinate weights, their parts span the invariant subspace. -/
theorem part_sup_part (hd : ∀ x ∈ D, F x ∈ D) {p q : ℝ → Prop}
    (h : ∀ i, p (C.scale i) ∨ q (C.scale i)) :
    C.part D p ⊔ C.part D q = D := by
  refine le_antisymm (sup_le (C.part_le _ _) (C.part_le _ _)) ?_
  apply C.le_of_weight_vectors hd
  intro r x hx hz
  by_cases hp : p r
  · exact Submodule.mem_sup_left ⟨hx, fun i hi ↦ hz i (fun h' ↦ hi (h'.symm ▸ hp))⟩
  · refine Submodule.mem_sup_right ⟨hx, fun i hi ↦ hz i ?_⟩
    intro he
    exact hp (he ▸ (h i).resolve_right hi)

end PositiveEigenbasis

end LinearMap
