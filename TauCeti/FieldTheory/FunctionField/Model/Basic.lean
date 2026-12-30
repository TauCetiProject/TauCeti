/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Ratio
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Projective models of function fields

A tuple of homogeneous coordinates gives a birational model when its ratios generate the
field. The least divisor bounding all coordinates controls the spaces in which homogeneous
polynomials evaluate. Its degree is positive because at least one ratio is transcendental.

The divisor depends on the representative of the projective point. Multiplication by a
common scalar subtracts its principal divisor, so the degree is independent of that choice.
-/

public section

open IntermediateField
open scoped IntermediateField

namespace TauCeti

/-- Homogeneous coordinates of a birational model in projective `n`-space over `k`. -/
@[ext]
structure Model (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) where
  /-- Coordinates of the generic point. -/
  coords : Fin (n + 1) → F
  /-- The coordinates define a projective point. -/
  coords_ne_zero : coords ≠ 0
  /-- Birationality means that the coordinate ratios generate the whole field. -/
  generates : adjoin k {y : F | ∃ i j, coords j ≠ 0 ∧ y = coords i / coords j} = ⊤

namespace Model

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}

noncomputable section

/-- The linear system spanned by the homogeneous coordinates. -/
def coordSpan (x : Model k F n) : Submodule k F :=
  Submodule.span k (Set.range x.coords)

theorem coordSpan_eq (x : Model k F n) :
    x.coordSpan = Submodule.span k (Set.range x.coords) := (rfl)

theorem coordSpan_le_iff (x : Model k F n) {V : Submodule k F} :
    x.coordSpan ≤ V ↔ ∀ i, x.coords i ∈ V := by
  rw [coordSpan_eq, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem finrank_coordSpan_le (x : Model k F n) :
    Module.finrank k x.coordSpan ≤ n + 1 := by
  rw [coordSpan_eq]
  simpa only [Fintype.card_fin, Set.finrank] using finrank_range_le_card (R := k) x.coords

/-- The coordinate span has maximal dimension exactly for a nondegenerate model,
i.e. one whose coordinates satisfy no nontrivial linear relation over the constants. -/
theorem finrank_coordSpan_eq_iff (x : Model k F n) :
    Module.finrank k x.coordSpan = n + 1 ↔ LinearIndependent k x.coords := by
  rw [coordSpan_eq, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    eq_comm]

variable (hF : IsFunctionField k F) (x : Model k F n)

open Classical in
/-- The least divisor whose Riemann–Roch space contains the coordinates. Zero coordinates
impose no constraint, even when the divisor has negative coefficients. -/
def divisor : Divisor k F :=
  (Finset.univ.filter fun i => x.coords i ≠ 0).sup'
    (by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp x.coords_ne_zero
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    fun i => if h : x.coords i = 0 then 0 else -Divisor.principal hF (Units.mk0 _ h)

/-- The universal property of the model divisor. -/
theorem divisor_le_iff {D : Divisor k F} :
    x.divisor hF ≤ D ↔ ∀ i, x.coords i ∈ riemannRochSpace D := by
  classical
  rw [divisor, Finset.sup'_le_iff]
  have hmem (i) (hi : x.coords i ≠ 0) :
      -Divisor.principal hF (Units.mk0 _ hi) ≤ D ↔ x.coords i ∈ riemannRochSpace D := by
    rw [neg_le_iff_add_nonneg, add_comm]
    exact (mem_riemannRochSpace_units_iff hF (z := Units.mk0 _ hi)).symm
  constructor
  · intro h i
    by_cases hi : x.coords i = 0
    · rw [hi]
      exact zero_mem _
    exact (hmem i hi).mp (by simpa only [dite_eq_right hi] using h i (by simp [hi]))
  · intro h i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [dite_eq_right hi']
    exact (hmem i hi').mpr (h i)

theorem coords_mem_riemannRochSpace (i) :
    x.coords i ∈ riemannRochSpace (x.divisor hF) :=
  (x.divisor_le_iff hF).mp le_rfl i

/-- The degree of the model is the degree of its bounding divisor. -/
def degree : ℤ := Divisor.degree (x.divisor hF)

theorem degree_eq : x.degree hF = Divisor.degree (x.divisor hF) := (rfl)

/-- At least one coordinate ratio is nonconstant over the algebraic closure of the constants
in the function field. -/
theorem exists_transcendental_div [Algebra.Transcendental k F] :
    ∃ i j, x.coords j ≠ 0 ∧ Transcendental k (x.coords i / x.coords j) := by
  by_contra! h
  have hle : (⊤ : IntermediateField k F) ≤ algebraicClosure k F := by
    rw [← x.generates, adjoin_le_iff]
    rintro _ ⟨i, j, hj, rfl⟩
    exact mem_algebraicClosure_iff.mpr (by simpa [Transcendental] using h i j hj)
  obtain ⟨t, ht⟩ :=
    Algebra.transcendental_def.mp (inferInstance : Algebra.Transcendental k F)
  exact ht (mem_algebraicClosure_iff.mp (hle mem_top))

/-- Every birational model of a function field has positive degree, including degenerate
models contained in a hyperplane. -/
theorem degree_pos : 0 < x.degree hF := by
  have : Algebra.Transcendental k F := Algebra.transcendental_def.mpr hF.exists_transcendental
  obtain ⟨i, j, hj, ht⟩ := x.exists_transcendental_div
  have := hF.finiteDimensional_adjoin ht
  rw [degree_eq]
  refine lt_of_lt_of_le ?_ (Divisor.finrank_adjoin_div_le_degree hF
    (x.coords_mem_riemannRochSpace hF i) (x.coords_mem_riemannRochSpace hF j) hj)
  exact_mod_cast Module.finrank_pos

section Scaling

/-- Common rescaling of the homogeneous coordinates by a nonzero function. -/
instance : SMul Fˣ (Model k F n) where
  smul c y := {
    coords := (c : F) • y.coords
    coords_ne_zero := smul_ne_zero c.ne_zero y.coords_ne_zero
    generates := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c.ne_zero,
        ne_eq, mul_eq_zero, c.ne_zero, false_or]
      exact y.generates }

@[simp]
theorem coords_smul (c : Fˣ) : (c • x).coords = (c : F) • x.coords := (rfl)

instance : MulAction Fˣ (Model k F n) where
  one_smul y := by ext i; simp
  mul_smul a b y := by ext i; simp [mul_assoc]

open scoped Pointwise in
/-- Rescaling transports the coordinate span by multiplication. -/
@[simp]
theorem coordSpan_smul (c : Fˣ) : (c • x).coordSpan = (c : F) • x.coordSpan := by
  rw [coordSpan_eq, coords_smul, Pi.smul_def, Set.range_smul,
    Submodule.span_smul, coordSpan_eq]

private theorem divisor_smul_le (c : Fˣ) :
    (c • x).divisor hF ≤ x.divisor hF - Divisor.principal hF c := by
  rw [divisor_le_iff, coords_smul]
  exact fun i => mul_mem_riemannRochSpace_sub_principal hF c (x.coords_mem_riemannRochSpace hF i)

/-- Rescaling subtracts the principal divisor of the scalar. -/
@[simp]
theorem divisor_smul (c : Fˣ) :
    (c • x).divisor hF = x.divisor hF - Divisor.principal hF c := by
  refine le_antisymm (x.divisor_smul_le hF c) (sub_le_iff_le_add.mpr ?_)
  simpa only [inv_smul_smul, Divisor.principal_inv, sub_neg_eq_add] using
    (c • x).divisor_smul_le hF c⁻¹

/-- Projectively equal coordinate tuples have the same degree. -/
@[simp]
theorem degree_smul (c : Fˣ) : (c • x).degree hF = x.degree hF := by
  simp only [degree_eq, divisor_smul, map_sub, Divisor.degree_principal, sub_zero]

end Scaling

theorem coordSpan_le_riemannRochSpace :
    x.coordSpan ≤ riemannRochSpace (x.divisor hF) :=
  x.coordSpan_le_iff.mpr (x.coords_mem_riemannRochSpace hF)

/-- The ratios of arbitrary elements of the coordinate span generate the function field. -/
theorem adjoin_div_coordSpan :
    adjoin k {z : F | ∃ a ∈ x.coordSpan,
      ∃ b ∈ x.coordSpan, b ≠ 0 ∧ z = a / b} = ⊤ := by
  rw [coordSpan_eq, adjoin_div_span_range, x.generates]

/-- Every model with the same coordinate span has the same divisor. -/
theorem divisor_eq_of_coordSpan_eq {m : ℕ} {y : Model k F m} (h : x.coordSpan = y.coordSpan) :
    x.divisor hF = y.divisor hF := by
  apply le_antisymm
  · rw [divisor_le_iff, ← coordSpan_le_iff, h]
    exact y.coordSpan_le_riemannRochSpace hF
  · rw [divisor_le_iff, ← coordSpan_le_iff, ← h]
    exact x.coordSpan_le_riemannRochSpace hF

section ChangeCoords

open Matrix
open scoped MatrixGroups

variable (A : GL (Fin (n + 1)) k)

/-- Change homogeneous coordinates by an invertible matrix over the constants. -/
instance : SMul (GL (Fin (n + 1)) k) (Model k F n) where
  smul B y := by
    let C := GeneralLinearGroup.map (algebraMap k F) B
    refine ⟨C.val *ᵥ y.coords, ?_, ?_⟩
    · simpa only [mulVec_zero] using (mulVec_injective_of_isUnit C.isUnit).ne y.coords_ne_zero
    · rw [← adjoin_div_span_range, GeneralLinearGroup.span_range_map_mulVec,
        adjoin_div_span_range, y.generates]

@[simp]
theorem coords_smul_matrix :
    (A • x).coords = (GeneralLinearGroup.map (algebraMap k F) A).val *ᵥ x.coords := (rfl)

instance : MulAction (GL (Fin (n + 1)) k) (Model k F n) where
  one_smul y := by apply Model.ext; simp
  mul_smul B C y := by apply Model.ext; simp [mulVec_mulVec]

/-- Invertible changes of coordinates preserve the linear system. -/
@[simp]
theorem coordSpan_smul_matrix : (A • x).coordSpan = x.coordSpan := by
  rw [coordSpan_eq, coords_smul_matrix, GeneralLinearGroup.span_range_map_mulVec, coordSpan_eq]

/-- The model divisor is invariant under linear changes of coordinates. -/
@[simp]
theorem divisor_smul_matrix : (A • x).divisor hF = x.divisor hF :=
  (A • x).divisor_eq_of_coordSpan_eq hF (x.coordSpan_smul_matrix A)

@[simp]
theorem degree_smul_matrix : (A • x).degree hF = x.degree hF := by
  rw [degree_eq, divisor_smul_matrix, degree_eq]

end ChangeCoords

section Line

variable (t : F) (ht : k⟮t⟯ = ⊤)

/-- A field generator gives a model in the projective line with coordinates
`(t : 1)`. -/
def ofGenerator (ht : k⟮t⟯ = ⊤) : Model k F 1 where
  coords := ![t, 1]
  coords_ne_zero := fun he => one_ne_zero (α := F) (congrFun he 1)
  generates := by
    refine top_le_iff.mp ?_
    rw [← ht, adjoin_simple_le_iff]
    exact subset_adjoin k _ ⟨0, 1, one_ne_zero, (div_one t).symm⟩

@[simp]
theorem coords_ofGenerator : (ofGenerator t ht).coords = ![t, 1] := (rfl)

/-- A pencil `(t : 1)` is a birational model precisely when `t` generates the whole field. -/
theorem exists_coords_eq_pair_iff :
    (∃ y : Model k F 1, y.coords = ![t, 1]) ↔ k⟮t⟯ = ⊤ := by
  refine ⟨?_, fun h => ⟨ofGenerator t h, coords_ofGenerator t h⟩⟩
  rintro ⟨y, hy⟩
  have hm (i) : y.coords i ∈ k⟮t⟯ := by
    rw [hy]
    fin_cases i
    · exact mem_adjoin_simple_self k t
    · exact one_mem _
  refine top_le_iff.mp ?_
  rw [← y.generates, adjoin_le_iff]
  rintro _ ⟨i, j, -, rfl⟩
  exact div_mem (hm i) (hm j)

/-- In the affine chart with last coordinate one, the model divisor of the line is
the pole divisor of its parameter. -/
theorem divisor_ofGenerator (ht₀ : t ≠ 0) :
    (ofGenerator t ht).divisor hF = Divisor.poles hF (Units.mk0 t ht₀) := by
  have hm := (ofGenerator t ht).coords_mem_riemannRochSpace hF
  rw [coords_ofGenerator] at hm
  apply le_antisymm
  · rw [divisor_le_iff, coords_ofGenerator]
    intro i
    fin_cases i
    · exact mem_riemannRochSpace_poles hF (Units.mk0 t ht₀)
    · exact one_mem_riemannRochSpace_iff.mpr (Divisor.poles_nonneg hF _)
  · exact (poles_le_iff_mem_riemannRochSpace hF
      (one_mem_riemannRochSpace_iff.mp (hm 1)) (Units.mk0 t ht₀)).mpr (hm 0)

/-- The projective line has degree one in the coordinates of a field generator. -/
@[simp]
theorem degree_ofGenerator : (ofGenerator t ht).degree hF = 1 := by
  have : Algebra.Transcendental k F := Algebra.transcendental_def.mpr hF.exists_transcendental
  have htr := transcendental_of_adjoin_simple_eq_top ht
  rw [degree_eq, divisor_ofGenerator hF t ht htr.ne_zero,
    Divisor.degree_poles hF (Units.mk0 t htr.ne_zero) htr, Units.val_mk0]
  exact_mod_cast IntermediateField.finrank_eq_one_iff_eq_top.mpr ht

end Line

end

end Model

end TauCeti
