/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Determinant-indexed projective matrix modules

For a positive integer `n`, the Eichler--Selberg trace formula uses integral two-by-two matrices
of determinant `n`, modulo simultaneous sign. This file supplies that carrier and its left,
inverse right, and conjugation actions of `PSL(2, ℤ)`. The corresponding `SL(2, ℤ)` maps
on representatives provide the descent to the projective group. These are the input for the
group-ring calculations in the Popa--Zagier construction of the trace formula.

Inverse right multiplication is written as a left action. Its representative formula is
`A ↦ A * g⁻¹`, so applying `h` and then `g` gives the action of `g * h`; in `GL(2, ℚ)`, through
`FixedDetMatrices.toGL`, it is right multiplication by `g⁻¹`
(`TauCeti.toGL_traceFormulaMatrixRight`). On the upper-triangular representatives
`FixedDetMatrices.reps n`, `n ≠ 0`, of `SL(2, ℤ) \ ℳₙ`, it is read as `TauCeti.repsRightMul`,
the representative of the coset of `A g⁻¹`; this is injective on the representatives
(`TauCeti.repsRightMul_injOn`), so it permutes the cosets. It preserves the primitive
representatives `FixedDetMatrices.primitiveReps n` and permutes them
(`TauCeti.image_repsRightMul_primitiveReps`).

The right and conjugation actions are also `MulAction` instances, of `PSL(2, ℤ)ᵐᵒᵖ` and of
`ConjAct PSL(2, ℤ)`. With `open scoped RightActions`, `x <• g`, that is `MulOpposite.op g • x`,
is Popa--Zagier's product `M · g`, right multiplication by `g` itself; it equals
`x.rightPSL g⁻¹`. Conjugation `ConjAct.toConjAct g • x` equals `g • x <• g⁻¹`.

For `n ≠ 0` the left action of `PSL(2, ℤ)` is free
(`TauCeti.TraceFormulaMatrixModule.isCancelSMul`): a matrix of nonzero determinant is cancellable,
so `g A = ±A` forces `g = ±1` (`TauCeti.TraceFormulaMatrixModule.eq_one_or_eq_neg_one_of_smul_eq`).
Likewise `A g = ±A` forces `g = ±1`
(`TauCeti.TraceFormulaMatrixModule.eq_one_or_eq_neg_one_of_op_smul_eq`), so the right action is
free (`TauCeti.TraceFormulaMatrixModule.isCancelSMul_mulOpposite`).

Elements of the group ring `k[ℳₙ]` are given by weights on integral matrices:
`TauCeti.TraceFormulaMatrixModule.ofWeight n w B hw`, over any semiring `k`, gives the class of `A`
the coefficient `w A + w (-A)` (`TauCeti.TraceFormulaMatrixModule.coeff_ofWeight_mk`), a bound `B`
on the entries of the determinant-`n` matrices of nonzero weight making the support finite.
Its right coset sums are the sums of `w` over the matrices in the coset
(`TauCeti.TraceFormulaMatrixModule.mapDomain_orbitRel_mk_coeff_ofWeight`). Conversely, a
sign-invariant function `f` of determinant-`n` matrices extends linearly to `k[ℳₙ]`
(`TauCeti.TraceFormulaMatrixModule.linearLift`), sending `∑ c_M M` to `∑ c_M f M`.

## References

* A. Popa and D. Zagier, *An elementary proof of the Eichler--Selberg trace formula*,
  J. Reine Angew. Math. 762 (2020), 105--122, arXiv:1711.00327, Section 1.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti

/-! ### The projective determinant fibre -/

/-- Integral two-by-two matrices of determinant `n`. -/
abbrev TraceFormulaMatrix (n : ℤ) := FixedDetMatrix (Fin 2) ℤ n

/-- The diagonal matrix `diag(d₀, d₁)`, as a matrix of determinant `n = d₀ d₁`. -/
def TraceFormulaMatrix.diagonal {n : ℤ} (d₀ d₁ : ℤ) (h : d₀ * d₁ = n) : TraceFormulaMatrix n :=
  ⟨!![d₀, 0; 0, d₁], by simp [Matrix.det_fin_two_of, h]⟩

/-- The underlying matrix of `TraceFormulaMatrix.diagonal d₀ d₁ h` is `diag(d₀, d₁)`. -/
@[simp]
theorem TraceFormulaMatrix.val_diagonal {n : ℤ} (d₀ d₁ : ℤ) (h : d₀ * d₁ = n) :
    (TraceFormulaMatrix.diagonal d₀ d₁ h).val = !![d₀, 0; 0, d₁] := (rfl)

instance (n : ℤ) : Neg (TraceFormulaMatrix n) where
  neg A := ⟨-A.val, by simpa [Matrix.det_neg] using A.property⟩

/-- Negation of a determinant fibre is computed on its underlying matrix. -/
@[simp]
theorem TraceFormulaMatrix.val_neg {n : ℤ} (A : TraceFormulaMatrix n) : (-A).val = -A.val := rfl

instance (n : ℤ) : InvolutiveNeg (TraceFormulaMatrix n) where
  neg_neg A := by
    apply FixedDetMatrices.ext'
    simp

/-- Two determinant-`n` matrices define the same projective matrix when they differ by sign. -/
instance (n : ℤ) : Setoid (TraceFormulaMatrix n) where
  r A B := A = B ∨ A = -B
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro A
      exact Or.inl rfl
    · intro A B h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h]; simp)
    · intro A B C hAB hBC
      rcases hAB with hAB | hAB
      · exact hAB ▸ hBC
      · rcases hBC with hBC | hBC
        · exact Or.inr (hBC ▸ hAB)
        · exact Or.inl (by rw [hAB, hBC]; simp)

/-- The projective determinant-`n` matrix module `ℳₙ`: matrices modulo simultaneous sign. -/
abbrev TraceFormulaMatrixModule (n : ℤ) :=
  Quotient (inferInstance : Setoid (TraceFormulaMatrix n))

/-- The projective class of a determinant-`n` matrix. -/
def TraceFormulaMatrixModule.mk {n : ℤ} (A : TraceFormulaMatrix n) : TraceFormulaMatrixModule n :=
  Quotient.mk'' A

/-- Passing to the projective matrix module identifies a matrix with its negative. -/
@[simp]
theorem TraceFormulaMatrixModule.mk_neg {n : ℤ} (A : TraceFormulaMatrix n) :
    TraceFormulaMatrixModule.mk (-A) = TraceFormulaMatrixModule.mk A :=
  Quotient.sound (Or.inr rfl)

/-- A sign-invariant function of determinant-`n` matrices, descended to `ℳₙ`, takes the class of
`A` to its value at `A`. -/
@[simp]
theorem TraceFormulaMatrixModule.lift_mk {n : ℤ} {β : Sort*} (f : TraceFormulaMatrix n → β)
    (h : ∀ A B, A ≈ B → f A = f B) (A : TraceFormulaMatrix n) :
    Quotient.lift f h (TraceFormulaMatrixModule.mk A) = f A := (rfl)

/-- Two representatives of `ℳₙ` agree exactly when they are equal up to simultaneous sign. -/
@[simp]
theorem TraceFormulaMatrixModule.mk_eq_iff {n : ℤ} {A B : TraceFormulaMatrix n} :
    TraceFormulaMatrixModule.mk A = TraceFormulaMatrixModule.mk B ↔ A = B ∨ A = -B := by
  constructor
  · exact Quotient.exact
  · intro h
    apply Quotient.sound
    exact h

/-- To prove a property of every projective determinant matrix, it suffices to prove it on
representatives. -/
@[elab_as_elim]
theorem TraceFormulaMatrixModule.induction {n : ℤ} {p : TraceFormulaMatrixModule n → Prop}
    (h : ∀ A, p (TraceFormulaMatrixModule.mk A)) (x) : p x := by
  refine Quotient.inductionOn x fun A ↦ ?_
  exact h A

/-- Every projective determinant matrix has a determinant-fibre representative. -/
theorem TraceFormulaMatrixModule.mk_surjective {n : ℤ} :
    Function.Surjective (TraceFormulaMatrixModule.mk : TraceFormulaMatrix n →
      TraceFormulaMatrixModule n) :=
  fun x ↦ TraceFormulaMatrixModule.induction (fun A ↦ ⟨A, rfl⟩) x

/-! ### The three modular-group actions -/

/-- Right multiplication by the inverse of an integral determinant-one matrix. -/
public def traceFormulaMatrixRight {n : ℤ} (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    TraceFormulaMatrix n :=
  ⟨A.val * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), by
    rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, A.property, mul_one]⟩

/-- Inverse right multiplication is computed on the underlying matrix. -/
@[simp]
theorem val_traceFormulaMatrixRight {n : ℤ} (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    (traceFormulaMatrixRight g A).val =
      A.val * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := (rfl)

/-- For `n ≠ 0`, inverse right multiplication becomes right multiplication by the image of `g⁻¹`
in `GL(2, ℚ)`. -/
theorem toGL_traceFormulaMatrixRight {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ))
    (A : TraceFormulaMatrix n) :
    FixedDetMatrices.toGL hn (traceFormulaMatrixRight g A) =
      FixedDetMatrices.toGL hn A * Matrix.SpecialLinearGroup.mapGL ℚ g⁻¹ := by
  ext : 1
  rw [Units.val_mul, FixedDetMatrices.coe_toGL, FixedDetMatrices.coe_toGL,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix, val_traceFormulaMatrixRight]
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

/-- For `n ≠ 0`, inverse right multiplication becomes right multiplication by the image of `g⁻¹`
in `GL(2, ℝ)`. -/
theorem toGLReal_traceFormulaMatrixRight {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ))
    (A : TraceFormulaMatrix n) :
    FixedDetMatrices.toGLReal hn (traceFormulaMatrixRight g A) =
      FixedDetMatrices.toGLReal hn A * Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹ := by
  rw [FixedDetMatrices.toGLReal_eq_map_toGL, toGL_traceFormulaMatrixRight, map_mul,
    Matrix.SpecialLinearGroup.map_mapGL, FixedDetMatrices.toGLReal_eq_map_toGL]

/-- Inverse right multiplication preserves and reflects primitivity. -/
theorem isPrimitive_traceFormulaMatrixRight_iff {n : ℤ} (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    IsPrimitive (traceFormulaMatrixRight g A).val ↔ IsPrimitive A.val := by
  rw [val_traceFormulaMatrixRight, ← Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Units.isPrimitive_mul_units_iff]

/-! ### Right multiplication on the upper-triangular representatives -/

/-- A matrix of `SL(2, ℤ)` moving the right translate `A g⁻¹` back into
`FixedDetMatrices.reps n`. -/
noncomputable def repsRightMulFactor {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ))
    (A : TraceFormulaMatrix n) :
    SL(2, ℤ) :=
  (FixedDetMatrices.exists_smul_mem_reps hn (traceFormulaMatrixRight g A)).choose

/-- **Right multiplication by `g⁻¹` on `SL(2, ℤ) \ ℳₙ`**, read on the representatives
`FixedDetMatrices.reps n`: the representative of the coset `SL(2, ℤ) A g⁻¹`. -/
noncomputable def repsRightMul {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    TraceFormulaMatrix n :=
  repsRightMulFactor hn g A • traceFormulaMatrixRight g A

/-- The defining equation of `repsRightMul`: the right translate `A g⁻¹` moved by
`repsRightMulFactor`. -/
theorem repsRightMul_def {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    repsRightMul hn g A = repsRightMulFactor hn g A • traceFormulaMatrixRight g A := (rfl)

/-- The right translate `repsRightMul hn g A` is a representative. -/
theorem repsRightMul_mem_reps {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    repsRightMul hn g A ∈ FixedDetMatrices.reps n :=
  (FixedDetMatrices.exists_smul_mem_reps hn (traceFormulaMatrixRight g A)).choose_spec

/-- In `GL(2, ℚ)`, `repsRightMul hn g A` is `A g⁻¹` moved on the left by
`repsRightMulFactor hn g A`. -/
theorem toGL_repsRightMul {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    FixedDetMatrices.toGL hn (repsRightMul hn g A) =
      Matrix.SpecialLinearGroup.mapGL ℚ (repsRightMulFactor hn g A) *
        (FixedDetMatrices.toGL hn A * Matrix.SpecialLinearGroup.mapGL ℚ g⁻¹) := by
  rw [repsRightMul_def, FixedDetMatrices.toGL_smul, toGL_traceFormulaMatrixRight]

/-- In `GL(2, ℝ)`, `repsRightMul hn g A` is `A g⁻¹` moved on the left by
`repsRightMulFactor hn g A`. -/
theorem toGLReal_repsRightMul {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    FixedDetMatrices.toGLReal hn (repsRightMul hn g A) =
      Matrix.SpecialLinearGroup.mapGL ℝ (repsRightMulFactor hn g A) *
        (FixedDetMatrices.toGLReal hn A * Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) := by
  rw [repsRightMul_def, FixedDetMatrices.toGLReal_smul, toGLReal_traceFormulaMatrixRight]

/-- Right multiplication by `g⁻¹` permutes `SL(2, ℤ) \ ℳₙ`: distinct cosets have distinct right
translates. -/
theorem repsRightMul_injOn {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ)) :
    Set.InjOn (repsRightMul hn g) (FixedDetMatrices.reps n) := by
  intro A hA B hB h
  have hGL := congrArg (FixedDetMatrices.toGL hn) h
  simp only [toGL_repsRightMul] at hGL
  -- cancel `g` on the right and move the left factors across: `A = h • B` for some `h`
  have hAB : FixedDetMatrices.toGL hn A =
      FixedDetMatrices.toGL hn
        (((repsRightMulFactor hn g A)⁻¹ * repsRightMulFactor hn g B) • B) := by
    rw [FixedDetMatrices.toGL_smul, map_mul, map_inv]
    simpa [mul_assoc] using
      congrArg (fun x ↦ (Matrix.SpecialLinearGroup.mapGL ℚ (repsRightMulFactor hn g A))⁻¹ * x *
        (Matrix.SpecialLinearGroup.mapGL ℚ g⁻¹)⁻¹) hGL
  exact (FixedDetMatrices.eq_of_smul_eq_of_mem_reps hB hA
    (FixedDetMatrices.toGL_injective hn hAB).symm).symm

/-- Right multiplication by `g⁻¹` preserves the primitive representatives. -/
theorem repsRightMul_mem_primitiveReps {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ))
    {A : TraceFormulaMatrix n}
    (hA : A ∈ FixedDetMatrices.primitiveReps n) :
    repsRightMul hn g A ∈ FixedDetMatrices.primitiveReps n := by
  refine FixedDetMatrices.mem_primitiveReps.2 ⟨repsRightMul_mem_reps hn g A, ?_⟩
  rw [repsRightMul_def, FixedDetMatrices.isPrimitive_smul_iff,
    isPrimitive_traceFormulaMatrixRight_iff]
  exact (FixedDetMatrices.mem_primitiveReps.1 hA).2

/-- Right multiplication by `g⁻¹` is injective on the primitive representatives. -/
theorem repsRightMul_injOn_primitiveReps {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ)) :
    Set.InjOn (repsRightMul hn g)
      (FixedDetMatrices.primitiveReps n : Set (TraceFormulaMatrix n)) :=
  (repsRightMul_injOn hn g).mono fun _ hA ↦ (FixedDetMatrices.mem_primitiveReps.1 hA).1

open scoped Classical in
/-- Right multiplication by `g⁻¹` permutes the `SL(2, ℤ)`-orbits of primitive matrices: the
representatives of the right translates of `FixedDetMatrices.primitiveReps n` are again all of
`FixedDetMatrices.primitiveReps n`. -/
theorem image_repsRightMul_primitiveReps {n : ℤ} (hn : n ≠ 0) (g : SL(2, ℤ)) :
    (FixedDetMatrices.primitiveReps n).image (repsRightMul hn g) =
      FixedDetMatrices.primitiveReps n := by
  refine Finset.eq_of_subset_of_card_le ?_
    (Finset.card_image_of_injOn (repsRightMul_injOn_primitiveReps hn g)).ge
  intro B hB
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
  exact repsRightMul_mem_primitiveReps hn g hA

/-- For `n ≠ 0`, a determinant-`n` matrix and its negative act in the same way on the cusps
`ℙ¹(ℚ)`. -/
theorem toGL_neg_smul {n : ℤ} (hn : n ≠ 0) (A : TraceFormulaMatrix n) (α : OnePoint ℚ) :
    FixedDetMatrices.toGL hn (-A) • α = FixedDetMatrices.toGL hn A • α := by
  cases α with
  | infty => simp [OnePoint.smul_infty_eq_ite, neg_div_neg_eq]
  | coe c =>
    simp only [OnePoint.smul_some_eq_ite, FixedDetMatrices.coe_toGL, TraceFormulaMatrix.val_neg,
      Matrix.map_apply, Matrix.neg_apply, Int.cast_neg, neg_mul, ← neg_add, neg_eq_zero,
      neg_div_neg_eq]

/-- Left multiplication makes `ℳₙ` an `SL(2, ℤ)`-set. -/
instance (n : ℤ) : SMul SL(2, ℤ) (TraceFormulaMatrixModule n) where
  smul g := Quotient.map' (g • ·) fun A B h ↦ by
    rcases h with h | h
    · exact Or.inl (h ▸ rfl)
    · right
      apply FixedDetMatrices.ext'
      subst A
      simp [FixedDetMatrices.smul_coe]

instance (n : ℤ) : MulAction SL(2, ℤ) (TraceFormulaMatrixModule n) where
  one_smul x := by
    refine Quotient.inductionOn x fun A ↦ ?_
    exact congrArg TraceFormulaMatrixModule.mk (one_smul _ A)
  mul_smul g h x := by
    refine Quotient.inductionOn x fun A ↦ ?_
    exact congrArg TraceFormulaMatrixModule.mk (mul_smul g h A)

/-- Left multiplication on a projective class is computed on any representative. -/
@[simp]
theorem TraceFormulaMatrixModule.smul_mk {n : ℤ} (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    g • TraceFormulaMatrixModule.mk A = TraceFormulaMatrixModule.mk (g • A) :=
  (rfl)

/-- The central sign acts trivially on the projective determinant fibre. -/
@[simp]
theorem TraceFormulaMatrixModule.neg_one_smul {n : ℤ} (x : TraceFormulaMatrixModule n) :
    (-1 : SL(2, ℤ)) • x = x := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  rw [TraceFormulaMatrixModule.smul_mk]
  calc
    TraceFormulaMatrixModule.mk ((-1 : SL(2, ℤ)) • A) =
        TraceFormulaMatrixModule.mk (-A) := by
          congr 1
          apply FixedDetMatrices.ext'
          simp [FixedDetMatrices.smul_coe]
    _ = TraceFormulaMatrixModule.mk A := TraceFormulaMatrixModule.mk_neg A

/-- The left action of `PSL(2, ℤ)` on projective determinant-`n` matrices. -/
instance (n : ℤ) : MulAction PSL(2, ℤ) (TraceFormulaMatrixModule n) :=
  MulAction.compHom _ <| QuotientGroup.lift (Subgroup.center SL(2, ℤ))
    (MulAction.toPermHom SL(2, ℤ) (TraceFormulaMatrixModule n)) fun c hc ↦
      MonoidHom.mem_ker.mpr <| Equiv.ext fun x ↦ by
        rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hc with
          rfl | rfl
        · simp
        · simpa only [MulAction.toPermHom_apply, MulAction.toPerm_apply,
            Equiv.Perm.one_apply] using TraceFormulaMatrixModule.neg_one_smul x

/-- A projective modular-group element represented by `g` acts as `g`. -/
@[simp]
theorem TraceFormulaMatrixModule.coe_smul {n : ℤ} (g : SL(2, ℤ))
    (x : TraceFormulaMatrixModule n) : (g : PSL(2, ℤ)) • x = g • x := by
  rw [MulAction.compHom_smul_def, QuotientGroup.lift_mk, Equiv.Perm.smul_def,
    MulAction.toPermHom_apply, MulAction.toPerm_apply]

/-- For `n ≠ 0`, only `±1` in `SL(2, ℤ)` fixes an element of `ℳₙ`. -/
theorem TraceFormulaMatrixModule.eq_one_or_eq_neg_one_of_smul_eq {n : ℤ} (hn : n ≠ 0) {g : SL(2, ℤ)}
    {x : TraceFormulaMatrixModule n} (h : g • x = x) : g = 1 ∨ g = -1 := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  -- `A` is cancellable on the right, as its determinant `n` is nonzero
  have hA := (isRegular_of_isLeftRegular_det (A.property ▸ IsRegular.of_ne_zero hn).left).right
  rw [TraceFormulaMatrixModule.smul_mk, TraceFormulaMatrixModule.mk_eq_iff] at h
  rcases h with h | h <;> [left; right] <;>
    exact Subtype.ext <| hA <| by simpa [FixedDetMatrices.smul_coe] using congrArg Subtype.val h

/-- For `n ≠ 0`, `PSL(2, ℤ)` acts freely on `ℳₙ`. -/
theorem TraceFormulaMatrixModule.isCancelSMul {n : ℤ} (hn : n ≠ 0) :
    IsCancelSMul PSL(2, ℤ) (TraceFormulaMatrixModule n) := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x h ↦ ?_
  induction g using QuotientGroup.induction_on with | H g => ?_
  rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  exact TraceFormulaMatrixModule.eq_one_or_eq_neg_one_of_smul_eq hn
    ((TraceFormulaMatrixModule.coe_smul g x).symm.trans h)

/-- The right multiplication action on `ℳₙ`, expressed as a left action through inversion. -/
public def TraceFormulaMatrixModule.right {n : ℤ} (x : TraceFormulaMatrixModule n) (g : SL(2, ℤ)) :
    TraceFormulaMatrixModule n :=
  Quotient.map' (traceFormulaMatrixRight g) (fun A B h ↦ by
    rcases h with h | h
    · exact Or.inl (h ▸ rfl)
    · right
      apply FixedDetMatrices.ext'
      have hval : A.val = -B.val := congrArg Subtype.val h
      rw [val_traceFormulaMatrixRight, TraceFormulaMatrix.val_neg, val_traceFormulaMatrixRight,
        hval, Matrix.neg_mul]) x

/-- Inverse right multiplication on a projective class is computed on any representative. -/
@[simp]
theorem TraceFormulaMatrixModule.right_mk {n : ℤ} (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    (TraceFormulaMatrixModule.mk A).right g =
      TraceFormulaMatrixModule.mk (traceFormulaMatrixRight g A) := (rfl)

/-- The conjugation action on `ℳₙ`, expressed as a left action by `A ↦ g A g⁻¹`. -/
public def TraceFormulaMatrixModule.conj {n : ℤ} (x : TraceFormulaMatrixModule n) (g : SL(2, ℤ)) :
    TraceFormulaMatrixModule n := g • x.right g

/-- Conjugation on a projective class is computed on any representative. -/
@[simp]
theorem TraceFormulaMatrixModule.conj_mk {n : ℤ} (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    (TraceFormulaMatrixModule.mk A).conj g =
      TraceFormulaMatrixModule.mk (g • traceFormulaMatrixRight g A) := (rfl)

/-- Inverse right multiplication fixes `ℳₙ` at the identity. -/
@[simp]
theorem TraceFormulaMatrixModule.right_one {n : ℤ}
    (x : TraceFormulaMatrixModule n) : x.right 1 = x := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  rw [TraceFormulaMatrixModule.right_mk]
  congr 1
  apply FixedDetMatrices.ext'
  simp

/-- Inverse right multiplication defines a left action. -/
@[simp]
theorem TraceFormulaMatrixModule.right_mul {n : ℤ} (g h : SL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    x.right (g * h) = (x.right h).right g := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  simp only [TraceFormulaMatrixModule.right_mk]
  congr 1
  apply FixedDetMatrices.ext'
  simp only [val_traceFormulaMatrixRight, _root_.mul_inv_rev,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

/-- Inverse right multiplication by `g` is cancelled by its inverse. -/
@[simp]
theorem TraceFormulaMatrixModule.right_inv_right {n : ℤ} (g : SL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    (x.right g).right g⁻¹ = x := by
  rw [← TraceFormulaMatrixModule.right_mul]
  simp

/-- Inverse right multiplication by the inverse of `g` is cancelled by `g`. -/
@[simp]
theorem TraceFormulaMatrixModule.right_right_inv {n : ℤ} (g : SL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    (x.right g⁻¹).right g = x := by
  rw [← TraceFormulaMatrixModule.right_mul]
  simp

/-- The central sign also acts trivially by inverse right multiplication. -/
@[simp]
theorem TraceFormulaMatrixModule.right_neg_one {n : ℤ} (x : TraceFormulaMatrixModule n) :
    x.right (-1 : SL(2, ℤ)) = x := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  rw [TraceFormulaMatrixModule.right_mk]
  calc
    TraceFormulaMatrixModule.mk (traceFormulaMatrixRight (-1) A) =
        TraceFormulaMatrixModule.mk (-A) := by
          congr 1
          apply FixedDetMatrices.ext'
          simp
    _ = TraceFormulaMatrixModule.mk A := TraceFormulaMatrixModule.mk_neg A

/-- Inverse right multiplication, packaged as permutations for descent to `PSL(2, ℤ)`. -/
private def traceFormulaMatrixRightHom (n : ℤ) :
    SL(2, ℤ) →* Equiv.Perm (TraceFormulaMatrixModule n) where
  toFun g := {
    toFun := fun x ↦ x.right g
    invFun := fun x ↦ x.right g⁻¹
    left_inv := TraceFormulaMatrixModule.right_inv_right g
    right_inv := TraceFormulaMatrixModule.right_right_inv g
  }
  map_one' := Equiv.ext fun x ↦ TraceFormulaMatrixModule.right_one x
  map_mul' g h := Equiv.ext fun x ↦ TraceFormulaMatrixModule.right_mul g h x

/-- Inverse right multiplication descends through the central quotient. -/
public def TraceFormulaMatrixModule.rightPSLHom (n : ℤ) :
    PSL(2, ℤ) →* Equiv.Perm (TraceFormulaMatrixModule n) :=
  QuotientGroup.lift (Subgroup.center SL(2, ℤ)) (traceFormulaMatrixRightHom n)
    fun c hc ↦ by
      rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hc with
        rfl | rfl
      · simp
      · exact Equiv.ext fun x ↦ TraceFormulaMatrixModule.right_neg_one x

/-- Inverse right multiplication by a projective modular-group element. -/
public def TraceFormulaMatrixModule.rightPSL {n : ℤ} (x : TraceFormulaMatrixModule n)
    (g : PSL(2, ℤ)) :
    TraceFormulaMatrixModule n := TraceFormulaMatrixModule.rightPSLHom n g x

/-- The packaged permutation action agrees with inverse right multiplication. -/
@[simp]
theorem TraceFormulaMatrixModule.rightPSLHom_apply {n : ℤ} (g : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    TraceFormulaMatrixModule.rightPSLHom n g x = x.rightPSL g := by
  unfold TraceFormulaMatrixModule.rightPSL
  rfl

/-- A representative acts by inverse right multiplication. -/
@[simp]
theorem TraceFormulaMatrixModule.rightPSL_coe {n : ℤ} (g : SL(2, ℤ))
    (x : TraceFormulaMatrixModule n) : x.rightPSL (g : PSL(2, ℤ)) = x.right g := by
  rw [TraceFormulaMatrixModule.rightPSL, TraceFormulaMatrixModule.rightPSLHom,
    QuotientGroup.lift_mk, traceFormulaMatrixRightHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.coe_fn_mk]

/-- The identity acts trivially by inverse right multiplication. -/
@[simp]
theorem TraceFormulaMatrixModule.rightPSL_one {n : ℤ} (x : TraceFormulaMatrixModule n) :
    x.rightPSL 1 = x := by
  unfold TraceFormulaMatrixModule.rightPSL
  rw [map_one]
  rfl

/-- Inverse right multiplication gives a left action of `PSL(2, ℤ)`. -/
@[simp]
theorem TraceFormulaMatrixModule.rightPSL_mul {n : ℤ} (g h : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    x.rightPSL (g * h) = (x.rightPSL h).rightPSL g := by
  unfold TraceFormulaMatrixModule.rightPSL
  rw [map_mul]
  rfl

/-- Projective inverse right multiplication by `g` is cancelled by its inverse. -/
@[simp]
theorem TraceFormulaMatrixModule.rightPSL_inv_rightPSL {n : ℤ} (g : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    (x.rightPSL g).rightPSL g⁻¹ = x := by
  rw [← TraceFormulaMatrixModule.rightPSL_mul]
  simp

/-- Projective inverse right multiplication by the inverse of `g` is cancelled by `g`. -/
@[simp]
theorem TraceFormulaMatrixModule.rightPSL_rightPSL_inv {n : ℤ} (g : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    (x.rightPSL g⁻¹).rightPSL g = x := by
  rw [← TraceFormulaMatrixModule.rightPSL_mul]
  simp

/-- Left multiplication commutes with the right modular-group action on `ℳₙ`. -/
@[simp]
theorem TraceFormulaMatrixModule.right_smul {n : ℤ} (g h : SL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    (g • x).right h = g • x.right h := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  simp only [TraceFormulaMatrixModule.smul_mk, TraceFormulaMatrixModule.right_mk]
  congr 1
  apply FixedDetMatrices.ext'
  simp only [val_traceFormulaMatrixRight, FixedDetMatrices.smul_coe, Matrix.mul_assoc]

/-- Left multiplication commutes with inverse right multiplication on projective classes. -/
@[simp]
theorem TraceFormulaMatrixModule.rightPSL_smul {n : ℤ} (g h : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    (g • x).rightPSL h = g • x.rightPSL h := by
  induction g using QuotientGroup.induction_on with | H a => ?_
  induction h using QuotientGroup.induction_on with | H b => ?_
  simpa only [coe_smul, rightPSL_coe] using TraceFormulaMatrixModule.right_smul a b x

/-- Conjugation of projective determinant-`n` matrices by `PSL(2, ℤ)`. -/
public def TraceFormulaMatrixModule.conjPSL {n : ℤ} (x : TraceFormulaMatrixModule n)
    (g : PSL(2, ℤ)) :
    TraceFormulaMatrixModule n := g • x.rightPSL g

/-- A representative conjugates by `A ↦ g A g⁻¹`. -/
@[simp]
theorem TraceFormulaMatrixModule.conjPSL_coe {n : ℤ} (g : SL(2, ℤ))
    (x : TraceFormulaMatrixModule n) : x.conjPSL (g : PSL(2, ℤ)) = x.conj g := by
  rw [TraceFormulaMatrixModule.conjPSL, TraceFormulaMatrixModule.coe_smul,
    TraceFormulaMatrixModule.rightPSL_coe, TraceFormulaMatrixModule.conj]

/-- Conjugation fixes every class at the identity. -/
@[simp]
theorem TraceFormulaMatrixModule.conjPSL_one {n : ℤ} (x : TraceFormulaMatrixModule n) :
    x.conjPSL 1 = x := by
  simp [TraceFormulaMatrixModule.conjPSL]

/-- Conjugation by a product composes in left-action order. -/
@[simp]
theorem TraceFormulaMatrixModule.conjPSL_mul {n : ℤ} (g h : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    x.conjPSL (g * h) = (x.conjPSL h).conjPSL g := by
  simp only [TraceFormulaMatrixModule.conjPSL, rightPSL_mul, mul_smul,
    rightPSL_smul]

/-- Projective conjugation by `g` is cancelled by conjugation by its inverse. -/
@[simp]
theorem TraceFormulaMatrixModule.conjPSL_inv_conjPSL {n : ℤ} (g : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    (x.conjPSL g).conjPSL g⁻¹ = x := by
  rw [← TraceFormulaMatrixModule.conjPSL_mul]
  simp

/-- Projective conjugation by the inverse of `g` is cancelled by conjugation by `g`. -/
@[simp]
theorem TraceFormulaMatrixModule.conjPSL_conjPSL_inv {n : ℤ} (g : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    (x.conjPSL g⁻¹).conjPSL g = x := by
  rw [← TraceFormulaMatrixModule.conjPSL_mul]
  simp

/-- Conjugation fixes `ℳₙ` at the identity. -/
@[simp]
theorem TraceFormulaMatrixModule.conj_one {n : ℤ}
    (x : TraceFormulaMatrixModule n) : x.conj 1 = x := by
  simpa only [← QuotientGroup.mk_one, conjPSL_coe] using
    TraceFormulaMatrixModule.conjPSL_one x

/-- Conjugation by a product composes in the usual left-action order. -/
@[simp]
theorem TraceFormulaMatrixModule.conj_mul {n : ℤ} (g h : SL(2, ℤ))
    (x : TraceFormulaMatrixModule n) : x.conj (g * h) = (x.conj h).conj g := by
  simpa only [← QuotientGroup.mk_mul, conjPSL_coe] using
    TraceFormulaMatrixModule.conjPSL_mul g h x

/-- Conjugation by `g` is cancelled by conjugation by its inverse. -/
@[simp]
theorem TraceFormulaMatrixModule.conj_inv_conj {n : ℤ} (g : SL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    (x.conj g).conj g⁻¹ = x := by
  simpa only [← QuotientGroup.mk_inv, conjPSL_coe] using
    TraceFormulaMatrixModule.conjPSL_inv_conjPSL g x

/-- Conjugation by the inverse of `g` is cancelled by conjugation by `g`. -/
@[simp]
theorem TraceFormulaMatrixModule.conj_conj_inv {n : ℤ} (g : SL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    (x.conj g⁻¹).conj g = x := by
  simpa only [← QuotientGroup.mk_inv, conjPSL_coe] using
    TraceFormulaMatrixModule.conjPSL_conjPSL_inv g x

/-- Conjugation of `ℳₙ` by projective modular-group elements, packaged as permutations. -/
public def TraceFormulaMatrixModule.conjPSLHom (n : ℤ) :
    PSL(2, ℤ) →* Equiv.Perm (TraceFormulaMatrixModule n) where
  toFun g := {
    toFun := fun x ↦ x.conjPSL g
    invFun := fun x ↦ x.conjPSL g⁻¹
    left_inv := TraceFormulaMatrixModule.conjPSL_inv_conjPSL g
    right_inv := TraceFormulaMatrixModule.conjPSL_conjPSL_inv g
  }
  map_one' := Equiv.ext fun x ↦ TraceFormulaMatrixModule.conjPSL_one x
  map_mul' g h := Equiv.ext fun x ↦ TraceFormulaMatrixModule.conjPSL_mul g h x

/-- The packaged conjugation permutation acts by `conjPSL`. -/
@[simp]
theorem TraceFormulaMatrixModule.conjPSLHom_apply {n : ℤ} (g : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    TraceFormulaMatrixModule.conjPSLHom n g x = x.conjPSL g := by
  unfold TraceFormulaMatrixModule.conjPSLHom
  rfl

/-! ### The right and conjugation actions as `MulAction`s -/

open scoped RightActions

/-- Right multiplication makes `ℳₙ` a right `PSL(2, ℤ)`-set. With `open scoped RightActions`,
`x <• g`, that is `MulOpposite.op g • x`, is Popa--Zagier's product `M · g`: the class of `A * g`
for a representative `A` of `x`. It is inverse right multiplication by `g⁻¹`, that is
`x.rightPSL g⁻¹`. -/
instance TraceFormulaMatrixModule.instMulActionMulOppositePSL (n : ℤ) :
    MulAction PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) :=
  MulAction.compHom _ ((TraceFormulaMatrixModule.rightPSLHom n).comp
    (MulEquiv.inv' PSL(2, ℤ)).symm.toMonoidHom)

/-- Right multiplication by `g` is inverse right multiplication by `g⁻¹`. -/
theorem TraceFormulaMatrixModule.op_smul_eq_rightPSL_inv {n : ℤ} (g : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) : x <• g = x.rightPSL g⁻¹ := (rfl)

/-- Right multiplication by a projective class is computed on any representatives: the class of
`A` times the class of `g` is the class of `A * g`. -/
@[simp]
theorem TraceFormulaMatrixModule.op_smul_mk {n : ℤ} (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    TraceFormulaMatrixModule.mk A <• (g : PSL(2, ℤ)) =
      TraceFormulaMatrixModule.mk (traceFormulaMatrixRight g⁻¹ A) := by
  rw [op_smul_eq_rightPSL_inv, ← QuotientGroup.mk_inv, rightPSL_coe, right_mk]

/-- Right multiplication by the inverse of a projective class is computed on any representatives:
the class of `A` times the inverse of the class of `g` is the class of `A * g⁻¹`. This is the form
in which `simp` leaves `x <• g⁻¹`, via `MulOpposite.op_inv`. -/
@[simp]
theorem TraceFormulaMatrixModule.inv_op_smul_mk {n : ℤ} (g : SL(2, ℤ)) (A : TraceFormulaMatrix n) :
    (MulOpposite.op (g : PSL(2, ℤ)))⁻¹ • TraceFormulaMatrixModule.mk A =
      TraceFormulaMatrixModule.mk (traceFormulaMatrixRight g A) := by
  simpa using op_smul_mk g⁻¹ A

/-- The class of `A` lies in the right coset of the class of `B` exactly when `A = B g` for some
`g ∈ SL(2, ℤ)`; the sign ambiguity of the classes is absorbed into `g`. -/
@[simp low]
theorem TraceFormulaMatrixModule.mk_mem_orbit_op_mk_iff {n : ℤ} {A B : TraceFormulaMatrix n} :
    TraceFormulaMatrixModule.mk A ∈ MulAction.orbit PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule.mk B) ↔
      ∃ g : SL(2, ℤ), A.val = B.val * (g : Matrix (Fin 2) (Fin 2) ℤ) := by
  simp only [MulAction.mem_orbit_iff, MulOpposite.exists, QuotientGroup.exists_mk, op_smul_mk,
    eq_comm (b := mk A), mk_eq_iff]
  constructor
  · -- `A = ±B g`, and the sign is absorbed by replacing `g` with `-g`
    rintro ⟨g, rfl | rfl⟩
    · exact ⟨g, by simp⟩
    · exact ⟨-g, by simp⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, .inl <| FixedDetMatrices.ext' _ _ <| by simp [hg]⟩

/-- For `n ≠ 0`, only `±1` in `SL(2, ℤ)` fixes an element of `ℳₙ` under right multiplication. -/
theorem TraceFormulaMatrixModule.eq_one_or_eq_neg_one_of_op_smul_eq {n : ℤ} (hn : n ≠ 0)
    {g : SL(2, ℤ)}
    {x : TraceFormulaMatrixModule n} (h : x <• (g : PSL(2, ℤ)) = x) : g = 1 ∨ g = -1 := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  -- `A` is cancellable on the left, as its determinant `n` is nonzero
  have hA := (isRegular_of_isLeftRegular_det (A.property ▸ IsRegular.of_ne_zero hn).left).left
  rw [op_smul_mk, mk_eq_iff] at h
  rcases h with h | h <;> [left; right] <;>
    exact Subtype.ext <| hA <| by simpa using congrArg Subtype.val h

/-- For `n ≠ 0`, `PSL(2, ℤ)` acts freely on `ℳₙ` by right multiplication. -/
theorem TraceFormulaMatrixModule.isCancelSMul_mulOpposite {n : ℤ} (hn : n ≠ 0) :
    IsCancelSMul PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) := by
  simp only [isCancelSMul_iff_eq_one_of_smul_eq, MulOpposite.forall, QuotientGroup.forall_mk,
    MulOpposite.op_eq_one_iff, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  exact fun _ _ ↦ eq_one_or_eq_neg_one_of_op_smul_eq hn

/-- Left and right multiplication on `ℳₙ` commute. -/
instance TraceFormulaMatrixModule.instSMulCommClassPSL (n : ℤ) :
    SMulCommClass PSL(2, ℤ) PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) where
  smul_comm g _ x := (rightPSL_smul g _ x).symm

/-- Left multiplication by a determinant-one matrix commutes with right multiplication on `ℳₙ`. -/
instance TraceFormulaMatrixModule.instSMulCommClassSL (n : ℤ) :
    SMulCommClass SL(2, ℤ) PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) where
  smul_comm g := smul_comm (g : PSL(2, ℤ))

/-- Conjugation makes `ℳₙ` a `ConjAct PSL(2, ℤ)`-set: `ConjAct.toConjAct g` sends the class of
`A` to the class of `g * A * g⁻¹`, that is `x` to `g • x <• g⁻¹`. -/
instance TraceFormulaMatrixModule.instMulActionConjActPSL (n : ℤ) :
    MulAction (ConjAct PSL(2, ℤ)) (TraceFormulaMatrixModule n) :=
  MulAction.compHom _ ((TraceFormulaMatrixModule.conjPSLHom n).comp
    ConjAct.ofConjAct.toMonoidHom)

/-- The conjugation action of `ConjAct PSL(2, ℤ)` is `conjPSL`. -/
theorem TraceFormulaMatrixModule.toConjAct_smul_eq_conjPSL {n : ℤ} (g : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) : ConjAct.toConjAct g • x = x.conjPSL g :=
  TraceFormulaMatrixModule.conjPSLHom_apply g x

/-- Conjugation by `g` is left multiplication by `g` and right multiplication by `g⁻¹`. -/
@[simp]
theorem TraceFormulaMatrixModule.toConjAct_smul {n : ℤ} (g : PSL(2, ℤ))
    (x : TraceFormulaMatrixModule n) :
    ConjAct.toConjAct g • x = g • x <• g⁻¹ := by
  rw [op_smul_eq_rightPSL_inv, inv_inv]
  exact toConjAct_smul_eq_conjPSL g x

/-! ### Elements given by weights -/

namespace TraceFormulaMatrixModule

open MonoidAlgebra MulAction

variable {k : Type*} [Semiring k] {n : ℤ}

/-- The element of `k[ℳₙ]` in which the class of `A` has coefficient `w A + w (-A)`, for a weight
`w` on integral matrices that vanishes on every determinant-`n` matrix with an entry larger than
`B` in absolute value. Its coefficients are given by `coeff_ofWeight_mk`. -/
noncomputable def ofWeight (n : ℤ) (w : Matrix (Fin 2) (Fin 2) ℤ → k) (B : ℤ)
    (hw : ∀ A : TraceFormulaMatrix n, w A.val ≠ 0 → ∀ i j, |A.val i j| ≤ B) :
    k[TraceFormulaMatrixModule n] :=
  .ofCoeff <| .ofSupportFinite
    (Quotient.lift (fun A : TraceFormulaMatrix n ↦ w A.val + w (-A.val))
      fun _ _ ↦ by rintro (rfl | rfl) <;> simp [add_comm]) <| by
    -- a class in the support has a representative of nonzero weight
    refine ((FixedDetMatrices.finite_setOf_abs_le n B).image mk).subset fun x hx ↦ ?_
    induction x using TraceFormulaMatrixModule.induction with | h A => ?_
    obtain h | h : w A.val ≠ 0 ∨ w (-A.val) ≠ 0 := by
      by_contra! h
      simp [h] at hx
    exacts [⟨A, hw A h, rfl⟩, ⟨-A, hw (-A) h, mk_neg A⟩]

/-- The coefficient of the class of `A` in `ofWeight n w B hw` is `w A + w (-A)`. -/
@[simp]
theorem coeff_ofWeight_mk (w : Matrix (Fin 2) (Fin 2) ℤ → k) (B : ℤ)
    (hw : ∀ A : TraceFormulaMatrix n, w A.val ≠ 0 → ∀ i j, |A.val i j| ≤ B)
    (A : TraceFormulaMatrix n) :
    (ofWeight n w B hw).coeff (mk A) = w A.val + w (-A.val) := by
  simp [ofWeight, Finsupp.ofSupportFinite_coe]

/-- An element given by a weight is the sum of the weighted projective classes over any finite
set containing every determinant-`n` matrix of nonzero weight. The weights of the two
representatives of a projective class add, with no factor of two. -/
theorem ofWeight_eq_sum (hn : n ≠ 0)
    (w : Matrix (Fin 2) (Fin 2) ℤ → k) (B : ℤ)
    (hw : ∀ A : TraceFormulaMatrix n, w A.val ≠ 0 → ∀ i j, |A.val i j| ≤ B)
    (s : Finset (TraceFormulaMatrix n)) (hs : ∀ A, w A.val ≠ 0 → A ∈ s) :
    ofWeight n w B hw = ∑ A ∈ s, single (mk A) (w A.val) := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext y
  induction y using TraceFormulaMatrixModule.induction with | h C => ?_
  have hC : C ≠ -C := fun h ↦ hn <| by
    have h₀ : C.val = 0 := by
      have h₁ : C.val = -C.val := congrArg Subtype.val h
      rw [eq_neg_iff_add_eq_zero, ← two_smul ℤ] at h₁
      exact (smul_eq_zero.mp h₁).resolve_left two_ne_zero
    rw [← C.property, h₀]
    simp
  rw [coeff_ofWeight_mk, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_add C (-C) hC]
  · simp
  · intro A _ hA
    have : ¬(A = C ∨ A = -C) := by tauto
    simpa [Finsupp.single_apply, mk_eq_iff] using fun h ↦ (this h).elim
  · intro hCs
    by_contra h
    exact hCs (hs C (by simpa using h))
  · intro hCs
    by_contra h
    exact hCs (hs (-C) (by simpa using h))

/-- **The right coset sums of an element given by a weight**: for `n ≠ 0`, the sum of the
coefficients of `ofWeight n w B hw` over the right coset `x Γ` is the sum of `w` over the
determinant-`n` matrices whose class lies in `x Γ`. Each class `±A` contributes `w A + w (-A)`, so
both representatives of a class are counted. -/
theorem mapDomain_orbitRel_mk_coeff_ofWeight (hn : n ≠ 0)
    (w : Matrix (Fin 2) (Fin 2) ℤ → k) (B : ℤ)
    (hw : ∀ A : TraceFormulaMatrix n, w A.val ≠ 0 → ∀ i j, |A.val i j| ≤ B)
    (x : TraceFormulaMatrixModule n) :
    (ofWeight n w B hw).coeff.mapDomain
        (Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n))) ⟦x⟧ =
      ∑ᶠ A ∈ mk ⁻¹' orbit PSL(2, ℤ)ᵐᵒᵖ x, w A.val := by
  classical
  set F := (FixedDetMatrices.finite_setOf_abs_le (m := Fin 2) n B).toFinset
  have hF (A : TraceFormulaMatrix n) (h : w A.val ≠ 0) : A ∈ F := by
    simpa [F] using hw A h
  have hcoeff : (ofWeight n w B hw).coeff = ∑ A ∈ F, Finsupp.single (mk A) (w A.val) := by
    rw [ofWeight_eq_sum hn w B hw F hF, MonoidAlgebra.coeff_sum]
    rfl
  have hq (y : TraceFormulaMatrixModule n) :
      (Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n)) y = ⟦x⟧) ↔
        y ∈ orbit PSL(2, ℤ)ᵐᵒᵖ x :=
    Quotient.eq.trans orbitRel_apply
  rw [hcoeff, Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single, Finsupp.finsetSum_apply, Finsupp.single_apply, hq]
  rw [← Finset.sum_filter]
  refine (finsum_mem_eq_sum_of_subset _ (fun A hA ↦ ?_) fun A hA ↦ ?_).symm
  · exact Finset.mem_filter.mpr ⟨hF A hA.2, hA.1⟩
  · exact (Finset.mem_filter.mp hA).2

/-! ### Linear extension of sign-invariant functions -/

variable {M : Type*} [AddCommMonoid M] [Module k M]

/-- The linear extension `∑ c_M M ↦ ∑ c_M f M` to `k[ℳₙ]` of a function `f` of determinant-`n`
matrices that takes the same value on `A` and `-A`. -/
noncomputable def linearLift (f : TraceFormulaMatrix n → M) (hf : ∀ A, f (-A) = f A) :
    k[TraceFormulaMatrixModule n] →ₗ[k] M :=
  Finsupp.linearCombination k
      (Quotient.lift f fun A B h ↦ by rcases h with rfl | rfl <;> simp only [hf]) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- A basis element `c • [A]` is sent to `c • f A`. -/
@[simp]
theorem linearLift_single (f : TraceFormulaMatrix n → M) (hf : ∀ A, f (-A) = f A)
    (A : TraceFormulaMatrix n) (c : k) : linearLift f hf (single (mk A) c) = c • f A := by
  simp [linearLift, mk]

end TraceFormulaMatrixModule

end TauCeti
