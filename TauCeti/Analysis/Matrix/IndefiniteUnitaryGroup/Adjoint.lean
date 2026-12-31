/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.AdjointGroup
public import TauCeti.Algebra.Lie.IndefiniteUnitary
public import TauCeti.Algebra.Lie.SpecialLinear.Automorphism
public import TauCeti.LinearAlgebra.Complex.RealForm
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Neat
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.Exponential.Diagonal
import TauCeti.Analysis.Matrix.Exponential.Unitary.GroupOf
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

/-!
# The adjoint representation of `PU(p, q)` on `𝔰𝔲(p, q)` and its complexification

The projective complex indefinite unitary group `PU(p, q)` acts by conjugation on the real Lie
algebra `𝔰𝔲(p, q)`. The trace-zero complex matrices `𝔰𝔩` form a complement to the scalar matrices
and are the complexification of `𝔰𝔲(p, q)`; conjugation on `𝔰𝔩` is the complex-linear extension
of the real adjoint action. The characteristic polynomial of conjugation on all matrices is that on
`𝔰𝔩` multiplied by `X - 1`, and the two actions define the same neat subgroups.

By the polar decomposition, every element of `U(p, q)` is a product of two exponentials of
`𝔲(p, q)`. Removing scalar multiples of the identity changes neither conjugation nor the class in
`PU(p, q)`, and conjugation by `exp X` is `exp (ad X)`. Hence the adjoint action is an isomorphism
`PU(p, q) ≅ Int(𝔰𝔲(p, q))`.

## Main definitions

* `TauCeti.specialIndefiniteUnitaryIncl`: the inclusion of `𝔰𝔲(p, q)` into `𝔰𝔩`.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.specialAdjoint`: the adjoint action of
  `PU(p, q)` on `𝔰𝔲(p, q)`.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.specialAdjointEquiv`: the isomorphism of
  `PU(p, q)` with the adjoint group of `𝔰𝔲(p, q)`.

## Main results

* `TauCeti.isBaseChange_specialIndefiniteUnitaryIncl`: `𝔰𝔩 = 𝔰𝔲(p, q) ⊗_ℝ ℂ`.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.eq_restrictSl_innerAut_of_forall`: conjugation on
  `𝔰𝔩` is the unique complex-linear extension of the adjoint action on `𝔰𝔲(p, q)`.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.range_specialAdjoint`: the image of the adjoint
  action is the adjoint group.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, Chapter VI.
-/

public section

noncomputable section

open Matrix LieAlgebra.Orthogonal LieAlgebra.SpecialLinear Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

local notation "𝐉" => indefiniteDiagonal p q ℂ

/-! ### The complexification of `𝔰𝔲(p, q)` -/

private theorem trace_J_conjTranspose_J (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    (𝐉 * Xᴴ * 𝐉).trace = star X.trace := by
  rw [trace_mul_cycle, indefiniteDiagonal_mul_indefiniteDiagonal, Matrix.one_mul,
    trace_conjTranspose]

private theorem mem_u_iff_of {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    X ∈ indefiniteUnitaryLieAlgebra p q ↔ X ∈ unitaryLieAlgebraOf 𝐉 := by
  rw [indefiniteUnitaryLieAlgebra_def]

private theorem unitaryLiePart_mem_special {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} (hX : X.trace = 0) :
    (unitaryLiePart (J := 𝐉) isHermitian_indefiniteDiagonal.eq
      indefiniteDiagonal_mul_indefiniteDiagonal X : Matrix (p ⊕ q) (p ⊕ q) ℂ) ∈
        specialIndefiniteUnitaryLieAlgebra p q := by
  refine mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr ⟨mem_u_iff_of.mpr
      (unitaryLiePart _ _ X).property, ?_⟩
  rw [coe_unitaryLiePart, trace_smul, trace_sub, trace_J_conjTranspose_J, hX, star_zero,
    sub_zero, smul_zero]

private theorem mem_u_of_mem_su (X : specialIndefiniteUnitaryLieAlgebra p q) :
    (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) ∈ indefiniteUnitaryLieAlgebra p q :=
  specialIndefiniteUnitaryLieAlgebra_le X.property

private theorem add_I_smul_inj {A B A' B' : Matrix (p ⊕ q) (p ⊕ q) ℂ}
    (hA : A ∈ indefiniteUnitaryLieAlgebra p q) (hB : B ∈ indefiniteUnitaryLieAlgebra p q)
    (hA' : A' ∈ indefiniteUnitaryLieAlgebra p q) (hB' : B' ∈ indefiniteUnitaryLieAlgebra p q)
    (h : A + Complex.I • B = A' + Complex.I • B') : A = A' ∧ B = B' := by
  have hJ : (𝐉)ᴴ = 𝐉 := isHermitian_indefiniteDiagonal.eq
  have hJJ : 𝐉 * 𝐉 = 1 := indefiniteDiagonal_mul_indefiniteDiagonal
  have first : ∀ {A B A' B' : Matrix (p ⊕ q) (p ⊕ q) ℂ},
      A ∈ indefiniteUnitaryLieAlgebra p q → B ∈ indefiniteUnitaryLieAlgebra p q →
      A' ∈ indefiniteUnitaryLieAlgebra p q → B' ∈ indefiniteUnitaryLieAlgebra p q →
      A + Complex.I • B = A' + Complex.I • B' → A = A' := by
    intro A B A' B' hA hB hA' hB' h
    calc A = (unitaryLiePart hJ hJJ (A + Complex.I • B) : Matrix (p ⊕ q) (p ⊕ q) ℂ) :=
          (coe_unitaryLiePart_add_I_smul_of_mem hJ hJJ (mem_u_iff_of.mp hA)
            (mem_u_iff_of.mp hB)).symm
      _ = (unitaryLiePart hJ hJJ (A' + Complex.I • B') : Matrix (p ⊕ q) (p ⊕ q) ℂ) := by rw [h]
      _ = A' := coe_unitaryLiePart_add_I_smul_of_mem hJ hJJ (mem_u_iff_of.mp hA')
            (mem_u_iff_of.mp hB')
  refine ⟨first hA hB hA' hB' h, ?_⟩
  apply first hB (neg_mem hA) hB' (neg_mem hA')
  have h' := congrArg (fun Z : Matrix (p ⊕ q) (p ⊕ q) ℂ ↦ (-Complex.I) • Z) h
  simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h'
  calc B + Complex.I • -A = -Complex.I • A + B := by module
    _ = -Complex.I • A' + B' := h'
    _ = B' + Complex.I • -A' := by module

/-- Every trace-zero complex matrix is uniquely `A + i B` with `A, B ∈ 𝔰𝔲(p, q)`. -/
theorem existsUnique_add_I_smul_specialIndefiniteUnitaryLieAlgebra
    {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} (hX : X.trace = 0) :
    ∃! AB : specialIndefiniteUnitaryLieAlgebra p q × specialIndefiniteUnitaryLieAlgebra p q,
      X = (AB.1 : Matrix (p ⊕ q) (p ⊕ q) ℂ) + Complex.I • (AB.2 : Matrix (p ⊕ q) (p ⊕ q) ℂ) := by
  have hJ : (𝐉)ᴴ = 𝐉 := isHermitian_indefiniteDiagonal.eq
  have hJJ : 𝐉 * 𝐉 = 1 := indefiniteDiagonal_mul_indefiniteDiagonal
  have hXI : ((-Complex.I) • X).trace = 0 := by rw [trace_smul, hX, smul_zero]
  refine ⟨(⟨_, unitaryLiePart_mem_special hX⟩, ⟨_, unitaryLiePart_mem_special hXI⟩),
    eq_unitaryLiePart_add_I_smul hJ hJJ X, ?_⟩
  rintro ⟨A, B⟩ hAB
  have := add_I_smul_inj (mem_u_of_mem_su A) (mem_u_of_mem_su B)
    (mem_u_of_mem_su ⟨_, unitaryLiePart_mem_special (p := p) (q := q) hX⟩)
    (mem_u_of_mem_su ⟨_, unitaryLiePart_mem_special (p := p) (q := q) hXI⟩)
    (hAB.symm.trans (eq_unitaryLiePart_add_I_smul hJ hJJ X))
  exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)

variable (p q) in
/-- The inclusion of the real Lie algebra `𝔰𝔲(p, q)` into the complex Lie algebra of trace-zero
matrices. -/
def specialIndefiniteUnitaryIncl :
    specialIndefiniteUnitaryLieAlgebra p q →ₗ[ℝ] sl (p ⊕ q) ℂ where
  toFun X := ⟨X, mem_sl_iff.mpr (mem_specialIndefiniteUnitaryLieAlgebra_iff.mp X.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion of `𝔰𝔲(p, q)` into `𝔰𝔩` does not change the underlying matrix. -/
@[simp]
theorem coe_specialIndefiniteUnitaryIncl (X : specialIndefiniteUnitaryLieAlgebra p q) :
    (specialIndefiniteUnitaryIncl p q X : Matrix (p ⊕ q) (p ⊕ q) ℂ) = X :=
  (rfl)

/-- The inclusion of `𝔰𝔲(p, q)` into `𝔰𝔩` preserves Lie brackets. -/
@[simp]
theorem specialIndefiniteUnitaryIncl_lie (X Y : specialIndefiniteUnitaryLieAlgebra p q) :
    specialIndefiniteUnitaryIncl p q ⁅X, Y⁆ =
      ⁅specialIndefiniteUnitaryIncl p q X, specialIndefiniteUnitaryIncl p q Y⁆ := by
  apply Subtype.ext
  simp only [coe_specialIndefiniteUnitaryIncl, LieSubalgebra.coe_bracket]

/-- The range of the inclusion of `𝔰𝔲(p, q)` into `𝔰𝔩` consists of the trace-zero matrices that
lie in `𝔲(p, q)`. -/
theorem mem_range_specialIndefiniteUnitaryIncl {X : sl (p ⊕ q) ℂ} :
    (∃ Y : specialIndefiniteUnitaryLieAlgebra p q, specialIndefiniteUnitaryIncl p q Y = X) ↔
      (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) ∈ indefiniteUnitaryLieAlgebra p q := by
  constructor
  · rintro ⟨Y, rfl⟩
    exact (mem_u_of_mem_su Y)
  · intro h
    exact ⟨⟨X, mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr ⟨h, mem_sl_iff.mp X.property⟩⟩, rfl⟩

/-- **`𝔰𝔩` is the complexification of `𝔰𝔲(p, q)`.** -/
theorem isBaseChange_specialIndefiniteUnitaryIncl :
    IsBaseChange ℂ (specialIndefiniteUnitaryIncl p q) := by
  refine (LinearMap.isBaseChange_complex_iff _).2 fun X ↦ ?_
  obtain ⟨AB, hAB, hu⟩ :=
    existsUnique_add_I_smul_specialIndefiniteUnitaryLieAlgebra (p := p) (q := q)
      (mem_sl_iff.mp X.property)
  refine ⟨AB, Subtype.ext hAB.symm, fun Y hY ↦ hu Y ?_⟩
  exact (congrArg Subtype.val hY).symm

/-- **The centralizer of `𝔰𝔲(p, q)` in the complex matrices consists of the scalars.** -/
theorem mem_range_scalar_of_forall_mem_specialIndefiniteUnitaryLieAlgebra_commute
    {M : Matrix (p ⊕ q) (p ⊕ q) ℂ}
    (h : ∀ X ∈ specialIndefiniteUnitaryLieAlgebra p q, Commute X M) :
    M ∈ Set.range (Matrix.scalar (p ⊕ q)) := by
  refine mem_range_scalar_of_commute_single fun i j hij ↦ ?_
  have ht : (Matrix.single i j (1 : ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ).trace = 0 :=
    trace_single_eq_of_ne _ _ _ hij
  obtain ⟨⟨A, B⟩, hAB, -⟩ :=
    existsUnique_add_I_smul_specialIndefiniteUnitaryLieAlgebra (p := p) (q := q) ht
  dsimp only at hAB ⊢
  rw [hAB]
  exact (h _ A.property).add_left ((h _ B.property).smul_left _)

namespace Matrix

/-! ### Invariance under conjugation -/

/-- Conjugation by `U(p, q)` preserves `𝔲(p, q)`. -/
theorem indefiniteUnitaryGroup.innerAut_mem_indefiniteUnitaryLieAlgebra
    (g : indefiniteUnitaryGroup p q ℂ) {X : Matrix (p ⊕ q) (p ⊕ q) ℂ}
    (hX : X ∈ indefiniteUnitaryLieAlgebra p q) :
    GeneralLinearGroup.innerAut (g : GL (p ⊕ q) ℂ) X ∈ indefiniteUnitaryLieAlgebra p q :=
  mem_u_iff_of.mpr (Matrix.unitaryGroupOf.innerAut_mem_unitaryLieAlgebraOf g (mem_u_iff_of.mp hX))

namespace ProjectiveIndefiniteUnitaryGroup

variable (γ : ProjectiveIndefiniteUnitaryGroup p q ℂ)

private theorem innerAut_inv_apply {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    innerAut γ⁻¹ (innerAut γ X) = X := by
  rw [map_inv, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

private theorem innerAut_mem_u {X : Matrix (p ⊕ q) (p ⊕ q) ℂ}
    (hX : X ∈ indefiniteUnitaryLieAlgebra p q) :
    innerAut γ X ∈ indefiniteUnitaryLieAlgebra p q := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
    rw [innerAut_mk]
    exact indefiniteUnitaryGroup.innerAut_mem_indefiniteUnitaryLieAlgebra g hX

private theorem innerAut_trace {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    (innerAut γ X).trace = X.trace := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
    rw [innerAut_mk]
    exact GeneralLinearGroup.trace_innerAut _ _

/-- `𝔲(p, q)` is invariant under conjugation by `PU(p, q)`. -/
theorem innerAut_mem_indefiniteUnitaryLieAlgebra_iff {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    innerAut γ X ∈ indefiniteUnitaryLieAlgebra p q ↔ X ∈ indefiniteUnitaryLieAlgebra p q := by
  refine ⟨fun h ↦ ?_, innerAut_mem_u γ⟩
  simpa only [innerAut_inv_apply] using innerAut_mem_u γ⁻¹ h

/-- `𝔰𝔲(p, q)` is invariant under conjugation by `PU(p, q)`. -/
theorem innerAut_mem_specialIndefiniteUnitaryLieAlgebra_iff {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    innerAut γ X ∈ specialIndefiniteUnitaryLieAlgebra p q ↔
      X ∈ specialIndefiniteUnitaryLieAlgebra p q := by
  simp only [mem_specialIndefiniteUnitaryLieAlgebra_iff,
    innerAut_mem_indefiniteUnitaryLieAlgebra_iff, innerAut_trace]

private theorem innerAut_real_smul {r : ℝ} {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    innerAut γ (r • X) = r • innerAut γ X := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

variable (p q) in
/-- The **adjoint representation of `PU(p, q)` on `𝔰𝔲(p, q)`**: the class of `g ∈ U(p, q)` acts
by the Lie automorphism `X ↦ g X g⁻¹`. -/
def specialAdjoint :
    ProjectiveIndefiniteUnitaryGroup p q ℂ →*
      (specialIndefiniteUnitaryLieAlgebra p q ≃ₗ⁅ℝ⁆ specialIndefiniteUnitaryLieAlgebra p q) where
  toFun γ :=
    { toFun := fun X ↦ ⟨innerAut γ X,
        (innerAut_mem_specialIndefiniteUnitaryLieAlgebra_iff γ).mpr X.property⟩
      invFun := fun X ↦ ⟨innerAut γ⁻¹ X,
        (innerAut_mem_specialIndefiniteUnitaryLieAlgebra_iff γ⁻¹).mpr X.property⟩
      left_inv := fun X ↦ Subtype.ext (innerAut_inv_apply (X := X) γ)
      right_inv := fun X ↦ Subtype.ext (by
        simpa only [inv_inv] using innerAut_inv_apply (X := (X : Matrix (p ⊕ q) (p ⊕ q) ℂ)) γ⁻¹)
      map_add' := fun X Y ↦ Subtype.ext (map_add (innerAut γ) (X : Matrix _ _ ℂ) Y)
      map_smul' := fun r X ↦ Subtype.ext (innerAut_real_smul (r := r) (X := X) γ)
      map_lie' := fun {X Y} ↦ Subtype.ext (by
        simp only [LieSubalgebra.coe_bracket, Ring.lie_def, map_sub, map_mul]) }
  map_one' := by
    ext X
    simp
  map_mul' γ δ := by
    ext X
    simp [LieEquiv.mul_eq_trans]

/-- The adjoint action on `𝔰𝔲(p, q)` is conjugation on the underlying matrices. -/
@[simp]
theorem coe_specialAdjoint_apply (X : specialIndefiniteUnitaryLieAlgebra p q) :
    (specialAdjoint p q γ X : Matrix (p ⊕ q) (p ⊕ q) ℂ) = innerAut γ X :=
  (rfl)

/-- Conjugation on `𝔰𝔩` restricts to the adjoint action on `𝔰𝔲(p, q)`. -/
@[simp]
theorem restrictSl_innerAut_specialIndefiniteUnitaryIncl
    (X : specialIndefiniteUnitaryLieAlgebra p q) :
    AlgEquiv.restrictSl (innerAut γ) (specialIndefiniteUnitaryIncl p q X) =
      specialIndefiniteUnitaryIncl p q (specialAdjoint p q γ X) := by
  apply Subtype.ext
  rw [AlgEquiv.coe_restrictSl_apply, coe_specialIndefiniteUnitaryIncl,
    coe_specialIndefiniteUnitaryIncl, coe_specialAdjoint_apply]

/-- **Conjugation on `𝔰𝔩` is the complexification of the adjoint action on `𝔰𝔲(p, q)`**: it is the
unique complex-linear extension of that action. -/
theorem eq_restrictSl_innerAut_of_forall
    (φ : sl (p ⊕ q) ℂ →ₗ[ℂ] sl (p ⊕ q) ℂ)
    (h : ∀ X : specialIndefiniteUnitaryLieAlgebra p q,
      φ (specialIndefiniteUnitaryIncl p q X) =
        specialIndefiniteUnitaryIncl p q (specialAdjoint p q γ X)) :
    φ = (AlgEquiv.restrictSl (innerAut γ)).toLinearEquiv.toLinearMap := by
  refine isBaseChange_specialIndefiniteUnitaryIncl.algHom_ext _ _ fun X ↦ ?_
  exact (h X).trans (restrictSl_innerAut_specialIndefiniteUnitaryIncl γ X).symm

/-- **The adjoint representation of `PU(p, q)` on `𝔰𝔲(p, q)` is faithful.** -/
theorem specialAdjoint_injective : Function.Injective (specialAdjoint p q) := by
  rw [injective_iff_map_eq_one]
  intro γ hγ
  induction γ using QuotientGroup.induction_on with
  | H g =>
    let G : Matrix (p ⊕ q) (p ⊕ q) ℂ := ((g : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ)
    have hcomm : ∀ X ∈ specialIndefiniteUnitaryLieAlgebra p q, Commute X G := by
      intro X hX
      have hfix := congrArg
        (fun e : specialIndefiniteUnitaryLieAlgebra p q ≃ₗ⁅ℝ⁆
          specialIndefiniteUnitaryLieAlgebra p q ↦
            (e ⟨X, hX⟩ : Matrix (p ⊕ q) (p ⊕ q) ℂ)) hγ
      simp only [coe_specialAdjoint_apply, innerAut_mk, GeneralLinearGroup.innerAut_apply] at hfix
      have hfix' : G * X * (((g : GL (p ⊕ q) ℂ)⁻¹ : GL (p ⊕ q) ℂ) :
          Matrix (p ⊕ q) (p ⊕ q) ℂ) = X := hfix
      have := congrArg (fun Z ↦ Z * G) hfix'
      simp only [Matrix.mul_assoc, G, Units.inv_mul, Matrix.mul_one] at this
      exact this.symm
    obtain ⟨c, hc⟩ :=
      mem_range_scalar_of_forall_mem_specialIndefiniteUnitaryLieAlgebra_commute hcomm
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    intro k
    apply Subtype.ext
    apply Units.ext
    rw [show ((k * g : indefiniteUnitaryGroup p q ℂ) : GL (p ⊕ q) ℂ).val =
          (k : GL (p ⊕ q) ℂ).val * Matrix.scalar (p ⊕ q) c by
            rw [hc]; rfl,
      show ((g * k : indefiniteUnitaryGroup p q ℂ) : GL (p ⊕ q) ℂ).val =
          Matrix.scalar (p ⊕ q) c * (k : GL (p ⊕ q) ℂ).val by
            rw [hc]; rfl]
    exact (Matrix.scalar_commute (r := c) (fun _ ↦ Commute.all _ _) _).symm.eq

/-! ### Spectra and neatness -/

/-- A real number is an eigenvalue of the adjoint action on `𝔰𝔲(p, q)` exactly when it is an
eigenvalue of conjugation on its complexification `𝔰𝔩`. -/
theorem hasEigenvalue_specialAdjoint_iff (μ : ℝ) :
    Module.End.HasEigenvalue (specialAdjoint p q γ).toLinearEquiv.toLinearMap μ ↔
      Module.End.HasEigenvalue
        (AlgEquiv.restrictSl (innerAut γ)).toLinearEquiv.toLinearMap (μ : ℂ) := by
  constructor
  · intro h
    obtain ⟨X, hX⟩ := h.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := specialIndefiniteUnitaryIncl p q X) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      have hX' := Module.End.mem_eigenspace_iff.mp hX.1
      apply Subtype.ext
      have he := congrArg (fun W : specialIndefiniteUnitaryLieAlgebra p q ↦
        specialIndefiniteUnitaryIncl p q W) hX'
      have hl : (AlgEquiv.restrictSl (innerAut γ)).toLinearEquiv.toLinearMap
          (specialIndefiniteUnitaryIncl p q X) =
          specialIndefiniteUnitaryIncl p q (specialAdjoint p q γ X) :=
        restrictSl_innerAut_specialIndefiniteUnitaryIncl γ X
      rw [hl, Complex.coe_smul, ← map_smul]
      exact congrArg Subtype.val he
    · intro hz
      apply hX.2
      apply Subtype.ext
      exact congrArg (fun Z : sl (p ⊕ q) ℂ ↦ (Z : Matrix (p ⊕ q) (p ⊕ q) ℂ)) hz
  · intro h
    obtain ⟨Z, hZ⟩ := h.exists_hasEigenvector
    obtain ⟨⟨A, B⟩, hAB, -⟩ :=
      existsUnique_add_I_smul_specialIndefiniteUnitaryLieAlgebra (p := p) (q := q)
        (mem_sl_iff.mp Z.property)
    dsimp only at hAB
    have heig : innerAut γ (Z : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
        (μ : ℂ) • (Z : Matrix (p ⊕ q) (p ⊕ q) ℂ) := by
      have := congrArg (fun W : sl (p ⊕ q) ℂ ↦ (W : Matrix (p ⊕ q) (p ⊕ q) ℂ))
        (Module.End.mem_eigenspace_iff.mp hZ.1)
      exact (AlgEquiv.coe_restrictSl_apply (innerAut γ) Z).symm.trans this
    have hsplit : innerAut γ A + Complex.I • innerAut γ B =
        μ • (A : Matrix (p ⊕ q) (p ⊕ q) ℂ) +
          Complex.I • (μ • (B : Matrix (p ⊕ q) (p ⊕ q) ℂ)) := by
      rw [← map_smul (innerAut γ) Complex.I, ← map_add, ← hAB, heig, hAB, smul_add,
        Complex.coe_smul, Complex.coe_smul, smul_comm (μ : ℝ) Complex.I]
    obtain ⟨hA, hB⟩ := add_I_smul_inj
      (innerAut_mem_u γ (mem_u_of_mem_su A)) (innerAut_mem_u γ (mem_u_of_mem_su B))
      ((indefiniteUnitaryLieAlgebra p q).smul_mem μ (mem_u_of_mem_su A))
      ((indefiniteUnitaryLieAlgebra p q).smul_mem μ (mem_u_of_mem_su B)) hsplit
    have key : ∀ C : specialIndefiniteUnitaryLieAlgebra p q,
        innerAut γ C = μ • (C : Matrix (p ⊕ q) (p ⊕ q) ℂ) → C ≠ 0 →
        Module.End.HasEigenvalue (specialAdjoint p q γ).toLinearEquiv.toLinearMap μ := by
      intro C hC hC0
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := C) ⟨?_, hC0⟩
      rw [Module.End.mem_eigenspace_iff]
      exact Subtype.ext hC
    by_cases hA0 : A = 0
    · by_cases hB0 : B = 0
      · exfalso
        apply hZ.2
        apply Subtype.ext
        simpa [hA0, hB0] using hAB
      · exact key B hB hB0
    · exact key A hA hA0

/-- **Neatness is detected on `𝔰𝔩`**, the complexification of `𝔰𝔲(p, q)`: a subgroup of
`PU(p, q)` is neat exactly when, for each of its elements, the eigenvalues of conjugation on the
trace-zero matrices generate a torsion-free group. -/
theorem isNeat_iff_restrictSl {Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup p q ℂ)} :
    IsNeat Γ ↔ ∀ γ ∈ Γ, IsMulTorsionFree (Subgroup.closure
      {z : ℂˣ | Module.End.HasEigenvalue
        (AlgEquiv.restrictSl (innerAut γ)).toLinearEquiv.toLinearMap (z : ℂ)}) := by
  rw [isNeat_iff_isMulTorsionFree_closure]
  refine forall₂_congr fun γ _ ↦ ?_
  have h := AlgEquiv.eigenvalueSubgroup_restrictSl (innerAut γ)
  rw [LinearMap.GeneralLinearGroup.eigenvalueSubgroup_def,
    LinearMap.GeneralLinearGroup.eigenvalueSubgroup_def] at h
  have h' : Subgroup.closure {z : ℂˣ | Module.End.HasEigenvalue
        (AlgEquiv.restrictSl (innerAut γ)).toLinearEquiv.toLinearMap (z : ℂ)} =
      Subgroup.closure {z : ℂˣ | Module.End.HasEigenvalue (innerAut γ).toLinearMap (z : ℂ)} := h
  rw [h']

end ProjectiveIndefiniteUnitaryGroup

end Matrix

end TauCeti


/-! ### The adjoint group -/

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

local notation "𝐉" => indefiniteDiagonal p q ℂ

private theorem inv_eq_exp_neg {g : GL (p ⊕ q) ℂ} {X : Matrix (p ⊕ q) (p ⊕ q) ℂ}
    (hg : (g : Matrix (p ⊕ q) (p ⊕ q) ℂ) = NormedSpace.exp X) :
    ((g⁻¹ : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) = NormedSpace.exp (-X) := by
  have h : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  calc ((g⁻¹ : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ)
      = ((g⁻¹ : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) *
          ((g : Matrix (p ⊕ q) (p ⊕ q) ℂ) * NormedSpace.exp (-X)) := by
        rw [hg, h, Matrix.mul_one]
    _ = NormedSpace.exp (-X) := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- **Conjugation by an exponential is the exponential of the adjoint derivation.** -/
theorem specialAdjoint_eq_normedExp_ad (g : indefiniteUnitaryGroup p q ℂ)
    (X : specialIndefiniteUnitaryLieAlgebra p q)
    (hg : ((g : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      NormedSpace.exp (X : Matrix (p ⊕ q) (p ⊕ q) ℂ)) :
    specialAdjoint p q (g : ProjectiveIndefiniteUnitaryGroup p q ℂ) =
      (LieDerivation.ad ℝ (specialIndefiniteUnitaryLieAlgebra p q) X).normedExp := by
  refine LieEquiv.ext fun Y ↦ Subtype.ext ?_
  let f : specialIndefiniteUnitaryLieAlgebra p q →ₗ[ℝ] Matrix (p ⊕ q) (p ⊕ q) ℂ :=
    (specialIndefiniteUnitaryLieAlgebra p q).toSubmodule.subtype
  have h := (LieDerivation.ad ℝ (specialIndefiniteUnitaryLieAlgebra p q) X
    ).linearMap_normedExp_apply_eq_exp f
      (A := TauCeti.Lie.continuousCommutator ℝ (X : Matrix (p ⊕ q) (p ⊕ q) ℂ))
      (fun Z ↦ by
        rw [TauCeti.Lie.continuousCommutator_apply]
        simp only [f, LieDerivation.ad_apply_apply]
        -- The inclusion of a Lie subalgebra sends brackets to brackets of the underlying matrices.
        exact (LieSubalgebra.coe_bracket (x := X) (y := Z)).symm) Y
  rw [TauCeti.Lie.exp_continuousCommutator_apply] at h
  have hf (Z : specialIndefiniteUnitaryLieAlgebra p q) :
      f Z = (Z : Matrix (p ⊕ q) (p ⊕ q) ℂ) := rfl
  rw [coe_specialAdjoint_apply,
    ← hf ((LieDerivation.ad ℝ (specialIndefiniteUnitaryLieAlgebra p q) X).normedExp Y), h,
    innerAut_mk, GeneralLinearGroup.innerAut_apply,
    inv_eq_exp_neg hg, hg, hf]

private theorem exists_special_add_smul_one [Nonempty (p ⊕ q)]
    {L : Matrix (p ⊕ q) (p ⊕ q) ℂ} (hL : L ∈ indefiniteUnitaryLieAlgebra p q) :
    ∃ (X : specialIndefiniteUnitaryLieAlgebra p q) (c : ℂ),
      L = (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) + c • (1 : Matrix (p ⊕ q) (p ⊕ q) ℂ) := by
  have hcard : (Fintype.card (p ⊕ q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c : ℂ := (Fintype.card (p ⊕ q) : ℂ)⁻¹ * L.trace
  let S : Matrix (p ⊕ q) (p ⊕ q) ℂ := c • 1
  have htr : star L.trace = -L.trace := by
    have h := mem_indefiniteUnitaryLieAlgebra_iff'.mp hL
    have := congrArg Matrix.trace h
    rw [trace_J_conjTranspose_J, trace_neg] at this
    exact this
  have hc : star c = -c := by
    simp [c, htr]
  have hS : S ∈ indefiniteUnitaryLieAlgebra p q := by
    rw [mem_indefiniteUnitaryLieAlgebra_iff]
    simp [S, hc]
  have hXmem : L - S ∈ specialIndefiniteUnitaryLieAlgebra p q := by
    refine mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr ⟨sub_mem hL hS, ?_⟩
    simp only [S, c, trace_sub, trace_smul, trace_one, smul_eq_mul]
    rw [mul_right_comm, inv_mul_cancel₀ hcard, one_mul, sub_self]
  exact ⟨⟨L - S, hXmem⟩, c, (sub_add_cancel L S).symm⟩

private theorem specialAdjoint_eq_of_val_eq_smul (g k : indefiniteUnitaryGroup p q ℂ) {d : ℂ}
    (hd : d ≠ 0)
    (hgk : ((g : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      d • ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ)) :
    specialAdjoint p q (g : ProjectiveIndefiniteUnitaryGroup p q ℂ) =
      specialAdjoint p q (k : ProjectiveIndefiniteUnitaryGroup p q ℂ) := by
  refine LieEquiv.ext fun Y ↦ Subtype.ext ?_
  rw [coe_specialAdjoint_apply, coe_specialAdjoint_apply, innerAut_mk, innerAut_mk,
    GeneralLinearGroup.innerAut_apply, GeneralLinearGroup.innerAut_apply]
  let G : GL (p ⊕ q) ℂ := g
  let K : GL (p ⊕ q) ℂ := k
  have hGK : (G : Matrix (p ⊕ q) (p ⊕ q) ℂ) = d • (K : Matrix (p ⊕ q) (p ⊕ q) ℂ) := hgk
  have hinv : ((G⁻¹ : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      d⁻¹ • ((K⁻¹ : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) := by
    have hmul : (d⁻¹ • ((K⁻¹ : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ)) *
        (G : Matrix (p ⊕ q) (p ⊕ q) ℂ) = 1 := by
      rw [hGK, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
      exact Units.inv_mul K
    calc ((G⁻¹ : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ)
        = (d⁻¹ • ((K⁻¹ : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ)) *
            (G : Matrix (p ⊕ q) (p ⊕ q) ℂ) *
            ((G⁻¹ : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) := by
          rw [hmul, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  -- Use the abbreviations `G` and `K` for the two invertible matrices.
  change (G : Matrix (p ⊕ q) (p ⊕ q) ℂ) * _ * _ =
    (K : Matrix (p ⊕ q) (p ⊕ q) ℂ) * _ * _
  rw [hinv, hGK, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hd, one_smul]

/-- The adjoint action by the exponential of an element of `𝔲(p, q)` lies in the adjoint group of
`𝔰𝔲(p, q)`. -/
private theorem specialAdjoint_mem_of_exp (g : indefiniteUnitaryGroup p q ℂ)
    {L : Matrix (p ⊕ q) (p ⊕ q) ℂ} (hL : L ∈ indefiniteUnitaryLieAlgebra p q)
    (hg : ((g : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) = NormedSpace.exp L) :
    specialAdjoint p q (g : ProjectiveIndefiniteUnitaryGroup p q ℂ) ∈
      LieAlgebra.adjointGroup ℝ (specialIndefiniteUnitaryLieAlgebra p q) := by
  rcases isEmpty_or_nonempty (p ⊕ q) with hn | hn
  · let X : specialIndefiniteUnitaryLieAlgebra p q := 0
    have hX : ((g : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
        NormedSpace.exp (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) := Subsingleton.elim _ _
    rw [specialAdjoint_eq_normedExp_ad g X hX]
    exact LieAlgebra.normedExp_ad_mem_adjointGroup X
  · -- Remove the scalar part of `L`; its exponential is a scalar that does not affect conjugation.
    obtain ⟨X, c, hLc⟩ := exists_special_add_smul_one hL
    let k : indefiniteUnitaryGroup p q ℂ := expU ⟨X, mem_u_iff_of.mp (mem_u_of_mem_su X)⟩
    have hk : ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
        NormedSpace.exp (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) := coe_expU _
    let d : ℂ := NormedSpace.exp c
    have hgk : ((g : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
        d • ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) := by
      have hS : c • (1 : Matrix (p ⊕ q) (p ⊕ q) ℂ) = Matrix.scalar (p ⊕ q) c :=
        (Matrix.smul_one_eq_diagonal c).trans (Matrix.scalar_apply c).symm
      have hcomm : Commute (X : Matrix (p ⊕ q) (p ⊕ q) ℂ)
          (c • (1 : Matrix (p ⊕ q) (p ⊕ q) ℂ)) :=
        (Commute.one_right _).smul_right c
      rw [hg, hk, hLc, NormedSpace.exp_add_of_commute hcomm, hS, Matrix.exp_scalar,
        Matrix.mul_smul, Matrix.mul_one]
    have hd : d ≠ 0 := by
      have h : NormedSpace.exp c * NormedSpace.exp (-c) = 1 := by
        rw [← NormedSpace.exp_add_of_commute (Commute.refl c).neg_right, add_neg_cancel,
          NormedSpace.exp_zero]
      exact left_ne_zero_of_mul_eq_one h
    rw [specialAdjoint_eq_of_val_eq_smul g k hd hgk, specialAdjoint_eq_normedExp_ad k X hk]
    exact LieAlgebra.normedExp_ad_mem_adjointGroup X

/-- **The image of the adjoint representation of `PU(p, q)` is the adjoint group of `𝔰𝔲(p, q)`.** -/
@[simp]
theorem range_specialAdjoint :
    (specialAdjoint p q).range =
      LieAlgebra.adjointGroup ℝ (specialIndefiniteUnitaryLieAlgebra p q) := by
  apply le_antisymm
  · rintro _ ⟨γ, rfl⟩
    induction γ using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨⟨⟨u, v⟩, ⟨X, hXanti⟩⟩, hgx, -⟩ :=
        indefiniteUnitaryGroup.existsUnique_fromBlocksHom_mul_exp g
      dsimp only at hgx
      obtain ⟨L₁, hL₁, he₁, -⟩ :=
        Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup u.property
      obtain ⟨L₂, hL₂, he₂, -⟩ :=
        Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup v.property
      let L : Matrix (p ⊕ q) (p ⊕ q) ℂ := fromBlocks L₁ 0 0 L₂
      have hL : L ∈ indefiniteUnitaryLieAlgebra p q := by
        rw [mem_indefiniteUnitaryLieAlgebra_iff, indefiniteDiagonal_eq_fromBlocks]
        simp [L, fromBlocks_conjTranspose, fromBlocks_multiply, hL₁, hL₂,
          fromBlocks_neg]
      let k : indefiniteUnitaryGroup p q ℂ := indefiniteUnitaryGroup.fromBlocksHom p q ℂ (u, v)
      have hk : ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) = NormedSpace.exp L := by
        rw [indefiniteUnitaryGroup.val_fromBlocksHom]
        simp only [L, Matrix.exp_fromBlocks_diagonal, he₁, he₂]
      have hXh : ((X : Matrix (p ⊕ q) (p ⊕ q) ℂ))ᴴ = X :=
        isHermitian_iff_isSelfAdjoint.mpr X.property
      have hXm : (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) ∈ indefiniteUnitaryLieAlgebra p q := by
        rw [mem_indefiniteUnitaryLieAlgebra_iff, hXh]
        exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hXanti)
      let e : indefiniteUnitaryGroup p q ℂ := expU ⟨X, mem_u_iff_of.mp hXm⟩
      have he : ((e : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
          NormedSpace.exp (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) := coe_expU _
      have hprod : g = k * e := by
        apply Subtype.ext
        apply Units.ext
        -- Expand the product as a product of underlying matrices.
        change ((g : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
          ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) *
            ((e : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ)
        rw [he]
        exact hgx
      rw [hprod, QuotientGroup.mk_mul, map_mul]
      exact mul_mem (specialAdjoint_mem_of_exp k hL hk) (specialAdjoint_mem_of_exp e hXm he)
  · rw [LieAlgebra.adjointGroup_le_iff]
    intro X
    let g : indefiniteUnitaryGroup p q ℂ :=
      expU ⟨X, mem_u_iff_of.mp (mem_u_of_mem_su X)⟩
    exact ⟨(g : ProjectiveIndefiniteUnitaryGroup p q ℂ),
      specialAdjoint_eq_normedExp_ad g X (coe_expU _)⟩

variable (p q) in
/-- **`PU(p, q)` is isomorphic to the adjoint group of `𝔰𝔲(p, q)`**, through conjugation. -/
def specialAdjointEquiv :
    ProjectiveIndefiniteUnitaryGroup p q ℂ ≃*
      LieAlgebra.adjointGroup ℝ (specialIndefiniteUnitaryLieAlgebra p q) :=
  (MonoidHom.ofInjective (specialAdjoint_injective (p := p) (q := q))).trans
    (MulEquiv.subgroupCongr range_specialAdjoint)

/-- The isomorphism `PU(p, q) ≅ Int(𝔰𝔲(p, q))` is given by the adjoint representation. -/
@[simp]
theorem coe_specialAdjointEquiv (γ : ProjectiveIndefiniteUnitaryGroup p q ℂ) :
    (specialAdjointEquiv p q γ :
      specialIndefiniteUnitaryLieAlgebra p q ≃ₗ⁅ℝ⁆ specialIndefiniteUnitaryLieAlgebra p q) =
      specialAdjoint p q γ :=
  (rfl)

/-- The inverse isomorphism sends an inner automorphism to the unique element of `PU(p, q)` acting
by it. -/
@[simp]
theorem specialAdjoint_specialAdjointEquiv_symm
    (φ : LieAlgebra.adjointGroup ℝ (specialIndefiniteUnitaryLieAlgebra p q)) :
    specialAdjoint p q ((specialAdjointEquiv p q).symm φ) = φ := by
  rw [← coe_specialAdjointEquiv, MulEquiv.apply_symm_apply]

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

end

