/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.Instances.AddCircle.Torus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.Measure

/-!
# Toral endomorphisms

An integer matrix `A : Matrix ι ι ℤ` acts on the unit torus `UnitAddTorus ι = (ℝ / ℤ)^ι` by the
continuous additive map `TauCeti.toralEndomorphism A = Matrix.smulVecHom A UnitAddCircle`, the map
induced by the linear map `A : ℝ^ι → ℝ^ι` (`TauCeti.toralEndomorphism_coe_pi`, as a semiconjugacy
`TauCeti.semiconj_coe_mulVec_toralEndomorphism`, and
`TauCeti.toralEndomorphism_iterate_coe_pi` for its iterates). It is functorial in
the matrix (`TauCeti.toralEndomorphism_one`, `TauCeti.toralEndomorphism_mul`), so its iterates are
the toral endomorphisms of the powers of the matrix (`TauCeti.iterate_toralEndomorphism`).

When `det A ≠ 0` the map is surjective (`TauCeti.toralEndomorphism_surjective`, from
`Matrix.smulVecHom_addCircle_surjective`), since every `t : ℝ^ι` is `A (A⁻¹ t)` over `ℝ`, and its
kernel has `|det A|` points (`TauCeti.natCard_ker_toralEndomorphism`); it is infinite exactly when
`det A = 0` (`TauCeti.finite_ker_toralEndomorphism_iff`). The toral endomorphism is zero only for
`A = 0` (`TauCeti.toralEndomorphism_eq_zero_iff`); otherwise its kernel is a proper closed
subgroup of the connected torus, hence null by Steinhaus' theorem
(`TauCeti.volume_ker_toralEndomorphism_eq_zero_iff`), and so for `A ≠ 1` the fixed points form a
null set (`TauCeti.volume_fixedPoints_toralEndomorphism_eq_zero_iff`). A
continuous surjective additive homomorphism of compact groups carries a Haar measure to the Haar
measure of the same total mass (Mathlib's `AddMonoidHom.measurePreserving`), so the toral
endomorphism preserves the volume (`TauCeti.measurePreserving_toralEndomorphism`). When
`det A = ±1` the inverse matrix is again an integer matrix, and `TauCeti.toralAutomorphism A hA` is
the toral endomorphism as a continuous additive automorphism of the torus, hence a measurable one,
preserving volume (`TauCeti.measurePreserving_toralAutomorphism`).

The matrix `!![2, 0; 0, 1]` gives a volume-preserving endomorphism of the two-torus that is not
injective (`TauCeti.not_injective_toralEndomorphism_two_zero_zero_one`).

## Main definitions

* `TauCeti.toralEndomorphism A`: the continuous additive endomorphism of `UnitAddTorus ι` induced
  by the integer matrix `A`.
* `TauCeti.toralAutomorphism A hA`: for `IsUnit A.det`, the toral endomorphism as a continuous
  additive automorphism, with inverse `toralEndomorphism A⁻¹`.

## Main results

* `TauCeti.toralEndomorphism_surjective`: for `det A ≠ 0`, the toral endomorphism is surjective.
* `TauCeti.volume_ker_toralEndomorphism_eq_zero_iff`,
  `TauCeti.volume_fixedPoints_toralEndomorphism_eq_zero_iff`: the kernel is null iff `A ≠ 0`, and
  the fixed points are null iff `A ≠ 1`.
* `TauCeti.measurePreserving_toralEndomorphism`: for `det A ≠ 0`, the toral endomorphism preserves
  the volume.
* `TauCeti.measurePreserving_toralAutomorphism`: the toral automorphism preserves the volume.
-/

public section

open MeasureTheory Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The toral endomorphism of `UnitAddTorus ι = (ℝ / ℤ)^ι` induced by an integer matrix `A`:
`x ↦ (k ↦ ∑ i, A k i • x i)`. -/
noncomputable def toralEndomorphism (A : Matrix ι ι ℤ) :
    UnitAddTorus ι →ₜ+ UnitAddTorus ι :=
  A.smulVecHom UnitAddCircle

/-- The toral endomorphism of `A` is the map `Matrix.smulVecHom A UnitAddCircle`, so the API of
`Matrix.smulVecHom` (its kernel, for instance) applies to it. -/
theorem toralEndomorphism_def (A : Matrix ι ι ℤ) :
    toralEndomorphism A = A.smulVecHom UnitAddCircle :=
  (rfl)

@[simp]
theorem toralEndomorphism_apply (A : Matrix ι ι ℤ) (x : UnitAddTorus ι) (k : ι) :
    toralEndomorphism A x k = ∑ i, A k i • x i :=
  A.smulVecHom_apply _ x k

/-- The toral endomorphism of `A` is induced by the linear map `A : ℝ^ι → ℝ^ι`. -/
theorem toralEndomorphism_coe_pi (A : Matrix ι ι ℤ) (t : ι → ℝ) :
    toralEndomorphism A (fun i ↦ (t i : UnitAddCircle)) =
      fun k ↦ ((A.map ((↑) : ℤ → ℝ) *ᵥ t) k : UnitAddCircle) :=
  A.smulVecHom_coe_pi (1 : ℝ) t

/-- The coordinate quotient `ℝ^ι → (ℝ / ℤ)^ι` semiconjugates the real matrix action of `A` to the
toral endomorphism of `A`. -/
theorem semiconj_coe_mulVec_toralEndomorphism (A : Matrix ι ι ℤ) :
    Function.Semiconj (fun (t : ι → ℝ) i ↦ (t i : UnitAddCircle) : (ι → ℝ) → UnitAddTorus ι)
      (A.map ((↑) : ℤ → ℝ) *ᵥ ·) (toralEndomorphism A) :=
  fun t ↦ (toralEndomorphism_coe_pi A t).symm

/-- The toral endomorphism of a product of matrices is the composite of their toral
endomorphisms. -/
theorem toralEndomorphism_mul (A B : Matrix ι ι ℤ) :
    toralEndomorphism (A * B) = (toralEndomorphism A).comp (toralEndomorphism B) :=
  Matrix.smulVecHom_mul B _ A

variable [DecidableEq ι]

/-- The toral endomorphism of `A` intertwines the real matrix action with the quotient map, for
all iterates. -/
theorem toralEndomorphism_iterate_coe_pi (A : Matrix ι ι ℤ) (n : ℕ) (t : ι → ℝ) :
    (toralEndomorphism A)^[n] (fun i ↦ (t i : UnitAddCircle)) =
      fun k ↦ ((((A.map ((↑) : ℤ → ℝ)).toLin' ^ n) t k : ℝ) : UnitAddCircle) := by
  rw [← (semiconj_coe_mulVec_toralEndomorphism A).iterate_right n t, FunLike.coe_pow_eq_iterate,
    toLin'_apply', coe_mulVecLin]

omit [DecidableEq ι] in
/-- The toral endomorphism of an integer matrix is zero only for the zero matrix. -/
@[simp]
theorem toralEndomorphism_eq_zero_iff {A : Matrix ι ι ℤ} : toralEndomorphism A = 0 ↔ A = 0 := by
  rw [toralEndomorphism_def, Matrix.smulVecHom_addCircle_eq_zero_iff]

omit [DecidableEq ι] in
/-- The zero matrix induces the zero endomorphism of the torus. -/
@[simp]
theorem toralEndomorphism_zero : toralEndomorphism (0 : Matrix ι ι ℤ) = 0 :=
  toralEndomorphism_eq_zero_iff.2 rfl

/-- The identity matrix induces the identity of the torus. -/
@[simp]
theorem toralEndomorphism_one : toralEndomorphism (1 : Matrix ι ι ℤ) = .id _ :=
  Matrix.smulVecHom_one _

/-- The iterates of the toral endomorphism of `A` are the toral endomorphisms of the powers of
`A`. -/
theorem iterate_toralEndomorphism (A : Matrix ι ι ℤ) (n : ℕ) :
    (⇑(toralEndomorphism A))^[n] = ⇑(toralEndomorphism (A ^ n)) :=
  A.iterate_smulVecHom UnitAddCircle n

/-- A toral endomorphism of nonzero determinant is surjective. -/
theorem toralEndomorphism_surjective {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    Function.Surjective (toralEndomorphism A) :=
  Matrix.smulVecHom_addCircle_surjective (1 : ℝ) hA

/-- The kernel of the toral endomorphism of `A` has `Nat.card` equal to `|det A|`: when
`det A ≠ 0` it has exactly `|det A|` points, and otherwise it is infinite and both sides are
`0`. -/
theorem natCard_ker_toralEndomorphism (A : Matrix ι ι ℤ) :
    Nat.card (toralEndomorphism A : UnitAddTorus ι →+ UnitAddTorus ι).ker = A.det.natAbs :=
  A.natCard_ker_smulVecHom (1 : ℝ) one_ne_zero

/-- The kernel of the toral endomorphism of `A` is finite exactly when `det A ≠ 0`. -/
theorem finite_ker_toralEndomorphism_iff (A : Matrix ι ι ℤ) :
    Finite (toralEndomorphism A : UnitAddTorus ι →+ UnitAddTorus ι).ker ↔ A.det ≠ 0 :=
  A.finite_ker_smulVecHom_iff (p := (1 : ℝ))

omit [DecidableEq ι] in
/-- **Null kernels of toral endomorphisms.** The kernel of the toral endomorphism of an integer
matrix `A` is a null set for the Haar probability iff `A ≠ 0`: a proper closed subgroup of the
connected torus is null (`AddSubgroup.measure_eq_zero_of_ne_top`). -/
theorem volume_ker_toralEndomorphism_eq_zero_iff {A : Matrix ι ι ℤ} :
    volume ((toralEndomorphism A : UnitAddTorus ι →+ UnitAddTorus ι).ker : Set (UnitAddTorus ι)) =
      0 ↔ A ≠ 0 := by
  set K := (toralEndomorphism A : UnitAddTorus ι →+ UnitAddTorus ι).ker
  have hKc : IsClosed (K : Set (UnitAddTorus ι)) :=
    isClosed_eq (toralEndomorphism A).continuous continuous_const
  have hK : K = ⊤ ↔ A = 0 := by
    rw [← toralEndomorphism_eq_zero_iff, AddSubgroup.eq_top_iff', ContinuousAddMonoidHom.ext_iff]
    simp [K]
  refine ⟨fun h hA ↦ ?_, fun hA ↦ K.measure_eq_zero_of_ne_top volume hKc.measurableSet
    (measure_ne_top _ _) (hK.not.2 hA)⟩
  rw [hK.2 hA, AddSubgroup.coe_top] at h
  exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty h

/-- **Null fixed-point sets of toral endomorphisms.** The toral endomorphism of an integer matrix
`A` fixes only a null set of points iff `A ≠ 1`. -/
theorem volume_fixedPoints_toralEndomorphism_eq_zero_iff {A : Matrix ι ι ℤ} :
    volume (Function.fixedPoints (toralEndomorphism A)) = 0 ↔ A ≠ 1 := by
  rw [toralEndomorphism_def, Matrix.fixedPoints_smulVecHom, ← toralEndomorphism_def,
    volume_ker_toralEndomorphism_eq_zero_iff, sub_ne_zero, ne_comm]

/-- **Toral endomorphisms preserve volume.** For an integer matrix of nonzero determinant, the
toral endomorphism preserves the volume (Haar probability) of the torus. -/
theorem measurePreserving_toralEndomorphism {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    MeasurePreserving (toralEndomorphism A) volume volume :=
  AddMonoidHom.measurePreserving (f := (toralEndomorphism A : UnitAddTorus ι →+ UnitAddTorus ι))
    (toralEndomorphism A).continuous (toralEndomorphism_surjective hA) rfl

/-- The toral endomorphism of an integer matrix of determinant `±1` (a unit of `ℤ`), as a
continuous additive automorphism of the torus with inverse the toral endomorphism of `A⁻¹`. Its
measurable automorphism is `(toralAutomorphism A hA).toHomeomorph.toMeasurableEquiv`. -/
noncomputable def toralAutomorphism (A : Matrix ι ι ℤ) (hA : IsUnit A.det) :
    UnitAddTorus ι ≃ₜ+ UnitAddTorus ι where
  toFun := toralEndomorphism A
  invFun := toralEndomorphism A⁻¹
  left_inv x := by
    have h := DFunLike.congr_fun (toralEndomorphism_mul A⁻¹ A) x
    rw [Matrix.nonsing_inv_mul A hA, toralEndomorphism_one] at h
    simpa using h.symm
  right_inv x := by
    have h := DFunLike.congr_fun (toralEndomorphism_mul A A⁻¹) x
    rw [Matrix.mul_nonsing_inv A hA, toralEndomorphism_one] at h
    simpa using h.symm
  map_add' := map_add _
  continuous_toFun := (toralEndomorphism A).continuous
  continuous_invFun := (toralEndomorphism A⁻¹).continuous

@[simp]
theorem coe_toralAutomorphism (A : Matrix ι ι ℤ) (hA : IsUnit A.det) :
    ⇑(toralAutomorphism A hA) = toralEndomorphism A :=
  (rfl)

@[simp]
theorem coe_toralAutomorphism_symm (A : Matrix ι ι ℤ) (hA : IsUnit A.det) :
    ⇑(toralAutomorphism A hA).symm = toralEndomorphism A⁻¹ :=
  (rfl)

/-- A toral endomorphism of determinant `±1` is injective. -/
theorem toralEndomorphism_injective {A : Matrix ι ι ℤ} (hA : IsUnit A.det) :
    Function.Injective (toralEndomorphism A) :=
  (toralAutomorphism A hA).injective

/-- A toral automorphism preserves the volume of the torus. -/
theorem measurePreserving_toralAutomorphism (A : Matrix ι ι ℤ) (hA : IsUnit A.det) :
    MeasurePreserving (toralAutomorphism A hA) volume volume :=
  measurePreserving_toralEndomorphism hA.ne_zero

/-- **Check.** The matrix `!![2, 0; 0, 1]` induces a volume-preserving endomorphism of the
two-torus. -/
theorem measurePreserving_toralEndomorphism_two_zero_zero_one :
    MeasurePreserving (toralEndomorphism !![(2 : ℤ), 0; 0, 1]) volume volume :=
  measurePreserving_toralEndomorphism (by simp [Matrix.det_fin_two])

/-- **Check.** The volume-preserving toral endomorphism of `!![2, 0; 0, 1]` is not injective: it
sends `([1/2], 0)` and `0` to `0`. -/
theorem not_injective_toralEndomorphism_two_zero_zero_one :
    ¬ Function.Injective (toralEndomorphism !![(2 : ℤ), 0; 0, 1]) := by
  intro h
  have hx : toralEndomorphism !![(2 : ℤ), 0; 0, 1] ![((1 / 2 : ℝ) : UnitAddCircle), 0] =
      toralEndomorphism !![(2 : ℤ), 0; 0, 1] 0 := by
    ext k
    fin_cases k <;> norm_num [Fin.sum_univ_two, ← AddCircle.coe_zsmul]
  -- `[1/2] = 0` would give an integer `n` with `n = 1/2`, so `2 * n = 1`.
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 (congr_fun (h hx) 0)
  have h2 : 2 * n = 1 := by
    rw [zsmul_one] at hn
    exact_mod_cast show (2 * n : ℝ) = 1 by rw [hn]; norm_num
  omega

end TauCeti
