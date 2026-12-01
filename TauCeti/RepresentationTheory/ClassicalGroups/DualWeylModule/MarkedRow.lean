/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix

/-!
# Integrality under marked-row scalings of Weyl tensors

A dilation in one row acts on each tableau coordinate by the dilation raised to the
multiplicity of the marked entry. On tensor products these multiplicities add when the
same dilation is applied in every factor. For complementary direct and mirror shifts
of an integral lattice, integrality at the direct shift is therefore a coordinatewise
power-divisibility condition in the mirror coordinates.

This is the coordinate calculation underlying `New.Data.colengthDvd_integralFormsAt_diagPointN`
in [lsernau/grh-lean, `New/UpperBound/Divisibility/ColengthAtLevel.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Divisibility/ColengthAtLevel.lean
-/

public noncomputable section

open Matrix Module
open scoped TensorProduct

namespace TauCeti.DualWeylModule

/-- Scaling just row `j` acts diagonally on the Schur coordinates, with eigenvalue
`z ^ weight T j` on the tableau `T`. -/
theorem schurMatrix_diagonal_update {R : Type*} [CommRing R] {n : ℕ} (μ : YoungDiagram)
    [DecidableEq (BoundedSSYT n μ)] (j : Fin n) (z : R) :
    schurMatrix μ (diagonal (Function.update 1 j z)) =
      diagonal fun T : BoundedSSYT n μ ↦ z ^ T.weight j := by
  rw [schurMatrix_diagonal]
  congr 1
  funext T
  simp [Function.update_apply]

/-- The tensor of the Schur actions that scale one marked row in each factor. The shapes,
marked rows and scalars may vary independently with the factor. -/
def markedRowScale {R ι : Type*} [CommRing R] {n : ℕ} (μ : ι → YoungDiagram)
    (j : ι → Fin n) (u : ι → R) :
    (⨂[R] w, (BoundedSSYT n (μ w) → R)) →ₗ[R] ⨂[R] w, (BoundedSSYT n (μ w) → R) :=
  PiTensorProduct.map fun w ↦
    (schurMatrix (μ w) (diagonal (Function.update 1 (j w) (u w)))).mulVecLin

/-- Marked-row scaling acts on a pure tensor by acting in each component. -/
@[simp] theorem markedRowScale_tprod {R ι : Type*} [CommRing R] {n : ℕ} (μ : ι → YoungDiagram)
    (j : ι → Fin n) (u : ι → R) (x : ∀ w, BoundedSSYT n (μ w) → R) :
    markedRowScale μ j u (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R (fun w T ↦ u w ^ T.weight (j w) * x w T) := by
  classical
  simp only [markedRowScale, PiTensorProduct.map_tprod, mulVecLin_apply,
    schurMatrix_diagonal_update]
  congr 1
  exact funext fun _ ↦ funext fun _ ↦ mulVec_diagonal _ _ _

section Coordinates

variable {R ι : Type*} [CommRing R] [Fintype ι] {n : ℕ} (μ : ι → YoungDiagram) (j : ι → Fin n)

/-- The `T` coordinate of a scaled tensor is multiplied by the product of the marked-row
powers of the scaling factors. -/
@[simp] theorem repr_markedRowScale (u : ι → R) (x : ⨂[R] w, (BoundedSSYT n (μ w) → R))
    (T : ∀ w, BoundedSSYT n (μ w)) :
    (Basis.piTensorProduct fun w ↦ Pi.basisFun R (BoundedSSYT n (μ w))).repr
        (markedRowScale μ j u x) T =
      (∏ w, u w ^ (T w).weight (j w)) *
        (Basis.piTensorProduct fun w ↦ Pi.basisFun R (BoundedSSYT n (μ w))).repr x T := by
  classical
  let b := Basis.piTensorProduct fun w ↦ Pi.basisFun R (BoundedSSYT n (μ w))
  have h : (markedRowScale μ j u).toMatrix b b =
      diagonal fun U ↦ ∏ w, u w ^ (U w).weight (j w) := by
    ext V U
    simp only [LinearMap.toMatrix_apply, b, Basis.piTensorProduct_apply, markedRowScale_tprod,
      Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, Pi.basisFun_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Fintype.prod_ite_zero, diagonal_apply]
    by_cases hVU : V = U
    · subst V
      simp
    · have hnot : ¬ ∀ w, V w = U w := fun h ↦ hVU (funext h)
      simp [hVU, hnot]
  simpa only [h, mulVec_diagonal] using
    (congrFun ((markedRowScale μ j u).toMatrix_mulVec_repr b b x) T).symm

omit [Fintype ι] in
/-- Scaling each marked row by `1` is the identity. -/
@[simp] theorem markedRowScale_one : markedRowScale μ j (1 : ι → R) = LinearMap.id := by
  apply PiTensorProduct.ext
  ext x
  simp [Pi.one_def]

omit [Fintype ι] in
/-- Scaling marked rows successively multiplies their respective scaling factors. -/
theorem markedRowScale_mul (u v : ι → R) :
    markedRowScale μ j (fun w ↦ u w * v w) =
      (markedRowScale μ j u).comp (markedRowScale μ j v) := by
  apply PiTensorProduct.ext
  ext x
  simp [mul_pow, mul_assoc]

/-- A common additional dilation by `p` contributes a power of `p` whose exponent is the
sum of the marked-row degrees of the corresponding tableaux. -/
theorem repr_markedRowScale_mul_const (p : R) (u : ι → R)
    (x : ⨂[R] w, (BoundedSSYT n (μ w) → R)) (T : ∀ w, BoundedSSYT n (μ w)) :
    let b := Basis.piTensorProduct fun w ↦ Pi.basisFun R (BoundedSSYT n (μ w))
    b.repr (markedRowScale μ j (fun w ↦ p * u w) x) T =
      p ^ (∑ w, (T w).weight (j w)) * b.repr (markedRowScale μ j u x) T := by
  simp only [repr_markedRowScale, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    mul_assoc]

/-- The direct shift multiplies the marked row by `p` on `s`; the mirror shift multiplies it by
`p⁻¹` on the complement. The tests below apply the inverse shifts. Integrality for the direct
shift is exactly divisibility of each mirror coordinate by `p` to its total marked-row degree. -/
theorem forall_repr_markedRowScale_inv_ite_mem_iff (O : Subsemiring R) (p : Rˣ) (s : ι → Bool)
    (x : ⨂[R] w, (BoundedSSYT n (μ w) → R)) :
    let b := Basis.piTensorProduct fun w ↦ Pi.basisFun R (BoundedSSYT n (μ w))
    (∀ T, b.repr (markedRowScale μ j (fun w ↦ if s w then (↑p⁻¹ : R) else 1) x) T ∈ O) ↔
      ∀ T, ∃ c : O,
        b.repr (markedRowScale μ j (fun w ↦ if s w then 1 else (p : R)) x) T =
          (p : R) ^ (∑ w, (T w).weight (j w)) * (c : R) := by
  let u : ι → R := fun w ↦ if s w then (↑p⁻¹ : R) else 1
  have h : (fun w ↦ if s w then 1 else (p : R)) = fun w ↦ (p : R) * u w := by
    funext w
    by_cases hw : s w = true <;> simp [u, hw]
  simp only [h, repr_markedRowScale_mul_const]
  constructor
  · intro hint T
    exact ⟨⟨_, hint T⟩, rfl⟩
  · intro hdiv T
    obtain ⟨c, hc⟩ := hdiv T
    have he := (p ^ (∑ w, (T w).weight (j w))).mul_right_inj.mp
      (by simpa only [Units.val_pow_eq_pow_val] using hc)
    rw [he]
    exact c.property

end Coordinates

/-- Integral marked-row scalars preserve integral coordinates. In particular this applies to the
inverse mirror shift, whose factors are `1` or an integral `p`. -/
theorem repr_markedRowScale_mem {R ι : Type*} [CommRing R] [Finite ι] {n : ℕ}
    (μ : ι → YoungDiagram) (j : ι → Fin n) (O : Subsemiring R) {u : ι → R} (hu : ∀ w, u w ∈ O)
    (x : ⨂[R] w, (BoundedSSYT n (μ w) → R)) (T : ∀ w, BoundedSSYT n (μ w))
    (hx : (Basis.piTensorProduct fun w ↦ Pi.basisFun R (BoundedSSYT n (μ w))).repr x T ∈ O) :
    (Basis.piTensorProduct fun w ↦ Pi.basisFun R (BoundedSSYT n (μ w))).repr
      (markedRowScale μ j u x) T ∈ O := by
  let := Fintype.ofFinite ι
  rw [repr_markedRowScale]
  exact O.mul_mem (O.prod_mem fun w _ ↦ O.pow_mem (hu w) _) hx

end TauCeti.DualWeylModule
