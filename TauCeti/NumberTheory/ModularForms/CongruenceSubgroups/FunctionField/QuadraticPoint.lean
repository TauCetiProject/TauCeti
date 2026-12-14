/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Quadratic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GeneralLinear
public import TauCeti.NumberTheory.QuadraticOrder.LevelMatrix.Quotient
import TauCeti.NumberTheory.BinaryQuadraticForm.Root

/-!
# Unit multiplication matrices and values of level-`N` functions at quadratic points

Let `τ ∈ ℍ` satisfy `τ² + B τ + C = 0` with `B, C ∈ ℤ`, so that `ℤ τ + ℤ` is the image of
`QuadraticAlgebra ℤ (-C) (-B)`, and multiplication by `t + s τ` has the row-coordinate matrix
`!![t - B s, -C s; s, t]` in the basis `(τ, 1)`. The canonical CM point `τ_D` of an imaginary
quadratic discriminant `D` is such a point (`TauCeti.BinaryQuadraticForm.cmPoint_quadratic`).

The level-`N` multiplication-matrix group `periodMatrixGroup (-C) (-B)` over `ℤ/Nℤ` acts on the
field `F_N` of level-`N` modular functions with Fourier coefficients in `ℚ(ζ_N)` through the right
action `TauCeti.modularFunctionFieldGLAction`, `F ↦ F^M`. Shimura reciprocity (not proved here)
compares the values `F^M(τ)` with Galois conjugates of `F(τ)`, and on the Galois side the matrix
group appears modulo the reductions of the actual units of `ℤ[τ]`
(`QuadraticAlgebra.unitPeriodMatrixSubgroup`). This file proves the matching statement for function
values: the reduction of a unit fixes the value at `τ` of every `F ∈ F_N`, because the
multiplication matrix of a unit lies in `SL(2, ℤ)` and fixes `τ`
(`UpperHalfPlane.smul_eq_self_iff_exists_coe_eq_periodMulMatrix`). So the value `F^M(τ)` depends
only on the class of `M` modulo the unit image.

For `N ≠ 1`, the units of `ℤ[τ]` act on `F_N` through more than the kernel `{±1}` of the action
exactly when the discriminant `B² - 4C` of `τ` is `-3` or `-4`. At these discriminants the action
on values at `τ` has a kernel that does not come from the kernel of the action on `F_N`, and it
cannot be modelled by quotienting by `{±1}`.

On the Fricke functions `f_a` that generate `F_N` over `ℚ(ζ_N)(j)`, the values `F^M(τ)` are
explicit. If `M` is the reduction of the multiplication matrix of `t + s ω`, then `a M` is the row
of coordinates of `(t + s τ)(a₀ τ + a₁)` in the basis `(τ, 1)`, so `f_a^M(τ) = f_{a M}(τ)` is the
Fricke formula at the division point `(t + s τ)(a₀ τ + a₁) / N`. The matrix acts on these values
by multiplying `N`-division points of `ℤ τ + ℤ` by `t + s τ`. Where `j(τ) ≠ 0, 1728` the Fricke
values separate the nonzero residues up to sign, so only `± 1` fix all of them
(`TauCeti.forall_unop_modularFunctionFieldGLAction_frickeModularFunction_apply_ofQuotient_eq_iff`).

## Main results

* `TauCeti.modularFunctionFieldGLAction_apply_ofQuotient_of_mem_unitPeriodMatrixSubgroup`: the
  reduction of a unit of `ℤ[τ]` fixes the value at `τ` of every `F ∈ F_N`.
* `TauCeti.modularFunctionFieldGLAction_apply_ofQuotient_eq_of_mk_eq`: `F^M(τ)` depends only on the
  class of `M` modulo the unit image.
* `TauCeti.exists_mem_unitPeriodMatrixSubgroup_modularFunctionFieldGLAction_ne_one_iff`: for
  `N ≠ 1` and negative discriminant, some unit acts nontrivially on `F_N` if and only if the
  discriminant is at least `-4`.
* `TauCeti.EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply` and
  `TauCeti.unop_modularFunctionFieldGLAction_frickeModularFunction_apply_ofQuotient_of_quadratic`:
  the multiplication matrix of `t + s ω` multiplies the division point of a Fricke value at `τ`
  by `t + s τ`.

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2 (the group
  `W_(N, τ_K)` and Proposition 2.5).
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §6.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite QuadraticAlgebra Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-- **Units fix the values at a quadratic point.** Let `τ ∈ ℍ` satisfy `τ² + B τ + C = 0`. If a
level-`N` multiplication matrix `M` is the reduction of a unit of `QuadraticAlgebra ℤ (-C) (-B)`,
then `F^M` and `F` take the same value at `τ` for every `F ∈ F_N`. -/
theorem modularFunctionFieldGLAction_apply_ofQuotient_of_mem_unitPeriodMatrixSubgroup
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0)
    {M : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N)}
    (hM : M ∈ unitPeriodMatrixSubgroup (-C) (-B) N) (F : modularFunctionField N) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
      (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) := by
  obtain ⟨u, rfl⟩ := mem_unitPeriodMatrixSubgroup_iff.mp hM
  -- Units have norm one, so their multiplication matrices lie in `SL(2, ℤ)`.
  have hd : discr (-C) (-B) ≤ 0 := by
    have h := BinaryQuadraticForm.discrim_neg_of_quadratic_upperHalfPlane (τ := τ) (a := 1)
      (b := B) (c := C) one_ne_zero (by push_cast; linear_combination hτ)
    simp only [BinaryQuadraticForm.discrim_def, _root_.discrim] at h
    rw [discr_def]
    linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ),
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = (u : QuadraticAlgebra ℤ (-C) (-B)).periodMulMatrix :=
    ⟨⟨_, (det_periodMulMatrix _).trans (norm_eq_one_of_discr_nonpos hd u)⟩, rfl⟩
  have hγτ : γ • τ = τ :=
    (UpperHalfPlane.smul_eq_self_iff_exists_coe_eq_periodMulMatrix τ hτ γ).mpr ⟨u, hγ⟩
  have hM : (unitPeriodMatrixHom (-C) (-B) N u : GL (Fin 2) (ZMod N)) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ := by
    ext i j
    simp [coe_unitPeriodMatrixHom, Matrix.GeneralLinearGroup.map_apply, hγ]
  rw [hM, modularFunctionFieldGLAction_toGL, coe_unop_modularFunctionFieldActionZMod_apply,
    modularFunctionActionZMod_map, modularFunctionAction_apply_ofQuotient, hγτ]

/-- **Values at a quadratic point see only the class modulo units.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0`. If two level-`N` multiplication matrices `M` and `M'` have the same class
modulo the reductions of the units of `QuadraticAlgebra ℤ (-C) (-B)`, then `F^M` and `F^M'` take
the same value at `τ` for every `F ∈ F_N`. -/
theorem modularFunctionFieldGLAction_apply_ofQuotient_eq_of_mk_eq
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0)
    {M M' : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N)}
    (h : (M : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N) ⧸
      unitPeriodMatrixSubgroup (-C) (-B) N) = M') (F : modularFunctionField N) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
      (unop (modularFunctionFieldGLAction N M') F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) := by
  -- `F^(M (M⁻¹ M')) = (F^M)^(M⁻¹ M')`, and `M⁻¹ M'` is the reduction of a unit.
  have hM' : M' = M * (M⁻¹ * M') := by group
  rw [hM', Subgroup.coe_mul, map_mul, unop_mul, RingAut.mul_apply,
    modularFunctionFieldGLAction_apply_ofQuotient_of_mem_unitPeriodMatrixSubgroup hτ
      (QuotientGroup.eq.mp h)]

/-- **The units act on `F_N` through more than `{±1}` exactly at discriminants `-3` and `-4`.**
For `discr a b < 0` and `N ≠ 1`, the reduction of some unit of `QuadraticAlgebra ℤ a b` acts
nontrivially on `F_N` if and only if `-4 ≤ discr a b`. Below `-4` the unit image is `{±1}`, the
kernel of the action on `F_N`. -/
theorem exists_mem_unitPeriodMatrixSubgroup_modularFunctionFieldGLAction_ne_one_iff {a b : ℤ}
    (hd : discr a b < 0) (hN : N ≠ 1) :
    (∃ M ∈ unitPeriodMatrixSubgroup a b N, modularFunctionFieldGLAction N M ≠ 1) ↔
      -4 ≤ discr a b := by
  constructor
  · rintro ⟨M, hM, hM1⟩
    by_contra! h4
    rw [unitPeriodMatrixSubgroup_eq_zpowers_neg_one h4] at hM
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hM
    rcases Int.even_or_odd k with hk | hk <;> simp [hk.neg_one_zpow] at hM1
  · intro h4
    obtain ⟨M, hM, hM1⟩ :=
      exists_mem_notMem_of_lt ((zpowers_neg_one_lt_unitPeriodMatrixSubgroup_iff hd hN).mpr h4)
    refine ⟨M, hM, fun h ↦ hM1 ?_⟩
    rcases (modularFunctionFieldGLAction_eq_one_iff _).mp h with h | h
    · rw [show M = 1 from Subtype.ext h]
      exact one_mem _
    · rw [show M = -1 from Subtype.ext (by simpa using h)]
      exact Subgroup.mem_zpowers _

/-! ### Fricke values under multiplication matrices -/

section Fricke

open PeriodPair
open scoped Matrix Real

/-- **Multiplication matrices multiply division points.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0` and let `z ∈ QuadraticAlgebra ℤ (-C) (-B)`, with image `s = z.re + z.im τ` in
`ℤ τ + ℤ`. If `M` is the reduction modulo `N` of the multiplication matrix of `z`, the division
value of the residue `a M` at `τ` is `N⁻² ℘(s (a₀ τ + a₁) / N; ℤ τ + ℤ)`: the matrix `M` multiplies
the division point `(a₀ τ + a₁) / N` by `s`. -/
theorem EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply {τ : ℍ} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (z : QuadraticAlgebra ℤ (-C) (-B)) (a : Fin 2 → ZMod N) :
    EisensteinSeries.weightedG2
        (Pi.single (a ᵥ* z.periodMulMatrix.map (Int.castRingHom (ZMod N))) (1 : ℂ)) τ =
      ((N : ℂ) ^ 2)⁻¹ *
        ℘[τ.periodPair] ((z.re + z.im * τ) * (((a 0).val * (τ : ℂ) + (a 1).val) / N)) := by
  -- Lift `a` to integers; the integral multiplication matrix then reduces to `M`.
  let r : Fin 2 → ℤ := fun i ↦ ((a i).val : ℤ)
  have hr : a ᵥ* z.periodMulMatrix.map (Int.castRingHom (ZMod N)) =
      fun i ↦ (((r ᵥ* z.periodMulMatrix) i : ℤ) : ZMod N) := by
    ext i
    simp [r, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h := τ.quadraticOrderEquiv_mul_divisionPoint hτ z r N
  rw [UpperHalfPlane.coe_quadraticOrderEquiv] at h
  simp only [r, Int.cast_natCast] at h
  rw [EisensteinSeries.weightedG2_single_apply, h,
    UpperHalfPlane.weierstrassP_periodPair_div_eq_val, hr]

/-- **Multiplication matrices on Fricke values at a quadratic point.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0`, and let `M ∈ GL(2, ℤ/Nℤ)` be the reduction modulo `N` of the multiplication
matrix of `z ∈ QuadraticAlgebra ℤ (-C) (-B)`, that is of multiplication by `s = z.re + z.im τ` on
`ℤ τ + ℤ` in the basis `(τ, 1)`. Then `f_a^M` takes at `τ` the value of the Fricke formula at the
division point `s (a₀ τ + a₁) / N`: on the Fricke values at `τ`, the matrix `M` multiplies the
`N`-division point by `s`. This is the value side of Shimura reciprocity on the Fricke functions. -/
theorem unop_modularFunctionFieldGLAction_frickeModularFunction_apply_ofQuotient_of_quadratic
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (z : QuadraticAlgebra ℤ (-C) (-B))
    {M : GL (Fin 2) (ZMod N)}
    (hM : (M : Matrix (Fin 2) (Fin 2) (ZMod N)) = z.periodMulMatrix.map (Int.castRingHom (ZMod N)))
    (a : Fin 2 → ZMod N) :
    (unop (modularFunctionFieldGLAction N M) (frickeModularFunction a) :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
      ((ModularForm.E₄ τ * ModularForm.E₆ τ / _root_.ModularForm.discriminant τ *
          (((N : ℂ) ^ 2)⁻¹ *
            ℘[τ.periodPair] ((z.re + z.im * τ) * (((a 0).val * (τ : ℂ) + (a 1).val) / N))) /
        (2 * π * Complex.I) ^ 2 : ℂ) : OnePoint ℂ) := by
  rw [unop_modularFunctionFieldGLAction_frickeModularFunction, coe_frickeModularFunction,
    frickeMeromorphicFunction_ofQuotient_mk, frickeFunction_def, hM,
    EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply hτ]

end Fricke

end TauCeti
