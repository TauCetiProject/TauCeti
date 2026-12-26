/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Quadratic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted
public import TauCeti.NumberTheory.QuadraticOrder.LevelMatrix.Quotient

/-!
# Weight-two division values at quadratic points

For an integral quadratic point `τ`, multiplication matrices act on the residue indexing a
single-residue weight-two Eisenstein series by multiplying its division point in `ℤ τ + ℤ`.
The formula `TauCeti.EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply` expresses
this action as a value of the Weierstrass function. It supplies the division-value calculation
for multiplication matrices acting on Fricke functions. The matrix of a unit `u` preserves the
lattice, so it multiplies every division value by `u(τ)⁻²`
(`TauCeti.EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply_of_isUnit`); in
terms of the reduction `QuadraticAlgebra.unitPeriodMatrixHom` of the unit group into the level-`N`
multiplication matrices, this is
`TauCeti.EisensteinSeries.weightedG2_single_vecMul_unitPeriodMatrixHom_apply`.

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2, for the
  multiplication matrices in the basis `(τ, 1)`.
-/

public noncomputable section

open PeriodPair QuadraticAlgebra
open scoped Matrix UpperHalfPlane

namespace TauCeti

variable {N : ℕ} [NeZero N]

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

/-- **Units rescale division values.** Let `τ ∈ ℍ` satisfy `τ² + B τ + C = 0` and let `z` be a unit
of `QuadraticAlgebra ℤ (-C) (-B)`, with image `s = z.re + z.im τ`. Multiplication by `s` preserves
`ℤ τ + ℤ`, so the matrix of `z` modulo `N` multiplies every division value at `τ` by `s⁻²`. -/
theorem EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply_of_isUnit {τ : ℍ}
    {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {z : QuadraticAlgebra ℤ (-C) (-B)}
    (hz : IsUnit z) (a : Fin 2 → ZMod N) :
    EisensteinSeries.weightedG2
        (Pi.single (a ᵥ* z.periodMulMatrix.map (Int.castRingHom (ZMod N))) (1 : ℂ)) τ =
      EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / (z.re + z.im * τ) ^ 2 := by
  obtain ⟨u, rfl⟩ := hz
  -- The image of `u` in `ℂ` is a unit preserving the lattice.
  let ι : QuadraticAlgebra ℤ (-C) (-B) →* ℂ :=
    ((τ.quadraticOrder hτ).val.comp (τ.quadraticOrderEquiv hτ).toAlgHom).toRingHom.toMonoidHom
  let c : ℂˣ := Units.map ι u
  have hc : (c : ℂ) = (u : QuadraticAlgebra ℤ (-C) (-B)).re +
      (u : QuadraticAlgebra ℤ (-C) (-B)).im * τ := by
    simp [c, ι]
  have hL := (τ.lattice_smul_periodPair_eq_iff_exists_unit hτ c).mpr ⟨u, hc.symm⟩
  rw [EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply hτ,
    EisensteinSeries.weightedG2_single_apply, ← hc, mul_div_assoc]
  congr 1
  calc ℘[τ.periodPair] ((c : ℂ) * _) = ℘[c • τ.periodPair] ((c : ℂ) * _) := by
        rw [weierstrassP_eq_of_lattice_eq hL]
    _ = _ := weierstrassP_smul _ _ _

/-- **The matrix of a unit rescales division values.** Let `τ ∈ ℍ` satisfy `τ² + B τ + C = 0` and
let `u` be a unit of `QuadraticAlgebra ℤ (-C) (-B)`, with image `s = u.re + u.im τ`. Its
level-`N` matrix `unitPeriodMatrixHom (-C) (-B) N u` divides every division value at `τ` by
`s²`. -/
theorem EisensteinSeries.weightedG2_single_vecMul_unitPeriodMatrixHom_apply {τ : ℍ} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (u : (QuadraticAlgebra ℤ (-C) (-B))ˣ)
    (a : Fin 2 → ZMod N) :
    EisensteinSeries.weightedG2
        (Pi.single (a ᵥ* ((unitPeriodMatrixHom (-C) (-B) N u : GL (Fin 2) (ZMod N)) :
          Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ =
      EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ /
        (((u : QuadraticAlgebra ℤ (-C) (-B)).re : ℂ) +
          (u : QuadraticAlgebra ℤ (-C) (-B)).im * τ) ^ 2 := by
  have hU : ((unitPeriodMatrixHom (-C) (-B) N u : GL (Fin 2) (ZMod N)) :
      Matrix (Fin 2) (Fin 2) (ZMod N)) =
        (u : QuadraticAlgebra ℤ (-C) (-B)).periodMulMatrix.map (Int.castRingHom (ZMod N)) := by
    simp [coe_unitPeriodMatrixHom]
  rw [hU, EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply_of_isUnit hτ
    u.isUnit]

end TauCeti
