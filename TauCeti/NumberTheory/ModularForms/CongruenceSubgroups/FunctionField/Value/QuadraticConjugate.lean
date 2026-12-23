/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.UnitMatrix
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Galois
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.Conjugate
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Invariants

/-!
# Galois conjugates of values at quadratic points act through multiplication matrices

Let `τ ∈ ℍ` satisfy `τ² + B τ + C = 0` with `B, C ∈ ℤ`, so that `ℤ τ + ℤ` is a lattice with
complex multiplication by the order `ℤ[τ]`, and multiplication by `τ` has the matrix
`!![-B, -C; 1, 0]` in the basis `(τ, 1)`. Let `σ` be a ring endomorphism of `ℂ` fixing `τ` and
`j(τ)`, that is, fixing the field `K(j(τ))`, where `K = ℚ(τ)` is imaginary quadratic; this field is
the ring class field of the order `ℤ[τ]`.

The Fricke function `f_a` is, up to the factor `-2592 / N²`, the Weber function
`g₂ g₃ / (g₂³ - 27 g₃²) · ℘` of `ℤ τ + ℤ` at the `N`-division point `(a₀ τ + a₁) / N`
(`TauCeti.frickeFunction_eq_mul_weierstrassP`). By
`PeriodPair.exists_forall_map_mul_weierstrassP_div_eq`, `σ` acts on these division values through
a matrix `M ∈ GL(2, ℤ/Nℤ)` commuting with the matrix of `τ`, and the matrices commuting with it
are exactly the multiplication matrices of the residue units of `ℤ[τ] / N`
(`QuadraticAlgebra.mem_periodMatrixGroup_iff_commute`). So

`σ(f_a(τ)) = f_{a M}(τ)` for every `a ≠ 0`, with `M ∈ periodMatrixGroup (-C) (-B)`

(`TauCeti.exists_mem_periodMatrixGroup_forall_frickeFunction_apply_eq`). This is the first half
of the main theorem of complex multiplication for division values: the Galois group of `ℂ` over
`K(j(τ))` acts on the Fricke values at `τ` through the abelian group of multiplication matrices.
The second half, which identifies `M` with the Artin symbol of `σ` on the ray class field, is not
proved here.

Where `j(τ) ≠ 0, 1728` the Fricke values determine the action on the values at `τ` of every
function of `F_N` without poles on `ℍ`
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeFunction`), so
the same multiplication matrix `M` gives `σ(F(τ)) = F^M(τ)` for all of them
(`TauCeti.exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_eq`).

## Main results

* `TauCeti.frickeFunction_eq_mul_weierstrassP`: the Fricke function as a Weber function value.
* `TauCeti.exists_mem_periodMatrixGroup_forall_frickeFunction_apply_eq`: `σ` acts on the Fricke
  values at a quadratic point through a multiplication matrix.
* `TauCeti.exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_eq`: the
  same for the values of the functions of `F_N` without poles on `ℍ`, when `j(τ) ≠ 0, 1728`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §§5.1–5.2 and 6.1.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §II.5.
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite OnePoint QuadraticAlgebra Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface UpperHalfPlane
open scoped Matrix MatrixGroups PeriodPair Real

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-- **The Fricke function is a Weber function.** The Fricke function `f_a` at `τ` is `-2592 / N²`
times the value of the Weber function `g₂ g₃ / (g₂³ - 27 g₃²) · ℘` of the lattice `ℤ τ + ℤ` at
the division point `(a₀ τ + a₁) / N`. -/
theorem frickeFunction_eq_mul_weierstrassP (a : Fin 2 → ZMod N) (τ : ℍ) :
    frickeFunction a τ = -2592 / (N : ℂ) ^ 2 *
      (τ.periodPair.g₂ * τ.periodPair.g₃ / (τ.periodPair.g₂ ^ 3 - 27 * τ.periodPair.g₃ ^ 2) *
        ℘[τ.periodPair] (((a 0).val * (τ : ℂ) + (a 1).val) / N)) := by
  have hΔ : τ.periodPair.g₂ ^ 3 - 27 * τ.periodPair.g₃ ^ 2 =
      (2 * π) ^ 12 * _root_.ModularForm.discriminant τ := by
    rw [← PeriodPair.weierstrassCurve_Δ, weierstrassCurve_Δ_periodPair]
  have hI : (2 * π * Complex.I : ℂ) ^ 2 = -(4 * π ^ 2) := by
    rw [mul_pow, Complex.I_sq]
    ring
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hD := _root_.ModularForm.discriminant_ne_zero τ
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [frickeFunction_def, EisensteinSeries.weightedG2_single_apply, hΔ, g₂_periodPair,
    g₃_periodPair, hI]
  field_simp
  ring

/-- **Galois conjugates of Fricke values at a quadratic point.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0`, and let `σ` be a ring endomorphism of `ℂ` fixing `τ` and `j(τ)`. Then `σ` acts
on the values at `τ` of the level-`N` Fricke functions through a multiplication matrix: there is
`M ∈ periodMatrixGroup (-C) (-B)`, the matrix of multiplication by a residue unit of `ℤ[τ] / N` in
the basis `(τ, 1)`, with `σ(f_a(τ)) = f_{a M}(τ)` for every `a ≠ 0`. -/
theorem exists_mem_periodMatrixGroup_forall_frickeFunction_apply_eq {τ : ℍ} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {σ : ℂ →+* ℂ}
    (hj : σ (ModularForm.j τ) = ModularForm.j τ) (hσ : σ τ = τ) :
    ∃ M ∈ periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N),
      ∀ a : Fin 2 → ZMod N, a ≠ 0 →
        σ (frickeFunction a τ) = frickeFunction (a ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) τ := by
  obtain ⟨M, hM, hcomm⟩ := τ.periodPair.exists_forall_map_mul_weierstrassP_div_eq σ N
    (by rw [weierstrassCurve_j_periodPair, hj])
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hM hcomm
  refine ⟨M, ?_, fun a ha ↦ ?_⟩
  · -- `M` commutes with the matrix `!![-B, -C; 1, 0]` of multiplication by `τ`
    rw [mem_periodMatrixGroup_iff_commute]
    convert hcomm (A := !![-B, -C; 1, 0]) hσ
      (by
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        push_cast
        linear_combination hτ)
      (by simp) using 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [frickeFunction_eq_mul_weierstrassP, frickeFunction_eq_mul_weierstrassP, map_mul, hM a ha]
    simp only [map_div₀, map_neg, map_ofNat, map_pow, map_natCast]

/-- **Galois conjugates of values at a quadratic point.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0` and `j(τ) ≠ 0, 1728`, and let `σ` be a ring endomorphism of `ℂ` fixing `τ` and
`j(τ)`. Then there is a multiplication matrix `M ∈ periodMatrixGroup (-C) (-B)` with
`σ(F(τ)) = F^M(τ)` for every `F ∈ F_N` without poles on the upper half-plane. -/
theorem exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_eq
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (h₄ : ModularForm.E₄ τ ≠ 0)
    (h₆ : ModularForm.E₆ τ ≠ 0) {σ : ℂ →+* ℂ}
    (hj : σ (ModularForm.j τ) = ModularForm.j τ) (hσ : σ τ = τ) :
    ∃ M ∈ periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N),
      ∀ F : modularFunctionField N,
        (∀ τ' : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ')) ≠ ∞) → ∀ z : ℂ,
        (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
            (ofQuotient (Quotient.mk _ τ)) = z →
          (unop (modularFunctionFieldGLAction N M) F :
              MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
              (ofQuotient (Quotient.mk _ τ)) = σ z := by
  obtain ⟨M, hM, hfricke⟩ :=
    exists_mem_periodMatrixGroup_forall_frickeFunction_apply_eq (N := N) hτ hj hσ
  exact ⟨M, hM, fun F hF z hz ↦
    unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeFunction h₄ h₆ hj
      hfricke hF hz⟩

end TauCeti
