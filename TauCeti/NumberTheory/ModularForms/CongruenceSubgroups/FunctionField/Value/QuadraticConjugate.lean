/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.UnitMatrix
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Galois
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.Conjugate
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.Stabilizer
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
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeFunction`).

At `j(τ) = 1728` and `j(τ) = 0` every Fricke value at `τ` vanishes, and the regularized products
`f_a f_b / (j - 1728)` and `f_a f_b f_c / j` (`TauCeti.frickePairFunction`,
`TauCeti.frickeTripleFunction`) take their place. Up to the rational factors `144` and `-13824`
they are products of the rescaled division values `℘(z_a) / c²`, where `c⁴ = g₂` (respectively
`c⁶ = g₃`) rescales `ℤ τ + ℤ` to the lattice with `g₂ = 1, g₃ = 0` (respectively `g₂ = 0, g₃ = 1`).
Since `σ` fixes these invariants, `PeriodPair.exists_forall_map_weierstrassP_div_eq` gives a
multiplication matrix `M` through which `σ` acts on the rescaled division values, hence on the
regularized products. These products
determine the action on all values at `τ` up to the actual units of the order, which act
trivially (`TauCeti.forall_frickePairFunction_vecMul_apply_eq_iff`,
`TauCeti.forall_frickeTripleFunction_vecMul_apply_eq_iff`), so the action of `σ` on values at `τ`
is again that of `M`
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickePairFunction`,
`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeTripleFunction`).
The regularized squares and cubes alone would not do: at `τ = i` and level `3`, the complex
conjugation of `ℤ[i] / 3` preserves every square of a division value without being a unit.

Together, at every quadratic point the same multiplication matrix `M` gives `σ(F(τ)) = F^M(τ)`
for every function of `F_N` without poles on `ℍ`, by
`TauCeti.exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`.

## Main results

* `TauCeti.exists_mem_periodMatrixGroup_forall_frickeFunction_apply_eq`: `σ` acts on the Fricke
  values at a quadratic point through a multiplication matrix.
* `unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickePairFunction` and
  `unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeTripleFunction`
  (in `TauCeti`): at `j(τ) = 1728` and `j(τ) = 0` the regularized products determine the action
  on all values.
* `exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`
  (in `TauCeti`): `σ` acts on the values of the functions of `F_N` without poles on `ℍ` through a
  multiplication matrix, at every quadratic point.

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

/-! ### The exceptional points `j(τ) = 0, 1728` -/

/-- Let `σ` be a ring endomorphism of `ℂ` fixing `τ`, and let `c ∈ ℂˣ` be such that `σ` fixes the
invariants `g₂`, `g₃` of the rescaled lattice `c (ℤ τ + ℤ)`. Then `σ` acts on the rescaled
division values `℘(z_a) / c²` at `τ` through a multiplication matrix. -/
private theorem exists_mem_periodMatrixGroup_forall_map_weightedG2_div_eq {τ : ℍ} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {σ : ℂ →+* ℂ} (hσ : σ τ = τ) (c : ℂˣ)
    (h₂ : σ (c • τ.periodPair).g₂ = (c • τ.periodPair).g₂)
    (h₃ : σ (c • τ.periodPair).g₃ = (c • τ.periodPair).g₃) :
    ∃ M ∈ periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N),
      ∀ a : Fin 2 → ZMod N, a ≠ 0 →
        σ (EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / (c : ℂ) ^ 2) =
          EisensteinSeries.weightedG2
            (Pi.single (a ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)) τ / (c : ℂ) ^ 2 := by
  obtain ⟨M, hM, hcomm⟩ := (c • τ.periodPair).exists_forall_map_weierstrassP_div_eq σ N h₂ h₃
  simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, periodPair_ω₁, periodPair_ω₂,
    mul_one] at hM hcomm
  refine ⟨M, ?_, fun a ha ↦ ?_⟩
  · -- `M` commutes with the matrix `!![-B, -C; 1, 0]` of multiplication by `τ`
    rw [mem_periodMatrixGroup_iff_commute]
    convert hcomm (A := !![-B, -C; 1, 0]) hσ
      (by
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        push_cast
        linear_combination (c : ℂ) * hτ)
      (by simp [mul_comm]) using 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have e (x y : ℂ) : (x * ((c : ℂ) * τ) + y * c) / N = c * ((x * τ + y) / N) := by ring
    have h := (hM a ha).1
    rw [e, e, PeriodPair.weierstrassP_smul, PeriodPair.weierstrassP_smul] at h
    rw [EisensteinSeries.weightedG2_single_apply, EisensteinSeries.weightedG2_single_apply,
      mul_div_assoc, mul_div_assoc, map_mul, h]
    simp

/-- At `j(τ) = 1728`, with `c⁴ = g₂(ℤ τ + ℤ)`, the regularized product `f_a f_b / (j - 1728)` at
`τ` is `144` times the product of the rescaled division values `℘(z_a) / (N c)²`. -/
private theorem frickePairFunction_eq_of_E₆_eq_zero {τ : ℍ} (h₆ : ModularForm.E₆ τ = 0)
    {c : ℂ} (hc : c ^ 4 = τ.periodPair.g₂) (a b : Fin 2 → ZMod N) :
    frickePairFunction a b τ =
      144 * (EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / c ^ 2) *
        (EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ / c ^ 2) := by
  have hΔ := _root_.ModularForm.discriminant_ne_zero τ
  have hj := (ModularForm.j_eq_1728_iff τ).mpr h₆
  rw [ModularForm.j_apply, div_eq_iff hΔ] at hj
  have h₄ : ModularForm.E₄ τ ≠ 0 := fun h₄ ↦ hΔ (by simpa [h₄] using hj.symm)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [UpperHalfPlane.g₂_periodPair] at hc
  rw [frickePairFunction_def, mul_pow, Complex.I_pow_four,
    show 144 * (EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / c ^ 2) *
        (EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ / c ^ 2) =
      144 * (EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ *
        EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ) / c ^ 4 by ring, hc]
  field_simp
  linear_combination ((4 : ℂ) * EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ *
    EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ) * hj

/-- At `j(τ) = 0`, with `c⁶ = g₃(ℤ τ + ℤ)`, the regularized product `f_a f_b f_c / j` at `τ` is
`-13824` times the product of the rescaled division values `℘(z_a) / (N c)²`. -/
private theorem frickeTripleFunction_eq_of_E₄_eq_zero {τ : ℍ} (h₄ : ModularForm.E₄ τ = 0)
    {c : ℂ} (hc : c ^ 6 = τ.periodPair.g₃) (a b d : Fin 2 → ZMod N) :
    frickeTripleFunction a b d τ =
      -13824 * (EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / c ^ 2) *
        (EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ / c ^ 2) *
          (EisensteinSeries.weightedG2 (Pi.single d (1 : ℂ)) τ / c ^ 2) := by
  have hΔ := _root_.ModularForm.discriminant_ne_zero τ
  have hj := ModularForm.j_sub_1728 τ
  rw [(ModularForm.j_eq_zero_iff τ).mpr h₄, eq_div_iff hΔ] at hj
  have h₆ : ModularForm.E₆ τ ≠ 0 := fun h₆ ↦ hΔ (by simpa [h₆] using hj)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [UpperHalfPlane.g₃_periodPair] at hc
  rw [frickeTripleFunction_def, mul_pow, hI,
    show -13824 * (EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / c ^ 2) *
        (EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ / c ^ 2) *
          (EisensteinSeries.weightedG2 (Pi.single d (1 : ℂ)) τ / c ^ 2) =
      -13824 * (EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ *
        EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ *
          EisensteinSeries.weightedG2 (Pi.single d (1 : ℂ)) τ) / c ^ 6 by ring, hc]
  field_simp
  linear_combination (8 * EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ *
    EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ *
      EisensteinSeries.weightedG2 (Pi.single d (1 : ℂ)) τ *
        (ModularForm.E₆ τ ^ 2 - 1728 * _root_.ModularForm.discriminant τ)) * hj

/-- **Galois conjugates of the regularized products at `j = 1728`.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0` and `j(τ) = 1728`, that is `E₆(τ) = 0`, and let `σ` be a ring endomorphism of
`ℂ` fixing `τ`. Then there is a multiplication matrix `M ∈ periodMatrixGroup (-C) (-B)` with
`σ((f_a f_b / (j - 1728))(τ)) = (f_{a M} f_{b M} / (j - 1728))(τ)` for all nonzero `a`, `b`. -/
private theorem exists_mem_periodMatrixGroup_forall_frickePairFunction_apply_eq {τ : ℍ}
    {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (h₆ : ModularForm.E₆ τ = 0) {σ : ℂ →+* ℂ}
    (hσ : σ τ = τ) :
    ∃ M ∈ periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N),
      ∀ a b : Fin 2 → ZMod N, a ≠ 0 → b ≠ 0 →
        σ (frickePairFunction a b τ) =
          frickePairFunction (a ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)))
            (b ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) τ := by
  -- Rescale `ℤ τ + ℤ` to the lattice with `g₂ = 1` and `g₃ = 0`, whose invariants `σ` fixes.
  have hg₂ : τ.periodPair.g₂ ≠ 0 := by
    have hΔ := _root_.ModularForm.discriminant_ne_zero τ
    have hj := (ModularForm.j_eq_1728_iff τ).mpr h₆
    rw [ModularForm.j_apply, div_eq_iff hΔ] at hj
    rw [UpperHalfPlane.g₂_periodPair]
    refine mul_ne_zero (by simp [Real.pi_ne_zero]) fun h₄ ↦ hΔ ?_
    simpa [h₄] using hj.symm
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq τ.periodPair.g₂ (n := 4) (by norm_num)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hg₂ (by rw [← hc, zero_pow four_ne_zero])
  obtain ⟨M, hM, hval⟩ := exists_mem_periodMatrixGroup_forall_map_weightedG2_div_eq (N := N) hτ hσ
    (Units.mk0 c hc0)
    (by rw [PeriodPair.g₂_smul, Units.val_mk0, hc, div_self hg₂, map_one])
    (by rw [PeriodPair.g₃_smul, UpperHalfPlane.g₃_periodPair, h₆, mul_zero, zero_div, map_zero])
  simp only [Units.val_mk0] at hval
  refine ⟨M, hM, fun a b ha hb ↦ ?_⟩
  rw [frickePairFunction_eq_of_E₆_eq_zero h₆ hc, frickePairFunction_eq_of_E₆_eq_zero h₆ hc,
    map_mul, map_mul, map_ofNat, hval a ha, hval b hb]

/-- **Galois conjugates of the regularized products at `j = 0`.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0` and `j(τ) = 0`, that is `E₄(τ) = 0`, and let `σ` be a ring endomorphism of `ℂ`
fixing `τ`. Then there is a multiplication matrix `M ∈ periodMatrixGroup (-C) (-B)` with
`σ((f_a f_b f_c / j)(τ)) = (f_{a M} f_{b M} f_{c M} / j)(τ)` for all nonzero `a`, `b`, `c`. -/
private theorem exists_mem_periodMatrixGroup_forall_frickeTripleFunction_apply_eq {τ : ℍ}
    {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (h₄ : ModularForm.E₄ τ = 0) {σ : ℂ →+* ℂ}
    (hσ : σ τ = τ) :
    ∃ M ∈ periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N),
      ∀ a b c : Fin 2 → ZMod N, a ≠ 0 → b ≠ 0 → c ≠ 0 →
        σ (frickeTripleFunction a b c τ) =
          frickeTripleFunction (a ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)))
            (b ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)))
            (c ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) τ := by
  -- Rescale `ℤ τ + ℤ` to the lattice with `g₂ = 0` and `g₃ = 1`, whose invariants `σ` fixes.
  have hg₃ : τ.periodPair.g₃ ≠ 0 := by
    have hΔ := _root_.ModularForm.discriminant_ne_zero τ
    have hj := ModularForm.j_sub_1728 τ
    rw [(ModularForm.j_eq_zero_iff τ).mpr h₄, eq_div_iff hΔ] at hj
    rw [UpperHalfPlane.g₃_periodPair]
    refine mul_ne_zero (by simp [Real.pi_ne_zero]) fun h₆ ↦ hΔ ?_
    simpa [h₆] using hj
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq τ.periodPair.g₃ (n := 6) (by norm_num)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hg₃ (by rw [← hd, zero_pow (by norm_num)])
  obtain ⟨M, hM, hval⟩ := exists_mem_periodMatrixGroup_forall_map_weightedG2_div_eq (N := N) hτ hσ
    (Units.mk0 d hd0)
    (by rw [PeriodPair.g₂_smul, UpperHalfPlane.g₂_periodPair, h₄, mul_zero, zero_div, map_zero])
    (by rw [PeriodPair.g₃_smul, Units.val_mk0, hd, div_self hg₃, map_one])
  simp only [Units.val_mk0] at hval
  refine ⟨M, hM, fun a b c ha hb hc ↦ ?_⟩
  rw [frickeTripleFunction_eq_of_E₄_eq_zero h₄ hd, frickeTripleFunction_eq_of_E₄_eq_zero h₄ hd,
    map_mul, map_mul, map_mul, map_neg, map_ofNat, hval a ha, hval b hb, hval c hc]

omit [NeZero N] in
/-- The inverse of an invertible matrix sends nonzero rows to nonzero rows. -/
private theorem vecMul_inv_ne_zero {M : GL (Fin 2) (ZMod N)} {a : Fin 2 → ZMod N}
    (ha : a ≠ 0) : a ᵥ* ((M⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) ≠ 0 := by
  intro h0
  apply ha
  simpa [Matrix.vecMul_vecMul] using congrArg (· ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) h0

/-- **Reduction of the value law to a unit comparison.** Let `σ` be a ring endomorphism of `ℂ`
fixing `j(τ)`, and let `M ∈ GL(2, ℤ/Nℤ)`. Suppose that every `γ` through which `σ` acts on the
values at `τ` (as given by
`TauCeti.exists_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`) differs from `M` by
the reduction `U = M⁻¹ γ` of a unit of the order. Then `σ(F(τ)) = F^M(τ)` for every `F ∈ F_N`
without poles on the upper half-plane, since `U` fixes the values at `τ`. -/
private theorem unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_exists_unit
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {σ : ℂ →+* ℂ}
    (hσ : σ (ModularForm.j τ) = ModularForm.j τ) {M : GL (Fin 2) (ZMod N)}
    (hM : ∀ γ : GL (Fin 2) (ZMod N), (∀ F : modularFunctionField N,
        (∀ τ' : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ')) ≠ ∞) → ∀ z : ℂ,
        (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
            (ofQuotient (Quotient.mk _ τ)) = z →
          (unop (modularFunctionFieldGLAction N γ) F :
              MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
              (ofQuotient (Quotient.mk _ τ)) = σ z) →
      ∃ U ∈ unitPeriodMatrixSubgroup (-C) (-B) N, (U : GL (Fin 2) (ZMod N)) = M⁻¹ * γ)
    {F : modularFunctionField N}
    (hF : ∀ τ' : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ')) ≠ ∞) {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = σ z := by
  obtain ⟨γ, -, hγ⟩ := exists_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
    (N := N) hσ
  obtain ⟨U, hU, hUγ⟩ := hM γ hγ
  -- `F^γ = (F^M)^U`, and `U` fixes the value at `τ`.
  rw [← hγ F hF z hz, ← eq_inv_mul_iff_mul_eq.mp hUγ, map_mul, unop_mul, RingAut.mul_apply,
    modularFunctionFieldGLAction_apply_ofQuotient_of_mem_unitPeriodMatrixSubgroup hτ hU]

/-- **The value law at `j = 1728` follows from the regularized products.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0` and `j(τ) = 1728`, where every Fricke value vanishes, let `σ` be a ring
endomorphism of `ℂ`, and let `M ∈ GL(2, ℤ/Nℤ)` satisfy
`σ((f_a f_b / (j - 1728))(τ)) = (f_{a M} f_{b M} / (j - 1728))(τ)` for all nonzero `a`, `b`. Then
`σ(F(τ)) = F^M(τ)` for every `F ∈ F_N` without poles on the upper half-plane. -/
theorem unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickePairFunction
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (h₆ : ModularForm.E₆ τ = 0)
    {σ : ℂ →+* ℂ} {M : GL (Fin 2) (ZMod N)}
    (hM : ∀ a b : Fin 2 → ZMod N, a ≠ 0 → b ≠ 0 →
      σ (frickePairFunction a b τ) =
        frickePairFunction (a ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)))
          (b ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    {F : modularFunctionField N}
    (hF : ∀ τ' : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ')) ≠ ∞) {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = σ z := by
  refine unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_exists_unit hτ
    (by rw [(ModularForm.j_eq_1728_iff τ).mpr h₆, map_ofNat]) (fun γ hγ ↦ ?_) hF hz
  -- `M⁻¹ γ` fixes the regularized products, so it is the reduction of a unit.
  refine (forall_frickePairFunction_vecMul_apply_eq_iff hτ h₆ (M⁻¹ * γ)).mp fun a b ha hb ↦ ?_
  set m : Matrix (Fin 2) (Fin 2) (ZMod N) :=
    ((M⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) with hm
  have hpair := hγ (frickePairModularFunction (a ᵥ* m) (b ᵥ* m)) (fun τ' ↦ by simp)
    (frickePairFunction (a ᵥ* m) (b ᵥ* m) τ) (by simp)
  simp only [unop_modularFunctionFieldGLAction_frickePairModularFunction,
    coe_frickePairModularFunction, frickePairMeromorphicFunction_ofQuotient_mk,
    OnePoint.coe_eq_coe, hM _ _ (vecMul_inv_ne_zero ha) (vecMul_inv_ne_zero hb),
    Matrix.vecMul_vecMul, hm, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.vecMul_one] at hpair
  exact hpair

/-- **The value law at `j = 0` follows from the regularized products.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0` and `j(τ) = 0`, where every Fricke value vanishes, let `σ` be a ring
endomorphism of `ℂ`, and let `M ∈ GL(2, ℤ/Nℤ)` satisfy
`σ((f_a f_b f_c / j)(τ)) = (f_{a M} f_{b M} f_{c M} / j)(τ)` for all nonzero `a`, `b`, `c`. Then
`σ(F(τ)) = F^M(τ)` for every `F ∈ F_N` without poles on the upper half-plane. -/
theorem unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeTripleFunction
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (h₄ : ModularForm.E₄ τ = 0)
    {σ : ℂ →+* ℂ} {M : GL (Fin 2) (ZMod N)}
    (hM : ∀ a b c : Fin 2 → ZMod N, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      σ (frickeTripleFunction a b c τ) =
        frickeTripleFunction (a ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)))
          (b ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)))
          (c ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    {F : modularFunctionField N}
    (hF : ∀ τ' : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ')) ≠ ∞) {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = σ z := by
  refine unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_exists_unit hτ
    (by rw [(ModularForm.j_eq_zero_iff τ).mpr h₄, map_zero]) (fun γ hγ ↦ ?_) hF hz
  -- `M⁻¹ γ` fixes the regularized products, so it is the reduction of a unit.
  refine (forall_frickeTripleFunction_vecMul_apply_eq_iff hτ h₄ (M⁻¹ * γ)).mp
    fun a b c ha hb hc ↦ ?_
  set m : Matrix (Fin 2) (Fin 2) (ZMod N) :=
    ((M⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) with hm
  have htriple := hγ (frickeTripleModularFunction (a ᵥ* m) (b ᵥ* m) (c ᵥ* m))
    (fun τ' ↦ by simp) (frickeTripleFunction (a ᵥ* m) (b ᵥ* m) (c ᵥ* m) τ) (by simp)
  simp only [unop_modularFunctionFieldGLAction_frickeTripleModularFunction,
    coe_frickeTripleModularFunction, frickeTripleMeromorphicFunction_ofQuotient_mk,
    OnePoint.coe_eq_coe, hM _ _ _ (vecMul_inv_ne_zero ha) (vecMul_inv_ne_zero hb)
      (vecMul_inv_ne_zero hc),
    Matrix.vecMul_vecMul, hm, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.vecMul_one] at htriple
  exact htriple

/-! ### All quadratic points -/

/-- **Galois conjugates of values at a quadratic point.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0`, and let `σ` be a ring endomorphism of `ℂ` fixing `τ` and `j(τ)`. Then there is
a multiplication matrix `M ∈ periodMatrixGroup (-C) (-B)` with `σ(F(τ)) = F^M(τ)` for every
`F ∈ F_N` without poles on the upper half-plane. Where `j(τ) ≠ 0, 1728` the Fricke values determine
`M`; at `j(τ) = 1728` and `j(τ) = 0`, where they all vanish, the regularized products
`f_a f_b / (j - 1728)` and `f_a f_b f_c / j` do. -/
theorem exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {σ : ℂ →+* ℂ}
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
  by_cases h₆ : ModularForm.E₆ τ = 0
  · obtain ⟨M, hM, hpair⟩ :=
      exists_mem_periodMatrixGroup_forall_frickePairFunction_apply_eq (N := N) hτ h₆ hσ
    exact ⟨M, hM, fun F hF z hz ↦
      unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickePairFunction hτ h₆
        hpair hF hz⟩
  by_cases h₄ : ModularForm.E₄ τ = 0
  · obtain ⟨M, hM, htriple⟩ :=
      exists_mem_periodMatrixGroup_forall_frickeTripleFunction_apply_eq (N := N) hτ h₄ hσ
    exact ⟨M, hM, fun F hF z hz ↦
      unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeTripleFunction hτ h₄
        htriple hF hz⟩
  obtain ⟨M, hM, hfricke⟩ :=
    exists_mem_periodMatrixGroup_forall_frickeFunction_apply_eq (N := N) hτ hj hσ
  exact ⟨M, hM, fun F hF z hz ↦
    unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeFunction h₄ h₆ hj
      hfricke hF hz⟩

end TauCeti
