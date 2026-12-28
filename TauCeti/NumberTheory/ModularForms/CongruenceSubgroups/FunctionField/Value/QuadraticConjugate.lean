/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Galois
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.Conjugate
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Invariants
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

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
function of `F_N` finite at `τ`
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeFunction`).

At `j(τ) = 1728` and `j(τ) = 0` every Fricke value at `τ` vanishes, and the regularized products
`f_a f_b / (j - 1728)` and `f_a f_b f_c / j` (`TauCeti.frickePairFunction`,
`TauCeti.frickeTripleFunction`) take their place. Up to the rational factors `144` and `-13824`
they are products of the rescaled division values `℘(z_a) / (N c)²`
(`TauCeti.frickePairFunction_eq_of_E₆_eq_zero`, `TauCeti.frickeTripleFunction_eq_of_E₄_eq_zero`),
where `z_a = (a₀ τ + a₁) / N` and `c⁴ = g₂` (respectively
`c⁶ = g₃`) rescales `ℤ τ + ℤ` to the lattice with `g₂ = 1, g₃ = 0` (respectively `g₂ = 0, g₃ = 1`).
Since `σ` fixes these invariants, `PeriodPair.exists_forall_map_weierstrassP_div_eq` gives a
multiplication matrix `M` through which `σ` acts on the rescaled division values, hence on the
regularized products. These products (at `j(τ) = 0`, already those of the form `f_a f_b² / j`)
determine the action on the values at `τ` of the functions of `F_N` finite at `τ` up to the
actual units of the order, which act trivially
(`TauCeti.forall_frickePairFunction_vecMul_apply_eq_iff`,
`TauCeti.forall_frickeTripleFunction_vecMul_apply_eq_iff`), so the action of `σ` on these values is
again that of `M`
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickePairFunction`,
`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeTripleFunction`).
The regularized squares and cubes alone would not do: at `τ = i` and level `3`, the complex
conjugation of `ℤ[i] / 3` preserves every square of a division value without being a unit.

Together, at every `τ ∈ ℍ` with `τ² + B τ + C = 0` for some `B, C ∈ ℤ`, that is at every
quadratic algebraic integer in `ℍ`, the same multiplication matrix `M` gives `σ(F(τ)) = F^M(τ)`
for every function of `F_N` finite at `τ`, by
`TauCeti.exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`.

## Main results

* `TauCeti.exists_mem_periodMatrixGroup_forall_frickeFunction_apply_eq`: `σ` acts on the Fricke
  values at a quadratic algebraic integer `τ ∈ ℍ` through a multiplication matrix.
* `unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickePairFunction` and
  `unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeTripleFunction`
  (in `TauCeti`): at `j(τ) = 1728` and `j(τ) = 0` the regularized products determine the action
  on the values of the functions of `F_N` finite at `τ`.
* `exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`
  (in `TauCeti`): `σ` acts on the values of the functions of `F_N` finite at `τ` through a
  multiplication matrix, at every quadratic algebraic integer `τ ∈ ℍ`.
* `map_map_eq_map_map_of_apply_ofQuotient_eq` (in `TauCeti`): any two such `σ` commute on the
  values at `τ` of the functions of `F_N` finite at `τ`, since multiplication matrices
  commute.
* `map_finprod_eq_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq` (in `TauCeti`): `σ`
  fixes the product of the values at `τ` of the conjugates `F^M` over all multiplication
  matrices `M`.
* `finprod_mem_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq` (in `TauCeti`): hence
  this product lies in every subfield of `ℂ` containing `τ` and `j(τ)`.
* `mem_of_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq` (in `TauCeti`): a value
  `F(τ)` that every conjugate `F^M` by a multiplication matrix also takes at `τ` lies in every
  subfield of `ℂ` containing `τ` and `j(τ)`.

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
open scoped IsMulCommutative Matrix MatrixGroups PeriodPair Real

namespace TauCeti

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Let `σ` be a ring endomorphism of `ℂ` fixing `τ`, where `τ² + B τ + C = 0`, and let `L` be the
lattice `c (ℤ τ + ℤ)`, with basis `(c τ, c)`. A matrix `M ∈ GL(2, ℤ/Nℤ)` commuting with the
reduction of the integral matrix of every multiplication by a `σ`-fixed complex number preserving
`L`, as produced by `PeriodPair.exists_forall_map_weierstrassP_div_eq`, is a multiplication matrix:
it commutes with the matrix `!![-B, -C; 1, 0]` of multiplication by `τ`. -/
private theorem mem_periodMatrixGroup_of_forall_commute {τ : ℍ} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {σ : ℂ →+* ℂ} (hσ : σ τ = τ) {L : PeriodPair} {c : ℂ}
    (h₁ : L.ω₁ = c * τ) (h₂ : L.ω₂ = c) {M : GL (Fin 2) (ZMod N)}
    (hcomm : ∀ {α : ℂ} {A : Matrix (Fin 2) (Fin 2) ℤ}, σ α = α →
      α * L.ω₁ = A 0 0 * L.ω₁ + A 0 1 * L.ω₂ → α * L.ω₂ = A 1 0 * L.ω₁ + A 1 1 * L.ω₂ →
        Commute (M : Matrix (Fin 2) (Fin 2) (ZMod N)) (A.map (Int.castRingHom (ZMod N)))) :
    M ∈ periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N) := by
  rw [mem_periodMatrixGroup_iff_commute]
  convert hcomm (A := !![-B, -C; 1, 0]) hσ
    (by
      rw [h₁, h₂]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination c * hτ)
    (by rw [h₁, h₂]; simp [mul_comm]) using 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp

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
  refine ⟨M, mem_periodMatrixGroup_of_forall_commute hτ hσ (c := 1) (by simp) (by simp) hcomm,
    fun a ha ↦ ?_⟩
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hM
  · rw [frickeFunction_eq_mul_weierstrassP, frickeFunction_eq_mul_weierstrassP, map_mul, hM a ha]
    simp only [map_div₀, map_neg, map_ofNat, map_pow, map_natCast]

/-! ### The exceptional points `j(τ) = 0, 1728` -/

/-- Let `σ` be a ring endomorphism of `ℂ` fixing `τ`, and let `c ∈ ℂˣ` be such that `σ` fixes the
invariants `g₂`, `g₃` of the rescaled lattice `c (ℤ τ + ℤ)`. Then `σ` acts on the rescaled
division values `℘(z_a) / (N c)²` at `τ` through a multiplication matrix. -/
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
  refine ⟨M, mem_periodMatrixGroup_of_forall_commute hτ hσ (c := c) (by simp [mul_comm])
    (by simp) hcomm, fun a ha ↦ ?_⟩
  simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, periodPair_ω₁, periodPair_ω₂,
    mul_one] at hM
  · have e (x y : ℂ) : (x * ((c : ℂ) * τ) + y * c) / N = c * ((x * τ + y) / N) := by ring
    have h := (hM a ha).1
    rw [e, e, PeriodPair.weierstrassP_smul, PeriodPair.weierstrassP_smul] at h
    rw [EisensteinSeries.weightedG2_single_apply, EisensteinSeries.weightedG2_single_apply,
      mul_div_assoc, mul_div_assoc, map_mul, h]
    simp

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
    rw [UpperHalfPlane.g₂_periodPair]
    exact mul_ne_zero (by simp [Real.pi_ne_zero]) (ModularForm.E₄_ne_zero_of_E₆_eq_zero h₆)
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
    rw [UpperHalfPlane.g₃_periodPair]
    exact mul_ne_zero (by simp [Real.pi_ne_zero]) (ModularForm.E₆_ne_zero_of_E₄_eq_zero h₄)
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

/-- **Reduction of the value law to a unit comparison.** Let `σ` be a ring endomorphism of `ℂ`
fixing `j(τ)`, and let `M ∈ GL(2, ℤ/Nℤ)`. Suppose that every `γ` through which `σ` acts on the
values at `τ` (as given by
`TauCeti.exists_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`) differs from `M` by
the reduction `U = M⁻¹ γ` of a unit of the order. Then `σ(F(τ)) = F^M(τ)` for every `F ∈ F_N`
finite at `τ`, since `U` fixes the values at `τ`. -/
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
    {F : modularFunctionField N} {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = σ z := by
  obtain ⟨γ, -, hγ⟩ := exists_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
    (N := N) hσ
  obtain ⟨U, hU, hUγ⟩ := hM γ fun F _ ↦ hγ F
  -- `F^γ = (F^M)^U`, and `U` fixes the value at `τ`.
  rw [← hγ F z hz, ← eq_inv_mul_iff_mul_eq.mp hUγ, map_mul, unop_mul, RingAut.mul_apply,
    modularFunctionFieldGLAction_apply_ofQuotient_of_mem_unitPeriodMatrixSubgroup hτ hU]

/-- **The value law at `j = 1728` follows from the regularized products.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0` and `j(τ) = 1728`, where every Fricke value vanishes, let `σ` be a ring
endomorphism of `ℂ`, and let `M ∈ GL(2, ℤ/Nℤ)` satisfy
`σ((f_a f_b / (j - 1728))(τ)) = (f_{a M} f_{b M} / (j - 1728))(τ)` for all nonzero `a`, `b`. Then
`σ(F(τ)) = F^M(τ)` for every `F ∈ F_N` finite at `τ`. -/
theorem unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickePairFunction
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (h₆ : ModularForm.E₆ τ = 0)
    {σ : ℂ →+* ℂ} {M : GL (Fin 2) (ZMod N)}
    (hM : ∀ a b : Fin 2 → ZMod N, a ≠ 0 → b ≠ 0 →
      σ (frickePairFunction a b τ) =
        frickePairFunction (a ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)))
          (b ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    {F : modularFunctionField N} {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = σ z := by
  refine unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_exists_unit hτ
    (by rw [(ModularForm.j_eq_1728_iff τ).mpr h₆, map_ofNat]) (fun γ hγ ↦ ?_) hz
  -- `M⁻¹ γ` fixes the regularized products, so it is the reduction of a unit.
  exact (forall_frickePairFunction_vecMul_apply_eq_iff hτ h₆ (M⁻¹ * γ)).mp fun a b ha hb ↦
    apply_vecMul_inv_mul_eq_of_forall_map_apply_eq hγ frickePairModularFunction
      frickePairFunction (by simp) unop_modularFunctionFieldGLAction_frickePairModularFunction
      hM ha hb

/-- **The value law at `j = 0` follows from the regularized products.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0` and `j(τ) = 0`, where every Fricke value vanishes, let `σ` be a ring
endomorphism of `ℂ`, and let `M ∈ GL(2, ℤ/Nℤ)` satisfy
`σ((f_a f_b² / j)(τ)) = (f_{a M} f_{b M}² / j)(τ)` for all nonzero `a`, `b`. Then
`σ(F(τ)) = F^M(τ)` for every `F ∈ F_N` finite at `τ`. -/
theorem unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeTripleFunction
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (h₄ : ModularForm.E₄ τ = 0)
    {σ : ℂ →+* ℂ} {M : GL (Fin 2) (ZMod N)}
    (hM : ∀ a b : Fin 2 → ZMod N, a ≠ 0 → b ≠ 0 →
      σ (frickeTripleFunction a b b τ) =
        frickeTripleFunction (a ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)))
          (b ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)))
          (b ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    {F : modularFunctionField N} {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = σ z := by
  refine unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_exists_unit hτ
    (by rw [(ModularForm.j_eq_zero_iff τ).mpr h₄, map_zero]) (fun γ hγ ↦ ?_) hz
  -- `M⁻¹ γ` fixes the regularized products, so it is the reduction of a unit.
  exact (forall_frickeTripleFunction_vecMul_apply_eq_iff hτ h₄ (M⁻¹ * γ)).mp fun a b ha hb ↦
    apply_vecMul_inv_mul_eq_of_forall_map_apply_eq hγ (fun a b ↦ frickeTripleModularFunction a b b)
      (fun a b ↦ frickeTripleFunction a b b) (by simp) (fun g a b ↦ by simp) hM ha hb

/-! ### All quadratic algebraic integers in `ℍ` -/

/-- **Galois conjugates of values at a quadratic point.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0`, and let `σ` be a ring endomorphism of `ℂ` fixing `τ` and `j(τ)`. Then there is
a multiplication matrix `M ∈ periodMatrixGroup (-C) (-B)` with `σ(F(τ)) = F^M(τ)` for every
`F ∈ F_N` finite at `τ`. Where `j(τ) ≠ 0, 1728` the Fricke values determine
this action of `M` on values; at `j(τ) = 1728` and `j(τ) = 0`, where they all vanish, the
regularized products `f_a f_b / (j - 1728)` and `f_a f_b² / j` do. The matrix `M` itself is only
determined up to the reductions of the units of the order, which act trivially on values. -/
theorem exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {σ : ℂ →+* ℂ}
    (hj : σ (ModularForm.j τ) = ModularForm.j τ) (hσ : σ τ = τ) :
    ∃ M ∈ periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N),
      ∀ F : modularFunctionField N, ∀ z : ℂ,
        (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
            (ofQuotient (Quotient.mk _ τ)) = z →
          (unop (modularFunctionFieldGLAction N M) F :
              MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
              (ofQuotient (Quotient.mk _ τ)) = σ z := by
  by_cases h₆ : ModularForm.E₆ τ = 0
  · obtain ⟨M, hM, hpair⟩ :=
      exists_mem_periodMatrixGroup_forall_frickePairFunction_apply_eq (N := N) hτ h₆ hσ
    exact ⟨M, hM, fun F z hz ↦
      unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickePairFunction hτ h₆
        hpair hz⟩
  by_cases h₄ : ModularForm.E₄ τ = 0
  · obtain ⟨M, hM, htriple⟩ :=
      exists_mem_periodMatrixGroup_forall_frickeTripleFunction_apply_eq (N := N) hτ h₄ hσ
    exact ⟨M, hM, fun F z hz ↦
      unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeTripleFunction hτ h₄
        (fun a b ha hb ↦ htriple a b b ha hb hb) hz⟩
  obtain ⟨M, hM, hfricke⟩ :=
    exists_mem_periodMatrixGroup_forall_frickeFunction_apply_eq (N := N) hτ hj hσ
  exact ⟨M, hM, fun F z hz ↦
    unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeFunction h₄ h₆ hj
      hfricke hz⟩

/-- **Galois conjugates commute on values at a quadratic point.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0`, and let `σ` and `ρ` be ring endomorphisms of `ℂ` fixing `τ` and `j(τ)`. Then
`σ(ρ(F(τ))) = ρ(σ(F(τ)))` for every `F ∈ F_N` finite at `τ`: both act on
these values through multiplication matrices, by
`exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`, and
the group of multiplication matrices is commutative. -/
theorem map_map_eq_map_map_of_apply_ofQuotient_eq {τ : ℍ} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {σ ρ : ℂ →+* ℂ}
    (hσj : σ (ModularForm.j τ) = ModularForm.j τ) (hστ : σ τ = τ)
    (hρj : ρ (ModularForm.j τ) = ModularForm.j τ) (hρτ : ρ τ = τ)
    (F : modularFunctionField N) {z : ℂ} (hz : (F : MeromorphicFunction
      ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z) : σ (ρ z) = ρ (σ z) := by
  obtain ⟨M, hM, hlaw⟩ :=
    exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
      (N := N) hτ hσj hστ
  obtain ⟨P, hP, hplaw⟩ :=
    exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
      (N := N) hτ hρj hρτ
  have hcomm : M * P = P * M :=
    congrArg Subtype.val (Commute.all
      (⟨M, hM⟩ : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N)) ⟨P, hP⟩).eq
  have h₁ := hlaw _ _ (hplaw F z hz)
  have h₂ := hplaw _ _ (hlaw F z hz)
  have hfun := congrArg (fun g ↦ unop (modularFunctionFieldGLAction N g) F) hcomm
  simp only [map_mul, unop_mul, RingAut.mul_apply] at hfun
  rw [← hfun] at h₁
  exact OnePoint.coe_injective (h₁.symm.trans h₂)

/-! ### Products over the multiplication matrices -/

/-- **Galois conjugates fix the products over the multiplication matrices.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0`, let `σ` be a ring endomorphism of `ℂ` fixing `τ` and `j(τ)`, and let `F ∈ F_N`
be such that each conjugate `F^M` by a multiplication matrix `M ∈ periodMatrixGroup (-C) (-B)` is
finite at `τ`. Then `σ` fixes the product `∏_M F^M(τ)` of the values at `τ`.
Indeed `σ(F^M(τ)) = F^{M M_σ}(τ)` for the multiplication matrix `M_σ` of `σ`, and `M ↦ M M_σ`
permutes the group. -/
theorem map_finprod_eq_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {σ : ℂ →+* ℂ}
    (hj : σ (ModularForm.j τ) = ModularForm.j τ) (hσ : σ τ = τ) {F : modularFunctionField N}
    {v : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N) → ℂ}
    (hv : ∀ M : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N),
      (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = v M) :
    σ (∏ᶠ M, v M) = ∏ᶠ M, v M := by
  obtain ⟨Mσ, hMσ, hlaw⟩ :=
    exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
      (N := N) hτ hj hσ
  -- `σ` sends the value of `F^M` to that of `F^{M Mσ}`.
  have hmul (M : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N)) :
      σ (v M) = v (M * ⟨Mσ, hMσ⟩) := by
    rw [← OnePoint.coe_eq_coe, ← hlaw _ _ (hv M), ← hv, Subgroup.coe_mul, map_mul,
      unop_mul, RingAut.mul_apply]
  rw [map_finprod σ (Set.toFinite _), funext hmul]
  exact finprod_comp_equiv (Equiv.mulRight _)

/-- **Products over the multiplication matrices lie in `K(j(τ))`.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0`, and let `F ∈ F_N` be such that each conjugate `F^M` by a multiplication matrix
`M ∈ periodMatrixGroup (-C) (-B)` is finite at `τ`. Then the product
`∏_M F^M(τ)` of the values at `τ` lies in every subfield `k` of `ℂ` containing `τ` and `j(τ)`: every
automorphism of `ℂ` over `k` fixes it, by
`map_finprod_eq_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`, and the fixed field of
these automorphisms is `k`. -/
theorem finprod_mem_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {k : Subfield ℂ} (hτk : (τ : ℂ) ∈ k)
    (hjk : ModularForm.j τ ∈ k) {F : modularFunctionField N}
    {v : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N) → ℂ}
    (hv : ∀ M : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N),
      (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = v M) :
    ∏ᶠ M, v M ∈ k := by
  obtain ⟨y, hy⟩ := (IsAlgClosed.mem_range_algebraMap_iff_fixed (K := k) (∏ᶠ M, v M)).mpr
    fun σ ↦ map_finprod_eq_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq (σ := σ) hτ
      (σ.commutes ⟨_, hjk⟩) (σ.commutes ⟨_, hτk⟩) hv
  exact hy ▸ y.property

/-- **Values fixed by the multiplication matrices lie in `K(j(τ))`.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0`, and let `F ∈ F_N` be such that every conjugate `F^M` by a multiplication matrix
`M ∈ periodMatrixGroup (-C) (-B)`, including `F` itself, takes the same finite value `z` at `τ`.
Then `z` lies in every subfield `k` of `ℂ` containing `τ` and `j(τ)`: every automorphism of `ℂ`
over `k` sends `z = F(τ)` to the value of some `F^M` at `τ`, by
`exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`, so it
fixes `z`, and the fixed field of these automorphisms is `k`. -/
theorem mem_of_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
    {τ : ℍ} {B C : ℤ} (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {k : Subfield ℂ} (hτk : (τ : ℂ) ∈ k)
    (hjk : ModularForm.j τ ∈ k) {F : modularFunctionField N} {z : ℂ}
    (hv : ∀ M ∈ periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N),
      (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = z) :
    z ∈ k := by
  have hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z := by
    simpa using hv 1 (Subgroup.one_mem _)
  obtain ⟨y, hy⟩ := (IsAlgClosed.mem_range_algebraMap_iff_fixed (K := k) z).mpr fun σ ↦ by
    obtain ⟨M, hM, hlaw⟩ :=
      exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
        (N := N) (σ := σ) hτ (σ.commutes ⟨_, hjk⟩) (σ.commutes ⟨_, hτk⟩)
    exact (OnePoint.coe_injective ((hv M hM).symm.trans (hlaw F z hz))).symm
  exact hy ▸ y.property

end TauCeti
