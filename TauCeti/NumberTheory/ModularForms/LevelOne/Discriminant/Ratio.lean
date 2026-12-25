/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.Analysis.Complex.UpperHalfPlane.FixedDetMatrices
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
import TauCeti.NumberTheory.ModularForms.LevelOne.Invariant
import TauCeti.NumberTheory.ModularForms.MulDiscriminant

/-!
# Discriminant ratios of integral matrices of fixed determinant

For a positive integer `n` and an integral matrix `A = (a b; c d)` of determinant `n`, the
**discriminant ratio** is the function

`φ_A(τ) = n ¹² (c τ + d)⁻¹² Δ(A τ) / Δ(τ) = n (Δ ∣[12] A)(τ) / Δ(τ)`

on the upper half-plane (`TauCeti.ModularForm.discriminantRatio`), where `Δ = η²⁴`. Let
`L = ℤ τ + ℤ` and let `L_A = ℤ (a τ + b) + ℤ (c τ + d)` be the sublattice of index `n` spanned by
the rows of `A`; then `n⁻¹ L_A` contains `L` with index `n`, and `φ_A(τ) = Δ(n⁻¹ L_A) / Δ(L)` for
the discriminant `Δ(ℤ ω₁ + ℤ ω₂) = ω₂⁻¹² Δ(ω₁ / ω₂)` of a lattice. The ratio depends only on the
orbit `SL(2, ℤ) A` (`TauCeti.ModularForm.discriminantRatio_smul`), and `SL(2, ℤ)` acting on `τ`
permutes these orbits by right multiplication
(`TauCeti.ModularForm.discriminantRatio_apply_smul`).

The product of the ratios over the upper-triangular representatives `FixedDetMatrices.reps n` is a
holomorphic `SL(2, ℤ)`-invariant function with a limit at `i∞`, hence constant
(`TauCeti.ModularForm.prod_discriminantRatio_reps`):

`∏_{(a b; 0 d)} φ(τ) = ∏_{a d = n} (-1) ^ (d + 1) a ^ (12 d)`.

For a prime `p` the constant is `(-1) ^ (p + 1) p ¹²`
(`TauCeti.ModularForm.prod_discriminantRatio_reps_prime`). At a fixed point `A τ = τ`,
`φ_A(τ) = (n / (c τ + d)) ¹²` (`TauCeti.ModularForm.discriminantRatio_of_smul_eq`). So if `τ` is
fixed by a matrix `A` of prime determinant `p`, the ratios of the other `p` orbits multiply to
`(-1) ^ (p + 1) (c τ + d) ¹²` at `τ`
(`TauCeti.ModularForm.exists_mem_reps_prod_erase_discriminantRatio_eq`). For instance, at an
imaginary quadratic point `τ`, if `π = c τ + d` is the multiplier of `A`, with conjugate `π'` and
norm `p = π π'`, the ratio of `A` at `τ` is `π' ¹²` and the other `p` ratios multiply to `± π ¹²`:
modulo a prime above `p` dividing `π` but not `π'`, the ratios single out the orbit of `A` among
the `p + 1` cyclic `p`-isogenies.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley, 2013, §11.C (the matrices of
  determinant `m` modulo `SL(2, ℤ)` and the cyclic sublattices of index `m`).
* S. Lang, *Elliptic Functions*, 2nd ed., Springer, 1987, Chapter 5 (the modular equation).
-/

public section

open Complex Filter Matrix UpperHalfPlane FixedDetMatrices
open scoped MatrixGroups Topology Real ModularForm Manifold

namespace TauCeti.ModularForm

local notation "Δ" => _root_.ModularForm.discriminant

variable {n : ℕ} [NeZero n]

/-- **The discriminant ratio** `φ_A(τ) = n (Δ ∣[12] A)(τ) / Δ(τ) = n ¹² (c τ + d)⁻¹² Δ(A τ) / Δ(τ)`
of an integral matrix `A = (a b; c d)` of positive determinant `n`: the ratio of the discriminants
of the superlattice `n⁻¹ (ℤ (a τ + b) + ℤ (c τ + d))` of `ℤ τ + ℤ` and of `ℤ τ + ℤ`. -/
noncomputable def discriminantRatio (A : FixedDetMatrix (Fin 2) ℤ n) (τ : ℍ) : ℂ :=
  n * (Δ ∣[(12 : ℤ)] toGLReal (NeZero.ne (n : ℤ)) A) τ / Δ τ

private theorem det_toGLReal_pos (A : FixedDetMatrix (Fin 2) ℤ n) :
    0 < (toGLReal (NeZero.ne (n : ℤ)) A).det.val := by
  rw [det_toGLReal]
  exact_mod_cast NeZero.pos n

/-- The explicit form of the discriminant ratio:
`φ_A(τ) = n ¹² (c τ + d)⁻¹² Δ(A τ) / Δ(τ)`. -/
theorem discriminantRatio_apply (A : FixedDetMatrix (Fin 2) ℤ n) (τ : ℍ) :
    discriminantRatio A τ =
      (n : ℂ) ^ 12 * denom (toGLReal (NeZero.ne (n : ℤ)) A) τ ^ (-12 : ℤ) *
        (Δ (toGLReal (NeZero.ne (n : ℤ)) A • τ) / Δ τ) := by
  have hdet := det_toGLReal_pos A
  rw [discriminantRatio, _root_.ModularForm.slash_apply, det_toGLReal]
  simp only [σ, hdet, ite_true, ContinuousAlgEquiv.refl_apply, Int.cast_natCast,
    Nat.abs_cast, ofReal_natCast]
  rw [show (12 : ℤ) - 1 = ((11 : ℕ) : ℤ) by norm_num, zpow_natCast]
  ring

/-- The discriminant ratio has no zero on the upper half-plane. -/
theorem discriminantRatio_ne_zero (A : FixedDetMatrix (Fin 2) ℤ n) (τ : ℍ) :
    discriminantRatio A τ ≠ 0 := by
  rw [discriminantRatio_apply]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hd := denom_ne_zero (toGLReal (NeZero.ne (n : ℤ)) A) τ
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (zpow_ne_zero _ hd))
    (div_ne_zero (_root_.ModularForm.discriminant_ne_zero _)
      (_root_.ModularForm.discriminant_ne_zero _))

/-- **The discriminant ratio is holomorphic** on the upper half-plane. -/
theorem mdifferentiable_discriminantRatio (A : FixedDetMatrix (Fin 2) ℤ n) :
    MDiff (discriminantRatio A) := by
  have hΔ : MDiff Δ := CuspForm.discriminant.holo'
  have hslash : MDiff (Δ ∣[(12 : ℤ)] toGLReal (NeZero.ne (n : ℤ)) A) :=
    hΔ.slash 12 _
  exact ((mdifferentiable_const.mul hslash).div hΔ _root_.ModularForm.discriminant_ne_zero)

/-- **The discriminant ratio only depends on the orbit `SL(2, ℤ) A`.** -/
@[simp]
theorem discriminantRatio_smul (g : SL(2, ℤ)) (A : FixedDetMatrix (Fin 2) ℤ n) :
    discriminantRatio (g • A) = discriminantRatio A := by
  -- `Matrix.SpecialLinearGroup.mapGL ℝ g` is the coercion of `g` to `GL(2, ℝ)` used by the slash
  -- action of `SL(2, ℤ)`
  have hΔ : Δ ∣[(12 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ g = Δ :=
    _root_.ModularForm.discriminant_slash g
  ext τ
  rw [discriminantRatio, discriminantRatio, toGLReal_smul, SlashAction.slash_mul, hΔ]

/-- **The action of `SL(2, ℤ)` on `τ` permutes the discriminant ratios by right
multiplication**: the ratio of `A` at `g τ` is the ratio at `τ` of the representative of `A g`.
-/
theorem discriminantRatio_apply_smul (g : SL(2, ℤ)) (A : FixedDetMatrix (Fin 2) ℤ n) (τ : ℍ) :
    discriminantRatio A (g • τ) =
      discriminantRatio (repsRightMul (NeZero.ne (n : ℤ)) g⁻¹ A) τ := by
  -- `Matrix.SpecialLinearGroup.mapGL ℝ g` is the coercion of `g` to `GL(2, ℝ)` used by the slash
  -- action of `SL(2, ℤ)`
  have hΔ (h : SL(2, ℤ)) : Δ ∣[(12 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ h = Δ :=
    _root_.ModularForm.discriminant_slash h
  have hg : Δ τ = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ (-12 : ℤ) *
      Δ (Matrix.SpecialLinearGroup.mapGL ℝ g • τ) := by
    have h := congrFun (hΔ g) τ
    rw [_root_.ModularForm.slash_apply] at h
    simpa [σ, Matrix.SpecialLinearGroup.mapGL_coe_matrix, mul_comm] using h.symm
  have hd := denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) τ
  have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ g • τ = g • τ :=
    (MulAction.compHom_smul_def _ _ _).symm
  rw [discriminantRatio, discriminantRatio, toGLReal_repsRightMul, inv_inv, SlashAction.slash_mul,
    SlashAction.slash_mul, hΔ,
    _root_.ModularForm.slash_apply _ (Matrix.SpecialLinearGroup.mapGL ℝ g), hg, hsmul]
  simp [σ]
  field_simp

/-- **The discriminant ratio at a fixed point**: if `A τ = τ`, then
`φ_A(τ) = (n / (c τ + d)) ¹²`. -/
theorem discriminantRatio_of_smul_eq {A : FixedDetMatrix (Fin 2) ℤ n} {τ : ℍ}
    (h : toGLReal (NeZero.ne (n : ℤ)) A • τ = τ) :
    discriminantRatio A τ = ((n : ℂ) / denom (toGLReal (NeZero.ne (n : ℤ)) A) τ) ^ 12 := by
  rw [discriminantRatio_apply, h, div_self (_root_.ModularForm.discriminant_ne_zero τ), mul_one,
    div_pow, div_eq_mul_inv, _root_.zpow_neg, zpow_ofNat]

/-! ### The product over the representatives -/

open scoped Classical in
/-- Right multiplication by `g⁻¹` permutes the representatives `FixedDetMatrices.reps n`. -/
private theorem image_repsRightMul_reps (g : SL(2, ℤ)) :
    (reps (n : ℤ)).toFinset.image (repsRightMul (NeZero.ne (n : ℤ)) g) =
      (reps (n : ℤ)).toFinset := by
  refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injOn ?_).ge
  · intro B hB
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 hB
    exact Set.mem_toFinset.2 (repsRightMul_mem_reps _ g A)
  · exact (repsRightMul_injOn _ g).mono fun A hA ↦ Set.mem_toFinset.1 hA

/-- The product of the discriminant ratios over the representatives is `SL(2, ℤ)`-invariant. -/
private theorem prod_discriminantRatio_reps_smul (g : SL(2, ℤ)) (τ : ℍ) :
    ∏ A ∈ (reps (n : ℤ)).toFinset, discriminantRatio A (g • τ) =
      ∏ A ∈ (reps (n : ℤ)).toFinset, discriminantRatio A τ := by
  classical
  simp_rw [discriminantRatio_apply_smul]
  rw [← Finset.prod_image (f := fun A ↦ discriminantRatio A τ)
      ((repsRightMul_injOn _ g⁻¹).mono fun A hA ↦ Set.mem_toFinset.1 hA),
    image_repsRightMul_reps]

/-- The infinite product `P(z) = ∏ (1 - qⁿ)²⁴` with `Δ = q P`. -/
private noncomputable def discriminantTprod (z : ℍ) : ℂ :=
  ∏' k : ℕ, (1 - _root_.ModularForm.eta_q k z) ^ 24

private theorem discriminantTprod_ne_zero (z : ℍ) : discriminantTprod z ≠ 0 := by
  intro h
  apply _root_.ModularForm.discriminant_ne_zero z
  rw [_root_.ModularForm.discriminant_eq_q_prod]
  exact mul_eq_zero_of_right _ h

/-- On a representative `(a b; 0 d)` the ratio is
`a ¹² e^{2 π i b / d} e^{2 π i (a / d - 1) τ} P(A τ) / P(τ)`. -/
private theorem discriminantRatio_eq_of_mem_reps {A : FixedDetMatrix (Fin 2) ℤ n}
    (hA : A ∈ reps (n : ℤ)) (τ : ℍ) :
    discriminantRatio A τ =
      (A.val 0 0 : ℂ) ^ 12 * cexp (2 * π * I * ((A.val 0 1 : ℂ) / A.val 1 1)) *
        cexp (2 * π * I * (((A.val 0 0 : ℂ) / A.val 1 1 - 1) * τ)) *
        (discriminantTprod (toGLReal (NeZero.ne (n : ℤ)) A • τ) / discriminantTprod τ) := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  have hd : (A.val 1 1 : ℂ) ≠ 0 := by exact_mod_cast (pos_val_one_one_of_mem_reps hn hA).ne'
  have had : (A.val 0 0 : ℂ) * A.val 1 1 = n := by
    exact_mod_cast apply_zero_zero_mul_apply_one_one hA.1
  have hsmul : ((toGLReal (NeZero.ne (n : ℤ)) A • τ : ℍ) : ℂ) =
      (A.val 0 1 : ℂ) / A.val 1 1 + (A.val 0 0 : ℂ) / A.val 1 1 * τ := by
    rw [toGLReal_smul_eq_vadd_smul hn hA, coe_vadd, coe_pos_real_smul, coe_repsScale,
      Complex.real_smul]
    push_cast
    ring
  have hden : denom (toGLReal (NeZero.ne (n : ℤ)) A) τ = A.val 1 1 := by
    simp [denom, toGLReal_apply, hA.1]
  have hq (z : ℍ) : Function.Periodic.qParam 1 z = cexp (2 * π * I * z) := by
    simp [Function.Periodic.qParam]
  have hP := discriminantTprod_ne_zero τ
  have hsplit : cexp (2 * π * I * (((A.val 0 0 : ℂ) / A.val 1 1 - 1) * τ)) =
      cexp (2 * π * I * ((A.val 0 0 : ℂ) / A.val 1 1 * τ)) / cexp (2 * π * I * τ) := by
    rw [← Complex.exp_sub]
    ring_nf
  have hsplit' :
      cexp (2 * π * I * ((A.val 0 1 : ℂ) / A.val 1 1 + (A.val 0 0 : ℂ) / A.val 1 1 * τ)) =
      cexp (2 * π * I * ((A.val 0 1 : ℂ) / A.val 1 1)) *
        cexp (2 * π * I * ((A.val 0 0 : ℂ) / A.val 1 1 * τ)) := by
    rw [← Complex.exp_add]
    ring_nf
  simp only [discriminantTprod] at hP ⊢
  rw [discriminantRatio_apply, hden, _root_.ModularForm.discriminant_eq_q_prod,
    _root_.ModularForm.discriminant_eq_q_prod, hq, hq, hsmul, ← had, hsplit, hsplit',
    _root_.zpow_neg, zpow_ofNat]
  have h0 := Complex.exp_ne_zero (2 * π * I * τ)
  field_simp

/-- A product over the representatives, as a product over the factor pairs `(a, d)` of `n` and
the residues `0 ≤ b < d`, through `FixedDetMatrices.repsEquiv`. -/
private theorem prod_reps_eq {M : Type*} [CommMonoid M] (f : FixedDetMatrix (Fin 2) ℤ n → M) :
    ∏ A ∈ (reps (n : ℤ)).toFinset, f A =
      ∏ x : Σ p : ↥(n : ℤ).natAbs.divisorsAntidiagonal, Fin p.val.2,
        f ((repsEquiv (NeZero.ne (n : ℤ))).symm x) := by
  rw [Finset.prod_subtype (reps (n : ℤ)).toFinset (fun _ ↦ Set.mem_toFinset) f]
  exact ((repsEquiv (NeZero.ne (n : ℤ))).symm.prod_comp (fun A : reps (n : ℤ) ↦ f A)).symm

/-- The representative of a factor pair `(a, d)` and a residue `b` is `(a b; 0 d)`. -/
private theorem val_repsEquiv_symm (x : Σ p : ↥(n : ℤ).natAbs.divisorsAntidiagonal, Fin p.val.2) :
    ((repsEquiv (NeZero.ne (n : ℤ))).symm x : FixedDetMatrix (Fin 2) ℤ n).val =
      !![(x.1.val.1 : ℤ), (x.2 : ℕ); 0, (x.1.val.2 : ℤ)] := by
  rw [coe_repsEquiv_symm_apply, Int.sign_eq_one_of_pos (by exact_mod_cast NeZero.pos n), one_mul]

/-- The sum of `a / d - 1` over the representatives `(a b; 0 d)` vanishes: it is
`∑_{a d = n} (a - d) = 0`. -/
private theorem sum_reps_div_sub_one :
    ∑ A ∈ (reps (n : ℤ)).toFinset, ((A.val 0 0 : ℂ) / A.val 1 1 - 1) = 0 := by
  rw [Finset.sum_subtype (reps (n : ℤ)).toFinset (fun _ ↦ Set.mem_toFinset),
    ← (repsEquiv (NeZero.ne (n : ℤ))).symm.sum_comp, Fintype.sum_sigma]
  simp only [val_repsEquiv_symm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_natCast,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h (x : ↥(n : ℤ).natAbs.divisorsAntidiagonal) :
      ((x.val.2 : ℕ) : ℂ) * ((x.val.1 : ℂ) / x.val.2 - 1) = x.val.1 - x.val.2 := by
    have : (x.val.2 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.right_ne_zero_of_mem_divisorsAntidiagonal x.property)
    field_simp
  simp_rw [h]
  rw [Finset.sum_coe_sort (n : ℤ).natAbs.divisorsAntidiagonal (fun x ↦ (x.1 : ℂ) - x.2),
    Finset.sum_sub_distrib, Nat.sum_divisorsAntidiagonal (fun a _ ↦ (a : ℂ)),
    Nat.sum_divisorsAntidiagonal' (fun _ d ↦ (d : ℂ)), sub_self]

/-- `∏_{0 ≤ b < d} e^{2 π i b / d} = (-1) ^ (d + 1)` for `d ≠ 0`. -/
private theorem prod_exp_two_pi_I_div (d : ℕ) (hd : d ≠ 0) :
    ∏ b : Fin d, cexp (2 * π * I * (((b : ℕ) : ℂ) / d)) = (-1) ^ (d + 1) := by
  rw [← Complex.exp_sum]
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hsum : ∑ b : Fin d, 2 * π * I * (((b : ℕ) : ℂ) / d) = ((d - 1 : ℕ) : ℂ) * (π * I) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℂ)) d]
    have h2 : ((∑ i ∈ Finset.range d, i : ℕ) : ℂ) * 2 = d * (d - 1 : ℕ) := by
      exact_mod_cast Finset.sum_range_id_mul_two d
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd)] at h2 ⊢
    push_cast at h2 ⊢
    have hsum' : ∑ i ∈ Finset.range d, (i : ℂ) = d * (d - 1) / 2 := by
      rw [eq_div_iff two_ne_zero, h2]
    rw [hsum']
    field_simp
  rw [hsum, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  simp [pow_succ]

/-- The constant of the product formula, read on the factor pairs. -/
private theorem prod_reps_pow_mul_exp :
    ∏ A ∈ (reps (n : ℤ)).toFinset,
        ((A.val 0 0 : ℂ) ^ 12 * cexp (2 * π * I * ((A.val 0 1 : ℂ) / A.val 1 1))) =
      ∏ x ∈ n.divisorsAntidiagonal, ((-1) ^ (x.2 + 1) * (x.1 : ℂ) ^ (12 * x.2)) := by
  rw [prod_reps_eq, Fintype.prod_sigma]
  simp only [val_repsEquiv_symm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_natCast]
  rw [Finset.prod_coe_sort (n : ℤ).natAbs.divisorsAntidiagonal
    (fun x ↦ ∏ b : Fin x.2, ((x.1 : ℂ) ^ 12 * cexp (2 * π * I * (((b : ℕ) : ℂ) / x.2)))),
    Int.natAbs_natCast]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    prod_exp_two_pi_I_div _ (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx), mul_comm]

/-- **The product formula for the discriminant ratios**: over the upper-triangular
representatives `(a b; 0 d)` of determinant `n`,

`∏ φ(τ) = ∏_{a d = n} (-1) ^ (d + 1) a ^ (12 d)`

for every `τ`. The product is a holomorphic `SL(2, ℤ)`-invariant function, and its limit at
`i∞` is this constant. -/
theorem prod_discriminantRatio_reps (τ : ℍ) :
    ∏ A ∈ (reps (n : ℤ)).toFinset, discriminantRatio A τ =
      ∏ x ∈ n.divisorsAntidiagonal, ((-1) ^ (x.2 + 1) * (x.1 : ℂ) ^ (12 * x.2)) := by
  set s := (reps (n : ℤ)).toFinset
  have hform (z : ℍ) : ∏ A ∈ s, discriminantRatio A z =
      (∏ A ∈ s, ((A.val 0 0 : ℂ) ^ 12 * cexp (2 * π * I * ((A.val 0 1 : ℂ) / A.val 1 1)))) *
        ∏ A ∈ s,
          (discriminantTprod (toGLReal (NeZero.ne (n : ℤ)) A • z) / discriminantTprod z) := by
    rw [Finset.prod_congr rfl fun A hA ↦
        discriminantRatio_eq_of_mem_reps (Set.mem_toFinset.1 hA) z,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_reps_div_sub_one, zero_mul, mul_zero, Complex.exp_zero, mul_one]
  have hP : Tendsto discriminantTprod atImInfty (𝓝 1) :=
    _root_.ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow
  have hlim : Tendsto (fun z ↦ ∏ A ∈ s, discriminantRatio A z) atImInfty
      (𝓝 (∏ A ∈ s, ((A.val 0 0 : ℂ) ^ 12 *
        cexp (2 * π * I * ((A.val 0 1 : ℂ) / A.val 1 1))))) := by
    simp_rw [hform]
    have h : Tendsto (fun z ↦ ∏ A ∈ s,
        (discriminantTprod (toGLReal (NeZero.ne (n : ℤ)) A • z) / discriminantTprod z))
        atImInfty (𝓝 1) := by
      rw [← Finset.prod_const_one (s := s)]
      refine tendsto_finsetProd s fun A hA ↦ ?_
      have h10 : (toGLReal (NeZero.ne (n : ℤ)) A) 1 0 = 0 := by
        simp [toGLReal_apply, (Set.mem_toFinset.1 hA).1]
      have h1 := (hP.comp (tendsto_smul_atImInfty h10)).div hP one_ne_zero
      rw [div_one] at h1
      exact h1
    simpa using h.const_mul _
  have hholo : MDiff fun z ↦ ∏ A ∈ s, discriminantRatio A z := by
    have h : MDiff (∏ A ∈ s, discriminantRatio A) :=
      Finset.prod_induction _ (fun f : ℍ → ℂ ↦ MDiff f) (fun _ _ hf hg ↦ hf.mul hg)
        mdifferentiable_const fun A _ ↦ mdifferentiable_discriminantRatio A
    simpa only [Finset.prod_fn] using h
  rw [levelOne_eq_of_tendsto_atImInfty hholo prod_discriminantRatio_reps_smul hlim τ,
    prod_reps_pow_mul_exp]

/-- **The product formula at a prime**: over the `p + 1` representatives of determinant `p`,
`∏ φ(τ) = (-1) ^ (p + 1) p ¹²`. -/
theorem prod_discriminantRatio_reps_prime {p : ℕ} [Fact p.Prime] (τ : ℍ) :
    ∏ A ∈ (reps (p : ℤ)).toFinset, discriminantRatio A τ = (-1) ^ (p + 1) * (p : ℂ) ^ 12 := by
  have hp : p.Prime := Fact.out
  rw [prod_discriminantRatio_reps,
    Nat.prod_divisorsAntidiagonal (fun a d ↦ (-1 : ℂ) ^ (d + 1) * (a : ℂ) ^ (12 * d)),
    hp.divisors, Finset.prod_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos]
  simp

open scoped Classical in
/-- **The other ratios at a fixed point.** Let `A = (a b; c d)` have prime determinant `p` and fix
`τ`, and let `α = c τ + d`. The representative `B` of the orbit `SL(2, ℤ) A` has the ratio
`φ_B = φ_A`, equal to `(p / α) ¹²` at `τ`, and the ratios of the `p` other representatives
multiply to `(-1) ^ (p + 1) α ¹²` at `τ`. -/
theorem exists_mem_reps_prod_erase_discriminantRatio_eq {p : ℕ} [Fact p.Prime]
    {A : FixedDetMatrix (Fin 2) ℤ p} {τ : ℍ} (h : toGLReal (NeZero.ne (p : ℤ)) A • τ = τ) :
    ∃ B ∈ (reps (p : ℤ)).toFinset, discriminantRatio B = discriminantRatio A ∧
      ∏ C ∈ (reps (p : ℤ)).toFinset.erase B, discriminantRatio C τ =
        (-1) ^ (p + 1) * denom (toGLReal (NeZero.ne (p : ℤ)) A) τ ^ 12 := by
  obtain ⟨g, hg⟩ := exists_smul_mem_reps (NeZero.ne (p : ℤ)) A
  refine ⟨g • A, Set.mem_toFinset.2 hg, discriminantRatio_smul g A, ?_⟩
  have hB := Finset.prod_erase_mul _ (fun C ↦ discriminantRatio C τ) (Set.mem_toFinset.2 hg)
  rw [prod_discriminantRatio_reps_prime, discriminantRatio_smul,
    discriminantRatio_of_smul_eq h] at hB
  have hα := denom_ne_zero (toGLReal (NeZero.ne (p : ℤ)) A) τ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [eq_div_of_mul_eq (pow_ne_zero _ (div_ne_zero hp hα)) hB]
  field_simp

end TauCeti.ModularForm
