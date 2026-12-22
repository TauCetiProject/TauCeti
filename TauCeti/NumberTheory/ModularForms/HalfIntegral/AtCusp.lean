/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.CuspForm
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GeometricLevel
public import TauCeti.NumberTheory.ModularForms.QExpansion.Phase
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Sqrt
import TauCeti.NumberTheory.ModularForms.HalfIntegral.MulModularForm
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Expansions at cusps in half-integral weight

For `A = (a b; c d)` and `f` of weight `k + 1/2`, the principal-branch transform
`g(z) = f(A z) / (√(c z + d))^(2k+1)` is holomorphic, and its norm is exactly the quotient
used to define the cusp conditions. This is not the theta slash: `A` need not lie in `Γ₀(4)`.

For `Γ ≤ Γ₀(4)`, let `h` be the signed width of `A ∞`. The multiplier relating `g(z + h)`
and `g(z)` is a fourth root of unity independent of both `f` and `z`, by the theta square law
and connectedness.
As in the construction of `TauCeti.ModularForm.etaMultiplier`, constancy is applied to a
nonvanishing factor, not to a quotient involving possible zeros of `f`.

`cuspPhase` records the numerator `r` of the phase `r/4`. The expansion `hasSum_cuspTransform`
has only exponents `n + r/4`, `n ≥ 0`, in the parameter of width `h`. In particular only cusps
of phase zero contribute a constant-term condition to `isCuspForm_iff_cuspTransform`.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. **97** (1973), §1.
-/

public noncomputable section

open Complex UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Function.Periodic
open scoped Manifold MatrixGroups Real

namespace TauCeti.HalfIntegralForm

variable {k : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-- The principal-branch transform at the cusp represented by `A`, in weight `k + 1/2`. -/
def cuspTransform (k : ℕ) (A : SL(2, ℤ)) : (ℍ → ℂ) →ₗ[ℂ] ℍ → ℂ where
  toFun f z := f (A • z) / Complex.sqrt (denom A z) ^ (2 * k + 1)
  map_add' f g := by ext; simp [add_div]
  map_smul' c f := by ext; simp [mul_div_assoc]

/-- The value of the transform, using the principal square root. -/
theorem cuspTransform_apply (k : ℕ) (A : SL(2, ℤ)) (f : ℍ → ℂ) (z : ℍ) :
    cuspTransform k A f z = f (A • z) / Complex.sqrt (denom A z) ^ (2 * k + 1) :=
  (rfl)

/-- At the identity the transform is the original function. -/
@[simp] theorem cuspTransform_one (k : ℕ) (f : ℍ → ℂ) : cuspTransform k 1 f = f := by
  ext z
  simp [cuspTransform_apply]

/-- The principal-branch transform preserves holomorphy on `ℍ`. -/
theorem _root_.MDifferentiable.cuspTransform {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (A : SL(2, ℤ)) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cuspTransform k A f) := by
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ Complex.sqrt (denom A z)) := by
    simpa only [ModularGroup.denom_apply, ofReal_intCast] using
      mdifferentiable_sqrt_ofReal_mul_add (A 1 0) (A 1 1)
  rw [funext (cuspTransform_apply k A f)]
  exact (hf.comp (mdifferentiable_smul (by simp : (0 : ℝ) < (mapGL ℝ A).det.val))).div
    (hd.pow _) fun z ↦ pow_ne_zero _ (sqrt_denom_ne_zero A z)

/-- The norm of the principal-branch transform is the branch-free cusp quotient. -/
theorem norm_cuspTransform (k : ℕ) (A : SL(2, ℤ)) (f : ℍ → ℂ) (z : ℍ) :
    ‖cuspTransform k A f z‖ = ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) := by
  rw [cuspTransform_apply, norm_div, Complex.sqrt, ← cpow_nat_mul, ← norm_cpow_real]
  push_cast
  rw [div_eq_mul_inv (2 * (k : ℂ) + 1)]

/-- The branch-free cusp bound is equivalent to boundedness of every transform. -/
theorem boundedAtCusps_iff_cuspTransform {f : ℍ → ℂ} :
    BoundedAtCusps k f ↔ ∀ A, IsBoundedAtImInfty (cuspTransform k A f) := by
  simp only [boundedAtCusps_iff, isBoundedAtImInfty_iff, norm_cuspTransform, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]

/-- The branch-free vanishing condition is equivalent to vanishing of every transform. -/
theorem zeroAtCusps_iff_cuspTransform {f : ℍ → ℂ} :
    ZeroAtCusps k f ↔ ∀ A, IsZeroAtImInfty (cuspTransform k A f) := by
  simp only [zeroAtCusps_iff, isZeroAtImInfty_iff, norm_cuspTransform, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]

/-! ### The phase of a cusp stabilizer -/

private theorem apply_smul_of_mem_adjoinNegOne (f : HalfIntegralForm k Γ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ.adjoinNegOne) (z : ℍ) :
    f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z := by
  rcases Subgroup.mem_adjoinNegOne_iff.mp hγ with h | h
  · exact f.apply_smul h z
  · simpa only [ModularGroup.SL_neg_smul, thetaAutomorphy_neg] using f.apply_smul h z

private theorem exists_cusp_multiplier (A γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 4) (n : ℕ)
    (he : γ * A = A * ModularGroup.T ^ n) :
    ∃ u : ℂ, u ^ 4 = 1 ∧ ∀ z : ℍ, thetaAutomorphy γ (A • z) * Complex.sqrt (denom A z) /
      Complex.sqrt (denom A (ModularGroup.T ^ n • z : ℍ)) = u := by
  let D (z : ℍ) := Complex.sqrt (denom A z)
  let U (z : ℍ) := thetaAutomorphy γ (A • z) * D z / D (ModularGroup.T ^ n • z)
  have hD (z : ℍ) : D z ≠ 0 := sqrt_denom_ne_zero A z
  have hU (z : ℍ) : U z ^ 4 = 1 := by
    have hc : denom γ (A • z : ℍ) * denom A z = denom A (ModularGroup.T ^ n • z : ℍ) := by
      have hd := denom_mapGL_mul γ A z
      rw [he, denom_mapGL_mul] at hd
      simpa [ModularGroup.mapGL_T_pow_eq_upperRightHom, denom] using hd.symm
    have hs : U z ^ 2 = (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) := by
      unfold U D
      rw [div_pow, mul_pow, Complex.sq_sqrt, Complex.sq_sqrt,
        thetaAutomorphy_sq_of_mem_Gamma0 hγ, ← ModularGroup.denom_apply, mul_assoc, hc,
        mul_div_cancel_right₀ _ (denom_ne_zero _ _)]
    rw [show 4 = 2 * 2 by rfl, pow_mul, hs, ← Int.cast_pow,
      χ₄_pow_eq_one_of_even le_rfl even_two hγ, Int.cast_one]
  have hcont : Continuous D := by
    simpa only [D, ModularGroup.denom_apply, ofReal_intCast] using
      continuous_sqrt_ofReal_mul_add (A 1 0) (A 1 1)
  have hUcont : Continuous U :=
    (((mdifferentiable_thetaAutomorphy γ).continuous.comp (continuous_const_smul A)).mul hcont).div
      (hcont.comp (continuous_const_smul (ModularGroup.T ^ n))) fun z ↦ hD _
  refine ⟨U UpperHalfPlane.I, hU _, fun z ↦ ?_⟩
  exact isPreconnected_univ.constant_of_mapsTo
    (Polynomial.nthRootsFinset 4 (1 : ℂ)).finite_toSet.isDiscrete hUcont.continuousOn
    (fun w _ ↦ (Polynomial.mem_nthRootsFinset (by decide : 0 < 4) _).mpr (hU w))
    (Set.mem_univ z) (Set.mem_univ UpperHalfPlane.I)

private theorem exists_cuspPhase (k : ℕ) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ)) :
    ∃ r : Fin 4, ∀ (f : HalfIntegralForm k Γ) (z : ℍ),
      cuspTransform k A f ((Γ.signedWidth A : ℝ) +ᵥ z) =
        cexp (2 * π * I / 4) ^ (r : ℕ) * cuspTransform k A f z := by
  let n := Γ.signedWidth A
  let γ := A * ModularGroup.T ^ n * A⁻¹
  have hγ : γ ∈ Γ.adjoinNegOne := Subgroup.conj_T_pow_signedWidth_mem A
  have hγ₀ : γ ∈ Gamma0 4 := by
    rw [← Subgroup.adjoinNegOne_eq_self_iff.mpr (neg_one_mem_Gamma0 (N := 4))]
    exact Subgroup.adjoinNegOne_mono hΓ hγ
  have he : γ * A = A * ModularGroup.T ^ n := inv_mul_cancel_right _ _
  obtain ⟨u, hu, hu'⟩ := exists_cusp_multiplier A γ hγ₀ n he
  have hpow : (u ^ (2 * k + 1)) ^ 4 = 1 := by rw [pow_right_comm, hu, one_pow]
  obtain ⟨r, hr, hr'⟩ := (isPrimitiveRoot_exp 4 (by decide)).eq_pow_of_pow_eq_one hpow
  norm_num only [Nat.cast_ofNat] at hr'
  refine ⟨⟨r, hr⟩, fun f z ↦ ?_⟩
  have ht : (Γ.signedWidth A : ℝ) +ᵥ z = ModularGroup.T ^ n • z := by
    rw [← zpow_natCast, modular_T_zpow_smul, Int.cast_natCast]
  have hAz : A • ((Γ.signedWidth A : ℝ) +ᵥ z) = γ • A • z := by
    rw [ht, ← mul_smul, ← he, mul_smul]
  rw [cuspTransform_apply, hAz, apply_smul_of_mem_adjoinNegOne f hγ, ht, cuspTransform_apply]
  rw [Fin.val_mk, hr', ← hu' z, div_pow, mul_pow]
  have hD : Complex.sqrt (denom A z) ≠ 0 := sqrt_denom_ne_zero A z
  field_simp

/-- Numerator of the translation phase `r/4` at `A ∞` for weight `k + 1/2`, with the
signed width. It depends only on the group, weight and representative, not the form. -/
def cuspPhase (k : ℕ) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ)) : Fin 4 :=
  (exists_cuspPhase k hΓ A).choose

/-- Translation by the signed width multiplies the transform by the indicated fourth root
of unity. -/
theorem cuspTransform_vadd (f : HalfIntegralForm k Γ) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ))
    (z : ℍ) : cuspTransform k A f ((Γ.signedWidth A : ℝ) +ᵥ z) =
      cexp (2 * π * I / 4) ^ (cuspPhase k hΓ A : ℕ) * cuspTransform k A f z :=
  (exists_cuspPhase k hΓ A).choose_spec f z

/-- The phase is determined by the translation law for `θ^(2k+1)` at any one point. -/
theorem cuspPhase_eq_iff (k : ℕ) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ)) (r : Fin 4) (z : ℍ) :
    cuspPhase k hΓ A = r ↔
      cuspTransform k A (thetaPow k (Γ := Γ)) ((Γ.signedWidth A : ℝ) +ᵥ z) =
        cexp (2 * π * I / 4) ^ (r : ℕ) * cuspTransform k A (thetaPow k (Γ := Γ)) z := by
  rw [cuspTransform_vadd _ hΓ]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hζ := isPrimitiveRoot_exp 4 (by decide)
  norm_num only [Nat.cast_ofNat] at hζ
  apply Fin.ext
  apply hζ.pow_inj (cuspPhase k hΓ A).isLt r.isLt
  refine mul_right_cancel₀ ?_ h
  rw [cuspTransform_apply, thetaPow_apply]
  exact div_ne_zero (pow_ne_zero _ (jacobiTheta_two_mul_ne_zero _))
    (pow_ne_zero _ (sqrt_denom_ne_zero A _))

/-- At infinity the phase is zero, even if the group does not contain `T`. -/
@[simp] theorem cuspPhase_one (k : ℕ) (hΓ : Γ ≤ Gamma0 4) : cuspPhase k hΓ 1 = 0 := by
  rw [cuspPhase_eq_iff k hΓ 1 0 UpperHalfPlane.I]
  simp only [cuspTransform_one, thetaPow_apply, Fin.val_zero, pow_zero, one_mul, coe_vadd,
    ofReal_natCast, mul_add]
  rw [mul_comm (2 : ℂ) (Γ.signedWidth 1 : ℂ), add_comm,
    periodic_jacobiTheta.nat_mul (Γ.signedWidth 1) _]

/-! ### Fourier expansion and vanishing -/

/-- The expansion at `A ∞` has exponents `n + r/4` in the parameter of signed width `h`,
where `r = cuspPhase k hΓ A`. The coefficients are those of the ordinary expansion at
width `4h` in degrees `4n + r`. -/
theorem hasSum_cuspTransform (f : HalfIntegralForm k Γ) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ))
    (hA : 0 < Γ.signedWidth A) (z : ℍ) :
    HasSum (fun n : ℕ ↦ (qExpansion (4 * Γ.signedWidth A) (cuspTransform k A f)).coeff
      (4 * n + cuspPhase k hΓ A) * qParam (4 * Γ.signedWidth A) z ^ (4 * n + cuspPhase k hΓ A))
      (cuspTransform k A f z) := by
  simpa only [Nat.cast_ofNat] using UpperHalfPlane.hasSum_qExpansion_of_vadd
    (Nat.cast_pos.mpr hA) (cuspPhase k hΓ A).isLt (f.cuspTransform_vadd hΓ A)
    (f.holo.cuspTransform A) (boundedAtCusps_iff_cuspTransform.mp f.bdd A) z

/-- At a cusp of positive width, vanishing is automatic for nonzero phase; at phase zero
it is equivalent to vanishing of the constant coefficient. -/
theorem isZeroAtImInfty_cuspTransform_iff (f : HalfIntegralForm k Γ) (hΓ : Γ ≤ Gamma0 4)
    (A : SL(2, ℤ)) (hA : 0 < Γ.signedWidth A) :
    IsZeroAtImInfty (cuspTransform k A f) ↔ (cuspPhase k hΓ A = 0 →
      (qExpansion (4 * Γ.signedWidth A) (cuspTransform k A f)).coeff 0 = 0) := by
  have hh : 0 < (Γ.signedWidth A : ℝ) := Nat.cast_pos.mpr hA
  have ht := isZeroAtImInfty_iff_of_hasSum_qParam_pow_mul_add hh (by decide : 0 < 4)
    (r := (cuspPhase k hΓ A : ℕ)) (c := fun n ↦
      (qExpansion (4 * Γ.signedWidth A) (cuspTransform k A f)).coeff (4 * n + cuspPhase k hΓ A))
    (f := cuspTransform k A f) (by
      simpa only [Nat.cast_ofNat] using f.hasSum_cuspTransform hΓ A hA)
  rw [ht, Fin.val_eq_zero_iff]
  exact forall_congr' fun hr ↦ by simp [hr]

/-- A form on a finite-index subgroup is cuspidal exactly when the constant terms at
all phase-zero cusps vanish. -/
theorem isCuspForm_iff_cuspTransform [Γ.FiniteIndex] (hΓ : Γ ≤ Gamma0 4)
    {f : HalfIntegralForm k Γ} : IsCuspForm f ↔ ∀ A : SL(2, ℤ), cuspPhase k hΓ A = 0 →
      (qExpansion (4 * Γ.signedWidth A) (cuspTransform k A f)).coeff 0 = 0 := by
  rw [isCuspForm_iff, zeroAtCusps_iff_cuspTransform]
  exact forall_congr' fun A ↦ f.isZeroAtImInfty_cuspTransform_iff hΓ A (Subgroup.signedWidth_pos A)

end TauCeti.HalfIntegralForm
