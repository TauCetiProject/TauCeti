/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.CuspForm
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.DiamondOperators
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
used to define the cusp conditions. In contrast, `TauCeti.HalfIntegralForm.thetaSlash` divides
by `j(A, z)^(2k+1)` with `j(A, z) = θ(A z) / θ(z)`. For `A ∈ Γ₀(4)` the two transforms differ
by a constant fourth root of unity.

For `Γ ≤ Γ₀(4)`, let `h` be the signed width of `A ∞`. The multiplier relating `g(z + h)`
and `g(z)` is a fourth root of unity independent of both `f` and `z`, by the theta square law
and connectedness.
As in the construction of `TauCeti.ModularForm.etaMultiplier`, constancy is applied to a
nonvanishing factor, not to a quotient involving possible zeros of `f`.

`cuspPhase` records the numerator `r` of the phase `r/4`. The expansion `hasSum_cuspTransform`
has only exponents `n + r/4`, `n ≥ 0`, in the parameter of width `h`. For finite-index groups,
`boundedAtCusps_iff_exists_hasSum_cuspTransform` and `zeroAtCusps_iff_exists_hasSum_cuspTransform`
characterize boundedness and vanishing by such expansions, assuming only holomorphy and the
transformation law. Only cusps
of phase zero contribute a constant-term condition to
`isCuspForm_iff_qExpansion_coeff_zero_cuspTransform_eq_zero`.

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
  have hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ A • z) := by
    simpa only [mapGL_smul] using mdifferentiable_smul (g := mapGL ℝ A) (by simp)
  rw [funext (cuspTransform_apply k A f)]
  exact (hf.comp hA).div (hd.pow _) fun z ↦
    pow_ne_zero _ (sqrt_eq_zero_iff.not.mpr (denom_ne_zero _ z))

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

/-! ### Change of cusp representative -/

/-- Right multiplication by a translation translates the argument of the transform. -/
@[simp] theorem cuspTransform_mul_T_zpow (k : ℕ) (A : SL(2, ℤ)) (n : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    cuspTransform k (A * ModularGroup.T ^ n) f z =
      cuspTransform k A f (ModularGroup.T ^ n • z) := by
  have hd : denom (A * ModularGroup.T ^ n : SL(2, ℤ)) z =
      denom A (ModularGroup.T ^ n • z : ℍ) := by
    have ht : denom (mapGL ℝ (ModularGroup.T ^ n)) z = 1 := by
      simp [ModularGroup.mapGL_T_zpow_eq_upperRightHom, denom]
    simpa only [ModularGroup.denom_mapGL, ModularGroup.denom_apply, ht, mul_one] using
      denom_mapGL_mul A (ModularGroup.T ^ n) z
  rw [cuspTransform_apply, cuspTransform_apply, mul_smul, hd]

/-- An integral translation of the cusp coordinate preserves boundedness at infinity. -/
@[simp] theorem isBoundedAtImInfty_cuspTransform_mul_T_zpow (k : ℕ) (A : SL(2, ℤ)) (n : ℤ)
    (f : ℍ → ℂ) : IsBoundedAtImInfty (cuspTransform k (A * ModularGroup.T ^ n) f) ↔
      IsBoundedAtImInfty (cuspTransform k A f) := by
  simp only [isBoundedAtImInfty_iff, cuspTransform_mul_T_zpow, modular_T_zpow_smul]
  refine exists_congr fun M ↦ exists_congr fun y ↦ ?_
  refine (AddAction.toPerm (n : ℝ) : Equiv.Perm ℍ).forall_congr fun z ↦ ?_
  simp only [AddAction.toPerm_apply, vadd_im]

/-- An integral translation of the cusp coordinate preserves vanishing at infinity. -/
@[simp] theorem isZeroAtImInfty_cuspTransform_mul_T_zpow (k : ℕ) (A : SL(2, ℤ)) (n : ℤ)
    (f : ℍ → ℂ) : IsZeroAtImInfty (cuspTransform k (A * ModularGroup.T ^ n) f) ↔
      IsZeroAtImInfty (cuspTransform k A f) := by
  simp only [isZeroAtImInfty_iff, cuspTransform_mul_T_zpow, modular_T_zpow_smul]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ exists_congr fun y ↦ ?_
  refine (AddAction.toPerm (n : ℝ) : Equiv.Perm ℍ).forall_congr fun z ↦ ?_
  simp only [AddAction.toPerm_apply, vadd_im]

private theorem exists_cusp_multiplier (A γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 4) :
    ∃ u : ℂ, u ^ 4 = 1 ∧ ∀ z : ℍ, thetaAutomorphy γ (A • z) * Complex.sqrt (denom A z) /
      Complex.sqrt (denom (γ * A : SL(2, ℤ)) z) = u := by
  let D (B : SL(2, ℤ)) (z : ℍ) := Complex.sqrt (denom B z)
  let U (z : ℍ) := thetaAutomorphy γ (A • z) * D A z / D (γ * A) z
  have hU (z : ℍ) : U z ^ 4 = 1 := by
    have hd : denom (γ * A : SL(2, ℤ)) z = denom γ (A • z : ℍ) * denom A z := by
      simpa only [ModularGroup.denom_mapGL, ModularGroup.denom_apply] using denom_mapGL_mul γ A z
    have hs : U z ^ 2 = (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) := by
      unfold U D
      rw [div_pow, mul_pow, Complex.sq_sqrt, Complex.sq_sqrt,
        thetaAutomorphy_sq_of_mem_Gamma0 hγ, ← ModularGroup.denom_apply, mul_assoc,
        ← hd, mul_div_cancel_right₀ _ (denom_ne_zero _ _)]
    rw [show 4 = 2 * 2 by rfl, pow_mul, hs, ← Int.cast_pow,
      χ₄_pow_eq_one_of_even le_rfl even_two hγ, Int.cast_one]
  have hcont (B : SL(2, ℤ)) : Continuous (D B) := by
    simpa only [D, ModularGroup.denom_apply, ofReal_intCast] using
      continuous_sqrt_ofReal_mul_add (B 1 0) (B 1 1)
  have hUcont : Continuous U :=
    (((mdifferentiable_thetaAutomorphy γ).continuous.comp (continuous_const_smul A)).mul
      (hcont A)).div (hcont (γ * A)) fun z ↦ sqrt_eq_zero_iff.not.mpr (denom_ne_zero _ z)
  refine ⟨U UpperHalfPlane.I, hU _, fun z ↦ ?_⟩
  exact isPreconnected_univ.constant_of_mapsTo
    (Polynomial.nthRootsFinset 4 (1 : ℂ)).finite_toSet.isDiscrete hUcont.continuousOn
    (fun w _ ↦ (Polynomial.mem_nthRootsFinset (by decide : 0 < 4) _).mpr (hU w))
    (Set.mem_univ z) (Set.mem_univ UpperHalfPlane.I)

/-- On `Γ₀(4)` the principal-branch transform is the theta slash times a fourth root of
unity independent of the function and the point. -/
theorem exists_cuspTransform_eq_smul_thetaSlash (k : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) :
    ∃ c : ℂ, c ^ 4 = 1 ∧ ∀ f : ℍ → ℂ, cuspTransform k γ f = c • thetaSlash k γ f := by
  obtain ⟨u, hu, he⟩ := exists_cusp_multiplier 1 γ hγ
  refine ⟨u ^ (2 * k + 1), by rw [pow_right_comm, hu, one_pow], fun f ↦ ?_⟩
  funext z
  have hz : thetaAutomorphy γ z / Complex.sqrt (denom γ z) = u := by simpa using he z
  rw [Pi.smul_apply, smul_eq_mul, cuspTransform_apply, thetaSlash_apply, ← hz, div_pow]
  field_simp [thetaAutomorphy_ne_zero]

/-- For `γ ∈ Γ₀(4)`, left multiplication by `γ` scales the transform by a common fourth
root of unity for all functions satisfying the transformation law at `γ`. -/
theorem exists_cuspTransform_mul_left_eq_smul_of_apply_smul (k : ℕ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 4) (A : SL(2, ℤ)) :
    ∃ c : ℂ, c ^ 4 = 1 ∧ ∀ f : ℍ → ℂ,
      (∀ z : ℍ, f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z) →
      cuspTransform k (γ * A) f = c • cuspTransform k A f := by
  obtain ⟨u, hu, hu'⟩ := exists_cusp_multiplier A γ hγ
  refine ⟨u ^ (2 * k + 1), by rw [pow_right_comm, hu, one_pow], fun f hf ↦ ?_⟩
  funext z
  rw [Pi.smul_apply, smul_eq_mul, cuspTransform_apply, mul_smul, hf, cuspTransform_apply,
    ← hu' z, div_pow, mul_pow]
  have hD : Complex.sqrt (denom A z) ≠ 0 := sqrt_eq_zero_iff.not.mpr (denom_ne_zero _ z)
  field_simp

/-- The law on `Γ` suffices to compare transforms for representatives related by `±Γ`,
even before imposing the cusp bound. -/
theorem exists_cuspTransform_mul_left_eq_smul_of_mem_adjoinNegOne (k : ℕ) (hΓ : Γ ≤ Gamma0 4)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ.adjoinNegOne) (A : SL(2, ℤ)) :
    ∃ c : ℂ, c ^ 4 = 1 ∧ ∀ f : ℍ → ℂ,
      (∀ δ ∈ Γ, ∀ z : ℍ, f (δ • z) = thetaAutomorphy δ z ^ (2 * k + 1) * f z) →
      cuspTransform k (γ * A) f = c • cuspTransform k A f := by
  have hγ₀ : γ ∈ Gamma0 4 := by
    rw [← Subgroup.adjoinNegOne_eq_self_iff.mpr (neg_one_mem_Gamma0 (N := 4))]
    exact Subgroup.adjoinNegOne_mono hΓ hγ
  obtain ⟨c, hc, he⟩ := exists_cuspTransform_mul_left_eq_smul_of_apply_smul k hγ₀ A
  exact ⟨c, hc, fun f hf ↦ he f (apply_smul_adjoinNegOne_of_apply_smul hf hγ)⟩

/-- Left multiplication by an element of `±Γ` scales the transform by a fourth root of
unity independent of the form and the point. -/
theorem exists_cuspTransform_mul_left_eq_smul (k : ℕ) (hΓ : Γ ≤ Gamma0 4) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ.adjoinNegOne) (A : SL(2, ℤ)) :
    ∃ c : ℂ, c ^ 4 = 1 ∧ ∀ f : HalfIntegralForm k Γ,
      cuspTransform k (γ * A) f = c • cuspTransform k A f := by
  obtain ⟨c, hc, he⟩ := exists_cuspTransform_mul_left_eq_smul_of_mem_adjoinNegOne k hΓ hγ A
  exact ⟨c, hc, fun f ↦ he f (fun _ ↦ f.apply_smul)⟩

/-- Boundedness of the transform at infinity is invariant under left multiplication by `±Γ`. -/
theorem isBoundedAtImInfty_cuspTransform_mul_left {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z)
    (hΓ : Γ ≤ Gamma0 4) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ.adjoinNegOne) (A : SL(2, ℤ)) :
    IsBoundedAtImInfty (cuspTransform k (γ * A) f) ↔ IsBoundedAtImInfty (cuspTransform k A f) := by
  obtain ⟨c, hc, he⟩ := exists_cuspTransform_mul_left_eq_smul_of_mem_adjoinNegOne k hΓ hγ A
  rw [he f hf]
  simp only [isBoundedAtImInfty_iff, Pi.smul_apply, norm_smul,
    norm_eq_one_of_pow_eq_one hc (by decide), one_mul]

/-- Vanishing of the transform is invariant under left multiplication by `±Γ`. -/
theorem isZeroAtImInfty_cuspTransform_mul_left {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z)
    (hΓ : Γ ≤ Gamma0 4) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ.adjoinNegOne) (A : SL(2, ℤ)) :
    IsZeroAtImInfty (cuspTransform k (γ * A) f) ↔ IsZeroAtImInfty (cuspTransform k A f) := by
  obtain ⟨c, hc, he⟩ := exists_cuspTransform_mul_left_eq_smul_of_mem_adjoinNegOne k hΓ hγ A
  rw [he f hf]
  simp only [isZeroAtImInfty_iff, Pi.smul_apply, norm_smul,
    norm_eq_one_of_pow_eq_one hc (by decide), one_mul]

/-! ### The phase of a cusp stabilizer -/

private theorem exists_cuspPhase (k : ℕ) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ)) :
    ∃ r : Fin 4, ∀ f : ℍ → ℂ,
      (∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z) → ∀ z : ℍ,
      cuspTransform k A f ((Γ.signedWidth A : ℝ) +ᵥ z) =
        cexp (2 * π * I / 4) ^ (r : ℕ) * cuspTransform k A f z := by
  let n := Γ.signedWidth A
  let γ := A * ModularGroup.T ^ n * A⁻¹
  have hγ : γ ∈ Γ.adjoinNegOne := Subgroup.conj_T_pow_signedWidth_mem A
  have he : γ * A = A * ModularGroup.T ^ (n : ℤ) := by
    rw [zpow_natCast]
    exact inv_mul_cancel_right _ _
  obtain ⟨c, hc, hc'⟩ := exists_cuspTransform_mul_left_eq_smul_of_mem_adjoinNegOne k hΓ hγ A
  obtain ⟨r, hr, hr'⟩ := (isPrimitiveRoot_exp 4 (by decide)).eq_pow_of_pow_eq_one hc
  norm_num only [Nat.cast_ofNat] at hr'
  refine ⟨⟨r, hr⟩, fun f hf z ↦ ?_⟩
  simpa only [he, cuspTransform_mul_T_zpow, modular_T_zpow_smul, Int.cast_natCast,
    Pi.smul_apply, smul_eq_mul, Fin.val_mk, hr'] using congrFun (hc' f hf) z

/-- Numerator of the translation phase `r/4` at `A ∞` for weight `k + 1/2`, with the
signed width. It depends only on the group, weight and cusp orbit, not the representative
or the form. -/
def cuspPhase (k : ℕ) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ)) : Fin 4 :=
  (exists_cuspPhase k hΓ A).choose

/-- The theta transformation law alone gives the translation phase at the signed width. -/
theorem cuspTransform_vadd_of_apply_smul {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z)
    (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ)) (z : ℍ) :
    cuspTransform k A f ((Γ.signedWidth A : ℝ) +ᵥ z) =
      cexp (2 * π * I / 4) ^ (cuspPhase k hΓ A : ℕ) * cuspTransform k A f z :=
  (exists_cuspPhase k hΓ A).choose_spec f hf z

/-- Translation by the signed width multiplies the transform by the indicated fourth root
of unity. -/
theorem cuspTransform_vadd (f : HalfIntegralForm k Γ) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ))
    (z : ℍ) : cuspTransform k A f ((Γ.signedWidth A : ℝ) +ᵥ z) =
      cexp (2 * π * I / 4) ^ (cuspPhase k hΓ A : ℕ) * cuspTransform k A f z :=
  cuspTransform_vadd_of_apply_smul (fun _ ↦ f.apply_smul) hΓ A z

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
    (pow_ne_zero _ (sqrt_eq_zero_iff.not.mpr (denom_ne_zero _ z)))

/-- The phase numerator in weight `k + 1/2` is `2k+1` times the weight-`1/2` numerator
modulo four. -/
theorem val_cuspPhase_eq_mul_mod (k : ℕ) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ)) :
    (cuspPhase k hΓ A : ℕ) = (2 * k + 1) * (cuspPhase 0 hΓ A : ℕ) % 4 := by
  have hpow (z : ℍ) : cuspTransform k A (thetaPow k (Γ := Γ)) z =
      cuspTransform 0 A (thetaPow 0 (Γ := Γ)) z ^ (2 * k + 1) := by
    simp only [cuspTransform_apply, thetaPow_apply, mul_zero, zero_add, pow_one, div_pow]
  have hζ := (isPrimitiveRoot_exp 4 (by decide)).pow_eq_one
  norm_num only [Nat.cast_ofNat] at hζ
  suffices cuspPhase k hΓ A =
      ⟨(2 * k + 1) * (cuspPhase 0 hΓ A : ℕ) % 4, Nat.mod_lt _ (by decide)⟩ from
    congrArg Fin.val this
  rw [cuspPhase_eq_iff k hΓ _ _ UpperHalfPlane.I, hpow, hpow, cuspTransform_vadd _ hΓ,
    mul_pow, Fin.val_mk, ← pow_eq_pow_mod _ hζ, Nat.mul_comm (2 * k + 1), pow_mul]

/-- The phase is invariant under left multiplication by elements of `±Γ`. -/
theorem cuspPhase_mul_left (k : ℕ) (hΓ : Γ ≤ Gamma0 4) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ.adjoinNegOne) (A : SL(2, ℤ)) :
    cuspPhase k hΓ (γ * A) = cuspPhase k hΓ A := by
  obtain ⟨c, _, hc⟩ := exists_cuspTransform_mul_left_eq_smul k hΓ hγ A
  rw [cuspPhase_eq_iff k hΓ _ _ UpperHalfPlane.I, Subgroup.signedWidth_mul_left hγ, hc]
  simp only [Pi.smul_apply, smul_eq_mul, cuspTransform_vadd _ hΓ, mul_left_comm]

/-- Translating the cusp coordinate by an integer does not change the phase. -/
@[simp] theorem cuspPhase_mul_T_zpow (k : ℕ) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ)) (n : ℤ) :
    cuspPhase k hΓ (A * ModularGroup.T ^ n) = cuspPhase k hΓ A := by
  rw [cuspPhase_eq_iff k hΓ _ _ UpperHalfPlane.I, Subgroup.signedWidth_mul_T_zpow]
  simp only [cuspTransform_mul_T_zpow, modular_T_zpow_smul]
  rw [vadd_comm, cuspTransform_vadd _ hΓ]

/-- Changing the sign of a cusp representative does not change the phase. -/
@[simp] theorem cuspPhase_neg (k : ℕ) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ)) :
    cuspPhase k hΓ (-A) = cuspPhase k hΓ A := by
  simpa only [neg_one_mul] using cuspPhase_mul_left k hΓ Γ.neg_one_mem_adjoinNegOne A

/-- At infinity the phase is zero, even if the group does not contain `T`. -/
@[simp] theorem cuspPhase_one (k : ℕ) (hΓ : Γ ≤ Gamma0 4) : cuspPhase k hΓ 1 = 0 := by
  rw [cuspPhase_eq_iff k hΓ 1 0 UpperHalfPlane.I]
  simp only [cuspTransform_one, thetaPow_apply, Fin.val_zero, pow_zero, one_mul, coe_vadd,
    ofReal_natCast, mul_add]
  rw [mul_comm (2 : ℂ) (Γ.signedWidth 1 : ℂ), add_comm,
    periodic_jacobiTheta.nat_mul (Γ.signedWidth 1) _]

/-! ### Fourier expansion and vanishing -/

/-- At a cusp of positive width, boundedness of the transform is equivalent to an expansion
with nonnegative shifted exponents. No bound at the other cusps is required. -/
theorem isBoundedAtImInfty_cuspTransform_iff_exists_hasSum {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ))
    (hA : 0 < Γ.signedWidth A) :
    IsBoundedAtImInfty (cuspTransform k A f) ↔ ∃ c : ℕ → ℂ, ∀ z : ℍ,
      HasSum (fun n ↦ c n * qParam (4 * Γ.signedWidth A) z ^ (4 * n + cuspPhase k hΓ A))
        (cuspTransform k A f z) := by
  simpa only [Nat.cast_ofNat] using UpperHalfPlane.isBoundedAtImInfty_iff_exists_hasSum_of_vadd
    (Nat.cast_pos.mpr hA) (cuspPhase k hΓ A).isLt (cuspTransform_vadd_of_apply_smul hf hΓ A)
    (hhol.cuspTransform A)

/-- For a finite-index group the branch-free cusp bound is equivalent to the existence
of Shimura's shifted expansions at every cusp. -/
theorem boundedAtCusps_iff_exists_hasSum_cuspTransform [Γ.FiniteIndex] {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hΓ : Γ ≤ Gamma0 4) :
    BoundedAtCusps k f ↔ ∀ A : SL(2, ℤ), ∃ c : ℕ → ℂ, ∀ z : ℍ,
      HasSum (fun n ↦ c n * qParam (4 * Γ.signedWidth A) z ^ (4 * n + cuspPhase k hΓ A))
        (cuspTransform k A f z) := by
  rw [boundedAtCusps_iff_cuspTransform]
  exact forall_congr' fun A ↦ isBoundedAtImInfty_cuspTransform_iff_exists_hasSum hf hhol hΓ A
    (Subgroup.signedWidth_pos A)

/-- At a cusp of positive width, vanishing is equivalent to a shifted expansion with
no constant term. Only phase zero requires a condition on the first coefficient. -/
theorem isZeroAtImInfty_cuspTransform_iff_exists_hasSum {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hΓ : Γ ≤ Gamma0 4) (A : SL(2, ℤ))
    (hA : 0 < Γ.signedWidth A) :
    IsZeroAtImInfty (cuspTransform k A f) ↔ ∃ c : ℕ → ℂ, (cuspPhase k hΓ A = 0 → c 0 = 0) ∧
      ∀ z : ℍ, HasSum (fun n ↦ c n * qParam (4 * Γ.signedWidth A) z ^ (4 * n + cuspPhase k hΓ A))
        (cuspTransform k A f z) := by
  simpa only [Nat.cast_ofNat, Fin.val_eq_zero_iff] using
    UpperHalfPlane.isZeroAtImInfty_iff_exists_hasSum_of_vadd (Nat.cast_pos.mpr hA)
      (cuspPhase k hΓ A).isLt (cuspTransform_vadd_of_apply_smul hf hΓ A) (hhol.cuspTransform A)

/-- For a finite-index group the branch-free vanishing condition is equivalent to shifted
expansions without constant terms at every cusp. -/
theorem zeroAtCusps_iff_exists_hasSum_cuspTransform [Γ.FiniteIndex] {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = thetaAutomorphy γ z ^ (2 * k + 1) * f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hΓ : Γ ≤ Gamma0 4) :
    ZeroAtCusps k f ↔ ∀ A : SL(2, ℤ), ∃ c : ℕ → ℂ, (cuspPhase k hΓ A = 0 → c 0 = 0) ∧
      ∀ z : ℍ, HasSum (fun n ↦ c n * qParam (4 * Γ.signedWidth A) z ^ (4 * n + cuspPhase k hΓ A))
        (cuspTransform k A f z) := by
  rw [zeroAtCusps_iff_cuspTransform]
  exact forall_congr' fun A ↦ isZeroAtImInfty_cuspTransform_iff_exists_hasSum hf hhol hΓ A
    (Subgroup.signedWidth_pos A)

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
  have ht := UpperHalfPlane.isZeroAtImInfty_iff_of_hasSum_qParam_pow_mul_add hh (by decide : 0 < 4)
    (r := (cuspPhase k hΓ A : ℕ)) (c := fun n ↦
      (qExpansion (4 * Γ.signedWidth A) (cuspTransform k A f)).coeff (4 * n + cuspPhase k hΓ A))
    (f := cuspTransform k A f) (by
      simpa only [Nat.cast_ofNat] using f.hasSum_cuspTransform hΓ A hA)
  rw [ht, Fin.val_eq_zero_iff]
  exact forall_congr' fun hr ↦ by simp [hr]

/-- A form on a finite-index subgroup is cuspidal exactly when the constant terms at
all phase-zero cusps vanish. -/
theorem isCuspForm_iff_qExpansion_coeff_zero_cuspTransform_eq_zero [Γ.FiniteIndex]
    (hΓ : Γ ≤ Gamma0 4) {f : HalfIntegralForm k Γ} :
    IsCuspForm f ↔ ∀ A : SL(2, ℤ), cuspPhase k hΓ A = 0 →
      (qExpansion (4 * Γ.signedWidth A) (cuspTransform k A f)).coeff 0 = 0 := by
  rw [isCuspForm_iff, zeroAtCusps_iff_cuspTransform]
  exact forall_congr' fun A ↦ f.isZeroAtImInfty_cuspTransform_iff hΓ A (Subgroup.signedWidth_pos A)

end TauCeti.HalfIntegralForm
