/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Twist.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum.Imprimitive
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Vanishing twists of level-one cusp forms

Let `f = ∑ aₙ qⁿ` be a cusp form of level one and `Φ : ZMod M → ℂ` a function with
`Φ(n) aₙ = 0` for every `n`, so that the twist `f ⊗ Φ` vanishes. The twist is the combination
`M⁻¹ ∑_{a mod M} 𝓕Φ(a) f(τ + a / M)` of translates of `f`. Replacing `τ` by `-1 / z` and writing
`a / M = u / D` in lowest terms, the modularity of `f` under a matrix `[u, b; D, d]` of `SL(2, ℤ)`
turns `f(u / D - 1 / z)` into `(z / D)ᵏ f((z - d D) / D²)`. Divided by `(z / M)ᵏ e(z / M²)`, this
tends to `a₁ e(-d / M)` as `Im z → ∞` when `D = M`, and to `0` when `D < M`. Since `D = M`
exactly when `a` is a unit, with `d ≡ a⁻¹ (mod M)`, the vanishing of the twist gives
`a₁ ∑_{u ∈ (ℤ/M)ˣ} 𝓕Φ(u) e(-u⁻¹ / M) = 0`. This is the coefficient of `e(z / M²)` in the
expansion of `f ⊗ Φ` at the cusp `0`.

For a primitive Dirichlet character `ψ ≠ 1` modulo `M` and `Φ = 1 - ψ`, the sum is
`μ(M)² - τ(ψ)²`, which is nonzero because `|τ(ψ)|² = M > 1 ≥ μ(M)²`. Hence a level-one cusp form
whose coefficients prime to `M` are unchanged by multiplication by `ψ` has `a₁ = 0`. In particular
a normalised level-one eigenform is not its own twist by a nontrivial character.

## Main results

* `CuspForm.qExpansion_coeff_one_mul_sum_units_dft_eq_zero`: if `Φ(n) aₙ(f) = 0` for all `n`,
  then `a₁(f) ∑_{u ∈ (ℤ/M)ˣ} 𝓕Φ(u) e(-u⁻¹ / M) = 0`.
* `DirichletCharacter.IsPrimitive.sum_units_dft_mul_stdAddChar_neg_inv`,
  `DirichletCharacter.sum_units_dft_one_mul_stdAddChar_neg_inv`: the sum for a primitive character
  is `τ(ψ)²`, and for the trivial character it is `μ(M)²`.
* `CuspForm.qExpansion_coeff_one_eq_zero_of_isPrimitive`: if `ψ ≠ 1` is primitive modulo `M` and
  `ψ(n) aₙ(f) = aₙ(f)` for all `n` prime to `M`, then `a₁(f) = 0`.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. 48 (1978), 221–243, §3.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  Proposition 3.64.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ZMod Filter Topology Complex

open scoped MatrixGroups ModularForm Real

namespace TauCeti

variable {M : ℕ} {k : ℤ}

private lemma im_sub_mul_div_sq (D d : ℤ) (z : ℍ) :
    (((z : ℂ) - d * D) / (D : ℂ) ^ 2).im = z.im / (D : ℝ) ^ 2 := by
  rw [show (D : ℂ) ^ 2 = ((D ^ 2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
  simp

/-- The point `(z - d D) / D²` of the upper half-plane, for `D > 0`. -/
private noncomputable def cuspZeroPoint (D d : ℤ) (hD : 0 < D) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) - d * D) / (D : ℂ) ^ 2, by
    rw [im_sub_mul_div_sq]
    exact div_pos z.im_pos (by positivity)⟩

private lemma coe_cuspZeroPoint (D d : ℤ) (hD : 0 < D) (z : ℍ) :
    (cuspZeroPoint D d hD z : ℂ) = ((z : ℂ) - d * D) / (D : ℂ) ^ 2 := rfl

private lemma tendsto_cuspZeroPoint (D d : ℤ) (hD : 0 < D) :
    Tendsto (cuspZeroPoint D d hD) atImInfty atImInfty := by
  refine tendsto_comap_iff.2 ?_
  have him (z : ℍ) : (cuspZeroPoint D d hD z).im = z.im / (D : ℝ) ^ 2 := by
    rw [← coe_im, coe_cuspZeroPoint, im_sub_mul_div_sq]
  simpa [Function.comp_def, him] using
    (tendsto_comap.atTop_div_const (by positivity : (0 : ℝ) < (D : ℝ) ^ 2) :
      Tendsto (fun z : ℍ ↦ z.im / (D : ℝ) ^ 2) atImInfty atTop)

/-- Modularity of a level-one form under `[u, b; D, d] ∈ SL(2, ℤ)`, evaluated at
`(z - d D) / D²`: `f(u / D - 1 / z) = (z / D)ᵏ f((z - d D) / D²)`. -/
private lemma apply_vadd_S_smul (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) {u b D d : ℤ}
    (hD : 0 < D) (h : u * d - b * D = 1) (z : ℍ) :
    f (((u : ℝ) / D) +ᵥ ModularGroup.S • z) =
      ((z : ℂ) / D) ^ k * f (cuspZeroPoint D d hD z) := by
  let γ : SL(2, ℤ) := ⟨!![u, b; D, d], by simp [Matrix.det_fin_two_of]; linarith⟩
  have hγ : γ ∈ Gamma1 1 := by
    rw [Gamma1_mem]
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have key : γ • cuspZeroPoint D d hD z = ((u : ℝ) / D) +ᵥ ModularGroup.S • z := by
    ext
    rw [coe_specialLinearGroup_apply, coe_vadd, modular_S_smul]
    simp [γ, coe_cuspZeroPoint]
    field_simp
    have hC : (u : ℂ) * d - b * D = 1 := by exact_mod_cast h
    rw [sub_add_cancel, mul_div_cancel_left₀ _ hz]
    linear_combination (-(D : ℂ)) * hC
  rw [← key, SlashInvariantForm.slash_action_eqn_SL'' f hγ, ModularGroup.denom_apply]
  congr 1
  simp [γ, coe_cuspZeroPoint]
  field_simp
  rw [sub_add_cancel]

private lemma qParam_cuspZeroPoint_div {D d : ℤ} (hD : 0 < D) (z : ℍ) {h : ℝ} (hh : h ≠ 0) :
    Function.Periodic.qParam 1 (cuspZeroPoint D d hD z) / Function.Periodic.qParam (h ^ 2) z =
      exp (2 * π * I * z * (1 / (D : ℂ) ^ 2 - 1 / (h : ℂ) ^ 2)) *
        exp (-(2 * π * I * d / D)) := by
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_sub, ← Complex.exp_add,
    coe_cuspZeroPoint]
  congr 1
  push_cast
  field_simp
  ring

/-- The contribution of one translate `f(u / D - 1 / z)` at the cusp `0`: after division by
`(z / M)ᵏ e(z / M²)` it tends to `a₁ e(-d / M)` when `D = M`, and to `0` when `D < M`. -/
private lemma tendsto_apply_vadd_S_smul (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k)
    {u b D d : ℤ} (hD : 0 < D) (h : u * d - b * D = 1) (hDM : D ≤ M) :
    Tendsto (fun z : ℍ ↦ ((M : ℂ) / z) ^ k * f (((u : ℝ) / D) +ᵥ ModularGroup.S • z) /
        Function.Periodic.qParam ((M : ℝ) ^ 2) z) atImInfty
      (𝓝 (if D = M then (qExpansion 1 f).coeff 1 * exp (-(2 * π * I * d / M)) else 0)) := by
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hM : (M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < D := by exact_mod_cast hD
    have : (D : ℝ) ≤ M := by exact_mod_cast hDM
    linarith
  set c : ℂ := 1 / (D : ℂ) ^ 2 - 1 / ((M : ℝ) : ℂ) ^ 2 with hc
  have hfun (z : ℍ) : ((M : ℂ) / z) ^ k * f (((u : ℝ) / D) +ᵥ ModularGroup.S • z) /
      Function.Periodic.qParam ((M : ℝ) ^ 2) z =
        ((M : ℂ) / D) ^ k * (f (cuspZeroPoint D d hD z) /
          Function.Periodic.qParam 1 (cuspZeroPoint D d hD z)) *
            (exp (2 * π * I * z * c) * exp (-(2 * π * I * d / D))) := by
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    rw [apply_vadd_S_smul f hD h, hc, ← qParam_cuspZeroPoint_div hD z hM, ← mul_assoc,
      ← mul_zpow, show (M : ℂ) / z * (z / D) = M / D by field_simp]
    have hq : Function.Periodic.qParam 1 (cuspZeroPoint D d hD z : ℂ) ≠ 0 :=
      Function.Periodic.qParam_ne_zero _
    field_simp
  simp_rw [hfun]
  -- `f(w) / e(w) → a₁` as `Im w → ∞`
  have hf := (TauCeti.UpperHalfPlane.tendsto_div_qParam_atImInfty one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma1_map 1))
    (ModularFormClass.analyticAt_cuspFunction_zero f one_pos
      (one_mem_strictPeriods_Gamma1_map 1)).differentiableAt
    (CuspFormClass.qExpansion_coeff_zero f one_pos (one_mem_strictPeriods_Gamma1_map 1))).comp
      (tendsto_cuspZeroPoint D d hD)
  split_ifs with hDM'
  · -- `D = M`: the exponential factor is the constant `e(-d / M)`
    have hDM'' : (D : ℂ) = M := by exact_mod_cast hDM'
    have hc0 : c = 0 := by rw [hc, hDM'']; push_cast; ring
    convert (hf.const_mul (((M : ℂ) / D) ^ k)).mul_const (exp (-(2 * π * I * d / D))) using 2
    · simp [hc0, mul_assoc]
    · rw [hDM'', div_self (by rwa [← hDM'']), one_zpow, one_mul]
  · -- `D < M`: the exponential factor is a `q`-parameter, which tends to `0`
    have hlt : (D : ℝ) < M :=
      lt_of_le_of_ne (by exact_mod_cast hDM) (by exact_mod_cast hDM')
    have hcr : 0 < 1 / (D : ℝ) ^ 2 - 1 / (M : ℝ) ^ 2 :=
      sub_pos.2 (one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_left₀ hlt (by exact_mod_cast hD.le) two_ne_zero))
    have hq (z : ℍ) : exp (2 * π * I * z * c) =
        Function.Periodic.qParam (1 / (D : ℝ) ^ 2 - 1 / (M : ℝ) ^ 2)⁻¹ z := by
      rw [Function.Periodic.qParam, hc, Complex.ofReal_inv, div_inv_eq_mul]
      norm_cast
    simp_rw [hq]
    simpa using (hf.const_mul (((M : ℂ) / D) ^ k)).mul
      ((UpperHalfPlane.qParam_tendsto_atImInfty (inv_pos.2 hcr)).mul_const
        (exp (-(2 * π * I * d / D))))

/-- Writing `a / M` in lowest terms `u / D` and completing `(u, D)` to a matrix `[u, b; D, d]` of
`SL(2, ℤ)`. Then `D = M` exactly when `a` is a unit, and then `d ≡ a⁻¹ (mod M)`. -/
private lemma exists_lowestTerms [NeZero M] (a : ZMod M) :
    ∃ u b D d : ℤ, 0 < D ∧ D ≤ M ∧ u * d - b * D = 1 ∧
      (a.val : ℝ) / M = (u : ℝ) / D ∧ (D = M ↔ IsUnit a) ∧ (IsUnit a → (d : ZMod M) = a⁻¹) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set g := a.val.gcd M with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hM
  have hunit : IsUnit a ↔ g = 1 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [ZMod.isUnit_iff_coprime]
  obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_div_gcd_div_gcd hg0)
  refine ⟨(a.val / g : ℕ), -y, (M / g : ℕ), x,
    by exact_mod_cast Nat.div_pos (Nat.gcd_le_right _ hM) hg0,
    by exact_mod_cast Nat.div_le_self M g, by linear_combination hxy, ?_, ?_, fun ha ↦ ?_⟩
  · rw [Int.cast_natCast, Int.cast_natCast,
      Nat.cast_div (hg ▸ Nat.gcd_dvd_left _ _ : g ∣ a.val) (by exact_mod_cast hg0.ne'),
      Nat.cast_div (hg ▸ Nat.gcd_dvd_right _ _ : g ∣ M) (by exact_mod_cast hg0.ne')]
    have : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  · rw [hunit, Nat.cast_inj, Nat.div_eq_self]
    simp [hM.ne']
  · -- for `g = 1`, reducing `x a + y M = 1` modulo `M` gives `x a = 1`
    refine (ZMod.inv_eq_of_mul_eq_one M a _ ?_).symm
    have := congrArg (Int.cast : ℤ → ZMod M) hxy
    rw [show a.val.gcd M = 1 from hunit.1 ha, Nat.div_one, Nat.div_one] at this
    push_cast at this
    rw [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val] at this
    rw [mul_comm, this]

/-- **A vanishing twist of a level-one cusp form, at the cusp `0`.** If `Φ : ZMod M → ℂ` satisfies
`Φ(n) aₙ(f) = 0` for every `n`, so that the twist `f ⊗ Φ` vanishes, then
`a₁(f) ∑_{u ∈ (ℤ/M)ˣ} 𝓕Φ(u) e(-u⁻¹ / M) = 0`. The left side is `Mᵏ` times the coefficient of
`e(z / M²)` in `z⁻ᵏ (f ⊗ Φ)(-1 / z)`. -/
theorem _root_.CuspForm.qExpansion_coeff_one_mul_sum_units_dft_eq_zero [NeZero M]
    (Φ : ZMod M → ℂ) (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k)
    (hΦ : ∀ n : ℕ, Φ n * (qExpansion 1 f).coeff n = 0) :
    (qExpansion 1 f).coeff 1 * ∑ u : (ZMod M)ˣ, 𝓕 Φ u * stdAddChar (-(u : ZMod M)⁻¹) = 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  -- the twist `f ⊗ Φ` vanishes identically
  have hsum (τ : ℍ) : ∑ a : ZMod M, 𝓕 Φ a * f (((a.val : ℝ) / M) +ᵥ τ) = 0 := by
    have : Fact (IsCusp OnePoint.infty ((Gamma1 (M * M)).map (mapGL ℝ))) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (one_mem_strictPeriods_Gamma1_map _)⟩
    have hT := ModularForm.hasSum_qExpansion
      (CuspForm.twist Φ (N := 1) (L := M * M) (by simp) dvd_rfl f) one_pos
      (one_mem_strictPeriods_Gamma1_map (M * M)) τ
    simp only [CuspForm.qExpansion_twist_coeff, hΦ, zero_mul] at hT
    have h0 := hT.unique hasSum_zero
    rw [CuspForm.twist_apply] at h0
    exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hM0)
  -- so does its expansion at the cusp `0`, whose limits are computed translate by translate
  choose u b D d hD hDM hdet hval hunit hinv using exists_lowestTerms (M := M)
  have hlim := tendsto_finsetSum Finset.univ fun a _ ↦
    (tendsto_apply_vadd_S_smul f (hD a) (hdet a) (hDM a)).const_mul (𝓕 Φ a)
  have hzero (z : ℍ) : ∑ a, 𝓕 Φ a * (((M : ℂ) / z) ^ k *
      f (((u a : ℝ) / D a) +ᵥ ModularGroup.S • z) /
        Function.Periodic.qParam ((M : ℝ) ^ 2) z) = 0 := by
    calc _ = ((M : ℂ) / z) ^ k / Function.Periodic.qParam ((M : ℝ) ^ 2) z *
          ∑ a : ZMod M, 𝓕 Φ a * f (((a.val : ℝ) / M) +ᵥ ModularGroup.S • z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hval a]
          ring
      _ = 0 := by rw [hsum, mul_zero]
  have h := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun z ↦ (hzero z).symm)
  -- only the units survive in the limit; sum over them with the trivial character
  have hunits : ∑ u : (ZMod M)ˣ, (qExpansion 1 f).coeff 1 *
      (𝓕 Φ u * stdAddChar (-(u : ZMod M)⁻¹)) = ∑ a, (1 : MulChar (ZMod M) ℂ) a *
        ((qExpansion 1 f).coeff 1 * (𝓕 Φ a * stdAddChar (-a⁻¹))) := by
    rw [MulChar.sum_mul_eq_sum_units]
    simp only [MulChar.one_apply_coe, one_mul]
  rw [Finset.mul_sum, hunits]
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans h
  by_cases ha : IsUnit a
  · simp only [ha, (hunit a).2 ha, ↓reduceIte, MulChar.one_apply, one_mul]
    rw [← hinv a ha, ← Int.cast_neg, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  · simp [mt (hunit a).1 ha, MulChar.map_nonunit _ ha]

/-! ### The coefficient at the cusp `0` of twists by Dirichlet characters -/

/-- For a primitive Dirichlet character `ψ` modulo `M`,
`∑_{u ∈ (ℤ/M)ˣ} 𝓕ψ(u) e(-u⁻¹ / M) = τ(ψ)²`. -/
theorem _root_.DirichletCharacter.IsPrimitive.sum_units_dft_mul_stdAddChar_neg_inv [NeZero M]
    {ψ : DirichletCharacter ℂ M} (hψ : ψ.IsPrimitive) :
    ∑ u : (ZMod M)ˣ, 𝓕 ψ u * stdAddChar (-(u : ZMod M)⁻¹) = gaussSum ψ stdAddChar ^ 2 := by
  -- `𝓕ψ = τ(ψ) ψ⁻¹(-·)`, and reindexing by `u ↦ -u⁻¹` leaves `τ(ψ) ∑_u ψ(u) e(u / M)`
  simp_rw [hψ.fourierTransform_eq_inv_mul_gaussSum, ZMod.inv_coe_unit]
  rw [sq, MulChar.gaussSum_eq_sum_units ψ stdAddChar, Finset.mul_sum,
    ← MulChar.gaussSum_eq_sum_units]
  refine Fintype.sum_equiv ((Equiv.inv (ZMod M)ˣ).trans (Equiv.neg (ZMod M)ˣ)) _ _ fun u ↦ ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.neg_apply, Units.val_neg]
  rw [MulChar.inv_apply, ← Units.val_neg, Ring.inverse_unit, inv_neg, Units.val_neg]
  ring

/-- For the trivial character modulo `M`, `∑_{u ∈ (ℤ/M)ˣ} 𝓕1(u) e(-u⁻¹ / M) = μ(M)²`. -/
theorem _root_.DirichletCharacter.sum_units_dft_one_mul_stdAddChar_neg_inv [NeZero M] :
    ∑ u : (ZMod M)ˣ, 𝓕 ⇑(1 : DirichletCharacter ℂ M) u * stdAddChar (-(u : ZMod M)⁻¹) =
      (ArithmeticFunction.moebius M : ℂ) ^ 2 := by
  -- both `𝓕1(u)` and `∑_u e(-u⁻¹ / M)` are the Gauss sum `μ(M)` of the trivial character
  set Φ : ZMod M → ℂ := ⇑(1 : DirichletCharacter ℂ M)
  have hconst (u : (ZMod M)ˣ) : 𝓕 Φ u = 𝓕 Φ 1 := by
    have hΦ : (fun j ↦ Φ ((u⁻¹ : (ZMod M)ˣ) * j)) = Φ := funext fun j ↦ by
      simp only [Φ, map_mul, MulChar.one_apply_coe, one_mul]
    have h := ZMod.dft_comp_unitMul Φ u⁻¹ 1
    rwa [hΦ, inv_inv, mul_one, eq_comm] at h
  have hF1 : 𝓕 Φ 1 = ArithmeticFunction.moebius M := by
    have h := gaussSum_mulShift (1 : DirichletCharacter ℂ M) stdAddChar (-1)
    rw [MulChar.one_apply_coe, one_mul, DirichletCharacter.gaussSum_one, Units.val_neg,
      Units.val_one] at h
    rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift, h]
  have hsum : ∑ u : (ZMod M)ˣ, stdAddChar (-(u : ZMod M)⁻¹) = 𝓕 Φ 1 := by
    rw [ZMod.dft_apply]
    simp_rw [mul_one, smul_eq_mul, mul_comm (stdAddChar _)]
    rw [MulChar.sum_mul_eq_sum_units]
    exact Fintype.sum_equiv (Equiv.inv (ZMod M)ˣ) _ _ fun u ↦ by
      simp [ZMod.inv_coe_unit]
  simp_rw [hconst, ← Finset.mul_sum, hsum, hF1, sq]

/-- **A level-one cusp form is not its own twist by a nontrivial primitive character.** If
`ψ ≠ 1` is a primitive Dirichlet character modulo `M` and `ψ(n) aₙ(f) = aₙ(f)` for every `n`
prime to `M`, then `a₁(f) = 0`. -/
theorem _root_.CuspForm.qExpansion_coeff_one_eq_zero_of_isPrimitive [NeZero M]
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) {ψ : DirichletCharacter ℂ M}
    (hψ : ψ.IsPrimitive) (hψ1 : ψ ≠ 1)
    (h : ∀ n : ℕ, n.Coprime M → ψ n * (qExpansion 1 f).coeff n = (qExpansion 1 f).coeff n) :
    (qExpansion 1 f).coeff 1 = 0 := by
  -- the twist by `1 - ψ` vanishes; its coefficient at the cusp `0` is `a₁(f) (μ(M)² - τ(ψ)²)`
  set Φ : ZMod M → ℂ := ⇑(1 : DirichletCharacter ℂ M) - ⇑ψ with hΦdef
  have hΦ (n : ℕ) : Φ n * (qExpansion 1 f).coeff n = 0 := by
    by_cases hn : n.Coprime M
    · have hu : IsUnit (n : ZMod M) := (ZMod.isUnit_iff_coprime n M).2 hn
      simp [Φ, MulChar.one_apply hu, sub_mul, h n hn]
    · have hu : ¬IsUnit (n : ZMod M) := mt (ZMod.isUnit_iff_coprime n M).1 hn
      simp [Φ, MulChar.map_nonunit _ hu]
  have key := CuspForm.qExpansion_coeff_one_mul_sum_units_dft_eq_zero Φ f hΦ
  rw [hΦdef, map_sub] at key
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    DirichletCharacter.sum_units_dft_one_mul_stdAddChar_neg_inv,
    hψ.sum_units_dft_mul_stdAddChar_neg_inv] at key
  refine (mul_eq_zero.1 key).resolve_right fun h0 ↦ ?_
  -- `‖μ(M)²‖ ≤ 1 < M = ‖τ(ψ)²‖`
  have hM1 : M ≠ 1 := fun hM ↦ hψ1 (DirichletCharacter.level_one' ψ hM)
  have hM2 : (1 : ℝ) < M := by
    have := NeZero.ne M
    exact_mod_cast (show 1 < M by omega)
  have hτ : ‖gaussSum ψ stdAddChar ^ 2‖ = M := by
    rw [norm_pow, hψ.norm_gaussSum (ZMod.isPrimitive_stdAddChar M),
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have hμ : ‖(ArithmeticFunction.moebius M : ℂ) ^ 2‖ ≤ 1 := by
    rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
    split_ifs <;> simp
  rw [sub_eq_zero.1 h0, hτ] at hμ
  linarith

end TauCeti
