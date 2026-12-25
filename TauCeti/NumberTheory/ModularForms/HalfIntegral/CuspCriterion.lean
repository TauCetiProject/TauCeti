/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.Fricke
import TauCeti.NumberTheory.ModularForms.BoundedAtCusp
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.HalfIntegral.Product
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.QExpansion.Irregular

/-!
# The cusps `1/2` and `0` of forms of half-integral weight on `Γ ⊇ Γ₁(4)`

Let `f` be a form of weight `k + 1/2` on a group `Γ ⊇ Γ₁(4)`. Its square `f²` is a form of the
odd weight `2k + 1` on `Γ ∩ Γ₁(4)` (`TauCeti.HalfIntegralForm.mul_slash_of_mem_Gamma1`), and the
cusp quotients of `f` tend to `0` exactly when the corresponding slashes of `f²` do
(`TauCeti.HalfIntegralForm.isZeroAtImInfty_cuspQuotient_iff_mul_self_slash`). Every cusp of
`Γ₁(4)` is `Γ₀(4)`-equivalent to `∞`, `0` or `1/2`.

**The cusp `1/2` is irregular.** If the lower-left entry of `A ∈ SL(2, ℤ)` is `2` modulo `4`, then
`A (-T) A⁻¹` lies in `Γ₁(4)` (`TauCeti.mul_neg_T_mul_inv_mem_Gamma1_four`), so the translate
`G = f² ∣[2k+1] A` is a form of odd weight on a group containing `-T`. Only the `e(nz/2)` with `n`
of the parity of the weight occur in its expansion
(`TauCeti.ModularForm.qExpansion_coeff_eq_zero_of_parity_ne`), so its constant term vanishes and
`G → 0`. Hence the cusp quotient of `f` at `A` tends to `0`. Classically: the theta multiplier
gives the cusp `1/2` the phase `κ = (2k+1)/4 ∉ ℤ`, so no constant term can occur there.

**The cusp criterion.** Every `A ∈ SL(2, ℤ)` lies in `Γ₀(4) B T^m`, where `B = 1` when `4 ∣ c`,
`B = (1 0; 2 1)` when `c ≡ 2 (mod 4)` and `B = S` when `c` is odd. The quotient
`|f|² / |c z + d|^{2k+1}` does not change under `Γ₀(4) = ±Γ₁(4)` on the left
(`TauCeti.mem_Gamma1_or_neg_mem_Gamma1_of_mem_Gamma0_four`) or `T` on the right. So vanishing at
every cusp reduces to vanishing at `∞` and at `0`, and vanishing at `0` is vanishing of `W₄ f` at
`∞`, since `W (w / 4) = S w`.

## Main results

* `TauCeti.HalfIntegralForm.isZeroAtImInfty_of_emod_four_eq_two`: the cusp `1/2` is irregular:
  every form of weight `k + 1/2` on `Γ ⊇ Γ₁(4)` vanishes at every `A` with `c ≡ 2 (mod 4)`.
* `TauCeti.HalfIntegralForm.isCuspForm_iff_coeff_zero_frickeOperator`: for `Γ₁(4) ≤ Γ ≤ Γ₀(4)`
  normalized by `W₄`, `f` is a cusp form exactly when `a_f(0) = 0` and `a_{W₄ f}(0) = 0`.

## References

* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §1.
* H. Cohen and J. Oesterlé, *Dimensions des espaces de formes modulaires*, Lecture Notes in
  Math. **627** (1977), 69–78.
-/

public section

open Complex Filter UpperHalfPlane CongruenceSubgroup ModularForm
open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti

namespace HalfIntegralForm

variable {k : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-! ### The action of `Γ₀(4)` on the square -/

/-- For `γ ∈ Γ₁(4)` and `Γ ⊇ Γ₁(4)`, the square of a form of weight `k + 1/2` on `Γ` changes sign
under `-γ` in the odd weight `2k + 1`. -/
private theorem mul_self_slash_neg (hΓ : Gamma1 4 ≤ Γ) (f : HalfIntegralForm k Γ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 4) : (⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] (-γ) = -(⇑f * ⇑f) := by
  ext z
  have h := congrFun (mul_slash_of_mem_Gamma1 f f (hΓ hγ) hγ) z
  have hodd : Odd (-(k + k + 1 : ℤ)) := ⟨-(k : ℤ) - 1, by ring⟩
  rw [SL_slash_apply] at h ⊢
  have hd : denom ((-γ : SL(2, ℤ)) : GL (Fin 2) ℝ) z = -denom (γ : GL (Fin 2) ℝ) z := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    ring
  rw [ModularGroup.SL_neg_smul, hd, hodd.neg_zpow, Pi.neg_apply, ← h]
  ring

/-- For `γ ∈ Γ₀(4)` and `Γ ⊇ Γ₁(4)`, the square `F = f²` of a form of weight `k + 1/2` on `Γ`
satisfies `F ∣ γ = ±F`, so `F ∣ (γ A)` vanishes at `i∞` exactly when `F ∣ A` does. -/
private theorem isZeroAtImInfty_mul_self_slash_mul_iff (hΓ : Gamma1 4 ≤ Γ)
    (f : HalfIntegralForm k Γ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (A : SL(2, ℤ)) :
    IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] (γ * A)) ↔
      IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] A) := by
  rw [SlashAction.slash_mul]
  rcases mem_Gamma1_or_neg_mem_Gamma1_of_mem_Gamma0_four hγ with h | h
  · rw [mul_slash_of_mem_Gamma1 f f (hΓ h) h]
  · rw [← neg_neg γ, mul_self_slash_neg hΓ f h, SlashAction.neg_slash, isZeroAtImInfty_neg_iff]

/-! ### The irregular cusp `1/2` -/

/-- **The cusp `1/2` is irregular.** Let `f` be a form of weight `k + 1/2` on a group
`Γ ⊇ Γ₁(4)`, such as `Γ₀(4)` or `Γ₁(4)`. For every `A = (a b; c d) ∈ SL(2, ℤ)` with
`c ≡ 2 (mod 4)`, that is, every `A` carrying `∞` to a cusp `Γ₀(4)`-equivalent to `1/2`, the cusp
quotient `|f(A z)| / |c z + d|^{k+1/2}` tends to `0` at `i∞`. So `f` vanishes at the cusp `1/2`
whatever its behaviour at `∞` and `0`. -/
theorem isZeroAtImInfty_of_emod_four_eq_two (hΓ : Gamma1 4 ≤ Γ) (f : HalfIntegralForm k Γ)
    {A : SL(2, ℤ)} (hA : A 1 0 % 4 = 2) :
    IsZeroAtImInfty fun z : ℍ ↦ ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) := by
  rw [isZeroAtImInfty_cuspQuotient_iff_mul_self_slash]
  have hc : ((A 1 0 : ℤ) : ZMod 4) = 2 := by
    rw [← ZMod.intCast_mod, Nat.cast_ofNat, hA]
    rfl
  -- `A (-T) A⁻¹ ∈ Γ₁(4)`, so `-T` lies in the conjugate of `Γ ∩ Γ₁(4)` by `A`, where `f²` is a
  -- form of odd weight
  have hneg : -upperRightHom (1 : ℝ) ∈ ConjAct.toConjAct (mapGL ℝ A)⁻¹ •
      ((Γ ⊓ Gamma1 4 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) := by
    rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
    have h := mul_neg_T_mul_inv_mem_Gamma1_four hc
    refine ⟨A * -ModularGroup.T * A⁻¹, Subgroup.mem_inf.mpr ⟨hΓ h, h⟩, ?_⟩
    have h1 := ModularGroup.mapGL_T_zpow_eq_upperRightHom (S := ℝ) 1
    rw [zpow_one, Int.cast_one] at h1
    have hn : mapGL ℝ (-ModularGroup.T) = -mapGL ℝ ModularGroup.T := by
      ext i j
      simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [← h1, ← hn, ← map_inv, ← map_mul, ← map_mul]
  have hper : (2 : ℝ) ∈ (ConjAct.toConjAct (mapGL ℝ A)⁻¹ •
      ((Γ ⊓ Gamma1 4 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff]
    have hs := Subgroup.pow_mem _ hneg 2
    rwa [neg_sq, ← AddChar.map_nsmul_eq_pow, two_nsmul, one_add_one_eq_two] at hs
  -- the translate of `f²` by `A` has odd weight, so its constant term vanishes
  set G := _root_.ModularForm.translate (f.mul f) (mapGL ℝ A)
  have h0 := TauCeti.ModularForm.qExpansion_coeff_eq_zero_of_parity_ne G one_pos hneg (n := 0)
    fun h ↦ (Int.not_even_iff_odd.mpr ⟨(k : ℤ), by ring⟩) (h.mp ⟨0, rfl⟩)
  have ht := ModularFormClass.tendsto_atImInfty G (h := 2 * 1) (by norm_num) (by simpa using hper)
  rw [h0, _root_.ModularForm.coe_translate, coe_mul] at ht
  rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  exact ht

/-! ### The cusp criterion -/

/-- **Reduction to the cusps `∞` and `0`.** On `Γ ⊇ Γ₁(4)`, if `f²` vanishes at `i∞` and so does
its weight-`2k+1` slash by `S`, then every slash of `f²` by `SL(2, ℤ)` vanishes at `i∞`. -/
private theorem isZeroAtImInfty_mul_self_slash (hΓ : Gamma1 4 ≤ Γ) (f : HalfIntegralForm k Γ)
    (hinf : IsZeroAtImInfty (⇑f * ⇑f))
    (h0 : IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] ModularGroup.S)) (A : SL(2, ℤ)) :
    IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] A) := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hc : A 1 0 % 4 = 0 ∨ A 1 0 % 4 = 2 ∨ A 1 0 % 2 = 1 := by omega
  rcases hc with hc | hc | hc
  · -- `A ∈ Γ₀(4)`
    have hA : A ∈ Gamma0 4 := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
    rw [← mul_one A, isZeroAtImInfty_mul_self_slash_mul_iff hΓ f hA, SlashAction.slash_one]
    exact hinf
  · exact (isZeroAtImInfty_cuspQuotient_iff_mul_self_slash _ A).mp
      (isZeroAtImInfty_of_emod_four_eq_two hΓ f hc)
  · -- `A = γ S T^m` with `m = c d` and `γ ∈ Γ₀(4)`
    set m := A 1 0 * A 1 1
    have hγ : A * (ModularGroup.S * ModularGroup.T ^ m)⁻¹ ∈ Gamma0 4 := by
      rw [Gamma0_mem]
      have h10 : (A * (ModularGroup.S * ModularGroup.T ^ m)⁻¹) 1 0 = A 1 0 * m - A 1 1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.adjugate_fin_two, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
        simp only [ModularGroup.coe_S, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_fin_one, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.cons_val_zero,
          one_mul, mul_one, add_zero, zero_mul, zero_add, neg_neg, mul_zero, mul_neg]
        ring
      obtain ⟨t, ht⟩ : ∃ t, A 1 0 = 2 * t + 1 := ⟨A 1 0 / 2, by omega⟩
      rw [h10, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨A 1 1 * (t * (t + 1)), by rw [show m = A 1 0 * A 1 1 from rfl, ht]; ring⟩
    rw [show A = A * (ModularGroup.S * ModularGroup.T ^ m)⁻¹ * (ModularGroup.S *
      ModularGroup.T ^ m) by group, isZeroAtImInfty_mul_self_slash_mul_iff hΓ f hγ,
      SlashAction.slash_mul]
    have h := tendsto_slash_atImInfty_of_upperTriangular (k + k + 1 : ℤ)
      (mapGL ℝ (ModularGroup.T ^ m)) (by simp) h0
    rw [map_zero, zero_mul, zero_mul] at h
    rwa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]

/-- The weight-`2k+1` slash of `f²` by `S` is `(-i/2)^{2k+1}` times the square of `W₄ f`,
evaluated at `w / 4`: since `W (w / 4) = S w`, both are `f(S w)² / w^{2k+1}` up to this factor. -/
private theorem mul_self_slash_S_apply (f : ℍ → ℂ) (w : ℍ) :
    ((f * f) ∣[(k + k + 1 : ℤ)] ModularGroup.S) w =
      (-I / 2) ^ (2 * k + 1) * frickeSlash k f ((scaleGL 4)⁻¹ • w) ^ 2 := by
  set z := (scaleGL 4)⁻¹ • w with hz_def
  have hz : (z : ℂ) = w / 4 := by simp [z]
  have hW : frickeGL ℝ 4 • z = ModularGroup.S • w := by
    rw [frickeGL_eq_mapGL_S_mul_scaleGL, mul_smul, hz_def, smul_inv_smul,
      ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularGroup.sl_moeb]
  have hθ := jacobiTheta_two_mul_frickeGL_smul_sq z
  have hθ0 := jacobiTheta_two_mul_ne_zero z
  have hθW := jacobiTheta_two_mul_ne_zero (frickeGL ℝ 4 • z)
  have hw : (w : ℂ) ≠ 0 := ne_zero w
  rw [hW] at hθ hθW
  have hθn : jacobiTheta (2 * ((ModularGroup.S • w : ℍ) : ℂ)) ^ (2 * (2 * k + 1)) =
      (-2 * I * z) ^ (2 * k + 1) * jacobiTheta (2 * (z : ℂ)) ^ (2 * (2 * k + 1)) := by
    rw [pow_mul, hθ, mul_pow, ← pow_mul]
  have hfs : frickeSlash k f z ^ 2 * (-2 * I * z) ^ (2 * k + 1) = f (ModularGroup.S • w) ^ 2 := by
    rw [frickeSlash_apply, hW, div_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (2 * k + 1) 2, hθn]
    field_simp
  have hz' : -2 * I * (z : ℂ) = -I / 2 * w := by rw [hz]; ring
  have hden : denom ModularGroup.S w = w := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.S]
  rw [hz', mul_pow] at hfs
  rw [SL_slash_apply, Pi.mul_apply, hden, ← sq, ← hfs,
    show (-(k + k + 1 : ℤ)) = -((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  field_simp

/-- If `W₄ f` tends to `0` at `i∞`, then so does the slash of `f²` by `S`. -/
private theorem isZeroAtImInfty_mul_self_slash_S {f : ℍ → ℂ}
    (hf : IsZeroAtImInfty (frickeSlash k f)) :
    IsZeroAtImInfty ((f * f) ∣[(k + k + 1 : ℤ)] ModularGroup.S) := by
  rw [IsZeroAtImInfty, ZeroAtFilter] at hf ⊢
  have hu : ((scaleGL 4)⁻¹ : GL (Fin 2) ℝ) 1 0 = 0 := by rw [coe_inv_scaleGL]; simp
  have h := (hf.comp (tendsto_smul_atImInfty hu)).pow 2 |>.const_mul ((-I / 2) ^ (2 * k + 1))
  rw [funext (mul_self_slash_S_apply (k := k) f)]
  simpa [Function.comp_def] using h

/-- **The cusp criterion.** Let `Γ₁(4) ≤ Γ ≤ Γ₀(4)` be normalized by the Fricke matrix `W`, such
as `Γ₀(4)` or `Γ₁(4)`. A form `f` of weight `k + 1/2` on `Γ` is a cusp form exactly when its
constant term `a_f(0)` at `∞` and the constant term `a_{W₄ f}(0)` of `W₄ f`, which is its value at
the cusp `0`, both vanish: the cusp `1/2` imposes no condition
(`TauCeti.HalfIntegralForm.isZeroAtImInfty_of_emod_four_eq_two`). -/
theorem isCuspForm_iff_coeff_zero_frickeOperator (hΓ₁ : Gamma1 4 ≤ Γ) (hΓ : Γ ≤ Gamma0 4)
    (hW : ∀ γ (hγ : γ ∈ Γ), frickeConjSL ⟨γ, hΓ hγ⟩ ∈ Γ) {f : HalfIntegralForm k Γ} :
    IsCuspForm f ↔ coeff f 0 = 0 ∧ coeff (frickeOperator hΓ hW f) 0 = 0 := by
  have hT : ModularGroup.T ∈ Γ := hΓ₁ <| by
    rw [Gamma1_mem]
    refine ⟨?_, ?_, ?_⟩ <;> simp [ModularGroup.T]
  refine ⟨fun hf ↦ ⟨hf.coeff_zero hT, ?_⟩, fun ⟨hinf, h0⟩ ↦ ?_⟩
  · exact ((isCuspForm_frickeOperator_iff hΓ hW).mpr hf).coeff_zero hT
  have hfinf : IsZeroAtImInfty f := by
    simpa [IsZeroAtImInfty, ZeroAtFilter, hinf] using f.tendsto_atImInfty hT
  have hW0 : IsZeroAtImInfty (frickeSlash k f) := by
    simpa [IsZeroAtImInfty, ZeroAtFilter, h0] using (frickeOperator hΓ hW f).tendsto_atImInfty hT
  rw [isCuspForm_iff, zeroAtCusps_iff]
  refine fun A ↦ (isZeroAtImInfty_cuspQuotient_iff_mul_self_slash _ A).mpr ?_
  refine isZeroAtImInfty_mul_self_slash hΓ₁ f ?_ (isZeroAtImInfty_mul_self_slash_S hW0) A
  rw [IsZeroAtImInfty, ZeroAtFilter] at hfinf ⊢
  have h := hfinf.mul hfinf
  rw [mul_zero] at h
  exact h

end HalfIntegralForm

end TauCeti
