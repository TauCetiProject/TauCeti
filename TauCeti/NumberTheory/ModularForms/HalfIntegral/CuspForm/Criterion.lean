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
import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm.Gamma1Four
import TauCeti.NumberTheory.ModularForms.HalfIntegral.Product
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product

/-!
# The cusps `1/2` and `0` of forms of half-integral weight on `Γ ⊇ Γ₁(4)`

Let `f` be a form of weight `k + 1/2` on a group `Γ ⊇ Γ₁(4)`. Its square `f²` is a form of the
odd weight `2k + 1` on `Γ ∩ Γ₁(4)` (`TauCeti.HalfIntegralForm.mul_slash_of_mem_Gamma1`), and the
cusp quotients of `f` tend to `0` exactly when the corresponding slashes of `f²` do
(`TauCeti.HalfIntegralForm.isZeroAtImInfty_cuspQuotient_iff_mul_self_slash`). Every cusp of
`Γ₁(4)` is `∞`, `0` or `A • ∞` with `c ≡ 2 (mod 4)` (`TauCeti.cuspOrbitOfSL2Z_Gamma1_four`).

**The cusp `1/2` is irregular.** If the lower-left entry of `A ∈ SL(2, ℤ)` is `2` modulo `4`, then
the constant term of the odd-weight form `f²` on `Γ ∩ Γ₁(4)` at `A` vanishes
(`ModularForm.constantTermAt_eq_zero_of_odd_of_Gamma1_four`), and `f² ∣[2k+1] A → 0`
(`ModularForm.tendsto_translate_constantTermAt`). Hence the cusp quotient of `f` at `A` tends to
`0`. Classically: the theta multiplier gives the cusp `1/2` the phase `κ = (2k+1)/4 ∉ ℤ`, so no
constant term can occur there.

**The cusp criterion.** If `A • ∞` is `Γ₁(4)`-equivalent to `B • ∞`, then `A = g⁻¹ B m` with
`g ∈ Γ₁(4)` and `m` upper triangular (`Subgroup.cuspOrbitOfSL2Z_eq_iff`). The square `f²` does not
change under `g⁻¹`, and an upper-triangular `m` preserves vanishing at `i∞`. So vanishing at every
cusp reduces to vanishing at `∞` and at `0`, and vanishing at `0` is vanishing of `W₄ f` at `∞`,
since `W (w / 4) = S w`.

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
    rw [← ZMod.intCast_mod, Nat.cast_ofNat, hA, Int.cast_ofNat]
  -- `f²` is a form of odd weight on `Γ ∩ Γ₁(4)`, so its constant term at `A` vanishes
  have : (Γ ⊓ Gamma1 4).FiniteIndex := Subgroup.finiteIndex_of_le (le_inf hΓ le_rfl)
  have ht := tendsto_translate_constantTermAt A (f.mul f)
  rw [_root_.ModularForm.constantTermAt_eq_zero_of_odd_of_Gamma1_four (le_inf hΓ le_rfl) hc
    ⟨k, by ring⟩, _root_.ModularForm.coe_translate, coe_mul] at ht
  rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  exact ht

/-! ### The cusp criterion -/

/-- **Reduction to the cusps `∞` and `0`.** On `Γ ⊇ Γ₁(4)`, if `f²` vanishes at `i∞` and so does
its weight-`2k+1` slash by `S`, then every slash of `f²` by `SL(2, ℤ)` vanishes at `i∞`. -/
private theorem isZeroAtImInfty_mul_self_slash (hΓ : Gamma1 4 ≤ Γ) (f : HalfIntegralForm k Γ)
    (hinf : IsZeroAtImInfty (⇑f * ⇑f))
    (h0 : IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] ModularGroup.S)) (A : SL(2, ℤ)) :
    IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] A) := by
  -- if `A • ∞` and `B • ∞` are `Γ₁(4)`-equivalent, then `A = g⁻¹ B m` with `g ∈ Γ₁(4)` and `m`
  -- upper triangular, and `f²` is invariant under `g⁻¹`
  have hB {B : SL(2, ℤ)} (hfB : IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] B))
      (hBA : (Gamma1 4).cuspOrbitOfSL2Z B = (Gamma1 4).cuspOrbitOfSL2Z A) :
      IsZeroAtImInfty ((⇑f * ⇑f) ∣[(k + k + 1 : ℤ)] A) := by
    obtain ⟨g, hg, h10⟩ := ((Gamma1 4).cuspOrbitOfSL2Z_eq_iff B A).mp hBA
    obtain ⟨m, hm, rfl⟩ : ∃ m : SL(2, ℤ), m 1 0 = 0 ∧ A = g⁻¹ * B * m := ⟨_, h10, by group⟩
    rw [SlashAction.slash_mul, SlashAction.slash_mul,
      mul_slash_of_mem_Gamma1 f f (hΓ (inv_mem hg)) (inv_mem hg)]
    have h := tendsto_slash_atImInfty_of_upperTriangular (k + k + 1 : ℤ) (mapGL ℝ m)
      (by simp [hm]) hfB
    rw [map_zero, zero_mul, zero_mul] at h
    rwa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  rcases cuspOrbitOfSL2Z_Gamma1_four A with h | h | h
  · exact hB (by rwa [SlashAction.slash_one]) h
  · exact hB h0 h
  · refine (isZeroAtImInfty_cuspQuotient_iff_mul_self_slash _ A).mp
      (isZeroAtImInfty_of_emod_four_eq_two hΓ f ?_)
    have := (ZMod.intCast_eq_intCast_iff' (A 1 0) 2 4).mp (by simpa using h)
    omega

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
  have hT : ModularGroup.T ∈ Γ := hΓ₁ (by simpa only [zpow_one] using T_zpow_mem_Gamma1 4 1)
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
