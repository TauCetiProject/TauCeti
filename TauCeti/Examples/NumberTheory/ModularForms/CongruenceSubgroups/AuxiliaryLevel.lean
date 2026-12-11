/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import TauCeti.NumberTheory.ModularForms.Degeneracy
import Mathlib.NumberTheory.Modular
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.EllipticPoints

/-!
# Checks for the auxiliary-level descent of the characteristic-zero comparison

At the levels `N ≤ 3`, the comparison of arithmetic and analytic modular forms of ModularForms
§8.0 passes through an auxiliary level `M ≥ 4` prime to `N`: `M = 4` for `N = 1` or `3`, and
`M = 5` for `N = 2`. Then `Γ₁(N) ⊓ Γ₁(M) = Γ₁(N M)` (`CongruenceSubgroup.Gamma1_lcm_eq_inf`), and an
analytic form on `Γ₁(N)` is a form on `Γ₁(N M)` fixed by the slash action of `Γ₁(N)`
(`ModularForm.mem_range_restrictₗ_iff`). These checks evaluate that analytic half at the
auxiliary levels. Their arithmetic half, the descent of rules on `μ_N`-structures, needs the
arithmetic forms of §8.0 themselves.

## Main results

* **Check 9: the stabilizer of `i` at `N = 1`, `M = 4`.** A form on `Γ₁(4)` fixed by the slash
  action of `SL(2, ℤ)` comes from level one (`mem_range_restrictₗ_iff_forall_slash_eq`) and
  satisfies `f i = i ^ (-k) f i` (`apply_I_eq_I_zpow_neg_mul`), so it vanishes at `i` unless
  `4 ∣ k` (`apply_I_eq_zero_of_forall_slash_eq`). Restricted to `Γ₁(4)`, `E₆` vanishes at `i`
  (`restrict_E₆_apply_I`) while `Δ` does not (`restrict_discriminant_apply_I_ne_zero`). Only the
  identity of `Γ₁(4)` fixes `i`, and `Γ₁(4)` alone forces no zero there: `E₆(2 z)` is a form of
  weight `6` on `Γ₁(4)` that does not vanish at `i`
  (`stabilizer_I_eq_bot_and_levelRaise_E₆_apply_I_ne_zero`).
* **Check 10: the auxiliary level at `N = 2`.** The auxiliary levels give
  `Γ₁(1) ⊓ Γ₁(4) = Γ₁(4)`, `Γ₁(2) ⊓ Γ₁(5) = Γ₁(10)` and `Γ₁(3) ⊓ Γ₁(4) = Γ₁(12)`
  (`Gamma1_inf_Gamma1_auxiliary`). At `N = 2` the level `4` would not do:
  `Γ₁(2) ⊓ Γ₁(4) = Γ₁(4)` is not `Γ₁(2 M)` for any `M` prime to `2`
  (`Gamma1_two_inf_Gamma1_four_ne_Gamma1_two_mul`).

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.
* J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer, 1973, VII.3.
-/

public section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MulAction
open UpperHalfPlane (I)

open scoped MatrixGroups ModularForm

namespace TauCeti.Examples.AuxiliaryLevel

/-! ### Check 9: the stabilizer of `i` at `N = 1` and `M = 4` -/

/-- **Descent from the auxiliary level `4` to level one.** A form on `Γ₁(4)` is the restriction of
a form of level one exactly when it is fixed by the slash action of `SL(2, ℤ)`. -/
theorem mem_range_restrictₗ_iff_forall_slash_eq {k : ℤ}
    (f : ModularForm ((Gamma1 4).map (mapGL ℝ)) k) :
    f ∈ LinearMap.range
        (ModularForm.restrictₗ k ℂ (Subgroup.map_le_range (mapGL ℝ) (Gamma1 4))) ↔
      ∀ γ : SL(2, ℤ), ⇑f ∣[k] γ = ⇑f := by
  rw [ModularForm.mem_range_restrictₗ_iff (R := ℂ) (Subgroup.map_le_range (mapGL ℝ) (Gamma1 4))
    Subgroup.IsArithmetic.isCusp_of_isCusp]
  exact ⟨fun h γ ↦ h _ ⟨γ, rfl⟩, by rintro h _ ⟨γ, rfl⟩; exact h γ⟩

/-- **The transformation law at `i`.** A form on `Γ₁(4)` fixed by the slash action of `SL(2, ℤ)`
satisfies `f i = i ^ (-k) f i`, since `S` fixes `i` with automorphy factor `denom S i = i`. -/
theorem apply_I_eq_I_zpow_neg_mul {k : ℤ} (f : ModularForm ((Gamma1 4).map (mapGL ℝ)) k)
    (hf : ∀ γ : SL(2, ℤ), ⇑f ∣[k] γ = ⇑f) : f I = Complex.I ^ (-k) * f I := by
  have hS : ModularGroup.S • I = I := ModularGroup.stabilizer_I.mpr (by simp)
  have h := congrFun (hf ModularGroup.S) I
  rw [ModularForm.SL_slash_apply, hS, ModularGroup.denom_S, coe_I] at h
  rw [mul_comm]
  exact h.symm

/-- **The forced zero at `i`.** A form on `Γ₁(4)` fixed by the slash action of `SL(2, ℤ)` vanishes
at `i` unless `4 ∣ k`: it descends to level one, where `S` fixes `i` and acts there by the fourth
root of unity `i ^ (-k)`, which is `1` only when `4 ∣ k`
(`TauCeti.ModularForm.apply_I_eq_zero_of_not_dvd`). -/
theorem apply_I_eq_zero_of_forall_slash_eq {k : ℤ}
    (f : ModularForm ((Gamma1 4).map (mapGL ℝ)) k) (hf : ∀ γ : SL(2, ℤ), ⇑f ∣[k] γ = ⇑f)
    (hk : ¬(4 : ℤ) ∣ k) : f I = 0 := by
  have h := TauCeti.ModularForm.apply_I_eq_zero_of_not_dvd (Γ := 𝒮ℒ) ⟨ModularGroup.S, rfl⟩
    (ModularForm.ofSlashInvariant (Γ := 𝒮ℒ) Subgroup.IsArithmetic.isCusp_of_isCusp f
      (by rintro _ ⟨γ, rfl⟩; exact hf γ)) hk
  rwa [ModularForm.coe_ofSlashInvariant] at h

/-- **`E₆` at `i`.** Restricted to `Γ₁(4)`, `E₆` is fixed by the slash action of `SL(2, ℤ)`, and
its weight `6` is not divisible by `4`, so it vanishes at `i`. -/
theorem restrict_E₆_apply_I :
    ModularForm.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma1 4)) ModularForm.E₆ I = 0 := by
  refine apply_I_eq_zero_of_forall_slash_eq _ (fun γ ↦ ?_) (by decide)
  rw [ModularForm.coe_restrict, ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq ModularForm.E₆ _ ⟨γ, rfl⟩

/-- **`Δ` at `i`.** Restricted to `Γ₁(4)`, `Δ` is also fixed by the slash action of `SL(2, ℤ)`, but
its weight `12` is divisible by `4`, and it does not vanish at `i`: the exception `4 ∣ k` is
needed. -/
theorem restrict_discriminant_apply_I_ne_zero :
    CuspForm.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma1 4))
      CuspForm.discriminant I ≠ 0 := by
  rw [CuspForm.coe_restrict, CuspForm.coe_discriminant]
  exact ModularForm.discriminant_ne_zero I

/-- **`Γ₁(4)` alone imposes nothing at `i`.** Only the identity of `Γ₁(4)` fixes `i`, and `E₆(2 z)`,
a form of weight `6` on `Γ₁(4)` (`TauCeti.ModularForm.levelRaise`), does not vanish at `i`. Indeed
`E₆` vanishes only where `j = 1728`, on the orbit of `i`, and `2 i` is not on that orbit, since
`Im (γ • i) = 1 / (c ^ 2 + d ^ 2)` for `γ = (a, b; c, d)` in `SL(2, ℤ)`. So the vanishing of `E₆`
at `i` comes from the descent condition, not from `Γ₁(4)`. -/
theorem stabilizer_I_eq_bot_and_levelRaise_E₆_apply_I_ne_zero :
    stabilizer (Gamma1 4) I = ⊥ ∧
      TauCeti.ModularForm.levelRaise 2
          (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd (by norm_num : 2 * 1 ∣ 4))
          (ModularForm.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma1 1)) ModularForm.E₆)
          I ≠ 0 := by
  refine ⟨TauCeti.stabilizer_Gamma1_eq_bot le_rfl I, ?_⟩
  rw [TauCeti.ModularForm.levelRaise_apply, ModularForm.coe_restrict]
  intro h0
  -- `E₆ (2 i) = 0` gives `j (2 i) = 1728 = j i`, so `γ • i = 2 i` for some `γ ∈ SL(2, ℤ)`
  have hj : TauCeti.ModularForm.j I = TauCeti.ModularForm.j (TauCeti.scaleGL 2 • I) := by
    rw [TauCeti.ModularForm.j_I, (TauCeti.ModularForm.j_eq_1728_iff _).mpr h0]
  obtain ⟨γ, hγ⟩ := TauCeti.ModularGroup.j_eq_j_iff.mp hj
  -- but `Im (γ • i) = 1 / (c ^ 2 + d ^ 2)`, while `Im (2 i) = 2`
  have h2 : (TauCeti.scaleGL 2 • I).im = 2 := by
    rw [← coe_im (TauCeti.scaleGL 2 • I), TauCeti.coe_scaleGL_smul]
    simp
  have hnormSq : Complex.normSq (denom γ I) = ((γ 1 0 ^ 2 + γ 1 1 ^ 2 : ℤ) : ℝ) := by
    rw [ModularGroup.denom_apply, coe_I, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im]
    push_cast
    ring
  have hpos : (0 : ℝ) < ((γ 1 0 ^ 2 + γ 1 1 ^ 2 : ℤ) : ℝ) := by
    rw [← hnormSq]
    exact normSq_denom_pos _ I.im_ne_zero
  have him := ModularGroup.im_smul_eq_div_normSq γ I
  rw [hγ, h2, I_im, hnormSq, eq_div_iff hpos.ne'] at him
  have h1 : (2 * (γ 1 0 ^ 2 + γ 1 1 ^ 2) : ℤ) = 1 := by exact_mod_cast him
  omega

/-! ### Check 10: the auxiliary levels -/

/-- **The auxiliary levels of §8.0.** With `M = 4` at `N = 1` and `N = 3`, and `M = 5` at `N = 2`,
`Γ₁(N) ⊓ Γ₁(M) = Γ₁(N M)`, since `M` is prime to `N` (`CongruenceSubgroup.Gamma1_lcm_eq_inf`). -/
theorem Gamma1_inf_Gamma1_auxiliary :
    Gamma1 1 ⊓ Gamma1 4 = Gamma1 4 ∧ Gamma1 2 ⊓ Gamma1 5 = Gamma1 10 ∧
      Gamma1 3 ⊓ Gamma1 4 = Gamma1 12 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Gamma1_lcm_eq_inf] <;> rfl

/-- **Why the auxiliary level at `N = 2` is `5`, not `4`.** `Γ₁(2) ⊓ Γ₁(4)` is `Γ₁(4)`, which is not
`Γ₁(2 M)` for any `M` prime to `2`: the lower unipotent matrix `(1, 0; 2 M, 1)` lies in `Γ₁(2 M)`,
but not in `Γ₁(4)` since `M` is odd. -/
theorem Gamma1_two_inf_Gamma1_four_ne_Gamma1_two_mul :
    Gamma1 2 ⊓ Gamma1 4 = Gamma1 4 ∧
      ∀ M : ℕ, Nat.Coprime 2 M → Gamma1 2 ⊓ Gamma1 4 ≠ Gamma1 (2 * M) := by
  have h24 : Gamma1 2 ⊓ Gamma1 4 = Gamma1 4 :=
    inf_eq_right.mpr (Gamma1_le_Gamma1_of_dvd (by norm_num))
  refine ⟨h24, fun M hM h ↦ ?_⟩
  rw [h24] at h
  obtain ⟨t, rfl⟩ := Nat.coprime_two_left.mp hM
  let L : SL(2, ℤ) := ⟨!![1, 0; 2 * ((2 * t + 1 : ℕ) : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩
  have hL : L ∈ Gamma1 4 := by
    rw [h]
    exact mem_Gamma1_of_dvd_lowerRow (by simp [L]) (by simp [L])
  have h4 := (mem_Gamma1_iff_dvd_lowerRow.mp hL).1
  simp [L] at h4
  omega

end TauCeti.Examples.AuxiliaryLevel
