/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
public import TauCeti.NumberTheory.ModularForms.Newforms.AnalyticInvariants
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual

/-!
# The sign of the functional equation

Hecke's functional equation relates the completed L-function of a cusp form `f` of level `Γ₁(N)`
to that of its Petersson-normalized Fricke companion: `Λ_N(k - s, f) = i^k Λ_N(s, 𝒲_N f)`, a
relation between *two* forms. When `f` is an eigenvector of the normalized Fricke operator,
`𝒲_N f = ε • f`, the companion is `f` again up to the scalar `ε`, and the relation becomes a
functional equation for `Λ_N(·, f)` alone, with **sign** `i^k ε`.

A newform `f` is an eigenvector of `𝒲_N` exactly when it is self-dual, `f = f_ρ`; the eigenvalue
is then its Fricke pseudo-eigenvalue `λ_N(f)`, and the sign of the functional equation is
`i^k λ_N(f)`, which is `1` or `-1`. This covers every newform of trivial nebentypus, where
`λ_N(f)` is the Fricke sign `ε_N(f) ∈ {1, -1}`, and also the self-dual newforms of nontrivial real
nebentypus. A sign different from `1` forces the completed L-function to vanish at the central
point `s = k / 2`, and hence makes the analytic rank of the newform positive.

## Main results

* `CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul`: the companion-form
  functional equation `Λ_N(k - s, f) = i^k ε Λ_N(s, g)` when `𝒲_N f = ε • g`.
* `CuspForm.Λ_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul`: the same equation for Mathlib's
  `ModularForm.Λ`, where the change of normalization contributes a factor `N ^ (s - k / 2)`.
* `CuspForm.Λ_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul`,
  `CuspForm.L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul`: a sign different from `1` kills
  the central value of the completed and of the ordinary L-function.
* `HeckeRing.GL2.Newform.Λ_sub_eq_mul_conj`: the functional equation of an arbitrary newform,
  with its conjugate as companion, in Mathlib's normalization.
* `HeckeRing.GL2.Newform.IsSelfDual.frickeCompletedL_sub_eq`: the functional equation of a
  self-dual newform, with sign `i^k λ_N(f)`.
* `HeckeRing.GL2.Newform.IsSelfDual.analyticRank_pos_of_I_zpow_mul_frickePseudoEigenvalue_ne_one`:
  a self-dual newform whose sign is different from `1` has positive analytic rank.
* `HeckeRing.GL2.Newform.frickeCompletedL_sub_eq`: the functional equation of a newform of
  trivial nebentypus, with sign `i^k ε_N(f)`.
* `HeckeRing.GL2.Newform.I_zpow_mul_frickeSign_eq_one_or_neg_one`: that sign is `1` or `-1`.
* `HeckeRing.GL2.Newform.analyticRank_pos_of_I_zpow_mul_frickeSign_ne_one`: a sign different
  from `1` makes the analytic rank positive.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Theorem 5.10.2.
* [T. Miyake, *Modular forms*][miyake1989], Theorem 4.3.5.
-/

public section

open Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti

open scoped MatrixGroups

namespace CuspForm

variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {ε : ℂ}

/-! ### The functional equation with a scalar multiple of a companion -/

/-- **The companion-form functional equation.** If the normalized Fricke operator sends
`f` to `ε • g`, then their level-`N` completed L-functions satisfy

`Λ_N(k - s, f) = i^k ε Λ_N(s, g)`.

For a Fricke eigenvector, take `g = f`; the sign is then `i^k ε`. -/
theorem frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    {g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hε : normalizedFrickeOperatorCusp k f = ε • g) (s : ℂ) :
    frickeCompletedL f (N.toPNat (NeZero.pos N)) ((k : ℂ) - s) =
      Complex.I ^ k * ε * frickeCompletedL g (N.toPNat (NeZero.pos N)) s := by
  rw [frickeCompletedL_functional_equation_gamma1 f s, hε, frickeCompletedL_smul, mul_assoc]

/-- **The companion equation in Mathlib's normalization.** If the normalized Fricke operator
sends `f` to `ε • g`, Mathlib's completed L-function satisfies

`Λ(k - s, f) = i^k ε N^(s - k/2) Λ(s, g)`,

the level-dependent factor `N^(s - k/2)` being what distinguishes `ModularForm.Λ` from the
level-`N` completion `Λ_N = N^(s/2) Λ`; it is `1` at the central point `s = k / 2`. -/
theorem Λ_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul (hk : 0 < k)
    {g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hε : normalizedFrickeOperatorCusp k f = ε • g) (s : ℂ) :
    ModularForm.Λ hk f ((k : ℂ) - s) =
      Complex.I ^ k * ε * (N : ℂ) ^ (s - (k : ℂ) / 2) * ModularForm.Λ hk g s := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hA : (N : ℂ) ^ (((k : ℂ) - s) / 2) ≠ 0 :=
    fun h ↦ hN ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have h := frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul f hε s
  rw [frickeCompletedL_eq_cpow_mul_Λ f (N.toPNat (NeZero.pos N)) hk,
    frickeCompletedL_eq_cpow_mul_Λ g (N.toPNat (NeZero.pos N)) hk,
    Nat.toPNat, PNat.mk_coe] at h
  have hexponent : ((k : ℂ) - s) / 2 + (s - (k : ℂ) / 2) = s / 2 := by ring
  have hcpow : (N : ℂ) ^ (s / 2) =
      (N : ℂ) ^ (((k : ℂ) - s) / 2) * (N : ℂ) ^ (s - (k : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hN, hexponent]
  refine mul_left_cancel₀ hA (h.trans ?_)
  rw [hcpow]
  ring

/-! ### Vanishing at the central point -/

/-- **The central point of a functional equation with sign different from `1`.** The central
point `s = k / 2` is the fixed point of `s ↦ k - s`, so the functional equation reads
`Λ_N(k/2, f) = i^k ε Λ_N(k/2, f)` there; unless the sign `i^k ε` is `1`, the value vanishes. -/
theorem frickeCompletedL_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul
    (hε : normalizedFrickeOperatorCusp k f = ε • f) (hsign : Complex.I ^ k * ε ≠ 1) :
    frickeCompletedL f (N.toPNat (NeZero.pos N)) ((k : ℂ) / 2) = 0 := by
  have h := frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul f hε ((k : ℂ) / 2)
  have hcenter : (k : ℂ) - (k : ℂ) / 2 = (k : ℂ) / 2 := by ring
  rw [hcenter] at h
  exact (mul_left_eq_self₀.mp h.symm).resolve_left hsign

/-- **Mathlib's completed L-function vanishes at the central point** when the sign of the
functional equation is different from `1`: the central point is the fixed point of `s ↦ k - s`,
where the normalization factor `N ^ (s - k / 2)` is `1`. -/
theorem Λ_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul (hk : 0 < k)
    (hε : normalizedFrickeOperatorCusp k f = ε • f) (hsign : Complex.I ^ k * ε ≠ 1) :
    ModularForm.Λ hk f ((k : ℂ) / 2) = 0 := by
  have h := Λ_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul f hk hε ((k : ℂ) / 2)
  have hcenter : (k : ℂ) - (k : ℂ) / 2 = (k : ℂ) / 2 := by ring
  rw [hcenter, sub_self, Complex.cpow_zero, mul_one] at h
  exact (mul_left_eq_self₀.mp h.symm).resolve_left hsign

/-- **The central value of the L-function vanishes** when the sign of the functional equation is
different from `1`. -/
theorem L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul (hk : 0 < k)
    (hε : normalizedFrickeOperatorCusp k f = ε • f) (hsign : Complex.I ^ k * ε ≠ 1) :
    ModularForm.L hk f ((k : ℂ) / 2) = 0 := by
  have hcenter : (k : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hk)) (by norm_num)
  rw [ModularForm.L_apply_of_ne_zero hk f hcenter,
    Λ_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul f hk hε hsign, zero_mul]

end CuspForm

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-! ### The functional equation of a newform -/

/-- The functional equation of a newform in Mathlib's normalization, with the conjugate
newform as companion. The level factor is `N^(s-k/2)` and the scalar is `i^k λ_N(f)`;
no self-duality or character hypothesis is required. -/
theorem Λ_sub_eq_mul_conj (f : Newform N k) (hk : 0 < k) (s : ℂ) :
    ModularForm.Λ hk f.toCuspForm ((k : ℂ) - s) =
      Complex.I ^ k * f.frickePseudoEigenvalue * (N : ℂ) ^ (s - (k : ℂ) / 2) *
        ModularForm.Λ hk f.conj.toCuspForm s :=
  CuspForm.Λ_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul f.toCuspForm hk
    f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul s

/-! ### The functional equation of a self-dual newform -/

namespace IsSelfDual

variable {f : Newform N k}

/-- **The functional equation of a self-dual newform**, with sign `i^k λ_N(f)` for `λ_N(f)` the
Fricke pseudo-eigenvalue:

`Λ_N(k - s, f) = i^k λ_N(f) Λ_N(s, f)`.

The nebentypus of a self-dual newform is real but need not be trivial. -/
theorem frickeCompletedL_sub_eq (hf : f.IsSelfDual) (s : ℂ) :
    CuspForm.frickeCompletedL f.toCuspForm (N.toPNat (NeZero.pos N)) ((k : ℂ) - s) =
      Complex.I ^ k * f.frickePseudoEigenvalue *
        CuspForm.frickeCompletedL f.toCuspForm (N.toPNat (NeZero.pos N)) s :=
  CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul f.toCuspForm
    hf.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul s

/-- **A self-dual newform whose functional equation has sign different from `1` has positive
analytic rank**: its L-function vanishes at the central point `s = k / 2`. By
`IsSelfDual.I_zpow_mul_frickePseudoEigenvalue_eq_one_or_neg_one` the sign is then `-1`. -/
theorem analyticRank_pos_of_I_zpow_mul_frickePseudoEigenvalue_ne_one (hf : f.IsSelfDual)
    (hk : 0 < k) (hsign : Complex.I ^ k * f.frickePseudoEigenvalue ≠ 1) :
    0 < f.analyticRank hk :=
  (f.analyticRank_pos_iff hk).mpr
    (CuspForm.L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul f.toCuspForm hk
      hf.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul hsign)

end IsSelfDual

/-! ### The functional equation of a newform of trivial nebentypus -/

/-- **The functional equation of a newform of trivial nebentypus**, with sign `i^k ε_N(f)` for
`ε_N(f)` the Fricke sign:

`Λ_N(k - s, f) = i^k ε_N(f) Λ_N(s, f)`. -/
theorem frickeCompletedL_sub_eq (f : Newform N k) (hχ : f.χ = 1) (s : ℂ) :
    CuspForm.frickeCompletedL f.toCuspForm (N.toPNat (NeZero.pos N)) ((k : ℂ) - s) =
      Complex.I ^ k * f.frickeSign hχ *
        CuspForm.frickeCompletedL f.toCuspForm (N.toPNat (NeZero.pos N)) s := by
  rw [← f.frickePseudoEigenvalue_eq_frickeSign hχ]
  exact (f.isSelfDual_of_χ_eq_one hχ).frickeCompletedL_sub_eq s

/-- **The sign of the functional equation of a newform of trivial nebentypus is `1` or `-1`.**
This is the trivial-nebentypus case of
`HeckeRing.GL2.Newform.IsSelfDual.I_zpow_mul_frickePseudoEigenvalue_eq_one_or_neg_one`. -/
theorem I_zpow_mul_frickeSign_eq_one_or_neg_one (f : Newform N k) (hχ : f.χ = 1) :
    Complex.I ^ k * f.frickeSign hχ = 1 ∨ Complex.I ^ k * f.frickeSign hχ = -1 := by
  rw [← f.frickePseudoEigenvalue_eq_frickeSign hχ]
  exact (f.isSelfDual_of_χ_eq_one hχ).I_zpow_mul_frickePseudoEigenvalue_eq_one_or_neg_one

/-! ### Positive analytic rank -/

/-- **A newform of trivial nebentypus whose functional equation has sign different from `1` has
positive analytic rank**: its L-function vanishes at the central point `s = k / 2`. -/
theorem analyticRank_pos_of_I_zpow_mul_frickeSign_ne_one (f : Newform N k) (hχ : f.χ = 1)
    (hk : 0 < k) (hsign : Complex.I ^ k * f.frickeSign hχ ≠ 1) :
    0 < f.analyticRank hk := by
  rw [← f.frickePseudoEigenvalue_eq_frickeSign hχ] at hsign
  exact (f.isSelfDual_of_χ_eq_one hχ).analyticRank_pos_of_I_zpow_mul_frickePseudoEigenvalue_ne_one
    hk hsign

end HeckeRing.GL2.Newform
