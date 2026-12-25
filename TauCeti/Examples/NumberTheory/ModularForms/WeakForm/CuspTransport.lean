/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.CuspTransport
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1

/-!
# Checks: Laurent expansions at cusps for arbitrary representatives and scalings

* On `Γ(2)`, every `g` has the legal period `2`, and two matrices representing the same cusp
  orbit (`Subgroup.cuspOrbitOfSL2Z`) give expansions of the same order; no choice of compatible
  representatives is made.
* At level one, the scaling `diag(2, 1)` turns the expansion at period `1` into the expansion at
  period `1/2`, times `2ᵏ⁻¹`.
* On `Γ₁(4)`, two weak forms of the same weight with the same expansion at the irregular cusp
  `1/2`, at period `2` and any representative, are equal.
-/

public section

open UpperHalfPlane TauCeti TauCeti.UpperHalfPlane CongruenceSubgroup ModularGroup
  Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace TauCeti.Examples.CuspTransport

/-- `2` is a legal period of `Γ(2)` at every cusp representative. -/
theorem conj_T_sq_mem_Gamma_two (g : SL(2, ℤ)) : g * T ^ 2 * g⁻¹ ∈ Gamma 2 := by
  have hT : T ^ 2 ∈ Gamma 2 := by
    rw [← zpow_natCast, Gamma_mem]
    simp only [Nat.cast_ofNat, zpow_ofNat, Fin.isValue, coe_pow, coe_T]
    decide
  exact (Gamma_normal 2).conj_mem _ hT g

/-- On `Γ(2)`, matrices representing the same cusp orbit give expansions of the same order at
period `2`. -/
example {k : ℤ} {f : ℍ → ℂ} (hf : IsWeakForm (Gamma 2) k f) {g g' : SL(2, ℤ)}
    (hc : (Gamma 2).cuspOrbitOfSL2Z g = (Gamma 2).cuspOrbitOfSL2Z g') :
    (laurentQExpansion 2 (f ∣[k] g')).orderTop = (laurentQExpansion 2 (f ∣[k] g)).orderTop := by
  simpa using hf.orderTop_laurentQExpansion_slash_eq (p := 2) two_pos (conj_T_sq_mem_Gamma_two g)
    (((Gamma 2).cuspOrbitOfSL2Z_eq_iff g g').mp hc)

/-- The real scaling `diag(2, 1)`. -/
noncomputable def diagTwoOne : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by norm_num [Matrix.det_fin_two])

/-- At level one, the expansion of `f ∣[k] diag(2, 1)` at period `1/2` is `2ᵏ⁻¹` times the
expansion of `f` at period `1`. -/
example {k : ℤ} {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    laurentQExpansion (1 / 2) (f ∣[k] diagTwoOne) =
      ((2 : ℂ) ^ (k - 1)) • laurentQExpansion 1 f := by
  have H := hf.laurentQExpansion_slash_mul_upperTriangular (g := 1) (p := 1) one_pos
    (Subgroup.mem_top _) (u := diagTwoOne)
    (by simp [diagTwoOne, Matrix.GeneralLinearGroup.mkOfDetNeZero])
    (by norm_num [diagTwoOne, Matrix.GeneralLinearGroup.mkOfDetNeZero])
  have e00 : (diagTwoOne : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 2 := by
    simp [diagTwoOne, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have e01 : (diagTwoOne : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    simp [diagTwoOne, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have e11 : (diagTwoOne : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by
    simp [diagTwoOne, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hdet : |(diagTwoOne.det : ℝ)| = 2 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, e00, e01, e11]
    norm_num
  rw [e00, e01, e11, hdet, map_one, one_mul, SlashAction.slash_one] at H
  have hu : Units.mk0 (Function.Periodic.qParam ((1 : ℕ) : ℝ) (((0 : ℝ) / 1 : ℝ) : ℂ))
      (Function.Periodic.qParam_ne_zero _) = 1 :=
    Units.ext (by simp [Function.Periodic.qParam])
  rw [hu, map_one, AlgEquiv.one_apply] at H
  convert H using 2 <;> norm_num

/-- On `Γ₁(4)`, weak forms of the same weight with the same expansion at period `2` at a
representative of the irregular cusp `1/2` are equal. -/
example {k : ℤ} {f f' : ℍ → ℂ} (hf : IsWeakForm (Gamma1 4) k f) (hf' : IsWeakForm (Gamma1 4) k f')
    {γ : SL(2, ℤ)} (hγ : ((γ 1 0 : ℤ) : ZMod 4) = 2)
    (h : laurentQExpansion 2 (f ∣[k] γ) = laurentQExpansion 2 (f' ∣[k] γ)) : f = f' := by
  have hΓ : γ * T ^ 2 * γ⁻¹ ∈ Gamma1 4 := by
    have h2 := (Gamma1 4).pow_mem (mul_neg_T_mul_inv_mem_Gamma1_four hγ) 2
    rwa [conj_pow, neg_sq] at h2
  exact hf.eq_of_laurentQExpansion_slash_eq (p := 2) hf' two_pos hΓ hΓ (by simpa using h)

end TauCeti.Examples.CuspTransport
