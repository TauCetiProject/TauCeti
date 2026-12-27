/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.MvPowerSeries.CopySubst
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# The coupling substitution of copies

Fix an index set `ι`, a distinguished index `c₀` and scalars `δ : ι → R`. The coupling
substitution replaces, in the factor `c` of a product `∏ c, F_c`, the variables `z` by
`δ_(c₀) z' + z''` for `c = c₀` and by `δ_c z'` otherwise, in two copies `z'` (copy `0`) and `z''`
(copy `1`) of the variables. It is the substitution of copies `copySubst (couplingSubst δ c₀ c)`
with the coefficients `couplingSubst δ c₀ c = ![δ c, if c = c₀ then 1 else 0]`.

Only the factor `c₀` involves `z''`. So the derivative of the product in `z''_x` differentiates
that factor alone: it is `(∂_x F_(c₀))(δ_(c₀) z' + z'')` times the other factors. If
`∂_x F_(c₀) = L F_(c₀)`, this is `L(δ_(c₀) z' + z'')` times the whole product. Both hold for any
set of variables, by the chain rule `MvPowerSeries.pderiv_copySubst`. If the `δ c` and `1` have
norm at most `1`, so do the coefficients `couplingSubst δ c₀ c k`, which is the hypothesis of the
coefficient selection `TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_copySubst`.

In the proof of the Riemann hypothesis this substitution separates, along a family of couplings,
the variable raised to a power of `p` from the one that occurs linearly.

## Main definitions and results

* `TauCeti.couplingSubst`: the coefficients of the coupling substitution, with
  `TauCeti.couplingSubst_def` and the simp lemmas `TauCeti.couplingSubst_zero` and
  `TauCeti.couplingSubst_one` evaluating them.
* `TauCeti.nnNorm_couplingSubst_le_one`: the coefficients have norm at most one when `δ c` and `1`
  do.
* `TauCeti.pderiv_prod_copySubst_couplingSubst`: the derivative in the copy `z''` of the product
  differentiates the factor `c₀` alone.
* `TauCeti.pderiv_prod_copySubst_couplingSubst_of_pderiv_eq_mul`: if `∂_x F_(c₀) = L F_(c₀)`, the
  derivative is `L(δ_(c₀) z' + z'')` times the product.
* `MvPowerSeries.prod_copySubst_couplingSubst_factor` factors an indexed product when
  its distinguished factor has the form `F i₀ = W exp(c Z)`.

## References

* `TauCeti.couplingSubst`, `TauCeti.nnNorm_couplingSubst_le_one` and
  `TauCeti.pderiv_prod_copySubst_couplingSubst_of_pderiv_eq_mul` adapt `New.couplingSubst`,
  `New.norm_couplingSubst_le_one` and `New.pderiv_prod_copySubst_couplingSubst` in
  `src/New/Derivatives/Sharpness/Couplings.lean` of
  <https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>. There the index
  type is `Fin (n + 1)` with `c₀ = 0` and `δ 0 = 1`, the scalars lie in `ℂ_[p]`, the variables are
  finite and every factor is the same series. Here the index set, the distinguished index and the
  factors are arbitrary, any set of variables is allowed, and the norm bound holds in every
  seminormed ring. The factor-isolation rule `TauCeti.pderiv_prod_copySubst_couplingSubst` is new.
-/

public section

namespace TauCeti

open MvPowerSeries Finset

/-- The coefficients of the coupling substitution `z_(c₀) = δ_(c₀) z' + z''`, `z_c = δ_c z'` for
`c ≠ c₀`, in two copies `z'` (copy `0`) and `z''` (copy `1`) of the variables: the copy `0` has
coefficient `δ c`, and the copy `1` has coefficient `1` for `c = c₀` and `0` otherwise.

This is `New.couplingSubst` in `src/New/Derivatives/Sharpness/Couplings.lean` of
<https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>, there for the
index type `Fin (n + 1)` with `c₀ = 0`. -/
def couplingSubst {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (δ : ι → R) (c₀ c : ι) :
    Fin 2 → R :=
  ![δ c, if c = c₀ then 1 else 0]

section Coefficients

variable {ι R : Type*} [DecidableEq ι]

section ZeroOne

variable [Zero R] [One R] (δ : ι → R) (c₀ c : ι)

/-- The coefficient family `couplingSubst δ c₀ c` is `![δ c, if c = c₀ then 1 else 0]`. -/
theorem couplingSubst_def : couplingSubst δ c₀ c = ![δ c, if c = c₀ then 1 else 0] := by
  rfl

/-- The copy `0` of `couplingSubst δ c₀ c` has coefficient `δ c`. -/
@[simp]
theorem couplingSubst_zero : couplingSubst δ c₀ c 0 = δ c := by
  simp [couplingSubst_def]

/-- The copy `1` of `couplingSubst δ c₀ c` has coefficient `1` for `c = c₀` and `0` otherwise. -/
@[simp]
theorem couplingSubst_one : couplingSubst δ c₀ c 1 = if c = c₀ then 1 else 0 := by
  simp [couplingSubst_def]

end ZeroOne

/-- **The coupling coefficients have norm at most one.** In a seminormed ring, if `‖δ c‖₊ ≤ 1` and
`‖1‖₊ ≤ 1`, then every coefficient of `couplingSubst δ c₀ c` has norm at most `1`. This is the
hypothesis `ha` of `TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_copySubst`.

This adapts `New.norm_couplingSubst_le_one` in `src/New/Derivatives/Sharpness/Couplings.lean` of
<https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>, there over
`ℂ_[p]`. -/
theorem nnNorm_couplingSubst_le_one [SeminormedRing R] {δ : ι → R} {c : ι} (hδ : ‖δ c‖₊ ≤ 1)
    (h_one : ‖(1 : R)‖₊ ≤ 1) (c₀ : ι) (k : Fin 2) : ‖couplingSubst δ c₀ c k‖₊ ≤ 1 := by
  match k with
  | 0 =>
    rw [couplingSubst_zero]
    exact hδ
  | 1 =>
    rw [couplingSubst_one]
    split_ifs
    · exact h_one
    · rw [nnNorm_zero]
      exact zero_le_one

end Coefficients

variable {σ R ι : Type*} [CommRing R] [DecidableEq ι]

/-- **Only the factor `c₀` involves the copy `z''`.** With `c₀ ∈ s`, the derivative of
`∏ c ∈ s, (F c) (couplingSubst δ c₀ c)` in `z''_x` is `(∂_x F_(c₀))(δ_(c₀) z' + z'')` times the
product of the other factors. Any set of variables is allowed. -/
theorem pderiv_prod_copySubst_couplingSubst (δ : ι → R) {c₀ : ι} {s : Finset ι} (hc₀ : c₀ ∈ s)
    (F : ι → MvPowerSeries σ R) (x : σ) :
    pderiv (x, 1) (∏ c ∈ s, copySubst (couplingSubst δ c₀ c) (F c)) =
      copySubst (couplingSubst δ c₀ c₀) (pderiv x (F c₀)) *
        ∏ c ∈ s.erase c₀, copySubst (couplingSubst δ c₀ c) (F c) := by
  -- By the chain rule, the factors `c ≠ c₀` have derivative `0` in the copy `1`.
  have h_rest (c : ι) (_ : c ∈ s) (hc : c ≠ c₀) :
      (∏ i ∈ s.erase c, copySubst (couplingSubst δ c₀ i) (F i)) •
        pderiv (x, 1) (copySubst (couplingSubst δ c₀ c) (F c)) = 0 := by
    simp [pderiv_copySubst, hc]
  rw [Derivation.leibniz_prod, sum_eq_single_of_mem c₀ hc₀ h_rest]
  simp [pderiv_copySubst, smul_eq_mul, mul_comm]

/-- **The derivative in the copy `z''` after a coupling substitution.** Let `c₀ ∈ s` and
`∂_x F_(c₀) = L F_(c₀)`. Then the derivative of `G = ∏ c ∈ s, (F c) (couplingSubst δ c₀ c)`, that
is, of `G(z', z'') = F_(c₀)(δ_(c₀) z' + z'') ∏_(c ∈ s, c ≠ c₀) F_c(δ_c z')`, in `z''_x` is
`L(δ_(c₀) z' + z'') G`. Any set of variables is allowed.

This adapts `New.pderiv_prod_copySubst_couplingSubst` in
`src/New/Derivatives/Sharpness/Couplings.lean` of
<https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>, there over
`Fin (n + 1)` with `c₀ = 0`, `δ 0 = 1`, finitely many variables and one series `F` in every
factor. -/
theorem pderiv_prod_copySubst_couplingSubst_of_pderiv_eq_mul (δ : ι → R) {c₀ : ι}
    {s : Finset ι} (hc₀ : c₀ ∈ s) {F : ι → MvPowerSeries σ R} {L : MvPowerSeries σ R} {x : σ}
    (hF : pderiv x (F c₀) = L * F c₀) :
    pderiv (x, 1) (∏ c ∈ s, copySubst (couplingSubst δ c₀ c) (F c)) =
      copySubst (couplingSubst δ c₀ c₀) L * ∏ c ∈ s, copySubst (couplingSubst δ c₀ c) (F c) := by
  rw [pderiv_prod_copySubst_couplingSubst δ hc₀ F x, hF, map_mul, mul_assoc,
    mul_prod_erase s (fun c ↦ copySubst (couplingSubst δ c₀ c) (F c)) hc₀]

end TauCeti

namespace MvPowerSeries

open Finset TauCeti

/-- Suppose the distinguished factor has the form `F i₀ = W exp(c Z)`, where `W` has inverse
`Winv` and `Z` has zero constant term. The product of the coupling substitutions factors as
the exponential of `c` times the difference of the two translated copies of `Z`, times three
factors. These are the copy `![1, 0]` of the product `U` of the rescaled series, the translated
copy `![δ i₀, 1]` of `W`, and the copy `![δ i₀, 0]` of `Winv`. -/
theorem prod_copySubst_couplingSubst_factor {X K I : Type*} [CommRing K] [Algebra ℚ K]
    [Fintype I] [DecidableEq I]
    (F : I → MvPowerSeries X K) (U W Winv Z : MvPowerSeries X K) (c : K) (δ : I → K) (i₀ : I)
    (hZ : constantCoeff Z = 0) (hWI : W * Winv = 1)
    (hF : F i₀ = W * (PowerSeries.exp K).subst (c • Z))
    (hU : ∏ i : I, rescale (fun _ : X ↦ δ i) (F i) = U) :
    ∏ i : I, copySubst (couplingSubst δ i₀ i) (F i) =
      copySubst ![1, 0] U * copySubst ![δ i₀, 1] W * copySubst ![δ i₀, 0] Winv *
        (PowerSeries.exp K).subst (c • (copySubst ![δ i₀, 1] Z - copySubst ![δ i₀, 0] Z)) := by
  classical
  let d := δ i₀
  let B := (univ.erase i₀).prod fun i ↦ copySubst ![δ i, 0] (F i)
  have hG : ∏ i : I, copySubst (couplingSubst δ i₀ i) (F i) =
      copySubst ![d, 1] (F i₀) * B := by
    -- The distinguished factor has the weights `![d, 1]`, and the others `![δ i, 0]`.
    have hc₀ : couplingSubst δ i₀ i₀ = ![d, 1] := by simp [couplingSubst_def, d]
    rw [← mul_prod_erase _ _ (mem_univ i₀), hc₀]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi ↦ by
      rw [couplingSubst_def, ite_eq_right (ne_of_mem_erase hi)])
  have hB : copySubst ![1, 0] U = copySubst ![d, 0] (F i₀) * B := by
    rw [← hU, map_prod, ← mul_prod_erase _ _ (mem_univ i₀)]
    have hsource (r : K) : (fun k ↦ ![1, (0 : K)] k * r) = ![r, 0] := by
      simpa [Pi.smul_def, mul_comm r] using Matrix.smul_vec2 r (1 : K) 0
    have hr (r : K) (P : MvPowerSeries X K) :
        (rescale fun _ : X × Fin 2 ↦ r) (copySubst ![1, 0] P) = copySubst ![r, 0] P :=
      (rescale_copySubst_copies ![1, 0] (fun _ ↦ r) P).trans (by rw [hsource])
    simp only [← rescale_copySubst, hr, B, d]
  let Z₀ := copySubst ![d, 0] Z
  let Z₁ := copySubst ![d, 1] Z
  have hz₀ : PowerSeries.HasSubst (c • Z₀) := .of_constantCoeff_zero (by
    simp only [Z₀, constantCoeff_smul, constantCoeff_copySubst, hZ, smul_zero])
  have hz' : PowerSeries.HasSubst (c • (Z₁ - Z₀)) := .of_constantCoeff_zero (by
    simp only [Z₀, Z₁, constantCoeff_smul, map_sub, constantCoeff_copySubst, sub_self, smul_zero])
  have hE : (PowerSeries.exp K).subst (c • Z₀) *
      (PowerSeries.exp K).subst (c • (Z₁ - Z₀)) = (PowerSeries.exp K).subst (c • Z₁) := by
    rw [← PowerSeries.subst_exp_add hz₀ hz', ← smul_add, add_sub_cancel]
  have hunit := congrArg (copySubst ![d, 0]) hWI
  rw [map_mul, map_one] at hunit
  rw [hG, hB, hF]
  have hs : PowerSeries.HasSubst (c • Z) := .of_constantCoeff_zero (by simp [hZ])
  have hcs (a : Fin 2 → K) : copySubst a ((PowerSeries.exp K).subst (c • Z)) =
      (PowerSeries.exp K).subst (c • copySubst a Z) := by
    rw [copySubst_apply, subst_powerSeriesSubst (hasSubst_sum_smul_X a) hs, ← copySubst_apply,
      map_smul]
  simp only [map_mul, hcs]
  rw [← hE]
  linear_combination -B * (PowerSeries.exp K).subst (c • Z₀) *
    copySubst ![d, 1] W * (PowerSeries.exp K).subst (c • (Z₁ - Z₀)) * hunit

end MvPowerSeries
