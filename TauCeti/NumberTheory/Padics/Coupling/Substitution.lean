/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.RingTheory.MvPowerSeries.CopySubst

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
  `TauCeti.couplingSubst_zero` and `TauCeti.couplingSubst_one` evaluating them.
* `TauCeti.nnNorm_couplingSubst_le_one`: the coefficients are integral when `δ c` and `1` are.
* `TauCeti.pderiv_prod_copySubst_couplingSubst`: the derivative in the copy `z''` of the product
  differentiates the factor `c₀` alone.
* `TauCeti.pderiv_prod_copySubst_couplingSubst_of_pderiv_eq_mul`: if `∂_x F_(c₀) = L F_(c₀)`, the
  derivative is `L(δ_(c₀) z' + z'')` times the product.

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

/-- The copy `0` of `couplingSubst δ c₀ c` has coefficient `δ c`. -/
@[simp]
theorem couplingSubst_zero : couplingSubst δ c₀ c 0 = δ c := by
  simp [couplingSubst]

/-- The copy `1` of `couplingSubst δ c₀ c` has coefficient `1` for `c = c₀` and `0` otherwise. -/
@[simp]
theorem couplingSubst_one : couplingSubst δ c₀ c 1 = if c = c₀ then 1 else 0 := by
  simp [couplingSubst]

end ZeroOne

/-- **The coupling coefficients are integral.** In a seminormed ring, if `‖δ c‖₊ ≤ 1` and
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
  -- The factors `c ≠ c₀` do not involve the copy `1`.
  have h_rest : pderiv (x, 1) (∏ c ∈ s.erase c₀, copySubst (couplingSubst δ c₀ c) (F c)) = 0 :=
    prod_induction _ (pderiv (x, 1) · = 0)
      (fun G G' hG hG' ↦ by simp [Derivation.leibniz, hG, hG'])
      (Derivation.map_one_eq_zero _)
      fun c hc ↦ by simp [pderiv_copySubst, ne_of_mem_erase hc]
  -- The chain rule differentiates the factor `c₀`.
  have h_first : pderiv (x, 1) (copySubst (couplingSubst δ c₀ c₀) (F c₀)) =
      copySubst (couplingSubst δ c₀ c₀) (pderiv x (F c₀)) := by
    simp [pderiv_copySubst]
  rw [← mul_prod_erase s (fun c ↦ copySubst (couplingSubst δ c₀ c) (F c)) hc₀,
    Derivation.leibniz, h_rest, h_first, smul_zero, zero_add, smul_eq_mul]
  ring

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
