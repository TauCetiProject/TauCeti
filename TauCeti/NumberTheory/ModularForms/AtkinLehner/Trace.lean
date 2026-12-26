/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.OldSpace
public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Descent
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.LevelSupported

import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Ribet's trace formula at `Γ₁(N / p) ∩ Γ₀(p)`

Let `p` be a prime exactly dividing `N`. A cusp form `f` on `Γ₁(N)` whose nebentypus `χ₀ ∘ π`
comes from a character `χ₀` modulo `N / p` is a cusp form on `Γ₁(N / p) ∩ Γ₀(p)`. Ribet removes
the last factor `Γ₀(p)` from the level of such a form by a trace, written with the partial
Atkin–Lehner operator `W_p` at `Γ₁(N / p) ∩ Γ₀(p)`, the slash by a matrix
`W = !![p x, y; N z, p w]` of determinant `p`. Ribet normalizes `W` by `w = 1`; all that matters
on these forms is that the lower-right entry is `p` modulo `N / p`
(`atkinLehnerOperatorGamma1Cusp_eq_of_intCast_apply_one_one_eq`), and then
`W_p (W_p f) = p ^ (k - 2) χ₀(p) f`
(`atkinLehnerOperatorGamma1Cusp_atkinLehnerOperatorGamma1Cusp_of_intCast_apply_one_one_eq` at
`W₁₁ ≡ p`).

The trace formula says that

`f + p ^ (2 - k) χ₀(p)⁻¹ U_p (W_p f)`

is a cusp form of level `Γ₁(N / p)` with nebentypus `χ₀`. With the normalized slash action
`∣_k g = det(g) ^ (k / 2) …` used by Ribet, the coefficient is his `χ₀(p)⁻¹ p ^ (1 - k / 2)`;
here the unnormalized arithmetic slash action carries the extra `p ^ (1 - k / 2)`. The form is
produced as `p ^ (2 - k) χ₀(p)⁻¹` times Miyake's descent of `W_p f`, which is
`U_p (W_p f) + W_p (W_p f)`
(`restrict_descendCuspForm_eq_heckeUCuspNat_add_atkinLehnerOperatorGamma1Cusp`).
Its `q`-expansion is `a_n(f) + p ^ (2 - k) χ₀(p)⁻¹ a_{p n}(W_p f)`; this is what the congruence
argument of Ribet's level removal consumes, once the coefficients of `W_p f` are shown to be
divisible by a large power of `p`.

On a form `g` of level `N / p`, `W_p g = p ^ (k - 1) χ₀(p) V_p g`
(`atkinLehnerOperatorGamma1Cusp_restrict`), so the trace expression of `g`
is `(p + 1) g`, the index of `Γ₁(N / p) ∩ Γ₀(p)` in `Γ₁(N / p)` times `g`, as it must be for a
trace.

## Main results

* `TauCeti.exists_restrict_eq_add_smul_heckeUCuspNat_atkinLehnerOperatorGamma1Cusp`:
  the trace formula.
* `TauCeti.exists_qExpansion_coeff_eq_add_mul_atkinLehnerOperatorGamma1Cusp`:
  the trace formula on `q`-expansions.
* `TauCeti.restrict_add_smul_heckeUCuspNat_atkinLehnerOperatorGamma1Cusp_restrict`: on forms of
  level `N / p` the trace expression is multiplication by `p + 1`.

## References

* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, in *Motives*, Proc. Sympos.
  Pure Math. 55, Part 2 (1994), proof of Theorem 2.1, Step 4.
* [T. Miyake, *Modular forms*][miyake1989], Lemma 4.6.14, for the descent.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2

open scoped MatrixGroups ModularForm TauCeti.ExactDivisor

namespace TauCeti

variable {p N : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} {k : ℤ}

variable [NeZero N]

/-- The `n`-th `q`-expansion coefficient of `F + c • U_p G` is `a_n(F) + c a_{p n}(G)`. -/
private theorem qExpansion_coeff_add_smul_heckeUCuspNat (hp : p.Prime) (hpN : p ∣ N)
    (F G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (c : ℂ) (n : ℕ) :
    (qExpansion 1 ⇑(F + c • heckeUCuspNat k p hp hpN G)).coeff n =
      (qExpansion 1 F).coeff n + c * (qExpansion 1 G).coeff (p * n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map N),
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N),
    map_add, PowerSeries.coeff_smul, smul_eq_mul, heckeUCuspNat_eq_heckeTCuspNat,
    qExpansion_coeff_heckeTCuspNat_of_primeFactors_subset k p
      (Nat.primeFactors_mono hpN (NeZero.ne N))]

/-- **Ribet's trace formula at `Γ₁(N / p) ∩ Γ₀(p)`.** Let `p` be a prime, `W` an Atkin–Lehner
matrix for `p` at level `N` whose lower-right entry is `p` modulo `N / p`, and `f` a cusp form on
`Γ₁(N)` whose nebentypus `χ₀ ∘ π` comes from a character `χ₀` modulo `N / p`, so that `f` is a cusp
form on `Γ₁(N / p) ∩ Γ₀(p)`. Then `f + p ^ (2 - k) χ₀(p)⁻¹ U_p (W_p f)` is the restriction of a
cusp form of level `Γ₁(N / p)` with nebentypus `χ₀`. In Ribet's argument this form is the trace of
`f` to `Γ₁(N / p)`; here it is `p ^ (2 - k) χ₀(p)⁻¹` times Miyake's descent of `W_p f`. -/
theorem exists_restrict_eq_add_smul_heckeUCuspNat_atkinLehnerOperatorGamma1Cusp
    (hp : p.Prime) (hpN : p ∣ N) (h : IsAtkinLehnerMatrix N p M)
    (hM : ((M 1 1 : ℤ) : ZMod (N / p)) = p) {χ₀ : (ZMod (N / p))ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k (χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN)))) :
    ∃ g ∈ cuspFormCharSpace k χ₀,
      CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (Nat.div_dvd_of_dvd hpN)) g =
        f + ((p : ℂ) ^ (2 - k) *
          ↑(χ₀ (ZMod.unitOfCoprime p (h.isExactDivisor hp.ne_zero hpN).coprime))⁻¹) •
          heckeUCuspNat k p hp hpN (atkinLehnerOperatorGamma1Cusp hp.pos hpN h k f) := by
  have hpsq : ¬ p ^ 2 ∣ N := (h.isExactDivisor hp.ne_zero hpN).not_sq_dvd hp.ne_one
  have hWf := atkinLehnerOperatorGamma1Cusp_mem_cuspFormCharSpace_comp hp.pos hpN h hf
  set u := ZMod.unitOfCoprime p (h.isExactDivisor hp.ne_zero hpN).coprime
  set c : ℂ := (p : ℂ) ^ (2 - k) * ↑(χ₀ u)⁻¹ with hc
  refine ⟨c • descendCuspForm k hp hpN rfl hWf,
    Submodule.smul_mem _ c (descendCuspForm_mem_cuspFormCharSpace k hp hpN rfl hWf), ?_⟩
  -- the descent of `W_p f` is `U_p (W_p f) + W_p (W_p f)`, and `W_p (W_p f) = p ^ (k - 2) χ₀(p) f`
  have hres := restrict_descendCuspForm_eq_heckeUCuspNat_add_atkinLehnerOperatorGamma1Cusp k hp hpN
    hpsq rfl hWf
  rw [atkinLehnerOperatorGamma1Cusp_eq_of_intCast_apply_one_one_eq hp.pos hpN h
      (isAtkinLehnerMatrix_descendExtra hp hpN hpsq)
      (intCast_descendExtra_apply_one_one.trans hM.symm) hWf,
    atkinLehnerOperatorGamma1Cusp_atkinLehnerOperatorGamma1Cusp_of_intCast_apply_one_one_eq hp.pos
      hpN h (u := u) (by rw [hM, ZMod.coe_unitOfCoprime]) 1 χ₀
      (by convert hf using 2; ext; simp), one_apply, one_mul, sq, mul_inv_cancel_right] at hres
  have hc1 : c * ((p : ℂ) ^ (k - 2) * ↑(χ₀ u)) = 1 := by
    rw [hc, mul_mul_mul_comm, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne_zero),
      show 2 - k + (k - 2) = 0 by ring, zpow_zero, one_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  rw [← CuspForm.restrictₗ_apply k ℂ, map_smul, CuspForm.restrictₗ_apply, hres, smul_add,
    smul_smul, hc1, one_smul, add_comm]

/-- **Ribet's trace formula on `q`-expansions**: under the hypotheses of
`exists_restrict_eq_add_smul_heckeUCuspNat_atkinLehnerOperatorGamma1Cusp`,
some cusp form of level `Γ₁(N / p)` with nebentypus `χ₀` has `n`-th coefficient
`a_n(f) + p ^ (2 - k) χ₀(p)⁻¹ a_{p n}(W_p f)`. -/
theorem exists_qExpansion_coeff_eq_add_mul_atkinLehnerOperatorGamma1Cusp
    (hp : p.Prime) (hpN : p ∣ N) (h : IsAtkinLehnerMatrix N p M)
    (hM : ((M 1 1 : ℤ) : ZMod (N / p)) = p) {χ₀ : (ZMod (N / p))ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k (χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN)))) :
    ∃ g ∈ cuspFormCharSpace k χ₀, ∀ n : ℕ,
      (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff n + (p : ℂ) ^ (2 - k) *
        ↑(χ₀ (ZMod.unitOfCoprime p (h.isExactDivisor hp.ne_zero hpN).coprime))⁻¹ *
        (qExpansion 1 (atkinLehnerOperatorGamma1Cusp hp.pos hpN h k f)).coeff (p * n) := by
  obtain ⟨g, hg, hres⟩ :=
    exists_restrict_eq_add_smul_heckeUCuspNat_atkinLehnerOperatorGamma1Cusp
      hp hpN h hM hf
  refine ⟨g, hg, fun n ↦ ?_⟩
  have hq := congrArg (fun F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k ↦ (qExpansion 1 F).coeff n)
    hres
  simp only [CuspForm.coe_restrict] at hq
  rw [hq, qExpansion_coeff_add_smul_heckeUCuspNat]

/-- **The trace formula on forms of level `N / p` is multiplication by the index `p + 1`.** For
`g ∈ S_k(Γ₁(N / p), χ₀)` read at level `N` as `f`, the trace expression of
`exists_restrict_eq_add_smul_heckeUCuspNat_atkinLehnerOperatorGamma1Cusp` is
`(p + 1) f`, since `W_p f = p ^ (k - 1) χ₀(p) V_p g` and `U_p V_p g = g`. -/
theorem restrict_add_smul_heckeUCuspNat_atkinLehnerOperatorGamma1Cusp_restrict (hp : p.Prime)
    (hpN : p ∣ N) (h : IsAtkinLehnerMatrix N p M) (hM : ((M 1 1 : ℤ) : ZMod (N / p)) = p)
    {χ₀ : (ZMod (N / p))ˣ →* ℂˣ} {g : CuspForm ((Gamma1 (N / p)).map (mapGL ℝ)) k}
    (hg : g ∈ cuspFormCharSpace k χ₀) :
    CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (Nat.div_dvd_of_dvd hpN)) g +
        ((p : ℂ) ^ (2 - k) *
          ↑(χ₀ (ZMod.unitOfCoprime p (h.isExactDivisor hp.ne_zero hpN).coprime))⁻¹) •
          heckeUCuspNat k p hp hpN (atkinLehnerOperatorGamma1Cusp hp.pos hpN h k
            (CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (Nat.div_dvd_of_dvd hpN)) g)) =
      ((p : ℂ) + 1) •
        CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (Nat.div_dvd_of_dvd hpN)) g := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set u := ZMod.unitOfCoprime p (h.isExactDivisor hp.ne_zero hpN).coprime
  rw [atkinLehnerOperatorGamma1Cusp_restrict hp.pos hpN h hM hg, map_smul, smul_smul]
  have hc : (p : ℂ) ^ (2 - k) * ↑(χ₀ u)⁻¹ * ((p : ℂ) ^ (k - 1) * ↑(χ₀ u)) = p := by
    rw [mul_mul_mul_comm, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne_zero),
      show 2 - k + (k - 1) = 1 by ring, zpow_one, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      mul_one]
  rw [hc]
  refine CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map N)
    (PowerSeries.ext fun n ↦ ?_)
  dsimp only
  rw [qExpansion_coeff_add_smul_heckeUCuspNat, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N),
    PowerSeries.coeff_smul, smul_eq_mul,
    CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map (N / p))]
  simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left n hp.pos, CuspForm.coe_restrict]
  ring


end TauCeti
