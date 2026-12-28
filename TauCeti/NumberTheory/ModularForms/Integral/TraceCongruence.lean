/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.BoundedDenominators
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.LevelOne
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Trace
public import TauCeti.NumberTheory.ModularForms.LevelOne.DeligneCongruence

import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Ribet's trace step: removing the last factor `Γ₀(ℓ)` from the level modulo `ℓ`

Let `p` be a prime exactly dividing `N` and `f ∈ S_k(Γ₁(N), χ₀ ∘ π)` a cusp form whose nebentypus
comes from a character `χ₀` modulo `N / p`, so that `f` is a form on `Γ₁(N / p) ∩ Γ₀(p)`. Suppose
the `q`-expansion of `f` has coefficients in a ring `O` mapping to `ℂ`, and let `red : O → R` be a
reduction to a ring of characteristic `p`. Then some cusp form of **level `Γ₁(N / p)`**, nebentypus
`χ₀` and larger weight has `q`-expansion with coefficients in `O` reducing to that of `f`. This is
Step 4 of Ribet's removal of the coefficient prime from the level.

The form is a multiple of the trace of `F = f g ^ i` to level `N / p`
(`TauCeti.exists_qExpansion_coeff_eq_add_mul_atkinLehnerOperatorGamma1Cusp`), whose `n`-th
coefficient is

`aₙ(F) + p ^ (2 - w) χ₀(p)⁻¹ a_{pn}(W_p F)`,   `w = k + i a`.

Here `g = V₁ e - p ^ a V_p e` for a level-one form `e` of weight `a > 0` with integral
`q`-expansion congruent to `1` modulo `p`, such as a multiple of the Eisenstein series `E_{p - 1}`
(`TauCeti.ModularForm.exists_natCast_eq_one_and_map_intCast_eq_qExpansion_nsmul_E`). The form `g`
has trivial nebentypus and is again congruent to `1`, so `aₙ(F) ≡ aₙ(f)`, while its
Atkin–Lehner image `p ^ (a - 1) (V_p e - V₁ e)` is divisible by `p ^ a`
(`TauCeti.atkinLehnerOperatorGamma1_levelRaise_one_sub_smul_levelRaise`). Since
`W_p F = p ^ i (W_p f) (W_p g) ^ i`, the Atkin–Lehner term is `p ^ (2 - k + i)` times a coefficient
of `(W_p f) ((W_p g) / p ^ a) ^ i`. The denominators of `W_p f` are bounded by an integer `D`
independent of `i`
(`TauCeti.exists_integral_multiple_qExpansion_coeff_atkinLehnerOperatorGamma1Cusp`).
Once `i` exceeds `k` plus the `p`-adic valuation of `D`, the Atkin–Lehner term is divisible by `p`
after the prime-to-`p` part `D'` of `D` is cleared. Scaling by `m D'` with `m D' ≡ 1` modulo `p`
gives the form.

## Main results

* `TauCeti.exists_mem_modFormCharSpace_one_qExpansion_eq_map_and_atkinLehnerOperatorGamma1`: the
  auxiliary form `g` of level `N` with integral expansion congruent to `1` and Atkin–Lehner image
  divisible by `p ^ a`.
* `TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_trace`: the trace step
  over a coefficient ring `O`, given the auxiliary level-one form and bounded denominators of the
  Atkin–Lehner image of `f`.
* `TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_isExactDivisor`: the trace
  step for coefficients in the algebraic integers, with no further hypotheses.

## References

* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, in *Motives*, Proc. Sympos.
  Pure Math. 55, Part 2 (1994), proof of Theorem 2.1, Step 4 (author p. 6).
* J.-P. Serre, *Formes modulaires et fonctions zêta `p`-adiques*, Modular functions of one
  variable III, Lecture Notes in Math. 350 (1973), §3, for the auxiliary form `V₁ e - p ^ a V_p e`.
-/

public section

open Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane PowerSeries

open scoped MatrixGroups ModularForm Pointwise TauCeti.ExactDivisor

namespace TauCeti

variable {N p : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}

/-! ### The auxiliary form congruent to `1` -/

/-- **The auxiliary form of the trace step.** Let `p` be a prime dividing `N`, `W` an Atkin–Lehner
matrix for `p` at level `N`, and `e` a level-one form of weight `a > 0` whose `q`-expansion is the
image of an integral series congruent to `1` modulo `p`. Then `g = V₁ e - p ^ a V_p e` is a form of
level `Γ₁(N)` with trivial nebentypus, whose expansion is integral and congruent to `1` modulo
`p`, and whose Atkin–Lehner image `W_p g` has expansion `p ^ a` times an integral series. -/
theorem exists_mem_modFormCharSpace_one_qExpansion_eq_map_and_atkinLehnerOperatorGamma1
    (hp : p.Prime) (hpN : p ∣ N) (h : IsAtkinLehnerMatrix N p M) {a : ℕ} (ha : a ≠ 0)
    (e : ModularForm ((Gamma1 1).map (mapGL ℝ)) a) {H : ℤ⟦X⟧}
    (he : qExpansion 1 e = H.map (Int.castRingHom ℂ))
    (he1 : H.map (Int.castRingHom (ZMod p)) = 1) :
    ∃ g ∈ modFormCharSpace (a : ℤ) (1 : (ZMod N)ˣ →* ℂˣ), ∃ G G' : ℤ⟦X⟧,
      qExpansion 1 g = G.map (Int.castRingHom ℂ) ∧ G.map (Int.castRingHom (ZMod p)) = 1 ∧
      qExpansion 1 (atkinLehnerOperatorGamma1 hp.pos hpN h a g) =
        C ((p : ℂ) ^ a) * G'.map (Int.castRingHom ℂ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ) :=
    Gamma1_map_le_conjAct_scaleGL_of_dvd (by simp)
  have hp' :
      (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL p)⁻¹ • (Gamma1 1).map (mapGL ℝ) :=
    Gamma1_map_le_conjAct_scaleGL_of_dvd (by rwa [mul_one])
  have h1 := one_mem_strictPeriods_Gamma1_map 1
  have hN1 := one_mem_strictPeriods_Gamma1_map N
  -- `expand p H - H` vanishes modulo `p`, so it is `p` times an integral series `G'`
  obtain ⟨G', hG'⟩ : C (p : ℤ) ∣ H.expand p hp.ne_zero - H := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr fun n ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
    have hmap : (H.expand p hp.ne_zero - H).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [map_sub, map_expand, he1, map_one, sub_self]
    simpa [-map_expand] using congrArg (coeff n) hmap
  refine ⟨ModularForm.levelRaise 1 h₁ e - ((p : ℂ) ^ (a : ℤ)) • ModularForm.levelRaise p hp' e,
    ?_, H - C ((p : ℤ) ^ a) * H.expand p hp.ne_zero, G', ?_, ?_, ?_⟩
  · have he' : e ∈ modFormCharSpace (a : ℤ) (1 : (ZMod 1)ˣ →* ℂˣ) := by
      exact (mem_modFormCharSpace_iff _ _ e).mpr fun d ↦ by simp [Subsingleton.elim d 1]
    have hV (d : ℕ) [NeZero d] (hd : d * 1 ∣ N) :
        ModularForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hd) e ∈
          modFormCharSpace (a : ℤ) (1 : (ZMod N)ˣ →* ℂˣ) := by
      simpa using ModularForm.levelRaise_mem_modFormCharSpace_of_dvd hd 1 he'
    exact Submodule.sub_mem _ (hV 1 (by simp)) (Submodule.smul_mem _ _ (hV p (by simpa using hpN)))
  · rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos hN1, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos hN1, ModularForm.qExpansion_levelRaise h1 h₁,
      ModularForm.qExpansion_levelRaise h1 hp', expand_one_apply, he]
    simp [smul_eq_C_mul]
  · simp [he1, ha, ← map_natCast (C (R := ZMod p))]
  · rw [atkinLehnerOperatorGamma1_levelRaise_one_sub_smul_levelRaise hpN h h₁ hp', FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos hN1, FunLike.coe_sub,
      ModularForm.qExpansion_sub one_pos hN1, ModularForm.qExpansion_levelRaise h1 h₁,
      ModularForm.qExpansion_levelRaise h1 hp', expand_one_apply, he, ← map_expand, ← map_sub,
      hG', map_mul, map_C, smul_eq_C_mul, ← mul_assoc, ← map_mul, eq_intCast, Int.cast_natCast,
      ← zpow_natCast, ← zpow_add_one₀ (Nat.cast_ne_zero.mpr hp.ne_zero),
      show ((a : ℤ) - 1 + 1) = (a : ℕ) by ring, zpow_natCast]

/-! ### The trace step -/

variable [NeZero N]

/-- The product `f g ^ i` of a cusp form of nebentypus `χ` and a power of a form of trivial
nebentypus has nebentypus `χ`. -/
private theorem mulModularForm_pow_mem_cuspFormCharSpace {k : ℤ} {a : ℕ} {χ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ)
    {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) a} (hg : g ∈ modFormCharSpace (a : ℤ) 1)
    (i : ℕ) : f.mulModularForm (g.pow i) ∈ cuspFormCharSpace (k + i * a) χ := by
  rw [mem_cuspFormCharSpace_iff_nebentypus] at hf ⊢
  rw [mem_modFormCharSpace_iff_nebentypus] at hg
  intro γ
  rw [CuspForm.coe_mulModularForm, ModularForm.coe_pow, ModularForm.mul_slash,
    ModularForm.pow_slash, hf γ, hg γ]
  simp

/-- The Atkin–Lehner image of `f g ^ i` is `Q ^ i (W_Q f) (W_Q g) ^ i`, read on
`q`-expansions. -/
private theorem qExpansion_atkinLehnerOperatorGamma1Cusp_mulModularForm_pow {Q : ℕ} (hQ : 0 < Q)
    (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) {k : ℤ} {a : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (g : ModularForm ((Gamma1 N).map (mapGL ℝ)) a)
    (i : ℕ) :
    qExpansion 1 (atkinLehnerOperatorGamma1Cusp hQ hQN h (k + i * a) (f.mulModularForm (g.pow i))) =
      C ((Q : ℂ) ^ i) * (qExpansion 1 (atkinLehnerOperatorGamma1Cusp hQ hQN h k f) *
        qExpansion 1 (atkinLehnerOperatorGamma1 hQ hQN h a g) ^ i) := by
  have h1 := one_mem_strictPeriods_Gamma1_map N
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hcoe : ⇑(atkinLehnerOperatorGamma1Cusp hQ hQN h (k + i * a) (f.mulModularForm (g.pow i))) =
      ((Q : ℂ) ^ i) • ⇑((atkinLehnerOperatorGamma1Cusp hQ hQN h k f).mulModularForm
        ((atkinLehnerOperatorGamma1 hQ hQN h a g).pow i)) := by
    rw [coe_atkinLehnerOperatorGamma1Cusp, CuspForm.coe_mulModularForm, ModularForm.coe_pow,
      ModularForm.mul_slash, ModularForm.pow_slash, CuspForm.coe_mulModularForm,
      ModularForm.coe_pow, coe_atkinLehnerOperatorGamma1Cusp, coe_atkinLehnerOperatorGamma1,
      val_det_atkinLehnerGL]
    ext τ
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Complex.real_smul, smul_eq_mul,
      Nat.abs_cast, Complex.ofReal_zpow, Complex.ofReal_natCast]
    have hQi : (Q : ℂ) * (Q : ℂ) ^ ((i : ℤ) - 1) = (Q : ℂ) ^ i := by
      rw [← zpow_one_add₀ hQ0, add_sub_cancel, zpow_natCast]
    linear_combination ((⇑f ∣[k] atkinLehnerGL hQ h) τ * (⇑g ∣[(a : ℤ)] atkinLehnerGL hQ h) τ ^ i) *
      hQi
  rw [hcoe, ModularForm.qExpansion_smul one_pos h1, CuspForm.coe_mulModularForm,
    ModularForm.qExpansion_mul_coe one_pos h1, ModularForm.qExpansion_pow one_pos h1,
    smul_eq_C_mul]

/-- The `q`-expansion of a multiple `s • g₀` of the trace `g₀` of `f g ^ i`, where the
denominators `D` of `W_p f` satisfy `s p ^ (2 - k + i) = s' D`: it is the image of
`s F G ^ i + s' c (a_{pn}((D W_p f) (p ^ {-a} W_p g) ^ i))ₙ`. -/
private theorem qExpansion_smul_trace_eq_map {O : Type*} [CommRing O] (hp : p.Prime)
    (hpN : p ∣ N) (h : IsAtkinLehnerMatrix N p M) {χ₀ : (ZMod (N / p))ˣ →* ℂˣ} {k : ℤ} {a i : ℕ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (ι : O →+* ℂ) {F : O⟦X⟧}
    (hF : qExpansion 1 f = F.map ι) {D : ℕ} (hD : D ≠ 0) {FW : O⟦X⟧}
    (hFW : C (D : ℂ) * qExpansion 1 (atkinLehnerOperatorGamma1Cusp hp.pos hpN h k f) = FW.map ι)
    {c : O}
    (hc : ι c = ↑(χ₀ (ZMod.unitOfCoprime p (h.isExactDivisor hp.ne_zero hpN).coprime))⁻¹)
    {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) a} {G G' : ℤ⟦X⟧}
    (hgq : qExpansion 1 g = G.map (Int.castRingHom ℂ))
    (hWg : qExpansion 1 (atkinLehnerOperatorGamma1 hp.pos hpN h a g) =
      C ((p : ℂ) ^ a) * G'.map (Int.castRingHom ℂ))
    {g₀ : CuspForm ((Gamma1 (N / p)).map (mapGL ℝ)) (k + i * a)}
    (hg₀ : ∀ n : ℕ, (qExpansion 1 g₀).coeff n =
      (qExpansion 1 (f.mulModularForm (g.pow i))).coeff n +
      (p : ℂ) ^ (2 - (k + i * a)) *
        ↑(χ₀ (ZMod.unitOfCoprime p (h.isExactDivisor hp.ne_zero hpN).coprime))⁻¹ *
        (qExpansion 1 (atkinLehnerOperatorGamma1Cusp hp.pos hpN h (k + i * a)
          (f.mulModularForm (g.pow i)))).coeff (p * n))
    {s s' : ℕ} (hs : (s : ℂ) * (p : ℂ) ^ (2 - k + i) = s' * D) :
    qExpansion 1 ((s : ℂ) • g₀) = (C (s : O) * (F * G.map (Int.castRingHom O) ^ i) +
      C ((s' : O) * c) *
        PowerSeries.mk (fun n ↦ coeff (p * n) (FW * G'.map (Int.castRingHom O) ^ i))).map ι := by
  have h1 := one_mem_strictPeriods_Gamma1_map N
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hι : ∀ J : ℤ⟦X⟧, J.map (Int.castRingHom ℂ) = (J.map (Int.castRingHom O)).map ι :=
    fun J ↦ by ext n; simp
  have hfg : qExpansion 1 (f.mulModularForm (g.pow i)) =
      (F * G.map (Int.castRingHom O) ^ i).map ι := by
    rw [CuspForm.coe_mulModularForm, ModularForm.qExpansion_mul_coe one_pos h1,
      ModularForm.qExpansion_pow one_pos h1, hF, hgq, hι G, map_mul, map_pow]
  have hW : qExpansion 1
      (atkinLehnerOperatorGamma1Cusp hp.pos hpN h (k + i * a) (f.mulModularForm (g.pow i))) =
        C ((p : ℂ) ^ i * (D : ℂ)⁻¹ * (p : ℂ) ^ (a * i)) *
          (FW * G'.map (Int.castRingHom O) ^ i).map ι := by
    have hWf : qExpansion 1 (atkinLehnerOperatorGamma1Cusp hp.pos hpN h k f) =
        C ((D : ℂ)⁻¹) * FW.map ι := by
      rw [← hFW, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD), map_one,
        one_mul]
    rw [qExpansion_atkinLehnerOperatorGamma1Cusp_mulModularForm_pow, hWf, hWg, hι G']
    simp only [map_mul, map_pow]
    ring
  -- the scalar in front of the Atkin–Lehner term is `s'`
  have key : (s : ℂ) * ((p : ℂ) ^ (2 - (k + i * a)) * (p : ℂ) ^ i * (D : ℂ)⁻¹ *
      (p : ℂ) ^ (a * i)) = s' := by
    have hz : (p : ℂ) ^ (2 - (k + i * a)) * (p : ℂ) ^ i * (p : ℂ) ^ (a * i) =
        (p : ℂ) ^ (2 - k + i) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp0, ← zpow_add₀ hp0]
      congr 1
      push_cast
      ring
    field_simp
    linear_combination (s : ℂ) * hz + hs
  ext n
  rw [ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map _),
    PowerSeries.coeff_smul, hg₀ n, hfg, hW, coeff_C_mul, ← hc]
  simp only [coeff_map, map_add, coeff_C_mul, coeff_mk]
  simp only [map_mul, map_natCast, smul_eq_mul]
  linear_combination (ι c * ι (coeff (p * n) (FW * G'.map (Int.castRingHom O) ^ i))) * key

/-- **Ribet's trace step over a coefficient ring.** Let `p` be a prime dividing `N`, `W` an
Atkin–Lehner matrix for `p` at level `N` with lower-right entry `p` modulo `N / p`, and
`f ∈ S_k(Γ₁(N), χ₀ ∘ π)` with `χ₀` a character modulo `N / p`. Suppose:

* the `q`-expansion of `f` is the image of `F` under `ι : O → ℂ`;
* the Atkin–Lehner image `W_p f` has bounded denominators: `D • W_p f` has expansion in `ι(O)`
  for some natural number `D ≠ 0`;
* `χ₀(p)⁻¹` lies in `ι(O)`;
* `e` is a level-one form of weight `a > 0` whose expansion is integral and congruent to `1`
  modulo `p`.

Then for a reduction `red : O → R` to a ring of characteristic `p`, some cusp form of level
`Γ₁(N / p)`, nebentypus `χ₀` and weight `k + i a` has expansion the image of a series over `O`
with the same reduction as `F`. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_trace {O R : Type*}
    [CommRing O] [CommRing R] (hp : p.Prime) (hpN : p ∣ N) (h : IsAtkinLehnerMatrix N p M)
    (hM : ((M 1 1 : ℤ) : ZMod (N / p)) = p) {χ₀ : (ZMod (N / p))ˣ →* ℂˣ} {k : ℤ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k (χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN))))
    (ι : O →+* ℂ) {F : O⟦X⟧} (hF : qExpansion 1 f = F.map ι) {D : ℕ} (hD : D ≠ 0)
    {FW : O⟦X⟧}
    (hFW : C (D : ℂ) * qExpansion 1 (atkinLehnerOperatorGamma1Cusp hp.pos hpN h k f) = FW.map ι)
    {c : O}
    (hc : ι c = ↑(χ₀ (ZMod.unitOfCoprime p (h.isExactDivisor hp.ne_zero hpN).coprime))⁻¹)
    {a : ℕ} (ha : a ≠ 0) (e : ModularForm ((Gamma1 1).map (mapGL ℝ)) a) {H : ℤ⟦X⟧}
    (he : qExpansion 1 e = H.map (Int.castRingHom ℂ))
    (he1 : H.map (Int.castRingHom (ZMod p)) = 1) (red : O →+* R) [CharP R p] :
    ∃ i : ℕ, ∃ g ∈ cuspFormCharSpace (k + i * a) χ₀,
      ∃ G : O⟦X⟧, qExpansion 1 g = G.map ι ∧ G.map red = F.map red := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨g, hg, G, G', hgq, hG1, hWg⟩ :=
    exists_mem_modFormCharSpace_one_qExpansion_eq_map_and_atkinLehnerOperatorGamma1 hp hpN h ha e
      he he1
  -- split `D = p ^ v * D'` with `D'` prime to `p`, and invert `D'` modulo `p`
  obtain ⟨v, D', hD', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hD p hp.ne_one
  set m : ℕ := ((D' : ZMod p)⁻¹).val
  have hm : ((m * D' : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val,
      inv_mul_cancel₀ (by rwa [Ne, ZMod.natCast_eq_zero_iff])]
  -- the exponent `i` makes `t = 2 - k + i - v` positive
  set i : ℕ := (k - 1 + v).toNat + 1
  set t : ℕ := (2 - k + i - v).toNat
  have ht : (t : ℤ) = 2 - k + i - v := Int.toNat_of_nonneg (by omega)
  have ht0 : t ≠ 0 := by omega
  have hs : ((m * D' : ℕ) : ℂ) * (p : ℂ) ^ (2 - k + i) =
      ((m * p ^ t : ℕ) : ℂ) * (p ^ v * D' : ℕ) := by
    have hz : (p : ℂ) ^ (2 - k + i) = (p : ℂ) ^ t * (p : ℂ) ^ v := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp0, ht, sub_add_cancel]
    push_cast
    rw [hz]
    ring
  -- the trace of `f g ^ i`
  obtain ⟨g₀, hg₀, hcoeff⟩ := exists_qExpansion_coeff_eq_add_mul_atkinLehnerOperatorGamma1Cusp hp
    hpN h hM (mulModularForm_pow_mem_cuspFormCharSpace hf hg i)
  refine ⟨i, ((m * D' : ℕ) : ℂ) • g₀, Submodule.smul_mem _ _ hg₀, _,
    qExpansion_smul_trace_eq_map hp hpN h ι hF hD hFW hc hgq hWg hcoeff hs, ?_⟩
  -- the reduction: `m D' ≡ 1`, `g ≡ 1` and `p ≡ 0` modulo `p`
  have hGR : (G.map (Int.castRingHom O)).map red = 1 := by
    calc (G.map (Int.castRingHom O)).map red =
        (G.map (Int.castRingHom (ZMod p))).map (ZMod.castHom (dvd_refl p) R) := by ext n; simp
      _ = 1 := by rw [hG1, map_one]
  have hmR : red ((m * D' : ℕ) : O) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) R) hm
    rwa [map_natCast, map_one, ← map_natCast red] at this
  have hpR : red ((m * p ^ t : ℕ) : O) = 0 := by
    rw [map_natCast, Nat.cast_mul, Nat.cast_pow, CharP.cast_eq_zero R p, zero_pow ht0, mul_zero]
  simp only [map_add, map_mul, map_C, map_pow, hGR, hmR, hpR, one_pow, mul_one, zero_mul, map_zero,
    map_one, one_mul, add_zero]

/-- **Ribet's trace step for forms with algebraic-integer coefficients.** Let `p` be a prime
exactly dividing `N` and `f ∈ S_k(Γ₁(N), χ₀ ∘ π)` a cusp form whose `q`-expansion has
algebraic-integer coefficients, with `χ₀` a character modulo `N / p`. For any reduction
`red : 𝓞 → R` of the algebraic integers to a ring of characteristic `p`, some cusp form of level
`Γ₁(N / p)`, nebentypus `χ₀` and weight `k + 4 i (p - 1)` has algebraic-integer coefficients with
the same reduction as those of `f`.

The auxiliary level-one form is a rescaled `E_{4 (p - 1)}`, congruent to `1` modulo `p`
(`ModularForm.exists_natCast_eq_one_and_map_intCast_eq_qExpansion_nsmul_E`), and the
denominators of `W_p f` are bounded by
`exists_integral_multiple_qExpansion_coeff_atkinLehnerOperatorGamma1Cusp`. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_isExactDivisor
    {R : Type*} [CommRing R] (hp : p.Prime) (hpN : p ∥ N) {χ₀ : (ZMod (N / p))ˣ →* ℂˣ} {k : ℤ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k (χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN.dvd))))
    {F : (integralClosure ℤ ℂ)⟦X⟧} (hF : qExpansion 1 f = F.map (algebraMap _ ℂ))
    (red : integralClosure ℤ ℂ →+* R) [CharP R p] :
    ∃ i : ℕ, ∃ g ∈ cuspFormCharSpace (k + i * (4 * (p - 1) : ℕ)) χ₀,
      ∃ G : (integralClosure ℤ ℂ)⟦X⟧, qExpansion 1 g = G.map (algebraMap _ ℂ) ∧
        G.map red = F.map red := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (N / p) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN.dvd) hp.pos).ne'⟩
  have hW := isAtkinLehnerMatrix_atkinLehnerMatrix hpN
  have hM : ((atkinLehnerMatrix N p 1 1 : ℤ) : ZMod (N / p)) = p := by
    rw [atkinLehnerMatrix_one_one, Int.cast_natCast]
  -- the denominators of `W_p f` are bounded
  have halg : ∀ n, IsAlgebraic ℚ ((qExpansion 1 f).coeff n) := fun n ↦ by
    rw [hF, coeff_map]
    exact ((coeff n F).property.tower_top (A := ℚ)).isAlgebraic
  obtain ⟨D, hD, hDi⟩ :=
    exists_integral_multiple_qExpansion_coeff_atkinLehnerOperatorGamma1Cusp hp.pos hpN.dvd hW f
      halg
  -- the character values are roots of unity, hence algebraic integers
  have hc (u : (ZMod (N / p))ˣ) : IsIntegral ℤ (((χ₀ u)⁻¹ : ℂˣ) : ℂ) := by
    obtain ⟨n, hn, hxn⟩ := (χ₀.isOfFinOrder (isOfFinOrder_of_finite u⁻¹)).exists_pow_eq_one
    refine IsIntegral.of_pow hn ?_
    rw [← map_inv, ← Units.val_pow_eq_pow_val, hxn, Units.val_one]
    exact isIntegral_one
  -- the auxiliary level-one form `E_{4 (p - 1)}`, rescaled to be congruent to `1`
  have ha : 3 ≤ 4 * (p - 1) := by have := hp.two_le; omega
  obtain ⟨D₀, -, H, hH, hH1⟩ :=
    ModularForm.exists_natCast_eq_one_and_map_intCast_eq_qExpansion_nsmul_E ha
      ⟨2 * (p - 1), by ring⟩
    (ModularForm.norm_eisensteinMultiplier_lt_one_of_dvd (dvd_mul_left _ _))
  exact exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_trace hp hpN.dvd hW hM hf
    (algebraMap _ ℂ) hF hD (FW := PowerSeries.mk fun n ↦ ⟨_, hDi n⟩)
    (by ext n; simp [nsmul_eq_mul]) (c := ⟨_, hc _⟩) rfl (by omega)
    (ModularForm.mcast rfl (D₀ • ModularForm.E ha) Gamma1_one_map_eq_SL) hH.symm hH1 red

end TauCeti
