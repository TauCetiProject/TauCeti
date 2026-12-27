/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Vanishing

import TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
import TauCeti.RingTheory.PowerSeries.PowChar

/-!
# Reducing the `ℓ`-depth of the level by `U_ℓ` of a Frobenius-twisted power

Let `ℓ` be a prime with `ℓ² ∣ N` and `f ∈ S_k(Γ₁(N), χ)` a cusp form whose nebentypus `χ` is
pulled back from a character `χ₀` modulo `N / ℓ`. Suppose the `q`-expansion of `f` has
coefficients in a ring `O` mapping to `ℂ`, and let `τ` be an automorphism of `ℂ` that preserves
`O` and inverts the Frobenius modulo `ℓ`: `red (τ x) ^ ℓ = red x` for a reduction
`red : O → R` to a ring of characteristic `ℓ`. In Ribet's argument `O` is the ring of integers
of a Galois coefficient field, `red` the reduction modulo a prime `λ` above `ℓ`, and `τ = σ⁻¹`
for `σ` in the decomposition group at `λ` inducing the residue Frobenius.

Then `g = U_ℓ ((τ f) ^ ℓ)` is a cusp form of weight `ℓ k` and level `Γ₁(N / ℓ)`, with
nebentypus `(τ ∘ χ₀) ^ ℓ`, whose `q`-expansion again has coefficients in `O` and reduces to
that of `f`. The level drops because `U_ℓ` lowers the level of a form whose nebentypus is defined
modulo `N / ℓ` when `ℓ² ∣ N` (`HeckeRing.GL2.heckeUCuspNat_eq_restrict_descendCuspForm`). The
congruence holds because in characteristic `ℓ` the `ℓ n`-th coefficient of `F ^ ℓ` is
`F_n ^ ℓ` (`PowerSeries.coeff_pow_char_mul`), and `U_ℓ` extracts the `ℓ n`-th coefficients:
`a_n(g) ≡ τ(a_n(f)) ^ ℓ ≡ a_n(f)`. Raising coefficients to the `ℓ`-th power alone would apply
the Frobenius to the residual eigenvalues; the twist by `τ` undoes it.

Iterating from level `N ℓ ^ (r + 1)` with nebentypus defined modulo `N` gives a cusp form of
level `Γ₁(N ℓ)`, still with nebentypus defined modulo `N`, of weight `ℓ ^ r k` and with the same
reduced `q`-expansion. This is the depth reduction step in Ribet's removal of the
coefficient prime from the level, before the final trace from `Γ₁(N) ∩ Γ₀(ℓ)` to `Γ₁(N)`
(`TauCeti.exists_restrict_eq_add_smul_heckeUCuspNat_atkinLehnerOperatorGamma1Cusp`).

## Main results

* `TauCeti.exists_mem_cuspFormCharSpace_coe_eq_pow`: the `n`-th power of a cusp form of
  nebentypus `χ` is a cusp form of weight `n k` and nebentypus `χ ^ n`, for `n ≠ 0`.
* `TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_sq_dvd`: one step of
  depth reduction, from level `N` to level `N / ℓ`.
* `TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_pow_succ`: the
  iteration, from level `N ℓ ^ (r + 1)` to level `N ℓ`.

## References

* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, in *Motives*, Proc. Sympos.
  Pure Math. 55, Part 2 (1994), proof of Theorem 2.1, Step 3.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 PowerSeries

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Powers of cusp forms with nebentypus -/

/-- **Powers of cusp forms with nebentypus.** For `n ≠ 0`, the `n`-th power of a cusp form
`f ∈ S_k(Γ₁(N), χ)` is a cusp form in `S_{n k}(Γ₁(N), χ ^ n)`. -/
theorem exists_mem_cuspFormCharSpace_coe_eq_pow {χ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) {n : ℕ}
    (hn : n ≠ 0) :
    ∃ g ∈ cuspFormCharSpace (n * k) (χ ^ n), ⇑g = ⇑f ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let g : CuspForm ((Gamma1 N).map (mapGL ℝ)) ((m + 1 : ℕ) * k) :=
    CuspForm.mcast (by push_cast; ring)
      (f.mulModularForm ((CuspForm.toModularFormₗ f).pow m))
  have hg : ⇑g = ⇑f ^ (m + 1) := by
    -- `CuspForm.mcast` has no coercion lemma; it keeps the underlying function by definition
    change ⇑(f.mulModularForm _) = _
    rw [CuspForm.coe_mulModularForm, ModularForm.coe_pow, pow_succ',
      show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f)]
  refine ⟨g, ?_, hg⟩
  rw [mem_cuspFormCharSpace_iff_nebentypus] at hf ⊢
  intro γ
  rw [hg, ModularForm.pow_slash, hf γ, smul_pow]
  simp

/-! ### Depth reduction -/

variable {O R : Type*} [CommRing O] [CommRing R]

/-- **One step of depth reduction** (Ribet, proof of Theorem 2.1, Step 3). Let `ℓ` be a prime
with `ℓ² ∣ N` and `f ∈ S_k(Γ₁(N), χ₀ ∘ π)` with `χ₀` a character modulo `N / ℓ`, whose
`q`-expansion is the image of `F` under `ι : O → ℂ`. Let `τ` be an automorphism of `ℂ`
restricting to `τO` on `O`, with `red (τ x) ^ ℓ = red x` for a reduction `red : O → R` to a ring
of characteristic `ℓ`. Then some cusp form `g ∈ S_{ℓ k}(Γ₁(N / ℓ), (τ ∘ χ₀) ^ ℓ)` has
`q`-expansion the image of some `G` under `ι` with the same reduction as `F`. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_sq_dvd {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hsq : ℓ ^ 2 ∣ N) {χ₀ : (ZMod (N / ℓ))ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k
      (χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd ((dvd_pow_self ℓ two_ne_zero).trans hsq)))))
    (ι : O →+* ℂ) {F : O⟦X⟧} (hF : qExpansion 1 f = F.map ι) (τ : ℂ ≃+* ℂ) (τO : O →+* O)
    (hτO : ∀ x, ι (τO x) = τ (ι x)) (red : O →+* R) [CharP R ℓ]
    (hred : ∀ x, red (τO x) ^ ℓ = red x) :
    ∃ g ∈ cuspFormCharSpace (ℓ * k) (((Units.map τ.toMonoidHom).comp χ₀) ^ ℓ),
      ∃ G : O⟦X⟧, qExpansion 1 g = G.map ι ∧ G.map red = F.map red := by
  have hℓN : ℓ ∣ N := (dvd_pow_self ℓ two_ne_zero).trans hsq
  have := Fact.mk hℓ
  have h1 := one_mem_strictPeriods_Gamma1_map N
  -- the conjugate `f₁ = τ f`, whose `q`-expansion is the image of `F.map τO`
  obtain ⟨f₁, hf₁, hq₁⟩ := exists_mem_cuspFormCharSpace_qExpansion_eq_map hf τ
  have hq₁' : qExpansion 1 f₁ = (F.map τO).map ι := by
    ext n
    simp [hq₁, hF, hτO]
  -- its `ℓ`-th power `f₂`, whose nebentypus is again defined modulo `N / ℓ`
  obtain ⟨f₂, hf₂, hc₂⟩ := exists_mem_cuspFormCharSpace_coe_eq_pow hf₁ hℓ.ne_zero
  have hq₂ : qExpansion 1 f₂ = ((F.map τO) ^ ℓ).map ι := by
    have := ModularForm.qExpansion_pow one_pos h1 (CuspForm.toModularFormₗ f₁) ℓ
    rw [ModularForm.coe_pow,
      show ⇑(CuspForm.toModularFormₗ f₁) = ⇑f₁ from funext (CuspForm.toModularFormₗ_apply f₁)]
      at this
    rw [hc₂, this, hq₁', map_pow]
  rw [show ((Units.map τ.toMonoidHom).comp
      (χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hℓN)))) ^ ℓ =
      (((Units.map τ.toMonoidHom).comp χ₀) ^ ℓ).comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hℓN))
    from MonoidHom.ext fun _ ↦ by simp] at hf₂
  -- `g = U_ℓ f₂` has level `N / ℓ`, and `a_n(g) = a_{ℓ n}(f₂)`
  refine ⟨descendCuspForm (ℓ * k) hℓ hℓN rfl hf₂,
    descendCuspForm_mem_cuspFormCharSpace _ hℓ hℓN rfl hf₂,
    PowerSeries.mk fun n ↦ coeff (ℓ * n) ((F.map τO) ^ ℓ), ?_, ?_⟩
  · ext n
    have hU := congrArg (fun F : CuspForm ((Gamma1 N).map (mapGL ℝ)) (ℓ * k) ↦
      (qExpansion 1 F).coeff n) (heckeUCuspNat_eq_restrict_descendCuspForm (ℓ * k) hℓ hsq rfl hf₂)
    simp only [CuspForm.coe_restrict, qExpansion_coeff_heckeUCuspNat] at hU
    rw [← hU, hq₂, coeff_map, coeff_map, coeff_mk]
  · -- modulo `ℓ`, `a_{ℓ n}((F.map τO) ^ ℓ) = τO(F_n) ^ ℓ` reduces to `F_n`
    ext n
    rw [coeff_map, coeff_map, coeff_mk, ← coeff_map, map_pow, coeff_pow_char_mul, coeff_map,
      coeff_map, hred]

/-- The iteration of `exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_sq_dvd`, with
the level `M = N ℓ ^ (r + 1)` and the output weight `k' = ℓ ^ r k` as variables, so that the
induction on `r` can rewrite them. -/
private theorem exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_eq_mul_pow {ℓ : ℕ}
    (hℓ : ℓ.Prime) (ι : O →+* ℂ) (τ : ℂ ≃+* ℂ) (τO : O →+* O) (hτO : ∀ x, ι (τO x) = τ (ι x))
    (red : O →+* R) [CharP R ℓ] (hred : ∀ x, red (τO x) ^ ℓ = red x) (r : ℕ) :
    ∀ {M : ℕ} (hNM : N ∣ M), M = N * ℓ ^ (r + 1) → ∀ {k k' : ℤ}, k' = ℓ ^ r * k →
      ∀ {χ₀ : (ZMod N)ˣ →* ℂˣ} {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k},
        f ∈ cuspFormCharSpace k (χ₀.comp (ZMod.unitsMap hNM)) → ∀ {F : O⟦X⟧},
        qExpansion 1 f = F.map ι →
        ∃ χ₁ : (ZMod N)ˣ →* ℂˣ, ∃ g ∈ cuspFormCharSpace (N := N * ℓ) k'
          (χ₁.comp (ZMod.unitsMap (dvd_mul_right N ℓ))),
          ∃ G : O⟦X⟧, qExpansion 1 g = G.map ι ∧ G.map red = F.map red := by
  induction r with
  | zero =>
    intro M hNM hM k k' hk χ₀ f hf F hF
    obtain rfl : M = N * ℓ := by rw [hM, zero_add, pow_one]
    obtain rfl : k' = k := by rw [hk, pow_zero, one_mul]
    exact ⟨χ₀, f, hf, F, hF, rfl⟩
  | succ r ih =>
    intro M hNM hM k k' hk χ₀ f hf F hF
    have : NeZero M := ⟨hM ▸ mul_ne_zero (NeZero.ne N) (pow_ne_zero _ hℓ.ne_zero)⟩
    have hsq : ℓ ^ 2 ∣ M := hM ▸ (pow_dvd_pow ℓ (by omega)).mul_left N
    have hM' : M / ℓ = N * ℓ ^ (r + 1) := by
      rw [hM, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hℓ.pos]
    have hNM' : N ∣ M / ℓ := hM' ▸ dvd_mul_right N _
    have : NeZero (M / ℓ) := ⟨hM' ▸ mul_ne_zero (NeZero.ne N) (pow_ne_zero _ hℓ.ne_zero)⟩
    -- one step down to level `M / ℓ`, where the nebentypus is still defined modulo `N`
    rw [← ZMod.unitsMap_comp hNM' (Nat.div_dvd_of_dvd ((dvd_pow_self ℓ two_ne_zero).trans hsq)),
      ← MonoidHom.comp_assoc] at hf
    obtain ⟨g, hg, G, hG, hGF⟩ :=
      exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_sq_dvd hℓ hsq hf ι hF τ τO hτO
        red hred
    rw [show ((Units.map τ.toMonoidHom).comp (χ₀.comp (ZMod.unitsMap hNM'))) ^ ℓ =
      (((Units.map τ.toMonoidHom).comp χ₀) ^ ℓ).comp (ZMod.unitsMap hNM')
      from MonoidHom.ext fun _ ↦ by simp] at hg
    obtain ⟨χ₁, g', hg', G', hG', hG'G⟩ := ih hNM' hM' (k := ℓ * k) (k' := k')
      (by rw [hk, pow_succ, mul_assoc]) hg hG
    exact ⟨χ₁, g', hg', G', hG', hG'G.trans hGF⟩

/-- **Depth reduction to depth one** (Ribet, proof of Theorem 2.1, Step 3). Let `ℓ` be a prime
and `f ∈ S_k(Γ₁(N ℓ ^ (r + 1)), χ₀ ∘ π)` with `χ₀` a character modulo `N`, so that `f` is a cusp
form on `Γ₁(N) ∩ Γ₀(ℓ ^ (r + 1))`, whose `q`-expansion is the image of `F` under `ι : O → ℂ`. Let
`τ` be an automorphism of `ℂ` restricting to `τO` on `O`, with `red (τ x) ^ ℓ = red x` for a
reduction `red : O → R` to a ring of characteristic `ℓ`. Then some cusp form of weight `ℓ ^ r k`
on `Γ₁(N) ∩ Γ₀(ℓ)`, that is in `S_{ℓ ^ r k}(Γ₁(N ℓ), χ₁ ∘ π)` for a character `χ₁` modulo `N`,
has `q`-expansion the image of some `G` under `ι` with the same reduction as `F`. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_pow_succ {ℓ : ℕ}
    (hℓ : ℓ.Prime) (r : ℕ) {χ₀ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 (N * ℓ ^ (r + 1))).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k (χ₀.comp (ZMod.unitsMap (dvd_mul_right N _))))
    (ι : O →+* ℂ) {F : O⟦X⟧} (hF : qExpansion 1 f = F.map ι) (τ : ℂ ≃+* ℂ) (τO : O →+* O)
    (hτO : ∀ x, ι (τO x) = τ (ι x)) (red : O →+* R) [CharP R ℓ]
    (hred : ∀ x, red (τO x) ^ ℓ = red x) :
    ∃ χ₁ : (ZMod N)ˣ →* ℂˣ, ∃ g ∈ cuspFormCharSpace (N := N * ℓ) ((ℓ : ℤ) ^ r * k)
      (χ₁.comp (ZMod.unitsMap (dvd_mul_right N ℓ))),
      ∃ G : O⟦X⟧, qExpansion 1 g = G.map ι ∧ G.map red = F.map red :=
  exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_eq_mul_pow hℓ ι τ τO hτO red hred
    r _ rfl rfl hf hF

end TauCeti
