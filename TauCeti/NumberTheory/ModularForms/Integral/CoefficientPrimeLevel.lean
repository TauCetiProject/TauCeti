/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Integral.DepthReduction
public import TauCeti.NumberTheory.ModularForms.Integral.TeichmullerRemoval
public import TauCeti.NumberTheory.ModularForms.Integral.Trace.Congruence

/-!
# Removing the coefficient prime from the level modulo `ℓ`

Let `ℓ` be a prime not dividing `N`, and `f` a cusp form on `Γ₁(N ℓ ^ (r + 1))` whose nebentypus
is `χ₀ ωⁱ`, for a character `χ₀` modulo `N` and a power of a character `ω` modulo `ℓ` with
algebraic-integer values lifting reduction modulo `ℓ`, such as a Teichmüller character. Suppose
the `q`-expansion of `f` has algebraic-integer coefficients, and fix a reduction `red` of the
algebraic integers to a ring of characteristic `ℓ` and an automorphism `τ` of `ℂ` inverting the
Frobenius modulo `ℓ` on them. Then some cusp form of **level `Γ₁(N)`** has algebraic-integer
coefficients reducing to those of `f`. Its weight is congruent to `k + i` modulo `ℓ - 1`, and at
least `k` when `k ≥ 0`, and its nebentypus is `Φ^[r] χ₀`, where `Φ ψ = (τ ∘ ψ) ^ ℓ`.

This is the `q`-expansion part of Ribet's removal of the coefficient prime from the level,
composed of three steps on cusp forms with algebraic-integer `q`-expansions:

1. multiplication by an Eisenstein series congruent to `1` removes `ωⁱ` from the nebentypus
   (`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_mul_pow`), after
   replacing `i` by `i + 3 (ℓ - 1)` to reach weight at least `3`;
2. `U_ℓ` of a Frobenius-twisted `ℓ`-th power lowers the level from `N ℓ ^ (r + 1)` to `N ℓ`
   (`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_pow_succ`);
3. a trace from `Γ₁(N) ∩ Γ₀(ℓ)` lowers it to `N`
   (`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_isExactDivisor`).

The congruence is between `q`-expansions; the form obtained need not be an eigenform.

## Main results

* `TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_mul_pow_of_coprime`: a
  cusp form of level `N ℓ ^ (r + 1)` and nebentypus `χ₀ ωⁱ` with algebraic-integer coefficients
  is congruent modulo `ℓ` to a cusp form of level `N`.

## References

* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, in *Motives*, Proc. Sympos.
  Pure Math. 55, Part 2 (1994), proof of Theorem 2.1, Steps 2–4 (author pp. 5–6).
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup PowerSeries

open scoped TauCeti.ExactDivisor

namespace TauCeti

variable {N ℓ : ℕ} {R : Type*} [CommRing R]

/-- A character `ω` modulo a prime `ℓ` lifting reduction modulo `ℓ` along `red` has order
`ℓ - 1`, so `ω ^ i = 1` forces `ℓ - 1 ∣ i`. -/
private theorem sub_one_dvd_of_pow_eq_one_of_forall_map_eq_val [Fact ℓ.Prime] {S : Type*}
    [CommSemiring S] {ω : DirichletCharacter S ℓ} (red : S →+* R) [CharP R ℓ]
    (hω : ∀ a : ZMod ℓ, red (ω a) = a.val) {i : ℕ} (h : ω ^ i = 1) : ℓ - 1 ∣ i := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : ℓ.Prime).ne_one
  -- a generator `u` of `(ZMod ℓ)ˣ` has `u ^ i = 1`, since its image in `R` is `red (ω u) ^ i`
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hui : u ^ i = 1 := Units.ext <| (ZMod.castHom (dvd_refl ℓ) R).injective <| by
    simp [ZMod.cast_eq_val, ← hω, ← MulChar.pow_apply_coe, h]
  rw [← ZMod.card_units ℓ, ← Nat.card_eq_fintype_card,
    ← orderOf_eq_card_of_forall_mem_zpowers hu]
  exact orderOf_dvd_of_pow_eq_one hui

/-- Removal of the factor `ωⁱ` of the nebentypus for any exponent `i`, in a weight `k' ≥ k`
congruent to `k + i` modulo `ℓ - 1`. -/
private theorem exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_mul_pow_aux
    {M : ℕ} (hℓ : ℓ.Prime) (hℓM : ℓ ∣ M) {χ : (ZMod M)ˣ →* ℂˣ}
    {ω : DirichletCharacter (integralClosure ℤ ℂ) ℓ} (i : ℕ) {k : ℤ}
    {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k (χ *
      ((ω ^ i).ringHomComp (algebraMap _ ℂ)).toUnitHom.comp (ZMod.unitsMap hℓM)))
    {F : (integralClosure ℤ ℂ)⟦X⟧} (hF : qExpansion 1 f = F.map (algebraMap _ ℂ))
    (red : integralClosure ℤ ℂ →+* R) [CharP R ℓ]
    (hω : ∀ a : ZMod ℓ, red (ω a) = a.val) :
    ∃ k' : ℤ, k' ≡ k + i [ZMOD ℓ - 1] ∧ k ≤ k' ∧ ∃ g ∈ cuspFormCharSpace k' χ,
      ∃ G : (integralClosure ℤ ℂ)⟦X⟧,
      qExpansion 1 g = G.map (algebraMap _ ℂ) ∧ G.map red = F.map red := by
  have := Fact.mk hℓ
  by_cases hωi : ω ^ i = 1
  · have hdvd : ℓ - 1 ∣ i := sub_one_dvd_of_pow_eq_one_of_forall_map_eq_val red hω hωi
    simp only [hωi, MulChar.ringHomComp_one, MulChar.toUnitHom_one, MonoidHom.one_comp] at hf
    refine ⟨k, Int.modEq_iff_dvd.mpr ?_, le_rfl, f, (mul_one χ) ▸ hf, F, hF, rfl⟩
    rw [add_sub_cancel_left, ← Nat.cast_one, ← Nat.cast_sub hℓ.one_le]
    exact Int.natCast_dvd_natCast.mpr hdvd
  -- replace `i` by `i + 3 (ℓ - 1) ≥ 3`, which gives the same power of `ω`
  have hpow : ω ^ (i + 3 * Fintype.card (ZMod ℓ)ˣ) = ω ^ i := by
    rw [pow_add, pow_mul', MulChar.pow_card_eq_one, one_pow, mul_one]
  have h3 : 3 ≤ i + 3 * Fintype.card (ZMod ℓ)ˣ := by
    have := Fintype.card_pos (α := (ZMod ℓ)ˣ)
    omega
  rw [← hpow] at hf hωi
  obtain ⟨g, hg, G, hG, hGF⟩ :=
    exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_mul_pow hℓ hℓM h3 hωi hf hF
      red hω
  refine ⟨_, (Int.modEq_iff_dvd.mpr ⟨3, ?_⟩).symm, by omega, g, hg, G, hG, hGF⟩
  rw [ZMod.card_units]
  push_cast [hℓ.one_le]
  ring

/-- The trace step from level `M` with `M / ℓ = N`, with the level `N` of the output as a
variable. -/
private theorem exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_div_eq
    {M : ℕ} (hℓ : ℓ.Prime) (hℓM : ℓ ∥ M) (hMN : M / ℓ = N) (hNM : N ∣ M)
    {χ : (ZMod N)ˣ →* ℂˣ} {k : ℤ} {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k (χ.comp (ZMod.unitsMap hNM)))
    {F : (integralClosure ℤ ℂ)⟦X⟧} (hF : qExpansion 1 f = F.map (algebraMap _ ℂ))
    (red : integralClosure ℤ ℂ →+* R) [CharP R ℓ] :
    ∃ j : ℕ, ∃ g ∈ cuspFormCharSpace (N := N) (k + j * (4 * (ℓ - 1) : ℕ)) χ,
      ∃ G : (integralClosure ℤ ℂ)⟦X⟧,
      qExpansion 1 g = G.map (algebraMap _ ℂ) ∧ G.map red = F.map red := by
  -- `ℓ ∥ 0` would force `ℓ = 1`
  have : NeZero M := ⟨by
    rintro rfl
    exact hℓ.ne_one (by simpa using hℓM.coprime)⟩
  subst hMN
  exact exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_isExactDivisor hℓ hℓM hf hF
    red

/-- **Removing the coefficient prime from the level modulo `ℓ`** (Ribet, proof of Theorem 2.1,
Steps 2–4). Let `ℓ` be a prime not dividing `N` and `f ∈ S_k(Γ₁(N ℓ ^ (r + 1)), χ₀ ωⁱ)`, with `χ₀`
a character modulo `N` and `ω` a character modulo `ℓ` with algebraic-integer values lifting
reduction modulo `ℓ` along a reduction `red` of the algebraic integers to a ring of
characteristic `ℓ`. Suppose the `q`-expansion of `f` is the image of an algebraic-integer series
`F`, and let `τ` be an automorphism of `ℂ` restricting to `τO` on the algebraic integers, with
`red (τ x) ^ ℓ = red x`. Then for some weight `k' ≡ k + i` modulo `ℓ - 1`, with `k ≤ k'` when
`0 ≤ k`, some cusp form `g ∈ S_{k'}(Γ₁(N), χ₁)` has `q`-expansion the image of an
algebraic-integer series with the same reduction as `F`. Its nebentypus is `χ₁ = Φ^[r] χ₀`,
where `Φ ψ = (τ ∘ ψ) ^ ℓ`. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_mul_pow_of_coprime
    (hℓ : ℓ.Prime) (hℓN : ℓ.Coprime N) (r : ℕ) {χ₀ : (ZMod N)ˣ →* ℂˣ}
    {ω : DirichletCharacter (integralClosure ℤ ℂ) ℓ} (i : ℕ) {k : ℤ}
    {f : CuspForm ((Gamma1 (N * ℓ ^ (r + 1))).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k (χ₀.comp (ZMod.unitsMap (dvd_mul_right N _)) *
      ((ω ^ i).ringHomComp (algebraMap _ ℂ)).toUnitHom.comp
        (ZMod.unitsMap (dvd_mul_of_dvd_right (dvd_pow_self ℓ r.succ_ne_zero) N))))
    {F : (integralClosure ℤ ℂ)⟦X⟧} (hF : qExpansion 1 f = F.map (algebraMap _ ℂ))
    (red : integralClosure ℤ ℂ →+* R) [CharP R ℓ]
    (hω : ∀ a : ZMod ℓ, red (ω a) = a.val) (τ : ℂ ≃+* ℂ)
    (τO : integralClosure ℤ ℂ →+* integralClosure ℤ ℂ)
    (hτO : ∀ x, algebraMap _ ℂ (τO x) = τ (algebraMap _ ℂ x))
    (hred : ∀ x, red (τO x) ^ ℓ = red x) :
    ∃ k' : ℤ, k' ≡ k + i [ZMOD ℓ - 1] ∧ (0 ≤ k → k ≤ k') ∧
      ∃ g ∈ cuspFormCharSpace (N := N) k'
        ((fun ψ : (ZMod N)ˣ →* ℂˣ ↦ ((Units.map τ.toMonoidHom).comp ψ) ^ ℓ)^[r] χ₀),
      ∃ G : (integralClosure ℤ ℂ)⟦X⟧,
      qExpansion 1 g = G.map (algebraMap _ ℂ) ∧ G.map red = F.map red := by
  -- `ℓ` is prime to `N`, so `N ≠ 0`
  have : NeZero N := ⟨by rintro rfl; exact hℓ.ne_one (Nat.coprime_zero_right ℓ |>.mp hℓN)⟩
  -- Step 2: remove `ωⁱ` from the nebentypus
  obtain ⟨k₁, hk₁, hkk₁, f₁, hf₁, F₁, hF₁, hF₁F⟩ :=
    exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_mul_pow_aux hℓ _ i hf hF red hω
  -- Step 3: lower the level to `N ℓ`
  obtain ⟨f₂, hf₂, F₂, hF₂, hF₂F₁⟩ :=
    exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_pow_succ hℓ r hf₁
      (algebraMap _ ℂ) hF₁ τ τO hτO red hred
  -- Step 4: the trace from `Γ₁(N) ∩ Γ₀(ℓ)` down to `Γ₁(N)`
  obtain ⟨j, f₃, hf₃, F₃, hF₃, hF₃F₂⟩ :=
    exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_div_eq hℓ
      ⟨dvd_mul_left ℓ N, by rwa [Nat.mul_div_cancel _ hℓ.pos]⟩ (Nat.mul_div_cancel _ hℓ.pos)
      (dvd_mul_right N ℓ) hf₂ hF₂ red
  refine ⟨_, ?_, fun hk ↦ ?_, f₃, hf₃, F₃, hF₃, hF₃F₂.trans (hF₂F₁.trans hF₁F)⟩
  · -- the trace adds a multiple of `ℓ - 1`, and `ℓ ≡ 1` modulo `ℓ - 1`
    have hℓ1 : (ℓ : ℤ) ≡ 1 [ZMOD ℓ - 1] := (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
    calc (ℓ : ℤ) ^ r * k₁ + j * (4 * (ℓ - 1) : ℕ) ≡ 1 ^ r * k₁ + 0 [ZMOD ℓ - 1] :=
          ((hℓ1.pow r).mul_right k₁).add <| Int.modEq_zero_iff_dvd.mpr
            ⟨4 * j, by push_cast [hℓ.one_le]; ring⟩
      _ = k₁ := by ring
      _ ≡ k + i [ZMOD ℓ - 1] := hk₁
  · -- each step can only raise a nonnegative weight
    have h1 : (1 : ℤ) ≤ ℓ ^ r := one_le_pow₀ (by exact_mod_cast hℓ.one_le)
    nlinarith [show (0 : ℤ) ≤ j * ((4 * (ℓ - 1) : ℕ) : ℤ) by positivity]

end TauCeti
