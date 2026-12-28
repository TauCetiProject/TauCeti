/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CongruenceClasses.Ihara
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CongruenceClasses.Principal

/-!
# Checks for congruence classes: `H¹_cong(Γ(3), 𝔽₅) = 0`

Multiplication by `6 · 3 = 18` is injective on `𝔽₅`, so every congruence class of `Γ(3)` with
values in `𝔽₅` is zero, both as a character and as a class in `H¹(Γ(3), 𝔽₅)` for the trivial
action. Ordinary `H¹(Γ(3), 𝔽₅)` is not zero, since `Γ(3)` is free of rank three; so at level `3`
with `𝔽₅` coefficients a kernel consisting of congruence classes is zero. In particular the
difference of the two degeneracy pullbacks from `Γ(3)` to `Γ(3) ∩ Γ₀(2)` is injective on characters
with values in `𝔽₅`.

The last statement is Ihara's lemma at principal level in terms of matrices: the second degeneracy
map is any homomorphism `c` given on rational matrices by conjugation by `diag(p, 1)`.
-/

public section

open CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti.Examples.CongruenceClasses

/-- Multiplication by `6 · 3 = 18` is injective on `𝔽₅`. -/
theorem isSMulRegular_zmod_five : IsSMulRegular (ZMod 5) (6 * 3) := by
  unfold IsSMulRegular Function.Injective
  decide

/-- The congruence classes of `Γ(3)` with values in `𝔽₅` are zero. -/
theorem congruenceClasses_Gamma_three_zmod_five :
    congruenceClasses (Gamma 3) (ZMod 5) (ZMod 5) = ⊥ :=
  congruenceClasses_Gamma_eq_bot isSMulRegular_zmod_five

/-- `H¹_cong(Γ(3), 𝔽₅) = 0` for the trivial action of `Γ(3)` on `𝔽₅`. -/
theorem congruenceClassesH1_Gamma_three_zmod_five :
    congruenceClassesH1 (Gamma 3) (Rep.trivial (ZMod 5) (Gamma 3) (ZMod 5)) = ⊥ :=
  congruenceClassesH1_Gamma_eq_bot _ isSMulRegular_zmod_five

/-- For `N = 3` and `p = 2`, the difference of the two degeneracy pullbacks is injective on
characters with values in `𝔽₅`. -/
theorem gammaAwayDegeneracyDiff_three_two_zmod_five_injective :
    Function.Injective (gammaAwayDegeneracyDiff (ZMod 5) (ZMod 5) (by decide : Nat.Coprime 2 3)) :=
  gammaAwayDegeneracyDiff_injective _ isSMulRegular_zmod_five

/-- **Ihara's lemma at principal level, in terms of matrices.** Let `p` be a prime not dividing `N`,
and let `c : Γ(N) ∩ Γ₀(p) → Γ(N)` be conjugation by `diag(p, 1)`. If `ψ` and `φ` are characters of
`Γ(N)` with values in `ℤ/q` such that `ψ(g) = φ(c(g))` for every `g ∈ Γ(N) ∩ Γ₀(p)`, then each of
them vanishes on `Γ(M)` for some positive multiple `M` of `N`. -/
theorem exists_forall_eq_zero_of_forall_eq_conj (N p q : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (c : ↥(Gamma N ⊓ Gamma0 p) →* Gamma N)
    (hc : ∀ g, (c g).val.val.map (Int.castRingHom ℚ) =
      Matrix.diagonal ![(p : ℚ), 1] * g.val.val.map (Int.castRingHom ℚ) *
        Matrix.diagonal ![(p : ℚ)⁻¹, 1])
    (ψ φ : Additive (Gamma N) →+ ZMod q)
    (h : ∀ g, ψ (Additive.ofMul ⟨g.val, g.property.1⟩) = φ (Additive.ofMul (c g))) :
    (∃ M, 0 < M ∧ N ∣ M ∧ ∀ g : Gamma N, g.val ∈ Gamma M → ψ (Additive.ofMul g) = 0) ∧
      ∃ M, 0 < M ∧ N ∣ M ∧ ∀ g : Gamma N, g.val ∈ Gamma M → φ (Additive.ofMul g) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hN : N ≠ 0 := by
    rintro rfl
    exact hpN (dvd_zero p)
  have hpN' : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).2 hpN
  have hp₀ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hd : (Matrix.diagonal ![(p : ℤ), 1]).map (Int.castRingHom ℚ) =
      Matrix.diagonal ![(p : ℚ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hd' : Matrix.diagonal ![(p : ℚ)⁻¹, 1] * Matrix.diagonal ![(p : ℚ), 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hp₀]
  have hc' (g) : gammaAwayEdgeHom hpN' true g = c g := by
    refine (gammaAwayEdgeHom_true_eq_iff hpN').2
      (Matrix.map_injective (Int.castRingHom ℚ).injective_int ?_)
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, hd]
    exact (congrArg (· * Matrix.diagonal ![(p : ℚ), 1]) (hc g)).trans
      (by rw [Matrix.mul_assoc, hd', Matrix.mul_one])
  have hfalse (g : ↥(Gamma N ⊓ Gamma0 p)) :
      gammaAwayEdgeHom hpN' false g = ⟨g.val, g.property.1⟩ :=
    Subtype.ext (coe_gammaAwayEdgeHom_false hpN' g)
  obtain ⟨h₁, h₂⟩ := ker_gammaAwayDegeneracyDiff_le_congruenceClasses (S := ℤ) (x := (ψ, φ)) hpN'
    (mem_ker_gammaAwayDegeneracyDiff_iff.2 fun g ↦ by simpa only [hc', hfalse] using h g)
  simpa only [mem_congruenceClassesOfLevel] using
    And.intro ((mem_congruenceClasses_iff_exists_dvd hN).1 h₁)
      ((mem_congruenceClasses_iff_exists_dvd hN).1 h₂)

end TauCeti.Examples.CongruenceClasses
