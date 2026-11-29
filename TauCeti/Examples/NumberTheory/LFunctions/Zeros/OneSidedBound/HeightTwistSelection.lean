/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ResidueClass
import TauCeti.NumberTheory.LSeries.Quadratic.LegendreTwistSelection

/-!
# Examples for choosing the auxiliary prime at the height of a zero

These examples exercise `TauCeti.OneSidedBound.LFunction_ne_zero_of_primeRemainder_le_of_density`.

* **Choice of prime:** the selected prime of a reduced class exceeds `2` and is prime to the
  modulus.
* **Height zero:** at a real point the box has height `H = 0`.
* **Height bound:** a point with `|Im ρ| ≤ H` is covered, including on the edge of the box.
* **Principal pole:** the trivial character is covered away from `s = 1`, and every nontrivial
  character is covered at `s = 1`.
* **Parameter moduli:** at `q = 18480 N` with the class `q / 2 - 1` and `β > 1/2`, and through
  `forall_zeroFreeRightOf_LFunction_iff_forall_parameters`, the hypotheses at every parameter
  modulus give that no Dirichlet L-function has a zero right of `1/2`.
-/

public section

open Asymptotics DirichletCharacter Filter

namespace TauCeti.OneSidedBound.HeightTwistSelectionExamples

-- The selected prime of a reduced class exceeds `2` and is prime to the modulus.
example {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {β H B : ℝ} (hB : B < 1)
    (hcount : (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes a β H | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ B)) :
    ∃ d, d.Prime ∧ 2 < d ∧ q.Coprime d ∧ (d : ZMod q) = a := by
  obtain ⟨d, hd₂, hd, hda, -⟩ :=
    exists_prime_entireLFunction_legendreTwist_ne_zero_of_density ha hB hcount 2
  exact ⟨d, hd, hd₂, ((ZMod.isUnit_iff_coprime d q).mp (hda ▸ ha)).symm, hda⟩

-- At a real point the box has height `0`.
example {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (χ : DirichletCharacter ℂ q)
    {β B σ : ℝ} (hβ : 0 ≤ β) (hσ : β < σ) (hreg : σ ≠ 1 ∨ χ ≠ 1) (hB : B < 1)
    (hcount : (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes a β 0 | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ B))
    (hR : ∀ {d : ℕ} [Fact d.Prime], (d : ZMod q) = a → Odd d →
      ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ y ^ (β - 1)) :
    χ.LFunction σ ≠ 0 :=
  LFunction_ne_zero_of_primeRemainder_le_of_density (H := 0) ha χ hβ (by simpa using hσ) (by simp)
    (hreg.imp_left fun h ↦ by exact_mod_cast h) ⟨B, hB, hcount⟩ hR

-- A point `σ - t i` with `0 ≤ t ≤ H` lies in the box, including its boundary at `t = H`.
example {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (χ : DirichletCharacter ℂ q)
    {β B σ t H : ℝ} (hβ : 0 ≤ β) (hσ : β < σ) (ht : 0 ≤ t) (htH : t ≤ H)
    (hreg : (⟨σ, -t⟩ : ℂ) ≠ 1 ∨ χ ≠ 1) (hB : B < 1)
    (hcount : (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes a β H | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ B))
    (hR : ∀ {d : ℕ} [Fact d.Prime], (d : ZMod q) = a → Odd d →
      ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ y ^ (β - 1)) :
    χ.LFunction ⟨σ, -t⟩ ≠ 0 :=
  LFunction_ne_zero_of_primeRemainder_le_of_density ha χ hβ hσ
    (by simpa [abs_of_nonneg ht] using htH) hreg ⟨B, hB, hcount⟩ hR

-- The trivial character is covered away from its pole at `s = 1`.
example {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {β B : ℝ} {ρ : ℂ} (hβ : 0 ≤ β)
    (hρ : β < ρ.re) (hρ₁ : ρ ≠ 1) (hB : B < 1)
    (hcount : (fun x : ℝ ↦
      ({d ∈ quadraticTwistBadPrimes a β |ρ.im| | (d : ℝ) ≤ x}.ncard : ℝ)) =O[atTop] (· ^ B))
    (hR : ∀ {d : ℕ} [Fact d.Prime], (d : ZMod q) = a → Odd d →
      ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ y ^ (β - 1)) :
    (1 : DirichletCharacter ℂ q).LFunction ρ ≠ 0 :=
  LFunction_ne_zero_of_primeRemainder_le_of_density ha 1 hβ hρ le_rfl (.inl hρ₁) ⟨B, hB, hcount⟩ hR

-- Every nontrivial character is covered at `s = 1`.
example {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {β B : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) (hB : B < 1)
    (hcount : (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes a β 0 | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ B))
    (hR : ∀ {d : ℕ} [Fact d.Prime], (d : ZMod q) = a → Odd d →
      ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ y ^ (β - 1)) :
    χ.LFunction 1 ≠ 0 :=
  LFunction_ne_zero_of_primeRemainder_le_of_density (H := 0) ha χ hβ (by simpa using hβ₁) (by simp)
    (.inr hχ) ⟨B, hB, hcount⟩ hR

-- At the modulus `q = 18480 N` the class `q / 2 - 1` is reduced, and `β > 1/2` is admissible.
example (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ (18480 * N)) {β B : ℝ} {ρ : ℂ}
    (hβ : 1 / 2 < β) (hρ : β < ρ.re) (hreg : ρ ≠ 1 ∨ χ ≠ 1) (hB : B < 1)
    (hcount : (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes
      ((18480 * N / 2 - 1 : ℕ) : ZMod (18480 * N)) β |ρ.im| | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ B))
    (hR : ∀ {d : ℕ} [Fact d.Prime], (d : ZMod (18480 * N)) = (18480 * N / 2 - 1 : ℕ) → Odd d →
      ∀ᶠ y : ℝ in atTop, primeRemainder d (18480 * N) y ≤ y ^ (β - 1)) :
    χ.LFunction ρ ≠ 0 :=
  LFunction_ne_zero_of_primeRemainder_le_of_density ((ZMod.isUnit_iff_coprime _ _).mpr
      (coprime_div_two_sub_one_of_dvd (NeZero.ne _) (dvd_mul_right _ _)))
    χ (by linarith) hρ le_rfl hreg ⟨B, hB, hcount⟩ hR

-- Hypotheses at every parameter modulus and every `β > 1/2` exclude all zeros right of `1/2`.
example
    (hcount : ∀ (q₀ : ℕ) [NeZero q₀], 18480 ∣ q₀ → ∀ β : ℝ, 1 / 2 < β → ∀ H : ℝ, ∃ B : ℝ, B < 1 ∧
      (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes ((q₀ / 2 - 1 : ℕ) : ZMod q₀) β H |
        (d : ℝ) ≤ x}.ncard : ℝ)) =O[atTop] (· ^ B))
    (hR : ∀ (q₀ : ℕ) [NeZero q₀], 18480 ∣ q₀ → ∀ β : ℝ, 1 / 2 < β → ∀ {d : ℕ} [Fact d.Prime],
      (d : ZMod q₀) = (q₀ / 2 - 1 : ℕ) → Odd d →
        ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ y ≤ y ^ (β - 1)) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), ZeroFreeRightOf (1 / 2) χ.LFunction := by
  refine forall_zeroFreeRightOf_LFunction_iff_forall_parameters.mpr fun P β hβ χ s hs hs₁ ↦ ?_
  exact LFunction_ne_zero_of_primeRemainder_le_of_density ((ZMod.isUnit_iff_coprime _ _).mpr
      (coprime_div_two_sub_one_of_dvd P.q₀_ne_zero P.dvd_q₀))
    χ (by linarith) hs le_rfl (.inl hs₁) (hcount P.q₀ P.dvd_q₀ β hβ |s.im|) (hR P.q₀ P.dvd_q₀ β hβ)

end TauCeti.OneSidedBound.HeightTwistSelectionExamples
