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

* **Choice of prime:** the selected prime of a reduced class exceeds `2`, is prime to the
  modulus, and gives nonvanishing of the Legendre twists throughout the box.
* **Height zero:** at a real point the box has height `H = 0`.
* **Height bound:** one count at height `H` covers a point with `|Im ρ| ≤ H`, including the edge
  of the box, even with coefficient `2` in the remainder bound.
* **Principal pole:** the trivial character is covered away from `s = 1`.
* **Parameter moduli:** use the class `q / 2 - 1` at `q = 1680 N` and `β > 1/2`.
  The all-level criterion combines the hypotheses at every parameter modulus to exclude zeros
  right of `1/2` for all Dirichlet L-functions.
-/

public section

open Asymptotics DirichletCharacter Filter

namespace TauCeti.OneSidedBound.HeightTwistSelectionExamples

-- The selected prime also gives a zero-free box for all its Legendre twists.
example {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {β H B : ℝ} (hB : B < 1)
    (hcount : (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes a β H | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ B)) :
    ∃ d > 2, ∃ hd : d.Prime, q.Coprime d ∧ (d : ZMod q) = a ∧
      letI : Fact d.Prime := ⟨hd⟩
      ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ),
        β ≤ s.re → |s.im| ≤ H → (ψ.legendreTwist d).entireLFunction s ≠ 0 := by
  obtain ⟨d, hd₂, hd, hda, _, hfree⟩ :=
    exists_prime_entireLFunction_legendreTwist_ne_zero_of_density ha hB hcount 2
  exact ⟨d, hd₂, hd, ((ZMod.isUnit_iff_coprime d q).mp (hda ▸ ha)).symm, hda, hfree⟩

-- At a real point the box has height `0`.
example {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (χ : DirichletCharacter ℂ q)
    {β B σ : ℝ} (hβ : 0 ≤ β) (hσ : β < σ) (hreg : σ ≠ 1 ∨ χ ≠ 1) (hB : B < 1)
    (hcount : (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes a β 0 | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ B))
    (hR : ∀ {d : ℕ} [Fact d.Prime], (d : ZMod q) = a → Odd d →
      ∃ C : ℝ, ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ C * y ^ (β - 1)) :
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
      ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ 2 * y ^ (β - 1)) :
    χ.LFunction ⟨σ, -t⟩ ≠ 0 :=
  LFunction_ne_zero_of_primeRemainder_le_of_density ha χ hβ hσ
    (by simpa [abs_of_nonneg ht] using htH) hreg ⟨B, hB, hcount⟩
    (fun hda hodd ↦ ⟨2, hR hda hodd⟩)

-- The trivial character is covered away from its pole at `s = 1`.
example {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {β B : ℝ} {ρ : ℂ} (hβ : 0 ≤ β)
    (hρ : β < ρ.re) (hρ₁ : ρ ≠ 1) (hB : B < 1)
    (hcount : (fun x : ℝ ↦
      ({d ∈ quadraticTwistBadPrimes a β |ρ.im| | (d : ℝ) ≤ x}.ncard : ℝ)) =O[atTop] (· ^ B))
    (hR : ∀ {d : ℕ} [Fact d.Prime], (d : ZMod q) = a → Odd d →
      ∃ C : ℝ, ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ C * y ^ (β - 1)) :
    (1 : DirichletCharacter ℂ q).LFunction ρ ≠ 0 :=
  LFunction_ne_zero_of_primeRemainder_le_of_density ha 1 hβ hρ le_rfl (.inl hρ₁) ⟨B, hB, hcount⟩ hR

-- At the modulus `q = 1680 N` the class `q / 2 - 1` is reduced, and `β > 1/2` is admissible.
example (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ (1680 * N)) {β B : ℝ} {ρ : ℂ}
    (hβ : 1 / 2 < β) (hρ : β < ρ.re) (hreg : ρ ≠ 1 ∨ χ ≠ 1) (hB : B < 1)
    (hcount : (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes
      ((1680 * N / 2 - 1 : ℕ) : ZMod (1680 * N)) β |ρ.im| | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ B))
    (hR : ∀ {d : ℕ} [Fact d.Prime], (d : ZMod (1680 * N)) = (1680 * N / 2 - 1 : ℕ) → Odd d →
      ∃ C : ℝ, ∀ᶠ y : ℝ in atTop, primeRemainder d (1680 * N) y ≤ C * y ^ (β - 1)) :
    χ.LFunction ρ ≠ 0 :=
  LFunction_ne_zero_of_primeRemainder_le_of_density ((ZMod.isUnit_iff_coprime _ _).mpr
      (Nat.coprime_div_two_sub_one_of_four_dvd (NeZero.ne _) ((by norm_num : 4 ∣ 1680).trans
        (dvd_mul_right _ _))))
    χ (by linarith) hρ le_rfl hreg ⟨B, hB, hcount⟩ hR

-- Hypotheses at every parameter modulus and every `β > 1/2` exclude all zeros right of `1/2`.
example
    (hcount : ∀ (q₀ : ℕ) [NeZero q₀], 1680 ∣ q₀ → ∀ β : ℝ, 1 / 2 < β → ∀ H : ℝ, ∃ B : ℝ, B < 1 ∧
      (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes ((q₀ / 2 - 1 : ℕ) : ZMod q₀) β H |
        (d : ℝ) ≤ x}.ncard : ℝ)) =O[atTop] (· ^ B))
    (hR : ∀ (q₀ : ℕ) [NeZero q₀], 1680 ∣ q₀ → ∀ β : ℝ, 1 / 2 < β → ∀ {d : ℕ} [Fact d.Prime],
      (d : ZMod q₀) = (q₀ / 2 - 1 : ℕ) → Odd d →
        ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ y ≤ y ^ (β - 1)) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), ZeroFreeRightOf (1 / 2) χ.LFunction := by
  refine forall_zeroFreeRightOf_LFunction_of_primeRemainder_le_of_density
    (fun q₀ _ hq₀ β H hβ ↦ hcount q₀ hq₀ β hβ H) ?_
  intro P ε hε
  have hexp : (1 / 2 : ℝ) + ε - 1 = -(1 / 2) + ε := by ring
  simpa only [hexp] using hR P.q₀ P.dvd_q₀ (1 / 2 + ε) (by linarith)
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr P.modEq_div_two_sub_one) P.odd_d

end TauCeti.OneSidedBound.HeightTwistSelectionExamples
