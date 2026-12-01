/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Reduction
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Remainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ResidueClass
import TauCeti.NumberTheory.LSeries.Quadratic.ZeroFreePrime

/-!
# The one-sided prime-sum criterion for nonvanishing

The quadratic-twist density estimate allows the twisting prime in Landau's criterion to be
chosen after the threshold and height are fixed. On the parametrized classes of moduli
`18480 * N`, the resulting criterion gives zero-freeness right of the critical line at all
levels, provided the signed remainders have the asserted one-sided power decay.

The criterion and modulus reduction follow `New.LFunction_ne_zero_of_primeRemainder_le` and
`New.grh` from [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src/New/Reduction).
-/

public section

open DirichletCharacter Filter

namespace TauCeti.OneSidedBound

/-- An eventual one-sided bound `R(y) ≤ C * y ^ (β - 1)` for each twisting prime in a reduced
class of primes `7 mod 8` excludes zeros to the right of `β > 1/2`, except at the principal
pole. The coefficient and starting point of the bound can depend on the twisting prime. -/
theorem LFunction_ne_zero_of_eventually_primeRemainder_le {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) (ha₈ : ∀ ⦃d : ℕ⦄, d.Prime → (d : ZMod q) = a → d % 8 = 7)
    (χ : DirichletCharacter ℂ q) {β : ℝ} {ρ : ℂ} (hβ : 1 / 2 < β) (hρ : β < ρ.re)
    (hreg : ρ ≠ 1 ∨ χ ≠ 1)
    (hR : ∀ ⦃d : ℕ⦄ [Fact d.Prime], (d : ZMod q) = a →
      ∃ C : ℝ, ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ C * y ^ (β - 1)) :
    χ.LFunction ρ ≠ 0 := by
  refine LFunction_ne_zero_of_primeRemainder_le_of_density ha χ (by linarith) hρ le_rfl hreg
    ⟨1 - (β - 1 / 2) / 18, by linarith, isBigO_ncard_quadraticTwistBadPrimes ?_ hβ⟩
    (fun {_} _ hda _ ↦ hR hda)
  intro d hd hda
  exact ⟨ha₈ hd hda, ((ZMod.isUnit_iff_coprime d q).mp (hda ▸ ha)).symm⟩

/-- At a positive multiple `q` of `18480`, zero-freeness right of the critical line needs
one-sided remainder bounds only for the parameters of modulus `q`. The twisting prime is
chosen from the class `q / 2 - 1` for the height of the point being tested. -/
theorem forall_zeroFreeRightOf_LFunction_of_primeRemainder_le_at_level {q : ℕ} [NeZero q]
    (hq : 18480 ∣ q)
    (hR : ∀ (P : Parameters), P.q₀ = q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤ y ^ (-(1 / 2) + ε)) :
    ∀ χ : DirichletCharacter ℂ q, ZeroFreeRightOf (1 / 2) χ.LFunction := by
  intro χ
  refine (χ.zeroFreeRightOf_LFunction_iff_LFunction_ne_zero (1 / 2)).mpr fun ρ hρ hreg ↦ ?_
  obtain ⟨β, hβ, hβρ⟩ := exists_between hρ
  have ha : IsUnit ((q / 2 - 1 : ℕ) : ZMod q) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (coprime_div_two_sub_one_of_dvd (NeZero.ne q) hq)
  refine LFunction_ne_zero_of_eventually_primeRemainder_le ha ?_ χ hβ hβρ hreg.symm ?_
  · intro d hd hda
    have hdmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hda
    simpa only [Parameters.ofModEq_d] using (Parameters.ofModEq hq hd hdmod).d_mod_eight
  · intro d hd hda
    have hdmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hda
    have hexp : -(1 / 2 : ℝ) + (β - 1 / 2) = β - 1 := by ring
    refine ⟨1, ?_⟩
    simpa only [Parameters.ofModEq_q₀, Parameters.ofModEq_d, hexp, one_mul] using
      hR (Parameters.ofModEq hq hd.out hdmod) (Parameters.ofModEq_q₀ hq hd.out hdmod)
        (β - 1 / 2) (sub_pos.mpr hβ)

/-- Eventual upper bounds `R(y) ≤ y^(-1/2+ε)` for every admissible parameter pair and every
`ε > 0` imply zero-freeness right of the critical line for all Dirichlet L-functions. No
quadratic-twist density estimate is required as a hypothesis. -/
theorem forall_zeroFreeRightOf_LFunction_of_primeRemainder_le
    (hR : ∀ (P : Parameters) (ε : ℝ), 0 < ε →
      ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤ y ^ (-(1 / 2) + ε)) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), ZeroFreeRightOf (1 / 2) χ.LFunction := by
  apply forall_zeroFreeRightOf_LFunction_iff_forall_parameters.mpr
  intro P β hβ χ ρ hρ hρ₁
  have h := forall_zeroFreeRightOf_LFunction_of_primeRemainder_le_at_level P.dvd_q₀
    (fun P' _ ↦ hR P') χ
  exact (χ.zeroFreeRightOf_LFunction_iff_LFunction_ne_zero (1 / 2)).mp h ρ (hβ.trans hρ)
    (.inr hρ₁)

end TauCeti.OneSidedBound
