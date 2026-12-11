/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Primes
public import TauCeti.NumberTheory.ModularForms.Newforms.Conductor
import Mathlib.Tactic.Simproc.Factors
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform

/-!
# The bad primes of an eigenform away from the level

A Hecke eigenform `f` away from the level `N` need not be new: it comes from a newform of level
`f.conductor ∣ N`, its primitive associate (`EigenformAwayFromLevel.primitiveAssociate`). Its bad
primes are those of the primitive associate, that is, the prime divisors of the primitive level
`f.conductor`, and not those of the ambient level `N`. So raising the level, which keeps the
conductor (`EigenformAwayFromLevel.conductor_levelRaise`), keeps them: a newform of level `11`
viewed at level `22` still has the single bad prime `11`.

## Main definitions

* `HeckeRing.GL2.EigenformAwayFromLevel.badPrimes`: the bad primes of the primitive associate.

## Main results

* `HeckeRing.GL2.EigenformAwayFromLevel.badPrimes_eq_primeFactors`: the bad primes are the prime
  factors of the conductor.
* `HeckeRing.GL2.EigenformAwayFromLevel.mem_badPrimes_iff_dvd`: a prime is bad exactly when it
  divides the conductor.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Theorem 5.8.3.
* The LMFDB Collaboration, *The L-functions and modular forms database*, knowl `cmf.bad_prime`,
  <https://www.lmfdb.org/knowledge/show/cmf.bad_prime>.
-/

public section

namespace HeckeRing.GL2

variable {N : ℕ} {k : ℤ}

namespace EigenformAwayFromLevel

/-- The **bad primes** of a Hecke eigenform away from the level: those of its primitive associate,
the prime divisors of its primitive level `f.conductor` (`badPrimes_eq_primeFactors`). -/
noncomputable def badPrimes [NeZero N] (f : EigenformAwayFromLevel N k) : Set ℕ :=
  f.primitiveAssociate.badPrimes

/-- **The bad primes are the prime factors of the primitive level.** -/
@[simp]
theorem badPrimes_eq_primeFactors [NeZero N] (f : EigenformAwayFromLevel N k) :
    f.badPrimes = f.conductor.primeFactors :=
  f.primitiveAssociate.badPrimes_eq_primeFactors

/-- **A prime is bad exactly when it divides the primitive level.** -/
theorem mem_badPrimes_iff_dvd [NeZero N] (f : EigenformAwayFromLevel N k) {p : ℕ} :
    p ∈ f.badPrimes ↔ p.Prime ∧ p ∣ f.conductor :=
  f.primitiveAssociate.mem_badPrimes_iff_dvd

/-- The bad primes divide the ambient level. -/
theorem badPrimes_subset_primeFactors [NeZero N] (f : EigenformAwayFromLevel N k) :
    f.badPrimes ⊆ N.primeFactors := by
  rw [badPrimes_eq_primeFactors]
  exact Finset.coe_subset.mpr (Nat.primeFactors_mono f.conductor_dvd (NeZero.ne N))

end EigenformAwayFromLevel

/-! ### Checks -/

/-- At level `1` there are no bad primes. -/
example (f : EigenformAwayFromLevel 1 k) : f.badPrimes = ∅ := by
  simp

/-- At level `12` the bad primes are `2` and `3`, without multiplicities. -/
example (g : Newform 12 k) : g.toEigenformAwayFromLevel.badPrimes = {2, 3} := by
  simp [Nat.primeFactors]

/-- A newform of level `11` viewed at level `22` still has the single bad prime `11`, not `2`. -/
example (g : Newform 11 k) (d : ℕ) [NeZero d] (h : d * 11 ∣ 22) :
    (g.toEigenformAwayFromLevel.levelRaise d h).badPrimes = {11} := by
  simp only [EigenformAwayFromLevel.badPrimes_eq_primeFactors,
    EigenformAwayFromLevel.conductor_levelRaise, Newform.conductor_toEigenformAwayFromLevel,
    Nat.prime_eleven.primeFactors, Finset.coe_singleton]

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane TauCeti in
/-- Viewed at level two, `Δ(z) + c Δ(2z) = V₁Δ + c V₂Δ` is a good Hecke eigenform with `a₁ = 1` for
every `c`, of conductor `1` and primitive associate `Δ`. Its `a₂` is `-24 + c`, so the good
eigenvalues do not determine the coefficient at the bad prime `2`. -/
example (c : ℂ) (h₁ : 1 * 1 ∣ 2) (h₂ : 2 * 1 ∣ 2) {F : CuspForm ((Gamma1 2).map (mapGL ℝ)) 12}
    (hF : F = CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h₁)
      discriminantNewform.toCuspForm + c • CuspForm.levelRaise 2
        (Gamma1_map_le_conjAct_scaleGL_of_dvd h₂) discriminantNewform.toCuspForm) :
    ∃ f : EigenformAwayFromLevel 2 12, f.toCuspForm = F ∧ (qExpansion 1 F).coeff 1 = 1 ∧
      f.conductor = 1 ∧ ⇑f.primitiveAssociate.toCuspForm = ModularForm.discriminant ∧
      (qExpansion 1 F).coeff 2 = -24 + c := by
  have hcoeff (n : ℕ) : (qExpansion 1 F).coeff n = (qExpansion 1 ModularForm.discriminant).coeff n +
      c * if 2 ∣ n then (qExpansion 1 ModularForm.discriminant).coeff (n / 2) else 0 := by
    have hlin := map_add
      (CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map 2) 12 n)
      (CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h₁)
        discriminantNewform.toCuspForm)
      (c • CuspForm.levelRaise 2 (Gamma1_map_le_conjAct_scaleGL_of_dvd h₂)
        discriminantNewform.toCuspForm)
    rw [← hF, _root_.map_smul, smul_eq_mul, CuspForm.qExpansionCoeffₗ_apply,
      CuspForm.qExpansionCoeffₗ_apply, CuspForm.qExpansionCoeffₗ_apply,
      CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map 1),
      CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map 1),
      coe_discriminantNewform] at hlin
    simpa only [one_dvd, ↓reduceIte, Nat.div_one] using hlin
  have hc₁ : (qExpansion 1 F).coeff 1 = 1 := by
    rw [hcoeff, ite_eq_right (show ¬ 2 ∣ 1 by decide), mul_zero, add_zero,
      ModularForm.discriminant_qExpansion_coeff_one]
  have hF0 : F ≠ 0 := fun h0 ↦ zero_ne_one <| by
    rwa [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map 2), h0,
      map_zero] at hc₁
  have hmem : F ∈ Submodule.span ℂ {G : CuspForm ((Gamma1 2).map (mapGL ℝ)) 12 |
      ∃ (d : ℕ) (_ : NeZero d) (h : d * 1 ∣ 2),
        CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
          discriminantNewform.toCuspForm = G} := by
    rw [hF]
    exact add_mem (Submodule.subset_span ⟨1, inferInstance, h₁, rfl⟩)
      (Submodule.smul_mem _ c (Submodule.subset_span ⟨2, inferInstance, h₂, rfl⟩))
  refine ⟨discriminantNewform.toEigenformAwayFromLevel.ofMemSpanLevelRaise (one_dvd 2) hmem hF0,
    by simp, hc₁, ?_, ?_, ?_⟩
  · rw [EigenformAwayFromLevel.conductor_ofMemSpanLevelRaise,
      Newform.conductor_toEigenformAwayFromLevel]
  · rw [EigenformAwayFromLevel.coe_primitiveAssociate_ofMemSpanLevelRaise,
      Newform.coe_primitiveAssociate_toEigenformAwayFromLevel, coe_discriminantNewform]
  · rw [hcoeff, ite_eq_left (dvd_refl 2), Nat.div_self two_pos,
      ModularForm.discriminant_qExpansion_coeff_two, ModularForm.discriminant_qExpansion_coeff_one,
      mul_one]

end HeckeRing.GL2
