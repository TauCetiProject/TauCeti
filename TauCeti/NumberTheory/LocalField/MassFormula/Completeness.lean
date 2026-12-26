/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.MassFormula.Main
import TauCeti.NumberTheory.LocalField.MassFormula.Strata
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard

/-!
# Certifying completeness by Serre's mass formula

A list of pairwise nonisomorphic totally ramified extensions of fixed positive degree
is complete exactly when its mass is one. Indeed, each missing class contributes a
strictly positive term to Serre's second mass formula.

* `TauCeti.isRepresentativeSet_iff_tsum_eq_one` applies even to infinite sets.
* `TauCeti.mass_completeness` gives the finite test as an equality in `ℚ`.
* `TauCeti.exists_finite_isRepresentativeSet_iff` characterizes the degrees for which
  a finite list can be complete.

## References

* J.-P. Serre, *Une « formule de masse » pour les extensions totalement ramifiées de degré donné
  d'un corps local*, C. R. Acad. Sci. Paris Sér. A **286** (1978), 1031–1036, Théorème 2.
-/

public section

open ValuativeRel
open scoped ENNReal

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}

/-- For pairwise nonisomorphic members of `σ_K(n)`, having total mass one is equivalent
to meeting every isomorphism class, even in wild equal characteristic. -/
theorem isRepresentativeSet_iff_tsum_eq_one (hn : 0 < n)
    {S : Set (IntermediateField K (SeparableClosure K))} (hS : S ⊆ totallyRamifiedOfDegree K n)
    (hpair : ∀ E ∈ S, ∀ F ∈ S, Nonempty (E ≃ₐ[K] F) → E = F) :
    IsRepresentativeSet n S ↔
      ∑' E : S, 1 / ((Nat.card (E ≃ₐ[K] E) : ℝ≥0∞) *
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ E.val.wildExponent) = 1 := by
  refine ⟨fun h ↦ h.tsum_one_div_natCard_algEquiv_mul_natCard_residueField_pow_wildExponent hn,
    fun hmass ↦ ?_⟩
  obtain ⟨R, hSR, hR⟩ := exists_isRepresentativeSet_superset hS hpair
  have htotal := hR.tsum_one_div_natCard_algEquiv_mul_natCard_residueField_pow_wildExponent hn
  let w (E : IntermediateField K (SeparableClosure K)) :=
    1 / ((Nat.card (E ≃ₐ[K] E) : ℝ≥0∞) * (Nat.card 𝓀[K] : ℝ≥0∞) ^ E.wildExponent)
  -- A single extra representative would already put the mass above one.
  suffices R ⊆ S by rwa [Set.Subset.antisymm hSR this]
  intro E hE
  by_contra he
  have hle := tsum_le_of_subset (f := w) (Set.insert_subset hE hSR)
  rw [tsum_insert he, hmass, htotal] at hle
  have hpos : 0 < w E := ENNReal.div_pos one_ne_zero
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
  exact hpos.not_ge ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp (by simpa using hle))

/-- **Mass completeness criterion**. A finite list of pairwise nonisomorphic totally
ramified degree-`n` subextensions of the separable closure is complete if and only if
its exact rational mass is one. -/
theorem mass_completeness (hn : 0 < n) (S : Finset (IntermediateField K (SeparableClosure K)))
    (hS : ∀ E ∈ S, E ∈ totallyRamifiedOfDegree K n)
    (hpair : ∀ E ∈ S, ∀ F ∈ S, Nonempty (E ≃ₐ[K] F) → E = F) :
    IsRepresentativeSet n (S : Set (IntermediateField K (SeparableClosure K))) ↔
      (∑ E ∈ S, (1 : ℚ) /
        ((Nat.card (E ≃ₐ[K] E) : ℚ) * (Nat.card 𝓀[K] : ℚ) ^ E.wildExponent)) = 1 := by
  rw [isRepresentativeSet_iff_tsum_eq_one hn (fun E hE ↦ hS E hE) hpair,
    S.tsum_subtype' (fun E ↦ 1 / ((Nat.card (E ≃ₐ[K] E) : ℝ≥0∞) *
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ E.wildExponent)),
    ← ENNReal.toReal_eq_one_iff, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_one,
      ENNReal.toReal_natCast, ENNReal.toReal_pow]
    rw [← (Rat.cast_injective (α := ℝ)).eq_iff]
    push_cast
    rfl
  · intro E hE
    have ha := right_ne_zero_of_mul (ncard_isomorphic_mul_natCard_algEquiv (hS E hE) ▸
      hn.ne' : _ * Nat.card (E ≃ₐ[K] E) ≠ 0)
    exact ENNReal.div_ne_top ENNReal.one_ne_top
      (mul_ne_zero (by exact_mod_cast ha) (pow_ne_zero _ (natCard_residueField_ne_zero K)))

/-- A finite set of representatives exists exactly when the positive degree is nonzero
in the base field, excluding precisely the wild equal-characteristic case. -/
theorem exists_finite_isRepresentativeSet_iff (hn : 0 < n) :
    (∃ R : Set (IntermediateField K (SeparableClosure K)), R.Finite ∧ IsRepresentativeSet n R) ↔
      (n : K) ≠ 0 := by
  rw [Ne, natCast_eq_zero_iff_ringChar_eq_ringChar_residueField_and_dvd hn,
    ← infinite_totallyRamifiedOfDegree_iff hn, Set.not_infinite]
  constructor
  · rintro ⟨R, hfin, hR⟩
    -- A bound on the representatives' wild exponents bounds the entire family.
    obtain ⟨D, hD⟩ := (hfin.image IntermediateField.wildExponent).bddAbove
    refine (finite_mem_totallyRamifiedOfDegree_wildExponent_le n D).subset fun L hL ↦ ⟨hL, ?_⟩
    obtain ⟨M, ⟨hM, ⟨e⟩⟩, -⟩ := hR.existsUnique hL
    rw [IntermediateField.wildExponent_eq_of_algEquiv e]
    exact hD (Set.mem_image_of_mem _ hM)
  · intro hfin
    obtain ⟨R, hR⟩ := exists_isRepresentativeSet K n
    exact ⟨R, hfin.subset hR.subset, hR⟩

end TauCeti
