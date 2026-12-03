/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.NumberTheory.SecondMoment.AllowedLabel

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Structural properties of labels: factorization, base change, and root scaling

This file develops the algebraic structure of `TauCeti.SecondMoment.IsLabel` (monic squarefree
polynomials with nonzero constant term) and `TauCeti.SecondMoment.IsAllowedLabel` (labels avoiding
`M`-th roots of unity), complementing `TauCeti/NumberTheory/SecondMoment/AllowedLabel.lean`.

## Main results

* `TauCeti.SecondMoment.IsLabel.of_mul_left`, `TauCeti.SecondMoment.IsLabel.of_mul_right`:
  monic factors of labels are labels.
* `TauCeti.SecondMoment.isLabel_scaleRoots_iff`,
  `TauCeti.SecondMoment.isAllowedLabel_scaleRoots_iff`: invariance of `IsLabel` under scaling
  roots by a unit, and of `IsAllowedLabel M` under scaling roots by a unit `M`-th root of unity.
* `TauCeti.SecondMoment.IsLabel.map_of_separable`, `TauCeti.SecondMoment.IsLabel.map`: stability
  of separable labels (and all labels over perfect fields) under ring homomorphisms.
* `TauCeti.SecondMoment.IsLabel.induction_irreducible_mul`: strong induction on labels over a field
  by peeling off monic irreducible factors.
* `TauCeti.SecondMoment.IsLabel.nodup_normalizedFactors`,
  `TauCeti.SecondMoment.IsLabel.prod_normalizedFactors`,
  `TauCeti.SecondMoment.IsLabel.mem_normalizedFactors`: unique factorization of a label into
  distinct monic irreducible labels.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.IsLabel.induction_irreducible_mul`,
  `New.IsLabel.map`) and `src/Lib/LocalGL/Green/LabelCharacters.lean` (`New.IsLabel.scaleRoots`),
  generalized from finite fields to perfect fields, arbitrary fields, and commutative rings.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace TauCeti.SecondMoment

section ScaleRoots

variable {R : Type*}

/-- A monic left factor of a label is a label. -/
theorem IsLabel.of_mul_left [CommSemiring R] {f g : R[X]} (hfg : IsLabel (f * g)) (hf : f.Monic) :
    IsLabel f :=
  isLabel_iff.mpr ⟨hf, (isLabel_iff.mp hfg).right.left.of_mul_left,
    left_ne_zero_of_mul (by simpa [mul_coeff_zero] using (isLabel_iff.mp hfg).right.right)⟩

/-- A monic right factor of a label is a label. -/
theorem IsLabel.of_mul_right [CommSemiring R] {f g : R[X]} (hfg : IsLabel (f * g)) (hg : g.Monic) :
    IsLabel g :=
  isLabel_iff.mpr ⟨hg, (isLabel_iff.mp hfg).right.left.of_mul_right,
    right_ne_zero_of_mul (by simpa [mul_coeff_zero] using (isLabel_iff.mp hfg).right.right)⟩

/-- Scaling the roots of a polynomial by a unit preserves and reflects `IsLabel`. -/
theorem isLabel_scaleRoots_iff [CommSemiring R] [NoZeroDivisors R] {f : R[X]} {a : R}
    (ha : IsUnit a) : IsLabel (f.scaleRoots a) ↔ IsLabel f := by
  obtain ⟨u, rfl⟩ := ha
  have hsq : Squarefree (f.scaleRoots (u : R)) ↔ Squarefree f := by
    refine ⟨fun h y hy ↦ (MulEquiv.isUnit_map (scaleRootsMulEquiv u)).mp
      (h _ (by rw [← map_mul, ← scaleRootsMulEquiv_apply u f]; exact map_dvd _ hy)),
      fun h y hy ↦ (MulEquiv.isUnit_map (scaleRootsMulEquiv u).symm).mp (h _ ?_)⟩
    have hf : (scaleRootsMulEquiv u).symm (f.scaleRoots (u : R)) = f := by
      simpa [scaleRootsMulEquiv_apply] using (scaleRootsMulEquiv u).symm_apply_apply f
    rw [← map_mul, ← hf]; exact map_dvd _ hy
  have h0 : (f.scaleRoots (u : R)).coeff 0 ≠ 0 ↔ f.coeff 0 ≠ 0 := by
    rw [coeff_scaleRoots, Nat.sub_zero]
    exact ⟨left_ne_zero_of_mul, fun h ↦ by
      have : Nontrivial R := ⟨⟨f.coeff 0, 0, h⟩⟩; exact mul_ne_zero h (pow_ne_zero _ u.ne_zero)⟩
  simp only [isLabel_iff, monic_scaleRoots_iff, hsq, h0]

/-- Scaling the roots of a polynomial by a unit `a` satisfying `a ^ M = 1` preserves and reflects
`IsAllowedLabel M`. -/
theorem isAllowedLabel_scaleRoots_iff [CommRing R] [IsDomain R] {M : ℕ} {f : R[X]} {a : R}
    (ha : IsUnit a) (haM : a ^ M = 1) :
    IsAllowedLabel M (f.scaleRoots a) ↔ IsAllowedLabel M f := by
  obtain ⟨u, rfl⟩ := ha
  have hroot (x : R) : (f.scaleRoots (u : R)).IsRoot x ↔ f.IsRoot ((u⁻¹ : Rˣ) * x) := by
    have hmul := scaleRoots_eval_mul f ((u⁻¹ : Rˣ) * x) (u : R)
    rw [← mul_assoc, Units.mul_inv, one_mul] at hmul
    rw [IsRoot, IsRoot, hmul, mul_eq_zero]; simp [pow_ne_zero _ u.ne_zero]
  have huM : ((u⁻¹ : Rˣ) : R) ^ M = 1 := by
    have h : ((u : R) * (u⁻¹ : Rˣ)) ^ M = 1 := by simp
    rwa [mul_pow, haM, one_mul] at h
  rw [isAllowedLabel_iff, isAllowedLabel_iff, isLabel_scaleRoots_iff u.isUnit]
  refine and_congr_right fun _ ↦ ⟨fun h y hy hfy ↦
    h ((u : R) * y) (by rw [mul_pow, haM, hy, one_mul])
      (by rwa [hroot, ← mul_assoc, Units.inv_mul, one_mul]),
    fun h x hx hfx ↦ h ((u⁻¹ : Rˣ) * x) (by rw [mul_pow, huM, hx, one_mul]) ((hroot x).mp hfx)⟩

end ScaleRoots

section BaseChange

/-- A separable label stays a label under an injective ring homomorphism. -/
theorem IsLabel.map_of_separable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) {f : R[X]} (hf : IsLabel f) (hsep : f.Separable) :
    IsLabel (f.map φ) :=
  isLabel_iff.mpr ⟨hf.monic.map φ, hsep.map.squarefree, fun h ↦
    (isLabel_iff.mp hf).right.right (hφ ((coeff_map φ 0 ▸ h).trans (map_zero φ).symm))⟩

/-- Over a perfect field, a label stays a label under any ring homomorphism into a nontrivial
commutative ring. -/
theorem IsLabel.map {k K : Type*} [Field k] [PerfectField k] [CommRing K] [Nontrivial K]
    (φ : k →+* K) {f : k[X]} (hf : IsLabel f) : IsLabel (f.map φ) :=
  hf.map_of_separable φ φ.injective
    (PerfectField.separable_iff_squarefree.mpr (isLabel_iff.mp hf).right.left)

end BaseChange

section Factorization

variable {k : Type*} [Field k]

/-- Strong induction on labels over a field: start from `1` and multiply by a monic irreducible
polynomial `P` with `P(0) ≠ 0` not dividing the remaining label `c`. -/
@[elab_as_elim]
theorem IsLabel.induction_irreducible_mul {p : k[X] → Prop} {c : k[X]} (hc : IsLabel c)
    (h_one : p 1) (h_step : ∀ P c : k[X], P.Monic → Irreducible P → P.coeff 0 ≠ 0 → IsLabel c →
      ¬P ∣ c → p c → p (P * c)) : p c := by
  induction hn : c.natDegree using Nat.strongRec generalizing c with
  | ind n ih =>
    subst hn
    by_cases h_unit : IsUnit c
    · simpa [hc.monic.isUnit_iff.mp h_unit] using h_one
    obtain ⟨P, hP_monic, hP_irred, c', rfl⟩ := c.exists_monic_irreducible_factor h_unit
    have hc'_monic : c'.Monic := hP_monic.of_mul_monic_left hc.monic
    have hc' : IsLabel c' := hc.of_mul_right hc'_monic
    have hndvd : ¬P ∣ c' := fun h ↦
      hP_irred.not_isUnit ((isLabel_iff.mp hc).right.left P (mul_dvd_mul_left P h))
    have hlt : c'.natDegree < (P * c').natDegree := by
      rw [hP_monic.natDegree_mul hc'_monic]; exact Nat.lt_add_of_pos_left hP_irred.natDegree_pos
    exact h_step P c' hP_monic hP_irred (isLabel_iff.mp (hc.of_mul_left hP_monic)).right.right
      hc' hndvd (ih _ hlt hc' rfl)

/-- The normalized irreducible factors of a label over a field are pairwise distinct. -/
theorem IsLabel.nodup_normalizedFactors [DecidableEq k] {c : k[X]} (hc : IsLabel c) :
    (normalizedFactors c).Nodup :=
  (squarefree_iff_nodup_normalizedFactors hc.monic.ne_zero).mp (isLabel_iff.mp hc).right.left

/-- Every label over a field equals the product of its normalized irreducible factors. -/
theorem IsLabel.prod_normalizedFactors [DecidableEq k] {c : k[X]} (hc : IsLabel c) :
    (normalizedFactors c).prod = c := by
  have hmonic : (normalizedFactors c).prod.Monic := by
    simpa using monic_multiset_prod_of_monic (normalizedFactors c) id fun P hP ↦
      (normalize_eq_self_iff_monic (irreducible_of_normalized_factor P hP).ne_zero).mp
        (normalize_normalized_factor P hP)
  exact eq_of_monic_of_associated hmonic hc.monic
    (UniqueFactorizationMonoid.prod_normalizedFactors hc.monic.ne_zero)

/-- Every normalized irreducible factor of a label over a field is itself an irreducible label. -/
theorem IsLabel.mem_normalizedFactors [DecidableEq k] {c P : k[X]} (hc : IsLabel c)
    (hP : P ∈ normalizedFactors c) : IsLabel P ∧ Irreducible P := by
  have hP_irred : Irreducible P := irreducible_of_normalized_factor P hP
  have hP_monic : P.Monic :=
    (normalize_eq_self_iff_monic hP_irred.ne_zero).mp (normalize_normalized_factor P hP)
  obtain ⟨Q, hQ⟩ := dvd_of_mem_normalizedFactors hP
  exact ⟨(hQ ▸ hc).of_mul_left hP_monic, hP_irred⟩

end Factorization

end TauCeti.SecondMoment
