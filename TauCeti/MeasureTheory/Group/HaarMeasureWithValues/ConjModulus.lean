/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RelativeModulus
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic

/-!
# The character of right translation and the modulus of inner automorphisms

Let `G` be a locally profinite group with a compact open subgroup `U₀` whose pro-order is
invertible in a semiring `A`. The character of right translation `χ_G : G →* Aˣ` on `A`-valued Haar
measures is the inverse of the modular character, and the modulus `mod_G(conj g)` of the inner
automorphism `x ↦ g x g⁻¹` is the same modular character, valued in `ℚ≥0`. This file compares
the two: if `mod_G(conj g) = q ^ k` for a natural number `q` that is the image of a unit `u` of
`A`, then `χ_G(g) = u ^ (-k)`.

In particular `χ_G` is trivial as soon as every inner automorphism has modulus `1`, so that the
unimodularity of `G` can be checked on `ℚ≥0`-valued moduli, without any measure. For a closed
subgroup `H` of a unimodular `G` the relative modulus `δ_H / δ_G` is then `u ^ k` at every `x`
with `mod_H(conj x) = q ^ k`.

## Main results

* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter_apply_of_modulus_conj_eq_zpow`:
  `χ_G(g) = u ^ (-k)` if `mod_G(conj g) = q ^ k` and `u = q` in `A`.
* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter_eq_one_of_modulus_conj_eq_one`: `χ_G`
  is trivial if all inner automorphisms of `G` have modulus `1`.
* `TauCeti.HaarMeasureWithValues.relativeModulus_apply_of_modulus_conj_eq_zpow`: for unimodular
  `G`, the relative modulus of `H` is `u ^ k` at `x` if `mod_H(conj x) = q ^ k`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {A G : Type*} [Group G] [TopologicalSpace G] {U₀ : OpenSubgroup G}

/-- If `a / c = q ^ k` in `ℚ≥0` with `c ≠ 0`, then `a = u ^ k * c` in a semiring in which the unit
`u` is the image of `q`. -/
private theorem natCast_eq_zpow_mul [Semiring A] {a c q : ℕ} (hc : c ≠ 0) {u : Aˣ}
    (hu : (u : A) = q) {k : ℤ} (h : (a : ℚ≥0) / c = (q : ℚ≥0) ^ k) :
    (a : A) = ((u ^ k : Aˣ) : A) * c := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hu
  have hc' : (c : ℚ≥0) ≠ 0 := by exact_mod_cast hc
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have ha : a = q ^ n * c := by
      rw [zpow_natCast, div_eq_iff hc'] at h
      exact_mod_cast h
    simp [ha, hu]
  · have hc'' : c = q ^ n * a := by
      rw [zpow_neg, zpow_natCast, div_eq_iff hc', eq_comm,
        inv_mul_eq_iff_eq_mul₀ (by positivity)] at h
      exact_mod_cast h
    rw [hc'', Nat.cast_mul, Nat.cast_pow, ← hu, ← Units.val_pow_eq_pow_val, ← mul_assoc,
      ← Units.val_mul, zpow_neg, zpow_natCast, inv_mul_cancel, Units.val_one, one_mul]

section Modulus

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [Semiring A]
  (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)

/-- **The character of right translation is the inverse of the modulus of conjugation.** If the
inner automorphism `x ↦ g x g⁻¹` of `G` has modulus `q ^ k`, and the unit `u` of `A` is the image
of `q`, then right translation by `g` multiplies the `A`-valued Haar measures by `u ^ (-k)`. -/
theorem rightTranslationCharacter_apply_of_modulus_conj_eq_zpow {q : ℕ} {u : Aˣ}
    (hu : (u : A) = q) {g : G} {k : ℤ}
    (hk : ContinuousAut.modulus G (ContinuousAut.conj g) = (q : ℚ≥0) ^ k) :
    rightTranslationCharacter A hU₀ h g = u ^ (-k) := by
  -- The conjugate `V = g⁻¹ U₀ g` is a compact open subgroup.
  set V : Subgroup G := ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G) with hV
  have hVo : IsOpen (V : Set G) := by
    rw [hV, Subgroup.coe_pointwise_smul]
    exact U₀.isOpen.smul _
  have hVc : IsCompact (V : Set G) := by
    rw [hV, Subgroup.coe_pointwise_smul]
    exact hU₀.smul _
  have hcomm : (U₀ : Subgroup G).Commensurable V :=
    .of_isCompact_of_isOpen hU₀ U₀.isOpen hVc hVo
  -- The modulus of conjugation by `g⁻¹` is `[U₀ : U₀ ∩ V] / [V : U₀ ∩ V] = q ^ (-k)`.
  have hratio : ((U₀ : Subgroup G).relIndex V : ℚ≥0) / V.relIndex U₀ = (q : ℚ≥0) ^ (-k) := by
    have key := ContinuousAut.modulus_apply_eq_indexRatio (ContinuousAut.conj g⁻¹) U₀.isOpen hU₀
    rw [map_inv, map_inv, hk, ← zpow_neg] at key
    rw [key, Subgroup.indexRatio_def, hV, Subgroup.conjAct_smul_eq_map, ← map_inv,
      ← ContinuousAut.toMulEquiv_conj]
    rfl
  have hunit : IsUnit (V.relIndex U₀ : A) := h.isUnit_relIndex_openSubgroup hU₀ ⟨V, hVo⟩
  refine Units.ext ?_
  rw [coe_rightTranslationCharacter_apply_eq_relIndex, ← hV,
    natCast_eq_zpow_mul hcomm.2.relIndex_ne_zero hu hratio, mul_assoc,
    Ring.mul_inverse_cancel _ hunit, mul_one]

/-- **Unimodularity from the modulus.** If every inner automorphism of `G` has modulus `1`, then
right translations preserve the `A`-valued Haar measures. -/
theorem rightTranslationCharacter_eq_one_of_modulus_conj_eq_one
    (h₁ : ∀ g : G, ContinuousAut.modulus G (ContinuousAut.conj g) = 1) :
    rightTranslationCharacter A hU₀ h = 1 :=
  MonoidHom.ext fun g ↦ by
    rw [rightTranslationCharacter_apply_of_modulus_conj_eq_zpow hU₀ h (q := 1) (u := 1)
      (by simp) (k := 0) (by rw [h₁, zpow_zero]), neg_zero, zpow_zero, one_apply]

end Modulus

section Relative

variable [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [CommSemiring A]
  (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀) {H : Subgroup G}
  [NonarchimedeanGroup H] [WeaklyLocallyCompactSpace H] (hH : IsClosed (H : Set G))

/-- **The relative modulus in a unimodular group is the modulus of conjugation.** If `G` is
unimodular, the inner automorphism `y ↦ x y x⁻¹` of the closed subgroup `H` has modulus `q ^ k`,
and the unit `u` of `A` is the image of `q`, then the relative modulus of `H` is `u ^ k` at `x`. -/
theorem relativeModulus_apply_of_modulus_conj_eq_zpow
    (hG : rightTranslationCharacter A hU₀ h = 1) {q : ℕ} {u : Aˣ} (hu : (u : A) = q) {x : H}
    {k : ℤ} (hk : ContinuousAut.modulus H (ContinuousAut.conj x) = (q : ℚ≥0) ^ k) :
    relativeModulus A hU₀ h hH x = u ^ k := by
  rw [relativeModulus_eq_inv hU₀ h hH hG, inv_apply,
    rightTranslationCharacter_apply_of_modulus_conj_eq_zpow _ _ hu hk, zpow_neg, inv_inv]

end Relative

end TauCeti.HaarMeasureWithValues
