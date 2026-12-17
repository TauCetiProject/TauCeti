/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat
import TauCeti.GroupTheory.Coxeter.ChainProperty
import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Inversion

/-!
# Balanced signs on the covers of the Bruhat order

Let `cs : CoxeterSystem M W` be a Coxeter system. The covers of the Bruhat order are the pairs
`u ≤ v` with `ℓ v = ℓ u + 1`, and a **square** consists of two paths of covers `u < v₁ < w` and
`u < v₂ < w` with `v₁ ≠ v₂`. Signs `ε u v = ±1` on the covers are **balanced** if the four signs of
every square multiply to `-1`. This file proves that every Coxeter system has a balanced sign.

Balanced signs turn commuting squares of maps into a complex. A Bruhat interval of length two has
exactly two middle elements (`CoxeterSystem.BruhatLE.ncard_middle_eq_two`), so in the composite of
two consecutive maps `Σ ε u v • f u v` the two contributions of every square cancel. Bernstein,
Gelfand and Gelfand use such signs for the differentials of their resolution of a finite-dimensional
simple module by direct sums of Verma modules.

The sign is constructed by recursion on the length of the top of a cover. Choose a left descent `s`
of every `w ≠ 1` and give the cover `s * w < w` the sign `1`. Every other cover `u < w` lies in the
square with bottom `s * u` and top `w` whose other middle element is `s * w`, and this square
determines its sign.

## Main definitions

* `CoxeterSystem.IsBalancedSign`: balanced signs on the covers of the Bruhat order.

## Main results

* `CoxeterSystem.exists_isBalancedSign`: **every Coxeter system has a balanced sign**.
* `CoxeterSystem.IsBalancedSign.sum_mul_eq_zero`: if `ℓ w = ℓ u + 2`, the products `ε u v * ε v w`
  over the elements `v` of length `ℓ u + 1` between `u` and `w` add up to zero.

## References

* J. Bernstein, I. M. Gelfand and S. I. Gelfand, *Differential operators on the base affine space
  and a study of 𝔤-modules*, in *Lie Groups and their Representations* (Budapest, 1971), Halsted
  (1975), 21–64, Lemma 10.4, for Weyl groups.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005), (2.22) and
  Corollary 2.7.14, for a Bruhat interval of any Coxeter group.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {u v w : W}

local prefix:100 "ℓ " => cs.length
local prefix:100 "s " => cs.simple

/-! ### Balanced signs -/

variable (cs) in
/-- Signs `ε u v = ±1` on the covers of the Bruhat order, the pairs `u ≤ v` with `ℓ v = ℓ u + 1`,
are **balanced** if the four signs of every square `u < v₁ < w`, `u < v₂ < w` of covers with
`v₁ ≠ v₂` multiply to `-1`. The values of `ε` at all other pairs are irrelevant. -/
structure IsBalancedSign (ε : W → W → ℤˣ) : Prop where
  /-- The four signs of a square multiply to `-1`. -/
  mul_eq_neg_one ⦃u v₁ v₂ w : W⦄ (h₁ : cs.BruhatLE u v₁) (h₁' : cs.BruhatLE v₁ w)
    (h₂ : cs.BruhatLE u v₂) (h₂' : cs.BruhatLE v₂ w) (hv₁ : ℓ v₁ = ℓ u + 1) (hv₂ : ℓ v₂ = ℓ u + 1)
    (hw : ℓ w = ℓ u + 2) (hne : v₁ ≠ v₂) : ε u v₁ * ε v₁ w * (ε u v₂ * ε v₂ w) = -1

/-- **Consecutive covers with balanced signs cancel.** If `ε` is balanced and `ℓ w = ℓ u + 2`, then
the products `ε u v * ε v w` over the elements `v` of length `ℓ u + 1` with `u ≤ v ≤ w` add up to
zero. The elements `u` and `w` need not be comparable. -/
theorem IsBalancedSign.sum_mul_eq_zero {ε : W → W → ℤˣ} (hε : cs.IsBalancedSign ε)
    (hw : ℓ w = ℓ u + 2) :
    ∑ v ∈ (cs.interval_finite u w).toFinset with ℓ v = ℓ u + 1, (ε u v * ε v w : ℤ) = 0 := by
  classical
  by_cases h : cs.BruhatLE u w
  · obtain ⟨a, b, hab, hS⟩ := Set.ncard_eq_two.mp (h.ncard_middle_eq_two hw)
    have hfilter : {v ∈ (cs.interval_finite u w).toFinset | ℓ v = ℓ u + 1} = {a, b} := by
      rw [← Finset.coe_inj, Finset.coe_pair, ← hS]
      ext v
      simp [and_assoc]
    obtain ⟨ha, ha', hla⟩ := (Set.ext_iff.mp hS a).mpr (by simp)
    obtain ⟨hb, hb', hlb⟩ := (Set.ext_iff.mp hS b).mpr (by simp)
    have key := hε.mul_eq_neg_one ha ha' hb hb' hla hlb hw hab
    rw [hfilter, Finset.sum_pair hab]
    rcases Int.units_eq_one_or (ε u a * ε a w) with h₁ | h₁ <;>
      rcases Int.units_eq_one_or (ε u b * ε b w) with h₂ | h₂ <;>
      simp_all [← Units.val_mul]
  · refine Finset.sum_eq_zero fun v hv ↦ absurd ?_ h
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
    exact hv.1.1.trans hv.1.2

/-! ### Existence

In this section a cover is an instance of `CoxeterSystem.MinimalCosetRepCovBy ∅`, and the signs are
written as powers of `-1`, so that a square is balanced if its four exponents have an odd sum. -/

variable (cs) in
/-- A chosen left descent of `w ≠ 1`. -/
private noncomputable def leftDescent (hw : w ≠ 1) : B :=
  (cs.exists_leftDescent_of_ne_one hw).choose

private theorem isLeftDescent_leftDescent (hw : w ≠ 1) : cs.IsLeftDescent w (leftDescent cs hw) :=
  (cs.exists_leftDescent_of_ne_one hw).choose_spec

open scoped Classical in
/-- The exponents of a balanced sign, by recursion on the length of the top `w` of a cover. For the
chosen left descent `s` of `w`, the cover `s * w < w` has exponent `0`, and every other cover
`u < w` has an exponent for which the square `s * u < u < w`, `s * u < s * w < w` is balanced. -/
private noncomputable def signExp (cs : CoxeterSystem M W) (u w : W) : ℕ :=
  if hw : w = 1 then 0
  else if h : cs.length u + 1 = cs.length w ∧ u ≠ cs.simple (leftDescent cs hw) * w then
    1 + signExp cs (cs.simple (leftDescent cs hw) * u) u +
      signExp cs (cs.simple (leftDescent cs hw) * u) (cs.simple (leftDescent cs hw) * w)
  else 0
termination_by cs.length w
decreasing_by
  · omega
  · exact isLeftDescent_leftDescent hw

private theorem signExp_simple_mul_leftDescent (hw : w ≠ 1) :
    signExp cs (s (leftDescent cs hw) * w) w = 0 := by
  rw [signExp, dite_eq_right hw, dite_eq_right fun h ↦ h.2 rfl]

private theorem signExp_of_ne (hw : w ≠ 1) (hlen : ℓ u + 1 = ℓ w)
    (hne : u ≠ s (leftDescent cs hw) * w) :
    signExp cs u w = 1 + signExp cs (s (leftDescent cs hw) * u) u +
      signExp cs (s (leftDescent cs hw) * u) (s (leftDescent cs hw) * w) := by
  rw [signExp, dite_eq_right hw, dite_eq_left ⟨hlen, hne⟩]

/-- The exponents `σ` have an odd sum over every square with top `w`. -/
private def IsOddAt (cs : CoxeterSystem M W) (σ : W → W → ℕ) (w : W) : Prop :=
  ∀ ⦃u v₁ v₂ : W⦄, cs.MinimalCosetRepCovBy ∅ u v₁ → cs.MinimalCosetRepCovBy ∅ v₁ w →
    cs.MinimalCosetRepCovBy ∅ u v₂ → cs.MinimalCosetRepCovBy ∅ v₂ w → v₁ ≠ v₂ →
    (σ u v₁ + σ v₁ w + (σ u v₂ + σ v₂ w)) % 2 = 1

/-- A Bruhat interval of length two has no third middle element. -/
private theorem eq_or_eq_of_covBy {a b c : W} (ha : cs.MinimalCosetRepCovBy ∅ u a)
    (ha' : cs.MinimalCosetRepCovBy ∅ a w) (hb : cs.MinimalCosetRepCovBy ∅ u b)
    (hb' : cs.MinimalCosetRepCovBy ∅ b w) (hab : a ≠ b) (hc : cs.MinimalCosetRepCovBy ∅ u c)
    (hc' : cs.MinimalCosetRepCovBy ∅ c w) : c = a ∨ c = b := by
  simp only [minimalCosetRepCovBy_empty_iff] at ha ha' hb hb' hc hc'
  have htwo := (ha.1.trans ha'.1).ncard_middle_eq_two (by omega)
  by_contra! hcab
  have hfin := Set.finite_of_ncard_ne_zero (htwo.trans_ne two_ne_zero)
  exact absurd htwo ((Set.two_lt_ncard_iff hfin).mpr ⟨a, b, c, ⟨ha.1, ha'.1, ha.2.symm⟩,
    ⟨hb.1, hb'.1, hb.2.symm⟩, ⟨hc.1, hc'.1, hc.2.symm⟩, hab, hcab.1.symm, hcab.2.symm⟩).ne'

section Step

variable {σ : W → W → ℕ} {i : B}

private theorem covBy_of_isLeftDescent {x : W} (hx : cs.IsLeftDescent x i) :
    cs.MinimalCosetRepCovBy ∅ (s i * x) x :=
  minimalCosetRepCovBy_simple_mul_of_isLeftDescent (cs.isMinimalCosetRep_empty x) hx

/-- The squares through the cover `s i * w < w`, given the squares with shorter tops. -/
private theorem odd_of_simple_mul (hσ₀ : σ (s i * w) w = 0)
    (hσ : σ v w = 1 + σ (s i * v) v + σ (s i * v) (s i * w))
    (IH : ∀ x, ℓ x < ℓ w → IsOddAt cs σ x) (hu : cs.MinimalCosetRepCovBy ∅ u (s i * w))
    (huv : cs.MinimalCosetRepCovBy ∅ u v) (hvw : cs.MinimalCosetRepCovBy ∅ v w) :
    (σ u (s i * w) + σ (s i * w) w + (σ u v + σ v w)) % 2 = 1 := by
  have hne : v ≠ s i * w := by rintro rfl; omega
  have hlsw := hu.length_add_one_eq
  have hlu := huv.length_add_one_eq
  have hlv := hvw.length_add_one_eq
  have hi : cs.IsLeftDescent w i := cs.isLeftDescent_iff.mpr (by omega)
  have hvi := hvw.isLeftDescent_of_ne hi hne
  rw [hσ₀, hσ]
  rcases eq_or_ne u (s i * v) with rfl | hu'
  · omega
  by_cases hui : cs.IsLeftDescent u i
  · -- the squares over `s i * u` with tops `v` and `s i * w` share the cover `s i * u < s i * v`
    have hsu := covBy_of_isLeftDescent hui
    have hsuv := huv.simple_mul_of_isLeftDescent hui hvi
    have e₁ := IH v (by omega) hsu huv hsuv (covBy_of_isLeftDescent hvi) hu'
    have e₂ := IH (s i * w) (by omega) hsu hu hsuv (hvw.simple_mul_of_isLeftDescent hvi hi) hu'
    omega
  · -- otherwise `s i * u` is a third element between `u` and `w`
    have huw := huv.bruhatLE.trans hvw.bruhatLE
    have hlsu := cs.not_isLeftDescent_iff.mp hui
    have hsu : cs.MinimalCosetRepCovBy ∅ u (s i * u) := minimalCosetRepCovBy_empty_iff.mpr
      ⟨(cs.bruhatStep_simple_mul i (by omega)).bruhatLE, hlsu.symm⟩
    have hsw : cs.MinimalCosetRepCovBy ∅ (s i * u) w := minimalCosetRepCovBy_empty_iff.mpr
      ⟨huw.simple_mul_of_isLeftDescent i hi, by omega⟩
    rcases eq_or_eq_of_covBy hu (covBy_of_isLeftDescent hi) huv hvw hne.symm hsu hsw with h | h
    · have := congrArg cs.length (mul_left_cancel h)
      omega
    · exact absurd (by rw [← h, cs.simple_mul_simple_cancel_left]) hu'

/-- The squares that avoid the cover `s i * w < w`, given the squares with shorter tops. -/
private theorem odd_of_ne (hi : cs.IsLeftDescent w i) {v₁ v₂ : W}
    (hσ₁ : σ v₁ w = 1 + σ (s i * v₁) v₁ + σ (s i * v₁) (s i * w))
    (hσ₂ : σ v₂ w = 1 + σ (s i * v₂) v₂ + σ (s i * v₂) (s i * w))
    (IH : ∀ x, ℓ x < ℓ w → IsOddAt cs σ x) (h₁ : cs.MinimalCosetRepCovBy ∅ u v₁)
    (h₁' : cs.MinimalCosetRepCovBy ∅ v₁ w) (h₂ : cs.MinimalCosetRepCovBy ∅ u v₂)
    (h₂' : cs.MinimalCosetRepCovBy ∅ v₂ w) (hne : v₁ ≠ v₂) (hne₁ : v₁ ≠ s i * w)
    (hne₂ : v₂ ≠ s i * w) : (σ u v₁ + σ v₁ w + (σ u v₂ + σ v₂ w)) % 2 = 1 := by
  have hv₁ := h₁'.isLeftDescent_of_ne hi hne₁
  have hv₂ := h₂'.isLeftDescent_of_ne hi hne₂
  have hlv₁ := h₁'.length_add_one_eq
  have hlv₂ := h₂'.length_add_one_eq
  have hlw := (covBy_of_isLeftDescent hi).length_add_one_eq
  rw [hσ₁, hσ₂]
  by_cases hui : cs.IsLeftDescent u i
  · -- the cube from `s i * u` to `w` has three faces avoiding `w`, with tops `v₁`, `v₂`, `s i * w`
    have hne_simple_mul {v : W} (hv : cs.IsLeftDescent v i) : u ≠ s i * v := by
      rintro rfl
      exact cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hv hui
    have hsu := covBy_of_isLeftDescent hui
    have hs₁ := h₁.simple_mul_of_isLeftDescent hui hv₁
    have hs₂ := h₂.simple_mul_of_isLeftDescent hui hv₂
    have e₁ := IH v₁ (by omega) hsu h₁ hs₁ (covBy_of_isLeftDescent hv₁) (hne_simple_mul hv₁)
    have e₂ := IH v₂ (by omega) hsu h₂ hs₂ (covBy_of_isLeftDescent hv₂) (hne_simple_mul hv₂)
    have e₃ := IH (s i * w) (by omega) hs₁ (h₁'.simple_mul_of_isLeftDescent hv₁ hi) hs₂
      (h₂'.simple_mul_of_isLeftDescent hv₂ hi) fun h ↦ hne (mul_left_cancel h)
    omega
  · -- otherwise `s i * w` is a third element between `u` and `w`
    have huw := h₁.bruhatLE.trans h₁'.bruhatLE
    have hlu := h₁.length_add_one_eq
    have husw : cs.MinimalCosetRepCovBy ∅ u (s i * w) := minimalCosetRepCovBy_empty_iff.mpr
      ⟨huw.bruhatLE_simple_mul hui, by omega⟩
    rcases eq_or_eq_of_covBy h₁ h₁' h₂ h₂' hne husw (covBy_of_isLeftDescent hi) with h | h
    · exact absurd h.symm hne₁
    · exact absurd h.symm hne₂

end Step

private theorem isOddAt_signExp (w : W) : IsOddAt cs (signExp cs) w := by
  intro u v₁ v₂ h₁ h₁' h₂ h₂' hne
  have hw : w ≠ 1 := by
    rintro rfl
    simpa using h₁'.length_add_one_eq
  have hσ₀ := signExp_simple_mul_leftDescent (cs := cs) hw
  have hσ₁ := signExp_of_ne hw h₁'.length_add_one_eq
  have hσ₂ := signExp_of_ne hw h₂'.length_add_one_eq
  have IH : ∀ x, ℓ x < ℓ w → IsOddAt cs (signExp cs) x := fun x _ ↦ isOddAt_signExp x
  rcases eq_or_ne v₁ (s (leftDescent cs hw) * w) with rfl | hne₁
  · exact odd_of_simple_mul hσ₀ (hσ₂ hne.symm) IH h₁ h₂ h₂'
  rcases eq_or_ne v₂ (s (leftDescent cs hw) * w) with rfl | hne₂
  · rw [add_comm]
    exact odd_of_simple_mul hσ₀ (hσ₁ hne) IH h₂ h₁ h₁'
  exact odd_of_ne (isLeftDescent_leftDescent hw) (hσ₁ hne₁) (hσ₂ hne₂) IH h₁ h₁' h₂ h₂' hne hne₁
    hne₂
termination_by cs.length w

variable (cs) in
/-- **Every Coxeter system has a balanced sign**: there are signs `ε u v = ±1` on the covers of the
Bruhat order such that the four signs of every square of covers multiply to `-1`. -/
theorem exists_isBalancedSign : ∃ ε : W → W → ℤˣ, cs.IsBalancedSign ε := by
  refine ⟨fun u w ↦ (-1) ^ signExp cs u w, ⟨fun u v₁ v₂ w h₁ h₁' h₂ h₂' hv₁ hv₂ hw hne ↦ ?_⟩⟩
  simp only [← pow_add]
  refine (Nat.odd_iff.mpr (isOddAt_signExp w ?_ ?_ ?_ ?_ hne)).neg_one_pow <;>
    rw [minimalCosetRepCovBy_empty_iff] <;> constructor <;> first | assumption | omega

end CoxeterSystem
