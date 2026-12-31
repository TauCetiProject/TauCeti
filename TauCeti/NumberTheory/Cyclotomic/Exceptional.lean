/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.Irreducible

/-!
# Exceptional fields

A field `F` is *exceptional* if it has characteristic zero and the Galois groups of the
cyclotomic extensions `F(μ_{2^ν}) / F` are noncyclic for all large `ν`. Exceptionality decides
the dyadic part of the numbers `w_i(F)` attached to `F` in the computation of the higher K-groups
of fields.

Acting on the `2^ν`-th roots of unity, `Gal(F(μ_{2^ν}) / F)` is a subgroup of `(ZMod (2 ^ ν))ˣ`,
and such a subgroup is noncyclic exactly when it contains `-1` and has more than two elements
(`IsCyclotomicExtension.not_isCyclic_aut_two_pow_iff`). Noncyclicity at one level persists at all
higher levels, which map onto it, and forces characteristic zero, since cyclotomic Galois groups
are cyclic in positive characteristic. Over an exceptional field every two-power cyclotomic
extension has an automorphism inverting its roots of unity.

For example `ℚ` is exceptional, since `(ZMod (2 ^ ν))ˣ` is noncyclic for `ν ≥ 3`, but `ℚ(i)` is
not: exceptionality descends from an extension to its base, but does not pass to extensions. A
field containing a square root of `-1` or of `-2` is not exceptional. The criteria for number
fields (a real place, a totally real intersection with `ℚ(μ_{2^∞})`, an odd discriminant) are in
`TauCeti.NumberTheory.NumberField.Cyclotomic.Exceptional`.

## Main definitions

* `TauCeti.IsExceptional F`: the field `F` is exceptional.

## Main results

* `TauCeti.isExceptional_iff_eventually_not_isCyclic`: exceptionality may be tested on any models
  of the two-power cyclotomic extensions.
* `TauCeti.IsExceptional.of_not_isCyclic`: a field is exceptional once one two-power cyclotomic
  extension has noncyclic Galois group.
* `TauCeti.IsExceptional.exists_apply_eq_inv`: over an exceptional field, every two-power
  cyclotomic extension has an automorphism inverting the roots of unity.
* `TauCeti.IsExceptional.apply_eq_inv_of_ne_one`: over an exceptional field `F`, the nontrivial
  automorphism of `F(μ₄) / F` inverts the two-power roots of unity of `F(μ₄)`; in existence form,
  with its fixed field `F`, `TauCeti.IsExceptional.exists_apply_eq_inv_and_mem_range_of_apply_eq`.
* `TauCeti.IsExceptional.of_extension`: exceptionality descends from an extension to its base.
* `TauCeti.IsExceptional.of_irreducible_cyclotomic`, `TauCeti.IsExceptional.rat`: a field over
  which `Φ_{2^ν}` is irreducible for some `ν ≥ 3` is exceptional; so is `ℚ`.
* `TauCeti.IsExceptional.not_of_sqrt_neg_one_mem`, `TauCeti.IsExceptional.not_of_sqrt_neg_two_mem`,
  `TauCeti.IsExceptional.not_of_charP`: a field containing a square root of `-1` or of `-2`, or of
  positive characteristic, is not exceptional.
* `TauCeti.IsExceptional.exponent_aut`: over an exceptional field `F`, the Galois group of
  `F(μ_{2^ν}) / F` has exponent `[F(μ_{2^ν}) : F(μ₄)]`, half its order, for all large `ν`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, §2, the definition following
  Example 2.2.2.
-/

public section

open Filter Polynomial

namespace TauCeti

/-- A field `F` is *exceptional* if it has characteristic zero and the Galois group of the
`2 ^ ν`-th cyclotomic extension of `F` is noncyclic for all large `ν`. -/
structure IsExceptional (F : Type*) [Field F] : Prop where
  /-- An exceptional field has characteristic zero. -/
  charZero : CharZero F
  /-- The Galois groups of the two-power cyclotomic extensions are eventually noncyclic. -/
  eventually_not_isCyclic : ∀ᶠ ν in atTop, ¬ IsCyclic Gal(CyclotomicField (2 ^ ν) F/F)

variable {F : Type*} [Field F]

namespace IsExceptional

/-- **Noncyclicity at one level suffices.** A field is exceptional as soon as the Galois group of
one of its two-power cyclotomic extensions is noncyclic. Its characteristic is then zero, since
cyclotomic Galois groups are cyclic in positive characteristic. -/
theorem of_not_isCyclic (ν : ℕ) (L : Type*) [Field L] [Algebra F L]
    [IsCyclotomicExtension {2 ^ ν} F L] (h : ¬ IsCyclic Gal(L/F)) : IsExceptional F := by
  have := IsCyclotomicExtension.charZero_of_not_isCyclic_aut F (n := 2 ^ ν) L h
  refine ⟨this, eventually_atTop.2 ⟨ν, fun μ hμ hcyc ↦ h ?_⟩⟩
  exact IsCyclotomicExtension.isCyclic_aut_of_dvd F (pow_dvd_pow 2 hμ)
    (CyclotomicField (2 ^ μ) F) L

end IsExceptional

/-- Exceptionality may be tested on any family of models of the two-power cyclotomic extensions
of a field. -/
theorem isExceptional_iff_eventually_not_isCyclic (L : ℕ → Type*) [∀ ν, Field (L ν)]
    [∀ ν, Algebra F (L ν)] [∀ ν, IsCyclotomicExtension {2 ^ ν} F (L ν)] :
    IsExceptional F ↔ ∀ᶠ ν in atTop, ¬ IsCyclic Gal(L ν/F) := by
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · have := hF.charZero
    refine hF.eventually_not_isCyclic.mono fun ν hν hcyc ↦ hν ?_
    exact (AlgEquiv.autCongr (IsCyclotomicExtension.algEquiv {2 ^ ν} F (L ν) _)).isCyclic.1 hcyc
  · obtain ⟨ν, hν⟩ := hF.exists
    exact .of_not_isCyclic ν (L ν) hν

namespace IsExceptional

/-- **Inversion at every level.** Over an exceptional field, every `2 ^ ν`-th cyclotomic extension
has an automorphism inverting the `2 ^ ν`-th roots of unity: `-1` lies in the image of its Galois
group in `(ZMod (2 ^ ν))ˣ`. -/
theorem exists_apply_eq_inv (h : IsExceptional F) (ν : ℕ) (L : Type*) [Field L] [Algebra F L]
    [IsCyclotomicExtension {2 ^ ν} F L] :
    ∃ σ : Gal(L/F), ∀ x : L, x ^ 2 ^ ν = 1 → σ x = x⁻¹ := by
  have := h.charZero
  obtain ⟨μ, hμ, hνμ⟩ := (h.eventually_not_isCyclic.and (eventually_ge_atTop ν)).exists
  exact IsCyclotomicExtension.exists_apply_eq_inv_of_dvd F (pow_dvd_pow 2 hνμ) _ L
    ((IsCyclotomicExtension.not_isCyclic_aut_two_pow_iff F _).1 hμ).1

/-- **Exceptionality descends to the base.** If an extension `E` of `F` is exceptional, so is
`F`. The converse fails: `ℚ` is exceptional but `ℚ(i)` is not. -/
theorem of_extension {E : Type*} [Field E] [Algebra F E] (h : IsExceptional E) :
    IsExceptional F := by
  have := h.charZero
  have : CharZero F := (algebraMap F E).charZero
  refine ⟨this, h.eventually_not_isCyclic.mono fun ν hν hF ↦ hν ?_⟩
  exact IsCyclotomicExtension.isCyclic_aut_of_isCyclic_aut (n := 2 ^ ν) F E _
    (CyclotomicField (2 ^ ν) F)

/-- A field over which the cyclotomic polynomial `Φ_{2^ν}` is irreducible for some `ν ≥ 3` is
exceptional: the Galois group of `F(μ_{2^ν}) / F` is then the noncyclic group `(ZMod (2 ^ ν))ˣ`. -/
theorem of_irreducible_cyclotomic {ν : ℕ} (hν : 3 ≤ ν) (h : Irreducible (cyclotomic (2 ^ ν) F)) :
    IsExceptional F := by
  -- In characteristic two, `Φ_{2^ν} = (X - 1) ^ (2 ^ ν - 2 ^ (ν - 1))` is not irreducible.
  have : NeZero ((2 ^ ν : ℕ) : F) := by
    refine ⟨fun h2 ↦ ?_⟩
    have h2' : (2 : F) ^ ν = 0 := by exact_mod_cast h2
    have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
      ((pow_eq_zero_iff (by omega : ν ≠ 0)).1 h2')
    rw [← mul_one (2 ^ ν), cyclotomic_mul_prime_pow_eq F (p := 2) (m := 1) (by norm_num)
      (by omega : 0 < ν), cyclotomic_one] at h
    refine not_irreducible_pow ?_ h
    have := Nat.one_lt_two_pow (show ν - 1 ≠ 0 by omega)
    rw [show ν = ν - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
    omega
  refine of_not_isCyclic ν (CyclotomicField (2 ^ ν) F) fun hcyc ↦ ?_
  have := (IsCyclotomicExtension.autEquivPow (CyclotomicField (2 ^ ν) F) h).isCyclic.1 hcyc
  rw [ZMod.isCyclic_units_two_pow_iff] at this
  omega

/-- **`ℚ` is exceptional**, since `(ZMod 8)ˣ` is noncyclic. -/
theorem rat : IsExceptional ℚ :=
  of_irreducible_cyclotomic (ν := 3) le_rfl (cyclotomic.irreducible_rat (by norm_num))

/-- **A field containing a square root of `-1` is not exceptional**: an automorphism of
`F(μ₄) / F` fixes a fourth root of unity of `F`, so it does not invert it. -/
theorem not_of_sqrt_neg_one_mem (h : IsSquare (-1 : F)) : ¬ IsExceptional F := by
  intro hF
  have := hF.charZero
  obtain ⟨s, hs⟩ := h
  let L := CyclotomicField (2 ^ 2) F
  obtain ⟨σ, hσ⟩ := hF.exists_apply_eq_inv 2 L
  -- The image `x` of `s` in `L` is a fourth root of unity fixed by `σ`, so `x = x⁻¹`.
  have hx : algebraMap F L s ^ 2 ^ 2 = 1 := by
    rw [← map_pow, show s ^ 2 ^ 2 = (s * s) ^ 2 by ring, ← hs, neg_one_sq, map_one]
  have hx0 : algebraMap F L s ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have h1 : algebraMap F L (s * s) = algebraMap F L 1 := by
    rw [map_one, map_mul, ← mul_inv_cancel₀ hx0, ← hσ _ hx, AlgEquiv.commutes]
  have h1 := (algebraMap F L).injective h1
  rw [← hs] at h1
  norm_num at h1

/-- **A field containing a square root of `-2` is not exceptional**: an automorphism of
`F(μ₈) / F` inverting the eighth roots of unity negates the square root `ζ + ζ ^ 3` of `-2`. -/
theorem not_of_sqrt_neg_two_mem (h : IsSquare (-2 : F)) : ¬ IsExceptional F := by
  intro hF
  have := hF.charZero
  obtain ⟨s, hs⟩ := h
  let L := CyclotomicField (2 ^ 3) F
  obtain ⟨σ, hσ⟩ := hF.exists_apply_eq_inv 3 L
  set ζ := IsCyclotomicExtension.zeta (2 ^ 3) F L
  have hζ := IsCyclotomicExtension.zeta_spec (2 ^ 3) F L
  have hζ4 : ζ ^ 4 = -1 :=
    (hζ.pow (by norm_num) (by norm_num : 2 ^ 3 = 4 * 2)).eq_neg_one_of_two_right
  -- `t = ζ + ζ ^ 3` is a square root of `-2` negated by `σ`.
  have ht : (ζ + ζ ^ 3) ^ 2 = algebraMap F L s ^ 2 := by
    rw [← map_pow, sq s, ← hs, map_neg, map_ofNat]
    linear_combination (ζ ^ 2 + 2) * hζ4
  have hσt : σ (ζ + ζ ^ 3) = -(ζ + ζ ^ 3) := by
    have hinv : ζ⁻¹ = -ζ ^ 3 := inv_eq_of_mul_eq_one_right (by linear_combination -hζ4)
    rw [map_add, map_pow, hσ ζ hζ.pow_eq_one, hinv]
    linear_combination (-ζ * (ζ ^ 4 - 1)) * hζ4
  -- As `t = ± s` with `s ∈ F`, also `σ t = t`, so `t = 0`, which is not a square root of `-2`.
  have hfix : σ (ζ + ζ ^ 3) = ζ + ζ ^ 3 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht with h' | h'
    · rw [h', AlgEquiv.commutes]
    · rw [h', map_neg, AlgEquiv.commutes]
  have h0 : ζ + ζ ^ 3 = 0 :=
    (mul_eq_zero.1 (by linear_combination hσt - hfix : (2 : L) * (ζ + ζ ^ 3) = 0)).resolve_left
      two_ne_zero
  rw [h0, zero_pow two_ne_zero, eq_comm, pow_eq_zero_iff two_ne_zero, map_eq_zero] at ht
  rw [ht, mul_zero] at hs
  norm_num at hs

/-- **The involution of `F(μ₄)`.** Over an exceptional field `F`, let `E` be a fourth cyclotomic
extension of `F`. As `-1` is not a square in `F`, the extension `E / F` has degree two, and its
nontrivial automorphism `ρ` inverts every two-power root of unity of `E`.

The roots of unity of `E` can have larger two-power order than four: for `F = ℚ(√2)`,
`E = ℚ(μ₈)`, and `ρ` inverts all of its eighth roots of unity. -/
theorem apply_eq_inv_of_ne_one (h : IsExceptional F) {E : Type*} [Field E] [Algebra F E]
    [IsCyclotomicExtension {4} F E] {ρ : Gal(E/F)} (hρ : ρ ≠ 1) {ν : ℕ} {ζ : E}
    (hζ : ζ ^ 2 ^ ν = 1) : ρ ζ = ζ⁻¹ := by
  have := h.charZero
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  -- Restrict an automorphism of `L = E(μ_{2 ^ (ν + 2)}) = F(μ_{2 ^ (ν + 2)})` inverting its
  -- `2 ^ (ν + 2)`-th roots of unity.
  let L := CyclotomicField (2 ^ (ν + 2)) E
  have : IsCyclotomicExtension {2 ^ (ν + 2)} F L :=
    IsCyclotomicExtension.trans_of_dvd (k := 4) (Dvd.intro_left (2 ^ ν) (by ring)) (by positivity)
      F E L
  obtain ⟨σ, hσ⟩ := h.exists_apply_eq_inv (ν + 2) L
  have : IsGalois F E := IsCyclotomicExtension.isGalois {4} F E
  let σ' := σ.restrictNormal E
  have hσ' : ∀ ζ : E, ζ ^ 2 ^ (ν + 2) = 1 → σ' ζ = ζ⁻¹ := fun ζ hζ ↦
    (algebraMap E L).injective <| by
      rw [AlgEquiv.restrictNormal_commutes, hσ _ (by rw [← map_pow, hζ, map_one]), map_inv₀]
  -- `σ'` inverts a primitive fourth root of unity, so it is the nontrivial automorphism `ρ` of the
  -- quadratic extension `E / F`.
  have hζ4 := IsCyclotomicExtension.zeta_spec 4 F E
  have hσ'1 : σ' ≠ 1 := by
    intro h1
    have h4 := hσ' _ ((hζ4.pow_eq_one_iff_dvd _).2 (Dvd.intro_left (2 ^ ν) (by ring)))
    rw [h1, AlgEquiv.one_apply] at h4
    refine hζ4.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num) ?_
    rw [sq]
    nth_rw 2 [h4]
    exact mul_inv_cancel₀ (hζ4.ne_zero (by norm_num))
  have : Algebra.IsQuadraticExtension F E :=
    ⟨IsCyclotomicExtension.finrank_four_eq_two (fun hs ↦ not_of_sqrt_neg_one_mem hs h) E⟩
  rw [(Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F E hσ'1 ρ).resolve_left hρ]
  exact hσ' ζ (by rw [pow_add, pow_mul, hζ, one_pow])

/-- **The involution of `F(μ₄)`, existence form.** Over an exceptional field `F`, a fourth
cyclotomic extension `E` of `F` has an automorphism `ρ` that inverts every two-power root of unity
of `E` and whose fixed points lie in `F`: the nontrivial automorphism of the quadratic extension
`E / F` (`apply_eq_inv_of_ne_one`). -/
theorem exists_apply_eq_inv_and_mem_range_of_apply_eq (h : IsExceptional F) (E : Type*)
    [Field E] [Algebra F E] [IsCyclotomicExtension {4} F E] :
    ∃ ρ : Gal(E/F), (∀ (ν : ℕ) (ζ : E), ζ ^ 2 ^ ν = 1 → ρ ζ = ζ⁻¹) ∧
      ∀ z : E, ρ z = z → z ∈ Set.range (algebraMap F E) := by
  have := h.charZero
  have : IsGalois F E := IsCyclotomicExtension.isGalois {4} F E
  have : Algebra.IsQuadraticExtension F E :=
    ⟨IsCyclotomicExtension.finrank_four_eq_two (fun hs ↦ not_of_sqrt_neg_one_mem hs h) E⟩
  obtain ⟨ρ, hρ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one F E
  exact ⟨ρ, fun _ _ hζ ↦ h.apply_eq_inv_of_ne_one hρ hζ,
    fun _ hz ↦ (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F E hρ).2 hz⟩

open scoped IsMulCommutative in
/-- **The exponents of the two-power cyclotomic Galois groups of an exceptional field.** Let `F` be
exceptional and `E` a fourth cyclotomic extension of `F`, with a primitive `2 ^ a`-th but no
primitive `2 ^ (a + 1)`-th root of unity. For `ν > a`, the Galois group of a `2 ^ ν`-th cyclotomic
extension `L` of `F` has exponent `2 ^ (ν - a) = [L : E]`, half its order. -/
theorem exponent_aut (h : IsExceptional F) (E : Type*) [Field E] [Algebra F E]
    [IsCyclotomicExtension {4} F E] {a : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ (2 ^ a))
    (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (2 ^ (a + 1))) {ν : ℕ} (hν : a < ν)
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {2 ^ ν} F L] :
    Monoid.exponent Gal(L/F) = 2 ^ (ν - a) := by
  have := h.charZero
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : IsCyclotomicExtension {2 ^ 2} F E := by rwa [show 2 ^ 2 = 4 by norm_num]
  have ha : 2 ≤ a := IsCyclotomicExtension.two_le_of_forall_not_isPrimitiveRoot F hmax
  have : IsAbelianGalois F L := IsCyclotomicExtension.isAbelianGalois {2 ^ ν} F L
  have : FiniteDimensional F L := IsCyclotomicExtension.finiteDimensional {2 ^ ν} F L
  have hcard : Nat.card Gal(L/F) = 2 ^ (ν - a + 1) := by
    rw [IsGalois.card_aut_eq_finrank, pow_succ',
      IsCyclotomicExtension.finrank_prime_pow_eq_finrank_mul_pow_sub (ν := ν) Nat.prime_two
        two_ne_zero (by norm_num) (by omega) hζ hmax L,
      IsCyclotomicExtension.finrank_four_eq_two (fun hs ↦ not_of_sqrt_neg_one_mem hs h) E]
  -- The exponent is a power `2 ^ k` with `k ≤ ν - a`, as the group is not cyclic.
  have hcyc : ¬ IsCyclic Gal(L/F) := by
    refine (IsCyclotomicExtension.not_isCyclic_aut_two_pow_iff F L).2
      ⟨h.exists_apply_eq_inv ν L, ?_⟩
    rw [hcard]
    exact (by norm_num : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨k, hk, hexp⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
    (hcard ▸ Group.exponent_dvd_nat_card (G := Gal(L/F)))
  have hne : k ≠ ν - a + 1 := by
    rintro rfl
    exact hcyc (IsCyclic.iff_exponent_eq_card.2 (hexp.trans hcard.symm))
  -- It is divisible by the order `2 ^ (ν - a)` of the cyclic Galois group over `E`.
  let M := CyclotomicField (2 ^ ν) E
  have : FiniteDimensional E M := IsCyclotomicExtension.finiteDimensional {2 ^ ν} E M
  have : IsGalois E M := IsCyclotomicExtension.isGalois {2 ^ ν} E M
  have hcycE : IsCyclic Gal(M/E) := not_imp_comm.1 (of_not_isCyclic ν M) <|
    not_of_sqrt_neg_one_mem (IsCyclotomicExtension.isSquare_neg_one F E)
  obtain ⟨r, hr⟩ := IsCyclotomicExtension.exists_injective_monoidHom_aut (n := 2 ^ ν) F E M L
  have hdvd := Monoid.exponent_dvd_of_monoidHom r hr
  rw [IsCyclic.exponent_eq_card, IsGalois.card_aut_eq_finrank, hexp,
    IsCyclotomicExtension.finrank_prime_pow_eq_pow_sub (ν := ν) Nat.prime_two hζ (by omega)
      (by omega) hmax M,
    Nat.pow_dvd_pow_iff_le_right one_lt_two] at hdvd
  rw [hexp, le_antisymm (by omega) hdvd]

/-- **A field of positive characteristic is not exceptional.** -/
theorem not_of_charP (p : ℕ) [CharP F p] (hp : p ≠ 0) : ¬ IsExceptional F := fun hF ↦
  have := hF.charZero
  hp (CharP.eq F ‹_› (CharP.ofCharZero F))

end IsExceptional

end TauCeti
