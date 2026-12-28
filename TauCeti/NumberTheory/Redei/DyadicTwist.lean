/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Redei.Ramification
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.Data.Rat.PrimitiveDenominator
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.NumberTheory.Multiquadratic.Dyadic.Inertia
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.InfiniteGalois
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Dyadic twists of conic fields

Let `a, b ≠ 1` be squarefree integers with `b ≡ 1 mod 4`, let `(x, y, z) ≠ 0` be a rational point of
the conic `x² - a y² - b z² = 0`, and for a rational number `t ≠ 0` let `F_t` be the conic field of
`(a, b)` at `(tx, ty, tz)`, that is `ℚ(√a, √b, √(tβ))` with `β = x + y √a`
(`TauCeti.IsConicFieldOf`). This file determines for which of the twists `t ∈ {1, -1, 2, -2}` the
extension `ℚ(√(ab)) ⊆ F_t` is unramified over `2` (`TauCeti.IsUnramifiedOverQuadAt`). Since twisting
by an integer that is `1 mod 4`, or by a square, does not change ramification over `2`, these are
all the twists that matter.

* If `a ≡ 1 mod 4`, it is unramified for exactly one `t ∈ {1, -1, 2, -2}`.
* If `a ≢ 1 mod 4` and `b ≡ 1 mod 8`, it is unramified for exactly two `t ∈ {1, -1, 2, -2}`.
* If `a ≢ 1 mod 4` and `b ≡ 5 mod 8`, then `a ≡ 3 mod 4`, and it is ramified for every `t`.

The proofs use the inertia group `I` of a prime above `2` in a number field `Ω ⊇ F` that is Galois
over `ℚ`, and no completions. As `b ≡ 1 mod 4`, the group `I` fixes `√b`, and `F` is unramified over
`ℚ(√(ab))` at `2` exactly when every element of `I` that fixes `√a` also fixes `√β`
(`TauCeti.IsConicFieldOf.isUnramifiedOverQuadAt_two_iff_forall_mem_inertia`).

* *Comparing twists.* If this holds for `β`, it holds for `tβ` exactly when the elements of `I`
  fixing `√a` fix `√t`, which is a congruence on `a` and `t`.
* *Existence.* For a point with integral coordinates that are not all even, a congruence argument
  modulo `8` finds `c ∈ ℚ(√a)` with `± c² β = A + B √a` or `± 2 c² β = A + B √a`, where `A` and `B`
  are integers with `A + B √a ≡ 1` modulo `4`. Such an element has its square root fixed by the
  elements of `I` that fix `√a`.
* *Nonexistence.* If `a ≢ 1 mod 4` and `b ≡ 5 mod 8`, some `σ ∈ I` negates `√a`, and some element
  `φ` of the decomposition group fixes `√a` and negates `√b`. If `F` were unramified over
  `ℚ(√(ab))` at `2`, then `σ` and `φ σ φ⁻¹` would agree on `√β`, which contradicts
  `√β · σ(√β) = ± z √b`.

## Main results

* `TauCeti.IsConicFieldOf.isUnramifiedOverQuadAt_two_iff_forall_mem_inertia`: the criterion in terms
  of inertia above.
* `TauCeti.IsConicFieldOf.isUnramifiedOverQuadAt_two_twist_iff`: which twists of a conic field that
  is unramified over `ℚ(√(ab))` at `2` are again unramified, in terms of the squarefree part of `t`.
* `TauCeti.exists_forall_isUnramifiedOverQuadAt_two_of_mod_four_eq_one` and
  `TauCeti.exists_forall_isUnramifiedOverQuadAt_two_of_mod_eight_eq_one`: a twist by some
  `t ∈ {1, -1, 2, -2}` is unramified.
* `TauCeti.existsUnique_isUnramifiedOverQuadAt_two_twist`: there is exactly one such `t` if
  `a ≡ 1 mod 4`.
* `TauCeti.ncard_isUnramifiedOverQuadAt_two_twist_eq_two`: there are exactly two such `t` if
  `a ≢ 1 mod 4` and `b ≡ 1 mod 8`.
* `TauCeti.IsConicFieldOf.mod_four_eq_three` and
  `TauCeti.IsConicFieldOf.not_isUnramifiedOverQuadAt_two`: the case `a ≢ 1 mod 4`, `b ≡ 5 mod 8`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Proposition 7.3;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open Ideal IntermediateField NumberField
open scoped Pointwise

namespace TauCeti

universe u

/-! ### Unramifiedness over `2` in terms of inertia -/

section Inertia

variable {F : Type*} [Field F] [NumberField F] {a b : ℤ}

omit [NumberField F] in
/-- For squarefree `a` and `b ≡ 1 mod 4`, the prime `2` ramifies in `ℚ(√(ab))` exactly when it
ramifies in `ℚ(√a)`. So a field `F` is unramified over `ℚ(√(ab))` at `2` exactly when it is
unramified over `ℚ(√a)` at `2`. -/
theorem isUnramifiedOverQuadAt_two_squarefreePart_mul_iff (ha : Squarefree a) (hb : b % 4 = 1) :
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2 ↔ IsUnramifiedOverQuadAt a F 2 := by
  obtain ⟨c, -, hc⟩ := Rat.exists_intCast_eq_squarefreePart_mul_sq (a * b)
  obtain ⟨m, rfl⟩ : ∃ m, b = 4 * m + 1 := ⟨b / 4, by omega⟩
  have hab : a * (4 * m + 1) = 4 * (a * m) + a := by ring
  have h4 := TauCeti.Int.not_four_dvd_of_squarefree ha
  have hs := TauCeti.Int.emod_eight_eq_of_eq_mul_sq_of_not_four_dvd hc (by omega)
  rw [Int.cast_mul] at hs
  set s := ((a : ℚ) * (4 * m + 1 : ℤ)).squarefreePart
  have hiff : (2 : ℤ) ∣ Multiquadratic.fundamentalDiscriminant s ↔
      (2 : ℤ) ∣ Multiquadratic.fundamentalDiscriminant a := by
    rw [← not_iff_not, Multiquadratic.two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one,
      Multiquadratic.two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one]
    omega
  simp only [isUnramifiedOverQuadAt_iff, Nat.cast_ofNat, hiff]

/-- Let `F = ℚ(√a, √b, r)` be Galois over `ℚ`, with `a` squarefree and `b ≡ 1 mod 4`. Then `F` is
unramified over `ℚ(√a)` at `2` exactly when the elements of an inertia group above `2` that fix `√a`
fix `r`. -/
private theorem isUnramifiedOverQuadAt_two_iff_of_adjoin_eq_top [IsGalois ℚ F] (ha : Squarefree a)
    (hb : b % 4 = 1) {sa sb r : F} (hsa : sa ^ 2 = algebraMap ℚ F a)
    (hsb : sb ^ 2 = algebraMap ℚ F b) (htop : adjoin ℚ {sa, sb, r} = ⊤)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver (span {(2 : ℤ)})] :
    IsUnramifiedOverQuadAt a F 2 ↔ ∀ σ ∈ Q.inertia (F ≃ₐ[ℚ] F), σ sa = sa → σ r = r := by
  have hgen : (AdjoinSimple.gen ℚ sa) ^ 2 = algebraMap ℤ ℚ⟮sa⟯ a :=
    AdjoinSimple.gen_pow_eq_algebraMap_iff.mpr (by simpa using hsa)
  have : Q.LiesOver (span {((2 : ℕ) : ℤ)}) := by simpa
  -- The ramification index over `ℚ(√a)` is the order of the inertia group in `Gal(F/ℚ(√a))`.
  rw [isUnramifiedOverQuadAt_iff_ramificationIdx_eq_one ha hgen
      (_root_.IntermediateField.adjoin_adjoinSimple_gen_eq_top sa) Q,
    ← Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ⟮sa⟯) (F ≃ₐ[ℚ⟮sa⟯] F) Q, Subgroup.card_eq_one,
    Subgroup.eq_bot_iff_forall]
  constructor
  · intro h σ hσ hσa
    let τ : F ≃ₐ[ℚ⟮sa⟯] F := fixingSubgroupEquiv _ ⟨σ, by simpa using hσa⟩
    have hτ : τ = 1 := h τ hσ
    exact congr($hτ r)
  · intro h τ hτ
    have hτ' : τ.restrictScalars ℚ ∈ Q.inertia (F ≃ₐ[ℚ] F) := hτ
    have hτa : τ sa = sa := τ.commutes (AdjoinSimple.gen ℚ sa)
    have h1 : τ.restrictScalars ℚ = 1 := by
      refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htop ?_
      rintro s (rfl | rfl | rfl)
      · exact hτa
      · exact Multiquadratic.apply_eq_self_of_mem_inertia_of_mod_four_eq_one
          (by simpa using hsb) hb Q hτ'
      · exact h _ hτ' hτa
    ext s
    exact congr($h1 s)

namespace IsConicFieldOf

variable {x y z : ℚ}

/-- **Unramifiedness over `2` in terms of inertia.** Let `F` be a conic field of `(a, b)` at
`(x, y, z)`, with `a ≠ 1` squarefree and `b ≡ 1 mod 4`, embedded in a number field `Ω` that is
Galois over `ℚ`, and let `sa, r ∈ Ω` satisfy `sa² = a` and `r² = x + y sa`. Then `F` is unramified
over `ℚ(√(ab))` at `2` exactly when every element of the inertia group of a prime of `Ω` above `2`
that fixes `sa` also fixes `r`. -/
theorem isUnramifiedOverQuadAt_two_iff_forall_mem_inertia {Ω : Type*} [Field Ω] [NumberField Ω]
    [IsGalois ℚ Ω] (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (ha1 : a ≠ 1)
    (hb : b % 4 = 1) (i : F →ₐ[ℚ] Ω) {sa r : Ω} (hsa : sa ^ 2 = algebraMap ℚ Ω a)
    (hr : r ^ 2 = algebraMap ℚ Ω x + algebraMap ℚ Ω y * sa)
    (Q : Ideal (𝓞 Ω)) [Q.IsPrime] [Q.LiesOver (span {(2 : ℤ)})] :
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2 ↔
      ∀ σ ∈ Q.inertia (Ω ≃ₐ[ℚ] Ω), σ sa = sa → σ r = r := by
  let _ : Algebra F Ω := i.toRingHom.toAlgebra
  have : IsScalarTower ℚ F Ω := .of_algebraMap_eq' i.comp_algebraMap.symm
  have := h.isGalois
  have hns : ¬IsSquare (a : ℚ) := by simpa [ha.isSquare_intCast_rat_iff_eq_one]
  -- `sa` and, up to sign, `r` come from `F`.
  obtain ⟨-, -, sa', sb, -, hsa', hsb, -⟩ := isConicFieldOf_iff.mp h
  obtain ⟨sa₀, hsa₀, rfl⟩ : ∃ sa₀ : F, sa₀ ^ 2 = algebraMap ℚ F a ∧ algebraMap F Ω sa₀ = sa := by
    have h1 : algebraMap F Ω sa' ^ 2 = sa ^ 2 := by
      rw [← map_pow, hsa', hsa, ← IsScalarTower.algebraMap_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h1 | h1
    · exact ⟨sa', hsa', h1⟩
    · exact ⟨-sa', by rw [neg_sq, hsa'], by rw [map_neg, h1, neg_neg]⟩
  obtain ⟨r₀, hr₀, htop⟩ := h.exists_sq_eq_and_adjoin_eq_top hns hsa₀ hsb
  have hrr : r = algebraMap F Ω r₀ ∨ r = -algebraMap F Ω r₀ := by
    refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
    rw [hr, ← map_pow, hr₀, map_add, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  -- The inertia group in `Gal(F/ℚ)` is the image of the one in `Gal(Ω/ℚ)`.
  have : (Q.under (𝓞 F)).LiesOver (span {(2 : ℤ)}) := LiesOver.tower_bot Q _ _
  rw [isUnramifiedOverQuadAt_two_squarefreePart_mul_iff ha hb,
    isUnramifiedOverQuadAt_two_iff_of_adjoin_eq_top ha hb hsa₀ hsb htop (Q.under (𝓞 F)),
    ← map_inertia_restrictNormalHom Q]
  simp only [Subgroup.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun σ _ ↦ ?_
  have hres (s : F) : AlgEquiv.restrictNormalHom F σ s = s ↔
      σ (algebraMap F Ω s) = algebraMap F Ω s := by
    rw [← (algebraMap F Ω).injective.eq_iff]
    exact Eq.congr_left (AlgEquiv.restrictNormal_commutes σ F s)
  rw [hres, hres]
  rcases hrr with rfl | rfl <;> simp

/-! ### Comparing twists -/

/-- Two number fields embed in a number field that is Galois over `ℚ`. -/
private theorem exists_isGalois_numberField (F : Type u) [Field F] [NumberField F] (F' : Type*)
    [Field F'] [NumberField F'] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : NumberField Ω) (_ : IsGalois ℚ Ω),
      Nonempty (F →ₐ[ℚ] Ω) ∧ Nonempty (F' →ₐ[ℚ] Ω) := by
  obtain ⟨Ω, _, hΩ, _, _, _, hG, _, ⟨j⟩⟩ := exists_isGalois_tower ℚ F F'
  have : NumberField Ω := .of_module_finite ℚ Ω
  -- The structure of a `ℚ`-algebra on `Ω` is unique.
  have h : (DivisionRing.toRatAlgebra : Algebra ℚ Ω) = hΩ := Subsingleton.elim _ _
  refine ⟨Ω, _, this, ?_⟩
  rw [h]
  exact ⟨hG, ⟨IsScalarTower.toAlgHom ℚ F Ω⟩, ⟨j⟩⟩

/-- **Dyadic twists of an unramified conic field.** Let `a ≠ 1` be squarefree and `b ≡ 1 mod 4`, let
`F` be a conic field of `(a, b)` that is unramified over `ℚ(√(ab))` at `2`, and let `F'` be its
twist by a rational number `t ≠ 0` with squarefree part `d`. Then `F'` is unramified over `ℚ(√(ab))`
at `2` exactly when `d ≡ 1 mod 4`, or `a ≡ d ≡ 3 mod 4`, or `d` is even and `d ≡ a mod 8`. -/
theorem isUnramifiedOverQuadAt_two_twist_iff (h : IsConicFieldOf (a : ℚ) b x y z F)
    (ha : Squarefree a) (ha1 : a ≠ 1) (hb : b % 4 = 1)
    (hF : IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2) {t : ℚ} (ht : t ≠ 0)
    {F' : Type*} [Field F'] [NumberField F']
    (h' : IsConicFieldOf (a : ℚ) b (t * x) (t * y) (t * z) F') :
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F' 2 ↔
      t.squarefreePart % 4 = 1 ∨ (a % 4 = 3 ∧ t.squarefreePart % 4 = 3) ∨
        (t.squarefreePart % 2 = 0 ∧ t.squarefreePart % 8 = a % 8) := by
  obtain ⟨Ω, _, _, _, ⟨i⟩, ⟨j⟩⟩ := exists_isGalois_numberField F F'
  have hns : ¬IsSquare (a : ℚ) := by simpa [ha.isSquare_intCast_rat_iff_eq_one]
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  obtain ⟨-, hpt, sa, -, r, hsa, -, hr, -⟩ := isConicFieldOf_iff.mp h
  obtain ⟨-, -, sa', sb', -, hsa', hsb', -⟩ := isConicFieldOf_iff.mp h'
  have hisa : i sa ^ 2 = algebraMap ℚ Ω a := by rw [← map_pow, hsa, i.commutes]
  have hir : i r ^ 2 = algebraMap ℚ Ω x + algebraMap ℚ Ω y * i sa := by
    rw [← map_pow, hr, map_add, map_mul, i.commutes, i.commutes]
  have hr0 : i r ≠ 0 := fun h0 ↦ algebraMap_add_algebraMap_mul_ne_zero_of_sq_eq hisa hns
    hb0 (h.z_ne_zero hns) hpt (by rw [← hir, h0, zero_pow two_ne_zero])
  -- A square root `ρ` of `t (x + y √a)` coming from `F'`, for the same choice of `√a`.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ω, ρ ^ 2 = algebraMap ℚ Ω (t * x) + algebraMap ℚ Ω (t * y) * i sa := by
    have key {s : F'} (hs : s ^ 2 = algebraMap ℚ F' a) (hjs : j s = i sa) :
        ∃ ρ : Ω, ρ ^ 2 = algebraMap ℚ Ω (t * x) + algebraMap ℚ Ω (t * y) * i sa := by
      obtain ⟨r', hr', -⟩ := h'.exists_sq_eq_and_adjoin_eq_top hns hs hsb'
      exact ⟨j r', by rw [← map_pow, hr', ← hjs, map_add, map_mul j, j.commutes, j.commutes]⟩
    have h1 : j sa' ^ 2 = i sa ^ 2 := by rw [← map_pow, hsa', hisa, j.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h1 | h1
    · exact key hsa' h1
    · exact key (s := -sa') (by rw [neg_sq, hsa']) (by rw [map_neg, h1, neg_neg])
  -- `u = ρ / (c √β)` is a square root of the squarefree part of `t`.
  obtain ⟨c, hc, htc⟩ := Rat.exists_eq_squarefreePart_mul_sq ht
  have hc' : algebraMap ℚ Ω c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hu : (ρ / (algebraMap ℚ Ω c * i r)) ^ 2 = algebraMap ℤ Ω t.squarefreePart := by
    have htc' := congrArg (algebraMap ℚ Ω) htc
    rw [map_mul, map_pow, map_intCast] at htc'
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero hc' hr0)), hρ, mul_pow, hir, map_mul,
      map_mul, htc', algebraMap_int_eq, eq_intCast]
    ring
  obtain ⟨Q, _, -, _⟩ := NumberField.exists_prime_ne_zero_liesOver (K := Ω) 2 Nat.prime_two
  have : Q.LiesOver (span {(2 : ℤ)}) := by simpa
  have hF' := (h.isUnramifiedOverQuadAt_two_iff_forall_mem_inertia ha ha1 hb i hisa hir Q).mp hF
  rw [h'.isUnramifiedOverQuadAt_two_iff_forall_mem_inertia ha ha1 hb j hisa hρ Q,
    ← Multiquadratic.forall_mem_inertia_apply_eq_self_iff ha (Rat.squarefree_squarefreePart ht)
      (by simpa using hisa) hu Q]
  refine forall₃_congr fun σ hσ hσa ↦ ?_
  rw [map_div₀, map_mul, hF' σ hσ hσa, AlgEquiv.commutes, div_left_inj₀ (mul_ne_zero hc' hr0)]

/-! ### The case `b ≡ 5 mod 8` -/

/-- An element of the decomposition group above `2` that fixes `√a` and negates `√b`, for
`a ≡ 2, 3 mod 4` and `b ≡ 5 mod 8`. -/
private theorem exists_mem_stabilizer_apply_eq [IsGalois ℚ F] (hb : b % 8 = 5) {sa sb : F}
    (hsa : sa ^ 2 = algebraMap ℤ F a) (hsb : sb ^ 2 = algebraMap ℤ F b) (Q : Ideal (𝓞 F))
    [Q.IsPrime] [Q.LiesOver (span {(2 : ℤ)})] {σ : F ≃ₐ[ℚ] F}
    (hσ : σ ∈ Q.inertia (F ≃ₐ[ℚ] F)) (hσa : σ sa = -sa) :
    ∃ φ ∈ MulAction.stabilizer (F ≃ₐ[ℚ] F) Q, φ sa = sa ∧ φ sb = -sb := by
  have : Q.LiesOver (span {((2 : ℕ) : ℤ)}) := by simpa
  obtain ⟨φ, hφ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (p := 2) Q
  have hφb : φ sb = -sb := (AlgEquiv.apply_eq_or_eq_neg_of_sq_eq φ hsb).resolve_left fun h1 ↦ by
    have := (isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight hsb (by omega) Q hφ).mp h1
    omega
  have hσb := Multiquadratic.apply_eq_self_of_mem_inertia_of_mod_four_eq_one hsb (by omega) Q hσ
  rcases AlgEquiv.apply_eq_or_eq_neg_of_sq_eq φ hsa with h1 | h1
  · exact ⟨φ, hφ.mem_stabilizer, h1, hφb⟩
  · exact ⟨φ * σ, mul_mem hφ.mem_stabilizer (inertia_le_stabilizer Q hσ), by simp [hσa, h1],
      by simp [hσb, hφb]⟩

/-- **Ramified conic fields.** If `a` is squarefree with `a ≢ 1 mod 4` and `b ≡ 5 mod 8`, then a
conic field of `(a, b)`, at any point, is ramified over `ℚ(√(ab))` at `2`. In particular every twist
of it is. -/
theorem not_isUnramifiedOverQuadAt_two (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a)
    (ha4 : a % 4 ≠ 1) (hb : b % 8 = 5) :
    ¬IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2 := by
  have := h.isGalois
  have ha1 : a ≠ 1 := by rintro rfl; exact ha4 rfl
  have hns : ¬IsSquare (a : ℚ) := by simpa [ha.isSquare_intCast_rat_iff_eq_one]
  have hz := h.z_ne_zero hns
  obtain ⟨-, hpt, sa, sb, r, hsa, hsb, hr, -⟩ := isConicFieldOf_iff.mp h
  obtain ⟨r', hr', hrr'⟩ := exists_sq_eq_sub_and_mul_eq hsa hsb hpt hr (.inl hns)
  obtain ⟨Q, _, -, _⟩ := NumberField.exists_prime_ne_zero_liesOver (K := F) 2 Nat.prime_two
  have : Q.LiesOver (span {(2 : ℤ)}) := by simpa
  rw [h.isUnramifiedOverQuadAt_two_iff_forall_mem_inertia ha ha1 (by omega) (.id ℚ F) hsa hr Q]
  intro hun
  have hsa' : sa ^ 2 = algebraMap ℤ F a := by simpa using hsa
  have hsb' : sb ^ 2 = algebraMap ℤ F b := by simpa using hsb
  have hsb0 : sb ≠ 0 := by
    rintro rfl
    have : b = 0 := by simpa using hsb'.symm
    omega
  have h4 := TauCeti.Int.not_four_dvd_of_squarefree ha
  obtain ⟨σ, hσ, hσa⟩ :=
    Multiquadratic.exists_mem_inertia_apply_eq_neg_of_mod_four_eq_two_or_three hsa' (by omega) Q
  obtain ⟨φ, hφ, hφa, hφb⟩ := exists_mem_stabilizer_apply_eq hb hsa' hsb' Q hσ hσa
  have hφa' : φ.symm sa = sa := φ.symm_apply_eq.mpr hφa.symm
  have hφr : φ r = r ∨ φ r = -r := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [← map_pow, hr, map_add, map_mul, φ.commutes, φ.commutes, hφa])
  have hσr : σ r = r' ∨ σ r = -r' := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [← map_pow, hr, hr', map_add, map_mul, σ.commutes, σ.commutes, hσa, mul_neg, sub_eq_add_neg])
  have hφrr : φ r * φ r' = -(r * r') := by
    rw [← map_mul, hrr', map_mul, φ.commutes, hφb, mul_neg]
  have hne : r * r' ≠ -(r * r') :=
    self_ne_neg.mpr (hrr' ▸ mul_ne_zero ((_root_.map_ne_zero _).mpr hz) hsb0)
  -- `φ σ φ⁻¹` lies in the inertia group and agrees with `σ` on `√a`, hence on `r`.
  have hconj : φ * σ * φ⁻¹ ∈ Q.inertia (F ≃ₐ[ℚ] F) := by
    rw [← MulAction.mem_stabilizer_iff.mp hφ, Ideal.inertia_smul]
    exact Subgroup.mem_map_of_mem (MulAut.conj φ).toMonoidHom hσ
  have hfix : φ (σ (φ.symm r)) = σ r := by
    have h1 := hun _ (mul_mem (inv_mem hσ) hconj) (by
      have h2 : σ.symm sa = -sa := σ.symm_apply_eq.mpr (by rw [map_neg, hσa, neg_neg])
      simp [hφa', h2, hσa, hφa])
    exact σ.symm_apply_eq.mp h1
  rcases hφr with h1 | h1
  · have h2 : φ.symm r = r := φ.symm_apply_eq.mpr h1.symm
    have h3 : φ r' = r' := by rcases hσr with h | h <;> simpa [h2, h] using hfix
    exact hne (by rw [← hφrr, h1, h3])
  · have h2 : φ.symm r = -r := φ.symm_apply_eq.mpr (by rw [map_neg, h1, neg_neg])
    have h3 : φ r' = -r' := by
      rcases hσr with h | h <;> simpa [h2, h, neg_eq_iff_eq_neg] using hfix
    exact hne (by rw [← hφrr, h1, h3, neg_mul_neg])

end IsConicFieldOf

end Inertia

/-! ### Points on the conic modulo `8` -/

section Arithmetic

/-- If `a` is not a square, a nonzero rational point of `x² - a y² - b z² = 0` is a rational
multiple of an integral point whose coordinates are not all even. -/
private theorem exists_eq_mul_intCast_not_two_dvd {a b : ℤ} {x y z : ℚ} (ha : ¬IsSquare (a : ℚ))
    (hne : (x, y, z) ≠ 0) (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) :
    ∃ (q : ℚ) (X Y Z : ℤ), q ≠ 0 ∧ x = q * X ∧ y = q * Y ∧ z = q * Z ∧
      X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0 ∧ ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z) := by
  have hz : z ≠ 0 := by
    rintro rfl
    obtain ⟨rfl, rfl⟩ := (sq_sub_mul_sq_eq_zero_iff ha).mp (by simpa using hpt)
    exact hne rfl
  obtain ⟨D, X, Y, hD, hX, hY, u, v, w, huvw⟩ :=
    Rat.exists_primitive_common_denominator (x / z) (y / z)
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hx : x = z / D * X := by rw [← hX]; field_simp
  have hy : y = z / D * Y := by rw [← hY]; field_simp
  refine ⟨z / D, X, Y, D, div_ne_zero hz hD0, hx, hy, by field_simp, ?_, ?_⟩
  · have h0 : (z / D) ^ 2 * ((X : ℚ) ^ 2 - a * Y ^ 2 - b * D ^ 2) = 0 := by
      rw [hx, hy] at hpt
      field_simp at hpt ⊢
      linear_combination hpt
    exact_mod_cast (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (div_ne_zero hz hD0))
  · rintro ⟨⟨X', rfl⟩, ⟨Y', rfl⟩, ⟨D', rfl⟩⟩
    have : 2 * (u * D' + v * X' + w * Y') = 1 := by linear_combination huvw
    omega

/-- Squares of integers modulo `16` and `8`. -/
private theorem sq_mod_sixteen (X : ℤ) : (X % 2 = 0 ∧ ((X % 4 = 0 ∧ ∃ k, X ^ 2 = 16 * k) ∨
      (X % 4 = 2 ∧ ∃ k, X ^ 2 = 32 * k + 4))) ∨
    (X % 2 = 1 ∧ ∃ k, X ^ 2 = 8 * k + 1) := by
  have h8 {j : ℤ} (hj : j % 2 = 1) : ∃ k, j ^ 2 = 8 * k + 1 := by
    obtain ⟨k, hk⟩ := Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr hj)
    exact ⟨k, by omega⟩
  rcases Int.emod_two_eq_zero_or_one X with h | h
  · refine .inl ⟨h, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, X = 2 * j := ⟨X / 2, by omega⟩
    rcases Int.emod_two_eq_zero_or_one j with hj | hj
    · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
      exact .inl ⟨by omega, i ^ 2, by ring⟩
    · obtain ⟨k, hk⟩ := h8 hj
      exact .inr ⟨by omega, k, by linear_combination 4 * hk⟩
  · exact .inr ⟨h, h8 h⟩

/-- Squares of integers modulo `4` and `8`. -/
private theorem sq_mod_eight (X : ℤ) :
    (X % 2 = 0 ∧ ∃ k, X ^ 2 = 4 * k) ∨ (X % 2 = 1 ∧ ∃ k, X ^ 2 = 8 * k + 1) := by
  rcases sq_mod_sixteen X with ⟨h, ⟨-, k, hk⟩ | ⟨-, k, hk⟩⟩ | h
  · exact .inl ⟨h, 4 * k, by omega⟩
  · exact .inl ⟨h, 8 * k + 1, by omega⟩
  · exact .inr h

variable {a b X Y Z : ℤ}

/-- Points on the conic for `a ≡ b ≡ 1 mod 4`. -/
private theorem mod_two_of_mod_four_eq_one (ha : a % 4 = 1) (hb : b % 4 = 1)
    (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) (hp : ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z)) :
    X % 2 = 1 ∧ (Y % 2 = 0 ∨ Z % 2 = 0) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = 4 * b' + 1 := ⟨b / 4, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = 4 * a' + 1 := ⟨a / 4, by omega⟩
  obtain ⟨hX, i, hi⟩ | ⟨hX, i, hi⟩ := sq_mod_eight X <;>
    obtain ⟨hY, j, hj⟩ | ⟨hY, j, hj⟩ := sq_mod_eight Y <;>
    obtain ⟨hZ, k, hk⟩ | ⟨hZ, k, hk⟩ := sq_mod_eight Z <;>
  first
    | omega
    | (exfalso; rw [hi, hj, hk] at hpt; ring_nf at hpt; omega)

/-- Points on the conic for `a ≡ 2 mod 4` and `b ≡ 1 mod 8`. -/
private theorem mod_two_of_mod_four_eq_two (ha : a % 4 = 2) (hb : b % 8 = 1)
    (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) (hp : ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z)) :
    X % 2 = 1 ∧ Y % 2 = 0 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = 8 * b' + 1 := ⟨b / 8, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = 4 * a' + 2 := ⟨a / 4, by omega⟩
  obtain ⟨hX, i, hi⟩ | ⟨hX, i, hi⟩ := sq_mod_eight X <;>
    obtain ⟨hY, j, hj⟩ | ⟨hY, j, hj⟩ := sq_mod_eight Y <;>
    obtain ⟨hZ, k, hk⟩ | ⟨hZ, k, hk⟩ := sq_mod_eight Z <;>
  first
    | omega
    | (exfalso; rw [hi, hj, hk] at hpt; ring_nf at hpt; omega)

/-- Points on the conic for `a ≡ 3 mod 4` and `b ≡ 1 mod 8`. -/
private theorem mod_four_of_mod_four_eq_three (ha : a % 4 = 3) (hb : b % 8 = 1)
    (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) (hp : ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z)) :
    (X % 2 = 1 ∧ Y % 4 = 0) ∨ (X % 2 = 0 ∧ Y % 2 = 1 ∧ (X + Y * ((1 + a) / 2)) % 4 = 0) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = 8 * b' + 1 := ⟨b / 8, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = 4 * a' + 3 := ⟨a / 4, by omega⟩
  rw [show (1 + (4 * a' + 3)) / 2 = 2 * a' + 2 by omega]
  obtain ⟨hX, ⟨hX4, i, hi⟩ | ⟨hX4, i, hi⟩⟩ | ⟨hX, i, hi⟩ := sq_mod_sixteen X <;>
    obtain ⟨hY, ⟨hY4, j, hj⟩ | ⟨hY4, j, hj⟩⟩ | ⟨hY, j, hj⟩ := sq_mod_sixteen Y <;>
    obtain ⟨hZ, k, hk⟩ | ⟨hZ, k, hk⟩ := sq_mod_eight Z <;>
  first
    | omega
    | (exfalso; rw [hi, hj, hk] at hpt; ring_nf at hpt; omega)
    | (refine .inr ⟨hX, hY, ?_⟩
       have := Int.emod_two_eq_zero_or_one a'
       obtain ⟨y, rfl⟩ : ∃ y, Y = 2 * y + 1 := ⟨Y / 2, by omega⟩
       rw [hi, hj, hk] at hpt; ring_nf at hpt ⊢; omega)

/-- There are no points on the conic for `a ≡ 2 mod 4` and `b ≡ 5 mod 8`. -/
private theorem conic_ne_zero_of_mod_four_eq_two (ha : a % 4 = 2) (hb : b % 8 = 5)
    (hp : ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z)) : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 ≠ 0 := fun hpt ↦ by
  obtain ⟨b', rfl⟩ : ∃ b', b = 8 * b' + 5 := ⟨b / 8, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = 4 * a' + 2 := ⟨a / 4, by omega⟩
  obtain ⟨_, i, hi⟩ | ⟨_, i, hi⟩ := sq_mod_eight X <;>
    obtain ⟨hY, ⟨hY4, j, hj⟩ | ⟨hY4, j, hj⟩⟩ | ⟨hY, j, hj⟩ := sq_mod_sixteen Y <;>
    obtain ⟨hZ, k, hk⟩ | ⟨hZ, k, hk⟩ := sq_mod_eight Z <;>
  first
    | omega
    | (rw [hi, hj, hk] at hpt; ring_nf at hpt; omega)

/-- `IsDyadicallyNormalizable a x y` says that `c² (x + y √a) = A + B √a` for some nonzero
`c = u + v √a`, `u, v ∈ ℚ`, and integers `A`, `B` such that one of `A + B √a`, `-(A + B √a)` is
`1` modulo `4` in the ring of integers of `ℚ(√a)`. -/
private def IsDyadicallyNormalizable (a : ℤ) (x y : ℚ) : Prop :=
  ∃ (u v : ℚ) (A B : ℤ), (u ≠ 0 ∨ v ≠ 0) ∧
    x * (u ^ 2 + a * v ^ 2) + 2 * a * y * u * v = A ∧
    y * (u ^ 2 + a * v ^ 2) + 2 * x * u * v = B ∧
    B % 2 = 0 ∧ A % 2 = 1 ∧ (a % 4 = 1 ∨ B % 4 = 0)

/-- Twisting by an odd integer and by a square preserves `TauCeti.IsDyadicallyNormalizable`. -/
private theorem IsDyadicallyNormalizable.mul {x y : ℚ} (h : IsDyadicallyNormalizable a x y) {n : ℤ}
    (hn : n % 2 = 1) {e : ℚ} (he : e ≠ 0) :
    IsDyadicallyNormalizable a (n * e ^ 2 * x) (n * e ^ 2 * y) := by
  obtain ⟨u, v, A, B, huv, hA, hB, hB2, hA2, hB4⟩ := h
  refine ⟨u / e, v / e, n * A, n * B, by simpa [he] using huv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Int.cast_mul, ← hA]; field_simp
  · rw [Int.cast_mul, ← hB]; field_simp
  · rw [Int.mul_emod, hB2, mul_zero, Int.zero_emod]
  · rw [Int.mul_emod, hn, hA2]; rfl
  · refine hB4.imp_right fun h ↦ ?_
    rw [Int.mul_emod, h, mul_zero, Int.zero_emod]

/-- If the point `(X, Y)` or its twist by `2` is normalizable, then for every rational `q ≠ 0` the
point `(q X, q Y)` or its twist by `2` is. -/
private theorem IsDyadicallyNormalizable.exists_mul {x y : ℚ} (h : IsDyadicallyNormalizable a x y ∨
    IsDyadicallyNormalizable a (2 * x) (2 * y)) {q : ℚ} (hq : q ≠ 0) :
    ∃ t : ℤ, (t = 1 ∨ t = 2) ∧ IsDyadicallyNormalizable a (t * (q * x)) (t * (q * y)) := by
  obtain ⟨s, hs, hqs⟩ := Rat.exists_eq_squarefreePart_mul_sq hq
  have h4 := TauCeti.Int.not_four_dvd_of_squarefree (Rat.squarefree_squarefreePart hq)
  generalize q.squarefreePart = m at h4 hqs
  subst hqs
  have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs
  rcases Int.emod_two_eq_zero_or_one m with hm | hm
  · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
    have hn : n % 2 = 1 := by omega
    rcases h with h | h
    · refine ⟨2, .inr rfl, ?_⟩
      convert h.mul hn h2s using 1 <;> push_cast <;> ring
    · refine ⟨1, .inl rfl, ?_⟩
      convert h.mul hn hs using 1 <;> push_cast <;> ring
  · rcases h with h | h
    · refine ⟨1, .inl rfl, ?_⟩
      convert h.mul hm hs using 1 <;> push_cast <;> ring
    · refine ⟨2, .inr rfl, ?_⟩
      convert h.mul hm hs using 1 <;> push_cast <;> ring

/-- For `a ≢ 1 mod 4` and `b ≡ 1 mod 8`, an integral point on the conic with coordinates that are
not all even, or its twist by `2`, is normalizable. -/
private theorem isDyadicallyNormalizable_or (ha4 : ¬ 4 ∣ a) (ha : a % 4 ≠ 1) (hb : b % 8 = 1)
    (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) (hp : ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z)) :
    IsDyadicallyNormalizable a X Y ∨ IsDyadicallyNormalizable a (2 * X) (2 * Y) := by
  have h1 (hX : X % 2 = 1) (hY : Y % 4 = 0) : IsDyadicallyNormalizable a X Y :=
    ⟨1, 0, X, Y, by simp, by simp, by simp, by omega, hX, .inr hY⟩
  rcases (by omega : a % 4 = 2 ∨ a % 4 = 3) with ha | ha
  · obtain ⟨hX, hY⟩ := mod_two_of_mod_four_eq_two ha hb hpt hp
    rcases (by omega : Y % 4 = 0 ∨ Y % 4 = 2) with hY | hY
    · exact .inl (h1 hX hY)
    · obtain ⟨a', rfl⟩ : ∃ a', a = 4 * a' + 2 := ⟨a / 4, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, Y = 4 * y + 2 := ⟨Y / 4, by omega⟩
      obtain ⟨x, rfl⟩ : ∃ x, X = 2 * x + 1 := ⟨X / 2, by omega⟩
      refine .inl ⟨1, 1, (2 * x + 1) * (4 * a' + 3) + 2 * (4 * a' + 2) * (4 * y + 2),
        (4 * y + 2) * (4 * a' + 3) + 2 * (2 * x + 1), by simp, by push_cast; ring,
        by push_cast; ring, ?_, ?_, .inr ?_⟩ <;> ring_nf <;> omega
  · rcases mod_four_of_mod_four_eq_three ha hb hpt hp with ⟨hX, hY⟩ | ⟨hX, hY, h⟩
    · exact .inl (h1 hX hY)
    · obtain ⟨a', rfl⟩ : ∃ a', a = 4 * a' + 3 := ⟨a / 4, by omega⟩
      rw [show (1 + (4 * a' + 3)) / 2 = 2 * a' + 2 by omega] at h
      obtain ⟨y, rfl⟩ : ∃ y, Y = 2 * y + 1 := ⟨Y / 2, by omega⟩
      obtain ⟨x, rfl⟩ : ∃ x, X = 2 * x := ⟨X / 2, by omega⟩
      refine .inr ⟨1 / 2, 1 / 2, 2 * x * (2 * a' + 2) + (4 * a' + 3) * (2 * y + 1),
        2 * x + (2 * y + 1) * (2 * a' + 2), by simp, by push_cast; ring,
        by push_cast; ring, by omega, ?_, .inr h⟩
      ring_nf; omega

/-- If `s² = a` and `A`, `B` are integers with `A ≡ 1 + B mod 4` and `B` even, then
`(1 - (A + B s)) / 4` is an algebraic integer as soon as `a ≡ 1 mod 4` or `4 ∣ B`. -/
private theorem isIntegral_one_sub_div_four {F : Type*} [Field F] [CharZero F] {a A B : ℤ} {s : F}
    (hs : s ^ 2 = algebraMap ℤ F a) (hAB : (A - 1 - B) % 4 = 0) (hB : B % 2 = 0)
    (haB : a % 4 = 1 ∨ B % 4 = 0) : IsIntegral ℤ ((1 - (A + B * s)) / 4) := by
  have hint (n : ℤ) : IsIntegral ℤ (n : F) := isIntegral_algebraMap
  rcases haB with ha | hB4
  · obtain ⟨m, rfl⟩ : ∃ m, B = 2 * m := ⟨B / 2, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, A = 4 * n + 1 + 2 * m := ⟨(A - 1 - 2 * m) / 4, by omega⟩
    convert (hint (-n)).sub ((hint m).mul (isIntegral_one_add_div_two_of_sq_eq hs ha)) using 1
    push_cast
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, B = 4 * m := ⟨B / 4, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, A = 4 * n + 1 := ⟨(A - 1) / 4, by omega⟩
    convert (hint (-n)).sub ((hint m).mul (.of_pow two_pos (hs ▸ isIntegral_algebraMap))) using 1
    push_cast
    ring

end Arithmetic

/-! ### Existence and number of unramified twists -/

section Twists

variable {a b : ℤ} {x y z : ℚ}

/-- A conic field at a normalizable point, or its twist by `-1`, is unramified over `ℚ(√(ab))` at
`2`. -/
private theorem IsDyadicallyNormalizable.exists_forall_isUnramifiedOverQuadAt_two
    (hn : IsDyadicallyNormalizable a x y) (ha : Squarefree a) (ha1 : a ≠ 1) (hb : b % 4 = 1) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (F : Type*) [Field F] [NumberField F],
      IsConicFieldOf (a : ℚ) b (ε * x) (ε * y) (ε * z) F →
        IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2 := by
  have hns : ¬IsSquare (a : ℚ) := by simpa [ha.isSquare_intCast_rat_iff_eq_one]
  obtain ⟨u, v, A, B, huv, hA, hB, hB2, hA2, hB4⟩ := hn
  obtain ⟨ε, hε, hε4⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε * A - 1 - ε * B) % 4 = 0 := by
    rcases (by omega : (A - 1 - B) % 4 = 0 ∨ (-A - 1 - -B) % 4 = 0) with h | h
    exacts [⟨1, .inl rfl, by simpa using h⟩, ⟨-1, .inr rfl, by simpa using h⟩]
  refine ⟨ε, hε, fun F _ _ h ↦ ?_⟩
  have := h.isGalois
  obtain ⟨-, -, sa, -, r, hsa, -, hr, -⟩ := isConicFieldOf_iff.mp h
  obtain ⟨Q, _, -, _⟩ := NumberField.exists_prime_ne_zero_liesOver (K := F) 2 Nat.prime_two
  have : Q.LiesOver (span {(2 : ℤ)}) := by simpa
  rw [h.isUnramifiedOverQuadAt_two_iff_forall_mem_inertia ha ha1 hb (.id ℚ F) hsa hr Q]
  intro σ hσ hσa
  -- `(c r)² = ε (A + B √a)` for `c = u + v √a`.
  let c : F := algebraMap ℚ F u + algebraMap ℚ F v * sa
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have := (algebraMap_add_algebraMap_mul_eq_zero_iff hns hsa).mp h0
    tauto
  have hsq : (c * r) ^ 2 = (ε * A : ℤ) + (ε * B : ℤ) * sa := by
    have hA' := congrArg (algebraMap ℚ F) hA
    have hB' := congrArg (algebraMap ℚ F) hB
    simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast] at hA' hB' hsa hr
    rw [mul_pow, hr, Int.cast_mul, Int.cast_mul, ← hA', ← hB']
    simp only [c]
    linear_combination (ε * algebraMap ℚ F x * algebraMap ℚ F v ^ 2 + 2 * ε * algebraMap ℚ F y *
      algebraMap ℚ F u * algebraMap ℚ F v + ε * algebraMap ℚ F y * algebraMap ℚ F v ^ 2 * sa) * hsa
  have hσ2 : σ ((c * r) ^ 2) = (c * r) ^ 2 := by rw [hsq]; simp [hσa]
  have key := Multiquadratic.apply_eq_self_of_mem_inertia_of_isIntegral
    (hsq ▸ isIntegral_one_sub_div_four (by simpa using hsa) hε4
      (by rcases hε with rfl | rfl <;> omega) (by rcases hε with rfl | rfl <;> omega)) Q hσ hσ2
  rw [map_mul, show σ c = c by simp [c, hσa]] at key
  exact mul_left_cancel₀ hc0 key

/-- **Existence of an unramified dyadic twist, for `b ≡ 1 mod 8`.** Let `a` be squarefree with
`a ≢ 1 mod 4`, let `b ≡ 1 mod 8`, and let `(x, y, z) ≠ 0` be a rational point of
`x² - a y² - b z² = 0`. For some `t ∈ {1, -1, 2, -2}`, every conic field of `(a, b)` at
`(tx, ty, tz)` is unramified over `ℚ(√(ab))` at `2`. -/
theorem exists_forall_isUnramifiedOverQuadAt_two_of_mod_eight_eq_one (ha : Squarefree a)
    (ha4 : a % 4 ≠ 1) (hb : b % 8 = 1) (hne : (x, y, z) ≠ 0)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) :
    ∃ t ∈ ({1, -1, 2, -2} : Set ℤ), ∀ (F : Type*) [Field F] [NumberField F],
      IsConicFieldOf (a : ℚ) b (t * x) (t * y) (t * z) F →
        IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2 := by
  have ha1 : a ≠ 1 := by rintro rfl; exact ha4 rfl
  obtain ⟨q, X, Y, Z, hq, rfl, rfl, rfl, hpt', hXYZ⟩ :=
    exists_eq_mul_intCast_not_two_dvd (by simpa [ha.isSquare_intCast_rat_iff_eq_one] using ha1)
      hne hpt
  obtain ⟨t, ht, h⟩ := IsDyadicallyNormalizable.exists_mul (isDyadicallyNormalizable_or
    (TauCeti.Int.not_four_dvd_of_squarefree ha) ha4 hb hpt' hXYZ) hq
  obtain ⟨ε, hε, hF⟩ := h.exists_forall_isUnramifiedOverQuadAt_two (b := b) (z := t * (q * Z)) ha
    ha1 (by omega)
  refine ⟨ε * t, by rcases hε with rfl | rfl <;> rcases ht with rfl | rfl <;> simp,
    fun F _ _ h ↦ hF F ?_⟩
  simpa [mul_assoc] using h

/-- **Existence of an unramified dyadic twist, for `a ≡ b ≡ 1 mod 4`.** Let `a, b ≠ 1` be squarefree
with `a ≡ b ≡ 1 mod 4`, and let `(x, y, z) ≠ 0` be a rational point of `x² - a y² - b z² = 0`. For
some `t ∈ {1, -1, 2, -2}`, every conic field of `(a, b)` at `(tx, ty, tz)` is unramified over
`ℚ(√(ab))` at `2`. -/
theorem exists_forall_isUnramifiedOverQuadAt_two_of_mod_four_eq_one (ha : Squarefree a)
    (hb : Squarefree b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (ha4 : a % 4 = 1) (hb4 : b % 4 = 1)
    (hne : (x, y, z) ≠ 0) (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) :
    ∃ t ∈ ({1, -1, 2, -2} : Set ℤ), ∀ (F : Type*) [Field F] [NumberField F],
      IsConicFieldOf (a : ℚ) b (t * x) (t * y) (t * z) F →
        IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2 := by
  obtain ⟨q, X, Y, Z, hq, rfl, rfl, rfl, hpt', hXYZ⟩ :=
    exists_eq_mul_intCast_not_two_dvd (by simpa [ha.isSquare_intCast_rat_iff_eq_one] using ha1)
      hne hpt
  have hmem {ε t : ℤ} (hε : ε = 1 ∨ ε = -1) (ht : t = 1 ∨ t = 2) :
      ε * t ∈ ({1, -1, 2, -2} : Set ℤ) := by
    rcases hε with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
  obtain ⟨hX, hY | hZ⟩ := mod_two_of_mod_four_eq_one ha4 hb4 hpt' hXYZ
  · have hn : IsDyadicallyNormalizable a X Y :=
      ⟨1, 0, X, Y, by simp, by simp, by simp, hY, hX, .inl ha4⟩
    obtain ⟨t, ht, h⟩ := IsDyadicallyNormalizable.exists_mul (.inl hn) hq
    obtain ⟨ε, hε, hF⟩ :=
      h.exists_forall_isUnramifiedOverQuadAt_two (b := b) (z := t * (q * Z)) ha ha1 hb4
    exact ⟨ε * t, hmem hε ht, fun F _ _ h ↦ hF F (by simpa [mul_assoc] using h)⟩
  · -- A conic field of `(a, b)` at `(x, y, z)` is one of `(b, a)` at `(2x, 2z, 2y)`.
    have hn : IsDyadicallyNormalizable b X Z :=
      ⟨1, 0, X, Z, by simp, by simp, by simp, hZ, hX, .inl hb4⟩
    obtain ⟨t, ht, h⟩ := IsDyadicallyNormalizable.exists_mul (.inl hn) (mul_ne_zero two_ne_zero hq)
    obtain ⟨ε, hε, hF⟩ :=
      h.exists_forall_isUnramifiedOverQuadAt_two (b := a) (z := t * (2 * q * Y)) hb hb1 ha4
    refine ⟨ε * t, hmem hε ht, fun F _ _ h ↦ ?_⟩
    rw [mul_comm (a : ℚ)]
    refine hF F ?_
    convert h.swap (by simpa [ha.isSquare_intCast_rat_iff_eq_one])
      (by simpa [hb.isSquare_intCast_rat_iff_eq_one]) using 1 <;> push_cast <;> ring

/-- The squarefree part of `t' / t`, for `t, t' ∈ {1, -1, 2, -2}`. -/
private theorem squarefreePart_div_eq {t t' : ℤ} (ht : t ∈ ({1, -1, 2, -2} : Set ℤ))
    (ht' : t' ∈ ({1, -1, 2, -2} : Set ℤ)) :
    ((t' : ℚ) / t).squarefreePart = if t' * t % 4 = 0 then t' * t / 4 else t' * t := by
  have h2 : Squarefree (2 : ℤ) := Int.prime_two.squarefree
  have h2' : Squarefree (-2 : ℤ) := by simpa using h2
  have h1' : Squarefree (-1 : ℤ) := by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ht'
  rcases ht with rfl | rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl <;>
    refine (Rat.squarefreePart_eq_iff (by norm_num [h2, h2', h1'])).mpr ?_ <;>
  first
    | (refine ⟨1, one_ne_zero, ?_⟩; norm_num; done)
    | (refine ⟨1 / 2, by norm_num, ?_⟩; norm_num)

/-- For `t ∈ {1, -1, 2, -2}` and `e ∈ {-1, 2, -2}`, exactly one `t₁ ∈ {1, -1, 2, -2}` other than `t`
has `t₁ / t` in the square class of `1` or `e`. -/
private theorem exists_pair_of_mem : ∀ e ∈ ({-1, 2, -2} : Finset ℤ),
    ∀ t ∈ ({1, -1, 2, -2} : Finset ℤ), ∃ t₁ ∈ ({1, -1, 2, -2} : Finset ℤ), t₁ ≠ t ∧
      ∀ t' ∈ ({1, -1, 2, -2} : Finset ℤ),
        (if t' * t % 4 = 0 then t' * t / 4 else t' * t) ∈ ({1, -1, 2, -2} : Finset ℤ) ∧
        ((if t' * t % 4 = 0 then t' * t / 4 else t' * t) = 1 ∨
          (if t' * t % 4 = 0 then t' * t / 4 else t' * t) = e ↔ t' = t ∨ t' = t₁) := by
  decide

/-- For conic fields `F t` of `(a, b)` at the twists of a point, if `F t` is unramified over
`ℚ(√(ab))` at `2`, then so is `F t'` exactly when the squarefree part of `t' / t` satisfies the
congruences of `TauCeti.IsConicFieldOf.isUnramifiedOverQuadAt_two_twist_iff`. -/
private theorem isUnramifiedOverQuadAt_two_iff_of_mem (ha : Squarefree a) (ha1 : a ≠ 1)
    (hb : b % 4 = 1) {F : ℤ → Type*} [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    (hF : ∀ t : ℤ, t ≠ 0 → IsConicFieldOf (a : ℚ) b (t * x) (t * y) (t * z) (F t)) {t t' d : ℤ}
    (ht : t ∈ ({1, -1, 2, -2} : Set ℤ)) (ht' : t' ∈ ({1, -1, 2, -2} : Set ℤ))
    (hd : d = if t' * t % 4 = 0 then t' * t / 4 else t' * t)
    (hu : IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart (F t) 2) :
    IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart (F t') 2 ↔
      d % 4 = 1 ∨ (a % 4 = 3 ∧ d % 4 = 3) ∨ (d % 2 = 0 ∧ d % 8 = a % 8) := by
  have h0 {s : ℤ} (hs : s ∈ ({1, -1, 2, -2} : Set ℤ)) : s ≠ 0 := by rintro rfl; simp at hs
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast h0 ht
  have ht0' : (t' : ℚ) ≠ 0 := by exact_mod_cast h0 ht'
  rw [hd, ← squarefreePart_div_eq ht ht']
  refine (hF t (h0 ht)).isUnramifiedOverQuadAt_two_twist_iff ha ha1 hb hu (div_ne_zero ht0' ht0) ?_
  convert hF t' (h0 ht') using 1 <;> field_simp

/-- **Exactly one unramified dyadic twist.** Let `a, b ≠ 1` be squarefree with `a ≡ b ≡ 1 mod 4`,
and let `F t`, for integers `t ≠ 0`, be a conic field of `(a, b)` at `(tx, ty, tz)`. Then `F t` is
unramified over `ℚ(√(ab))` at `2` for exactly one `t ∈ {1, -1, 2, -2}`. -/
theorem existsUnique_isUnramifiedOverQuadAt_two_twist (ha : Squarefree a) (hb : Squarefree b)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (ha4 : a % 4 = 1) (hb4 : b % 4 = 1)
    (F : ℤ → Type*) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    (hF : ∀ t : ℤ, t ≠ 0 → IsConicFieldOf (a : ℚ) b (t * x) (t * y) (t * z) (F t)) :
    ∃! t : ℤ, t ∈ ({1, -1, 2, -2} : Set ℤ) ∧
      IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart (F t) 2 := by
  obtain ⟨hne, hpt, -⟩ := isConicFieldOf_iff.mp (hF 1 one_ne_zero)
  simp only [Int.cast_one, one_mul] at hne hpt
  obtain ⟨t, ht, hu⟩ := exists_forall_isUnramifiedOverQuadAt_two_of_mod_four_eq_one ha hb ha1 hb1
    ha4 hb4 hne hpt
  have hu := hu (F t) (hF t (by rintro rfl; simp at ht))
  refine ⟨t, ⟨ht, hu⟩, fun t' ⟨ht', hu'⟩ ↦ ?_⟩
  have h := (isUnramifiedOverQuadAt_two_iff_of_mem ha ha1 hb4 hF ht ht' rfl hu).mp hu'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ht'
  rcases ht with rfl | rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl <;>
    norm_num at h ⊢ <;> omega

/-- **Exactly two unramified dyadic twists.** Let `a` be squarefree with `a ≢ 1 mod 4`, let
`b ≡ 1 mod 8`, and let `F t`, for integers `t ≠ 0`, be a conic field of `(a, b)` at `(tx, ty, tz)`.
Then `F t` is unramified over `ℚ(√(ab))` at `2` for exactly two `t ∈ {1, -1, 2, -2}`. -/
theorem ncard_isUnramifiedOverQuadAt_two_twist_eq_two (ha : Squarefree a) (ha4 : a % 4 ≠ 1)
    (hb : b % 8 = 1) (F : ℤ → Type*) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    (hF : ∀ t : ℤ, t ≠ 0 → IsConicFieldOf (a : ℚ) b (t * x) (t * y) (t * z) (F t)) :
    {t : ℤ | t ∈ ({1, -1, 2, -2} : Set ℤ) ∧
      IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart (F t) 2}.ncard = 2 := by
  obtain ⟨hne, hpt, -⟩ := isConicFieldOf_iff.mp (hF 1 one_ne_zero)
  simp only [Int.cast_one, one_mul] at hne hpt
  obtain ⟨t, ht, hu⟩ := exists_forall_isUnramifiedOverQuadAt_two_of_mod_eight_eq_one ha ha4 hb hne
    hpt
  have hu := hu (F t) (hF t (by rintro rfl; simp at ht))
  have hiff {t' : ℤ} (ht' : t' ∈ ({1, -1, 2, -2} : Set ℤ)) := isUnramifiedOverQuadAt_two_iff_of_mem
    ha (by rintro rfl; exact ha4 rfl) (by omega) hF ht ht' rfl hu
  have h4 := TauCeti.Int.not_four_dvd_of_squarefree ha
  -- Relative to `t`, the other twist is the one by `-1`, `2` or `-2`, for `a ≡ 3 mod 4`, `2 mod 8`
  -- or `6 mod 8` respectively.
  obtain ⟨e, he, hae⟩ : ∃ e ∈ ({-1, 2, -2} : Finset ℤ), ∀ d ∈ ({1, -1, 2, -2} : Finset ℤ),
      (d % 4 = 1 ∨ (a % 4 = 3 ∧ d % 4 = 3) ∨ (d % 2 = 0 ∧ d % 8 = a % 8)) ↔ d = 1 ∨ d = e := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : a % 4 = 3 ∨ a % 8 = 2 ∨ a % 8 = 6) with h | h | h
    exacts [⟨-1, by omega, by omega⟩, ⟨2, by omega, by omega⟩, ⟨-2, by omega, by omega⟩]
  obtain ⟨t₁, ht₁, hne₁, h₁⟩ := exists_pair_of_mem e he t (by simpa using ht)
  refine Set.ncard_eq_two.mpr ⟨t, t₁, hne₁.symm, Set.ext fun t' ↦ ?_⟩
  change _ ∧ _ ↔ t' = t ∨ t' = t₁
  constructor
  · rintro ⟨ht', hu'⟩
    have := h₁ t' (by simpa using ht')
    exact this.2.mp ((hae _ this.1).mp ((hiff ht').mp hu'))
  · intro h
    have ht' : t' ∈ ({1, -1, 2, -2} : Set ℤ) := by
      rcases h with rfl | rfl
      exacts [ht, by simpa using ht₁]
    have := h₁ t' (by simpa using ht')
    exact ⟨ht', (hiff ht').mpr ((hae _ this.1).mpr (this.2.mpr h))⟩

/-- For a squarefree `a ≢ 1 mod 4` and `b ≡ 5 mod 8`, a conic field of `(a, b)` can only exist if
`a ≡ 3 mod 4`: there is no rational point for `a ≡ 2 mod 4`. -/
theorem IsConicFieldOf.mod_four_eq_three {F : Type*} [Field F] [Algebra ℚ F]
    (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (ha4 : a % 4 ≠ 1) (hb : b % 8 = 5) :
    a % 4 = 3 := by
  obtain ⟨hne, hpt, -⟩ := isConicFieldOf_iff.mp h
  have ha1 : a ≠ 1 := by rintro rfl; exact ha4 rfl
  obtain ⟨_, X, Y, Z, -, rfl, rfl, rfl, hpt', hXYZ⟩ :=
    exists_eq_mul_intCast_not_two_dvd (by simpa [ha.isSquare_intCast_rat_iff_eq_one] using ha1)
      hne hpt
  have h4 := TauCeti.Int.not_four_dvd_of_squarefree ha
  by_contra ha3
  exact conic_ne_zero_of_mod_four_eq_two (by omega) hb hXYZ hpt'

end Twists

end TauCeti
