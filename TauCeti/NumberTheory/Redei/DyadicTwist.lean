/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Redei.Ramification
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.Data.Int.DivMod
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.Multiquadratic.Dyadic.Inertia
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.InfiniteGalois
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup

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
  elements of `I` that fix `√a`. If `a ≡ b ≡ 1 mod 4` and the third coordinate of the integral point
  is even, the roles of `a` and `b` are exchanged: a conic field of `(a, b)` at `(x, y, z)` is one
  of `(b, a)` at `(2x, 2z, 2y)` (`TauCeti.IsConicFieldOf.swap`), and the argument is applied to
  `2x + 2z √b` in place of `β`, with `c ∈ ℚ(√b)`.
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
* `TauCeti.emod_two_of_sq_sub_mul_sq_sub_mul_sq_eq_zero`: for `a ≡ 3 mod 4` and `b ≡ 1 mod 4`,
  exactly one of the first two coordinates of a primitive integral point is odd.
* `TauCeti.mod_four_eq_three_of_sq_sub_mul_sq_sub_mul_sq_eq_zero`,
  `TauCeti.IsConicFieldOf.mod_four_eq_three` and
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

/-! ### Unramifiedness over `2` in terms of inertia -/

section Inertia

variable {F : Type*} [Field F] [NumberField F] {a b : ℤ}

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
  -- The ramification index over `ℚ(√a)` is the order of the inertia group in `Gal(F/ℚ(√a))`, whose
  -- image in `Gal(F/ℚ)` consists of the inertia elements that fix `√a`.
  have hrange (σ : F ≃ₐ[ℚ] F) :
      σ ∈ (AlgEquiv.restrictScalarsHom ℚ : (F ≃ₐ[ℚ⟮sa⟯] F) →* (F ≃ₐ[ℚ] F)).range ↔ σ sa = sa := by
    rw [range_restrictScalarsHom_eq_embeddingSubgroup, embeddingSubgroup_intermediateField,
      fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
  rw [isUnramifiedOverQuadAt_iff_ramificationIdx_eq_one ha hgen
      (_root_.IntermediateField.adjoin_adjoinSimple_gen_eq_top sa) Q,
    ← Ideal.card_inertia_eq_ramificationIdx (𝓞 ℚ⟮sa⟯) (F ≃ₐ[ℚ⟮sa⟯] F) Q, Subgroup.card_eq_one,
    ← Subgroup.map_eq_bot_iff_of_injective _ (AlgEquiv.restrictScalarsHom_injective ℚ),
    Ideal.map_inertia_restrictScalarsHom, Subgroup.eq_bot_iff_forall]
  simp only [Subgroup.mem_inf, hrange, and_imp]
  refine forall₃_congr fun σ hσ hσa ↦ ⟨fun h ↦ by rw [h, AlgEquiv.one_apply], fun h ↦ ?_⟩
  refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htop ?_
  rintro s (rfl | rfl | rfl)
  · exact hσa
  · exact Multiquadratic.apply_eq_self_of_mem_inertia_of_mod_four_eq_one
      (by simpa using hsb) hb Q hσ
  · exact h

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
  obtain ⟨sa₀, sb, r₀, rfl, hsa₀, hsb, hr₀, htop⟩ :=
    h.exists_apply_eq_and_adjoin_eq_top hns (IsScalarTower.toAlgHom ℚ F Ω) hsa
  rw [IsScalarTower.coe_toAlgHom'] at hr ⊢
  have hrr : r = algebraMap F Ω r₀ ∨ r = -algebraMap F Ω r₀ := by
    refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
    rw [hr, ← map_pow, hr₀, map_add, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  -- The inertia group in `Gal(F/ℚ)` is the image of the one in `Gal(Ω/ℚ)`.
  have : (Q.under (𝓞 F)).LiesOver (span {(2 : ℤ)}) := LiesOver.tower_bot Q _ _
  rw [isUnramifiedOverQuadAt_two_squarefreePart_mul_iff
      (TauCeti.Int.not_four_dvd_of_squarefree ha) hb,
    isUnramifiedOverQuadAt_two_iff_of_adjoin_eq_top ha hb hsa₀ hsb htop (Q.under (𝓞 F)),
    ← map_inertia_restrictNormalHom Q]
  simp only [Subgroup.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun σ _ ↦ ?_
  -- `AlgEquiv.restrictNormalHom F σ` is by definition `σ.restrictNormal F`.
  have hres (s : F) : AlgEquiv.restrictNormalHom F σ s = s ↔
      σ (algebraMap F Ω s) = algebraMap F Ω s := by
    have h1 : algebraMap F Ω (AlgEquiv.restrictNormalHom F σ s) = σ (algebraMap F Ω s) :=
      AlgEquiv.restrictNormal_commutes σ F s
    rw [← h1, (algebraMap F Ω).injective.eq_iff]
  rw [hres, hres]
  rcases hrr with rfl | rfl <;> simp

/-! ### Comparing twists -/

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
  obtain ⟨Ω, _, _, _, ⟨i⟩, ⟨j⟩⟩ := NumberField.exists_isGalois_nonempty_algHom F F'
  have hns : ¬IsSquare (a : ℚ) := by simpa [ha.isSquare_intCast_rat_iff_eq_one]
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  obtain ⟨-, hpt, sa, -, r, hsa, -, hr, -⟩ := isConicFieldOf_iff.mp h
  have hisa : i sa ^ 2 = algebraMap ℚ Ω a := by rw [← map_pow, hsa, i.commutes]
  have hir : i r ^ 2 = algebraMap ℚ Ω x + algebraMap ℚ Ω y * i sa := by
    rw [← map_pow, hr, map_add, map_mul, i.commutes, i.commutes]
  have hr0 : i r ≠ 0 := fun h0 ↦ algebraMap_add_algebraMap_mul_ne_zero_of_sq_eq hisa hns
    hb0 (h.z_ne_zero hns) hpt (by rw [← hir, h0, zero_pow two_ne_zero])
  -- A square root `ρ` of `t (x + y √a)` coming from `F'`, for the same choice of `√a`.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ω, ρ ^ 2 = algebraMap ℚ Ω (t * x) + algebraMap ℚ Ω (t * y) * i sa := by
    obtain ⟨sa', -, r', hsa', -, -, hr', -⟩ := h'.exists_apply_eq_and_adjoin_eq_top hns j hisa
    exact ⟨j r', by rw [← map_pow, hr', ← hsa', map_add, map_mul j, j.commutes, j.commutes]⟩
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
    ← Multiquadratic.forall_mem_inertia_apply_eq_self_iff
      (TauCeti.Int.not_four_dvd_of_squarefree ha)
      (TauCeti.Int.not_four_dvd_of_squarefree (Rat.squarefree_squarefreePart ht))
      (by simpa using hisa) hu Q]
  refine forall₃_congr fun σ hσ hσa ↦ ?_
  rw [map_div₀, map_mul, hF' σ hσ hσa, AlgEquiv.commutes, div_left_inj₀ (mul_ne_zero hc' hr0)]

/-! ### The case `b ≡ 5 mod 8` -/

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
  obtain ⟨φ, hφ, hφa, hφb⟩ :=
    Multiquadratic.exists_mem_stabilizer_apply_eq_self_and_apply_eq_neg hsa' hsb' (by omega) hb Q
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

variable {a b X Y Z : ℤ}

/-- The coordinates of a primitive integral point are not all even. -/
private theorem not_two_dvd_of_primitive (h : ∃ u v w : ℤ, u * X + v * Y + w * Z = 1) :
    ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z) := by
  rintro ⟨hX, hY, hZ⟩
  obtain ⟨u, v, w, h⟩ := h
  have h2 : (2 : ℤ) ∣ 1 :=
    h ▸ dvd_add (dvd_add (hX.mul_left u) (hY.mul_left v)) (hZ.mul_left w)
  omega

/-- The equation of the conic modulo `4`, for `b ≡ 1 mod 4`. Here `X² ≡ X % 2 mod 4`. -/
private theorem emod_two_sub_emod_four_eq_zero (hb : b % 4 = 1)
    (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) :
    (X % 2 - a % 4 * (Y % 2) - Z % 2) % 4 = 0 := by
  have h : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 ≡ X % 2 - a % 4 * (Y % 2) - 1 * (Z % 2) [ZMOD 4] := by
    rw [← hb, ← Int.sq_emod_four, ← Int.sq_emod_four, ← Int.sq_emod_four]
    exact (((Int.mod_modEq _ _).sub ((Int.mod_modEq _ _).mul (Int.mod_modEq _ _))).sub
      ((Int.mod_modEq _ _).mul (Int.mod_modEq _ _))).symm
  rw [hpt, one_mul] at h
  exact h.symm

/-- The equation of the conic modulo `8`. Here `X²` modulo `8` depends on `X` modulo `4`. -/
private theorem sq_emod_four_sub_emod_eight_eq_zero (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) :
    ((X % 4) ^ 2 - a % 8 * (Y % 4) ^ 2 - b % 8 * (Z % 4) ^ 2) % 8 = 0 := by
  have hsq (n : ℤ) : (n % 4) ^ 2 ≡ n ^ 2 [ZMOD 8] := Int.emod_four_sq_emod_eight n
  have h := ((hsq X).sub ((Int.mod_modEq a 8).mul (hsq Y))).sub ((Int.mod_modEq b 8).mul (hsq Z))
  rwa [hpt] at h

/-- Points on the conic for `a ≡ b ≡ 1 mod 4`. -/
private theorem mod_two_of_mod_four_eq_one (ha : a % 4 = 1) (hb : b % 4 = 1)
    (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) (hp : ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z)) :
    X % 2 = 1 ∧ (Y % 2 = 0 ∨ Z % 2 = 0) := by
  have h := emod_two_sub_emod_four_eq_zero hb hpt
  rw [ha] at h
  omega

/-- Points on the conic for `a ≡ 2 mod 4` and `b ≡ 1 mod 4`. -/
private theorem mod_two_of_mod_four_eq_two (ha : a % 4 = 2) (hb : b % 4 = 1)
    (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) (hp : ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z)) :
    X % 2 = 1 ∧ Y % 2 = 0 ∧ Z % 2 = 1 := by
  have h := emod_two_sub_emod_four_eq_zero hb hpt
  rw [ha] at h
  omega

/-- **Parity of primitive points.** Let `(X, Y, Z)` be a primitive integral point of
`X² - a Y² - b Z² = 0` with `a ≡ 3 mod 4` and `b ≡ 1 mod 4`. Then exactly one of `X`, `Y` is odd. -/
theorem emod_two_of_sq_sub_mul_sq_sub_mul_sq_eq_zero (ha : a % 4 = 3) (hb : b % 4 = 1)
    (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) (hprim : ∃ u v w : ℤ, u * X + v * Y + w * Z = 1) :
    X % 2 = 1 ∧ Y % 2 = 0 ∨ X % 2 = 0 ∧ Y % 2 = 1 := by
  have h := emod_two_sub_emod_four_eq_zero hb hpt
  have hp := not_two_dvd_of_primitive hprim
  rw [ha] at h
  omega

/-- Points on the conic for `a ≡ 3 mod 4` and `b ≡ 1 mod 8`. -/
private theorem mod_four_of_mod_four_eq_three (ha : a % 4 = 3) (hb : b % 8 = 1)
    (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) (hp : ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z)) :
    (X % 2 = 1 ∧ Y % 4 = 0) ∨ (X % 2 = 0 ∧ Y % 2 = 1 ∧ (X + Y * ((1 + a) / 2)) % 4 = 0) := by
  have h4 := emod_two_sub_emod_four_eq_zero (by omega) hpt
  have h8 := sq_emod_four_sub_emod_eight_eq_zero hpt
  rw [ha] at h4
  rw [hb] at h8
  rcases (by omega : X % 2 = 1 ∧ Y % 2 = 0 ∧ Z % 2 = 1 ∨ X % 2 = 0 ∧ Y % 2 = 1 ∧ Z % 2 = 1) with
    ⟨hX, hY, hZ⟩ | ⟨hX, hY, _⟩
  · refine .inl ⟨hX, ?_⟩
    rcases (by omega : X % 4 = 1 ∨ X % 4 = 3) with h | h <;>
      rcases (by omega : Y % 4 = 0 ∨ Y % 4 = 2) with h' | h' <;>
      rcases (by omega : Z % 4 = 1 ∨ Z % 4 = 3) with h'' | h'' <;>
      rw [h, h', h''] at h8 <;> omega
  · refine .inr ⟨hX, hY, ?_⟩
    rw [Int.add_emod, Int.mul_emod]
    rcases (by omega : X % 4 = 0 ∧ (1 + a) / 2 % 4 = 0 ∨ X % 4 = 0 ∧ a % 8 = 3 ∨
        X % 4 = 2 ∧ (1 + a) / 2 % 4 = 2 ∨ X % 4 = 2 ∧ a % 8 = 7) with
      ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      rcases (by omega : Y % 4 = 1 ∨ Y % 4 = 3) with hY | hY <;>
      rcases (by omega : Z % 4 = 1 ∨ Z % 4 = 3) with hZ | hZ <;>
      simp only [h, h', hY, hZ] at h8 ⊢ <;> omega

/-- There are no points on the conic for `a ≡ 2 mod 4` and `b ≡ 5 mod 8`. -/
private theorem conic_ne_zero_of_mod_four_eq_two (ha : a % 4 = 2) (hb : b % 8 = 5)
    (hp : ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z)) : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 ≠ 0 := fun hpt ↦ by
  obtain ⟨hX, hY, hZ⟩ := mod_two_of_mod_four_eq_two ha (by omega) hpt hp
  have h8 := sq_emod_four_sub_emod_eight_eq_zero hpt
  rcases (by omega : X % 4 = 1 ∨ X % 4 = 3) with h | h <;>
    rcases (by omega : Y % 4 = 0 ∨ Y % 4 = 2) with h' | h' <;>
    rcases (by omega : Z % 4 = 1 ∨ Z % 4 = 3) with h'' | h'' <;>
    rw [hb, h, h', h''] at h8 <;> omega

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
  · obtain ⟨hX, hY, -⟩ := mod_two_of_mod_four_eq_two ha (by omega) hpt hp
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
  have key := TauCeti.NumberField.apply_eq_self_of_mem_inertia_of_isIntegral
    (hsq ▸ isIntegral_one_sub_div_four_of_sq_eq (by simpa using hsa) hε4
      (by rcases hε with rfl | rfl <;> omega) (by rcases hε with rfl | rfl <;> omega)) Q hσ hσ2
  rw [map_mul, show σ c = c by simp [c, hσa]] at key
  exact mul_left_cancel₀ hc0 key

/-- If a point or its twist by `2` is normalizable, then for every rational `q ≠ 0` some
`t ∈ {1, -1, 2, -2}` is such that every conic field at `t q` times the point is unramified over
`ℚ(√(ab))` at `2`. -/
private theorem IsDyadicallyNormalizable.exists_forall_isUnramifiedOverQuadAt_two_mul
    (hn : IsDyadicallyNormalizable a x y ∨ IsDyadicallyNormalizable a (2 * x) (2 * y))
    (ha : Squarefree a) (ha1 : a ≠ 1) (hb : b % 4 = 1) {q : ℚ} (hq : q ≠ 0) :
    ∃ t ∈ ({1, -1, 2, -2} : Set ℤ), ∀ (F : Type*) [Field F] [NumberField F],
      IsConicFieldOf (a : ℚ) b (t * (q * x)) (t * (q * y)) (t * (q * z)) F →
        IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2 := by
  obtain ⟨t, ht, h⟩ := IsDyadicallyNormalizable.exists_mul hn hq
  obtain ⟨ε, hε, hF⟩ :=
    h.exists_forall_isUnramifiedOverQuadAt_two (b := b) (z := t * (q * z)) ha ha1 hb
  exact ⟨ε * t, by rcases hε with rfl | rfl <;> rcases ht with rfl | rfl <;> simp,
    fun F _ _ h ↦ hF F (by simpa [mul_assoc] using h)⟩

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
  obtain ⟨q, X, Y, Z, hq, rfl, rfl, rfl, hpt', hprim⟩ :=
    exists_eq_mul_intCast_primitive_of_sq_sub_mul_sq_sub_mul_sq_eq_zero hne hpt
  exact IsDyadicallyNormalizable.exists_forall_isUnramifiedOverQuadAt_two_mul
    (isDyadicallyNormalizable_or (TauCeti.Int.not_four_dvd_of_squarefree ha) ha4 hb hpt'
      (not_two_dvd_of_primitive hprim)) ha ha1 (by omega) hq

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
  obtain ⟨q, X, Y, Z, hq, rfl, rfl, rfl, hpt', hprim⟩ :=
    exists_eq_mul_intCast_primitive_of_sq_sub_mul_sq_sub_mul_sq_eq_zero hne hpt
  have hn {d W : ℤ} (hd : d % 4 = 1) (hX : X % 2 = 1) (hW : W % 2 = 0) :
      IsDyadicallyNormalizable d X W :=
    ⟨1, 0, X, W, by simp, by simp, by simp, hW, hX, .inl hd⟩
  obtain ⟨hX, hY | hZ⟩ :=
    mod_two_of_mod_four_eq_one ha4 hb4 hpt' (not_two_dvd_of_primitive hprim)
  · exact IsDyadicallyNormalizable.exists_forall_isUnramifiedOverQuadAt_two_mul
      (.inl (hn ha4 hX hY)) ha ha1 hb4 hq
  · -- A conic field of `(a, b)` at `(x, y, z)` is one of `(b, a)` at `(2x, 2z, 2y)`.
    obtain ⟨t, ht, hF⟩ := IsDyadicallyNormalizable.exists_forall_isUnramifiedOverQuadAt_two_mul
      (b := a) (z := Y) (.inl (hn hb4 hX hZ)) hb hb1 ha4 (mul_ne_zero two_ne_zero hq)
    refine ⟨t, ht, fun F _ _ h ↦ ?_⟩
    rw [mul_comm (a : ℚ)]
    refine hF F ?_
    convert h.swap (by simpa [ha.isSquare_intCast_rat_iff_eq_one])
      (by simpa [hb.isSquare_intCast_rat_iff_eq_one]) using 1 <;> ring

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
  rw [Set.mem_ofPred_eq, Set.mem_insert_iff (a := t), Set.mem_singleton_iff]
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

/-- If `a ≢ 1 mod 4` is not divisible by `4` and `b ≡ 5 mod 8`, the conic `x² - a y² - b z² = 0` can
only have a nonzero rational point if `a ≡ 3 mod 4`: there is none for `a ≡ 2 mod 4`. -/
theorem mod_four_eq_three_of_sq_sub_mul_sq_sub_mul_sq_eq_zero (ha : ¬(4 : ℤ) ∣ a)
    (ha4 : a % 4 ≠ 1) (hb : b % 8 = 5) (hne : (x, y, z) ≠ 0)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) : a % 4 = 3 := by
  obtain ⟨_, X, Y, Z, -, rfl, rfl, rfl, hpt', hprim⟩ :=
    exists_eq_mul_intCast_primitive_of_sq_sub_mul_sq_sub_mul_sq_eq_zero hne hpt
  by_contra ha3
  exact conic_ne_zero_of_mod_four_eq_two (by omega) hb (not_two_dvd_of_primitive hprim) hpt'

/-- For `a ≢ 1 mod 4` not divisible by `4` and `b ≡ 5 mod 8`, a conic field of `(a, b)` can only
exist if `a ≡ 3 mod 4`. -/
theorem IsConicFieldOf.mod_four_eq_three {F : Type*} [Field F] [Algebra ℚ F]
    (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : ¬(4 : ℤ) ∣ a) (ha4 : a % 4 ≠ 1)
    (hb : b % 8 = 5) : a % 4 = 3 :=
  let ⟨hne, hpt, _⟩ := isConicFieldOf_iff.mp h
  mod_four_eq_three_of_sq_sub_mul_sq_sub_mul_sq_eq_zero ha ha4 hb hne hpt

end Twists

end TauCeti
