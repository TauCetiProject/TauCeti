/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.NumberTheory.Redei.MinimalRamification
public import TauCeti.NumberTheory.Redei.Symbol
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.HilbertSymbol.RationalConic
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.Multiquadratic.Dyadic.Inertia
import TauCeti.NumberTheory.NumberField.LocalGlobal.SquareRoot
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Dyadic
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.FinitePlace
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Dyadic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.QuadraticForm.Global.ConicSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Quadratic
import TauCeti.NumberTheory.QuadraticForm.Global.UnramifiedSymbol
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup
import TauCeti.NumberTheory.Redei.DyadicTwist
import TauCeti.NumberTheory.Redei.LocalComparison.Conjugation
import TauCeti.NumberTheory.Redei.LocalComparison.OddPrime
import TauCeti.NumberTheory.Redei.TwoMinimal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The local comparison of Rédei values with Hilbert symbols at every prime

Let `(a, b, c)` be a Rédei admissible triple (`TauCeti.IsRedeiAdmissible`) and `L = ℚ(√a)`. Let `F`
and `F'` be minimally ramified conic fields of `(a, b)` and `(a, c)` at points `(x, y, z)` and
`(x', y', z')`, so that `F = ℚ(√a, √b, √β)` and `F' = ℚ(√a, √c, √γ)` for the elements
`β = x + y √a` and `γ = x' + y' √a` of `L`. This file proves that, for every prime `p`, the product
of the Hilbert symbols `(β, γ)_v` over the places `v` of `L` above `p` compares the contributions of
`p` to the two Rédei values `TauCeti.redeiValue F c` and `TauCeti.redeiValue F' b`. For odd `p` this
is `TauCeti.IsRedeiAdmissible.finprod_hilbertSymbol_eq_one_iff_of_ne_two`; here `p = 2` is added.

If `F` is unramified over `ℚ(√(ab))` at `2`, then `√β` or its conjugate `√β'` generates an
unramified extension of `L_v`, so its symbol with `t` depends only on the parity of the valuation of
`t` and on whether the radicand is a square at `v`. The proof distinguishes how `2` decomposes in
`L`.

* If `a ≡ 1 mod 8`, there are two places `v` and `v'` above `2`, and `F / ℚ(√(ab))` and
  `F' / ℚ(√(ac))` are unramified above `2`. By `β β' = b z²`, `γ γ' = c z'²` and `(b, c)_v = 1`, the
  product of the two symbols is `(β, c)_v (γ, b)_v`, up to exchanging conjugates.
* If `a ≡ 5 mod 8`, then `b` and `c` are odd and one of them, say `b`, is `1` modulo `4`. Then `√β`
  is unramified, and `γ` has even valuation. If `c ≡ 3 mod 4`, the latter follows from `F'` being
  two-minimal.
* If `a ≢ 1 mod 4`, then `b` or `c` is `1` modulo `4`. Either `√β` or `√γ` is unramified, or
  `a ≡ 3 mod 4`, `b ≡ c ≡ 5 mod 8` and both fields are two-minimal. In the last case `β` and `γ` lie
  in square classes of elements of `1 + 2ℤ[√a]`, whose symbols are trivial.

## Main results

* `TauCeti.IsRedeiAdmissible.finprod_hilbertSymbol_eq_one_iff`: for every prime `p`, the product of
  the symbols `(β, γ)_v` over `v ∣ p` is `1` exactly when
  `[p ∣ c] splitDefect F p + [p ∣ b] splitDefect F' p = 0`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Lemma 8.1;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField IsDedekindDomain NumberField WithZero
open scoped Pointwise

namespace TauCeti

variable {a b c : ℤ} {L : Type*} [Field L] [NumberField L] {x y z : ℚ} {α : L}

/-! ### Unramified square classes above `2` -/

section Unramified

variable (v : HeightOneSpectrum (𝓞 L)) [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})]

/-- The local behaviour at a place `v` above `2` of an element `u` of `L = ℚ(√a)` such that `√u`
generates an unramified extension of `L_v` and `F = L(√b, √u)`: its valuation is even, its Hilbert
symbols see only the parity of the valuation of the other entry, and the split defect of `F` at `2`
tells whether `u` is a square in `L_v` if `√b` contributes no residue extension. -/
private structure IsUnramifiedClassAt (b : ℤ) (F : Type*) [Field F] (u : Lˣ) : Prop where
  even_log_valuation : Even (log (v.valuation L (u : L)))
  hilbertSymbol_eq_one_iff (t : Lˣ) :
    hilbertSymbol (v.unitAtFinitePlace u) (v.unitAtFinitePlace t) = 1 ↔
      IsSquare (v.unitAtFinitePlace u) ∨ Even (log (v.valuation L (t : L)))
  splitDefect_eq_zero_iff : v.asIdeal.inertiaDeg ℤ = 1 →
    (b % 8 = 1 ∨ v.asIdeal.ramificationIdx ℤ = 1 ∧ (b % 4 = 2 ∨ b % 4 = 3)) →
      (splitDefect F 2 = 0 ↔ IsSquare (v.unitAtFinitePlace u))

variable {F : Type*} [Field F] [NumberField F] [IsGalois ℚ F] [Algebra L F] [IsGalois L F]
  (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]

/-- If the inertia group above `v` in `Gal(F/L)` fixes a square root of `u`, where
`F = L(√b, √u)` at least locally at `w`, then `u` is an unramified class at `v`. -/
private theorem isUnramifiedClassAt_of_forall_mem_inertia {u : Lˣ} {sb r : F}
    (hsb : sb ^ 2 = algebraMap ℚ F b) (hr : r ^ 2 = algebraMap L F u)
    (hgen : ∀ σ ∈ MulAction.stabilizer (F ≃ₐ[L] F) w.asIdeal, σ sb = sb → σ r = r → σ = 1)
    (hI : ∀ σ ∈ w.asIdeal.inertia (F ≃ₐ[L] F), σ r = r) : IsUnramifiedClassAt v b F u where
  even_log_valuation := v.even_log_valuation_of_forall_mem_inertia w hr hI
  hilbertSymbol_eq_one_iff :=
    v.hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_forall_mem_inertia w hr hI
  splitDefect_eq_zero_iff hf hb := by
    have hw : w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := .trans w.asIdeal v.asIdeal _
    have : w.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by simpa
    rw [splitDefect_eq_zero_iff_inertiaDeg_eq_one w.asIdeal, Ideal.inertiaDeg_tower v.asIdeal, hf,
      one_mul, ← Units.isSquare_coe_iff, v.unitAtFinitePlace_apply]
    refine v.inertiaDeg_eq_one_iff_isSquare_of_forall_mem_inertia w (b := algebraMap ℚ L b) hr
      (by rw [hsb, ← IsScalarTower.algebraMap_apply]) hgen hI (hb.imp
        (fun hb ↦ by simpa using v.isSquare_intCast_adicCompletion_of_emod_eight_eq_one hb)
        fun ⟨he, hb⟩ hbot ↦ ?_)
    -- Otherwise `2` would be unramified in `F`, but an inertia element negates `√b`.
    obtain ⟨σ, hσ, hσb⟩ :=
      Multiquadratic.exists_mem_inertia_apply_eq_neg_of_mod_four_eq_two_or_three (x := sb)
        (by simpa using hsb) hb w.asIdeal
    have h1 : w.asIdeal.ramificationIdx ℤ = 1 := by
      rw [Ideal.ramificationIdx_tower (R := ℤ) v.asIdeal w.asIdeal, he, one_mul,
        ← Ideal.card_inertia_eq_ramificationIdx (𝓞 L) (F ≃ₐ[L] F), hbot, Subgroup.card_bot]
    rw [← Ideal.card_inertia_eq_ramificationIdx ℤ (F ≃ₐ[ℚ] F) w.asIdeal,
      Subgroup.card_eq_one] at h1
    obtain rfl : σ = 1 := by simpa [h1] using hσ
    have hsb0 : sb = 0 := self_eq_neg.mp (by simpa using hσb)
    have hb0 : b = 0 := by simpa [hsb0, eq_comm] using hsb
    omega

/-- Suppose that only the identity of the inertia group above `v` in `Gal(F/L)` fixes `√b`, where
`F = L(√b, √u)` at least locally at `w`, and `√u √u' = t √b` with `t ∈ L`. Then `u` or `u'` is an
unramified class at `v`: if some inertia element `σ₀` negates `√u`, it negates `√b` and fixes `√u'`,
and it is the only nontrivial inertia element. -/
private theorem isUnramifiedClassAt_or_of_forall_mem_inertia {u u' : Lˣ} {t : L} {sb r r' : F}
    (hsb : sb ^ 2 = algebraMap ℚ F b) (hr : r ^ 2 = algebraMap L F u)
    (hr' : r' ^ 2 = algebraMap L F u') (hrr' : r * r' = algebraMap L F t * sb)
    (hgen : ∀ σ ∈ MulAction.stabilizer (F ≃ₐ[L] F) w.asIdeal, σ sb = sb → σ r = r → σ = 1)
    (hI : ∀ σ ∈ w.asIdeal.inertia (F ≃ₐ[L] F), σ sb = sb → σ = 1) :
    IsUnramifiedClassAt v b F u ∨ IsUnramifiedClassAt v b F u' := by
  have hne {t : Lˣ} {s : F} (hs : s ^ 2 = algebraMap L F t) : s ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hs
    exact t.ne_zero ((map_eq_zero _).mp hs.symm)
  by_cases hall : ∀ σ ∈ w.asIdeal.inertia (F ≃ₐ[L] F), σ r = r
  · exact .inl (isUnramifiedClassAt_of_forall_mem_inertia v w hsb hr hgen hall)
  push Not at hall
  obtain ⟨σ₀, hσ₀, hσ₀r⟩ := hall
  have hsbL : sb ^ 2 = algebraMap L F (algebraMap ℚ L b) := by
    rw [hsb, ← IsScalarTower.algebraMap_apply]
  have hneg := (σ₀.apply_eq_or_eq_neg_of_sq_eq hr).resolve_left hσ₀r
  have hnegb := (σ₀.apply_eq_or_eq_neg_of_sq_eq hsbL).resolve_left fun h0 ↦
    hσ₀r (by rw [hI σ₀ hσ₀ h0, AlgEquiv.one_apply])
  have hfix : σ₀ r' = r' := by
    have h1 : σ₀ r * σ₀ r' = -(r * r') := by
      rw [← map_mul, hrr', map_mul, hnegb, σ₀.commutes, mul_neg]
    exact mul_left_cancel₀ (hne hr) (by linear_combination hneg * σ₀ r' - h1)
  refine .inr (isUnramifiedClassAt_of_forall_mem_inertia v w hsb hr' (fun σ hσ hσb hσr ↦ ?_)
    fun σ hσ ↦ ?_)
  · refine hgen σ hσ hσb (mul_right_cancel₀ (hne hr') ?_)
    nth_rw 1 [← hσr]
    rw [← map_mul, hrr', map_mul, hσb, σ.commutes]
  · rcases σ.apply_eq_or_eq_neg_of_sq_eq hsbL with h1 | h1
    · rw [hI σ hσ h1, AlgEquiv.one_apply]
    · have h2 := hI (σ * σ₀) (mul_mem hσ hσ₀) (by simp [hnegb, h1])
      simpa [hfix] using congrArg (· r') h2

end Unramified

/-- Let `F` be a conic field of `(a, b)` at `(x, y, z)` that is unramified over `ℚ(√(ab))` at `2`,
let `v` be a place of `L = ℚ(√a)` above `2`, and let `β = x + y √a` and `β' = x - y √a`. If
`b ≡ 1 mod 4`, then `β` is an unramified class at `v`. If `a ≡ 1 mod 4`, then `β` or `β'` is.

If `b ≡ 1 mod 4`, the inertia elements that fix `√a` fix `√β`. If `a ≡ 1 mod 4`, then exchanging `a`
and `b` shows that the inertia elements that fix `√b` fix `√(2x + 2z √b)`, which generates `F` over
`ℚ(√a, √b)`. Hence the identity is the only inertia element above `v` in `Gal(F/L)` that fixes `√b`,
and `β` or `β'` is an unramified class by `isUnramifiedClassAt_or_of_forall_mem_inertia`. -/
private theorem isUnramifiedClassAt_or (v : HeightOneSpectrum (𝓞 L))
    [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] {F : Type*} [Field F] [Algebra ℚ F]
    (hF : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (ha1 : a ≠ 1) (hb : Squarefree b)
    (hb1 : b ≠ 1) (h2 : IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2)
    (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) {β : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α) :
    (b % 4 = 1 → IsUnramifiedClassAt v b F β) ∧
      (a % 4 = 1 → ∀ β' : Lˣ, (β' : L) = algebraMap ℚ L x + algebraMap ℚ L y * -α →
        IsUnramifiedClassAt v b F β ∨ IsUnramifiedClassAt v b F β') := by
  have := hF.numberField
  obtain rfl : ‹Algebra ℚ F› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := hF.isGalois
  have hns : ¬IsSquare (a : ℚ) := ha.isSquare_intCast_rat_iff_eq_one.not.mpr ha1
  have hnsb : ¬IsSquare (b : ℚ) := hb.isSquare_intCast_rat_iff_eq_one.not.mpr hb1
  obtain ⟨φ⟩ := hF.nonempty_algHom hα htop
  let _ : Algebra L F := φ.toRingHom.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ L F
  obtain ⟨sb, r, hsb, hr, htopF⟩ := hF.exists_sq_eq_and_adjoin_algebraMap_eq_top hns hα
  have hsa : algebraMap L F α ^ 2 = algebraMap ℚ F a := by
    rw [← map_pow, hα, ← IsScalarTower.algebraMap_apply]
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 L) (𝓞 F) v
  have : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hw
  have : w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := .trans w.asIdeal v.asIdeal _
  have hrL : r ^ 2 = algebraMap L F β := by
    simp only [hr, hβ, map_add, map_mul, ← IsScalarTower.algebraMap_apply]
  have hgen (σ : F ≃ₐ[L] F) (_ : σ ∈ MulAction.stabilizer (F ≃ₐ[L] F) w.asIdeal)
      (hσb : σ sb = sb) (hσr : σ r = r) : σ = 1 := by
    refine AlgEquiv.restrictScalars_injective ℚ
      (TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htopF ?_)
    rintro _ (rfl | rfl | rfl)
    all_goals rw [AlgEquiv.restrictScalars_apply]
    exacts [σ.commutes α, hσb, hσr]
  have hmem {σ : F ≃ₐ[L] F} (hσ : σ ∈ w.asIdeal.inertia (F ≃ₐ[L] F)) :
      σ.restrictScalars ℚ ∈ w.asIdeal.inertia (F ≃ₐ[ℚ] F) := by
    simpa only [Ideal.mem_inertia, AlgEquiv.restrictScalars_smul_ringOfIntegers] using hσ
  refine ⟨fun hb4 ↦ ?_, fun ha4 β' hβ' ↦ ?_⟩
  · have h := (hF.isUnramifiedOverQuadAt_two_iff_forall_mem_inertia ha ha1 hb4 (.id ℚ F) hsa hr
      w.asIdeal).mp h2
    exact isUnramifiedClassAt_of_forall_mem_inertia v w hsb hrL hgen fun σ hσ ↦ by
      simpa using h _ (hmem hσ) (by simp)
  · obtain ⟨r', hr', hrr'⟩ :=
      exists_sq_eq_sub_and_mul_eq hsa hsb (isConicFieldOf_iff.mp hF).2.1 hr (.inl hns)
    have hrL' : r' ^ 2 = algebraMap L F β' := by
      simp only [hr', hβ', map_add, map_mul, ← IsScalarTower.algebraMap_apply, map_neg, mul_neg,
        sub_eq_add_neg]
    obtain ⟨s, hs, htopF'⟩ := (hF.swap hns hnsb).exists_sq_eq_and_adjoin_eq_top hnsb hsb hsa
    rw [mul_comm] at h2
    have h := ((hF.swap hns hnsb).isUnramifiedOverQuadAt_two_iff_forall_mem_inertia hb hb1 ha4
      (.id ℚ F) hsb hs w.asIdeal).mp h2
    have hzL : r * r' = algebraMap L F (algebraMap ℚ L z) * sb := by
      rw [hrr', ← IsScalarTower.algebraMap_apply]
    refine isUnramifiedClassAt_or_of_forall_mem_inertia v w hsb hrL hrL' hzL hgen fun σ hσ hσb ↦
      AlgEquiv.restrictScalars_injective ℚ
        (TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htopF' ?_)
    rintro _ (rfl | rfl | rfl)
    · rwa [AlgEquiv.restrictScalars_apply]
    · rw [AlgEquiv.restrictScalars_apply, σ.commutes]
    · exact h _ (hmem hσ) (by rwa [AlgEquiv.restrictScalars_apply])

/-! ### The three cases -/

section Cases

variable {F F' : Type*} [Field F] [Algebra ℚ F] [Field F'] [Algebra ℚ F'] {x' y' z' : ℚ}
  (v : HeightOneSpectrum (𝓞 L)) [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})]

/-- If an unramified class `u` at `v` goes with the conic field `F` of `(a, b)`, and `(b, c)` is a
pair of squarefree integers whose conic has a rational point, then `(u, C)_v = 1` exactly when the
contribution of `2` to the Rédei value of `F` at `c` vanishes, for every `C` that has even valuation
at `v` exactly when `c` is odd. Here `v` has residue degree one, and ramification index one unless
`b ≡ 1 mod 4`. -/
private theorem hilbertSymbol_eq_one_iff_ite_eq_zero {F : Type*} [Field F]
    {v : HeightOneSpectrum (𝓞 L)} {u C : Lˣ} (hu : IsUnramifiedClassAt v b F u)
    (hb : Squarefree b) (hc : Squarefree c) (hbc : conicSymbol ℚ (b : ℚ) c = 1)
    (hf : v.asIdeal.inertiaDeg ℤ = 1) (he : b % 4 = 1 ∨ v.asIdeal.ramificationIdx ℤ = 1)
    (hC : Even (log (v.valuation L (C : L))) ↔ ¬(2 : ℤ) ∣ c) :
    hilbertSymbol (v.unitAtFinitePlace u) (v.unitAtFinitePlace C) = 1 ↔
      (if (2 : ℤ) ∣ c then splitDefect F 2 else 0) = 0 := by
  rw [hu.hilbertSymbol_eq_one_iff, hC]
  split_ifs with h2
  · rw [hu.splitDefect_eq_zero_iff hf, or_iff_left (not_not.mpr h2)]
    by_cases hb1 : b % 4 = 1
    · exact .inl (emod_eight_eq_one_of_conicSymbol_eq_one
        (TauCeti.Int.emod_four_eq_two_of_squarefree hc h2) hb1 (by rwa [conicSymbol_comm]))
    · exact .inr ⟨he.resolve_left hb1,
        TauCeti.Int.emod_four_eq_two_or_three_of_squarefree hb hb1⟩
  · simp [h2]

/-- **The split case.** Let `v` be unramified of residue degree one over `2`, let `β β' = b z²` and
`γ γ' = c z'²`, and let `β` and one of `γ`, `γ'` be unramified classes at `v`. Then
`(β, γ)_v (β', γ')_v = 1` exactly when the contributions of `2` to the two Rédei values agree. -/
private theorem hilbertSymbol_mul_hilbertSymbol_eq_one_iff_of_unramified {F F' : Type*} [Field F]
    [Field F'] (h : IsRedeiAdmissible a b c) (he : v.asIdeal.ramificationIdx ℤ = 1)
    (hf : v.asIdeal.inertiaDeg ℤ = 1) (hz : z ≠ 0) (hz' : z' ≠ 0) {β β' γ γ' : Lˣ}
    (hβN : (β * β' : L) = algebraMap ℚ L (b * z ^ 2))
    (hγN : (γ * γ' : L) = algebraMap ℚ L (c * z' ^ 2)) (hβ : IsUnramifiedClassAt v b F β)
    (hγ : IsUnramifiedClassAt v c F' γ ∨ IsUnramifiedClassAt v c F' γ') :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) *
      hilbertSymbol (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ') = 1 ↔
      (if (2 : ℤ) ∣ c then splitDefect F 2 else 0) +
        (if (2 : ℤ) ∣ b then splitDefect F' 2 else 0) = 0 := by
  have : Invertible (2 : v.adicCompletion L) := invertibleOfNonzero two_ne_zero
  have : v.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by simpa
  let : Finite (𝓞 L ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let B : Lˣ := Units.mk0 (b : L) (Int.cast_ne_zero.mpr h.squarefree₂.ne_zero)
  let C : Lˣ := Units.mk0 (c : L) (Int.cast_ne_zero.mpr h.squarefree₃.ne_zero)
  have hBC : hilbertSymbol (v.unitAtFinitePlace B) (v.unitAtFinitePlace C) = 1 :=
    hilbertSymbol_unitAtFinitePlace_eq_one_of_conicSymbol_eq_one h.conicSymbol_eq_one₂₃
      (by simp [B]) (by simp [C])
  -- The norm equations, in the completion.
  have hnorm {δ δ' D : Lˣ} {d w : ℚ} (hw : w ≠ 0) (hD : (D : L) = algebraMap ℚ L d)
      (hδ : (δ * δ' : L) = algebraMap ℚ L (d * w ^ 2)) :
      v.unitAtFinitePlace δ * v.unitAtFinitePlace δ' =
        v.unitAtFinitePlace D *
          v.unitAtFinitePlace (Units.mk0 (algebraMap ℚ L w) (by simpa using hw)) ^ 2 := by
    rw [← map_mul, ← map_pow, ← map_mul]
    refine congrArg _ (Units.ext ?_)
    rw [Units.val_mul, hδ, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, hD, map_mul,
      map_pow]
  have hβN' := hnorm hz (D := B) (by simp [B]) hβN
  have hγN' := hnorm hz' (D := C) (by simp [C]) hγN
  -- The conjugates `γ` and `γ'` have the same symbol with `b`, so `γ` can be replaced by `g`.
  obtain ⟨g, hg, hgγ⟩ : ∃ g, IsUnramifiedClassAt v c F' g ∧
      hilbertSymbol (v.unitAtFinitePlace g) (v.unitAtFinitePlace B) =
        hilbertSymbol (v.unitAtFinitePlace γ) (v.unitAtFinitePlace B) := by
    refine hγ.elim (fun h ↦ ⟨γ, h, rfl⟩) fun h ↦ ⟨γ', h, ?_⟩
    rw [hilbertSymbol_eq_mul_of_mul_eq_mul_sq two_ne_zero hγN',
      hilbertSymbol_comm (v.unitAtFinitePlace C), hBC, mul_one]
  rw [hilbertSymbol_mul_hilbertSymbol_eq_of_mul_eq_mul_sq two_ne_zero hβN' hγN' hBC, ← hgγ]
  have he' : Odd (v.asIdeal.ramificationIdx ℤ) := he ▸ odd_one
  have hSβ := hilbertSymbol_eq_one_iff_ite_eq_zero (C := C) hβ h.squarefree₂ h.squarefree₃
    h.conicSymbol_eq_one₂₃ hf (.inr he)
    (by simpa [C] using v.even_log_valuation_intCast_iff (p := 2) (L := L) he' h.squarefree₃)
  have hSg := hilbertSymbol_eq_one_iff_ite_eq_zero (C := B) hg h.squarefree₃ h.squarefree₂
    (by rw [conicSymbol_comm, h.conicSymbol_eq_one₂₃]) hf (.inr he)
    (by simpa [B] using v.even_log_valuation_intCast_iff (p := 2) (L := L) he' h.squarefree₂)
  rw [(eq_neg_one_uzpow_iff _ _).mpr hSβ, (eq_neg_one_uzpow_iff _ _).mpr hSg, ← uzpow_add,
    neg_one_uzpow_eq_one_iff]

/-- At a ramified place `v` above `2` that is stable under the conjugation `τ`, an element of norm
`c z²` has even valuation exactly when `c` is odd. -/
private theorem even_log_valuation_iff_not_two_dvd {τ : L ≃ₐ[ℚ] L} (hc : Squarefree c) (hz : z ≠ 0)
    (hv : τ • v = v) (he : v.asIdeal.ramificationIdx ℤ = 2) {t : L}
    (ht : t * τ t = algebraMap ℚ L (c * z ^ 2)) :
    Even (log (v.valuation L t)) ↔ ¬(2 : ℤ) ∣ c := by
  have : v.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by simpa
  rw [v.even_log_valuation_iff_of_ramificationIdx_eq_two (p := 2) ht hv he, ← Int.not_odd_iff_even,
    odd_padicValRat_mul_sq_iff hz, Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree hc,
    Nat.cast_ofNat]

/-- **The inert case**, for `b ≡ 1 mod 4` and odd `c`: if `a ≡ 5 mod 8`, then `(β, γ)_v = 1` at the
place `v` above `2`. -/
private theorem hilbertSymbol_eq_one_of_inert (h : IsRedeiAdmissible a b c) {τ : L ≃ₐ[ℚ] L}
    (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) {β γ : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (hγN : (γ : L) * τ γ = algebraMap ℚ L (c * z' ^ 2))
    (hv : τ • v = v) (he : v.asIdeal.ramificationIdx ℤ = 1) (ha : a % 8 = 5) (hb : b % 4 = 1)
    (hc : Odd c) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) = 1 := by
  have hcls := (isUnramifiedClassAt_or v hF.isConicFieldOf h.squarefree₁ h.ne_one₁ h.squarefree₂
    h.ne_one₂ (hF.isUnramifiedOverQuadAt_two (.inl ⟨by omega, hb⟩)) hα htop hβ).1 hb
  refine (hcls.hilbertSymbol_eq_one_iff γ).mpr (.inr ?_)
  have hc2 := Int.odd_iff.mp hc
  rcases (by omega : c % 4 = 1 ∨ c % 4 = 3) with hc4 | hc4
  · exact ((isUnramifiedClassAt_or v hF'.isConicFieldOf h.squarefree₁ h.ne_one₁ h.squarefree₃
      h.ne_one₃ (hF'.isUnramifiedOverQuadAt_two (.inl ⟨by omega, hc4⟩)) hα htop hγ).1
        hc4).even_log_valuation
  · -- Here `v_2(z')` is even, and it is the valuation of `γ` up to sign.
    have : v.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by simpa
    have hz := hF'.isConicFieldOf.even_padicValRat_two_of_isTwoMinimalAt
      h.swap_right.swap_left.not_isSquare_left (hF'.isTwoMinimalAt_swap hc4 ha) ha hc
    have hz0 := hF'.isConicFieldOf.z_ne_zero h.not_isSquare_left
    have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.squarefree₃.ne_zero
    have h2 := v.two_mul_log_valuation_rat_of_smul_eq (p := 2) hγN hv
    rw [he, padicValRat.mul hc0 (pow_ne_zero 2 hz0), padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd (by exact_mod_cast Int.two_dvd_ne_zero.mpr hc2),
      padicValRat.pow] at h2
    have h3 : log (v.valuation L (γ : L)) = -padicValRat 2 z' := by
      push_cast at h2
      linarith
    rw [h3]
    exact hz.neg

/-- **The two-minimal case.** If `a ≡ 3 mod 4` and `b ≡ c ≡ 5 mod 8`, then `β` and `γ` lie in square
classes of elements of `1 + 2ℤ[√a]`, so `(β, γ)_v = 1` at the place `v` above `2`. -/
private theorem hilbertSymbol_eq_one_of_isTwoMinimalAt (hα : α ^ 2 = algebraMap ℚ L a)
    (htop : adjoin ℚ {α} = ⊤) {β γ : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (ha : a % 4 = 3) (hb : b % 8 = 5) (hc : c % 8 = 5) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) = 1 := by
  obtain ⟨B, m, n, hB, hβB⟩ := hF.exists_isSquare_mul ha hb hα htop hβ
  obtain ⟨C, k, l, hC, hγC⟩ := hF'.exists_isSquare_mul ha hc hα htop hγ
  rw [hilbertSymbol_congr_sq _ (v.unitAtFinitePlace B) _ (v.unitAtFinitePlace C)
    (by rw [← map_mul]; exact hβB.map _) (by rw [← map_mul]; exact hγC.map _)]
  exact v.hilbertSymbol_unitAtFinitePlace_eq_one_of_eq_one_add_two_mul ha (by simpa using hα) hB hC

/-- **The inert case.** If `a ≡ 5 mod 8`, then `b` and `c` are odd, one of them is `1` modulo `4`,
and `(β, γ)_v = 1` at the place `v` above `2`. -/
private theorem hilbertSymbol_eq_one_iff_of_inert (h : IsRedeiAdmissible a b c) {τ : L ≃ₐ[ℚ] L}
    (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) {β γ : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (hβN : (β : L) * τ β = algebraMap ℚ L (b * z ^ 2))
    (hγN : (γ : L) * τ γ = algebraMap ℚ L (c * z' ^ 2)) (hv : τ • v = v)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (ha : a % 8 = 5) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) = 1 ↔
      (if (2 : ℤ) ∣ c then splitDefect F 2 else 0) +
        (if (2 : ℤ) ∣ b then splitDefect F' 2 else 0) = 0 := by
  have : Invertible (2 : v.adicCompletion L) := invertibleOfNonzero two_ne_zero
  have hodd {d : ℤ} (hd : Squarefree d) (had : conicSymbol ℚ (a : ℚ) d = 1) : d % 2 = 1 := by
    by_contra hd2
    have := emod_eight_eq_one_of_conicSymbol_eq_one (n := a)
      (TauCeti.Int.emod_four_eq_two_of_squarefree hd (by omega)) (by omega)
      (by rwa [conicSymbol_comm])
    omega
  have hb2 := hodd h.squarefree₂ h.conicSymbol_eq_one₁₂
  have hc2 := hodd h.squarefree₃ h.conicSymbol_eq_one₁₃
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, eq_self, iff_true]
  rcases emod_four_eq_one_or_emod_four_eq_one_of_conicSymbol_eq_one (Int.odd_iff.mpr hb2)
    (Int.odd_iff.mpr hc2) h.conicSymbol_eq_one₂₃ with hb | hc
  · exact hilbertSymbol_eq_one_of_inert v h hα htop hβ hγ hF hF' hγN hv he ha hb
      (Int.odd_iff.mpr hc2)
  · rw [hilbertSymbol_comm]
    exact hilbertSymbol_eq_one_of_inert v h.swap_right hα htop hγ hβ hF' hF hβN hv he ha hc
      (Int.odd_iff.mpr hb2)

/-- **The ramified case**, for `b ≡ 1 mod 4`: if `a ≢ 1 mod 4`, then `(β, γ)_v = 1` at the place `v`
above `2` exactly when the contributions of `2` to the two Rédei values agree. -/
private theorem hilbertSymbol_eq_one_iff_of_ramified_of_emod_four (h : IsRedeiAdmissible a b c)
    {τ : L ≃ₐ[ℚ] L} (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤)
    {β γ : Lˣ} (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (hβN : (β : L) * τ β = algebraMap ℚ L (b * z ^ 2))
    (hγN : (γ : L) * τ γ = algebraMap ℚ L (c * z' ^ 2)) (hv : τ • v = v)
    (he : v.asIdeal.ramificationIdx ℤ = 2) (hf : v.asIdeal.inertiaDeg ℤ = 1) (ha : a % 4 ≠ 1)
    (hb : b % 4 = 1) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) = 1 ↔
      (if (2 : ℤ) ∣ c then splitDefect F 2 else 0) +
        (if (2 : ℤ) ∣ b then splitDefect F' 2 else 0) = 0 := by
  have hns := h.not_isSquare_left
  have : Invertible (2 : v.adicCompletion L) := invertibleOfNonzero two_ne_zero
  have hevγ := even_log_valuation_iff_not_two_dvd v h.squarefree₃
    (hF'.isConicFieldOf.z_ne_zero hns) hv he hγN
  rw [ite_eq_right (by omega : ¬(2 : ℤ) ∣ b), add_zero]
  rcases (by omega : b % 8 = 1 ∨ b % 8 = 5) with hb8 | hb8
  · exact hilbertSymbol_eq_one_iff_ite_eq_zero ((isUnramifiedClassAt_or v hF.isConicFieldOf
      h.squarefree₁ h.ne_one₁ h.squarefree₂ h.ne_one₂
      (hF.isUnramifiedOverQuadAt_two (.inr (.inr hb8))) hα htop hβ).1 hb)
      h.squarefree₂ h.squarefree₃ h.conicSymbol_eq_one₂₃ hf (.inl hb) hevγ
  -- Otherwise `c ≡ 1 mod 4` and `a ≡ 3 mod 4`.
  have ha3 : a % 4 = 3 := hF.isConicFieldOf.mod_four_eq_three
    (TauCeti.Int.not_four_dvd_of_squarefree h.squarefree₁) ha hb8
  have hcodd : ¬(2 : ℤ) ∣ c := fun hc ↦ by
    have := emod_eight_eq_one_of_conicSymbol_eq_one
      (TauCeti.Int.emod_four_eq_two_of_squarefree h.squarefree₃ hc) hb
      (by rw [conicSymbol_comm, h.conicSymbol_eq_one₂₃])
    omega
  have hc1 : c % 4 = 1 := (emod_four_eq_one_or_emod_four_eq_one_of_conicSymbol_eq_one
    (Int.odd_iff.mpr (by omega)) (Int.odd_iff.mpr (by omega))
      h.conicSymbol_eq_one₁₃).resolve_left ha
  rw [ite_eq_right hcodd, eq_self, iff_true]
  rcases (by omega : c % 8 = 1 ∨ c % 8 = 5) with hc8 | hc8
  · -- Here `γ` is an unramified class and `β` has even valuation.
    have hcls := (isUnramifiedClassAt_or v hF'.isConicFieldOf h.squarefree₁ h.ne_one₁ h.squarefree₃
      h.ne_one₃ (hF'.isUnramifiedOverQuadAt_two (.inr (.inr hc8))) hα htop hγ).1 hc1
    rw [hilbertSymbol_comm]
    exact (hcls.hilbertSymbol_eq_one_iff β).mpr (.inr
      ((even_log_valuation_iff_not_two_dvd v h.squarefree₂
        (hF.isConicFieldOf.z_ne_zero hns) hv he hβN).mpr (by omega)))
  · exact hilbertSymbol_eq_one_of_isTwoMinimalAt v hα htop hβ hγ hF hF' ha3 hb8 hc8

/-- **The ramified case.** If `a ≢ 1 mod 4`, then `b` or `c` is `1` modulo `4`, and `(β, γ)_v = 1`
at the place `v` above `2` exactly when the contributions of `2` to the two Rédei values agree. -/
private theorem hilbertSymbol_eq_one_iff_of_ramified (h : IsRedeiAdmissible a b c)
    {τ : L ≃ₐ[ℚ] L} (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤)
    {β γ : Lˣ} (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (hβN : (β : L) * τ β = algebraMap ℚ L (b * z ^ 2))
    (hγN : (γ : L) * τ γ = algebraMap ℚ L (c * z' ^ 2)) (hv : τ • v = v)
    (he : v.asIdeal.ramificationIdx ℤ = 2) (hf : v.asIdeal.inertiaDeg ℤ = 1) (ha : a % 4 ≠ 1) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) = 1 ↔
      (if (2 : ℤ) ∣ c then splitDefect F 2 else 0) +
        (if (2 : ℤ) ∣ b then splitDefect F' 2 else 0) = 0 := by
  have : Invertible (2 : v.adicCompletion L) := invertibleOfNonzero two_ne_zero
  have hbc : b % 4 = 1 ∨ c % 4 = 1 := by
    by_contra! hbc
    have hdvd {d : ℤ} (hd : d % 4 ≠ 1) : (2 : ℤ) ∣ Multiquadratic.fundamentalDiscriminant d :=
      not_not.mp
        ((Multiquadratic.two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one d).not.mpr hd)
    have := Int.dvd_coe_gcd (Int.dvd_coe_gcd (hdvd ha) (hdvd hbc.1)) (hdvd hbc.2)
    rw [h.gcd_fundamentalDiscriminant_eq_one] at this
    omega
  rcases hbc with hb | hc
  · exact hilbertSymbol_eq_one_iff_of_ramified_of_emod_four v h hα htop hβ hγ hF hF' hβN hγN hv he
      hf ha hb
  · rw [hilbertSymbol_comm, add_comm]
    exact hilbertSymbol_eq_one_iff_of_ramified_of_emod_four v h.swap_right hα htop hγ hβ hF' hF
      hγN hβN hv he hf ha hc

end Cases

namespace IsRedeiAdmissible

variable {F F' : Type*} [Field F] [Algebra ℚ F] [Field F'] [Algebra ℚ F'] {x' y' z' : ℚ}

/-- **The local comparison at `2`.** -/
private theorem finprod_hilbertSymbol_eq_one_iff_two (h : IsRedeiAdmissible a b c)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = algebraMap ℚ L a) {β γ : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') :
    (∏ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ((2 : ℕ) : 𝓞 L) ∈ v.asIdeal),
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)) = 1 ↔
      (if (2 : ℤ) ∣ c then splitDefect F 2 else 0) +
        (if (2 : ℤ) ∣ b then splitDefect F' 2 else 0) = 0 := by
  classical
  have hns := h.not_isSquare_left
  have htop := TauCeti.IntermediateField.adjoin_simple_eq_top_of_finrank_eq_two_of_not_isSquare
    hL hα hns
  obtain ⟨v, τ, β', γ', hv2, hτ, hβ', hγ', ⟨hβτ, hβτ'⟩, ⟨hγτ, hγτ'⟩, hβN, hγN⟩ :=
    exists_place_and_conj 2 hL hns hα (isConicFieldOf_iff.mp hF.isConicFieldOf).2.1
      (isConicFieldOf_iff.mp hF'.isConicFieldOf).2.1 hβ hγ
  have : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa using hv2
  have hαZ : α ^ 2 = a := by simpa using hα
  have hv := v.smul_eq_self_iff_emod_eight_ne_one hτ h.squarefree₁ hαZ htop
  have he := v.ramificationIdx_eq_ite_emod_four_eq_one h.squarefree₁ hαZ htop
  have hf := v.inertiaDeg_eq_ite_emod_eight_eq_five h.squarefree₁ hαZ htop
  rw [v.finprod_hilbertSymbol_rat_eq_ite hL hτ hβτ hγτ]
  rcases (by omega : a % 8 = 1 ∨ a % 8 = 5 ∨ a % 4 ≠ 1) with ha | ha | ha
  · rw [ite_eq_right (by omega)] at hf
    rw [ite_eq_left (by omega)] at he
    rw [ite_eq_right (by simp [hv, ha])]
    have hz := hF.isConicFieldOf.z_ne_zero hns
    have hz' := hF'.isConicFieldOf.z_ne_zero hns
    have hβc := (isUnramifiedClassAt_or v hF.isConicFieldOf h.squarefree₁ h.ne_one₁ h.squarefree₂
      h.ne_one₂ (hF.isUnramifiedOverQuadAt_two (.inr (.inl ha))) hα htop hβ).2 (by omega) β' hβ'
    have hγc := (isUnramifiedClassAt_or v hF'.isConicFieldOf h.squarefree₁ h.ne_one₁ h.squarefree₃
      h.ne_one₃ (hF'.isUnramifiedOverQuadAt_two (.inr (.inl ha))) hα htop hγ).2 (by omega) γ' hγ'
    rcases hβc with hβc | hβc
    · exact hilbertSymbol_mul_hilbertSymbol_eq_one_iff_of_unramified v h he hf hz hz' hβN hγN
        hβc hγc
    · rw [mul_comm (hilbertSymbol _ _)]
      exact hilbertSymbol_mul_hilbertSymbol_eq_one_iff_of_unramified v h he hf hz hz'
        (by rw [mul_comm, hβN]) (by rw [mul_comm, hγN]) hβc hγc.symm
  · rw [ite_eq_left (by omega)] at he
    have hvτ := hv.mpr (by omega)
    rw [ite_eq_left hvτ]
    exact hilbertSymbol_eq_one_iff_of_inert v h hα htop hβ hγ hF hF' (by rw [hβτ', hβN])
      (by rw [hγτ', hγN]) hvτ he ha
  · rw [ite_eq_right ha] at he
    rw [ite_eq_right (by omega)] at hf
    have hvτ := hv.mpr (by omega)
    rw [ite_eq_left hvτ]
    exact hilbertSymbol_eq_one_iff_of_ramified v h hα htop hβ hγ hF hF' (by rw [hβτ', hβN])
      (by rw [hγτ', hγN]) hvτ he hf ha

/-- **The local comparison.** Let `(a, b, c)` be an admissible triple, `L = ℚ(√a)`, and let `F` and
`F'` be minimally ramified conic fields of `(a, b)` and `(a, c)` at `(x, y, z)` and `(x', y', z')`.
Put `β = x + y √a` and `γ = x' + y' √a`. Then, for every prime `p`, the product of the Hilbert
symbols `(β, γ)_v` over the places `v` of `L` above `p` is `1` exactly when the contribution of `p`
to the Rédei value of `F` at `c` equals its contribution to the Rédei value of `F'` at `b`. -/
theorem finprod_hilbertSymbol_eq_one_iff (h : IsRedeiAdmissible a b c) (p : ℕ) [Fact p.Prime]
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = a) {β γ : Lˣ} (hβ : (β : L) = x + y * α)
    (hγ : (γ : L) = x' + y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') :
    (∏ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (p : 𝓞 L) ∈ v.asIdeal),
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)) = 1 ↔
      (if (p : ℤ) ∣ c then splitDefect F p else 0) +
        (if (p : ℤ) ∣ b then splitDefect F' p else 0) = 0 := by
  obtain rfl | hp2 := eq_or_ne p 2
  · exact h.finprod_hilbertSymbol_eq_one_iff_two hL (by simpa using hα) (by simpa using hβ)
      (by simpa using hγ) hF hF'
  · exact h.finprod_hilbertSymbol_eq_one_iff_of_ne_two hp2 hL hα hβ hγ hF hF'

end IsRedeiAdmissible

end TauCeti
