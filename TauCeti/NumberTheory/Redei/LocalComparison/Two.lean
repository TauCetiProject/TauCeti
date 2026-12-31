/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.NumberTheory.Redei.MinimalRamification
public import TauCeti.NumberTheory.Redei.Symbol
import TauCeti.Algebra.Field.Basic
import TauCeti.Data.Rat.PrimitiveDenominator
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.SquareClass
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.HilbertSymbol.RationalConic
import TauCeti.NumberTheory.Multiquadratic.Dyadic.Inertia
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.Multiquadratic.ResidueDegree
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.NumberTheory.NumberField.LocalGlobal.SquareRoot
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.FinitePlace
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.QuadraticForm.Global.ConicSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Quadratic
import TauCeti.NumberTheory.QuadraticForm.Global.UnramifiedSymbol
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup
import TauCeti.NumberTheory.Redei.DyadicTwist
import TauCeti.NumberTheory.Redei.LocalComparison.OddPrime
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Squares
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.Ideal.LiesOver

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

* If `a ≡ 1 mod 8`, there are two places `v` and `v'` above `2`, and both conic fields are
  unramified. By `β β' = b z²`, `γ γ' = c z'²` and `(b, c)_v = 1`, the product of the two symbols is
  `(β, c)_v (γ, b)_v`, up to exchanging conjugates.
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

/-! ### Places above `2` of a quadratic field -/

section Places

variable (v : HeightOneSpectrum (𝓞 L)) [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})]
  {τ : L ≃ₐ[ℚ] L}

/-- The decomposition of `2` in `L = ℚ(√a)`, for a squarefree integer `a`: it splits if
`a ≡ 1 mod 8`, is inert if `a ≡ 5 mod 8`, and ramifies if `a ≢ 1 mod 4`. -/
private theorem place_two (hL : Module.finrank ℚ L = 2) (ha : Squarefree a)
    (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) (hτ : τ ≠ 1) :
    (a % 8 = 1 → τ • v ≠ v ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1) ∧
      (a % 8 = 5 → τ • v = v ∧ v.asIdeal.ramificationIdx ℤ = 1) ∧
      (a % 4 ≠ 1 → τ • v = v ∧ v.asIdeal.ramificationIdx ℤ = 2 ∧ v.asIdeal.inertiaDeg ℤ = 1) := by
  classical
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  have hαZ : α ^ 2 = algebraMap ℤ L a := by simpa using hα
  have hgen : Algebra.adjoin ℚ {α} = ⊤ :=
    Algebra.adjoin_eq_top_of_intermediateField (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x) htop
  have he := Multiquadratic.ramificationIdx_eq_ite_dvd_fundamentalDiscriminant (𝔭 := v.asIdeal) ha
    hαZ hgen Nat.prime_two
  rw [Nat.cast_ofNat] at he
  have hdvd := Multiquadratic.two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one a
  have hf (ha4 : a % 4 = 1) : v.asIdeal.inertiaDeg ℤ = 1 ↔ a % 8 = 1 := by
    simpa using Multiquadratic.inertiaDeg_eq_one_iff_forall_mod_eight_eq_one
      (d := fun _ : Unit ↦ a) (r := fun _ ↦ α) (fun _ ↦ hαZ) (by simpa using htop) (fun _ ↦ ha4)
      v.asIdeal
  have hef := v.ramificationIdx_mul_inertiaDeg_eq_ite ℤ hτ
  have hfpos := v.asIdeal.inertiaDeg_pos ℤ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have he1 : v.asIdeal.ramificationIdx ℤ = 1 := by
      rw [he, ite_eq_right (hdvd.mpr (by omega))]
    have hf1 := (hf (by omega)).mpr h
    refine ⟨fun hv ↦ ?_, he1, hf1⟩
    rw [ite_eq_left hv, he1, hf1] at hef
    omega
  · have he1 : v.asIdeal.ramificationIdx ℤ = 1 := by
      rw [he, ite_eq_right (hdvd.mpr (by omega))]
    refine ⟨by_contra fun hv ↦ ?_, he1⟩
    rw [ite_eq_right hv, he1, one_mul, hf (by omega)] at hef
    omega
  · have he2 : v.asIdeal.ramificationIdx ℤ = 2 := by
      rw [he, ite_eq_left (not_not.mp (mt hdvd.mp h))]
    rw [he2] at hef
    split_ifs at hef with hv
    · exact ⟨hv, he2, by omega⟩
    · omega

/-- At a place `v` above `2` that is stable under the conjugation `τ`, the valuation of an element
is half the valuation of its norm. -/
private theorem two_mul_log_valuation_eq (hv : τ • v = v) {q : ℚ} (hq : q ≠ 0) {t : L}
    (ht : t * τ t = algebraMap ℚ L q) :
    2 * log (v.valuation L t) = -(v.asIdeal.ramificationIdx ℤ * padicValRat 2 q) := by
  have : v.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by simpa
  have h1 := (HeightOneSpectrum.eq_smul_iff_forall_valuation_eq τ).mp hv.symm t
  have h := congrArg log (congrArg (v.valuation L) ht)
  rw [v.valuation_algebraMap_rat (p := 2) hq, log_exp, map_mul, h1, ← sq, log_pow] at h
  simpa using h

/-- The element `2` lies in the maximal ideal at a place above `2`. -/
private theorem valuation_two_lt_one : v.valuation L 2 < 1 := by
  have h : ((2 : ℕ) : 𝓞 L) ∈ v.asIdeal :=
    (NumberField.liesOver_span_natCast_iff (p := 2) v.isPrime.ne_top).mp (by simpa)
  exact_mod_cast (v.valuation_lt_one_iff_mem (K := L) ((2 : ℕ) : 𝓞 L)).mpr h

omit [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] in
/-- Integers have valuation at most one. -/
private theorem valuation_intCast_le_one (i : ℤ) : v.valuation L (i : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (i : 𝓞 L)

end Places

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

/-- An integer that is `1` modulo `8` is a square at the places above `2`. -/
private theorem isSquare_adicCompletion_of_emod_eight (hb : b % 8 = 1) :
    IsSquare (algebraMap L (v.adicCompletion L) (algebraMap ℚ L b)) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 8 * k + 1 := ⟨b / 8, by omega⟩
  refine v.isSquare_algebraMap_adicCompletion_of_valuation_sub_one_lt ?_
  have h4 : 0 < v.valuation L 4 := pos_iff_ne_zero.mpr
    ((Valuation.ne_zero_iff _).mpr (by norm_num))
  have h : algebraMap ℚ L ((8 * k + 1 : ℤ) : ℚ) - 1 = 4 * (2 * (k : L)) := by
    simp only [map_intCast]
    push_cast
    ring
  rw [h, map_mul, map_mul]
  exact mul_lt_of_lt_one_right h4 (mul_lt_one_of_lt_of_le (valuation_two_lt_one v)
    (valuation_intCast_le_one v k))

variable {F : Type*} [Field F] [NumberField F] [IsGalois ℚ F] [Algebra L F] [IsGalois L F]
  (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]

/-- If the inertia group above `v` in `Gal(F/L)` fixes a square root of `u`, where
`F = L(√b, √u)`, then `u` is an unramified class at `v`. -/
private theorem isUnramifiedClassAt_of_forall_mem_inertia {u : Lˣ} {sb r : F}
    (hsb : sb ^ 2 = algebraMap ℚ F b) (hr : r ^ 2 = algebraMap L F u)
    (hgen : ∀ σ : F ≃ₐ[L] F, σ sb = sb → σ r = r → σ = 1)
    (hI : ∀ σ ∈ w.asIdeal.inertia (F ≃ₐ[L] F), σ r = r) : IsUnramifiedClassAt v b F u where
  even_log_valuation := even_log_valuation_of_forall_mem_inertia v w hr hI
  hilbertSymbol_eq_one_iff :=
    hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_forall_mem_inertia v w hr hI
  splitDefect_eq_zero_iff hf hb := by
    have hw : w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := .trans w.asIdeal v.asIdeal _
    have : w.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by simpa
    rw [splitDefect_eq_zero_iff_inertiaDeg_eq_one w.asIdeal, Ideal.inertiaDeg_tower v.asIdeal, hf,
      one_mul, ← Units.isSquare_coe_iff, v.unitAtFinitePlace_apply]
    refine v.inertiaDeg_eq_one_iff_isSquare_of_forall_mem_inertia w (b := algebraMap ℚ L b) hr
      (by rw [hsb, ← IsScalarTower.algebraMap_apply]) hgen hI
      (hb.imp (isSquare_adicCompletion_of_emod_eight v) fun ⟨he, hb⟩ hbot ↦ ?_)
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
`F = L(√b, √u)` and `√u √u' = z √b` with `z ∈ L`. Then `u` or `u'` is an unramified class at `v`:
if some inertia element `σ₀` negates `√u`, it negates `√b` and fixes `√u'`, and it is the only
nontrivial inertia element. -/
private theorem isUnramifiedClassAt_or_of_forall_mem_inertia {u u' : Lˣ} {t : L} {sb r r' : F}
    (hsb : sb ^ 2 = algebraMap ℚ F b) (hr : r ^ 2 = algebraMap L F u)
    (hr' : r' ^ 2 = algebraMap L F u') (hrr' : r * r' = algebraMap L F t * sb)
    (hgen : ∀ σ : F ≃ₐ[L] F, σ sb = sb → σ r = r → σ = 1)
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
  refine .inr (isUnramifiedClassAt_of_forall_mem_inertia v w hsb hr' (fun σ hσb hσr ↦ ?_)
    fun σ hσ ↦ ?_)
  · refine hgen σ hσb (mul_right_cancel₀ (hne hr') ?_)
    nth_rw 1 [← hσr]
    rw [← map_mul, hrr', map_mul, hσb, σ.commutes]
  · rcases σ.apply_eq_or_eq_neg_of_sq_eq hsbL with h1 | h1
    · rw [hI σ hσ h1, AlgEquiv.one_apply]
    · have h2 := hI (σ * σ₀) (mul_mem hσ hσ₀) (by simp [hnegb, h1])
      simpa [hfix] using congrArg (· r') h2

end Unramified

/-- If an automorphism sends `r` to `± r` and fixes `r r'` and `r + r'`, where `r² ≠ r'²`, then it
fixes `r`. -/
private theorem apply_eq_self_of_apply_add_eq {F : Type*} [Field F] [CharZero F] {G : Type*}
    [FunLike G F F] [RingHomClass G F F] {σ : G} {r r' : F} (h : σ r = r ∨ σ r = -r)
    (hmul : σ (r * r') = r * r') (hadd : σ (r + r') = r + r') (hne : r ^ 2 ≠ r' ^ 2) :
    σ r = r := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact map_zero σ
  refine h.resolve_right fun hneg ↦ hne ?_
  rw [map_mul, hneg] at hmul
  rw [map_add, hneg] at hadd
  have h1 : σ r' = -r' := mul_left_cancel₀ hr (by linear_combination -hmul)
  have h2 : r + r' = 0 := self_eq_neg.mp (by linear_combination -hadd + h1)
  linear_combination (r - r') * h2

/-- Let `F` be a conic field of `(a, b)` at `(x, y, z)` that is unramified over `ℚ(√(ab))` at `2`,
let `v` be a place of `L = ℚ(√a)` above `2`, and let `β = x + y √a` and `β' = x - y √a`. If
`b ≡ 1 mod 4`, then `β` is an unramified class at `v`. If `a ≡ 1 mod 4`, then `β` or `β'` is.

If `b ≡ 1 mod 4`, the inertia elements that fix `√a` fix `√β`. If `a ≡ 1 mod 4`, then exchanging `a`
and `b` shows that the inertia elements that fix `√b` fix `√β + √β'`; as they also fix
`√β √β' = z √b`, they fix `√β` and `√β'`. So there is at most one other inertia element, and it
negates `√β √β'`. -/
private theorem isUnramifiedClassAt_or (v : HeightOneSpectrum (𝓞 L))
    [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] {F : Type*} [Field F] [Algebra ℚ F]
    (hF : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (ha1 : a ≠ 1) (hb : Squarefree b)
    (hb1 : b ≠ 1) (h2 : IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2)
    (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) {β β' : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hβ' : (β' : L) = algebraMap ℚ L x + algebraMap ℚ L y * -α) :
    (b % 4 = 1 → IsUnramifiedClassAt v b F β) ∧
      (a % 4 = 1 → IsUnramifiedClassAt v b F β ∨ IsUnramifiedClassAt v b F β') := by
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
  have hpt := (isConicFieldOf_iff.mp hF).2.1
  obtain ⟨r', hr', hrr'⟩ := exists_sq_eq_sub_and_mul_eq hsa hsb hpt hr (.inl hns)
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 L) (𝓞 F) v
  have : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hw
  have : w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := .trans w.asIdeal v.asIdeal _
  have hrL : r ^ 2 = algebraMap L F β := by
    simp only [hr, hβ, map_add, map_mul, ← IsScalarTower.algebraMap_apply]
  have hrL' : r' ^ 2 = algebraMap L F β' := by
    simp only [hr', hβ', map_add, map_mul, ← IsScalarTower.algebraMap_apply, map_neg, mul_neg,
      sub_eq_add_neg]
  have hgen (σ : F ≃ₐ[L] F) (hσb : σ sb = sb) (hσr : σ r = r) : σ = 1 := by
    refine AlgEquiv.restrictScalars_injective ℚ
      (TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htopF ?_)
    rintro _ (rfl | rfl | rfl)
    exacts [σ.commutes α, hσb, hσr]
  have hmem {σ : F ≃ₐ[L] F} (hσ : σ ∈ w.asIdeal.inertia (F ≃ₐ[L] F)) :
      σ.restrictScalars ℚ ∈ w.asIdeal.inertia (F ≃ₐ[ℚ] F) := hσ
  refine ⟨fun hb4 ↦ ?_, fun ha4 ↦ ?_⟩
  · have h := (hF.isUnramifiedOverQuadAt_two_iff_forall_mem_inertia ha ha1 hb4 (.id ℚ F) hsa hr
      w.asIdeal).mp h2
    exact isUnramifiedClassAt_of_forall_mem_inertia v w hsb hrL hgen
      fun σ hσ ↦ h _ (hmem hσ) (σ.commutes α)
  · have hsum : (r + r') ^ 2 = algebraMap ℚ F (2 * x) + algebraMap ℚ F (2 * z) * sb := by
      simp only [map_mul, map_ofNat]
      linear_combination hr + hr' + 2 * hrr'
    rw [mul_comm] at h2
    have h := ((hF.swap hns hnsb).isUnramifiedOverQuadAt_two_iff_forall_mem_inertia hb hb1 ha4
      (.id ℚ F) hsb hsum w.asIdeal).mp h2
    have hzL : r * r' = algebraMap L F (algebraMap ℚ L z) * sb := by
      rw [hrr', ← IsScalarTower.algebraMap_apply]
    refine isUnramifiedClassAt_or_of_forall_mem_inertia v w hsb hrL hrL' hzL hgen fun σ hσ hσb ↦
      hgen σ hσb (apply_eq_self_of_apply_add_eq (σ.apply_eq_or_eq_neg_of_sq_eq hrL)
        (by rw [hzL, map_mul, σ.commutes, hσb]) (h _ (hmem hσ) hσb) fun hrr ↦ ?_)
    have h4 : algebraMap ℚ F y * algebraMap L F α = 0 := by
      refine (mul_eq_zero_iff_left (two_ne_zero (α := F))).mp ?_
      linear_combination hrr - hr + hr'
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact hF.y_ne_zero hnsb (by simpa using h5)
    · exact ha.ne_zero (by simpa [h5, eq_comm] using hsa)

/-! ### Two-minimal conic fields -/

section TwoMinimal

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- If a conic field of `(a, b)` at `(x, y, z)` is two-minimal for `(a, b)`, then `β = x + y √a`
lies in the square class of some `β₀ ∈ 1 + 2ℤ[√a]` or in that of `b β₀`, by Kummer theory for
`F = L(√b, √β) = L(√b, √β₀)` over `L = ℚ(√a)`. -/
private theorem exists_isSquare_mul_of_isTwoMinimalAt (hF : IsConicFieldOf (a : ℚ) b x y z F)
    (hns : ¬IsSquare (a : ℚ)) (hmin : IsTwoMinimalAt a b F) (hα : α ^ 2 = algebraMap ℚ L a)
    (htop : adjoin ℚ {α} = ⊤) :
    ∃ u v : ℤ, IsSquare ((algebraMap ℚ L x + algebraMap ℚ L y * α) * (2 * u + 1 + 2 * v * α)) ∨
      IsSquare ((b : L) *
        ((algebraMap ℚ L x + algebraMap ℚ L y * α) * (2 * u + 1 + 2 * v * α))) := by
  have := hF.numberField
  obtain rfl : ‹Algebra ℚ F› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := hF.isGalois
  obtain ⟨φ⟩ := hF.nonempty_algHom hα htop
  let _ : Algebra L F := φ.toRingHom.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ L F
  obtain ⟨sd, sb, r₀, u, v, hsd, hsb, hr₀, htop₀⟩ := isTwoMinimalAt_iff.mp hmin
  have hsa : algebraMap L F α ^ 2 = algebraMap ℚ F a := by
    rw [← map_pow, hα, ← IsScalarTower.algebraMap_apply]
  obtain ⟨r, hr, htop₁⟩ := hF.exists_sq_eq_and_adjoin_eq_top hns hsa (sb := sb) (by simpa using hsb)
  -- Replacing `v` by `-v` if necessary, `√a` is the image of `α`.
  obtain ⟨v', hv', hsd'⟩ : ∃ v' : ℤ, (v' : F) * algebraMap L F α = v * sd ∧
      (algebraMap L F α = sd ∨ algebraMap L F α = -sd) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsa.trans (by simpa using hsd.symm)) with h | h
    exacts [⟨v, by rw [h], .inl h⟩, ⟨-v, by rw [h]; push_cast; ring, .inr h⟩]
  refine ⟨u, v', isSquare_mul_or_isSquare_mul_mul_of_forall_apply_eq_iff (F := F) (s := sb)
    (r := r) (r' := r₀) (by simpa using hsb) ?_ ?_ fun σ hσ ↦ ?_⟩
  · rw [hr, map_add, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  · simp only [map_add, map_mul, map_ofNat, map_one, map_intCast]
    linear_combination hr₀ - 2 * hv'
  -- An automorphism that fixes `√b` and one of `√β`, `√β₀` is the identity.
  have hone {ρ s : F} (hs : adjoin ℚ {s, sb, ρ} = ⊤) (hσs : σ s = s) (hσρ : σ ρ = ρ) : σ = 1 := by
    refine AlgEquiv.restrictScalars_injective ℚ
      (TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top hs ?_)
    rintro _ (rfl | rfl | rfl)
    exacts [hσs, hσ, hσρ]
  have hσd : σ sd = sd := by
    rcases hsd' with h | h
    · rw [← h, σ.commutes]
    · rw [← neg_eq_iff_eq_neg.mpr h, map_neg, σ.commutes]
  exact ⟨fun h ↦ by rw [hone htop₁ (σ.commutes α) h, AlgEquiv.one_apply],
    fun h ↦ by rw [hone htop₀ hσd h, AlgEquiv.one_apply]⟩

/-- If `F` is minimally ramified for `(a, b)` at `(x, y, z)`, with `a ≡ 3 mod 4` and `b ≡ 5 mod 8`,
then `β = x + y √a` lies in the square class of an element of `1 + 2ℤ[√a]`. -/
private theorem IsMinRamifiedOf.exists_isSquare_mul (hF : IsMinRamifiedOf a b x y z F)
    (hns : ¬IsSquare (a : ℚ)) (ha : a % 4 = 3) (hb : b % 8 = 5) (hα : α ^ 2 = algebraMap ℚ L a)
    (htop : adjoin ℚ {α} = ⊤) {β : Lˣ} (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α) :
    ∃ (B : Lˣ) (m n : ℤ), (B : L) = 2 * m + 1 + 2 * n * α ∧ IsSquare (β * B) := by
  obtain ⟨u, v, huv⟩ := exists_isSquare_mul_of_isTwoMinimalAt hF.isConicFieldOf hns
    (hF.isTwoMinimalAt ha hb) hα htop
  have hne (m n : ℤ) : (2 * m + 1 + 2 * n * α : L) ≠ 0 := fun h0 ↦ by
    have := ((algebraMap_add_algebraMap_mul_eq_zero_iff hns hα (A := 2 * m + 1)
      (B := 2 * n)).mp (by simpa using h0)).1
    norm_cast at this
    omega
  rw [← hβ] at huv
  rcases huv with hs | hs
  · exact ⟨Units.mk0 _ (hne u v), u, v, rfl, Units.isSquare_coe_iff.mp (by simpa using hs)⟩
  · -- The factor `b` is odd, so it can be absorbed.
    obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j + 1 := ⟨b / 2, by omega⟩
    refine ⟨Units.mk0 _ (hne ((2 * j + 1) * u + j) ((2 * j + 1) * v)), _, _, rfl,
      Units.isSquare_coe_iff.mp ?_⟩
    convert hs using 1
    simp only [Units.val_mul, Units.val_mk0]
    push_cast
    ring

/-- A binary quadratic form with odd coefficients takes values of even valuation at `2`. -/
private theorem even_padicValRat_two_of_odd {A B C : ℤ} (hA : Odd A) (hB : Odd B) (hC : Odd C)
    {p q : ℚ} : Even (padicValRat 2 (A * p ^ 2 + B * (p * q) + C * q ^ 2)) := by
  by_cases h0 : (p, q, (0 : ℚ)) = 0
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simpa using h0
    simp
  obtain ⟨g, P, Q, R, hg, rfl, rfl, hR, u, v, w, hprim⟩ := Rat.exists_eq_mul_intCast_primitive h0
  obtain rfl : R = 0 := by simpa [hg] using hR.symm
  have hodd : Odd (A * P ^ 2 + B * (P * Q) + C * Q ^ 2) := by
    have h : Odd P ∨ Odd Q := by
      by_contra! h
      have := ((h.1.mul_left u).add (h.2.mul_left v)).add (by simp : Even (w * 0))
      rw [hprim] at this
      exact Int.not_even_one this
    rcases Int.even_or_odd P with hP | hP
    · have hQ := h.resolve_left (Int.not_odd_iff_even.mpr hP)
      exact (((hP.pow_of_ne_zero two_ne_zero).mul_left A).add
        ((hP.mul_right Q).mul_left B)).add_odd (hC.mul hQ.pow)
    rcases Int.even_or_odd Q with hQ | hQ
    · exact ((hA.mul hP.pow).add_even ((hQ.mul_left P).mul_left B)).add_even
        ((hQ.pow_of_ne_zero two_ne_zero).mul_left C)
    · exact ((hA.mul hP.pow).add_odd (hB.mul (hP.mul hQ))).add_odd (hC.mul hQ.pow)
  have h1 : (A : ℚ) * (g * P) ^ 2 + B * (g * P * (g * Q)) + C * (g * Q) ^ 2 =
      ((A * P ^ 2 + B * (P * Q) + C * Q ^ 2 : ℤ) : ℚ) * g ^ 2 := by
    push_cast
    ring
  have h2 : padicValInt 2 (A * P ^ 2 + B * (P * Q) + C * Q ^ 2) = 0 :=
    padicValInt.eq_zero_of_not_dvd (by exact_mod_cast Int.two_dvd_ne_zero.mpr (Int.odd_iff.mp hodd))
  rw [h1, padicValRat.mul (Int.cast_ne_zero.mpr (by rintro h; simp [h] at hodd))
    (pow_ne_zero 2 hg), padicValRat.of_int, h2, padicValRat.pow]
  simp

/-- The arithmetic behind `even_padicValRat_two_of_isTwoMinimalAt`: the hypotheses `h1` and `h2`
are the coordinates of `ε (2x + 2z √b) ((2u + 1) + 2v √b) = (p + q √b)²`. -/
private theorem even_padicValRat_two_of_coord {ε u v : ℤ} {p q : ℚ} (ha : a % 8 = 5) (hb : Odd b)
    (hε : Odd ε) (hy : y ≠ 0) (hz0 : z ≠ 0) (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0)
    (h1 : ε * (2 * x * (2 * u + 1) + 4 * v * z * b) - (p ^ 2 + b * q ^ 2) = 0)
    (h2 : ε * (4 * v * x + 2 * z * (2 * u + 1)) - 2 * p * q = 0) : Even (padicValRat 2 z) := by
  have hε0 : (ε : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hε)
  -- The norms show that `a N` is a square for `N = (2u + 1)² - 4 b v²`, so `v` is odd.
  set N : ℤ := (2 * u + 1) ^ 2 - 4 * b * v ^ 2 with hN
  have hsq : IsSquare (a * N) := by
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨(p ^ 2 - b * q ^ 2) / (2 * ε * y), ?_⟩
    rw [hN]
    push_cast
    field_simp
    linear_combination (p ^ 2 + b * q ^ 2 + ε * (2 * x * (2 * u + 1) + 4 * v * z * b)) * h1 -
      b * (2 * p * q + ε * (4 * v * x + 2 * z * (2 * u + 1))) * h2 -
      4 * ε ^ 2 * ((2 * u + 1) ^ 2 - 4 * b * v ^ 2) * hpt
  have hNodd : Odd N := by
    rw [hN, show (4 : ℤ) * b * v ^ 2 = 2 * (2 * b * v ^ 2) by ring]
    exact (odd_two_mul_add_one u).pow.sub_even (even_two_mul _)
  have hv : Odd v := by
    have hodd8 {n : ℤ} (hn : Odd n) : n ^ 2 % 8 = 1 := by
      have := Int.eight_dvd_sq_sub_one_of_odd hn
      omega
    obtain ⟨m, hm⟩ := hsq
    have hm8 := hodd8 (Int.odd_mul.mp (hm ▸ (Int.odd_iff.mpr (by omega)).mul hNodd)).1
    rw [sq, ← hm, Int.mul_emod, ha] at hm8
    by_contra hv
    obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.mp hv
    have hN8 : N = (2 * u + 1) ^ 2 - 8 * (2 * b * k ^ 2) := by rw [hN]; ring
    have := hodd8 (odd_two_mul_add_one u)
    omega
  -- The coordinates give `ε N z` as a value of a form with odd coefficients.
  have hz : ((ε * N : ℤ) : ℚ) * z =
      ((-v : ℤ) : ℚ) * p ^ 2 + ((2 * u + 1 : ℤ) : ℚ) * (p * q) + ((-v * b : ℤ) : ℚ) * q ^ 2 := by
    rw [hN]
    push_cast
    linear_combination (2 * u + 1) / 2 * h2 - v * h1
  have hεN : Odd (ε * N) := hε.mul hNodd
  have hval := even_padicValRat_two_of_odd hv.neg (odd_two_mul_add_one u) (hv.neg.mul hb)
    (p := p) (q := q)
  rwa [← hz, padicValRat.mul (Int.cast_ne_zero.mpr (by rintro h; simp [h] at hεN))
    hz0, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd
      (by exact_mod_cast Int.two_dvd_ne_zero.mpr (Int.odd_iff.mp hεN)), Nat.cast_zero,
    zero_add] at hval

/-- Let `a ≡ 5 mod 8`, `b` odd, and let a conic field of `(a, b)` at `(x, y, z)` be two-minimal for
`(b, a)`. Then `z` has even valuation at `2`. In `ℚ(√b)`, the element `2x + 2z √b` of norm `4 a y²`
is, up to a factor `a`, a square times some `(2u + 1) + 2v √b`. Comparing norms gives `v` odd, and
then `z` is, up to an odd integer, a value of a binary quadratic form with odd coefficients. -/
private theorem even_padicValRat_two_of_isTwoMinimalAt (hF : IsConicFieldOf (a : ℚ) b x y z F)
    (hns : ¬IsSquare (a : ℚ)) (hnsb : ¬IsSquare (b : ℚ)) (hmin : IsTwoMinimalAt b a F)
    (ha : a % 8 = 5) (hb : Odd b) : Even (padicValRat 2 z) := by
  have hF' := hF.swap hns hnsb
  have := hF.numberField
  obtain rfl : ‹Algebra ℚ F› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨-, -, -, sb, -, -, hsb, -⟩ := isConicFieldOf_iff.mp hF
  have hg : AdjoinSimple.gen ℚ sb ^ 2 = algebraMap ℚ ℚ⟮sb⟯ b :=
    _root_.IntermediateField.AdjoinSimple.gen_pow_eq_algebraMap_iff.mpr hsb
  set g := AdjoinSimple.gen ℚ sb
  have hgtop : adjoin ℚ {g} = ⊤ := _root_.IntermediateField.adjoin_adjoinSimple_gen_eq_top sb
  obtain ⟨u, v, huv⟩ := exists_isSquare_mul_of_isTwoMinimalAt hF' hnsb hmin hg hgtop
  -- So `ε (2x + 2z √b) ((2u + 1) + 2v √b) = (p + q √b)²` with `ε = 1` or `ε = a`.
  obtain ⟨ε, p, q, hε, h⟩ : ∃ (ε : ℤ) (p q : ℚ), (ε = 1 ∨ ε = a) ∧
      algebraMap ℚ ℚ⟮sb⟯ ε * ((algebraMap ℚ _ (2 * x) + algebraMap ℚ _ (2 * z) * g) *
        (2 * u + 1 + 2 * v * g)) = (algebraMap ℚ _ p + algebraMap ℚ _ q * g) ^ 2 := by
    have hrep (s : ℚ⟮sb⟯) : ∃ p q : ℚ, s = algebraMap ℚ _ p + algebraMap ℚ _ q * g := by
      have hs : s ∈ (⊥ : IntermediateField ℚ ℚ⟮sb⟯) ⊔ adjoin ℚ {g} := by simp [hgtop]
      obtain ⟨p, q, hp, hq, rfl⟩ := TauCeti.IntermediateField.exists_add_mul_of_mem_sup_adjoin_sq
        (hg ▸ IntermediateField.algebraMap_mem _ _) hs
      obtain ⟨p, rfl⟩ := IntermediateField.mem_bot.mp hp
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hq
      exact ⟨p, q, rfl⟩
    rcases huv with ⟨s, hs⟩ | ⟨s, hs⟩ <;> obtain ⟨p, q, rfl⟩ := hrep s
    · exact ⟨1, p, q, .inl rfl, by simpa [sq] using hs⟩
    · exact ⟨a, p, q, .inr rfl, by simpa [sq] using hs⟩
  -- Compare coordinates.
  obtain ⟨h1, h2⟩ := (algebraMap_add_algebraMap_mul_eq_zero_iff hnsb hg
    (A := ε * (2 * x * (2 * u + 1) + 4 * v * z * b) - (p ^ 2 + b * q ^ 2))
    (B := ε * (4 * v * x + 2 * z * (2 * u + 1)) - 2 * p * q)).mp (by
      simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one, map_intCast] at h hg ⊢
      linear_combination h - (4 * ε * v * algebraMap ℚ ℚ⟮sb⟯ z - algebraMap ℚ ℚ⟮sb⟯ q ^ 2) * hg)
  have hεodd : Odd ε := by
    rcases hε with rfl | rfl
    exacts [odd_one, Int.odd_iff.mpr (by omega)]
  exact even_padicValRat_two_of_coord ha hb hεodd (hF.y_ne_zero hnsb) (hF.z_ne_zero hns)
    (isConicFieldOf_iff.mp hF).2.1 h1 h2

end TwoMinimal

/-! ### Symbols of elements of `1 + 2ℤ[√a]` -/

section Deep

variable (v : HeightOneSpectrum (𝓞 L)) [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})]

omit [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] in
/-- A square root of an integer has valuation at most one. -/
private theorem valuation_le_one_of_sq_eq (hα : α ^ 2 = a) : v.valuation L α ≤ 1 := by
  refine (pow_le_one_iff_of_nonneg zero_le two_ne_zero).mp ?_
  rw [← map_pow, hα]
  exact valuation_intCast_le_one v a

/-- For odd `a`, the element `√a - 1` lies in the maximal ideal at a place above `2`, since its
square lies in `2ℤ[√a]`. -/
private theorem valuation_sub_one_lt_one (ha : Odd a) (hα : α ^ 2 = a) :
    v.valuation L (α - 1) < 1 := by
  obtain ⟨j, hj⟩ := ha
  refine (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp ?_
  rw [← map_pow, show (α - 1) ^ 2 = 2 * ((j + 1 : ℤ) - α) by
    rw [hj] at hα; push_cast at hα ⊢; linear_combination hα, map_mul]
  exact mul_lt_one_of_lt_of_le (valuation_two_lt_one v) ((v.valuation L).map_sub_le
    (valuation_intCast_le_one v _) (valuation_le_one_of_sq_eq v hα))

/-- For odd `a`, the elements `A = 1 + 2 (m + n √a)` with `m + n` even and `B` of `1 + 2ℤ[√a]` have
trivial symbol above `2`, since `m + n √a` lies in the maximal ideal. -/
private theorem hilbertSymbol_eq_one_of_even_add (ha : Odd a) (hα : α ^ 2 = a) {A B : Lˣ}
    {m n k l : ℤ} (hA : (A : L) = 2 * m + 1 + 2 * n * α) (hB : (B : L) = 2 * k + 1 + 2 * l * α)
    (hmn : Even (m + n)) :
    hilbertSymbol (v.unitAtFinitePlace A) (v.unitAtFinitePlace B) = 1 := by
  refine hilbertSymbol_unitAtFinitePlace_eq_one_of_valuation_lt v ?_
  obtain ⟨j, hj⟩ := hmn
  have hm : (m : L) + n * α = 2 * j + n * (α - 1) := by
    have : (m : L) + n = j + j := by exact_mod_cast hj
    linear_combination this
  have h4 : 0 < v.valuation L 4 := pos_iff_ne_zero.mpr
    ((Valuation.ne_zero_iff _).mpr (by norm_num))
  rw [show ((A : L) - 1) * (B - 1) = 4 * ((m + n * α) * (k + l * α)) by rw [hA, hB]; ring,
    map_mul, map_mul]
  have hint := valuation_intCast_le_one v
  refine mul_lt_of_lt_one_right h4 (mul_lt_one_of_lt_of_le ?_ ?_)
  · rw [hm]
    refine (v.valuation L).map_add_lt ?_ ?_ <;> rw [map_mul]
    exacts [mul_lt_one_of_lt_of_le (valuation_two_lt_one v) (hint j),
      (mul_comm _ _).trans_lt (mul_lt_one_of_lt_of_le (valuation_sub_one_lt_one v ha hα) (hint n))]
  · refine (v.valuation L).map_add_le (hint k) ?_
    rw [map_mul]
    exact mul_le_one (hint l) (valuation_le_one_of_sq_eq v hα)

/-- **Symbols on `1 + 2ℤ[√a]`.** If `a ≡ 3 mod 4`, the Hilbert symbols of elements of `1 + 2ℤ[√a]`
at a place above `2` are trivial. After multiplying `A = 1 + 2 (m + n √a)` by the square
`a = (√a)²` if necessary, `m + n` is even. -/
private theorem hilbertSymbol_eq_one_of_eq_one_add_two_mul (ha : a % 4 = 3)
    (hα : α ^ 2 = algebraMap ℚ L a) {A B : Lˣ} {m n k l : ℤ}
    (hA : (A : L) = 2 * m + 1 + 2 * n * α) (hB : (B : L) = 2 * k + 1 + 2 * l * α) :
    hilbertSymbol (v.unitAtFinitePlace A) (v.unitAtFinitePlace B) = 1 := by
  have hα' : α ^ 2 = a := by simpa using hα
  have hodd : Odd a := Int.odd_iff.mpr (by omega)
  rcases Int.even_or_odd (m + n) with hmn | hmn
  · exact hilbertSymbol_eq_one_of_even_add v hodd hα' hA hB hmn
  have hα0 : α ≠ 0 := by
    rintro rfl
    have : a = 0 := by simpa [eq_comm] using hα'
    omega
  obtain ⟨j, hj⟩ : ∃ j, a = 4 * j + 3 := ⟨a / 4, by omega⟩
  rw [← hilbertSymbol_mul_sq_left _ _ (v.unitAtFinitePlace (Units.mk0 α hα0)), ← map_pow, ← map_mul]
  refine hilbertSymbol_eq_one_of_even_add v hodd hα' (m := a * m + 2 * j + 1) (n := a * n)
    ?_ hB ?_
  · have : (a : L) = 4 * j + 3 := by exact_mod_cast hj
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, hα', hA]
    push_cast
    linear_combination this
  · rw [show a * m + 2 * j + 1 + a * n = a * (m + n) + 1 + 2 * j by ring]
    exact (hodd.mul hmn).add_one.add (even_two_mul j)

end Deep

/-! ### The three cases -/

section Cases

variable {F F' : Type*} [Field F] [Algebra ℚ F] [Field F'] [Algebra ℚ F'] {x' y' z' : ℚ}
  (v : HeightOneSpectrum (𝓞 L)) [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})]

/-- If an unramified class `u` at `v` goes with the conic field `F` of `(a, b)`, and `(b, c)` is a
pair of squarefree integers whose conic has a rational point, then `(u, c)_v = 1` exactly when the
contribution of `2` to the Rédei value of `F` at `c` vanishes. Here `v` has residue degree one, and
ramification index one unless `b ≡ 1 mod 8`. -/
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
    have hb4 : b % 4 ≠ 0 := fun h ↦ TauCeti.Int.not_four_dvd_of_squarefree hb (by omega)
    have hc4 : c % 4 ≠ 0 := fun h ↦ TauCeti.Int.not_four_dvd_of_squarefree hc (by omega)
    by_cases hb1 : b % 4 = 1
    · exact .inl (emod_eight_eq_one_of_conicSymbol_eq_one (m := c) (by omega) hb1
        (by rwa [conicSymbol_comm]))
    · exact .inr ⟨he.resolve_left hb1, by omega⟩
  · simp [h2]

/-- The valuation of a squarefree integer at an unramified place above `2`. -/
private theorem even_log_valuation_intCast_iff (hc : Squarefree c)
    (he : v.asIdeal.ramificationIdx ℤ = 1) {C : Lˣ} (hC : (C : L) = algebraMap ℚ L c) :
    Even (log (v.valuation L (C : L))) ↔ ¬(2 : ℤ) ∣ c := by
  have : v.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by simpa
  have h := Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree (p := 2) hc
  rw [hC, v.valuation_algebraMap_rat (p := 2) (Int.cast_ne_zero.mpr hc.ne_zero), log_exp, he,
    ← Int.not_odd_iff_even, not_iff_not]
  simpa using h

omit [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] in
/-- If `β β' = D z²`, then `(β', t)_v = (β, t)_v (D, t)_v`. -/
private theorem hilbertSymbol_eq_mul_of_mul_eq {β β' D : Lˣ} (hz : z ≠ 0)
    (h : (β * β' : L) = D * algebraMap ℚ L z ^ 2) (t : (v.adicCompletion L)ˣ) :
    hilbertSymbol (v.unitAtFinitePlace β') t =
      hilbertSymbol (v.unitAtFinitePlace β) t * hilbertSymbol (v.unitAtFinitePlace D) t := by
  have h1 : β * β' = D * Units.mk0 (algebraMap ℚ L z) (by simpa using hz) ^ 2 :=
    Units.ext (by simpa using h)
  have h2 := hilbertSymbol_mul_left_adicCompletion v (v.unitAtFinitePlace β)
    (v.unitAtFinitePlace β') t
  rw [← map_mul, h1, map_mul, map_pow, hilbertSymbol_mul_sq_left] at h2
  rw [h2, ← mul_assoc, Int.units_mul_self, one_mul]

omit [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] in
/-- If `β β' = B z²` and `γ γ' = C z'²` with `(B, C)_v = 1`, then `(β, γ)_v (β', γ')_v` is
`(β, C)_v (g, B)_v` for both `g = γ` and `g = γ'`. -/
private theorem hilbertSymbol_mul_hilbertSymbol_eq {β β' γ γ' B C g : Lˣ} (hz : z ≠ 0)
    (hz' : z' ≠ 0) (hβ : (β * β' : L) = B * algebraMap ℚ L z ^ 2)
    (hγ : (γ * γ' : L) = C * algebraMap ℚ L z' ^ 2)
    (hBC : hilbertSymbol (v.unitAtFinitePlace B) (v.unitAtFinitePlace C) = 1)
    (hg : g = γ ∨ g = γ') :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) *
        hilbertSymbol (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ') =
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace C) *
        hilbertSymbol (v.unitAtFinitePlace g) (v.unitAtFinitePlace B) := by
  have : Invertible (2 : v.adicCompletion L) := invertibleOfNonzero two_ne_zero
  rw [hilbertSymbol_eq_mul_of_mul_eq v hz hβ]
  simp only [hilbertSymbol_comm _ (v.unitAtFinitePlace γ'), hilbertSymbol_eq_mul_of_mul_eq v hz' hγ]
  simp only [hilbertSymbol_comm (v.unitAtFinitePlace C), hBC, mul_one]
  rcases hg with rfl | rfl
  · rw [hilbertSymbol_comm (v.unitAtFinitePlace β)]
    generalize hilbertSymbol (v.unitAtFinitePlace g) (v.unitAtFinitePlace β) = p,
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace C) = q,
      hilbertSymbol (v.unitAtFinitePlace g) (v.unitAtFinitePlace B) = r
    revert p q r
    decide
  · rw [hilbertSymbol_eq_mul_of_mul_eq v hz' hγ, hilbertSymbol_comm (v.unitAtFinitePlace C), hBC,
      hilbertSymbol_comm (v.unitAtFinitePlace β)]
    generalize hilbertSymbol (v.unitAtFinitePlace γ) (v.unitAtFinitePlace β) = p,
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace C) = q,
      hilbertSymbol (v.unitAtFinitePlace γ) (v.unitAtFinitePlace B) = r
    revert p q r
    decide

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
  have hunit {d : ℤ} (hd : Squarefree d) : algebraMap ℚ L d ≠ 0 := by simpa using hd.ne_zero
  let B : Lˣ := Units.mk0 _ (hunit h.squarefree₂)
  let C : Lˣ := Units.mk0 _ (hunit h.squarefree₃)
  have hBC : hilbertSymbol (v.unitAtFinitePlace B) (v.unitAtFinitePlace C) = 1 :=
    hilbertSymbol_unitAtFinitePlace_eq_one_of_conicSymbol_eq_one h.conicSymbol_eq_one₂₃
      (Units.val_mk0 _) (Units.val_mk0 _)
  obtain ⟨g, hg, hgγ⟩ : ∃ g, IsUnramifiedClassAt v c F' g ∧ (g = γ ∨ g = γ') :=
    hγ.elim (fun h ↦ ⟨γ, h, .inl rfl⟩) fun h ↦ ⟨γ', h, .inr rfl⟩
  rw [hilbertSymbol_mul_hilbertSymbol_eq v hz hz' (B := B) (C := C)
    (by rw [hβN, map_mul, map_pow]; rfl)
    (by rw [hγN, map_mul, map_pow]; rfl) hBC hgγ]
  have hSβ := hilbertSymbol_eq_one_iff_ite_eq_zero (C := C) hβ h.squarefree₂ h.squarefree₃
    h.conicSymbol_eq_one₂₃ hf (.inr he)
    (even_log_valuation_intCast_iff v h.squarefree₃ he (Units.val_mk0 _))
  have hSg := hilbertSymbol_eq_one_iff_ite_eq_zero (C := B) hg h.squarefree₃ h.squarefree₂
    (by rw [conicSymbol_comm, h.conicSymbol_eq_one₂₃]) hf (.inr he)
    (even_log_valuation_intCast_iff v h.squarefree₂ he (Units.val_mk0 _))
  revert hSβ hSg
  generalize hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace C) = p,
    hilbertSymbol (v.unitAtFinitePlace g) (v.unitAtFinitePlace B) = q,
    (if (2 : ℤ) ∣ c then splitDefect F 2 else 0) = s,
    (if (2 : ℤ) ∣ b then splitDefect F' 2 else 0) = t
  revert p q s t
  decide

/-- At a ramified place `v` above `2` that is stable under the conjugation `τ`, an element of norm
`c z²` has even valuation exactly when `c` is odd. -/
private theorem even_log_valuation_iff_of_ramificationIdx_eq_two {τ : L ≃ₐ[ℚ] L} (hc : Squarefree c)
    (hz : z ≠ 0) (hv : τ • v = v) (he : v.asIdeal.ramificationIdx ℤ = 2) {t : L}
    (ht : t * τ t = algebraMap ℚ L (c * z ^ 2)) :
    Even (log (v.valuation L t)) ↔ ¬(2 : ℤ) ∣ c := by
  have hq : (c : ℚ) * z ^ 2 ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hc.ne_zero) (pow_ne_zero 2 hz)
  have h := two_mul_log_valuation_eq v hv hq ht
  rw [he, Nat.cast_ofNat, ← mul_neg] at h
  rw [mul_left_cancel₀ two_ne_zero h, even_neg, ← Int.not_odd_iff_even,
    odd_padicValRat_mul_sq_iff hz, Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree hc,
    Nat.cast_ofNat]

/-- **The inert case**, for `b ≡ 1 mod 4` and odd `c`: if `a ≡ 5 mod 8`, then `(β, γ)_v = 1` at the
place `v` above `2`. -/
private theorem hilbertSymbol_eq_one_of_inert (h : IsRedeiAdmissible a b c) {τ : L ≃ₐ[ℚ] L}
    (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) (hτα : τ α = -α) {β γ : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (hv : τ • v = v)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (ha : a % 8 = 5) (hb : b % 4 = 1) (hc : Odd c) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) = 1 := by
  have hns := h.not_isSquare_left
  obtain ⟨γ', hγ', -, hγτ, hγN⟩ :=
    exists_conj_mul_eq_of_sq_eq (isConicFieldOf_iff.mp hF'.isConicFieldOf).2.1 hα hτα hγ
  obtain ⟨β', hβ', -⟩ :=
    exists_conj_mul_eq_of_sq_eq (isConicFieldOf_iff.mp hF.isConicFieldOf).2.1 hα hτα hβ
  have hcls := (isUnramifiedClassAt_or v hF.isConicFieldOf h.squarefree₁ h.ne_one₁ h.squarefree₂
    h.ne_one₂ (hF.isUnramifiedOverQuadAt_two (.inl ⟨by omega, hb⟩)) hα htop hβ hβ').1 hb
  refine (hcls.hilbertSymbol_eq_one_iff γ).mpr (.inr ?_)
  have hc2 := Int.odd_iff.mp hc
  rcases (by omega : c % 4 = 1 ∨ c % 4 = 3) with hc4 | hc4
  · exact ((isUnramifiedClassAt_or v hF'.isConicFieldOf h.squarefree₁ h.ne_one₁ h.squarefree₃
      h.ne_one₃ (hF'.isUnramifiedOverQuadAt_two (.inl ⟨by omega, hc4⟩)) hα htop hγ hγ').1
        hc4).even_log_valuation
  · -- Here `v_2(z')` is even, and it is the valuation of `γ` up to sign.
    have hz := even_padicValRat_two_of_isTwoMinimalAt hF'.isConicFieldOf hns
      h.swap_right.swap_left.not_isSquare_left (hF'.isTwoMinimalAt_swap hc4 ha) ha hc
    have hz0 := hF'.isConicFieldOf.z_ne_zero hns
    have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.squarefree₃.ne_zero
    have h2 := two_mul_log_valuation_eq v hv (mul_ne_zero hc0 (pow_ne_zero 2 hz0))
      (t := γ) (by rw [hγτ, hγN])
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
private theorem hilbertSymbol_eq_one_of_isTwoMinimalAt (h : IsRedeiAdmissible a b c)
    (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) {β γ : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (ha : a % 4 = 3) (hb : b % 8 = 5) (hc : c % 8 = 5) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) = 1 := by
  have hns := h.not_isSquare_left
  obtain ⟨B, m, n, hB, hβB⟩ := hF.exists_isSquare_mul hns ha hb hα htop hβ
  obtain ⟨C, k, l, hC, hγC⟩ := hF'.exists_isSquare_mul hns ha hc hα htop hγ
  rw [hilbertSymbol_congr_sq _ (v.unitAtFinitePlace B) _ (v.unitAtFinitePlace C)
    (by rw [← map_mul]; exact hβB.map _) (by rw [← map_mul]; exact hγC.map _)]
  exact hilbertSymbol_eq_one_of_eq_one_add_two_mul v ha hα hB hC

/-- **The inert case.** If `a ≡ 5 mod 8`, then `b` and `c` are odd, one of them is `1` modulo `4`,
and `(β, γ)_v = 1` at the place `v` above `2`. -/
private theorem hilbertSymbol_eq_one_iff_of_inert (h : IsRedeiAdmissible a b c) {τ : L ≃ₐ[ℚ] L}
    (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) (hτα : τ α = -α) {β γ : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (hv : τ • v = v)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (ha : a % 8 = 5) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) = 1 ↔
      (if (2 : ℤ) ∣ c then splitDefect F 2 else 0) +
        (if (2 : ℤ) ∣ b then splitDefect F' 2 else 0) = 0 := by
  have : Invertible (2 : v.adicCompletion L) := invertibleOfNonzero two_ne_zero
  have hodd {d : ℤ} (hd : Squarefree d) (had : conicSymbol ℚ (a : ℚ) d = 1) : d % 2 = 1 := by
    by_contra hd2
    have hd4 := TauCeti.Int.not_four_dvd_of_squarefree hd
    have := emod_eight_eq_one_of_conicSymbol_eq_one (m := d) (n := a) (by omega) (by omega)
      (by rwa [conicSymbol_comm])
    omega
  have hb2 := hodd h.squarefree₂ h.conicSymbol_eq_one₁₂
  have hc2 := hodd h.squarefree₃ h.conicSymbol_eq_one₁₃
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, eq_self, iff_true]
  rcases emod_four_eq_one_or_emod_four_eq_one_of_conicSymbol_eq_one (Int.odd_iff.mpr hb2)
    (Int.odd_iff.mpr hc2) h.conicSymbol_eq_one₂₃ with hb | hc
  · exact hilbertSymbol_eq_one_of_inert v h hα htop hτα hβ hγ hF hF' hv he ha hb
      (Int.odd_iff.mpr hc2)
  · rw [hilbertSymbol_comm]
    exact hilbertSymbol_eq_one_of_inert v h.swap_right hα htop hτα hγ hβ hF' hF hv he ha hc
      (Int.odd_iff.mpr hb2)

/-- **The ramified case**, for `b ≡ 1 mod 4`: if `a ≢ 1 mod 4`, then `(β, γ)_v = 1` at the place `v`
above `2` exactly when the contributions of `2` to the two Rédei values agree. -/
private theorem hilbertSymbol_eq_one_iff_of_ramified_of_emod_four (h : IsRedeiAdmissible a b c)
    {τ : L ≃ₐ[ℚ] L} (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) (hτα : τ α = -α)
    {β γ : Lˣ} (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (hv : τ • v = v)
    (he : v.asIdeal.ramificationIdx ℤ = 2) (hf : v.asIdeal.inertiaDeg ℤ = 1) (ha : a % 4 ≠ 1)
    (hb : b % 4 = 1) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) = 1 ↔
      (if (2 : ℤ) ∣ c then splitDefect F 2 else 0) +
        (if (2 : ℤ) ∣ b then splitDefect F' 2 else 0) = 0 := by
  have hns := h.not_isSquare_left
  have : Invertible (2 : v.adicCompletion L) := invertibleOfNonzero two_ne_zero
  obtain ⟨γ', hγ', -, hγτ, hγN⟩ :=
    exists_conj_mul_eq_of_sq_eq (isConicFieldOf_iff.mp hF'.isConicFieldOf).2.1 hα hτα hγ
  obtain ⟨β', hβ', -, hβτ, hβN⟩ :=
    exists_conj_mul_eq_of_sq_eq (isConicFieldOf_iff.mp hF.isConicFieldOf).2.1 hα hτα hβ
  have hevγ := even_log_valuation_iff_of_ramificationIdx_eq_two v h.squarefree₃
    (hF'.isConicFieldOf.z_ne_zero hns) hv he (t := γ) (by rw [hγτ, hγN])
  rw [ite_eq_right (by omega : ¬(2 : ℤ) ∣ b), add_zero]
  rcases (by omega : b % 8 = 1 ∨ b % 8 = 5) with hb8 | hb8
  · exact hilbertSymbol_eq_one_iff_ite_eq_zero ((isUnramifiedClassAt_or v hF.isConicFieldOf
      h.squarefree₁ h.ne_one₁ h.squarefree₂ h.ne_one₂
      (hF.isUnramifiedOverQuadAt_two (.inr (.inr hb8))) hα htop hβ hβ').1 hb)
      h.squarefree₂ h.squarefree₃ h.conicSymbol_eq_one₂₃ hf (.inl hb) hevγ
  -- Otherwise `c ≡ 1 mod 4` and `a ≡ 3 mod 4`.
  have ha4 := TauCeti.Int.not_four_dvd_of_squarefree h.squarefree₁
  have hc4 := TauCeti.Int.not_four_dvd_of_squarefree h.squarefree₃
  have ha3 : a % 4 = 3 := by
    by_contra ha3
    have := emod_eight_eq_one_of_conicSymbol_eq_one (by omega) hb h.conicSymbol_eq_one₁₂
    omega
  have hcodd : ¬(2 : ℤ) ∣ c := fun hc ↦ by
    have := emod_eight_eq_one_of_conicSymbol_eq_one (m := c) (by omega) hb
      (by rw [conicSymbol_comm, h.conicSymbol_eq_one₂₃])
    omega
  have hc1 : c % 4 = 1 := (emod_four_eq_one_or_emod_four_eq_one_of_conicSymbol_eq_one
    (Int.odd_iff.mpr (by omega)) (Int.odd_iff.mpr (by omega))
      h.conicSymbol_eq_one₁₃).resolve_left ha
  rw [ite_eq_right hcodd, eq_self, iff_true]
  rcases (by omega : c % 8 = 1 ∨ c % 8 = 5) with hc8 | hc8
  · -- Here `γ` is an unramified class and `β` has even valuation.
    have hcls := (isUnramifiedClassAt_or v hF'.isConicFieldOf h.squarefree₁ h.ne_one₁ h.squarefree₃
      h.ne_one₃ (hF'.isUnramifiedOverQuadAt_two (.inr (.inr hc8))) hα htop hγ hγ').1 hc1
    rw [hilbertSymbol_comm]
    exact (hcls.hilbertSymbol_eq_one_iff β).mpr (.inr
      ((even_log_valuation_iff_of_ramificationIdx_eq_two v h.squarefree₂
        (hF.isConicFieldOf.z_ne_zero hns) hv he (t := β) (by rw [hβτ, hβN])).mpr (by omega)))
  · exact hilbertSymbol_eq_one_of_isTwoMinimalAt v h hα htop hβ hγ hF hF' ha3 hb8 hc8

/-- **The ramified case.** If `a ≢ 1 mod 4`, then `b` or `c` is `1` modulo `4`, and `(β, γ)_v = 1`
at the place `v` above `2` exactly when the contributions of `2` to the two Rédei values agree. -/
private theorem hilbertSymbol_eq_one_iff_of_ramified (h : IsRedeiAdmissible a b c)
    {τ : L ≃ₐ[ℚ] L} (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) (hτα : τ α = -α)
    {β γ : Lˣ} (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (hv : τ • v = v)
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
  · exact hilbertSymbol_eq_one_iff_of_ramified_of_emod_four v h hα htop hτα hβ hγ hF hF' hv he hf
      ha hb
  · rw [hilbertSymbol_comm, add_comm]
    exact hilbertSymbol_eq_one_iff_of_ramified_of_emod_four v h.swap_right hα htop hτα hγ hβ hF' hF
      hv he hf ha hc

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
  obtain ⟨P, hP, hP0, hP2⟩ := exists_prime_ne_zero_liesOver (K := L) 2 Nat.prime_two
  let v : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hP0⟩
  have hv2 : v.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := hP2
  have : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa using hv2
  obtain ⟨τ, hτα⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq hL htop hα
  have hτ : τ ≠ 1 := by
    rintro rfl
    have hα0 : α = 0 := self_eq_neg.mp hτα
    exact hns ⟨0, by simpa [hα0] using hα.symm⟩
  obtain ⟨β', hβ', hβτ, -, hβN⟩ :=
    exists_conj_mul_eq_of_sq_eq (isConicFieldOf_iff.mp hF.isConicFieldOf).2.1 hα hτα hβ
  obtain ⟨γ', hγ', hγτ, -, hγN⟩ :=
    exists_conj_mul_eq_of_sq_eq (isConicFieldOf_iff.mp hF'.isConicFieldOf).2.1 hα hτα hγ
  rw [v.finprod_hilbertSymbol_rat_eq_ite hL hτ hβτ hγτ]
  obtain ⟨hsplit, hinert, hram⟩ := place_two v hL h.squarefree₁ hα htop hτ
  rcases (by omega : a % 8 = 1 ∨ a % 8 = 5 ∨ a % 4 ≠ 1) with ha | ha | ha
  · obtain ⟨hv, he, hf⟩ := hsplit ha
    rw [ite_eq_right hv]
    have hz := hF.isConicFieldOf.z_ne_zero hns
    have hz' := hF'.isConicFieldOf.z_ne_zero hns
    have hβc := (isUnramifiedClassAt_or v hF.isConicFieldOf h.squarefree₁ h.ne_one₁ h.squarefree₂
      h.ne_one₂ (hF.isUnramifiedOverQuadAt_two (.inr (.inl ha))) hα htop hβ hβ').2 (by omega)
    have hγc := (isUnramifiedClassAt_or v hF'.isConicFieldOf h.squarefree₁ h.ne_one₁ h.squarefree₃
      h.ne_one₃ (hF'.isUnramifiedOverQuadAt_two (.inr (.inl ha))) hα htop hγ hγ').2 (by omega)
    rcases hβc with hβc | hβc
    · exact hilbertSymbol_mul_hilbertSymbol_eq_one_iff_of_unramified v h he hf hz hz' hβN hγN
        hβc hγc
    · rw [mul_comm (hilbertSymbol _ _)]
      exact hilbertSymbol_mul_hilbertSymbol_eq_one_iff_of_unramified v h he hf hz hz'
        (by rw [mul_comm, hβN]) (by rw [mul_comm, hγN]) hβc hγc.symm
  · obtain ⟨hv, he⟩ := hinert ha
    rw [ite_eq_left hv]
    exact hilbertSymbol_eq_one_iff_of_inert v h hα htop hτα hβ hγ hF hF' hv he ha
  · obtain ⟨hv, he, hf⟩ := hram ha
    rw [ite_eq_left hv]
    exact hilbertSymbol_eq_one_iff_of_ramified v h hα htop hτα hβ hγ hF hF' hv he hf ha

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
