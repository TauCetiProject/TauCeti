/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.NumberTheory.Redei.MinimalRamification
public import TauCeti.NumberTheory.Redei.Symbol
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.FinitePlace
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.NumberTheory.QuadraticForm.Global.ConicSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Quadratic
import TauCeti.NumberTheory.RamificationInertia.SquareRoot
import TauCeti.NumberTheory.Redei.ConicField.Splitting
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The local comparison of Rédei values with Hilbert symbols at odd primes

Let `(a, b, c)` be a Rédei admissible triple (`TauCeti.IsRedeiAdmissible`) and `L = ℚ(√a)`. Let `F`
and `F'` be minimally ramified conic fields of `(a, b)` and `(a, c)` at points `(x, y, z)` and
`(x', y', z')`, so that `F = ℚ(√a, √b, √β)` and `F' = ℚ(√a, √c, √γ)` for the elements
`β = x + y √a` and `γ = x' + y' √a` of `L`. For an odd prime `p`, the product of the Hilbert symbols
`(β, γ)_v` over the places `v` of `L` above `p` compares the contributions of `p` to the two Rédei
values `TauCeti.redeiValue F c` and `TauCeti.redeiValue F' b`.

The proof reduces to one place `v` above `p`, since the places above `p` are `v` and its conjugate.
If `β` has even valuation at `v`, then `(β, γ)_v = 1` exactly when `β` is a square at `v` or `γ` has
even valuation. When `p` divides `b` or `c`, the residue degree of `v` is one, and such a `β` is a
square at `v` exactly when the primes of `F` above `p` have residue degree one.

## Main results

* `TauCeti.IsRedeiAdmissible.finprod_hilbertSymbol_eq_one_iff_of_ne_two`: for odd `p`, the product
  of the symbols `(β, γ)_v` over `v ∣ p` is `1` exactly when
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

namespace IsRedeiAdmissible

variable {a b c : ℤ} {L : Type*} [Field L] [NumberField L] {F F' : Type*} [Field F] [NumberField F]
  [Field F'] [NumberField F'] {x y z x' y' z' : ℚ} {α : L} {p : ℕ} [hp : Fact p.Prime]

/-- **The local comparison at an odd prime dividing neither `b` nor `c`.** All symbols above `p` are
trivial. -/
private theorem finprod_eq_one_of_not_dvd (h : IsRedeiAdmissible a b c) (hp2 : p ≠ 2)
    (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) {β γ : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (hpb : ¬(p : ℤ) ∣ b) (hpc : ¬(p : ℤ) ∣ c) :
    (∏ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (p : 𝓞 L) ∈ v.asIdeal),
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)) = 1 := by
  have ha := h.not_isSquare_left
  refine finprod_mem_eq_one_of_forall_eq_one
    (s := {v : HeightOneSpectrum (𝓞 L) | (p : 𝓞 L) ∈ v.asIdeal}) fun v hv ↦ ?_
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (NumberField.liesOver_span_natCast_iff v.isPrime.ne_top).mpr hv
  exact (hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even (v.valuation_two_eq_one hp2)
    (hβ ▸ hF.even_log_valuation_add_mul hp2 ha hpb hα htop v) γ).mpr
      (.inr (hγ ▸ hF'.even_log_valuation_add_mul hp2 ha hpc hα htop v))

/-- For a squarefree integer `d` divisible by `p`, the norm `d w²` has odd valuation at `p`. -/
private theorem odd_padicValRat_mul_sq {d : ℤ} (hd : Squarefree d) (hpd : (p : ℤ) ∣ d) {w : ℚ}
    (hw : w ≠ 0) : Odd (padicValRat p (d * w ^ 2)) := by
  rw [padicValRat.mul (Int.cast_ne_zero.mpr hd.ne_zero) (pow_ne_zero 2 hw), padicValRat.pow]
  exact ((Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree hd).mpr hpd).add_even (by simp)

/-- The norms `b z²` and `c z'²` have trivial symbol at every place of `L`, since the conic of
`(b, c)` has a rational point. -/
private theorem hilbertSymbol_norm_eq_one (h : IsRedeiAdmissible a b c)
    (v : HeightOneSpectrum (𝓞 L)) (hz : z ≠ 0) (hz' : z' ≠ 0) {B C : Lˣ}
    (hB : (B : L) = algebraMap ℚ L (b * z ^ 2)) (hC : (C : L) = algebraMap ℚ L (c * z' ^ 2)) :
    hilbertSymbol (v.unitAtFinitePlace B) (v.unitAtFinitePlace C) = 1 := by
  have hunit {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ L q ≠ 0 := by simpa using hq
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.squarefree₂.ne_zero
  have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.squarefree₃.ne_zero
  rw [show B = Units.mk0 _ (hunit hb0) * Units.mk0 _ (hunit hz) ^ 2 from
      Units.ext (by simpa using hB),
    show C = Units.mk0 _ (hunit hc0) * Units.mk0 _ (hunit hz') ^ 2 from
      Units.ext (by simpa using hC),
    map_mul, map_mul, map_pow, map_pow, hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right]
  exact hilbertSymbol_unitAtFinitePlace_eq_one_of_conicSymbol_eq_one h.conicSymbol_eq_one₂₃
    (Units.val_mk0 _) (Units.val_mk0 _)

/-- The local data at a prime `p ∣ c`: a place `v` of `L = ℚ(√a)` above `p`, the conjugation `τ`,
and the conjugates `β'`, `γ'` with their norm equations. Since the norm `c z'²` of `γ` has odd
valuation at `p`, the place `v` has residue degree one, and `γ` has odd valuation at `v` if `v` is
stable under `τ`. -/
private theorem exists_conj_of_dvd (h : IsRedeiAdmissible a b c) (hL : Module.finrank ℚ L = 2)
    (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) {β γ : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α)
    (hF : IsConicFieldOf (a : ℚ) b x y z F) (hF' : IsConicFieldOf (a : ℚ) c x' y' z' F')
    (hpc : (p : ℤ) ∣ c) :
    ∃ (v : HeightOneSpectrum (𝓞 L)) (τ : L ≃ₐ[ℚ] L) (β' γ' : Lˣ),
      v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧ τ ≠ 1 ∧ τ β' = β ∧ τ γ' = γ ∧
      (β' : L) = algebraMap ℚ L x + algebraMap ℚ L y * -α ∧
      (γ' : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * -α ∧
      (β * β' : L) = algebraMap ℚ L (b * z ^ 2) ∧ (γ * γ' : L) = algebraMap ℚ L (c * z' ^ 2) ∧
      Odd (padicValRat p (c * z' ^ 2)) ∧ v.asIdeal.inertiaDeg ℤ = 1 ∧
      (τ • v = v → Odd (log (v.valuation L (γ : L)))) := by
  have ha := h.not_isSquare_left
  have hN := odd_padicValRat_mul_sq h.squarefree₃ hpc (hF'.z_ne_zero ha)
  obtain ⟨P, hP, hP0, hPp⟩ := exists_prime_ne_zero_liesOver (K := L) p hp.out
  let v : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hP0⟩
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  obtain ⟨τ, hτα⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq hL htop hα
  have hτ : τ ≠ 1 := by
    rintro rfl
    have hα0 : α = 0 := self_eq_neg.mp hτα
    refine ha ⟨0, ?_⟩
    simpa [hα0] using hα.symm
  obtain ⟨β', hβ', hβτ, -, hβN⟩ :=
    exists_conj_mul_eq_of_sq_eq (isConicFieldOf_iff.mp hF).2.1 hα hτα hβ
  obtain ⟨γ', hγ', hγτ, hγτ', hγN⟩ :=
    exists_conj_mul_eq_of_sq_eq (isConicFieldOf_iff.mp hF').2.1 hα hτα hγ
  have hx : (γ : L) * τ γ = algebraMap ℚ L (c * z' ^ 2) := by rw [hγτ', hγN]
  exact ⟨v, τ, β', γ', hPp, hτ, hβτ, hγτ, hβ', hγ', hβN, hγN, hN,
    v.inertiaDeg_eq_one_of_odd_padicValRat hL hN hx,
    v.odd_log_valuation_of_odd_padicValRat hL hN hx⟩

/-- **The local comparison at an odd prime dividing `c` but not `b`.** The product of the symbols
above `p` is `1` exactly when the split defect of `F` at `p` is `0`. -/
private theorem finprod_eq_one_iff_of_dvd (h : IsRedeiAdmissible a b c) (hp2 : p ≠ 2)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤)
    {β γ : Lˣ} (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsConicFieldOf (a : ℚ) c x' y' z' F') (hpb : ¬(p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c) :
    (∏ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (p : 𝓞 L) ∈ v.asIdeal),
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)) = 1 ↔
      splitDefect F p = 0 := by
  classical
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  have ha := h.not_isSquare_left
  obtain ⟨v, τ, β', γ', hvp, hτ, hβτ, hγτ, -, -, hβN, hγN, hN, hf, hγodd⟩ :=
    h.exists_conj_of_dvd hL hα htop hβ hγ hF.isConicFieldOf hF' hpc
  have hbsq : IsSquare (algebraMap L (v.adicCompletion L) (algebraMap ℚ L b)) :=
    isSquare_algebraMap_adicCompletion_rat_of_conicSymbol_eq_one hp2 h.conicSymbol_eq_one₂₃
      (by simp [padicValInt.eq_zero_of_not_dvd hpb])
      ((Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree h.squarefree₃).mpr hpc)
  have hev := hF.even_log_valuation_add_mul hp2 ha hpb hα htop v
  rw [v.finprod_hilbertSymbol_rat_eq_ite hL hτ hβτ hγτ,
    hF.isConicFieldOf.splitDefect_eq_zero_iff_isSquare v hp2 hα htop ha hf hev (.inl hbsq), ← hβ,
    ← v.unitAtFinitePlace_apply, Units.isSquare_coe_iff]
  rw [← hβ] at hev
  split_ifs with hv
  · rw [hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even (v.valuation_two_eq_one hp2) hev,
      or_iff_left (Int.not_even_iff_odd.mpr (hγodd hv))]
  · have hef := v.ramificationIdx_mul_inertiaDeg_eq_ite ℤ hτ
    rw [ite_eq_right hv, hf, mul_one] at hef
    refine hilbertSymbol_unitAtFinitePlace_mul_eq_one_iff_isSquare (v.valuation_two_eq_one hp2) ?_
      hev ?_
    · rw [← Units.isSquare_coe_iff, v.unitAtFinitePlace_apply]
      simp only [Units.val_mul, hβN, map_mul, map_pow]
      exact hbsq.mul (IsSquare.sq _)
    · rw [Units.val_mul, hγN, v.valuation_algebraMap_rat (p := p)
        (by rintro h0; simp [h0] at hN), hef, log_exp]
      simpa using hN

/-- **The local comparison at an odd prime dividing `b` and `c`.** The product of the symbols above
`p` is `1` exactly when the split defects of `F` and `F'` at `p` agree. -/
private theorem finprod_eq_one_iff_of_dvd_of_dvd (h : IsRedeiAdmissible a b c) (hp2 : p ≠ 2)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤)
    {β γ : Lˣ} (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α)
    (hF : IsConicFieldOf (a : ℚ) b x y z F) (hF' : IsConicFieldOf (a : ℚ) c x' y' z' F')
    (hpb : (p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c) :
    (∏ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (p : 𝓞 L) ∈ v.asIdeal),
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)) = 1 ↔
      (splitDefect F p = 0 ↔ splitDefect F' p = 0) := by
  classical
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  have ha := h.not_isSquare_left
  have hα' : (-α) ^ 2 = algebraMap ℚ L a := by rw [neg_sq, hα]
  have htop' := TauCeti.IntermediateField.adjoin_simple_eq_top_of_finrank_eq_two_of_not_isSquare
    hL hα' ha
  obtain ⟨v, τ, β', γ', hvp, hτ, hβτ, hγτ, hβ', hγ', hβN, hγN, -, hf, -⟩ :=
    h.exists_conj_of_dvd hL hα htop hβ hγ hF hF' hpc
  have he := v.ramificationIdx_eq_one_of_even_padicValRat hp2 hα htop
    (by simp [padicValInt.eq_zero_of_not_dvd (h.not_dvd_of_dvd_of_dvd hp.out hpb hpc)])
  have hv : τ • v ≠ v := fun hv ↦ by
    have hef := v.ramificationIdx_mul_inertiaDeg_eq_ite ℤ hτ
    rw [ite_eq_left hv, he, hf] at hef
    omega
  have hodd {d : ℤ} (hd : Squarefree d) (hpd : (p : ℤ) ∣ d) {w : ℚ} (hw : w ≠ 0) :
      Odd (log (v.valuation L (algebraMap ℚ L (d * w ^ 2)))) := by
    rw [v.valuation_algebraMap_rat (p := p)
      (mul_ne_zero (Int.cast_ne_zero.mpr hd.ne_zero) (pow_ne_zero 2 hw)), he, log_exp]
    simpa using odd_padicValRat_mul_sq hd hpd hw
  have hbodd : Odd (log (v.valuation L (algebraMap ℚ L b))) := by
    simpa using hodd h.squarefree₂ hpb one_ne_zero
  have hcodd : Odd (log (v.valuation L (algebraMap ℚ L c))) := by
    simpa using hodd h.squarefree₃ hpc one_ne_zero
  have hz := hF.z_ne_zero ha
  have hz' := hF'.z_ne_zero ha
  rw [v.finprod_hilbertSymbol_rat_eq_ite hL hτ hβτ hγτ, ite_eq_right hv]
  refine hilbertSymbol_unitAtFinitePlace_mul_eq_one_iff (v.valuation_two_eq_one hp2)
    (h.hilbertSymbol_norm_eq_one v hz hz' hβN hγN)
    (by simpa only [Units.val_mul, hβN] using hodd h.squarefree₂ hpb hz)
    (by simpa only [Units.val_mul, hγN] using hodd h.squarefree₃ hpc hz')
    ?_ ?_ ?_ ?_ <;> intro hev <;>
    rw [← Units.isSquare_coe_iff, v.unitAtFinitePlace_apply]
  · rw [hβ] at hev ⊢
    exact hF.splitDefect_eq_zero_iff_isSquare v hp2 hα htop ha hf hev (.inr hbodd)
  · rw [hβ'] at hev ⊢
    exact hF.splitDefect_eq_zero_iff_isSquare v hp2 hα' htop' ha hf hev (.inr hbodd)
  · rw [hγ] at hev ⊢
    exact hF'.splitDefect_eq_zero_iff_isSquare v hp2 hα htop ha hf hev (.inr hcodd)
  · rw [hγ'] at hev ⊢
    exact hF'.splitDefect_eq_zero_iff_isSquare v hp2 hα' htop' ha hf hev (.inr hcodd)

/-- **The local comparison at an odd prime.** Let `(a, b, c)` be an admissible triple, `L = ℚ(√a)`,
and let `F` and `F'` be minimally ramified conic fields of `(a, b)` and `(a, c)` at `(x, y, z)` and
`(x', y', z')`. Put `β = x + y √a` and `γ = x' + y' √a`. Then, for every odd prime `p`, the product
of the Hilbert symbols `(β, γ)_v` over the places `v` of `L` above `p` is `1` exactly when the
contribution of `p` to the Rédei value of `F` at `c` equals its contribution to the Rédei value of
`F'` at `b`. -/
theorem finprod_hilbertSymbol_eq_one_iff_of_ne_two (h : IsRedeiAdmissible a b c) (hp2 : p ≠ 2)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = a) {β γ : Lˣ} (hβ : (β : L) = x + y * α)
    (hγ : (γ : L) = x' + y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') :
    (∏ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (p : 𝓞 L) ∈ v.asIdeal),
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)) = 1 ↔
      (if (p : ℤ) ∣ c then splitDefect F p else 0) +
        (if (p : ℤ) ∣ b then splitDefect F' p else 0) = 0 := by
  have hα' : α ^ 2 = algebraMap ℚ L a := by simpa using hα
  have htop := TauCeti.IntermediateField.adjoin_simple_eq_top_of_finrank_eq_two_of_not_isSquare
    hL hα' h.not_isSquare_left
  replace hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α := by simpa using hβ
  replace hγ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α := by simpa using hγ
  by_cases hpb : (p : ℤ) ∣ b <;> by_cases hpc : (p : ℤ) ∣ c <;>
    simp only [hpb, hpc, ite_true, ite_false, zero_add, add_zero]
  · rw [h.finprod_eq_one_iff_of_dvd_of_dvd hp2 hL hα' htop hβ hγ hF.isConicFieldOf
      hF'.isConicFieldOf hpb hpc]
    generalize splitDefect F p = s, splitDefect F' p = t
    revert s t
    decide
  · simp only [hilbertSymbol_comm (HeightOneSpectrum.unitAtFinitePlace _ β)]
    exact h.swap_right.finprod_eq_one_iff_of_dvd hp2 hL hα' htop hγ hβ hF' hF.isConicFieldOf
      hpc hpb
  · exact h.finprod_eq_one_iff_of_dvd hp2 hL hα' htop hβ hγ hF hF'.isConicFieldOf hpb hpc
  · simp only [h.finprod_eq_one_of_not_dvd hp2 hα' htop hβ hγ hF hF' hpb hpc]

end IsRedeiAdmissible

end TauCeti
