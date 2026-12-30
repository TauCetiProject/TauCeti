/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.NumberTheory.Redei.MinimalRamification
public import TauCeti.NumberTheory.Redei.Symbol
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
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

section Global

variable {K : Type*} [Field K] [NumberField K]

variable {v : HeightOneSpectrum (𝓞 K)}

private theorem hilbertSymbol_mul_mul (a a' b b' : Kˣ) :
    hilbertSymbol (v.unitAtFinitePlace (a * a')) (v.unitAtFinitePlace (b * b')) =
      hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) *
        hilbertSymbol (v.unitAtFinitePlace a') (v.unitAtFinitePlace b') *
          (hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b') *
            hilbertSymbol (v.unitAtFinitePlace a') (v.unitAtFinitePlace b)) := by
  let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  simp only [map_mul, hilbertSymbol_mul_left_adicCompletion,
    hilbertSymbol_mul_right (K := v.adicCompletion K) two_ne_zero]
  ac_rfl

/-- At a place `v` not above `2`, let `ββ'` and `γγ'` lie in the square classes of `b` and `c`,
which have odd valuation and symbol `(b, c)_v = 1`. Then `(β, γ)_v (β', γ')_v` compares the
squareness at `v` of the one of `β`, `β'` and the one of `γ`, `γ'` that have even valuation. -/
private theorem hilbertSymbol_mul_hilbertSymbol_eq_one_iff (h2 : v.valuation K 2 = 1)
    {β β' γ γ' b c s t : Kˣ} (hβ : β * β' = b * s ^ 2) (hγ : γ * γ' = c * t ^ 2)
    (hbc : hilbertSymbol (v.unitAtFinitePlace b) (v.unitAtFinitePlace c) = 1)
    (hb : Odd (log (v.valuation K (b : K)))) (hc : Odd (log (v.valuation K (c : K))))
    {P Q : Prop} (hP : Even (log (v.valuation K (β : K))) → (P ↔ IsSquare (v.unitAtFinitePlace β)))
    (hP' : Even (log (v.valuation K (β' : K))) → (P ↔ IsSquare (v.unitAtFinitePlace β')))
    (hQ : Even (log (v.valuation K (γ : K))) → (Q ↔ IsSquare (v.unitAtFinitePlace γ)))
    (hQ' : Even (log (v.valuation K (γ' : K))) → (Q ↔ IsSquare (v.unitAtFinitePlace γ'))) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) *
      hilbertSymbol (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ') = 1 ↔ (P ↔ Q) := by
  -- One of the two factors of an element of odd valuation has even valuation.
  have hodd {δ δ' d r : Kˣ} (h : δ * δ' = d * r ^ 2) (hd : Odd (log (v.valuation K (d : K)))) :
      Even (log (v.valuation K (δ : K))) ∧ ¬Even (log (v.valuation K (δ' : K))) ∨
        Even (log (v.valuation K (δ' : K))) ∧ ¬Even (log (v.valuation K (δ : K))) := by
    have h' := congrArg (fun u : Kˣ ↦ log (v.valuation K (u : K))) h
    have hne (u : Kˣ) : v.valuation K (u : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr u.ne_zero
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, log_mul (hne _) (hne _),
      log_mul (hne _) (pow_ne_zero 2 (hne _)), log_pow] at h'
    grind
  -- The product for one factor of even and one of odd valuation on each side.
  have hsym {δ δ' ε ε' : Kˣ} (hδ : Even (log (v.valuation K (δ : K))))
      (hδ' : ¬Even (log (v.valuation K (δ' : K)))) (hε : Even (log (v.valuation K (ε : K))))
      (hε' : ¬Even (log (v.valuation K (ε' : K)))) :
      hilbertSymbol (v.unitAtFinitePlace δ) (v.unitAtFinitePlace ε') *
        hilbertSymbol (v.unitAtFinitePlace δ') (v.unitAtFinitePlace ε) = 1 ↔
          (IsSquare (v.unitAtFinitePlace δ) ↔ IsSquare (v.unitAtFinitePlace ε)) := by
    rw [← Int.units_eq_iff_mul_eq_one, ← Int.units_eq_one_iff_eq_one_iff_eq,
      hilbertSymbol_comm (v.unitAtFinitePlace δ'),
      hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even h2 hδ, or_iff_left hε',
      hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even h2 hε, or_iff_left hδ']
  -- Exchanging `γ` and `γ'` multiplies the product by `(b, c)_v = 1`.
  have hswap := hilbertSymbol_mul_mul (v := v) β β' γ γ'
  simp only [hβ, hγ, map_mul, map_pow, hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right,
    hbc] at hswap
  replace hswap := (Int.units_eq_iff_mul_eq_one _ _).mpr hswap.symm
  rcases hodd hβ hb with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hodd hγ hc with ⟨h3, h3'⟩ | ⟨h3, h3'⟩
  · rw [hswap, hsym h1 h1' h3 h3', hP h1, hQ h3]
  · rw [hsym h1 h1' h3 h3', hP h1, hQ' h3]
  · rw [mul_comm, hsym h1 h1' h3 h3', hP' h1, hQ h3]
  · rw [hswap, mul_comm, hsym h1 h1' h3 h3', hP' h1, hQ' h3]

/-- At a place `v` not above `2`, let `ββ'` be a local square, `β` of even valuation and `γγ'` of
odd valuation. Then `(β, γ)_v (β', γ')_v = 1` exactly when `β` is a local square. -/
private theorem hilbertSymbol_mul_hilbertSymbol_eq_one_iff_isSquare (h2 : v.valuation K 2 = 1)
    {β β' γ γ' : Kˣ} (hsq : IsSquare (algebraMap K (v.adicCompletion K) ((β * β' : Kˣ) : K)))
    (hβ : Even (log (v.valuation K (β : K))))
    (hγ : Odd (log (v.valuation K ((γ * γ' : Kˣ) : K)))) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) *
      hilbertSymbol (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ') = 1 ↔
        IsSquare (v.unitAtFinitePlace β) := by
  let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [← HeightOneSpectrum.unitAtFinitePlace_apply, Units.isSquare_coe_iff] at hsq
  -- `β'` lies in the square class of `β`, so `(β', γ')_v = (β, γ')_v`.
  rw [map_mul] at hsq
  rw [← hilbertSymbol_congr_sq _ _ (v.unitAtFinitePlace γ') _ hsq (IsSquare.mul_self _),
    ← hilbertSymbol_mul_right two_ne_zero, ← map_mul,
    hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even h2 hβ,
    or_iff_left (Int.not_even_iff_odd.mpr hγ)]

end Global

/-- The conjugate `β' = x - y √a` of `β = x + y √a` in a quadratic field, for a conic field at
`(x, y, z)`: it has `β β' = b z²`. -/
private theorem IsConicFieldOf.exists_conj {L F : Type*} [Field L] [NumberField L] [Field F]
    [Algebra ℚ F] {a b x y z : ℚ} {α : L} (h : IsConicFieldOf a b x y z F)
    (hα : α ^ 2 = algebraMap ℚ L a) {τ : L ≃ₐ[ℚ] L} (hτα : τ α = -α) {β : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α) :
    ∃ β' : Lˣ, (β' : L) = algebraMap ℚ L x + algebraMap ℚ L y * -α ∧ τ β' = β ∧ τ β = β' ∧
      (β * β' : L) = algebraMap ℚ L (b * z ^ 2) := by
  have hpt := congrArg (algebraMap ℚ L) (isConicFieldOf_iff.mp h).2.1
  simp only [map_sub, map_mul, map_pow, map_zero] at hpt
  have hβ' : τ β = algebraMap ℚ L x + algebraMap ℚ L y * -α := by simp [hβ, hτα]
  refine ⟨Units.map (τ : L →* L) β, hβ', by simp [hβ, hτα], rfl, ?_⟩
  rw [Units.coe_map, MonoidHom.coe_ofClass, hβ', hβ, mul_neg, ← sub_eq_add_neg,
    add_mul_mul_sub_mul_eq_of_sq_eq hα hpt, map_mul, map_pow]

namespace IsRedeiAdmissible

variable {a b c : ℤ} {L : Type*} [Field L] [NumberField L] {F F' : Type*} [Field F] [NumberField F]
  [Field F'] [NumberField F'] {x y z x' y' z' : ℚ} {α : L} {p : ℕ} [hp : Fact p.Prime]

/-- The first coefficient of an admissible triple is not a square. -/
private theorem not_isSquare_left (h : IsRedeiAdmissible a b c) : ¬IsSquare (a : ℚ) :=
  h.squarefree₁.isSquare_intCast_rat_iff_eq_one.not.mpr h.ne_one₁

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
  have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.squarefree₃.ne_zero
  have hcodd := (Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree h.squarefree₃).mpr hpc
  have hN : Odd (padicValRat p (c * z' ^ 2)) := by
    rw [padicValRat.mul hc0 (pow_ne_zero 2 (hF'.z_ne_zero ha)), padicValRat.pow]
    exact hcodd.add_even (by simp)
  obtain ⟨P, hP, hP0, hPp⟩ := exists_prime_ne_zero_liesOver (K := L) p hp.out
  let v : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hP0⟩
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  obtain ⟨τ, hτα⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq hL htop hα
  have hτ : τ ≠ 1 := by
    rintro rfl
    have hα0 : α = 0 := self_eq_neg.mp hτα
    refine ha ⟨0, ?_⟩
    simpa [hα0] using hα.symm
  obtain ⟨β', hβ', hβτ, -, hβN⟩ := hF.exists_conj hα hτα hβ
  obtain ⟨γ', hγ', hγτ, hγτ', hγN⟩ := hF'.exists_conj hα hτα hγ
  have hx : (γ : L) * τ γ = algebraMap ℚ L (c * z' ^ 2) := by rw [hγτ', hγN]
  exact ⟨v, τ, β', γ', hPp, hτ, hβτ, hγτ, hβ', hγ', hβN, hγN, hN,
    v.inertiaDeg_eq_one_of_odd_padicValRat hL hτ hN hx,
    v.odd_log_valuation_of_smul_eq hL hτ hN hx⟩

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
  have ha := h.not_isSquare_left
  obtain ⟨v, τ, β', γ', hvp, hτ, hβτ, hγτ, -, -, hβN, hγN, hN, hf, hγodd⟩ :=
    h.exists_conj_of_dvd hL hα htop hβ hγ hF.isConicFieldOf hF' hpc
  have hbsq : IsSquare (algebraMap L (v.adicCompletion L) (algebraMap ℚ L b)) :=
    isSquare_algebraMap_adicCompletion_of_conicSymbol_eq_one hp2 h.conicSymbol_eq_one₂₃
      (by simp [padicValInt.eq_zero_of_not_dvd hpb])
      ((Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree h.squarefree₃).mpr hpc)
  have hev := hF.even_log_valuation_add_mul hp2 ha hpb hα htop v
  rw [v.finprod_hilbertSymbol_eq_ite hL hτ hβτ hγτ,
    hF.isConicFieldOf.splitDefect_eq_zero_iff_isSquare v hp2 hα htop ha hf hev (.inl hbsq), ← hβ,
    ← v.unitAtFinitePlace_apply, Units.isSquare_coe_iff]
  rw [← hβ] at hev
  split_ifs with hv
  · rw [hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even (v.valuation_two_eq_one hp2) hev,
      or_iff_left (Int.not_even_iff_odd.mpr (hγodd hv))]
  · have hef := v.ramificationIdx_mul_inertiaDeg_eq_ite hL hτ
    rw [ite_eq_right hv, hf, mul_one] at hef
    refine hilbertSymbol_mul_hilbertSymbol_eq_one_iff_isSquare (v.valuation_two_eq_one hp2) ?_
      hev ?_
    · simp only [Units.val_mul, hβN, map_mul, map_pow]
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
  have ha := h.not_isSquare_left
  have hα' : (-α) ^ 2 = algebraMap ℚ L a := by rw [neg_sq, hα]
  have htop' := TauCeti.IntermediateField.adjoin_simple_eq_top_of_finrank_eq_two_of_not_isSquare
    hL hα' ha
  obtain ⟨v, τ, β', γ', hvp, hτ, hβτ, hγτ, hβ', hγ', hβN, hγN, -, hf, -⟩ :=
    h.exists_conj_of_dvd hL hα htop hβ hγ hF hF' hpc
  have he := v.ramificationIdx_eq_one_of_even_padicValRat hp2 hα htop
    (by simp [padicValInt.eq_zero_of_not_dvd (h.not_dvd_of_dvd_of_dvd hp.out hpb hpc)])
  have hv : τ • v ≠ v := fun hv ↦ by
    have hef := v.ramificationIdx_mul_inertiaDeg_eq_ite hL hτ
    rw [ite_eq_left hv, he, hf] at hef
    omega
  have hodd {d : ℤ} (hd : Squarefree d) (hpd : (p : ℤ) ∣ d) :
      Odd (log (v.valuation L (algebraMap ℚ L d))) := by
    rw [v.valuation_algebraMap_rat (p := p) (Int.cast_ne_zero.mpr hd.ne_zero), he, log_exp]
    simpa using (Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree hd).mpr hpd
  have hbodd := hodd h.squarefree₂ hpb
  have hcodd := hodd h.squarefree₃ hpc
  have hunit {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ L q ≠ 0 := by simpa using hq
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.squarefree₂.ne_zero
  have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.squarefree₃.ne_zero
  rw [v.finprod_hilbertSymbol_eq_ite hL hτ hβτ hγτ, ite_eq_right hv]
  refine hilbertSymbol_mul_hilbertSymbol_eq_one_iff (v.valuation_two_eq_one hp2)
    (b := Units.mk0 _ (hunit hb0)) (c := Units.mk0 _ (hunit hc0))
    (s := Units.mk0 _ (hunit (hF.z_ne_zero ha))) (t := Units.mk0 _ (hunit (hF'.z_ne_zero ha)))
    (Units.ext (by simpa using hβN)) (Units.ext (by simpa using hγN))
    (hilbertSymbol_unitAtFinitePlace_eq_one_of_conicSymbol_eq_one h.conicSymbol_eq_one₂₃ rfl rfl)
    hbodd hcodd ?_ ?_ ?_ ?_ <;> intro hev <;>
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
