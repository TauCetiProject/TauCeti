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
import TauCeti.Data.Int.Units
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.FinitePlace
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Basic
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.SquareRoot
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Inertia
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Radical
import TauCeti.RingTheory.Ideal.LiesOver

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
  -- The symbol of an element of even and one of odd valuation.
  have hsym {δ ε : Kˣ} (hδ : Even (log (v.valuation K (δ : K))))
      (hε : ¬Even (log (v.valuation K (ε : K)))) :
      hilbertSymbol (v.unitAtFinitePlace δ) (v.unitAtFinitePlace ε) = 1 ↔
        IsSquare (v.unitAtFinitePlace δ) := by
    rw [hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even h2 hδ, or_iff_left hε]
  -- Exchanging `γ` and `γ'` multiplies the product by `(b, c)_v = 1`.
  have hswap := hilbertSymbol_mul_mul (v := v) β β' γ γ'
  rw [hβ, hγ, map_mul, map_mul, map_pow, map_pow, hilbertSymbol_mul_sq_left,
    hilbertSymbol_mul_sq_right, hbc, eq_comm, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at hswap
  rcases hodd hβ hb with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hodd hγ hc with ⟨h3, h3'⟩ | ⟨h3, h3'⟩
  · rw [hswap, Int.units_mul_eq_one_iff, hsym h1 h3', hilbertSymbol_comm, hsym h3 h1', hP h1,
      hQ h3]
  · rw [Int.units_mul_eq_one_iff, hsym h1 h3', hilbertSymbol_comm, hsym h3 h1', hP h1, hQ' h3]
  · rw [Int.units_mul_eq_one_iff, hsym h1 h3', hilbertSymbol_comm, hsym h3 h1', hP' h1, hQ h3]
    exact iff_comm
  · rw [hswap, Int.units_mul_eq_one_iff, hsym h1 h3', hilbertSymbol_comm, hsym h3 h1', hP' h1,
      hQ' h3]
    exact iff_comm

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
  obtain ⟨t, ht⟩ := hsq
  obtain ⟨s, rfl⟩ : ∃ s, t = s * v.unitAtFinitePlace β := ⟨t / v.unitAtFinitePlace β, by simp⟩
  have hββ : v.unitAtFinitePlace β' = v.unitAtFinitePlace β * s ^ 2 :=
    mul_left_cancel (a := v.unitAtFinitePlace β) (by rw [← map_mul, ht, sq]; ac_rfl)
  rw [hββ, hilbertSymbol_mul_sq_left, ← hilbertSymbol_mul_right two_ne_zero, ← map_mul,
    hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even h2 hβ,
    or_iff_left (Int.not_even_iff_odd.mpr hγ)]

end Global

/-- Multiplication by a nonzero square does not change the parity of the valuation. -/
private theorem odd_padicValRat_mul_sq {p : ℕ} [Fact p.Prime] {c z : ℚ} (hc : Odd (padicValRat p c))
    (hz : z ≠ 0) : Odd (padicValRat p (c * z ^ 2)) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  rw [padicValRat.mul hc0 (pow_ne_zero 2 hz), padicValRat.pow]
  exact hc.add_even (by simp)

/-- A squarefree integer has even valuation at the primes not dividing it. -/
private theorem even_padicValRat_intCast {p : ℕ} [Fact p.Prime] {n : ℤ} (hn : Squarefree n)
    (h : ¬(p : ℤ) ∣ n) : Even (padicValRat p n) :=
  Int.not_odd_iff_even.mp ((Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree hn).not.mpr h)

section Quadratic

variable {L : Type*} [Field L] [NumberField L] {a : ℚ} {α : L}

private theorem adjoin_eq_top (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = algebraMap ℚ L a)
    (ha : ¬IsSquare a) : adjoin ℚ {α} = ⊤ :=
  TauCeti.IntermediateField.adjoin_simple_eq_top_of_finrank_prime (hL ▸ Nat.prime_two)
    (mem_bot.not.mpr (notMem_range_algebraMap_of_sq_eq_of_not_isSquare ha hα))

variable {τ : L ≃ₐ[ℚ] L} {p : ℕ} [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 L))
  [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]

open Classical in
/-- **The product of the Hilbert symbols above `p` in a quadratic field.** In terms of one place `v`
above `p`, it is `(β, γ)_v` when `v` is stable under conjugation, and `(β, γ)_v (β', γ')_v`
otherwise, where `β'` and `γ'` are the conjugates. -/
private theorem finprod_hilbertSymbol_eq (hL : Module.finrank ℚ L = 2) (hτ : τ ≠ 1)
    {β β' γ γ' : Lˣ} (hβ : τ β' = β) (hγ : τ γ' = γ) :
    (∏ᶠ (v' : HeightOneSpectrum (𝓞 L)) (_ : (p : 𝓞 L) ∈ v'.asIdeal),
        hilbertSymbol (v'.unitAtFinitePlace β) (v'.unitAtFinitePlace γ)) =
      if τ • v = v then hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) else
        hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) *
          hilbertSymbol (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ') := by
  have hset : ∀ v' : HeightOneSpectrum (𝓞 L),
      (p : 𝓞 L) ∈ v'.asIdeal ↔ v' ∈ ({v, τ • v} : Set (HeightOneSpectrum (𝓞 L))) := fun v' ↦
    NumberField.natCast_mem_asIdeal_iff_eq_or_eq_smul v hL hτ
  simp only [hset]
  split_ifs with h
  · rw [h, Set.pair_eq_singleton, finprod_mem_singleton]
  · rw [finprod_mem_pair (Ne.symm h)]
    congr 1
    have hβ' : Units.map (τ.toRingEquiv : L →* L) β' = β := Units.ext hβ
    have hγ' : Units.map (τ.toRingEquiv : L →* L) γ' = γ := Units.ext hγ
    rw [← hβ', ← hγ']
    exact hilbertSymbol_unitAtFinitePlace_of_ringEquiv τ.toRingEquiv
      (by rw [HeightOneSpectrum.asIdeal_smul, Ideal.pointwise_smul_def]; rfl) β' γ'

/-- The valuations at `v` of a unit `β` with norm `q` in a quadratic field and of its conjugate add
up to that of `q`; they agree when `v` is stable under conjugation. -/
private theorem log_valuation_add {q : ℚ} (hq : q ≠ 0) {β β' : Lˣ}
    (hβ : (β * β' : L) = algebraMap ℚ L q) :
    log (v.valuation L (β : L)) + log (v.valuation L (β' : L)) =
      -(v.asIdeal.ramificationIdx ℤ * padicValRat p q) := by
  rw [← log_mul ((Valuation.ne_zero_iff _).mpr β.ne_zero)
    ((Valuation.ne_zero_iff _).mpr β'.ne_zero), ← map_mul, hβ,
    v.valuation_algebraMap_rat (p := p) hq, log_exp]

private theorem log_valuation_conj (h : τ • v = v) {β β' : Lˣ} (hβ : τ β' = β) :
    log (v.valuation L (β : L)) = log (v.valuation L (β' : L)) := by
  rw [← hβ, HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul τ (w := v) (w' := v)
    (by rw [← HeightOneSpectrum.asIdeal_smul, h])]

/-- **Rational conics and Hilbert symbols.** If `b x² + c y² = 1` has a rational point, the Hilbert
symbol of `b` and `c` at every finite place of a number field is `1`. -/
private theorem hilbertSymbol_eq_one_of_conicSymbol_eq_one (u : HeightOneSpectrum (𝓞 L)) {b c : ℚ}
    (h : conicSymbol ℚ b c = 1) {B C : Lˣ} (hB : (B : L) = algebraMap ℚ L b)
    (hC : (C : L) = algebraMap ℚ L c) :
    hilbertSymbol (u.unitAtFinitePlace B) (u.unitAtFinitePlace C) = 1 := by
  obtain ⟨x, y, hxy⟩ := (conicSymbol_eq_one_iff _ _).mp h
  rw [← conicSymbol_eq_hilbertSymbol two_ne_zero, conicSymbol_eq_one_iff]
  refine ⟨algebraMap L _ (algebraMap ℚ L x), algebraMap L _ (algebraMap ℚ L y), ?_⟩
  have := congrArg (fun q ↦ algebraMap L (u.adicCompletion L) (algebraMap ℚ L q)) hxy
  simpa [hB, hC] using this

include v in
/-- The element `2` is a unit at the places above an odd prime. -/
private theorem valuation_two_eq_one (hp2 : p ≠ 2) : v.valuation L 2 = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 L) L) 2]
  exact v.valuation_eq_one_iff_notMem.mpr (v.asIdeal.two_notMem_of_liesOver hp.out hp2)

open scoped AdicCompletionExtension in
/-- If `b x² + c y² = 1` has a rational point and, at an odd prime `p`, `b` has even and `c` has odd
valuation, then `b` is a square in the completion of a number field at every place above `p`. -/
private theorem isSquare_of_conicSymbol_eq_one (hp2 : p ≠ 2) {b c : ℚ} (h : conicSymbol ℚ b c = 1)
    (hb0 : b ≠ 0) (hb : Even (padicValRat p b)) (hc : Odd (padicValRat p c)) :
    IsSquare (algebraMap L (v.adicCompletion L) (algebraMap ℚ L b)) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  let u : HeightOneSpectrum (𝓞 ℚ) := v.under (𝓞 ℚ)
  have hvu : v.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have hup : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := .tower_bot v.asIdeal u.asIdeal _
  have he : u.asIdeal.ramificationIdx ℤ = 1 :=
    u.ramificationIdx_eq_one_of_even_padicValRat (p := p) (s := 1) (q := 1) hp2 (by simp)
      (Subsingleton.elim _ _) (by simp)
  have hval {q : ℚ} (hq : q ≠ 0) : log (u.valuation ℚ q) = -padicValRat p q := by
    simpa [he] using congrArg log (u.valuation_algebraMap_rat (L := ℚ) (p := p) hq)
  have hsym := hilbertSymbol_eq_one_of_conicSymbol_eq_one u h (B := Units.mk0 b hb0)
    (C := Units.mk0 c hc0) rfl rfl
  rw [hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even (valuation_two_eq_one u hp2)
    (by simpa [hval hb0] using hb)] at hsym
  have hsq := (Units.isSquare_coe_iff.mpr
    (hsym.resolve_right (by simpa [hval hc0] using hc))).map
      (algebraMap (u.adicCompletion ℚ) (v.adicCompletion L))
  rwa [HeightOneSpectrum.unitAtFinitePlace_apply, Units.val_mk0,
    HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra,
    HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply,
    HeightOneSpectrum.adicCompletionExtension_coe] at hsq

/-- Let `τ` be the conjugation of a quadratic field and `γ` an element whose norm `q` has odd
valuation at `p`. Then the places `v` above `p` have residue degree one, and `γ` has odd valuation
at `v` if `v` is stable under conjugation. -/
private theorem inertiaDeg_eq_one_and_odd (hL : Module.finrank ℚ L = 2) (hτ : τ ≠ 1) {q : ℚ}
    (hq : Odd (padicValRat p q)) {γ γ' : Lˣ} (hγ : τ γ' = γ)
    (hγq : (γ * γ' : L) = algebraMap ℚ L q) :
    v.asIdeal.inertiaDeg ℤ = 1 ∧ (τ • v = v → Odd (log (v.valuation L (γ : L)))) := by
  classical
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hef := NumberField.ramificationIdx_mul_inertiaDeg_eq_ite v hL hτ
  have hadd := log_valuation_add (p := p) v hq0 hγq
  split_ifs at hef with h
  · rw [← log_valuation_conj v h hγ] at hadd
    have h2 : v.asIdeal.ramificationIdx ℤ = 1 ∨ v.asIdeal.ramificationIdx ℤ = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp (Dvd.intro _ hef)
    rcases h2 with h2 | h2
    · rw [h2] at hadd
      grind
    · rw [h2] at hadd hef
      exact ⟨by omega, fun _ ↦ by grind⟩
  · exact ⟨Nat.eq_one_of_mul_eq_one_left hef, fun h' ↦ absurd h' h⟩

end Quadratic

/-! ### Splitting in conic fields -/

section Biquadratic

variable {L F : Type*} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
  [IsGalois L F] (v : HeightOneSpectrum (𝓞 L)) (w : HeightOneSpectrum (𝓞 F))
  [w.asIdeal.LiesOver v.asIdeal]

/-- **Residue degree one and local squares.** Let `F = L(√b, √β)`, and let `w ∣ v` be places of `F`
and `L` not above `2`. If `β` has even valuation at `v`, and `b` is a square at `v` or has odd
valuation there, then `w` has residue degree one over `v` exactly when `β` is a square at `v`. -/
private theorem inertiaDeg_eq_one_iff_isSquare {β b : L} {r sb : F} (h2 : (2 : 𝓞 F) ∉ w.asIdeal)
    (hr : r ^ 2 = algebraMap L F β) (hsb : sb ^ 2 = algebraMap L F b)
    (hgen : ∀ σ : F ≃ₐ[L] F, σ sb = sb → σ r = r → σ = 1) (hβ0 : β ≠ 0)
    (hβ : Even (log (v.valuation L β)))
    (hb : IsSquare (algebraMap L (v.adicCompletion L) b) ∨ Odd (log (v.valuation L b))) :
    w.asIdeal.inertiaDeg (𝓞 L) = 1 ↔ IsSquare (algebraMap L (v.adicCompletion L) β) := by
  have hD := Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 L) (G := F ≃ₐ[L] F)
    w.asIdeal
  have he := w.asIdeal.ramificationIdx_pos (𝓞 L)
  rw [HeightOneSpectrum.isSquare_algebraMap_adicCompletion_iff v w hr]
  refine ⟨fun hf σ hσ ↦ ?_, fun hfix ↦ ?_⟩
  · -- The decomposition group is the inertia group, which fixes `r`.
    have hI : w.asIdeal.inertia (F ≃ₐ[L] F) = MulAction.stabilizer (F ≃ₐ[L] F) w.asIdeal :=
      Subgroup.eq_of_le_of_card_ge (Ideal.inertia_le_stabilizer _) (by
        rw [hD, hf, mul_one, Ideal.card_inertia_eq_ramificationIdx (𝓞 L)])
    rw [← hI] at hσ
    obtain ⟨k, hk⟩ := hβ
    obtain ⟨c, hc⟩ := v.valuation_surjective L (exp k)
    rw [← AlgEquiv.smul_def]
    refine HeightOneSpectrum.smul_eq_self_of_mem_inertia_of_smul_pow_eq (N := 2)
      (by exact_mod_cast h2) hσ ?_ (c := algebraMap L F c) (σ.commutes c) ?_
    · rw [hr]
      exact σ.commutes β
    · refine (pow_left_inj₀ zero_le zero_le two_ne_zero).mp ?_
      rw [← map_pow, hr, ← map_pow, ← map_pow, ← HeightOneSpectrum.valuation_liesOver F v w,
        ← HeightOneSpectrum.valuation_liesOver F v w, map_pow, hc, ← exp_nsmul, two_nsmul, ← hk,
        exp_log ((Valuation.ne_zero_iff _).mpr hβ0)]
  · rcases hb with hb | hb
    · -- The decomposition group fixes `√b` and `√β`, so it is trivial.
      rw [HeightOneSpectrum.isSquare_algebraMap_adicCompletion_iff v w hsb] at hb
      have hbot : MulAction.stabilizer (F ≃ₐ[L] F) w.asIdeal = ⊥ :=
        eq_bot_iff.mpr fun σ hσ ↦ hgen σ (hb σ hσ) (hfix σ hσ)
      rw [hbot, Subgroup.card_bot] at hD
      exact Nat.eq_one_of_mul_eq_one_left hD.symm
    · -- The decomposition group has at most two elements, and the ramification index is even.
      have hle := Subgroup.card_le_two_pow_of_forall_apply_eq_self
        (MulAction.stabilizer (F ≃ₐ[L] F) w.asIdeal) (y := fun _ : Fin 1 ↦ sb) (c := fun _ ↦ b)
        (fun _ ↦ hsb) fun σ hσ h ↦ hgen σ (h 0) (hfix σ hσ)
      have hb0 : v.valuation L b ≠ 0 := fun h0 ↦ by simp [h0] at hb
      have hdvd := HeightOneSpectrum.dvd_ramificationIdx_of_pow_eq v w (exp_log hb0).symm
        (Int.isCoprime_two_left.mpr hb) hsb
      have h2e := Nat.le_of_dvd he hdvd
      have hf := w.asIdeal.inertiaDeg_pos (𝓞 L)
      rw [hD] at hle
      nlinarith

end Biquadratic

namespace IsConicFieldOf

variable {L : Type*} [Field L] [NumberField L] {F : Type*} [Field F] [NumberField F]
  {a b x y z : ℚ} {α : L} {p : ℕ} [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 L))
  [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]

/-- **Splitting in a conic field.** Let `F` be a conic field of `(a, b)` at `(x, y, z)`, and `v` a
place of residue degree one of `ℚ(√a)` above an odd prime `p`. If `β = x + y √a` has even valuation
at `v`, and `b` is a square at `v` or has odd valuation there, then the primes of `F` above `p` have
residue degree one exactly when `β` is a square at `v`. -/
private theorem splitDefect_eq_zero_iff_isSquare (h : IsConicFieldOf a b x y z F) (hp2 : p ≠ 2)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = algebraMap ℚ L a) (ha : ¬IsSquare a)
    (hf : v.asIdeal.inertiaDeg ℤ = 1) {β : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α)
    (hev : Even (log (v.valuation L (β : L))))
    (hb : IsSquare (algebraMap L (v.adicCompletion L) (algebraMap ℚ L b)) ∨
      Odd (log (v.valuation L (algebraMap ℚ L b)))) :
    splitDefect F p = 0 ↔ IsSquare (v.unitAtFinitePlace β) := by
  have := h.isGalois
  obtain ⟨φ⟩ := h.nonempty_algHom hα (adjoin_eq_top hL hα ha)
  let _ : Algebra L F := φ.toRingHom.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ L F
  obtain ⟨-, -, -, sb, -, -, hsb, -⟩ := isConicFieldOf_iff.mp h
  have hsa : algebraMap L F α ^ 2 = algebraMap ℚ F a := by
    rw [← map_pow, hα, ← IsScalarTower.algebraMap_apply]
  obtain ⟨r, hr, htop⟩ := h.exists_sq_eq_and_adjoin_eq_top ha hsa hsb
  obtain ⟨⟨P, hP, hPv⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 F)))
  let w : HeightOneSpectrum (𝓞 F) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : w.asIdeal.LiesOver v.asIdeal := hPv
  have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := .trans w.asIdeal v.asIdeal _
  rw [splitDefect_eq_zero_iff_inertiaDeg_eq_one w.asIdeal, Ideal.inertiaDeg_tower v.asIdeal, hf,
    one_mul, ← Units.isSquare_coe_iff, HeightOneSpectrum.unitAtFinitePlace_apply]
  refine inertiaDeg_eq_one_iff_isSquare v w (w.asIdeal.two_notMem_of_liesOver hp.out hp2) (r := r)
    (sb := sb) ?_ ?_ (fun σ hσb hσr ↦ ?_) β.ne_zero hev hb
  · rw [hr, hβ, map_add, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  · rw [hsb, ← IsScalarTower.algebraMap_apply]
  · refine AlgEquiv.restrictScalars_injective ℚ
      (TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htop ?_)
    rintro _ (rfl | rfl | rfl)
    exacts [σ.commutes α, hσb, hσr]

/-- The conjugate `β' = x - y √a` of `β = x + y √a` in a quadratic field, for a conic field at
`(x, y, z)`: it has `β β' = b z²`. -/
private theorem exists_conj (h : IsConicFieldOf a b x y z F) (hα : α ^ 2 = algebraMap ℚ L a)
    (ha : ¬IsSquare a) {τ : L ≃ₐ[ℚ] L} (hτα : τ α = -α) {β : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α) :
    τ ≠ 1 ∧ ∃ β' : Lˣ, (β' : L) = algebraMap ℚ L x + algebraMap ℚ L y * -α ∧ τ β' = β ∧
      (β * β' : L) = algebraMap ℚ L (b * z ^ 2) := by
  obtain ⟨-, hpt, -⟩ := isConicFieldOf_iff.mp h
  have hα0 : α ≠ 0 := by
    rintro rfl
    refine ha ⟨0, ?_⟩
    simpa using hα.symm
  have hpt' := congrArg (algebraMap ℚ L) hpt
  simp only [map_sub, map_mul, map_pow, map_zero] at hpt'
  refine ⟨?_, Units.map (τ : L →* L) β, ?_, ?_, ?_⟩
  · rintro rfl
    exact hα0 (self_eq_neg.mp hτα)
  · simp [hβ, hτα]
  · simp [hβ, hτα]
  · simp only [Units.coe_map, MonoidHom.coe_ofClass, hβ, map_add, map_mul, AlgEquiv.commutes, hτα,
      map_pow]
    linear_combination hpt' - algebraMap ℚ L y ^ 2 * hα

/-- `β = x + y √a` has even valuation at the places of `ℚ(√a)` above an odd prime `p` at which `b`
has even valuation, if the conic field is unramified at `p` whenever `a` has even valuation too. -/
private theorem even_log_valuation (h : IsConicFieldOf a b x y z F) (hp2 : p ≠ 2)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = algebraMap ℚ L a) (ha : ¬IsSquare a) (hb0 : b ≠ 0)
    (hb : Even (padicValRat p b))
    (hur : Even (padicValRat p a) → (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) = 1) {β : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α) :
    Even (log (v.valuation L (β : L))) := by
  classical
  have htop := adjoin_eq_top hL hα ha
  by_cases hpa : Even (padicValRat p a)
  · obtain ⟨φ⟩ := h.nonempty_algHom hα htop
    let _ : Algebra L F := φ.toRingHom.toAlgebra
    rw [hβ]
    exact (h.ramificationIdxIn_eq_one_iff_even_log hp2 hpa hb ha hb0 hα htop v).mp (hur hpa)
  -- Otherwise `v` is ramified, hence stable under conjugation, and `v(β)² = v(b z²)`.
  obtain ⟨τ, hτα⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq hL htop hα
  obtain ⟨hτ, β', -, hττ, hN⟩ := h.exists_conj hα ha hτα hβ
  have h2 := v.two_dvd_ramificationIdx_of_odd_padicValRat hα (Int.not_even_iff_odd.mp hpa)
  have hef := NumberField.ramificationIdx_mul_inertiaDeg_eq_ite v hL hτ
  have hv : τ • v = v := by
    by_contra hv
    rw [ite_eq_right hv] at hef
    exact absurd (Nat.eq_one_of_mul_eq_one_right hef) (by omega)
  have hz := h.z_ne_zero ha
  have hadd := log_valuation_add (p := p) v (mul_ne_zero hb0 (pow_ne_zero 2 hz)) hN
  rw [← log_valuation_conj v hv hττ, padicValRat.mul hb0 (pow_ne_zero 2 hz), padicValRat.pow]
    at hadd
  obtain ⟨m, hm⟩ := h2
  obtain ⟨n, hn⟩ := hb
  rw [hm, hn] at hadd
  refine ⟨-(m * (n + padicValRat p z)), ?_⟩
  push_cast at hadd
  linarith

end IsConicFieldOf

/-! ### The local comparison at odd primes -/

namespace IsMinRamifiedOf

variable {L : Type*} [Field L] [NumberField L] {F : Type*} [Field F] [NumberField F]
  {a b : ℤ} {x y z : ℚ} {α : L} {p : ℕ} [hp : Fact p.Prime]

/-- For a minimally ramified conic field of `(a, b)`, the element `β = x + y √a` has even valuation
at the places of `ℚ(√a)` above the odd primes not dividing `b`. -/
private theorem even_log_valuation (hF : IsMinRamifiedOf a b x y z F) (hp2 : p ≠ 2)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = a) (ha : ¬IsSquare (a : ℚ))
    (hb : Squarefree b) (hpb : ¬(p : ℤ) ∣ b) {β : Lˣ} (hβ : (β : L) = x + y * α)
    (v : HeightOneSpectrum (𝓞 L))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] : Even (log (v.valuation L (β : L))) := by
  have ha0 : (a : ℚ) ≠ 0 := fun h ↦ ha ⟨0, by simp [h]⟩
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne_zero
  have hb' : Even (padicValRat p b) := even_padicValRat_intCast hb hpb
  refine hF.isConicFieldOf.even_log_valuation v hp2 hL (α := α) (by simpa using hα) ha hb0 hb'
    (fun hpa ↦ ?_) (by simpa using hβ)
  have hur := hF.isUnramifiedOverQuadAt_of_ne_two p hp2 fun h ↦ hpb h.2
  rwa [isUnramifiedOverQuadAt_squarefreePart_iff hp2 (mul_ne_zero ha0 hb0),
    ite_eq_right (by
      rw [padicValRat.mul ha0 hb0, Int.not_odd_iff_even]
      exact hpa.add hb')] at hur

end IsMinRamifiedOf

namespace IsRedeiAdmissible

variable {a b c : ℤ} {L : Type*} [Field L] [NumberField L] {F F' : Type*} [Field F] [NumberField F]
  [Field F'] [NumberField F'] {x y z x' y' z' : ℚ} {α : L} {p : ℕ} [hp : Fact p.Prime]

/-- **The local comparison at an odd prime dividing neither `b` nor `c`.** All symbols above `p` are
trivial. -/
private theorem finprod_eq_one_of_not_dvd (h : IsRedeiAdmissible a b c) (hp2 : p ≠ 2)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = a) {β γ : Lˣ} (hβ : (β : L) = x + y * α)
    (hγ : (γ : L) = x' + y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsMinRamifiedOf a c x' y' z' F') (hpb : ¬(p : ℤ) ∣ b) (hpc : ¬(p : ℤ) ∣ c) :
    (∏ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (p : 𝓞 L) ∈ v.asIdeal),
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)) = 1 := by
  have ha := h.squarefree₁.isSquare_intCast_rat_iff_eq_one.not.mpr h.ne_one₁
  refine finprod_mem_eq_one_of_forall_eq_one
    (s := {v : HeightOneSpectrum (𝓞 L) | (p : 𝓞 L) ∈ v.asIdeal}) fun v hv ↦ ?_
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (NumberField.liesOver_span_natCast_iff v.isPrime.ne_top).mpr hv
  exact (hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even (valuation_two_eq_one v hp2)
    (hF.even_log_valuation hp2 hL hα ha h.squarefree₂ hpb hβ v) γ).mpr
      (.inr (hF'.even_log_valuation hp2 hL hα ha h.squarefree₃ hpc hγ v))

/-- **The local comparison at an odd prime dividing `c` but not `b`.** The product of the symbols
above `p` is the split defect of `F` at `p`. -/
private theorem finprod_eq_one_iff_of_dvd (h : IsRedeiAdmissible a b c) (hp2 : p ≠ 2)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = a) {β γ : Lˣ} (hβ : (β : L) = x + y * α)
    (hγ : (γ : L) = x' + y' * α) (hF : IsMinRamifiedOf a b x y z F)
    (hF' : IsConicFieldOf (a : ℚ) c x' y' z' F') (hpb : ¬(p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c) :
    (∏ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (p : 𝓞 L) ∈ v.asIdeal),
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)) = 1 ↔
      splitDefect F p = 0 := by
  classical
  have ha : ¬IsSquare (a : ℚ) :=
    h.squarefree₁.isSquare_intCast_rat_iff_eq_one.not.mpr h.ne_one₁
  have hα' : α ^ 2 = algebraMap ℚ L a := by simpa using hα
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.squarefree₂.ne_zero
  have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.squarefree₃.ne_zero
  have hbev : Even (padicValRat p b) := even_padicValRat_intCast h.squarefree₂ hpb
  have hcodd := (Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree h.squarefree₃).mpr hpc
  have hz' := hF'.z_ne_zero ha
  obtain ⟨P, hP, hP0, hPp⟩ := exists_prime_ne_zero_liesOver (K := L) p hp.out
  let v : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hP0⟩
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  obtain ⟨τ, hτα⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq hL (adjoin_eq_top hL hα' ha) hα'
  have hβ' : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α := by simpa using hβ
  obtain ⟨hτ, β', -, hβτ, hβN⟩ := hF.isConicFieldOf.exists_conj hα' ha hτα hβ'
  obtain ⟨-, γ', -, hγτ, hγN⟩ := hF'.exists_conj (β := γ) hα' ha hτα (by simpa using hγ)
  have hN : Odd (padicValRat p (c * z' ^ 2)) := odd_padicValRat_mul_sq hcodd hz'
  obtain ⟨hf, hγodd⟩ := inertiaDeg_eq_one_and_odd v hL hτ hN hγτ hγN
  have hbsq := isSquare_of_conicSymbol_eq_one v hp2 h.conicSymbol_eq_one₂₃ hb0 hbev hcodd
  have hev := hF.even_log_valuation hp2 hL hα ha h.squarefree₂ hpb hβ v
  have hsym := hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even (valuation_two_eq_one v hp2) hev
  rw [finprod_hilbertSymbol_eq v hL hτ hβτ hγτ,
    hF.isConicFieldOf.splitDefect_eq_zero_iff_isSquare v hp2 hL hα' ha hf hβ' hev (.inl hbsq)]
  split_ifs with hv
  · rw [hsym, or_iff_left (Int.not_even_iff_odd.mpr (hγodd hv))]
  · have hef := NumberField.ramificationIdx_mul_inertiaDeg_eq_ite v hL hτ
    rw [ite_eq_right hv, hf, mul_one] at hef
    refine hilbertSymbol_mul_hilbertSymbol_eq_one_iff_isSquare (valuation_two_eq_one v hp2) ?_
      hev ?_
    · rw [Units.val_mul, hβN, map_mul, map_mul, map_pow, map_pow]
      exact hbsq.mul (IsSquare.sq _)
    · rw [Units.val_mul, hγN, v.valuation_algebraMap_rat (p := p)
        (mul_ne_zero hc0 (pow_ne_zero 2 hz')), hef, log_exp]
      simpa using hN

/-- **The local comparison at an odd prime dividing `b` and `c`.** The product of the symbols above
`p` is trivial exactly when the split defects of `F` and `F'` at `p` agree. -/
private theorem finprod_eq_one_iff_of_dvd_of_dvd (h : IsRedeiAdmissible a b c) (hp2 : p ≠ 2)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = a) {β γ : Lˣ} (hβ : (β : L) = x + y * α)
    (hγ : (γ : L) = x' + y' * α) (hF : IsConicFieldOf (a : ℚ) b x y z F)
    (hF' : IsConicFieldOf (a : ℚ) c x' y' z' F') (hpb : (p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c) :
    (∏ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (p : 𝓞 L) ∈ v.asIdeal),
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)) = 1 ↔
      (splitDefect F p = 0 ↔ splitDefect F' p = 0) := by
  classical
  have ha : ¬IsSquare (a : ℚ) :=
    h.squarefree₁.isSquare_intCast_rat_iff_eq_one.not.mpr h.ne_one₁
  have hα' : α ^ 2 = algebraMap ℚ L a := by simpa using hα
  have hα'' : (-α) ^ 2 = algebraMap ℚ L a := by rw [neg_sq, hα']
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.squarefree₂.ne_zero
  have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.squarefree₃.ne_zero
  have hbodd := (Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree h.squarefree₂).mpr hpb
  have hcodd := (Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree h.squarefree₃).mpr hpc
  have haev : Even (padicValRat p a) :=
    even_padicValRat_intCast h.squarefree₁ (h.not_dvd_of_dvd_of_dvd hp.out hp2 hpb hpc)
  have hz := hF.z_ne_zero ha
  have hz' := hF'.z_ne_zero ha
  obtain ⟨P, hP, hP0, hPp⟩ := exists_prime_ne_zero_liesOver (K := L) p hp.out
  let v : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hP0⟩
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  have htop := adjoin_eq_top hL hα' ha
  obtain ⟨τ, hτα⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq hL htop hα'
  have hβ₀ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α := by simpa using hβ
  have hγ₀ : (γ : L) = algebraMap ℚ L x' + algebraMap ℚ L y' * α := by simpa using hγ
  obtain ⟨hτ, β', hβ', hβτ, hβN⟩ := hF.exists_conj hα' ha hτα hβ₀
  obtain ⟨-, γ', hγ', hγτ, hγN⟩ := hF'.exists_conj hα' ha hτα hγ₀
  have hN : Odd (padicValRat p (c * z' ^ 2)) := odd_padicValRat_mul_sq hcodd hz'
  obtain ⟨hf, -⟩ := inertiaDeg_eq_one_and_odd v hL hτ hN hγτ hγN
  have he := v.ramificationIdx_eq_one_of_even_padicValRat hp2 hα' htop haev
  have hv : τ • v ≠ v := fun hv ↦ by
    have hef := NumberField.ramificationIdx_mul_inertiaDeg_eq_ite v hL hτ
    rw [ite_eq_left hv, he, hf] at hef
    omega
  have hodd {q : ℚ} (hq : q ≠ 0) (hq' : Odd (padicValRat p q)) :
      Odd (log (v.valuation L (algebraMap ℚ L q))) := by
    rw [v.valuation_algebraMap_rat (p := p) hq, he, log_exp]
    simpa using hq'
  have hunit {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ L q ≠ 0 := by simpa using hq
  rw [finprod_hilbertSymbol_eq v hL hτ hβτ hγτ, ite_eq_right hv]
  refine hilbertSymbol_mul_hilbertSymbol_eq_one_iff (valuation_two_eq_one v hp2)
    (b := Units.mk0 _ (hunit hb0)) (c := Units.mk0 _ (hunit hc0)) (s := Units.mk0 _ (hunit hz))
    (t := Units.mk0 _ (hunit hz')) (Units.ext (by simpa using hβN)) (Units.ext (by simpa using hγN))
    (hilbertSymbol_eq_one_of_conicSymbol_eq_one v h.conicSymbol_eq_one₂₃ rfl rfl) (hodd hb0 hbodd)
    (hodd hc0 hcodd) (fun hev ↦ ?_) (fun hev ↦ ?_) (fun hev ↦ ?_) (fun hev ↦ ?_)
  · exact hF.splitDefect_eq_zero_iff_isSquare v hp2 hL hα' ha hf hβ₀ hev (.inr (hodd hb0 hbodd))
  · exact hF.splitDefect_eq_zero_iff_isSquare v hp2 hL hα'' ha hf hβ' hev (.inr (hodd hb0 hbodd))
  · exact hF'.splitDefect_eq_zero_iff_isSquare v hp2 hL hα' ha hf hγ₀ hev (.inr (hodd hc0 hcodd))
  · exact hF'.splitDefect_eq_zero_iff_isSquare v hp2 hL hα'' ha hf hγ' hev (.inr (hodd hc0 hcodd))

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
  by_cases hpb : (p : ℤ) ∣ b <;> by_cases hpc : (p : ℤ) ∣ c <;>
    simp only [hpb, hpc, ite_true, ite_false, zero_add, add_zero]
  · rw [h.finprod_eq_one_iff_of_dvd_of_dvd hp2 hL hα hβ hγ hF.isConicFieldOf hF'.isConicFieldOf hpb
      hpc]
    generalize splitDefect F p = s, splitDefect F' p = t
    revert s t
    decide
  · simp only [hilbertSymbol_comm (HeightOneSpectrum.unitAtFinitePlace _ β)]
    exact h.swap_right.finprod_eq_one_iff_of_dvd hp2 hL hα hγ hβ hF' hF.isConicFieldOf hpc hpb
  · exact h.finprod_eq_one_iff_of_dvd hp2 hL hα hβ hγ hF hF'.isConicFieldOf hpb hpc
  · simp only [h.finprod_eq_one_of_not_dvd hp2 hL hα hβ hγ hF hF' hpb hpc]

end IsRedeiAdmissible

end TauCeti
