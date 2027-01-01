/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Conductor
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddValuation
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.QuadraticForm.Global.NormalizedValuation
import TauCeti.RingTheory.DedekindDomain.SelmerGroup

/-!
# Hilbert symbols of global units at the finite places

For `a, b ∈ Kˣ` in a number field `K`, the Hilbert symbol `(a_v, b_v)_v` of their images in the
completion `K_v` at a finite place `v` is `1` at every place `v` not above `2` at which `a` and
`b` are units: there the norm equation `x² - a y² = b` is solved in the ring of integers of `K_v`
by Hensel's lemma. The excluded places are finitely many, so the family of localized symbols has
finite multiplicative support. The lemma carries `@[fun_prop]`, so `fun_prop` extends this to
finite products of such symbols, such as `∏_{i<j} (a_i, a_j)_v` for the coefficients `a_i` of a
diagonal form `⟨a₁, …, aₙ⟩`.

Finite support is what makes the products of these signs over all finite places finite
products, as they occur in the product formula for the Hilbert symbol and for the Hasse
invariant of a global form.

## Main results

* `TauCeti.hilbertSymbol_mul_left_adicCompletion`: over the completion at a finite place, the
  symbol is multiplicative in its first argument.
* `TauCeti.hilbertSymbol_eq_one_of_valued_eq_one`: over the completion at a finite place not
  above `2`, the symbol of two elements of valuation `1` is `1`.
* `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one`: the localized symbol is `1` at a finite
  place at which `2`, `a` and `b` are units.
* `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even`: at a finite place at which `2` is a
  unit and `a` has even valuation, the localized symbol `(a, b)_v` is `1` exactly when `a` is a
  local square or `b` has even valuation.
* `TauCeti.hilbertSymbol_unitAtFinitePlace_mul_hilbertSymbol_eq_one_iff`: at a finite place at which
  `2` is a unit, if `ββ'` and `γγ'` have odd valuation and `(ββ', γγ')_v = 1`, then
  `(β, γ)_v (β', γ')_v = 1` exactly when the one of `β`, `β'` and the one of `γ`, `γ'` that have
  even valuation are both local squares or both not.
* `TauCeti.hilbertSymbol_unitAtFinitePlace_mul_hilbertSymbol_eq_one_iff_isSquare`: at a finite place
  at which `2` is a unit, if `ββ'` is a local square, `β` has even valuation and `γγ'` has odd
  valuation, then `(β, γ)_v (β', γ')_v = 1` exactly when `β` is a local square.
* `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one_of_valuation_sub_one_le`: at a finite place above
  `2` at which `2` has even valuation, the localized symbol of two elements congruent to `1` modulo
  `2` is `1`.
* `TauCeti.hasFiniteMulSupport_hilbertSymbol_of_eventually_valued_eq_one`: the symbol of a family
  of elements of the completions that are almost all local units, with a localized global
  element, is `1` at all but finitely many finite places.
* `TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace`: the localized symbol is `1` at
  all but finitely many finite places.
* `TauCeti.exists_valued_eq_one_and_hilbertSymbol_eq_neg_one_pow`: at a finite place at which
  `b ∈ Kˣ` has valuation `exp (-1)`, every sign is the symbol `(c, b)_v` of a local unit `c`.
* `TauCeti.hilbertSymbol_unitAtFinitePlace_rat`: for `K = ℚ`, the localized symbol at the place
  above a prime `ℓ` is the Hilbert symbol over `ℚ_ℓ`.
* `TauCeti.hilbertSymbol_unitAtFinitePlace_neg_one_natCast_eq_neg_one_iff`: for a prime
  `q ≡ 3 (mod 4)`, the symbol `(-1, q)` at the finite place of `ℚ` above `p` is `-1` exactly when
  `p` is `2` or `q`.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 63:11, 66:6 and 71:18.
* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1.2, Theorem 1.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel WithZero

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- **Multiplicativity of the Hilbert symbol at a finite place.** Over the completion `K_v` at a
finite place `v`, the Hilbert symbol is multiplicative in its first argument:
`(a a', c)_v = (a, c)_v (a', c)_v`. -/
theorem hilbertSymbol_mul_left_adicCompletion (v : HeightOneSpectrum (𝓞 K))
    (a a' c : (v.adicCompletion K)ˣ) :
    hilbertSymbol (a * a') c = hilbertSymbol a c * hilbertSymbol a' c := by
  let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact hilbertSymbol_mul_left two_ne_zero c a a'

/-- **The Hilbert symbol of two local units at a nondyadic place.** If `2` is a unit at the
finite place `v`, then the Hilbert symbol over the completion `K_v` of two elements of valuation
`1` is `1`. -/
theorem hilbertSymbol_eq_one_of_valued_eq_one {v : HeightOneSpectrum (𝓞 K)}
    (h2 : v.valuation K 2 = 1) {u u' : (v.adicCompletion K)ˣ}
    (hu : Valued.v (u : v.adicCompletion K) = 1) (hu' : Valued.v (u' : v.adicCompletion K) = 1) :
    hilbertSymbol u u' = 1 := by
  -- The ring of integers of `K_v` is Henselian with finite residue field, and `2` is a unit there.
  let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨t, ht, ht2⟩ := v.exists_isUnit_adicCompletionIntegers_of_valuation_eq_one h2
  have ht2' : t = 2 := Subtype.ext (by rw [ht2, map_ofNat]; norm_cast)
  -- An element of `K_v` of valuation `1` is the image of a unit of the ring of integers.
  have hunit {w : (v.adicCompletion K)ˣ} (hw : Valued.v (w : v.adicCompletion K) = 1) :
      ∃ r : (v.adicCompletionIntegers K)ˣ,
        Units.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) :
          v.adicCompletionIntegers K →* v.adicCompletion K) r = w :=
    ⟨(adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hw :
      IsUnit (⟨w, (mem_adicCompletionIntegers _ K v).mpr hw.le⟩ : v.adicCompletionIntegers K)).unit,
      Units.ext rfl⟩
  obtain ⟨r, rfl⟩ := hunit hu
  obtain ⟨r', rfl⟩ := hunit hu'
  exact hilbertSymbol_units_map_eq_one (ht2' ▸ ht) _ _

/-- **The Hilbert symbol at a good finite place.** If `2`, `a` and `b` are units at the finite
place `v`, then the Hilbert symbol of the images of `a` and `b` in the completion `K_v` is `1`. -/
@[simp]
theorem hilbertSymbol_unitAtFinitePlace_eq_one {a b : Kˣ} {v : HeightOneSpectrum (𝓞 K)}
    (h2 : v.valuation K 2 = 1) (ha : v.valuation K a = 1) (hb : v.valuation K b = 1) :
    hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1 :=
  hilbertSymbol_eq_one_of_valued_eq_one h2 (by rwa [valued_unitAtFinitePlace])
    (by rwa [valued_unitAtFinitePlace])

/-- **The Hilbert symbol of a global unit of even valuation.** At a finite place `v` not above `2`
at which `a ∈ Kˣ` has even valuation, `(a, b)_v = 1` exactly when `a` is a square in `K_v` or `b`
has even valuation at `v`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even {v : HeightOneSpectrum (𝓞 K)}
    (h2 : v.valuation K 2 = 1) {a : Kˣ} (ha : Even (log (v.valuation K (a : K)))) (b : Kˣ) :
    hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1 ↔
      IsSquare (v.unitAtFinitePlace a) ∨ Even (log (v.valuation K (b : K))) := by
  let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [← even_normalizedValuation_unitAtFinitePlace_iff] at ha ⊢
  exact hilbertSymbol_eq_one_iff_of_even
    ((isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 K) v
      (by simp only [map_ofNat])).mpr h2) ha _

/-- At a place `v` not above `2`, let `ββ'` and `γγ'` have odd valuation and symbol
`(ββ', γγ')_v = 1`. Then exactly one of `β`, `β'` and exactly one of `γ`, `γ'` have even valuation
at `v`. Let `P` be a proposition equivalent to that element of the first pair being a square in
`K_v` (hypotheses `hP`, `hP'`), and `Q` one for the second pair (`hQ`, `hQ'`). Then
`(β, γ)_v (β', γ')_v = 1` exactly when `P ↔ Q`, that is, when both elements are local squares or
neither is. This is `TauCeti.hilbertSymbol_mul_hilbertSymbol_eq_one_iff` for global elements. -/
theorem hilbertSymbol_unitAtFinitePlace_mul_hilbertSymbol_eq_one_iff {v : HeightOneSpectrum (𝓞 K)}
    (h2 : v.valuation K 2 = 1) {β β' γ γ' : Kˣ}
    (hsym : hilbertSymbol (v.unitAtFinitePlace (β * β')) (v.unitAtFinitePlace (γ * γ')) = 1)
    (hβ : Odd (log (v.valuation K ((β * β' : Kˣ) : K))))
    (hγ : Odd (log (v.valuation K ((γ * γ' : Kˣ) : K))))
    {P Q : Prop} (hP : Even (log (v.valuation K (β : K))) → (P ↔ IsSquare (v.unitAtFinitePlace β)))
    (hP' : Even (log (v.valuation K (β' : K))) → (P ↔ IsSquare (v.unitAtFinitePlace β')))
    (hQ : Even (log (v.valuation K (γ : K))) → (Q ↔ IsSquare (v.unitAtFinitePlace γ)))
    (hQ' : Even (log (v.valuation K (γ' : K))) → (Q ↔ IsSquare (v.unitAtFinitePlace γ'))) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) *
      hilbertSymbol (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ') = 1 ↔ (P ↔ Q) := by
  let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  simp only [← Int.not_even_iff_odd, ← even_normalizedValuation_unitAtFinitePlace_iff] at *
  simp only [map_mul v.unitAtFinitePlace, Int.not_even_iff_odd] at hsym hβ hγ
  exact hilbertSymbol_mul_hilbertSymbol_eq_one_iff
    ((isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 K) v
      (by simp only [map_ofNat])).mpr h2)
    hsym hβ hγ hP hP' hQ hQ'

/-- At a place `v` not above `2`, let `ββ'` be a local square, `β` of even valuation and `γγ'` of
odd valuation. Then `(β, γ)_v (β', γ')_v = 1` exactly when `β` is a local square. This is
`TauCeti.hilbertSymbol_mul_hilbertSymbol_eq_one_iff_isSquare` for global elements. -/
theorem hilbertSymbol_unitAtFinitePlace_mul_hilbertSymbol_eq_one_iff_isSquare
    {v : HeightOneSpectrum (𝓞 K)} (h2 : v.valuation K 2 = 1) {β β' γ γ' : Kˣ}
    (hsq : IsSquare (v.unitAtFinitePlace (β * β'))) (hβ : Even (log (v.valuation K (β : K))))
    (hγ : Odd (log (v.valuation K ((γ * γ' : Kˣ) : K)))) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) *
      hilbertSymbol (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ') = 1 ↔
        IsSquare (v.unitAtFinitePlace β) := by
  let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  simp only [← Int.not_even_iff_odd, ← even_normalizedValuation_unitAtFinitePlace_iff] at hβ hγ
  simp only [map_mul v.unitAtFinitePlace, Int.not_even_iff_odd] at hsq hγ
  exact hilbertSymbol_mul_hilbertSymbol_eq_one_iff_isSquare
    ((isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 K) v
      (by simp only [map_ofNat])).mpr h2)
    hsq hβ hγ

/-- **The Hilbert symbol of elements congruent to `1` modulo `2`.** Let `v` be a finite place above
`2` at which `2` has even valuation, such as a place above `2` in a quadratic field in which `2`
ramifies. If `u, u' ∈ Kˣ` are congruent to `1` modulo `2` at `v`, then `(u, u')_v = 1`. This is
`TauCeti.hilbertSymbol_eq_one_of_mem_unitFiltration` for global elements, since the images of `u`
and `u'` lie in `U(K_v, v_{K_v}(2))`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_one_of_valuation_sub_one_le
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.valuation K 2 < 1) (he : Even (log (v.valuation K 2)))
    {u u' : Kˣ} (hu : v.valuation K ((u : K) - 1) ≤ v.valuation K 2)
    (hu' : v.valuation K ((u' : K) - 1) ≤ v.valuation K 2) :
    hilbertSymbol (v.unitAtFinitePlace u) (v.unitAtFinitePlace u') = 1 := by
  let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have h2 : ((2 : ℕ) : v.adicCompletion K) ≠ 0 := by simp
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  -- The dyadic level of `K_v` is the order `-log v(2)` of `2` at `v`.
  have hlevel : (dyadicLevel (v.adicCompletion K) h2 : ℤ) = -log (v.valuation K 2) := by
    have hmk : v.unitAtFinitePlace (Units.mk0 (2 : K) h20) =
        Units.mk0 ((2 : ℕ) : v.adicCompletion K) h2 :=
      Units.ext (by simp [unitAtFinitePlace_apply, map_ofNat])
    have h := v.toAdd_normalizedValuation_unitAtFinitePlace (Units.mk0 (2 : K) h20)
    rwa [hmk, toAdd_normalizedValuation_natCast, Valuation.ord_def, Units.val_mk0,
      ← dyadicLevel_def] at h
  have hmem {w : Kˣ} (hw : v.valuation K ((w : K) - 1) ≤ v.valuation K 2) :
      v.unitAtFinitePlace w ∈
        unitFiltration (v.adicCompletion K) (dyadicLevel (v.adicCompletion K) h2) := by
    -- `v(w - 1) < 1`, so `w` is a unit at `v`.
    have hw1 : v.valuation K w = 1 := by
      simpa using (v.valuation K).map_one_add_of_lt (hw.trans_lt hv) (x := (w : K) - 1)
    refine (v.mem_unitFiltration_adicCompletion_iff).2
      ⟨(valued_unitAtFinitePlace v w).trans hw1, ?_⟩
    calc Valued.v ((v.unitAtFinitePlace w : v.adicCompletion K) - 1)
        = v.valuation K ((w : K) - 1) := by
          rw [unitAtFinitePlace_apply, ← map_one (algebraMap K (v.adicCompletion K)), ← map_sub]
          exact v.valuedAdicCompletion_eq_valuation' _
      _ ≤ v.valuation K 2 := hw
      _ = exp (-(dyadicLevel (v.adicCompletion K) h2 : ℤ)) := by
          rw [hlevel, neg_neg, exp_log (by simp)]
  refine hilbertSymbol_eq_one_of_mem_unitFiltration h2 ?_ (by omega) (hmem hu) (hmem hu')
  rw [← Int.even_natCast, hlevel, even_neg]
  exact he

/-- **Finite support of the local symbols of almost-everywhere local units.** If `c_v ∈ K_vˣ` has
valuation `1` at all but finitely many finite places `v`, then for `b ∈ Kˣ` the Hilbert symbol of
`c_v` and the image of `b` in `K_v` is `1` at all but finitely many finite places `v`. -/
theorem hasFiniteMulSupport_hilbertSymbol_of_eventually_valued_eq_one
    {c : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hc : ∀ᶠ v in Filter.cofinite, Valued.v (c v : v.adicCompletion K) = 1) (b : Kˣ) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      hilbertSymbol (c v) (v.unitAtFinitePlace b) := by
  refine (((Filter.eventually_cofinite.mp hc).union
    (finite_setOfPred_valuation_ne_one (two_ne_zero' K))).union
    (finite_setOfPred_valuation_ne_one b.ne_zero)).subset fun v hv ↦ ?_
  by_contra hbad
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hbad
  exact hv (hilbertSymbol_eq_one_of_valued_eq_one hbad.1.2 hbad.1.1
    (by rw [valued_unitAtFinitePlace, hbad.2]))

/-- **Finite support of the localized Hilbert symbol.** For `a, b ∈ Kˣ`, the Hilbert symbol of
the images of `a` and `b` in the completion `K_v` is `1` at all but finitely many finite
places `v`. -/
@[fun_prop]
theorem hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace (a b : Kˣ) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) :=
  hasFiniteMulSupport_hilbertSymbol_of_eventually_valued_eq_one
    (Filter.eventually_cofinite.mpr ((finite_setOfPred_valuation_ne_one a.ne_zero).subset
      fun v hv ↦ by rwa [Set.mem_ofPred_eq, valued_unitAtFinitePlace] at hv)) b

/-- **Local units with prescribed symbol against a local uniformizer.** If `b ∈ Kˣ` has valuation
`exp (-1)` at the finite place `v`, then for every `n` there is `c ∈ K_vˣ` of valuation `1` with
`(c, b)_v = (-1) ^ n`. For odd `n` this is the unramified class of `K_v`. -/
theorem exists_valued_eq_one_and_hilbertSymbol_eq_neg_one_pow {b : Kˣ}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.valuation K (b : K) = WithZero.exp (-1)) (n : ℕ) :
    ∃ c : (v.adicCompletion K)ˣ, Valued.v (c : v.adicCompletion K) = 1 ∧
      hilbertSymbol c (v.unitAtFinitePlace b) = (-1) ^ n := by
  let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hodd : Odd (normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace b)).toAdd := by
    rw [toAdd_normalizedValuation_unitAtFinitePlace, Valuation.ord_def, hv, log_exp, neg_neg]
    exact odd_one
  obtain ⟨u, hu0, hu⟩ := exists_hilbertSymbol_eq_neg_one_of_odd two_ne_zero hodd
  have hu1 : Valued.v (u : v.adicCompletion K) = 1 := by
    have h := normalizedValuationWithZero_adicCompletion v (u : v.adicCompletion K)
    rw [normalizedValuationWithZero_coe, show normalizedValuation (v.adicCompletion K) u = 1 from
      toAdd_eq_zero.mp hu0, WithZero.coe_one, eq_comm, inv_eq_one] at h
    exact h
  -- `1` for even `n`, and the local non-norm unit `u` for odd `n`.
  rcases Nat.even_or_odd n with h | h
  · exact ⟨1, by simp, by rw [hilbertSymbol_one_left, h.neg_one_pow]⟩
  · exact ⟨u, hu1, by rw [hilbertSymbol_comm, hu, h.neg_one_pow]⟩

section Rat

/-- **The Hilbert symbol at a finite place of `ℚ` is the Hilbert symbol over `ℚ_ℓ`.** For a prime
`ℓ` and `a, b ∈ ℚˣ`, the Hilbert symbol of the images of `a` and `b` in the completion of `ℚ` at
the place above `ℓ` is their Hilbert symbol over `ℚ_ℓ`. -/
theorem hilbertSymbol_unitAtFinitePlace_rat (ℓ : Nat.Primes) (a b : ℚˣ) :
    hilbertSymbol (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ).unitAtFinitePlace a)
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ).unitAtFinitePlace b) =
      hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a)
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom b) := by
  -- `Padic.adicCompletionEquiv` is stated for the `ℚ`-algebra structure of the completion, not for
  -- the one every field of characteristic zero carries, which instance search finds first.
  let _ : Algebra ℚ (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ).adicCompletion ℚ) :=
    instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  let e := (Padic.adicCompletionEquiv (𝓞 ℚ) ℓ).toAlgEquiv.toRingEquiv
  rw [← hilbertSymbol_units_map_ringEquiv e]
  congr 1 <;> ext <;> simp [e, eq_ratCast]

/-- **The Hilbert symbol `(-1, q)` at the finite places of `ℚ`.** For a prime `q ≡ 3 (mod 4)`, the
Hilbert symbol `(-1, q)` at the finite place of `ℚ` above a prime `p` is `-1` exactly when `p` is
`2` or `q`. -/
theorem hilbertSymbol_unitAtFinitePlace_neg_one_natCast_eq_neg_one_iff {q : ℕ} (hq : q.Prime)
    (hq4 : q % 4 = 3) (v : HeightOneSpectrum (𝓞 ℚ)) :
    hilbertSymbol (v.unitAtFinitePlace (-1))
        (v.unitAtFinitePlace (Units.mk0 (q : ℚ) (Nat.cast_ne_zero.2 hq.ne_zero))) = -1 ↔
      (Rat.HeightOneSpectrum.primesEquiv v).val = 2 ∨
        (Rat.HeightOneSpectrum.primesEquiv v).val = q := by
  obtain ⟨ℓ, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.surjective v
  rw [Equiv.apply_symm_apply, hilbertSymbol_unitAtFinitePlace_rat]
  have : Fact ℓ.val.Prime := ⟨ℓ.property⟩
  have h₁ : Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (-1) = -1 := by ext; simp
  have h₂ : Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom
      (Units.mk0 (q : ℚ) (Nat.cast_ne_zero.2 hq.ne_zero)) =
      Units.mk0 (q : ℚ_[ℓ]) (Nat.cast_ne_zero.2 hq.ne_zero) := by ext; simp
  rw [h₁, h₂]
  obtain ⟨p, hp⟩ := ℓ
  dsimp only at this ⊢
  rcases eq_or_ne p 2 with rfl | hp2
  · -- At `2`: `(-1, q)_2 = χ₄(q) = -1`.
    simp only [true_or, iff_true, ← Units.val_inj]
    rw [coe_hilbertSymbol_neg_one_natCast_padicTwo (hq.odd_of_ne_two (by omega)),
      ZMod.χ₄_nat_three_mod_four hq4, Units.val_neg, Units.val_one]
  rcases eq_or_ne p q with rfl | hpq
  · -- At `q`: a prime `q ≡ 3 (mod 4)` is not a sum of two squares in `ℚ_q`.
    simpa [padicPrimeUnit_eq_mk0] using
      Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three p hq4
  · -- At any other prime, `-1` and `q` are units of odd residue characteristic.
    have hdvd₁ : ¬ (p : ℤ) ∣ -1 := by
      rw [Int.dvd_neg, Int.natCast_dvd_ofNat]
      exact hp.not_dvd_one
    have hdvdq : ¬ (p : ℤ) ∣ q := by
      rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
      exact hpq
    have h : hilbertSymbol (-1 : ℚ_[p]ˣ)
        (Units.mk0 (q : ℚ_[p]) (Nat.cast_ne_zero.2 hq.ne_zero)) = 1 := by
      convert TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one hp2 hdvd₁ hdvdq using 2 <;>
        ext <;> simp
    simp only [h, hp2, hpq, or_self, iff_false]
    decide

end Rat

end TauCeti
