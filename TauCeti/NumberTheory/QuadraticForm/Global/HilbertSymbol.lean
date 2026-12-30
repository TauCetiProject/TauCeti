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
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddValuation
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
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

* `TauCeti.hilbertSymbol_mul_left_adicCompletion`, `TauCeti.hilbertSymbol_mul_right_adicCompletion`:
  over the completion at a finite place, the symbol is multiplicative in each argument.
* `TauCeti.hilbertSymbol_eq_one_of_valued_eq_one`: over the completion at a finite place not
  above `2`, the symbol of two elements of valuation `1` is `1`.
* `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one`: the localized symbol is `1` at a finite
  place at which `2`, `a` and `b` are units.
* `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even`: at a finite place at which `2` is a
  unit and `a` has even valuation, the localized symbol `(a, b)_v` is `1` exactly when `a` is a
  local square or `b` has even valuation.
* `TauCeti.hilbertSymbol_mul_hilbertSymbol_eq_one_iff`,
  `TauCeti.hilbertSymbol_mul_hilbertSymbol_eq_one_iff_isSquare`: at a finite place at which `2` is a
  unit, criteria for `(β, γ)_v (β', γ')_v = 1` in terms of local squares, when the products `ββ'`
  and `γγ'` have known square classes or valuations.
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

/-- **Multiplicativity of the Hilbert symbol at a finite place, second argument.** Over the
completion `K_v` at a finite place `v`, the Hilbert symbol is multiplicative in its second argument:
`(a, c c')_v = (a, c)_v (a, c')_v`. -/
theorem hilbertSymbol_mul_right_adicCompletion (v : HeightOneSpectrum (𝓞 K))
    (a c c' : (v.adicCompletion K)ˣ) :
    hilbertSymbol a (c * c') = hilbertSymbol a c * hilbertSymbol a c' := by
  simp only [hilbertSymbol_comm a, hilbertSymbol_mul_left_adicCompletion]

/-- Over the completion `K_v` at a finite place `v`, the Hilbert symbol of two products expands as
`(a a', c c')_v = ((a, c)_v (a', c')_v) ((a, c')_v (a', c)_v)`. -/
theorem hilbertSymbol_mul_mul_adicCompletion (v : HeightOneSpectrum (𝓞 K))
    (a a' c c' : (v.adicCompletion K)ˣ) :
    hilbertSymbol (a * a') (c * c') = hilbertSymbol a c * hilbertSymbol a' c' *
      (hilbertSymbol a c' * hilbertSymbol a' c) := by
  simp only [hilbertSymbol_mul_left_adicCompletion, hilbertSymbol_mul_right_adicCompletion]
  ac_rfl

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
    (h2 : v.valuation K 2 = 1) {a : Kˣ} (ha : Even (WithZero.log (v.valuation K (a : K))))
    (b : Kˣ) :
    hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1 ↔
      IsSquare (v.unitAtFinitePlace a) ∨ Even (WithZero.log (v.valuation K (b : K))) := by
  let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hval (c : Kˣ) : Even (normalizedValuation (v.adicCompletion K)
      (v.unitAtFinitePlace c)).toAdd ↔ Even (WithZero.log (v.valuation K (c : K))) := by
    rw [show v.unitAtFinitePlace c = Units.map (algebraMap K (v.adicCompletion K) : K →* _) c
      from Units.ext (by simp), v.toAdd_normalizedValuation_unitsMap_algebraMap,
      Valuation.ord_def, even_neg]
  have h2' : IsUnit (2 : 𝒪[v.adicCompletion K]) :=
    (isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 K) v (x := 2)
      (by simp only [map_ofNat])).mpr h2
  rw [hilbertSymbol_eq_one_iff_of_even h2' ((hval a).mpr ha), hval]

/-- At a place `v` not above `2`, let `ββ'` and `γγ'` lie in the square classes of `b` and `c`,
which have odd valuation and symbol `(b, c)_v = 1`. Then `(β, γ)_v (β', γ')_v` compares the
squareness at `v` of the one of `β`, `β'` and the one of `γ`, `γ'` that have even valuation. -/
theorem hilbertSymbol_mul_hilbertSymbol_eq_one_iff {v : HeightOneSpectrum (𝓞 K)}
    (h2 : v.valuation K 2 = 1) {β β' γ γ' b c s t : Kˣ} (hβ : β * β' = b * s ^ 2)
    (hγ : γ * γ' = c * t ^ 2)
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
  have hswap := hilbertSymbol_mul_mul_adicCompletion v (v.unitAtFinitePlace β)
    (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ) (v.unitAtFinitePlace γ')
  rw [← map_mul, ← map_mul, hβ, hγ] at hswap
  simp only [map_mul, map_pow, hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right, hbc] at hswap
  replace hswap := (Int.units_eq_iff_mul_eq_one _ _).mpr hswap.symm
  rcases hodd hβ hb with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hodd hγ hc with ⟨h3, h3'⟩ | ⟨h3, h3'⟩
  · rw [hswap, hsym h1 h1' h3 h3', hP h1, hQ h3]
  · rw [hsym h1 h1' h3 h3', hP h1, hQ' h3]
  · rw [mul_comm, hsym h1 h1' h3 h3', hP' h1, hQ h3]
  · rw [hswap, mul_comm, hsym h1 h1' h3 h3', hP' h1, hQ' h3]

/-- At a place `v` not above `2`, let `ββ'` be a local square, `β` of even valuation and `γγ'` of
odd valuation. Then `(β, γ)_v (β', γ')_v = 1` exactly when `β` is a local square. -/
theorem hilbertSymbol_mul_hilbertSymbol_eq_one_iff_isSquare {v : HeightOneSpectrum (𝓞 K)}
    (h2 : v.valuation K 2 = 1) {β β' γ γ' : Kˣ}
    (hsq : IsSquare (algebraMap K (v.adicCompletion K) ((β * β' : Kˣ) : K)))
    (hβ : Even (log (v.valuation K (β : K))))
    (hγ : Odd (log (v.valuation K ((γ * γ' : Kˣ) : K)))) :
    hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) *
      hilbertSymbol (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ') = 1 ↔
        IsSquare (v.unitAtFinitePlace β) := by
  rw [← HeightOneSpectrum.unitAtFinitePlace_apply, Units.isSquare_coe_iff] at hsq
  -- `β'` lies in the square class of `β`, so `(β', γ')_v = (β, γ')_v`.
  rw [map_mul] at hsq
  rw [← hilbertSymbol_congr_sq _ _ (v.unitAtFinitePlace γ') _ hsq (IsSquare.mul_self _),
    ← hilbertSymbol_mul_right_adicCompletion, ← map_mul,
    hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even h2 hβ,
    or_iff_left (Int.not_even_iff_odd.mpr hγ)]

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
    have h := v.coe_normalizedValuation_unitsMap_algebraMap b
    rw [hv, ← WithZero.exp_neg, neg_neg] at h
    rw [show v.unitAtFinitePlace b = Units.map (algebraMap K (v.adicCompletion K) : K →* _) b
      from Units.ext (by simp), WithZero.coe_inj.mp h]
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
