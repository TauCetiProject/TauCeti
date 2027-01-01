/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.NumberTheory.Redei.MinimalRamification
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup

/-!
# The local comparison of Rédei values with Hilbert symbols above `2`: two-minimal fields

Let `L = ℚ(√a)` and let `F`, `F'` be conic fields of `(a, b)` and `(a, c)` at points `(x, y, z)`
and `(x', y', z')`, so that `F = ℚ(√a, √b, √β)` and `F' = ℚ(√a, √c, √γ)` for the elements
`β = x + y √a` and `γ = x' + y' √a` of `L`. Rédei reciprocity compares, place by place, the Hilbert
symbols `(β, γ)_v` of `L` with the two Rédei values `TauCeti.redeiValue F c` and
`TauCeti.redeiValue F' b`.

This file treats the places above `2` when `2` ramifies in `L`, `b` and `c` are odd, and both fields
are two-minimal (`TauCeti.IsTwoMinimalAt`): `F = ℚ(√a, √b, √β₀)` with `β₀ ∈ 1 + 2ℤ[√a]`, and
likewise for `F'`. This is the case `a ≡ 3 mod 4`, `b ≡ c ≡ 5 mod 8` of minimally ramified fields.
Since `b` and `c` are odd, neither Rédei value has a contribution at `2`, and the product of the
symbols above `2` is `1`.

The proof has two steps.
* *Kummer theory in `F`.* The element `β₀` is a square in `F` but not in `ℚ(√a, √b)`, so `β₀` is `β`
  times a square of `L`, up to the factor `b`
  (`TauCeti.IsConicFieldOf.exists_mem_adjoin_simple_sq_eq_mul`). As `b` is odd, `β` is a square
  times an element `1 + 2X` with `X` integral.
* *A bound for dyadic Hilbert symbols.* At a place `v` above `2`, the normalized valuation of `2`
  is the ramification index `2`, and any two elements of `1 + 2𝒪_v` have trivial Hilbert symbol
  (`TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one_of_valuation_sub_one_le`).

Stevenhagen's proof handles this case through the conductor of the local extension; the bound on
Hilbert symbols replaces that argument.

## Main results

* `TauCeti.finprod_hilbertSymbol_eq_one_of_isTwoMinimalAt`: for `a` squarefree with `a ≢ 1 mod 4`,
  `b`, `c` odd nonsquares and two-minimal conic fields `F`, `F'`, the product of the symbols
  `(β, γ)_v` over the places `v` of `L` above `2` is `1`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Lemma 8.1;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField IsDedekindDomain NumberField WithZero

namespace TauCeti

variable {a b : ℤ} {L : Type*} [Field L] [NumberField L] {F : Type*} [Field F] [Algebra ℚ F]
  {x y z : ℚ} {α : L}

/-- Let `F` be a conic field of `(a, b)` at `(x, y, z)` that is two-minimal for `(a, b)`, with `a`
and `b` not squares, and let `L = ℚ(α)` with `α² = a`. Then an element `1 + 2T` of `L`, with `T`
integral, is `β = x + y α` times `s²` or `b s²` for some `s ≠ 0`. -/
private theorem exists_one_add_two_mul_eq_mul_sq (hF : IsConicFieldOf (a : ℚ) b x y z F)
    (ht : IsTwoMinimalAt a b F) (ha : ¬IsSquare (a : ℚ)) (hb : ¬IsSquare (b : ℚ))
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = algebraMap ℚ L a) (htop : ℚ⟮α⟯ = ⊤) {β : L}
    (hβ : β = algebraMap ℚ L x + algebraMap ℚ L y * α) :
    ∃ (T : 𝓞 L) (s : L), s ≠ 0 ∧
      (1 + 2 * (T : L) = s ^ 2 * β ∨ 1 + 2 * (T : L) = b * s ^ 2 * β) := by
  obtain ⟨sd, se, r₀, u, v, hsd, hse, hr₀, htop₀⟩ := isTwoMinimalAt_iff.mp ht
  replace hsd : sd ^ 2 = algebraMap ℚ F a := by simpa using hsd
  replace hse : se ^ 2 = algebraMap ℚ F b := by simpa using hse
  -- An embedding `φ : L → F` with `φ α = sd`, composed with the conjugation of `L` if necessary.
  obtain ⟨φ, hφ⟩ : ∃ φ : L →ₐ[ℚ] F, φ α = sd := by
    obtain ⟨φ⟩ := hF.nonempty_algHom hα htop
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show φ α ^ 2 = sd ^ 2 by rw [← map_pow, hα, hsd,
      φ.commutes]) with h | h
    · exact ⟨φ, h⟩
    · obtain ⟨τ, hτ⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq hL htop hα
      exact ⟨φ.comp τ.toAlgHom, by simp [hτ, h]⟩
  have hrange : ℚ⟮sd⟯ = φ.fieldRange := by
    rw [← hφ, ← Set.image_singleton, ← adjoin_map, htop, AlgHom.fieldRange_eq_map]
  -- `r₀ ∉ ℚ(√a, √b)`, since together with `√a` and `√b` it generates `F`.
  have hr₀E : r₀ ∉ adjoin ℚ {sd, se} := fun hmem ↦ by
    obtain ⟨r, hr, -⟩ := hF.exists_sq_eq_and_adjoin_eq_top ha hsd hse
    refine notMem_adjoin_pair_of_sq_eq hsd hse ha hb (hF.z_ne_zero ha)
      (isConicFieldOf_iff.mp hF).2.1 hr (htop₀ ▸ mem_top |> adjoin_le_iff.mpr ?_)
    rintro s (rfl | rfl | rfl)
    exacts [subset_adjoin ℚ _ (by simp), subset_adjoin ℚ _ (by simp), hmem]
  have hαi : IsIntegral ℤ α := IsIntegral.of_pow two_pos (by
    rw [hα, show algebraMap ℚ L a = algebraMap ℤ L a by simp]
    exact isIntegral_algebraMap)
  let αO : 𝓞 L := ⟨α, hαi⟩
  let T : 𝓞 L := u + v * αO
  have hT : φ (1 + 2 * (T : L)) = r₀ ^ 2 := by
    have hαO : algebraMap (𝓞 L) L αO = α := RingOfIntegers.map_mk α hαi
    have hTL : (T : L) = u + v * α := by
      simp only [T, map_add, map_mul, map_intCast, hαO]
    rw [hTL, hr₀]
    simp only [map_add, map_mul, map_one, map_ofNat, map_intCast, hφ]
    ring
  obtain ⟨g, hg, hcase⟩ := hF.exists_mem_adjoin_simple_sq_eq_mul ha hsd hse
    (by rw [hrange, ← hT]; exact φ.mem_fieldRange.mpr ⟨_, rfl⟩) hr₀E
  obtain ⟨s, rfl⟩ := φ.mem_fieldRange.mp (hrange ▸ hg)
  replace hcase : 1 + 2 * (T : L) = s ^ 2 * β ∨ 1 + 2 * (T : L) = b * s ^ 2 * β := by
    have key : φ (1 + 2 * (T : L)) = φ (s ^ 2 * β) ∨ φ (1 + 2 * (T : L)) = φ (b * s ^ 2 * β) := by
      simpa only [hT, hβ, hφ, map_mul, map_pow, map_add, map_intCast, AlgHom.commutes] using hcase
    exact key.imp (φ.injective ·) (φ.injective ·)
  refine ⟨T, s, fun hs ↦ hr₀E ?_, hcase⟩
  have hr₀0 : r₀ ^ 2 = 0 := by rw [← hT]; rcases hcase with h | h <;> simp [h, hs]
  rw [(pow_eq_zero_iff two_ne_zero).mp hr₀0]
  exact zero_mem _

/-- Let `F` be a conic field of `(a, b)` at `(x, y, z)` that is two-minimal for `(a, b)`, with `a`
and `b` not squares and `b` odd, and let `L = ℚ(α)` with `α² = a`. Then `β = x + y α` is a square
of `L` times an element `1 + 2X` with `X` integral. -/
private theorem exists_eq_one_add_two_mul_mul_sq (hF : IsConicFieldOf (a : ℚ) b x y z F)
    (ht : IsTwoMinimalAt a b F) (ha : ¬IsSquare (a : ℚ)) (hb : ¬IsSquare (b : ℚ)) (hb2 : Odd b)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = algebraMap ℚ L a) (htop : ℚ⟮α⟯ = ⊤) {β : Lˣ}
    (hβ : (β : L) = algebraMap ℚ L x + algebraMap ℚ L y * α) :
    ∃ (X : 𝓞 L) (w : Lˣ), (β : L) = (1 + 2 * X) * w ^ 2 := by
  obtain ⟨T, s, hs, h | h⟩ := exists_one_add_two_mul_eq_mul_sq hF ht ha hb hL hα htop hβ
  · refine ⟨T, Units.mk0 s⁻¹ (inv_ne_zero hs), ?_⟩
    rw [Units.val_mk0, h]
    field_simp
  -- For `b = 2k + 1`, the element `b (1 + 2T)` is `1 + 2 (k + T + 2kT)`.
  obtain ⟨k, rfl⟩ := hb2
  have hb0 : ((2 * k + 1 : ℤ) : L) ≠ 0 := by exact_mod_cast (show (2 * k + 1 : ℤ) ≠ 0 by omega)
  refine ⟨k + T + 2 * k * T, Units.mk0 ((2 * k + 1 : ℤ) * s)⁻¹
    (inv_ne_zero (mul_ne_zero hb0 hs)), ?_⟩
  rw [Units.val_mk0, show ((k + T + 2 * k * T : 𝓞 L) : L) = k + T + 2 * k * T by
    simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_ofNat],
    show (1 + 2 * (k + T + 2 * k * T) : L) = (2 * k + 1 : ℤ) * (1 + 2 * (T : L)) by
      push_cast; ring, h]
  field_simp

/-- Let `a` be squarefree with `a ≢ 1 mod 4` and let `L = ℚ(α)` with `α² = a`. Then `2` ramifies in
`L`, so at a place `v` of `L` above `2` the valuation of `2` is `exp (-2)`. -/
private theorem valuation_two_eq_exp_neg_two (ha : Squarefree a) (ha4 : a % 4 ≠ 1)
    (hα : α ^ 2 = a) (hgen : Algebra.adjoin ℚ {α} = ⊤) {v : HeightOneSpectrum (𝓞 L)}
    (hv : (2 : 𝓞 L) ∈ v.asIdeal) :
    v.valuation L 2 = exp (-2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : v.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) :=
    (NumberField.liesOver_span_natCast_iff v.isPrime.ne_top).mpr (by simpa using hv)
  have h2 : ((2 : ℕ) : ℤ) ∣ Multiquadratic.fundamentalDiscriminant a := by
    rw [Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one ha4]
    exact ⟨2 * a, by push_cast; ring⟩
  have he := Multiquadratic.ramificationIdx_eq_ite_dvd_fundamentalDiscriminant (𝔭 := v.asIdeal)
    ha (by simpa using hα) hgen Nat.prime_two
  simp only [h2, ↓reduceIte] at he
  have h22 : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
  rw [← map_ofNat (algebraMap ℚ L) 2, v.valuation_algebraMap_rat (p := 2) two_ne_zero, he, h22,
    Nat.cast_ofNat, mul_one]

/-- **The local comparison above `2` for two-minimal fields.** Let `a` be squarefree with
`a ≢ 1 mod 4`, so that `2` ramifies in `L = ℚ(√a)`, let `b` and `c` be odd and not squares, and let
`F` and `F'` be conic fields of `(a, b)` and `(a, c)` at `(x, y, z)` and `(x', y', z')` that are
two-minimal for `(a, b)` and `(a, c)`. Put `β = x + y √a` and `γ = x' + y' √a`. Then the product of
the Hilbert symbols `(β, γ)_v` over the places `v` of `L` above `2` is `1`. This applies to
minimally ramified fields when `a ≡ 3 mod 4` and `b ≡ c ≡ 5 mod 8`; there neither Rédei value
`TauCeti.redeiValue F c`, `TauCeti.redeiValue F' b` has a contribution at `2`. -/
theorem finprod_hilbertSymbol_eq_one_of_isTwoMinimalAt {c : ℤ} {F' : Type*} [Field F']
    [Algebra ℚ F'] {x' y' z' : ℚ} (ha : Squarefree a) (ha4 : a % 4 ≠ 1) (hb : ¬IsSquare (b : ℚ))
    (hb2 : Odd b) (hc : ¬IsSquare (c : ℚ)) (hc2 : Odd c) (hL : Module.finrank ℚ L = 2)
    (hα : α ^ 2 = a) {β γ : Lˣ} (hβ : (β : L) = x + y * α) (hγ : (γ : L) = x' + y' * α)
    (hF : IsConicFieldOf (a : ℚ) b x y z F) (hF' : IsConicFieldOf (a : ℚ) c x' y' z' F')
    (hFt : IsTwoMinimalAt a b F) (hF't : IsTwoMinimalAt a c F') :
    (∏ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (2 : 𝓞 L) ∈ v.asIdeal),
      hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ)) = 1 := by
  have ha' : ¬IsSquare (a : ℚ) := by
    rw [ha.isSquare_intCast_rat_iff_eq_one]
    rintro rfl
    exact ha4 rfl
  have hα' : α ^ 2 = algebraMap ℚ L a := by simpa using hα
  have htop := TauCeti.IntermediateField.adjoin_simple_eq_top_of_finrank_eq_two_of_not_isSquare
    hL hα' ha'
  obtain ⟨X, w, hX⟩ := exists_eq_one_add_two_mul_mul_sq hF hFt ha' hb hb2 hL hα' htop
    (by simpa using hβ)
  obtain ⟨X', w', hX'⟩ := exists_eq_one_add_two_mul_mul_sq hF' hF't ha' hc hc2 hL hα' htop
    (by simpa using hγ)
  have hgen : Algebra.adjoin ℚ {α} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α), htop,
      top_toSubalgebra]
  -- Up to squares, `β` and `γ` are `1 + 2X` and `1 + 2X'` with `X`, `X'` integral.
  obtain ⟨U, hU, rfl⟩ : ∃ U : Lˣ, (U : L) = 1 + 2 * X ∧ U * w ^ 2 = β :=
    ⟨β * (w⁻¹) ^ 2, by simp [hX], by simp⟩
  obtain ⟨U', hU', rfl⟩ : ∃ U' : Lˣ, (U' : L) = 1 + 2 * X' ∧ U' * w' ^ 2 = γ :=
    ⟨γ * (w'⁻¹) ^ 2, by simp [hX'], by simp⟩
  have hsub {V : Lˣ} {Y : 𝓞 L} (hV : (V : L) = 1 + 2 * Y) (v : HeightOneSpectrum (𝓞 L)) :
      v.valuation L ((V : L) - 1) ≤ v.valuation L 2 := by
    rw [hV, add_sub_cancel_left, map_mul]
    exact mul_le_of_le_one_right' (v.valuation_le_one Y)
  refine finprod_mem_eq_one_of_forall_eq_one
    (s := {v : HeightOneSpectrum (𝓞 L) | (2 : 𝓞 L) ∈ v.asIdeal}) fun v hv ↦ ?_
  rw [map_mul, map_pow, map_mul, map_pow, hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right]
  have hv2 := valuation_two_eq_exp_neg_two ha ha4 hα hgen hv
  exact hilbertSymbol_unitAtFinitePlace_eq_one_of_valuation_sub_one_le
    (by rw [hv2]; exact exp_lt_one_iff.mpr (by norm_num)) (by rw [hv2, log_exp]; decide)
    (hsub hU v) (hsub hU' v)

end TauCeti
