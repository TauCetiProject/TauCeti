/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Discriminant.Height
public import TauCeti.NumberTheory.LocalField.Eisenstein.RamificationPolygon.Basic
public import TauCeti.NumberTheory.LocalField.Eisenstein.RamificationPolygon.Rams
public import TauCeti.RingTheory.Polynomial.Eisenstein.IndexOfInseparability
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Analysis.Convex.Sequence.Vertex
import TauCeti.Data.ENat.Map
import TauCeti.Data.Nat.Choose.Factorization
import TauCeti.RingTheory.Polynomial.Eisenstein.LocalRing

/-!
# Indices of inseparability and the ramification polygon

Let `φ ∈ 𝒪[K][X]` be an Eisenstein polynomial of degree `n` over a nonarchimedean local field `K`
with residue characteristic `p`, let `α` be a root of `φ` generating `L = K(α)`, and let
`N` be the ramification polygon of `φ`, the Newton polygon of the ramification polynomial
`ρ(X) = α⁻ⁿ φ(α X + α)` for the normalized valuation of `L`. Write `ν = v_p(n)` and let
`i_j = TauCeti.indexOfInseparability φ j` be Heiermann's indices of inseparability.

Every coefficient `ρ_{p^j}` is a sum of terms `C(h, p^j) φ_h α^{h-n}` of pairwise distinct
valuations, and by Kummer's theorem `v_p(C(h, p^j)) = v_p(h) - j` when `p^j ∣ h`. Comparing the
exponents `h` with the regularized terms of `i_j` gives the **polygon relation**: for `j ≤ ν`

`N(p^j) ≤ i_j ≤ v_L(ρ_{p^j})`,

so the points `(p^j, i_j)` lie on or above the ramification polygon and meet it wherever the
polygon touches the coefficient `ρ_{p^j}`, in particular at all of its vertices among the powers
of `p`. At `j = 0` the abscissa `1` is the left endpoint of the polygon, so for separable `L/K`,
`i_0` is its height there: `i_0 = d(L/K) - n + 1`, the height of `L/K`.

Every point of the ramification polygon over `[1, p^ν]` lies on a face whose endpoints are such
vertices, so for separable `L/K` the polygon there is the lower convex envelope `i^*` of the points
`(p^j, i_j)`. Since the rams are the negated slopes of the polygon over the intervals
`[p^j, p^{j+1}]`, they are read off the indices: Eisenstein polynomials with the same indices of
inseparability have the same rams, whatever extensions their roots generate.

## Main results

* `i_j ≤ v_L(ρ_{p^j})`:
  `TauCeti.map_indexOfInseparability_le_normalizedRealAddVal_valuation_coeff_ramificationPolynomial`
* `TauCeti.newtonPolygon_ramificationPolynomial_pow_le_map_indexOfInseparability`:
  `N(p^j) ≤ i_j`.
* `TauCeti.newtonPolygon_ramificationPolynomial_pow_eq_map_indexOfInseparability`: equality where
  the polygon touches `ρ_{p^j}`, and its specializations to the endpoints of a finite face.
* `TauCeti.indexOfInseparability_zero_eq_height`: `i_0 = H(L/K)` for separable `L/K`.
* `TauCeti.newtonPolygon_ramificationPolynomial_le_indexOfInseparabilityEnvelope` and
  `TauCeti.newtonPolygon_ramificationPolynomial_eq_indexOfInseparabilityEnvelope`: the
  ramification polygon lies below the envelope `i^*` of the points `(p^j, i_j)`, and on `[1, p^ν]`
  it is that envelope.
* `TauCeti.cast_getElem_rams_eq_indexOfInseparabilityEnvelope` and
  `TauCeti.rams_eq_of_indexOfInseparability_eq`: the rams are the negated slopes of `i^*` over the
  intervals `[p^j, p^{j+1}]`, so they are determined by the indices.

## References

* V. Heiermann, *De nouveaux invariants numériques pour les extensions totalement ramifiées de
  corps locaux*, J. Number Theory 59 (1996), 159–202, Definition 3.13 and Lemma 3.16 (the
  indices), and Theorem 7.1 (the polygon relation).
* C. Greve and S. Pauli, *Ramification polygons, splitting fields, and Galois groups of Eisenstein
  polynomials*, Int. J. Number Theory 8 (2012), 1401–1424, §4.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField Polynomial IsDiscreteValuationRing
open TauCeti.IsDiscreteValuationRing (addVal_natCast_eq_factorization_nsmul)
open scoped IntermediateField

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [ValuativeExtension K L] in
/-- Adding the degree back to a term of `i_j^π`: `n v_K(φ_h) + h - n + n = n v_K(φ_h) + h` for
`h < n`, since `φ_h` lies in the maximal ideal. -/
private theorem natDegree_mul_addVal_coeff_add_tsub_add_cancel {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) {h : ℕ} (hhn : h < φ.natDegree) :
    (φ.natDegree : ℕ∞) * addVal 𝒪[K] (φ.coeff h) + h - φ.natDegree + φ.natDegree =
      φ.natDegree * addVal 𝒪[K] (φ.coeff h) + h :=
  tsub_add_cancel_of_le
    (le_add_right (le_mul_of_one_le_right zero_le (hφ.one_le_addVal_coeff hhn)))

/-- The coefficient valuation formula of the ramification polynomial with integer data:
`v_L(ρ_i) + n = min_{i ≤ h ≤ n} (n v_K(C(h, i) φ_h) + h)` for `1 ≤ i`, read in `ℕ∞`. -/
private theorem normalizedRealAddVal_valuation_coeff_add_natDegree_eq_map {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {i : ℕ} (hi : 1 ≤ i) :
    (valuation L).normalizedRealAddVal
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff i) +
      (φ.natDegree : WithTop ℝ) =
      ENat.map ((↑) : ℕ → ℝ) ((Finset.Icc i φ.natDegree).inf fun h ↦
        φ.natDegree * addVal 𝒪[K] ((h.choose i : 𝒪[K]) * φ.coeff h) + h) := by
  rw [normalizedRealAddVal_valuation_coeff_ramificationPolynomial_add_natDegree hφ hroot hgen hi,
    Finset.apply_inf_eq_inf_comp_of_linearOrder _
      (ENat.map_natCast_strictMono (α := ℝ)).monotone rfl]
  have hn : (φ.natDegree : ℕ∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natDegree_pos_of_eisenstein_adjoin_eq_top hφ hroot hgen).ne'
  refine Finset.inf_congr rfl fun h _ ↦ ?_
  rw [Function.comp_apply, normalizedRealAddVal_valuation_coe_integer]
  cases addVal 𝒪[K] ((h.choose i : 𝒪[K]) * φ.coeff h) using ENat.recTopCoe with
  | top => simp [ENat.mul_top hn]
  | coe m =>
    rw [show (φ.natDegree : ℕ∞) * m + h = ((φ.natDegree * m + h : ℕ) : ℕ∞) by norm_cast]
    simp only [ENat.map_natCast, WithTop.map_coe]
    norm_cast

/-- The term of exponent `h` bounds `ρ_{p^b}` whenever `p^b ∣ h`, with the exact `p`-adic valuation
`v_p(h) - b` of `C(h, p^b)` from Kummer's theorem. -/
private theorem normalizedRealAddVal_valuation_coeff_pow_add_natDegree_le {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {b h : ℕ} (hh0 : h ≠ 0) (hhn : h ≤ φ.natDegree) (hb : b ≤ h.factorization (ringChar 𝓀[K])) :
    (valuation L).normalizedRealAddVal
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff (ringChar 𝓀[K] ^ b)) +
      (φ.natDegree : WithTop ℝ) ≤
      ENat.map ((↑) : ℕ → ℝ) (φ.natDegree * ((h.factorization (ringChar 𝓀[K]) - b : ℕ) •
        addVal 𝒪[K] (ringChar 𝓀[K] : 𝒪[K]) + addVal 𝒪[K] (φ.coeff h)) + h) := by
  set p := ringChar 𝓀[K]
  have hp : p.Prime := CharP.char_is_prime 𝓀[K] p
  have hdvd : p ^ b ∣ h := (hp.pow_dvd_iff_le_factorization hh0).mpr hb
  have hle : p ^ b ≤ h := Nat.le_of_dvd (Nat.pos_of_ne_zero hh0) hdvd
  rw [normalizedRealAddVal_valuation_coeff_add_natDegree_eq_map hφ hroot hgen
    (Nat.one_le_pow b p hp.pos)]
  refine ENat.map_natCast_strictMono.monotone ((Finset.inf_le (Finset.mem_Icc.mpr ⟨hle, hhn⟩)).trans
    (le_of_eq ?_))
  rw [addVal_mul, addVal_natCast_eq_factorization_nsmul (Nat.choose_pos hle).ne',
    Nat.factorization_choose_pow_of_le_factorization hb]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [ValuativeExtension K L] in
/-- The valuation of the leading term of `ρ_{p^j}`: `v_K(C(n, p^j) φ_n) = (ν - j) v_K(p)` for
`j ≤ ν`, since `v_p(C(n, p^j)) = ν - j` by Kummer's theorem and `φ_n` is a unit. -/
private theorem addVal_choose_pow_mul_coeff_natDegree {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) (hn : 0 < φ.natDegree) {j : ℕ}
    (hj : j ≤ φ.natDegree.factorization (ringChar 𝓀[K])) :
    addVal 𝒪[K] ((φ.natDegree.choose (ringChar 𝓀[K] ^ j) : 𝒪[K]) * φ.coeff φ.natDegree) =
      (φ.natDegree.factorization (ringChar 𝓀[K]) - j : ℕ) * addVal 𝒪[K] (ringChar 𝓀[K] : 𝒪[K]) := by
  rw [addVal_mul, addVal_natCast_eq_factorization_nsmul (Nat.choose_pos
      (Nat.le_of_dvd hn ((ringChar_pow_dvd_iff_le_factorization 𝓀[K] hn.ne').mpr hj))).ne',
    Nat.factorization_choose_pow_of_le_factorization hj, coeff_natDegree,
    addVal_eq_zero_iff.mpr hφ.isUnit_leadingCoeff, add_zero, nsmul_eq_mul]

/-- The regularized term of `i_j` through the leading exponent: `v_L(ρ_{p^j}) ≤ (ν - j) n v_K(p)`
for `j ≤ ν`, since `v_p(C(n, p^j)) = ν - j`. -/
private theorem normalizedRealAddVal_valuation_coeff_pow_le_map {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {j : ℕ} (hj : j ≤ φ.natDegree.factorization (ringChar 𝓀[K])) :
    (valuation L).normalizedRealAddVal
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff (ringChar 𝓀[K] ^ j)) ≤
      ENat.map ((↑) : ℕ → ℝ) ((φ.natDegree.factorization (ringChar 𝓀[K]) - j : ℕ) *
        (φ.natDegree * addVal 𝒪[K] (ringChar 𝓀[K] : 𝒪[K]))) := by
  have hn := natDegree_pos_of_eisenstein_adjoin_eq_top hφ hroot hgen
  have hph := Nat.le_of_dvd hn ((ringChar_pow_dvd_iff_le_factorization 𝓀[K] hn.ne').mpr hj)
  refine (WithTop.add_le_add_iff_right (WithTop.natCast_ne_top φ.natDegree)).mp ?_
  rw [normalizedRealAddVal_valuation_coeff_add_natDegree_eq_map hφ hroot hgen
    (Nat.one_le_pow j _ (CharP.char_is_prime 𝓀[K] _).pos), ← ENat.map_natCast_natCast,
    ← ENat.map_natCast_add]
  refine ENat.map_natCast_strictMono.monotone
    ((Finset.inf_le (Finset.mem_Icc.mpr ⟨hph, le_rfl⟩)).trans_eq ?_)
  rw [addVal_choose_pow_mul_coeff_natDegree hφ hn hj, mul_left_comm]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [ValuativeExtension K L] in
/-- The leading term of `ρ_{p^j}` is at least `i_j`: `i_j + n ≤ n v_K(C(n, p^j) φ_n) + n`, through
the regularized term `i_ν^π + (ν - j) n v_K(p) = (ν - j) n v_K(p)` and `v_p(C(n, p^j)) = ν - j`. -/
private theorem indexOfInseparability_add_natDegree_le_natDegree {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) (hn : 0 < φ.natDegree) {j : ℕ}
    (hj : j ≤ φ.natDegree.factorization (ringChar 𝓀[K])) :
    indexOfInseparability φ j + φ.natDegree ≤
      φ.natDegree * addVal 𝒪[K] ((φ.natDegree.choose (ringChar 𝓀[K] ^ j) : 𝒪[K]) *
        φ.coeff φ.natDegree) + φ.natDegree := by
  have h0 := indexOfInseparabilityAt_factorization hφ hn
  have hi : indexOfInseparability φ j ≤ (φ.natDegree.factorization (ringChar 𝓀[K]) - j : ℕ) *
      (φ.natDegree * addVal 𝒪[K] (ringChar 𝓀[K] : 𝒪[K])) := by
    simpa [h0] using indexOfInseparability_le (φ := φ) hj le_rfl
  rw [addVal_choose_pow_mul_coeff_natDegree hφ hn hj, mul_left_comm]
  exact add_le_add hi le_rfl

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [ValuativeExtension K L] in
/-- A lower term of `ρ_{p^j}` is at least `i_j`: for `p^j ≤ h < n`,
`i_j + n ≤ n v_K(C(h, p^j) φ_h) + h`, through the regularized term at
`j' = max j (min (v_p(h)) ν)` and `v_p(C(h, p^j)) = v_p(h) - j` when `j ≤ v_p(h)`. -/
private theorem indexOfInseparability_add_natDegree_le_of_lt {φ : 𝒪[K][X]}
    (hφ : φ.IsEisensteinAt 𝓂[K]) {j h : ℕ} (hj : j ≤ φ.natDegree.factorization (ringChar 𝓀[K]))
    (hph : ringChar 𝓀[K] ^ j ≤ h) (hhn : h < φ.natDegree) :
    indexOfInseparability φ j + φ.natDegree ≤
      φ.natDegree * addVal 𝒪[K] ((h.choose (ringChar 𝓀[K] ^ j) : 𝒪[K]) * φ.coeff h) + h := by
  set p := ringChar 𝓀[K]
  have hp : p.Prime := CharP.char_is_prime 𝓀[K] p
  set n := φ.natDegree
  have hn : 0 < n := (Nat.zero_le h).trans_lt hhn
  have hh0 : h ≠ 0 := (Nat.pos_of_ne_zero (pow_ne_zero j hp.ne_zero)).trans_le hph |>.ne'
  set a := h.factorization p
  set ν := n.factorization p
  set j' := max j (min a ν) with hj'
  have hadm : ¬ (p ^ (j' + 1) ∣ h ∧ p ^ (j' + 1) ∣ n) := by
    rintro ⟨h₁, h₂⟩
    rcases le_total a ν with haν | hνa
    · exact Nat.pow_succ_factorization_not_dvd hh0 hp
        ((pow_dvd_pow p (by omega)).trans h₁)
    · exact Nat.pow_succ_factorization_not_dvd hn.ne' hp
        ((pow_dvd_pow p (by omega)).trans h₂)
  have hi := (indexOfInseparability_le (φ := φ) (le_max_left j (min a ν))
    (max_le hj (min_le_right a ν))).trans
    (add_le_add (indexOfInseparabilityAt_le hhn hadm) le_rfl)
  have hT : (n : ℕ∞) * addVal 𝒪[K] (φ.coeff h) + h - n + n =
      n * addVal 𝒪[K] (φ.coeff h) + h :=
    natDegree_mul_addVal_coeff_add_tsub_add_cancel hφ hhn
  have hC : ((j' - j : ℕ) : ℕ∞) * addVal 𝒪[K] (p : 𝒪[K]) ≤
      addVal 𝒪[K] ((h.choose (p ^ j) : ℕ) : 𝒪[K]) := by
    rcases le_or_gt j a with hja | haj
    · rw [addVal_natCast_eq_factorization_nsmul (Nat.choose_pos hph).ne',
        Nat.factorization_choose_pow_of_le_factorization hja, nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast (by omega : j' - j ≤ a - j)) _
    · rw [show j' - j = 0 by rw [hj']; omega, Nat.cast_zero, zero_mul]
      exact zero_le
  calc indexOfInseparability φ j + n
      ≤ n * addVal 𝒪[K] (φ.coeff h) + h - n +
          (j' - j : ℕ) * (n * addVal 𝒪[K] (p : 𝒪[K])) + n := add_le_add hi le_rfl
    _ = n * addVal 𝒪[K] (φ.coeff h) + h +
          n * ((j' - j : ℕ) * addVal 𝒪[K] (p : 𝒪[K])) := by
        rw [add_right_comm, hT, mul_left_comm]
    _ ≤ n * addVal 𝒪[K] (φ.coeff h) + h + n * addVal 𝒪[K] ((h.choose (p ^ j) : ℕ) : 𝒪[K]) :=
        add_le_add le_rfl (mul_le_mul_right hC _)
    _ = n * addVal 𝒪[K] ((h.choose (p ^ j) : 𝒪[K]) * φ.coeff h) + h := by
        rw [addVal_mul]
        ring

variable {φ : 𝒪[K][X]} (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
  (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
include hφ hroot hgen

/-- **Indices of inseparability bound the coefficients of the ramification polynomial**:
for `j ≤ v_p(n)`, `i_j ≤ v_L(ρ_{p^j})`. -/
theorem map_indexOfInseparability_le_normalizedRealAddVal_valuation_coeff_ramificationPolynomial
    {j : ℕ} (hj : j ≤ φ.natDegree.factorization (ringChar 𝓀[K])) :
    ENat.map ((↑) : ℕ → ℝ) (indexOfInseparability φ j) ≤
      (valuation L).normalizedRealAddVal
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff (ringChar 𝓀[K] ^ j)) := by
  have hn := natDegree_pos_of_eisenstein_adjoin_eq_top hφ hroot hgen
  refine (WithTop.add_le_add_iff_right (WithTop.natCast_ne_top φ.natDegree)).mp ?_
  rw [normalizedRealAddVal_valuation_coeff_add_natDegree_eq_map hφ hroot hgen
    (Nat.one_le_pow j _ (CharP.char_is_prime 𝓀[K] _).pos), ← ENat.map_natCast_natCast,
    ← ENat.map_natCast_add]
  refine ENat.map_natCast_strictMono.monotone (Finset.le_inf fun h hh ↦ ?_)
  obtain ⟨hph, hhn⟩ := Finset.mem_Icc.mp hh
  rcases eq_or_lt_of_le hhn with rfl | hhn
  · exact indexOfInseparability_add_natDegree_le_natDegree hφ hn hj
  · exact indexOfInseparability_add_natDegree_le_of_lt hφ hj hph hhn

/-- The polygon relation at a term `n v_K(φ_h) + h - n + (j' - j) n v_K(p)` of `i_j` with
`p^{j'+1} ∣ n`: then `v_p(h) ≤ j'`, and the polygon at `p^j` is compared with `ρ` at
`p^{min (v_p h) j}`. -/
private theorem newtonPolygon_ramificationPolynomial_pow_le_of_dvd {j j' h : ℕ}
    (hj : j ≤ φ.natDegree.factorization (ringChar 𝓀[K])) (hjj' : j ≤ j') (hhn : h < φ.natDegree)
    (hadm : ¬ (ringChar 𝓀[K] ^ (j' + 1) ∣ h ∧ ringChar 𝓀[K] ^ (j' + 1) ∣ φ.natDegree))
    (hdvd : ringChar 𝓀[K] ^ (j' + 1) ∣ φ.natDegree) :
    (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal (ringChar 𝓀[K] ^ j) ≤
      ENat.map ((↑) : ℕ → ℝ) (φ.natDegree * addVal 𝒪[K] (φ.coeff h) + h - φ.natDegree) +
        ENat.map ((↑) : ℕ → ℝ)
          ((j' - j : ℕ) * (φ.natDegree * addVal 𝒪[K] (ringChar 𝓀[K] : 𝒪[K]))) := by
  set p := ringChar 𝓀[K]
  have hp : p.Prime := CharP.char_is_prime 𝓀[K] p
  obtain ⟨-, -, -, hα0, -, -⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  set n := φ.natDegree
  set ρ := ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α
  have hn : 0 < n := (Nat.zero_le h).trans_lt hhn
  have hpj : p ^ j ≤ n :=
    Nat.le_of_dvd hn ((ringChar_pow_dvd_iff_le_factorization 𝓀[K] hn.ne').mpr hj)
  have hNle := ρ.newtonPolygon_le (valuation L).normalizedRealAddVal
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hadm ⟨dvd_zero _, hdvd⟩
  set a := h.factorization p
  have haj' : a ≤ j' := by
    by_contra hlt
    exact hadm ⟨(hp.pow_dvd_iff_le_factorization hh0).mpr (by omega), hdvd⟩
  have hb := normalizedRealAddVal_valuation_coeff_pow_add_natDegree_le hφ hroot hgen hh0 hhn.le
    (min_le_left a j)
  have hcoeff : (valuation L).normalizedRealAddVal (ρ.coeff (p ^ min a j)) ≤
      ENat.map ((↑) : ℕ → ℝ) (n * addVal 𝒪[K] (φ.coeff h) + h - n) +
        ENat.map ((↑) : ℕ → ℝ) ((j' - j : ℕ) * (n * addVal 𝒪[K] (p : 𝒪[K]))) := by
    refine (WithTop.add_le_add_iff_right (WithTop.natCast_ne_top n)).mp (hb.trans ?_)
    rw [← ENat.map_natCast_natCast n, ← ENat.map_natCast_add, ← ENat.map_natCast_add]
    refine ENat.map_natCast_strictMono.monotone ?_
    have hT : (n : ℕ∞) * addVal 𝒪[K] (φ.coeff h) + h - n + n =
        n * addVal 𝒪[K] (φ.coeff h) + h :=
      natDegree_mul_addVal_coeff_add_tsub_add_cancel hφ hhn
    calc _ = n * addVal 𝒪[K] (φ.coeff h) + h +
            ((a - min a j : ℕ) : ℕ∞) * (n * addVal 𝒪[K] (p : 𝒪[K])) := by
          rw [nsmul_eq_mul]
          ring
      _ ≤ n * addVal 𝒪[K] (φ.coeff h) + h +
            ((j' - j : ℕ) : ℕ∞) * (n * addVal 𝒪[K] (p : 𝒪[K])) := by
          exact add_le_add le_rfl
            (mul_le_mul_left (by exact_mod_cast (by omega : a - min a j ≤ j' - j)) _)
      _ = _ := by rw [add_right_comm _ _ (n : ℕ∞), hT]
  rcases le_total j a with hja | haj
  · rw [min_eq_right hja] at hcoeff
    exact (hNle _).trans hcoeff
  · rw [min_eq_left haj] at hcoeff
    refine ((ρ.isConvexSeq_newtonPolygon _).le_max (Nat.pow_le_pow_right hp.pos haj) hpj).trans
      (max_le ((hNle _).trans hcoeff) ?_)
    exact (newtonPolygon_ramificationPolynomial_natDegree hφ.isUnit_leadingCoeff hα0).trans_le
      (add_nonneg ENat.map_natCast_nonneg ENat.map_natCast_nonneg)

/-- **The polygon relation**: for `j ≤ v_p(n)` the ramification polygon `N` satisfies
`N(p^j) ≤ i_j`, so the points `(p^j, i_j)` lie on or above it. -/
theorem newtonPolygon_ramificationPolynomial_pow_le_map_indexOfInseparability
    {j : ℕ} (hj : j ≤ φ.natDegree.factorization (ringChar 𝓀[K])) :
    (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal (ringChar 𝓀[K] ^ j) ≤
      ENat.map ((↑) : ℕ → ℝ) (indexOfInseparability φ j) := by
  by_cases htop : indexOfInseparability φ j = ⊤
  · simp [htop]
  obtain ⟨j', h, hjj', hj'ν, hhn, hadm, heq⟩ := exists_indexOfInseparability_eq htop
  rw [heq, ENat.map_natCast_add]
  by_cases hdvd : ringChar 𝓀[K] ^ (j' + 1) ∣ φ.natDegree
  · exact newtonPolygon_ramificationPolynomial_pow_le_of_dvd hφ hroot hgen hj hjj' hhn hadm hdvd
  · -- `p ^ (j' + 1) ∤ n` forces `j' = ν`: use the leading exponent
    have hj'eq : j' = φ.natDegree.factorization (ringChar 𝓀[K]) := le_antisymm hj'ν (by
      by_contra hlt
      exact hdvd ((ringChar_pow_dvd_iff_le_factorization 𝓀[K]
        (natDegree_pos_of_eisenstein_adjoin_eq_top hφ hroot hgen).ne').mpr (by omega)))
    subst hj'eq
    exact ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon_le _ _).trans
      ((normalizedRealAddVal_valuation_coeff_pow_le_map hφ hroot hgen hj).trans
        (le_add_of_nonneg_left ENat.map_natCast_nonneg))

/-- **Equality at the contact points**: where the ramification polygon touches the coefficient
`ρ_{p^j}`, it passes through `(p^j, i_j)`. -/
theorem newtonPolygon_ramificationPolynomial_pow_eq_map_indexOfInseparability
    {j : ℕ} (hj : j ≤ φ.natDegree.factorization (ringChar 𝓀[K]))
    (hN : (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal (ringChar 𝓀[K] ^ j) =
      (valuation L).normalizedRealAddVal
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff (ringChar 𝓀[K] ^ j))) :
    (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal (ringChar 𝓀[K] ^ j) =
      ENat.map ((↑) : ℕ → ℝ) (indexOfInseparability φ j) :=
  le_antisymm
    (newtonPolygon_ramificationPolynomial_pow_le_map_indexOfInseparability hφ hroot hgen hj)
    (hN ▸ map_indexOfInseparability_le_normalizedRealAddVal_valuation_coeff_ramificationPolynomial
      hφ hroot hgen hj)

/-- **The vertices of the polygon at powers of `p`**: if `p^j` is the left endpoint of a finite face
of the ramification polygon, then the polygon passes through `(p^j, i_j)`. -/
theorem newtonPolygon_ramificationPolynomial_pow_eq_map_indexOfInseparability_of_isFiniteFace_left
    {j u : ℕ} {σ : ℝ} (hj : j ≤ φ.natDegree.factorization (ringChar 𝓀[K]))
    (hface : IsFiniteFace ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
      (valuation L).normalizedRealAddVal) σ (ringChar 𝓀[K] ^ j) u) :
    (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal (ringChar 𝓀[K] ^ j) =
      ENat.map ((↑) : ℕ → ℝ) (indexOfInseparability φ j) :=
  newtonPolygon_ramificationPolynomial_pow_eq_map_indexOfInseparability hφ hroot hgen hj
    (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).isLowerConvexEnvelope_newtonPolygon
      _).eq_left_of_isFiniteFace hface)

/-- **The vertices of the polygon at powers of `p`**: if `p^j` is the right endpoint of a finite
face of the ramification polygon, then the polygon passes through `(p^j, i_j)`. -/
theorem newtonPolygon_ramificationPolynomial_pow_eq_map_indexOfInseparability_of_isFiniteFace_right
    {j l : ℕ} {σ : ℝ} (hj : j ≤ φ.natDegree.factorization (ringChar 𝓀[K]))
    (hface : IsFiniteFace ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
      (valuation L).normalizedRealAddVal) σ l (ringChar 𝓀[K] ^ j)) :
    (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal (ringChar 𝓀[K] ^ j) =
      ENat.map ((↑) : ℕ → ℝ) (indexOfInseparability φ j) :=
  newtonPolygon_ramificationPolynomial_pow_eq_map_indexOfInseparability hφ hroot hgen hj
    (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).isLowerConvexEnvelope_newtonPolygon
      _).eq_right_of_isFiniteFace hface)

/-- **The first index of inseparability is the height**: `i_0 = d(L/K) - n + 1 = H(L/K)` for a
separable Eisenstein extension. -/
theorem indexOfInseparability_zero_eq_height [Algebra.IsSeparable K L] :
    indexOfInseparability φ 0 = height K L := by
  obtain ⟨-, -, -, -, -, he⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  have hle :=
    map_indexOfInseparability_le_normalizedRealAddVal_valuation_coeff_ramificationPolynomial
      hφ hroot hgen (Nat.zero_le _)
  have hge := newtonPolygon_ramificationPolynomial_pow_le_map_indexOfInseparability hφ hroot hgen
    (Nat.zero_le (φ.natDegree.factorization (ringChar 𝓀[K])))
  rw [pow_zero, normalizedRealAddVal_valuation_coeff_one_ramificationPolynomial hφ hroot hgen]
    at hle
  rw [pow_zero, newtonPolygon_ramificationPolynomial_one hφ hroot hgen] at hge
  have hH : (((differentExponent K L : ℝ) + 1 - φ.natDegree : ℝ) : WithTop ℝ) =
      ENat.map ((↑) : ℕ → ℝ) (height K L) := by
    rw [ENat.map_natCast, ← he]
    congr 1
    have := height_add_ramificationIndex K L
    rw [sub_eq_iff_eq_add]
    exact_mod_cast this.symm
  rw [hH] at hle hge
  exact ENat.map_natCast_injective (le_antisymm hle hge)

/-- The ramification polygon lies below the envelope `i^*` of the points `(p^j, i_j)`. -/
theorem newtonPolygon_ramificationPolynomial_le_indexOfInseparabilityEnvelope :
    (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal ≤
      indexOfInseparabilityEnvelope φ := by
  refine (le_indexOfInseparabilityEnvelope_iff (Polynomial.isConvexSeq_newtonPolygon _ _)).mpr
    fun j ↦ ?_
  rcases le_or_gt j (φ.natDegree.factorization (ringChar 𝓀[K])) with hj | hj
  · exact newtonPolygon_ramificationPolynomial_pow_le_map_indexOfInseparability hφ hroot hgen hj
  · simp [indexOfInseparability_eq_top hj]

/-- Where the ramification polygon meets a point `(p^j, i_j)`, so does the envelope `i^*`. -/
private theorem indexOfInseparabilityEnvelope_pow_eq_newtonPolygon_ramificationPolynomial
    {j : ℕ} (hj : (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
      (valuation L).normalizedRealAddVal (ringChar 𝓀[K] ^ j) =
        (indexOfInseparability φ j).map ((↑) : ℕ → ℝ)) :
    indexOfInseparabilityEnvelope φ (ringChar 𝓀[K] ^ j) =
      (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal (ringChar 𝓀[K] ^ j) :=
  le_antisymm ((indexOfInseparabilityEnvelope_pow_le φ j).trans_eq hj.symm)
    (newtonPolygon_ramificationPolynomial_le_indexOfInseparabilityEnvelope hφ hroot hgen _)

/-- **The ramification polygon is the envelope of the indices of inseparability.** On
`[1, p ^ ν]`, `ν = v_p(n)`, the ramification polygon is the lower convex envelope `i^*` of the
points `(p ^ j, i_j)`. -/
theorem newtonPolygon_ramificationPolynomial_eq_indexOfInseparabilityEnvelope
    [Algebra.IsSeparable K L] {x : ℕ}
    (hx : 1 ≤ x) (hxν : x ≤ ringChar 𝓀[K] ^ φ.natDegree.factorization (ringChar 𝓀[K])) :
    (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal x =
      indexOfInseparabilityEnvelope φ x := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hνw : φ.natDegree.factorization (ringChar 𝓀[K]) =
      padicValNat (ringChar 𝓀[K]) φ.natDegree :=
    (Nat.factorization_def _ hp).trans Nat.padicValNat_def.symm
  have hconv := (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).isConvexSeq_newtonPolygon
    (valuation L).normalizedRealAddVal
  have hzero := isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen
  rw [← hνw] at hzero
  rcases eq_or_lt_of_le hxν with rfl | hxlt
  · -- `p ^ ν` is the left end of the horizontal face.
    exact (indexOfInseparabilityEnvelope_pow_eq_newtonPolygon_ramificationPolynomial hφ hroot hgen
      (newtonPolygon_ramificationPolynomial_pow_eq_map_indexOfInseparability_of_isFiniteFace_left
        hφ hroot hgen le_rfl hzero)).symm
  -- Otherwise `x` lies on a face of negative slope, whose endpoints are powers of `p` where the
  -- polygon meets the points; the envelope agrees with the polygon at both ends, and a convex
  -- sequence above an affine one that meets it at both ends agrees with it in between.
  have hedge : x ∈ finiteEdges
      ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) := by
    rw [finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen]
    exact ⟨hx, hxlt.trans_le hzero.left_le_right⟩
  obtain ⟨l, u, hface⟩ := exists_isFiniteFace_newtonPolygon
    (fun h ↦ (mem_finiteEdges.mp hedge).1 (by rw [h, Pi.top_apply])) (unitSlope _ x)
  have hmem : x ∈ Set.Ico l u := by
    rw [← hface.setOf_unitSlope_eq hconv]
    exact ⟨hedge, rfl⟩
  obtain ⟨a, d, -, had, rfl, rfl⟩ := exists_pow_endpoints_of_isFiniteFace_of_neg hφ hroot hgen
    (hzero.unitSlope_lt hconv hedge hxlt) (hmem.1.trans_lt hmem.2) hface
  rw [← hνw] at had
  obtain ⟨c, -, hsupp⟩ := hface.exists_intercept
  have hon {m : ℕ} (hm : m ∈ Set.Icc (ringChar 𝓀[K] ^ a) (ringChar 𝓀[K] ^ (a + d))) :=
    mem_supportingFace.mp (hsupp.symm.subset hm)
  have hl := indexOfInseparabilityEnvelope_pow_eq_newtonPolygon_ramificationPolynomial hφ hroot hgen
    (newtonPolygon_ramificationPolynomial_pow_eq_map_indexOfInseparability_of_isFiniteFace_left
      hφ hroot hgen (by omega) hface)
  have hu := indexOfInseparabilityEnvelope_pow_eq_newtonPolygon_ramificationPolynomial hφ hroot hgen
    (newtonPolygon_ramificationPolynomial_pow_eq_map_indexOfInseparability_of_isFiniteFace_right
      hφ hroot hgen had hface)
  rw [hon ⟨hmem.1, hmem.2.le⟩]
  exact ((isConvexSeq_indexOfInseparabilityEnvelope φ).eq_affine_of_affine_le
    (hl.trans (hon ⟨le_rfl, hface.left_le_right⟩)) (hu.trans (hon ⟨hface.left_le_right, le_rfl⟩))
    hmem.1 hmem.2.le ((hon ⟨hmem.1, hmem.2.le⟩).symm.trans_le
      (newtonPolygon_ramificationPolynomial_le_indexOfInseparabilityEnvelope hφ hroot hgen x))).symm

/-- **The rams from the indices of inseparability.** With `w = v_p(n)`, the ram of index `k` is the
negated slope of the envelope `i^*` of the points `(p ^ j, i_j)` over
`[p ^ (w - (k + 1)), p ^ (w - k)]`. -/
theorem cast_getElem_rams_eq_indexOfInseparabilityEnvelope [Algebra.IsSeparable K L] {k : ℕ}
    (hk : k < (rams (φ.map (algebraMap 𝒪[K] K)) α).length) :
    (((rams (φ.map (algebraMap 𝒪[K] K)) α)[k] : ℚ) : ℝ) =
      ((indexOfInseparabilityEnvelope φ
            (ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1)))).untop₀ -
          (indexOfInseparabilityEnvelope φ
            (ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - k))).untop₀) /
        ((ringChar 𝓀[K] : ℝ) ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - k) -
          (ringChar 𝓀[K] : ℝ) ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1))) := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hνw : φ.natDegree.factorization (ringChar 𝓀[K]) =
      padicValNat (ringChar 𝓀[K]) φ.natDegree :=
    (Nat.factorization_def _ hp).trans Nat.padicValNat_def.symm
  have hpow {i : ℕ} (hi : i ≤ padicValNat (ringChar 𝓀[K]) φ.natDegree) :=
    newtonPolygon_ramificationPolynomial_eq_indexOfInseparabilityEnvelope hφ hroot hgen
      (Nat.one_le_pow _ _ hp.pos) (hνw ▸ Nat.pow_le_pow_right hp.pos hi)
  rw [cast_getElem_rams,
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K),
    hpow (Nat.sub_le _ _), hpow (Nat.sub_le _ _)]

/-- **The rams are determined by the indices of inseparability**: Eisenstein polynomials over `K`
with the same indices of inseparability have the same rams, even when their roots generate
different extensions of `K`. -/
theorem rams_eq_of_indexOfInseparability_eq [Algebra.IsSeparable K L] {L' : Type*} [Field L']
    [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L'] [Algebra K L']
    [ValuativeExtension K L'] [Algebra.IsSeparable K L']
    {φ' : 𝒪[K][X]} (hφ' : φ'.IsEisensteinAt 𝓂[K]) {α' : L'}
    (hroot' : ((φ'.map (algebraMap 𝒪[K] K)).map (algebraMap K L')).IsRoot α')
    (hgen' : K⟮α'⟯ = ⊤) (hi : indexOfInseparability φ' = indexOfInseparability φ) :
    rams (φ'.map (algebraMap 𝒪[K] K)) α' = rams (φ.map (algebraMap 𝒪[K] K)) α := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  -- The indices determine `ν = v_p(n)`, the only exponent with `i_ν = 0`.
  have hν : padicValNat (ringChar 𝓀[K]) φ'.natDegree =
      padicValNat (ringChar 𝓀[K]) φ.natDegree := by
    have h0 := indexOfInseparability_factorization hφ
      (natDegree_pos_of_eisenstein_adjoin_eq_top hφ hroot hgen)
    rw [← hi, indexOfInseparability_eq_zero_iff hφ'
      (natDegree_pos_of_eisenstein_adjoin_eq_top hφ' hroot' hgen')] at h0
    rw [Nat.padicValNat_def, Nat.padicValNat_def, ← Nat.factorization_def _ hp,
      ← Nat.factorization_def _ hp, h0]
  have henv : indexOfInseparabilityEnvelope φ' = indexOfInseparabilityEnvelope φ := by
    rw [indexOfInseparabilityEnvelope_def, indexOfInseparabilityEnvelope_def, hi]
  refine List.ext_getElem (by rw [length_rams_map, length_rams_map, hν]) fun k hk hk' ↦ ?_
  refine Rat.cast_injective (α := ℝ) ?_
  rw [cast_getElem_rams_eq_indexOfInseparabilityEnvelope hφ hroot hgen hk',
    cast_getElem_rams_eq_indexOfInseparabilityEnvelope hφ' hroot' hgen' hk, henv, hν]

end TauCeti
