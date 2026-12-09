/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Eisenstein.RamificationPolygon.Rams
import TauCeti.Analysis.Convex.Sequence.Vertex
import TauCeti.Data.Nat.Choose.Factorization
import TauCeti.Data.Nat.GCD
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.RingTheory.Polynomial.Eisenstein.LocalRing

/-!
# The denominator theorem for rams

Let `φ` be an Eisenstein polynomial of degree `n` with a root `α` generating `L/K`, let
`p = ringChar 𝓀[K]`, and let `ρ = ramificationPolynomial φ α` with coefficients `ρ_i`. A face of
negative slope `-r` of the ramification polygon runs between abscissae `p ^ a` and `p ^ (a + d)`
with `0 < d`, so its width is `p ^ a (p ^ d - 1)`; when `L/K` is separable, `r` is a ram of
multiplicity `d`. This file proves that the denominator of `r` divides `p ^ d - 1`, the
prime-to-`p` part of that width: `(p ^ d - 1) r` is an integer. This is the arithmetic constraint
on rams that the LMFDB records for `p`-adic fields. The weaker bound `r.den ∣ p ^ a (p ^ d - 1)`,
valid for any face with integral endpoint heights, is
`TauCeti.exists_rat_neg_eq_and_den_dvd_of_isFiniteFace_of_neg`.

## Implementation notes

The proof reads the exact valuation formula
`v_L(ρ_i) + n = min_{i ≤ h ≤ n} (n v_K(C(h, i) φ_h) + h)` at an endpoint `i = p ^ a` of the face,
which is a point where the heights `v_L(ρ_{p ^ c})`, `c < a`, are all strictly larger. If the
minimum is attained at `h` with `p ^ a ∤ h`, then `c = v_p(h) < a` and `p ∤ C(h, p ^ c)`, so the
same `h` bounds `v_L(ρ_{p ^ c})` by `v_L(ρ_{p ^ a})`, which is impossible. Hence `p ^ a ∣ h`, and
since also `p ^ a ∣ n`, the height `v_L(ρ_{p ^ a}) = n v_K(C(h, p ^ a) φ_h) + h - n` is a multiple
of `p ^ a`. The two endpoint heights then differ by a multiple of `p ^ a`, and dividing the
height difference `r p ^ a (p ^ d - 1)` by `p ^ a` gives the claim.

## Main results

* `TauCeti.exists_int_normalizedRealAddVal_valuation_coeff_pow_eq_pow_mul`: a height
  `v_L(ρ_{p ^ a})` below all the heights `v_L(ρ_{p ^ c})`, `c < a`, is a multiple of `p ^ a`.
* `TauCeti.den_dvd_pow_sub_one_of_isFiniteFace`: on a face of slope `-r` from `p ^ a` to
  `p ^ (a + d)`, the denominator of `r` divides `p ^ d - 1`.
* `TauCeti.den_dvd_ordCompl_count_newtonSlopes_ramificationPolynomial`: **the denominator
  theorem**, for every rational `r` the denominator of `r` divides the prime-to-`p` part of the
  multiplicity of `-r` among the Newton slopes of `ρ`.
* `TauCeti.exists_isFiniteFace_pow_count_rams`: a ram of multiplicity `d` is the negated slope
  of a face from `p ^ a` to `p ^ (a + d)`.
* `TauCeti.den_dvd_pow_count_rams_sub_one`: a ram of multiplicity `d` has denominator dividing
  `p ^ d - 1`.

## References

* C. Greve and S. Pauli, *Ramification polygons, splitting fields, and Galois groups of Eisenstein
  polynomials*, Int. J. Number Theory 8 (2012), 1401–1424, §4.
* The LMFDB knowl `lf.rams`.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField Polynomial
open scoped IntermediateField

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  {φ : 𝒪[K][X]} {α : L}

/-- For `1 ≤ i ≤ h ≤ n` and `p = ringChar 𝓀[K]`, the term of index `h` in the valuation formula
for `ρ_i` bounds the valuation of `ρ_{p ^ v_p(h)}`, since `p ∤ C(h, p ^ v_p(h))`. -/
private theorem normalizedRealAddVal_valuation_coeff_ordProj_add_natDegree_le
    (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {i h : ℕ} (hi : 1 ≤ i) (hih : i ≤ h) (hhn : h ≤ φ.natDegree) :
    (valuation L).normalizedRealAddVal
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff
          (ringChar 𝓀[K] ^ h.factorization (ringChar 𝓀[K]))) + (φ.natDegree : WithTop ℝ) ≤
      ((valuation K).normalizedRealAddVal (((h.choose i : 𝒪[K]) * φ.coeff h : 𝒪[K]) : K)).map
        ((φ.natDegree : ℝ) * ·) + (h : WithTop ℝ) := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hh0 : h ≠ 0 := by omega
  rw [normalizedRealAddVal_valuation_coeff_ramificationPolynomial_add_natDegree hφ hroot hgen
    (Nat.one_le_pow _ _ hp.pos)]
  refine (Finset.inf_le (Finset.mem_Icc.mpr ⟨Nat.ordProj_le _ hh0, hhn⟩)).trans
    (add_le_add (WithTop.monotone_map_iff.mpr (fun _ _ hab ↦
      mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)) ?_) le_rfl)
  simp only [Subring.coe_mul, Subring.coe_natCast, (valuation K).normalizedRealAddVal.map_mul]
  rw [normalizedRealAddVal_valuation_natCast_eq_zero_iff_not_dvd.mpr
    (Nat.not_dvd_choose_pow_factorization hp hh0), zero_add]
  exact le_add_of_nonneg_left (mem_integer_iff_normalizedRealAddVal_valuation_nonneg.mp
    (natCast_mem 𝒪[K] _))

/-- Let `p = ringChar 𝓀[K]` and `w = padicValNat p φ.natDegree`. If `v_L(ρ_{p ^ a})` is strictly
smaller than every `v_L(ρ_{p ^ c})` with `c < a`, then `a ≤ w`, since `v_L(ρ_{p ^ w}) = 0` is the
least height; hence `p ^ a` divides `φ.natDegree`. -/
private theorem pow_dvd_natDegree_of_forall_lt (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {a : ℕ}
    (hlt : ∀ c < a, (valuation L).normalizedRealAddVal
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff (ringChar 𝓀[K] ^ a)) <
      (valuation L).normalizedRealAddVal
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff (ringChar 𝓀[K] ^ c))) :
    ringChar 𝓀[K] ^ a ∣ φ.natDegree := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hfac : φ.natDegree.factorization (ringChar 𝓀[K]) =
      padicValNat (ringChar 𝓀[K]) φ.natDegree :=
    (Nat.factorization_def _ hp).trans Nat.padicValNat_def.symm
  refine (pow_dvd_pow _ (le_of_not_gt fun hwa ↦ ?_)).trans (hfac ▸ Nat.ordProj_dvd _ _)
  have := hlt _ hwa
  rw [normalizedRealAddVal_valuation_coeff_pow_padicValNat_ramificationPolynomial hφ hroot hgen]
    at this
  exact (normalizedRealAddVal_valuation_coeff_ramificationPolynomial_nonneg hφ hroot hgen
    _).not_gt this

/-- **Divisibility of descending `p`-power heights.** Let `p = ringChar 𝓀[K]`. If the coefficient
`ρ_{p ^ a}` of the ramification polynomial has finite valuation, strictly smaller than the
valuation of every `ρ_{p ^ c}` with `c < a`, then `v_L(ρ_{p ^ a})` is an integer multiple of
`p ^ a`. This applies at both endpoints of a face of negative slope of the ramification polygon. -/
theorem exists_int_normalizedRealAddVal_valuation_coeff_pow_eq_pow_mul
    (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {a : ℕ}
    (hne : (valuation L).normalizedRealAddVal
      ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff (ringChar 𝓀[K] ^ a)) ≠ ⊤)
    (hlt : ∀ c < a, (valuation L).normalizedRealAddVal
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff (ringChar 𝓀[K] ^ a)) <
      (valuation L).normalizedRealAddVal
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff (ringChar 𝓀[K] ^ c))) :
    ∃ z : ℤ, (valuation L).normalizedRealAddVal
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).coeff (ringChar 𝓀[K] ^ a)) =
      (((ringChar 𝓀[K] ^ a * z : ℤ) : ℝ) : WithTop ℝ) := by
  set p := ringChar 𝓀[K]
  set n := φ.natDegree
  set ρ := ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α
  have hp : p.Prime := CharP.char_is_prime 𝓀[K] p
  have hna : p ^ a ∣ n := pow_dvd_natDegree_of_forall_lt hφ hroot hgen hlt
  have hformula := normalizedRealAddVal_valuation_coeff_ramificationPolynomial_add_natDegree hφ
    hroot hgen (Nat.one_le_pow a p hp.pos)
  have hsum_ne : (valuation L).normalizedRealAddVal (ρ.coeff (p ^ a)) + (n : WithTop ℝ) ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨hne, WithTop.natCast_ne_top n⟩
  have hnonempty : (Finset.Icc (p ^ a) n).Nonempty :=
    Finset.ne_empty_iff_nonempty.mp fun h ↦ hsum_ne (by rw [hformula, h, Finset.inf_empty])
  obtain ⟨h, hh, hinf⟩ := Finset.exists_mem_eq_inf _ hnonempty fun h ↦
    ((valuation K).normalizedRealAddVal (((h.choose (p ^ a) : 𝒪[K]) * φ.coeff h : 𝒪[K]) : K)).map
      ((n : ℝ) * ·) + (h : WithTop ℝ)
  rw [hinf] at hformula
  obtain ⟨hah, hhn⟩ := Finset.mem_Icc.mp hh
  -- The minimum is attained at a multiple of `p ^ a`.
  have hha : p ^ a ∣ h := by
    by_contra hnd
    have hca : h.factorization p < a := lt_of_not_ge fun hac ↦
      hnd ((pow_dvd_pow p hac).trans (Nat.ordProj_dvd h p))
    refine (hlt _ hca).not_ge ((WithTop.add_le_add_iff_right (WithTop.natCast_ne_top n)).mp ?_)
    exact hformula ▸ normalizedRealAddVal_valuation_coeff_ordProj_add_natDegree_le hφ hroot hgen
      (Nat.one_le_pow a p hp.pos) hah hhn
  -- Read off the height as `n m + h - n` with `p ^ a ∣ n` and `p ^ a ∣ h`.
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [normalizedRealAddVal_valuation_coe_integer] at hformula
  cases hm : IsDiscreteValuationRing.addVal 𝒪[K] ((h.choose (p ^ a) : 𝒪[K]) * φ.coeff h)
    using ENat.recTopCoe with
  | top => exact (hsum_ne (by rw [hformula, hm]; rfl)).elim
  | coe m =>
    rw [hm, ← hx] at hformula
    simp only [ENat.map_natCast, WithTop.map_coe, ← WithTop.coe_natCast, ← WithTop.coe_add,
      WithTop.coe_eq_coe] at hformula
    obtain ⟨n', hn'⟩ := hna
    obtain ⟨h', hh'⟩ := hha
    refine ⟨n' * m + h' - n', ?_⟩
    rw [← hx, WithTop.coe_eq_coe]
    have hn'' : (n : ℝ) = (p : ℝ) ^ a * n' := by exact_mod_cast hn'
    have hh'' : (h : ℝ) = (p : ℝ) ^ a * h' := by exact_mod_cast hh'
    push_cast
    rw [hn'', hh''] at hformula
    linear_combination hformula

/-- A nonzero `r` such that `-r` is a Newton slope of the ramification polynomial is positive,
since these slopes are nonpositive. -/
private theorem pos_of_count_newtonSlopes_ramificationPolynomial_pos (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {r : ℚ} (hr0 : r ≠ 0)
    (hpos : 0 < ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
      (valuation L).normalizedRealAddVal).count (-(r : ℝ))) :
    0 < r := by
  refine lt_of_not_ge fun hr ↦ ?_
  have := nonpos_of_mem_newtonSlopes_ramificationPolynomial hφ hroot hgen
    (Multiset.count_pos.mp hpos)
  have : (r : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne hr hr0
  linarith

/-- **Ram denominators on a face.** Let `p = ringChar 𝓀[K]`. If the ramification polygon has a
finite face of slope `-r` from `p ^ a` to `p ^ (a + d)`, then the denominator of `r` divides
`p ^ d - 1`: the height difference `r p ^ a (p ^ d - 1)` of the face is a multiple of `p ^ a`. -/
theorem den_dvd_pow_sub_one_of_isFiniteFace (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {r : ℚ} {a d : ℕ}
    (hface : IsFiniteFace
      ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal)
      (-(r : ℝ)) (ringChar 𝓀[K] ^ a) (ringChar 𝓀[K] ^ (a + d))) :
    r.den ∣ ringChar 𝓀[K] ^ d - 1 := by
  set p := ringChar 𝓀[K]
  set ρ := ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α
  have hp : p.Prime := CharP.char_is_prime 𝓀[K] p
  -- A face of zero width or slope `0` gives nothing to prove; otherwise its slope is negative.
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hr' : (0 : ℝ) < r := by
    refine Rat.cast_pos.mpr (pos_of_count_newtonSlopes_ramificationPolynomial_pos hφ hroot hgen
      hr0 ?_)
    rw [count_newtonSlopes_of_isFiniteFace hface]
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega))
  obtain ⟨c, hc, ⟨hl, -⟩, ⟨hu, -⟩⟩ :=
    (ρ.isLowerConvexEnvelope_newtonPolygon
      (valuation L).normalizedRealAddVal).exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace
        hface
  -- Both endpoints lie on the supporting line, strictly below every earlier `p`-power height.
  have hmul {b : ℕ} (hb : (valuation L).normalizedRealAddVal (ρ.coeff (p ^ b)) =
      ((c + -(r : ℝ) * ((p ^ b : ℕ) : ℝ) : ℝ) : WithTop ℝ)) :
      ∃ z : ℤ, c + -(r : ℝ) * ((p ^ b : ℕ) : ℝ) = ((p ^ b * z : ℤ) : ℝ) := by
    have hlt (c' : ℕ) (hc' : c' < b) : (valuation L).normalizedRealAddVal (ρ.coeff (p ^ b)) <
        (valuation L).normalizedRealAddVal (ρ.coeff (p ^ c')) := by
      refine hb ▸ (WithTop.coe_lt_coe.mpr ?_).trans_le (isSupportingLine_iff_forall.mp hc (p ^ c'))
      have : ((p ^ c' : ℕ) : ℝ) < ((p ^ b : ℕ) : ℝ) :=
        Nat.cast_lt.mpr (Nat.pow_lt_pow_right hp.one_lt hc')
      nlinarith
    obtain ⟨z, hz⟩ := exists_int_normalizedRealAddVal_valuation_coeff_pow_eq_pow_mul hφ hroot hgen
      (hb ▸ WithTop.coe_ne_top) hlt
    exact ⟨z, WithTop.coe_injective (hb.symm.trans hz)⟩
  obtain ⟨zl, hzl⟩ := hmul (mem_supportingFace.mp hl)
  obtain ⟨zu, hzu⟩ := hmul (mem_supportingFace.mp hu)
  have hpa : (0 : ℝ) < (p : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hp.pos) a
  have hR : ((zl - p ^ d * zu : ℤ) : ℝ) = r * ((p ^ d - 1 : ℤ) : ℝ) := by
    push_cast at hzl hzu ⊢
    rw [pow_add] at hzu
    refine mul_left_cancel₀ hpa.ne' ?_
    linear_combination hzu - hzl
  have hQ : ((zl - p ^ d * zu : ℤ) : ℚ) = r * ((p ^ d - 1 : ℤ) : ℚ) := by exact_mod_cast hR
  have hcast : ((p ^ d - 1 : ℕ) : ℤ) = (p : ℤ) ^ d - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow d p hp.pos)]
    push_cast
    rfl
  exact Int.natCast_dvd_natCast.mp (hcast ▸ Rat.den_dvd_of_intCast_eq_mul_intCast r hQ)

/-- **The denominator theorem for rams.** Let `p = ringChar 𝓀[K]`. For every rational `r`, the
denominator of `r` divides the prime-to-`p` part `ordCompl[p]` of the multiplicity of `-r` among
the Newton slopes of the ramification polynomial. For a ram `r` of multiplicity `d`, that
multiplicity is the width `p ^ a (p ^ d - 1)` of its face, so `(p ^ d - 1) r` is an integer; for
any other `r` it is `0`. -/
theorem den_dvd_ordCompl_count_newtonSlopes_ramificationPolynomial (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    (r : ℚ) :
    r.den ∣ ordCompl[ringChar 𝓀[K]]
      (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
        (valuation L).normalizedRealAddVal).count (-(r : ℝ))) := by
  set p := ringChar 𝓀[K]
  set ρ := ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α
  have hp : p.Prime := CharP.char_is_prime 𝓀[K] p
  rcases Nat.eq_zero_or_pos ((ρ.newtonSlopes (valuation L).normalizedRealAddVal).count
    (-(r : ℝ))) with h0 | hpos
  · simp [h0]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hr := pos_of_count_newtonSlopes_ramificationPolynomial_pos hφ hroot hgen hr0 hpos
  obtain ⟨-, -, -, hα0, -, -⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  have hN : ρ.newtonPolygon (valuation L).normalizedRealAddVal ≠ ⊤ := fun h ↦ by
    simpa [ρ, h] using newtonPolygon_ramificationPolynomial_natDegree hφ.isUnit_leadingCoeff hα0
  obtain ⟨l, u, hface⟩ := exists_isFiniteFace_newtonPolygon hN (-(r : ℝ))
  rw [count_newtonSlopes_of_isFiniteFace hface] at hpos ⊢
  obtain ⟨a, d, hd, -, rfl, rfl⟩ := exists_pow_endpoints_of_isFiniteFace_of_neg hφ hroot hgen
    (neg_lt_zero.mpr (by exact_mod_cast hr)) (by omega) hface
  have hden := den_dvd_pow_sub_one_of_isFiniteFace hφ hroot hgen hface
  refine Nat.dvd_ordCompl_of_dvd_not_dvd (hden.trans ⟨p ^ a, ?_⟩) fun h ↦
    (hp.coprime_iff_not_dvd.mp (Nat.coprime_pow_sub_one hp.ne_zero hd.ne')) (h.trans hden)
  rw [pow_add, mul_comm (p ^ a), Nat.sub_one_mul]

section Rams

variable [Algebra.IsSeparable K L]

/-- The ram of index `k` equals `r` exactly when the unit slope of the ramification polygon at
`p ^ (w - 1 - k)` is `-r`. -/
private theorem getElem_rams_eq_iff (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {r : ℚ} {k : ℕ} (hk : k < (rams (φ.map (algebraMap 𝒪[K] K)) α).length) :
    (rams (φ.map (algebraMap 𝒪[K] K)) α)[k] = r ↔
      unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal)
        (ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - k)) = -(r : ℝ) := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have : k < padicValNat (ringChar 𝓀[K]) φ.natDegree := length_rams_map φ α ▸ hk
  rw [← neg_eq_iff_eq_neg, ← cast_getElem_rams_eq_neg_unitSlope hφ hroot hgen hk
    ⟨Nat.pow_le_pow_right hp.pos (by omega), Nat.pow_lt_pow_right hp.one_lt (by omega)⟩,
    Rat.cast_inj]

/-- If the ramification polygon has a finite face of slope `-r` from `p ^ a` to `p ^ (a + d)`
with `a + d ≤ w`, then `r` occurs exactly `d` times among the rams: the rams equal to `r` are those
whose interval `[p ^ j, p ^ (j + 1)]` has `a ≤ j < a + d`. -/
private theorem count_rams_eq_of_isFiniteFace (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {r : ℚ} {a d : ℕ} (had : a + d ≤ padicValNat (ringChar 𝓀[K]) φ.natDegree)
    (hface : IsFiniteFace
      ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal)
      (-(r : ℝ)) (ringChar 𝓀[K] ^ a) (ringChar 𝓀[K] ^ (a + d))) :
    (rams (φ.map (algebraMap 𝒪[K] K)) α).count r = d := by
  set N := (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
    (valuation L).normalizedRealAddVal
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hlen := length_rams_map φ α
  have hwn := (isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen).left_le_right
  have hset := hface.setOf_unitSlope_eq (Polynomial.isConvexSeq_newtonPolygon _ _)
  have hiff {j : ℕ} (hj : j < padicValNat (ringChar 𝓀[K]) φ.natDegree) :
      unitSlope N (ringChar 𝓀[K] ^ j) = -(r : ℝ) ↔ j ∈ Finset.Ico a (a + d) := by
    have h1 : (ringChar 𝓀[K] ^ j ∈ finiteEdges N ∧ unitSlope N (ringChar 𝓀[K] ^ j) = -(r : ℝ)) ↔
        ringChar 𝓀[K] ^ j ∈ Set.Ico (ringChar 𝓀[K] ^ a) (ringChar 𝓀[K] ^ (a + d)) :=
      Set.ext_iff.mp hset _
    rw [and_iff_right (finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen ▸
      ⟨Nat.one_le_pow _ _ hp.pos, (Nat.pow_lt_pow_right hp.one_lt hj).trans_le hwn⟩),
      Set.mem_Ico] at h1
    rw [h1, Finset.mem_Ico, Nat.pow_le_pow_iff_right hp.one_lt,
      Nat.pow_lt_pow_iff_right hp.one_lt]
  rw [List.count_eq_countP]
  conv_lhs => rw [← List.ofFn_getElem (xs := rams (φ.map (algebraMap 𝒪[K] K)) α)]
  rw [List.countP_ofFn, ← Nat.add_sub_cancel_left (n := a) (m := d), ← Nat.card_Ico a (a + d)]
  -- The ram of index `k` lives on the interval with exponent `j = w - 1 - k`.
  refine Finset.card_bij' (fun k _ ↦ padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - k)
    (fun j hj ↦ ⟨padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - j, by
      have := (Finset.mem_Ico.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : (k : ℕ) < padicValNat (ringChar 𝓀[K]) φ.natDegree := hlen ▸ k.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hk
    exact (hiff (by omega)).mp ((getElem_rams_eq_iff hφ hroot hgen k.isLt).mp hk)
  · intro j hj
    have hjw : j < padicValNat (ringChar 𝓀[K]) φ.natDegree := by
      have := (Finset.mem_Ico.mp hj).2; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
    refine (getElem_rams_eq_iff hφ hroot hgen (by omega)).mpr ?_
    rw [Nat.sub_sub_self (by omega : j ≤ padicValNat (ringChar 𝓀[K]) φ.natDegree - 1)]
    exact (hiff hjw).mpr hj
  · intro k _
    have hk' : (k : ℕ) < padicValNat (ringChar 𝓀[K]) φ.natDegree := hlen ▸ k.isLt
    ext
    simp only
    omega
  · intro j hj
    have := (Finset.mem_Ico.mp hj).2
    simp only
    omega

/-- **A run of equal rams is a single face.** Let `p = ringChar 𝓀[K]` and
`w = padicValNat p φ.natDegree`. A ram `r` occurring `d` times among the rams is the negated slope
of a finite face of the ramification polygon from `p ^ a` to `p ^ (a + d)`, for some `a` with
`a + d ≤ w`. -/
theorem exists_isFiniteFace_pow_count_rams (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {r : ℚ} (hr : r ∈ rams (φ.map (algebraMap 𝒪[K] K)) α) :
    ∃ a : ℕ, a + (rams (φ.map (algebraMap 𝒪[K] K)) α).count r ≤
        padicValNat (ringChar 𝓀[K]) φ.natDegree ∧
      IsFiniteFace ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal)
        (-(r : ℝ)) (ringChar 𝓀[K] ^ a)
        (ringChar 𝓀[K] ^ (a + (rams (φ.map (algebraMap 𝒪[K] K)) α).count r)) := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hwn := (isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen).left_le_right
  obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem hr
  have : k < padicValNat (ringChar 𝓀[K]) φ.natDegree := length_rams_map φ α ▸ hk
  -- The unit edge of the ram `r` has slope `-r`, so the face of slope `-r` contains it.
  have hedge : ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - k) ∈
      finiteEdges ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) :=
    finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen ▸
      ⟨Nat.one_le_pow _ _ hp.pos, (Nat.pow_lt_pow_right hp.one_lt (by omega)).trans_le hwn⟩
  obtain ⟨l, u, hface⟩ := exists_isFiniteFace_newtonPolygon
    (fun h ↦ (mem_finiteEdges.mp hedge).1 (by rw [h]; rfl)) (-(r : ℝ))
  have hmem : ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - k) ∈
      Set.Ico l u := by
    rw [← hface.setOf_unitSlope_eq (Polynomial.isConvexSeq_newtonPolygon _ _)]
    exact ⟨hedge, (getElem_rams_eq_iff hφ hroot hgen hk).mp hkr⟩
  obtain ⟨a, d, -, had, rfl, rfl⟩ := exists_pow_endpoints_of_isFiniteFace_of_neg hφ hroot hgen
    (neg_lt_zero.mpr (by exact_mod_cast pos_of_mem_rams hφ hroot hgen hr))
    (lt_of_le_of_lt hmem.1 hmem.2) hface
  rw [count_rams_eq_of_isFiniteFace hφ hroot hgen had hface]
  exact ⟨a, had, hface⟩

/-- **The denominator of a ram divides `p ^ d - 1`, `d` its multiplicity.** Let
`p = ringChar 𝓀[K]`. A ram `r` occurring `d` times among the rams spans a single face of the
ramification polygon, from `p ^ a` to `p ^ (a + d)`, and `(p ^ d - 1) r` is an integer. -/
theorem den_dvd_pow_count_rams_sub_one (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {r : ℚ} (hr : r ∈ rams (φ.map (algebraMap 𝒪[K] K)) α) :
    r.den ∣ ringChar 𝓀[K] ^ (rams (φ.map (algebraMap 𝒪[K] K)) α).count r - 1 :=
  have ⟨_, _, hface⟩ := exists_isFiniteFace_pow_count_rams hφ hroot hgen hr
  den_dvd_pow_sub_one_of_isFiniteFace hφ hroot hgen hface

end Rams

end TauCeti
