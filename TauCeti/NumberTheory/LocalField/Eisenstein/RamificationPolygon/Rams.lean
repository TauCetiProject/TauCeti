/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Eisenstein.RamificationPolygon.Basic

/-!
# Rams of an Eisenstein extension

Let `φ` be an Eisenstein polynomial of degree `n` with a root `α` generating the separable
extension `L/K`, let `p = ringChar 𝓀[K]` and `w = padicValNat p n`, and let `N` be the
ramification polygon, the Newton polygon of `ramificationPolynomial φ α` for the normalized
valuation `(valuation L).normalizedRealAddVal`.
The *rams* of `(φ, α)` are the rational numbers `r_1, …, r_w`, where `r_k` is the negated slope of
the chord of `N` over `[p ^ (w - k), p ^ (w - k + 1)]`, an infinite height being read as `0`.

The polygon is affine on each interval `[p ^ j, p ^ (j + 1)]` with `j < w` and horizontal on
`[p ^ w, n]`, so the rams are the negated slopes of `N` read from the abscissa `p ^ w` down to
`1`. They are positive and nondecreasing, and the finite Newton slopes of the ramification
polynomial are `-r_k` with multiplicity `p ^ (w - k + 1) - p ^ (w - k)` together with `0` with
multiplicity `n - p ^ w`. Since these slopes are the negated valuations of the normalized root
differences `(α' - α) / α`, the rams record those valuations: for `t > 0`, exactly
`p ^ #{k | t ≤ r_k} - 1` of the conjugates `α' ≠ α` satisfy `v_L((α' - α) / α) ≥ t`.

## Main definitions

* `TauCeti.rams`: the list `[r_1, …, r_w]` of rams.
* `TauCeti.wildSegments`: the number of distinct rams.

## Main results

* `TauCeti.cast_getElem_rams_eq_neg_unitSlope`: each ram is the negated unit slope of the
  polygon at every abscissa of its interval.
* `TauCeti.pos_of_mem_rams` and `TauCeti.sortedLE_rams`: `0 < r_1 ≤ ⋯ ≤ r_w`.
* `TauCeti.newtonSlopes_ramificationPolynomial_eq_sum_rams` and
  `TauCeti.conjugateBreaks_eq_sum_rams`: the slope dictionary, for Newton slopes and for
  root-difference breaks.
* `TauCeti.card_filter_newtonSlopes_ramificationPolynomial_le_neg`: the number of Newton slopes
  at most `-t` is `p ^ #{k | t ≤ r_k} - 1`.
* `TauCeti.wildSegments_eq_card_filter_toFinset_newtonSlopes`: `wildSegments` counts the
  distinct negative Newton slopes.
* `TauCeti.rams_eq`: the rams do not depend on the Eisenstein generator.

## References

* C. Greve and S. Pauli, *Ramification polygons, splitting fields, and Galois groups of Eisenstein
  polynomials*, Int. J. Number Theory 8 (2012), 1401–1424, §4.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField Polynomial
open scoped IntermediateField

namespace TauCeti

section Definition

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]

/-- Every height of a Newton polygon for the normalized valuation of `L` is rational. -/
private theorem exists_rat_untop₀_newtonPolygon_normalizedRealAddVal (f : L[X]) (i : ℕ) :
    ∃ q : ℚ, (f.newtonPolygon (valuation L).normalizedRealAddVal i).untop₀ = q :=
  exists_rat_untop₀_newtonPolygon (fun _ hx ↦
    let ⟨m, hm⟩ := (valuation L).exists_int_normalizedRealAddVal
      ((valuation L).normalizedRealAddVal_eq_top_iff.not.mp hx)
    ⟨m, by rw [hm, Rat.cast_intCast]⟩) i

/-- **Rams.** For `p = ringChar 𝓀[K]` and `w = padicValNat p φ.natDegree`, the list of length `w`
whose entry of index `k` is the negated slope
`(N (p ^ (w - (k + 1))) - N (p ^ (w - k))) / (p ^ (w - k) - p ^ (w - (k + 1)))` of the chord over
`[p ^ (w - (k + 1)), p ^ (w - k)]` of the ramification polygon
`N = (ramificationPolynomial φ α).newtonPolygon (valuation L).normalizedRealAddVal`, an infinite
height being read as `0`. The intervals are read from `p ^ w` down to `1`. -/
def rams (φ : K[X]) (α : L) : List ℚ :=
  (List.range (padicValNat (ringChar 𝓀[K]) φ.natDegree)).reverse.map fun j ↦
    let N (i : ℕ) : ℚ := Classical.choose
      (exists_rat_untop₀_newtonPolygon_normalizedRealAddVal (ramificationPolynomial φ α) i)
    (N (ringChar 𝓀[K] ^ j) - N (ringChar 𝓀[K] ^ (j + 1))) /
      ((ringChar 𝓀[K] : ℚ) ^ (j + 1) - (ringChar 𝓀[K] : ℚ) ^ j)

/-- There are `padicValNat p φ.natDegree` rams. -/
@[simp]
theorem length_rams (φ : K[X]) (α : L) :
    (rams φ α).length = padicValNat (ringChar 𝓀[K]) φ.natDegree := by
  simp [rams]

/-- The ram of index `k` is the negated slope of the chord of the ramification polygon over
`[p ^ (w - (k + 1)), p ^ (w - k)]`, where an infinite height is read as `0`. -/
theorem cast_getElem_rams (φ : K[X]) (α : L) {k : ℕ} (hk : k < (rams φ α).length) :
    (((rams φ α)[k] : ℚ) : ℝ) =
      (((ramificationPolynomial φ α).newtonPolygon (valuation L).normalizedRealAddVal
            (ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1)))).untop₀ -
          ((ramificationPolynomial φ α).newtonPolygon (valuation L).normalizedRealAddVal
            (ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - k))).untop₀) /
        ((ringChar 𝓀[K] : ℝ) ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - k) -
          (ringChar 𝓀[K] : ℝ) ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1))) := by
  have hk' : k < padicValNat (ringChar 𝓀[K]) φ.natDegree := by simpa using hk
  have hsucc : padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1) + 1 =
      padicValNat (ringChar 𝓀[K]) φ.natDegree - k := by omega
  simp only [rams, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
    Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Nat.sub_sub, Nat.add_comm 1 k]
  conv_rhs => rw [← hsucc]
  rw [← Classical.choose_spec (exists_rat_untop₀_newtonPolygon_normalizedRealAddVal _ _),
    ← Classical.choose_spec (exists_rat_untop₀_newtonPolygon_normalizedRealAddVal _ _)]

/-- The number of distinct rams, that is, of faces of negative slope of the ramification
polygon (see `wildSegments_eq_card_filter_toFinset_newtonSlopes`). -/
def wildSegments (φ : K[X]) (α : L) : ℕ :=
  (rams φ α).dedup.length

/-- `wildSegments` unfolds to the number of distinct rams. -/
theorem wildSegments_def (φ : K[X]) (α : L) : wildSegments φ α = (rams φ α).dedup.length := (rfl)

/-- There are at most `padicValNat p φ.natDegree` wild segments. -/
theorem wildSegments_le (φ : K[X]) (α : L) :
    wildSegments φ α ≤ padicValNat (ringChar 𝓀[K]) φ.natDegree :=
  length_rams φ α ▸ (List.dedup_sublist _).length_le

end Definition

section Eisenstein

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Algebra.IsSeparable K L]
  {φ : 𝒪[K][X]} {α : L}

/-- The finite unit edges of the ramification polygon of a separable Eisenstein generator are the
abscissae `1, …, φ.natDegree - 1`. -/
private theorem finiteEdges_newtonPolygon_ramificationPolynomial (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤) :
    finiteEdges ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
      (valuation L).normalizedRealAddVal) = Set.Ico 1 φ.natDegree := by
  obtain ⟨-, -, -, hα0, -, -⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  rw [finiteEdges_newtonPolygon _ _ fun _ hx ↦ (valuation L).normalizedRealAddVal.top_iff.mp hx,
    natTrailingDegree_ramificationPolynomial hroot
      (separable_ramificationPolynomial_of_eisenstein hφ hroot
        (Algebra.IsSeparable.isSeparable K α)),
    natDegree_ramificationPolynomial _ hα0,
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K)]

omit [Algebra.IsSeparable K L] in
/-- `p ^ padicValNat p φ.natDegree ≤ φ.natDegree` for an Eisenstein generator. -/
private theorem pow_padicValNat_le_natDegree (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤) :
    ringChar 𝓀[K] ^ padicValNat (ringChar 𝓀[K]) φ.natDegree ≤ φ.natDegree := by
  obtain ⟨-, -, -, -, -, he⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  have hfac : φ.natDegree.factorization (ringChar 𝓀[K]) =
      padicValNat (ringChar 𝓀[K]) φ.natDegree :=
    (Nat.factorization_def _ (CharP.char_is_prime 𝓀[K] _)).trans Nat.padicValNat_def.symm
  exact hfac ▸ Nat.ordProj_le _ (he ▸ (ramificationIndex_pos (K := K) (L := L)).ne')

/-- On `[p ^ j, p ^ (j + 1)]` with `j < w`, the chord slope of the ramification polygon is its
unit slope at any `i ∈ [p ^ j, p ^ (j + 1))`. -/
private theorem chord_eq_unitSlope (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {j : ℕ} (hj : j < padicValNat (ringChar 𝓀[K]) φ.natDegree) {i : ℕ}
    (hi : i ∈ Set.Ico (ringChar 𝓀[K] ^ j) (ringChar 𝓀[K] ^ (j + 1))) :
    (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal (ringChar 𝓀[K] ^ j)).untop₀ -
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal (ringChar 𝓀[K] ^ (j + 1))).untop₀) /
      ((ringChar 𝓀[K] : ℝ) ^ (j + 1) - (ringChar 𝓀[K] : ℝ) ^ j) =
      -unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) i := by
  have hwn := pow_padicValNat_le_natDegree hφ hroot hgen
  set p := ringChar 𝓀[K]
  set N := (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
    (valuation L).normalizedRealAddVal
  have hp : p.Prime := CharP.char_is_prime 𝓀[K] p
  have hlt : p ^ j < p ^ (j + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_add_one j)
  have hjw : p ^ (j + 1) ≤ p ^ padicValNat p φ.natDegree := Nat.pow_le_pow_right hp.pos hj
  have hconst : ∀ m ∈ Finset.Ico (p ^ j) (p ^ (j + 1)),
      (N (m + 1)).untop₀ - (N m).untop₀ = unitSlope N i := fun m hm ↦
    (unitSlope_def N m).symm.trans
      (unitSlope_newtonPolygon_ramificationPolynomial_eq_on_Ico_pow hφ hroot hgen j
        (Finset.coe_Ico (p ^ j) (p ^ (j + 1)) ▸ hm) hi
        (by have := (Finset.mem_Ico.mp hm).2; omega) (by have := hi.2; omega))
  have hsum : (N (p ^ (j + 1))).untop₀ - (N (p ^ j)).untop₀ =
      ((p ^ (j + 1) - p ^ j : ℕ) : ℝ) * unitSlope N i := by
    rw [← Finset.sum_Ico_sub (fun m : ℕ ↦ (N m).untop₀) hlt.le, Finset.sum_congr rfl hconst,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hne : (p : ℝ) ^ (j + 1) - (p : ℝ) ^ j ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  rw [Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_pow] at hsum
  rw [div_eq_iff hne]
  linarith

/-- Each ram is the negated unit slope of the ramification polygon at every abscissa of its
interval `[p ^ (w - (k + 1)), p ^ (w - k))`. -/
theorem cast_getElem_rams_eq_neg_unitSlope (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {k : ℕ} (hk : k < (rams (φ.map (algebraMap 𝒪[K] K)) α).length) {i : ℕ}
    (hi : i ∈ Set.Ico (ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1)))
      (ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - k))) :
    (((rams (φ.map (algebraMap 𝒪[K] K)) α)[k] : ℚ) : ℝ) =
      -unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) i := by
  have hdeg : (φ.map (algebraMap 𝒪[K] K)).natDegree = φ.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K) φ
  have hk' : k < padicValNat (ringChar 𝓀[K]) φ.natDegree := by simpa [hdeg] using hk
  have hsucc : padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1) + 1 =
      padicValNat (ringChar 𝓀[K]) φ.natDegree - k := by omega
  rw [cast_getElem_rams, hdeg, ← hsucc]
  exact chord_eq_unitSlope hφ hroot hgen (by omega) (hsucc ▸ hi)

/-- On `[1, p ^ w)` the ramification polygon has negative unit slopes. -/
private theorem unitSlope_neg (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i < ringChar 𝓀[K] ^ padicValNat (ringChar 𝓀[K]) φ.natDegree) :
    unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
      (valuation L).normalizedRealAddVal) i < 0 :=
  (isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen).unitSlope_lt
    ((ramificationPolynomial _ α).isConvexSeq_newtonPolygon _)
    (finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen ▸
      ⟨hi1, hi.trans_le (pow_padicValNat_le_natDegree hφ hroot hgen)⟩) hi

/-- **Rams are positive.** -/
theorem pos_of_mem_rams (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {r : ℚ} (hr : r ∈ rams (φ.map (algebraMap 𝒪[K] K)) α) : 0 < r := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hk' : k < padicValNat (ringChar 𝓀[K]) φ.natDegree := by
    simpa [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K)] using hk
  have hlt := Nat.pow_lt_pow_right hp.one_lt
    (show padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1) <
      padicValNat (ringChar 𝓀[K]) φ.natDegree - k by omega)
  have hpos := unitSlope_neg hφ hroot hgen (Nat.one_le_pow _ _ hp.pos)
    (hlt.trans_le (Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _)))
  have := cast_getElem_rams_eq_neg_unitSlope hφ hroot hgen hk ⟨le_rfl, hlt⟩
  exact_mod_cast (show (0 : ℝ) < ((rams (φ.map (algebraMap 𝒪[K] K)) α)[k] : ℚ) by linarith)

/-- **Rams are nondecreasing.** -/
theorem sortedLE_rams (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤) :
    (rams (φ.map (algebraMap 𝒪[K] K)) α).SortedLE := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hlen : (rams (φ.map (algebraMap 𝒪[K] K)) α).length =
      padicValNat (ringChar 𝓀[K]) φ.natDegree := by
    simp [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K)]
  have hedge {k : ℕ} (hk : k < padicValNat (ringChar 𝓀[K]) φ.natDegree) :
      ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1)) ∈
        finiteEdges ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal) := by
    rw [finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen]
    exact ⟨Nat.one_le_pow _ _ hp.pos,
      (Nat.pow_lt_pow_right hp.one_lt (by omega)).trans_le
        (pow_padicValNat_le_natDegree hφ hroot hgen)⟩
  have hpow {k : ℕ} (hk : k < padicValNat (ringChar 𝓀[K]) φ.natDegree) :
      ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1)) <
        ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - k) :=
    Nat.pow_lt_pow_right hp.one_lt (by omega)
  rw [List.sortedLE_iff_monotone_get]
  intro a b hab
  have ha : (a : ℕ) < padicValNat (ringChar 𝓀[K]) φ.natDegree := hlen ▸ a.isLt
  have hb : (b : ℕ) < padicValNat (ringChar 𝓀[K]) φ.natDegree := hlen ▸ b.isLt
  have hmono := ((ramificationPolynomial _ α).isConvexSeq_newtonPolygon _).monotoneOn
    (hedge hb) (hedge ha) (Nat.pow_le_pow_right hp.pos (by have : (a : ℕ) ≤ b := hab; omega))
  have hra := cast_getElem_rams_eq_neg_unitSlope hφ hroot hgen a.isLt ⟨le_rfl, hpow ha⟩
  have hrb := cast_getElem_rams_eq_neg_unitSlope hφ hroot hgen b.isLt ⟨le_rfl, hpow hb⟩
  simp only [List.get_eq_getElem]
  exact_mod_cast (show (((rams _ α)[(a : ℕ)] : ℚ) : ℝ) ≤ (rams _ α)[(b : ℕ)] by linarith)

/-- On `[1, p ^ m)` with `m ≤ w`, the unit slopes of the ramification polygon are constant on
each interval `[p ^ j, p ^ (j + 1))`. -/
private theorem sum_Ico_one_pow_singleton_unitSlope (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {m : ℕ} (hm : m ≤ padicValNat (ringChar 𝓀[K]) φ.natDegree) :
    ∑ i ∈ Finset.Ico 1 (ringChar 𝓀[K] ^ m),
        ({unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal) i} : Multiset ℝ) =
      ∑ j ∈ Finset.range m, Multiset.replicate (ringChar 𝓀[K] ^ (j + 1) - ringChar 𝓀[K] ^ j)
        (unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ j)) := by
  have hwn := pow_padicValNat_le_natDegree hφ hroot hgen
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_add_one m)
    have hmw : ringChar 𝓀[K] ^ (m + 1) ≤ ringChar 𝓀[K] ^ padicValNat (ringChar 𝓀[K]) φ.natDegree :=
      Nat.pow_le_pow_right hp.pos hm
    rw [Finset.sum_range_succ, ← ih (by omega), ← Finset.sum_Ico_consecutive _
      (Nat.one_le_pow _ _ hp.pos) hlt.le]
    congr 1
    have hconst : ∀ i ∈ Finset.Ico (ringChar 𝓀[K] ^ m) (ringChar 𝓀[K] ^ (m + 1)),
        ({unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal) i} : Multiset ℝ) =
        {unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ m)} := fun i hi ↦ congrArg _
      (unitSlope_newtonPolygon_ramificationPolynomial_eq_on_Ico_pow hφ hroot hgen m
        (Finset.coe_Ico (ringChar 𝓀[K] ^ m) (ringChar 𝓀[K] ^ (m + 1)) ▸ hi) ⟨le_rfl, hlt⟩
        (by have := (Finset.mem_Ico.mp hi).2; omega) (by omega))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, Multiset.nsmul_singleton]

/-- The slope dictionary indexed by the exponent `j` of the interval `[p ^ j, p ^ (j + 1)]`. -/
private theorem newtonSlopes_eq_sum_range (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤) :
    (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
        (valuation L).normalizedRealAddVal =
      ∑ j ∈ Finset.range (padicValNat (ringChar 𝓀[K]) φ.natDegree),
          Multiset.replicate (ringChar 𝓀[K] ^ (j + 1) - ringChar 𝓀[K] ^ j)
            (unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
              (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ j)) +
        Multiset.replicate
          (φ.natDegree - ringChar 𝓀[K] ^ padicValNat (ringChar 𝓀[K]) φ.natDegree) 0 := by
  have hwn := pow_padicValNat_le_natDegree hφ hroot hgen
  have hfe := finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen
  have hface := isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hfin : (finite_finiteEdges_newtonPolygon
        (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α)
        (valuation L).normalizedRealAddVal).toFinset = Finset.Ico 1 φ.natDegree := by
    ext i
    rw [Set.Finite.mem_toFinset, hfe, Finset.mem_Ico, Set.mem_Ico]
  have hval (s : Finset ℕ) (g : ℕ → ℝ) : s.val.map g = ∑ i ∈ s, {g i} := by
    rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (s.val.map g), Multiset.map_map,
      Function.comp_def]
  rw [newtonSlopes_def, hfin, hval, ← Finset.sum_Ico_consecutive _ (Nat.one_le_pow _ _ hp.pos) hwn,
    sum_Ico_one_pow_singleton_unitSlope hφ hroot hgen le_rfl,
    Finset.sum_congr rfl fun i hi ↦ congrArg _
      (hface.unitSlope_eq (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2),
    Finset.sum_const, Nat.card_Ico, Multiset.nsmul_singleton]

/-- **The slope dictionary.** The finite Newton slopes of the ramification polynomial are the
negated rams `-r_k`, the ram of index `k` with multiplicity `p ^ (w - k) - p ^ (w - (k + 1))`, the
width of its interval, together with `0` with multiplicity `φ.natDegree - p ^ w`. -/
theorem newtonSlopes_ramificationPolynomial_eq_sum_rams (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤) :
    (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
        (valuation L).normalizedRealAddVal =
      ∑ k : Fin (rams (φ.map (algebraMap 𝒪[K] K)) α).length,
          Multiset.replicate
            (ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - k) -
              ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1)))
            (-(((rams (φ.map (algebraMap 𝒪[K] K)) α)[k] : ℚ) : ℝ)) +
        Multiset.replicate
          (φ.natDegree - ringChar 𝓀[K] ^ padicValNat (ringChar 𝓀[K]) φ.natDegree) 0 := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hlen : (rams (φ.map (algebraMap 𝒪[K] K)) α).length =
      padicValNat (ringChar 𝓀[K]) φ.natDegree := by
    simp [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K)]
  set G : ℕ → Multiset ℝ := fun j ↦ Multiset.replicate (ringChar 𝓀[K] ^ (j + 1) - ringChar 𝓀[K] ^ j)
    (unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
      (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ j))
  rw [newtonSlopes_eq_sum_range hφ hroot hgen]
  congr 1
  rw [Finset.sum_congr rfl fun (k : Fin _) _ ↦ (?_ : _ = G (padicValNat (ringChar 𝓀[K])
      φ.natDegree - 1 - k)), Fin.sum_univ_eq_sum_range (fun k ↦ G (padicValNat (ringChar 𝓀[K])
      φ.natDegree - 1 - k)), hlen, Finset.sum_range_reflect G]
  have hk : (k : ℕ) < padicValNat (ringChar 𝓀[K]) φ.natDegree := hlen ▸ k.isLt
  have hsucc : padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1) + 1 =
      padicValNat (ringChar 𝓀[K]) φ.natDegree - k := by omega
  have hsub : padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1) =
      padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - k := by omega
  simp only [G, ← hsub, hsucc, Fin.getElem_fin]
  rw [cast_getElem_rams_eq_neg_unitSlope hφ hroot hgen k.isLt
    ⟨le_rfl, Nat.pow_lt_pow_right hp.one_lt (by omega)⟩, neg_neg]

/-- The number of rams that are at least `t`, counted over the abscissa exponents `j` of the
intervals `[p ^ j, p ^ (j + 1)]`. -/
private theorem countP_rams_eq_card_filter (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    (t : ℚ) :
    (rams (φ.map (algebraMap 𝒪[K] K)) α).countP (fun r ↦ t ≤ r) =
      ((Finset.range (padicValNat (ringChar 𝓀[K]) φ.natDegree)).filter fun j ↦
        (t : ℝ) ≤ -unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ j)).card := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hlen : (rams (φ.map (algebraMap 𝒪[K] K)) α).length =
      padicValNat (ringChar 𝓀[K]) φ.natDegree := by
    simp [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K)]
  conv_lhs => rw [← List.ofFn_getElem (xs := rams (φ.map (algebraMap 𝒪[K] K)) α)]
  rw [List.countP_ofFn]
  -- The ram of index `k` lives on the interval with exponent `j = w - 1 - k`.
  refine Finset.card_bij' (fun k _ ↦ padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - k)
    (fun j hj ↦ ⟨padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - j, by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : (k : ℕ) < padicValNat (ringChar 𝓀[K]) φ.natDegree := hlen ▸ k.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [show padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - k =
        padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1) by omega,
      ← cast_getElem_rams_eq_neg_unitSlope hφ hroot hgen k.isLt
        ⟨le_rfl, Nat.pow_lt_pow_right hp.one_lt (by omega)⟩]
    exact_mod_cast hk
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hjw : j < padicValNat (ringChar 𝓀[K]) φ.natDegree := Finset.mem_range.mp hj'.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    have h := hj'.2
    rw [← cast_getElem_rams_eq_neg_unitSlope hφ hroot hgen
      (k := padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - j) (by omega)
      ⟨by rw [show padicValNat (ringChar 𝓀[K]) φ.natDegree -
          (padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - j + 1) = j by omega],
        Nat.pow_lt_pow_right hp.one_lt (by omega)⟩] at h
    exact_mod_cast h
  · intro k _
    have hk' : (k : ℕ) < padicValNat (ringChar 𝓀[K]) φ.natDegree := hlen ▸ k.isLt
    ext
    simp only
    omega
  · intro j hj
    have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    simp only
    omega

/-- By convexity, the intervals `[p ^ j, p ^ (j + 1)]` carrying a ram at least `t` are those with
`j` less than their number. -/
private theorem le_neg_unitSlope_pow_iff_lt_card (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    (t : ℝ) {j : ℕ} (hj : j < padicValNat (ringChar 𝓀[K]) φ.natDegree) :
    t ≤ -unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ j) ↔
      j < ((Finset.range (padicValNat (ringChar 𝓀[K]) φ.natDegree)).filter fun j ↦
        t ≤ -unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ j)).card := by
  have hwn := pow_padicValNat_le_natDegree hφ hroot hgen
  have hfe := finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hedge {i : ℕ} (hi : i < padicValNat (ringChar 𝓀[K]) φ.natDegree) :
      ringChar 𝓀[K] ^ i ∈ finiteEdges
        ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal) :=
    hfe ▸ ⟨Nat.one_le_pow _ _ hp.pos, (Nat.pow_lt_pow_right hp.one_lt hi).trans_le hwn⟩
  have hdown {i k : ℕ} (hik : i ≤ k) (hk : k < padicValNat (ringChar 𝓀[K]) φ.natDegree)
      (htk : t ≤ -unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ k)) :
      t ≤ -unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ i) :=
    htk.trans (neg_le_neg (((ramificationPolynomial _ α).isConvexSeq_newtonPolygon _).monotoneOn
      (hedge (hik.trans_lt hk)) (hedge hk) (Nat.pow_le_pow_right hp.pos hik)))
  refine ⟨fun htj ↦ (Finset.card_range (j + 1)).symm.trans_le (Finset.card_le_card fun i hi ↦ ?_),
    fun hjS ↦ by_contra fun htj ↦ (Finset.card_le_card fun i hi ↦ ?_).trans_eq
      (Finset.card_range j) |>.not_gt hjS⟩
  · have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdown hij hj htj⟩
  · obtain ⟨hiw, hti⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun hji ↦
      htj (hdown hji (Finset.mem_range.mp hiw) hti))

/-- **Counting root differences by rams.** For `t > 0`, the number of finite Newton slopes of
the ramification polynomial that are at most `-t` is `p ^ #{k | t ≤ r_k} - 1`. Through
`newtonSlopes_ramificationPolynomial_eq_map_conjugateBreaks`, this counts the conjugates
`α' ≠ α` with `v_L((α' - α) / α) ≥ t`. -/
theorem card_filter_newtonSlopes_ramificationPolynomial_le_neg (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {t : ℚ} (ht : 0 < t) :
    (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
        (valuation L).normalizedRealAddVal).filter (· ≤ -(t : ℝ))).card =
      ringChar 𝓀[K] ^ (rams (φ.map (algebraMap 𝒪[K] K)) α).countP (fun r ↦ t ≤ r) - 1 := by
  have hwn := pow_padicValNat_le_natDegree hφ hroot hgen
  have hfe := finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen
  have hface := isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hS {j : ℕ} (hj : j < padicValNat (ringChar 𝓀[K]) φ.natDegree) :=
    le_neg_unitSlope_pow_iff_lt_card hφ hroot hgen (t : ℝ) hj
  rw [card_filter_newtonSlopes, countP_rams_eq_card_filter hφ hroot hgen, ← Set.ncard_Ico_nat]
  set N := (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
    (valuation L).normalizedRealAddVal
  set S := (Finset.range (padicValNat (ringChar 𝓀[K]) φ.natDegree)).filter fun j ↦
    (t : ℝ) ≤ -unitSlope N (ringChar 𝓀[K] ^ j)
  have hSw : S.card ≤ padicValNat (ringChar 𝓀[K]) φ.natDegree :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  -- Each abscissa `i` lies in the interval `[p ^ log_p i, p ^ (log_p i + 1))`.
  have hconst {i : ℕ} (hi0 : i ≠ 0) (hin : i < φ.natDegree) :
      unitSlope N i = unitSlope N (ringChar 𝓀[K] ^ Nat.log (ringChar 𝓀[K]) i) :=
    unitSlope_newtonPolygon_ramificationPolynomial_eq_on_Ico_pow hφ hroot hgen _
      ⟨Nat.pow_log_le_self _ hi0, Nat.lt_pow_succ_log_self hp.one_lt i⟩
      ⟨le_rfl, Nat.pow_lt_pow_right hp.one_lt (Nat.lt_add_one _)⟩ hin
      ((Nat.pow_log_le_self _ hi0).trans_lt hin)
  congr 1
  ext i
  rw [Set.mem_ofPred_eq, hfe, Set.mem_Ico, Set.mem_Ico]
  refine ⟨fun ⟨⟨hi1, hin⟩, hle⟩ ↦ ⟨hi1, ?_⟩, fun ⟨hi1, hiS⟩ ↦ ?_⟩
  · have hiw : i < ringChar 𝓀[K] ^ padicValNat (ringChar 𝓀[K]) φ.natDegree :=
      lt_of_not_ge fun hge ↦ by
        have : unitSlope N i = 0 := hface.unitSlope_eq hge hin
        linarith [hle]
    have := hconst (by omega) hin
    exact (Nat.lt_pow_succ_log_self hp.one_lt i).trans_le (Nat.pow_le_pow_right hp.pos
      ((hS (Nat.log_lt_of_lt_pow (by omega) hiw)).mp (by linarith [hle])))
  · have hin : i < φ.natDegree := (hiS.trans_le (Nat.pow_le_pow_right hp.pos hSw)).trans_le hwn
    have hlog := Nat.log_lt_of_lt_pow (by omega) hiS
    have := (hS (hlog.trans_le hSw)).mpr hlog
    have := hconst (by omega) hin
    exact ⟨⟨hi1, hin⟩, by linarith⟩

/-- **Wild segments are negative-slope faces.** The number of distinct rams is the number of
distinct negative finite Newton slopes of the ramification polynomial. -/
theorem wildSegments_eq_card_filter_toFinset_newtonSlopes (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤) :
    wildSegments (φ.map (algebraMap 𝒪[K] K)) α =
      (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
        (valuation L).normalizedRealAddVal).toFinset.filter (· < 0)).card := by
  classical
  have hwn := pow_padicValNat_le_natDegree hφ hroot hgen
  have hfe := finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen
  have hface := isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hlen : (rams (φ.map (algebraMap 𝒪[K] K)) α).length =
      padicValNat (ringChar 𝓀[K]) φ.natDegree := by
    simp [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K)]
  have himage : (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
        (valuation L).normalizedRealAddVal).toFinset.filter (· < 0)) =
      (rams (φ.map (algebraMap 𝒪[K] K)) α).toFinset.image fun r : ℚ ↦ -(r : ℝ) := by
    ext s
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_newtonSlopes, Finset.mem_image,
      List.mem_toFinset, hfe, Set.mem_Ico]
    constructor
    · rintro ⟨⟨i, ⟨hi1, hin⟩, rfl⟩, hneg⟩
      have hiw : i < ringChar 𝓀[K] ^ padicValNat (ringChar 𝓀[K]) φ.natDegree :=
        lt_of_not_ge fun hge ↦ (hface.unitSlope_eq hge hin ▸ hneg).false
      have hi0 : i ≠ 0 := by omega
      have hlog := Nat.log_lt_of_lt_pow hi0 hiw
      have hsub : padicValNat (ringChar 𝓀[K]) φ.natDegree -
          (padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - Nat.log (ringChar 𝓀[K]) i + 1) =
            Nat.log (ringChar 𝓀[K]) i := by omega
      refine ⟨(rams (φ.map (algebraMap 𝒪[K] K)) α)[padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 -
        Nat.log (ringChar 𝓀[K]) i]'(by omega), List.getElem_mem _, ?_⟩
      have hsub' : padicValNat (ringChar 𝓀[K]) φ.natDegree -
          (padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - Nat.log (ringChar 𝓀[K]) i) =
            Nat.log (ringChar 𝓀[K]) i + 1 := by omega
      rw [cast_getElem_rams_eq_neg_unitSlope hφ hroot hgen (by omega) (i := i)
        ⟨by rw [hsub]; exact Nat.pow_log_le_self _ hi0,
          by rw [hsub']; exact Nat.lt_pow_succ_log_self hp.one_lt i⟩, neg_neg]
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      have : k < padicValNat (ringChar 𝓀[K]) φ.natDegree := hlen ▸ hk
      have hlt := Nat.pow_lt_pow_right hp.one_lt
        (show padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1) <
          padicValNat (ringChar 𝓀[K]) φ.natDegree - k by omega)
      refine ⟨⟨ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1)),
        ⟨Nat.one_le_pow _ _ hp.pos,
          (hlt.trans_le (Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _))).trans_le hwn⟩,
        by rw [cast_getElem_rams_eq_neg_unitSlope hφ hroot hgen hk ⟨le_rfl, hlt⟩, neg_neg]⟩, ?_⟩
      have := pos_of_mem_rams hφ hroot hgen hr
      have : (0 : ℝ) < (((rams (φ.map (algebraMap 𝒪[K] K)) α)[k] : ℚ) : ℝ) := by exact_mod_cast this
      linarith
  rw [himage, Finset.card_image_of_injective _ fun _ _ h ↦ Rat.cast_injective (neg_injective h),
    List.card_toFinset, wildSegments_def]

/-- **Generator invariance of the rams.** Any two Eisenstein generators `(φ, α)` and `(φ', α')` of
a separable extension `L/K` have the same rams. -/
theorem rams_eq {φ' : 𝒪[K][X]} {α' : L} (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    (hφ' : φ'.IsEisensteinAt 𝓂[K])
    (hroot' : ((φ'.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α') (hgen' : K⟮α'⟯ = ⊤) :
    rams (φ.map (algebraMap 𝒪[K] K)) α = rams (φ'.map (algebraMap 𝒪[K] K)) α' := by
  obtain ⟨-, -, -, -, -, he⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ hroot hgen
  obtain ⟨-, -, -, -, -, he'⟩ :=
    irreducible_and_normalizedRealAddVal_valuation_of_eisenstein_adjoin_eq_top hφ' hroot' hgen'
  have hdeg : (φ.map (algebraMap 𝒪[K] K)).natDegree = (φ'.map (algebraMap 𝒪[K] K)).natDegree := by
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K),
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K)]
    exact he.symm.trans he'
  refine List.ext_getElem (by simp only [length_rams, hdeg]) fun k hk hk' ↦ Rat.cast_injective
    (α := ℝ) ?_
  rw [cast_getElem_rams, cast_getElem_rams, hdeg,
    newtonPolygon_ramificationPolynomial_eq hφ hroot hgen hφ' hroot' hgen']

end Eisenstein

section Tower

variable {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Algebra.IsSeparable K L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M] [ValuativeExtension L M]

/-- **The slope dictionary for root differences.** When `φ` splits over `M`, the breaks
`v_M(σ α - α) / e(M/L) - 1` of the `K`-embeddings `σ ≠ id` of `L = K(α)` into `M` are the rams, the
ram of index `k` with multiplicity `p ^ (w - k) - p ^ (w - (k + 1))`, together with `0` with
multiplicity `φ.natDegree - p ^ w`. -/
theorem conjugateBreaks_eq_sum_rams {φ : 𝒪[K][X]} (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    (hsplit : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K M)).Splits) :
    letI : Module.Finite K L := finite_of_valuativeExtension K L
    conjugateBreaks K L M α =
      ∑ k : Fin (rams (φ.map (algebraMap 𝒪[K] K)) α).length,
          Multiset.replicate
            (ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - k) -
              ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1)))
            (rams (φ.map (algebraMap 𝒪[K] K)) α)[k] +
        Multiset.replicate
          (φ.natDegree - ringChar 𝓀[K] ^ padicValNat (ringChar 𝓀[K]) φ.natDegree) 0 := by
  refine Multiset.map_injective (f := fun q : ℚ ↦ -(q : ℝ))
    (neg_injective.comp Rat.cast_injective) ?_
  rw [← newtonSlopes_ramificationPolynomial_eq_map_conjugateBreaks hφ hroot hgen hsplit,
    newtonSlopes_ramificationPolynomial_eq_sum_rams hφ hroot hgen, Multiset.map_add,
    ← Multiset.coe_mapAddMonoidHom, map_sum]
  simp [Multiset.map_replicate]

end Tower

end TauCeti
