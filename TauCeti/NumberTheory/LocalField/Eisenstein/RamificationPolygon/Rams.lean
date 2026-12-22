/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Eisenstein.RamificationPolygon.Basic
import TauCeti.NumberTheory.NewtonPolygon.LocalField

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
* `TauCeti.card_filter_newtonSlopes_ramificationPolynomial_le_neg` and
  `TauCeti.card_filter_conjugateBreaks_ge`: the number of Newton slopes at most `-t`, and of
  root-difference breaks at least `t`, is `p ^ #{k | t ≤ r_k} - 1`.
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

/-- The rams of `φ : 𝒪[K][X]`, read over `K`, are `padicValNat p φ.natDegree` many. -/
theorem length_rams_map (φ : 𝒪[K][X]) (α : L) :
    (rams (φ.map (algebraMap 𝒪[K] K)) α).length = padicValNat (ringChar 𝓀[K]) φ.natDegree := by
  rw [length_rams, natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K)]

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

/-- Let `p = ringChar 𝓀[K]` and `w = padicValNat p φ.natDegree`. For `i < w`, the abscissa
`p ^ i` is a finite unit edge of the ramification polygon. -/
theorem pow_mem_finiteEdges_newtonPolygon_ramificationPolynomial (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {i : ℕ} (hi : i < padicValNat (ringChar 𝓀[K]) φ.natDegree) :
    ringChar 𝓀[K] ^ i ∈ finiteEdges
      ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) :=
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen ▸
    ⟨Nat.one_le_pow _ _ hp.pos, (Nat.pow_lt_pow_right hp.one_lt hi).trans_le
      (isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen).left_le_right⟩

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
  have hwn := (isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen).left_le_right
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
  have hk' : k < padicValNat (ringChar 𝓀[K]) φ.natDegree := length_rams_map φ α ▸ hk
  have hsucc : padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1) + 1 =
      padicValNat (ringChar 𝓀[K]) φ.natDegree - k := by omega
  rw [cast_getElem_rams,
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective 𝒪[K] K), ← hsucc]
  exact chord_eq_unitSlope hφ hroot hgen (by omega) (hsucc ▸ hi)

/-- The ram of index `k` is the negated unit slope of the ramification polygon at the left end
`p ^ (w - 1 - k)` of its interval. -/
private theorem cast_getElem_rams_eq_neg_unitSlope_pow (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {k : ℕ} (hk : k < (rams (φ.map (algebraMap 𝒪[K] K)) α).length) :
    (((rams (φ.map (algebraMap 𝒪[K] K)) α)[k] : ℚ) : ℝ) =
      -unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal)
        (ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - k)) := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hk' : k < padicValNat (ringChar 𝓀[K]) φ.natDegree := length_rams_map φ α ▸ hk
  exact cast_getElem_rams_eq_neg_unitSlope hφ hroot hgen hk
    ⟨Nat.pow_le_pow_right hp.pos (by omega), Nat.pow_lt_pow_right hp.one_lt (by omega)⟩

/-- For `j < w` the ramification polygon has negative unit slope at `p ^ j`. -/
private theorem unitSlope_pow_neg (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {j : ℕ} (hj : j < padicValNat (ringChar 𝓀[K]) φ.natDegree) :
    unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
      (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ j) < 0 :=
  (isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen).unitSlope_lt
    ((ramificationPolynomial _ α).isConvexSeq_newtonPolygon _)
    (pow_mem_finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen hj)
    (Nat.pow_lt_pow_right (CharP.char_is_prime 𝓀[K] _).one_lt hj)

/-- **Rams are positive.** -/
theorem pos_of_mem_rams (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {r : ℚ} (hr : r ∈ rams (φ.map (algebraMap 𝒪[K] K)) α) : 0 < r := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have hk' : k < padicValNat (ringChar 𝓀[K]) φ.natDegree := length_rams_map φ α ▸ hk
  have hpos := unitSlope_pow_neg hφ hroot hgen
    (j := padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - k) (by omega)
  have := cast_getElem_rams_eq_neg_unitSlope_pow hφ hroot hgen hk
  exact_mod_cast (show (0 : ℝ) < ((rams (φ.map (algebraMap 𝒪[K] K)) α)[k] : ℚ) by linarith)

/-- **Rams are nondecreasing.** -/
theorem sortedLE_rams (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤) :
    (rams (φ.map (algebraMap 𝒪[K] K)) α).SortedLE := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  rw [List.sortedLE_iff_monotone_get]
  intro a b hab
  have ha : (a : ℕ) < padicValNat (ringChar 𝓀[K]) φ.natDegree := length_rams_map φ α ▸ a.isLt
  have hb : (b : ℕ) < padicValNat (ringChar 𝓀[K]) φ.natDegree := length_rams_map φ α ▸ b.isLt
  have hmono := ((ramificationPolynomial _ α).isConvexSeq_newtonPolygon _).monotoneOn
    (pow_mem_finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen
      (i := padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - b) (by omega))
    (pow_mem_finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen
      (i := padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - a) (by omega))
    (Nat.pow_le_pow_right hp.pos (by have : (a : ℕ) ≤ b := hab; omega))
  have hra := cast_getElem_rams_eq_neg_unitSlope_pow hφ hroot hgen a.isLt
  have hrb := cast_getElem_rams_eq_neg_unitSlope_pow hφ hroot hgen b.isLt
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
  have hwn := (isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen).left_le_right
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
  rw [newtonSlopes_def, hfin, hval,
    ← Finset.sum_Ico_consecutive _ (Nat.one_le_pow _ _ hp.pos) hface.left_le_right,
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
  set G : ℕ → Multiset ℝ := fun j ↦ Multiset.replicate (ringChar 𝓀[K] ^ (j + 1) - ringChar 𝓀[K] ^ j)
    (unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
      (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ j))
  rw [newtonSlopes_eq_sum_range hφ hroot hgen]
  congr 1
  rw [Finset.sum_congr rfl fun (k : Fin _) _ ↦ (?_ : _ = G (padicValNat (ringChar 𝓀[K])
      φ.natDegree - 1 - k)), Fin.sum_univ_eq_sum_range (fun k ↦ G (padicValNat (ringChar 𝓀[K])
      φ.natDegree - 1 - k)), length_rams_map, Finset.sum_range_reflect G]
  have hk : (k : ℕ) < padicValNat (ringChar 𝓀[K]) φ.natDegree := length_rams_map φ α ▸ k.isLt
  have hsucc : padicValNat (ringChar 𝓀[K]) φ.natDegree - (k + 1) + 1 =
      padicValNat (ringChar 𝓀[K]) φ.natDegree - k := by omega
  rw [Fin.getElem_fin, cast_getElem_rams_eq_neg_unitSlope_pow hφ hroot hgen k.isLt, neg_neg]
  simp only [G, Nat.sub_sub, Nat.add_comm 1 (k : ℕ), hsucc]

/-- The number of rams that are at least `t`, counted over the abscissa exponents `j` of the
intervals `[p ^ j, p ^ (j + 1)]`. -/
private theorem countP_rams_eq_card_filter (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    (t : ℝ) :
    (rams (φ.map (algebraMap 𝒪[K] K)) α).countP (fun r : ℚ ↦ t ≤ (r : ℝ)) =
      ((Finset.range (padicValNat (ringChar 𝓀[K]) φ.natDegree)).filter fun j ↦
        t ≤ -unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
          (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ j)).card := by
  have hlen := length_rams_map φ α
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
    rw [← cast_getElem_rams_eq_neg_unitSlope_pow hφ hroot hgen k.isLt]
    exact_mod_cast hk
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hjw : j < padicValNat (ringChar 𝓀[K]) φ.natDegree := Finset.mem_range.mp hj'.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    have h := cast_getElem_rams_eq_neg_unitSlope_pow hφ hroot hgen
      (k := padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - j) (by omega)
    rw [Nat.sub_sub_self (by omega : j ≤ padicValNat (ringChar 𝓀[K]) φ.natDegree - 1)] at h
    exact_mod_cast h ▸ hj'.2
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
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hdown {i k : ℕ} (hik : i ≤ k) (hk : k < padicValNat (ringChar 𝓀[K]) φ.natDegree)
      (htk : t ≤ -unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ k)) :
      t ≤ -unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ i) :=
    htk.trans (neg_le_neg (((ramificationPolynomial _ α).isConvexSeq_newtonPolygon _).monotoneOn
      (pow_mem_finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen (hik.trans_lt hk))
      (pow_mem_finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen hk)
      (Nat.pow_le_pow_right hp.pos hik)))
  refine ⟨fun htj ↦ (Finset.card_range (j + 1)).symm.trans_le (Finset.card_le_card fun i hi ↦ ?_),
    fun hjS ↦ by_contra fun htj ↦ (Finset.card_le_card fun i hi ↦ ?_).trans_eq
      (Finset.card_range j) |>.not_gt hjS⟩
  · have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdown hij hj htj⟩
  · obtain ⟨hiw, hti⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun hji ↦
      htj (hdown hji (Finset.mem_range.mp hiw) hti))

/-- Each abscissa `1 ≤ i < n` lies in the interval `[p ^ log_p i, p ^ (log_p i + 1))`, so the unit
slope of the ramification polygon at `i` is its unit slope at `p ^ log_p i`. -/
private theorem unitSlope_eq_unitSlope_pow_log (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {i : ℕ} (hi0 : i ≠ 0) (hin : i < φ.natDegree) :
    unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) i =
      unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
        (valuation L).normalizedRealAddVal) (ringChar 𝓀[K] ^ Nat.log (ringChar 𝓀[K]) i) :=
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  unitSlope_newtonPolygon_ramificationPolynomial_eq_on_Ico_pow hφ hroot hgen _
    ⟨Nat.pow_log_le_self _ hi0, Nat.lt_pow_succ_log_self hp.one_lt i⟩
    ⟨le_rfl, Nat.pow_lt_pow_right hp.one_lt (Nat.lt_add_one _)⟩ hin
    ((Nat.pow_log_le_self _ hi0).trans_lt hin)

omit [Algebra.IsSeparable K L] in
/-- A negative unit slope of the ramification polygon at `i < n` forces `i < p ^ w`, since the
polygon is horizontal on `[p ^ w, n]`. -/
private theorem lt_pow_of_unitSlope_neg (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {i : ℕ} (hin : i < φ.natDegree)
    (hneg : unitSlope ((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
      (valuation L).normalizedRealAddVal) i < 0) :
    i < ringChar 𝓀[K] ^ padicValNat (ringChar 𝓀[K]) φ.natDegree :=
  lt_of_not_ge fun hge ↦
    ((isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen).unitSlope_eq hge hin ▸
      hneg).false

/-- **Counting root differences by rams.** For real `t > 0`, the number of finite Newton slopes
of the ramification polynomial that are at most `-t` is `p ^ #{k | t ≤ r_k} - 1`. Through
`newtonSlopes_ramificationPolynomial_eq_map_conjugateBreaks`, this counts the conjugates
`α' ≠ α` with `v_L((α' - α) / α) ≥ t`. -/
theorem card_filter_newtonSlopes_ramificationPolynomial_le_neg (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    {t : ℝ} (ht : 0 < t) :
    (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
        (valuation L).normalizedRealAddVal).filter (· ≤ -t)).card =
      ringChar 𝓀[K] ^
        (rams (φ.map (algebraMap 𝒪[K] K)) α).countP (fun r : ℚ ↦ t ≤ (r : ℝ)) - 1 := by
  have hfe := finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen
  have hface := isFiniteFace_zero_newtonPolygon_ramificationPolynomial hφ hroot hgen
  have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] _
  have hS {j : ℕ} (hj : j < padicValNat (ringChar 𝓀[K]) φ.natDegree) :=
    le_neg_unitSlope_pow_iff_lt_card hφ hroot hgen t hj
  rw [card_filter_newtonSlopes, countP_rams_eq_card_filter hφ hroot hgen, ← Set.ncard_Ico_nat]
  set N := (ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonPolygon
    (valuation L).normalizedRealAddVal
  set S := (Finset.range (padicValNat (ringChar 𝓀[K]) φ.natDegree)).filter fun j ↦
    t ≤ -unitSlope N (ringChar 𝓀[K] ^ j)
  have hSw : S.card ≤ padicValNat (ringChar 𝓀[K]) φ.natDegree :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  congr 1
  ext i
  rw [Set.mem_ofPred_eq, hfe, Set.mem_Ico, Set.mem_Ico]
  refine ⟨fun ⟨⟨hi1, hin⟩, hle⟩ ↦ ⟨hi1, ?_⟩, fun ⟨hi1, hiS⟩ ↦ ?_⟩
  · have hiw := lt_pow_of_unitSlope_neg hφ hroot hgen hin (by linarith [hle])
    have := unitSlope_eq_unitSlope_pow_log hφ hroot hgen (by omega) hin
    exact (Nat.lt_pow_succ_log_self hp.one_lt i).trans_le (Nat.pow_le_pow_right hp.pos
      ((hS (Nat.log_lt_of_lt_pow (by omega) hiw)).mp (by linarith [hle])))
  · have hin : i < φ.natDegree :=
      (hiS.trans_le (Nat.pow_le_pow_right hp.pos hSw)).trans_le hface.left_le_right
    have hlog := Nat.log_lt_of_lt_pow (by omega) hiS
    have := (hS (hlog.trans_le hSw)).mpr hlog
    have := unitSlope_eq_unitSlope_pow_log hφ hroot hgen (by omega) hin
    exact ⟨⟨hi1, hin⟩, by linarith⟩

/-- **Wild segments are negative-slope faces.** The number of distinct rams is the number of
distinct negative finite Newton slopes of the ramification polynomial. -/
theorem wildSegments_eq_card_filter_toFinset_newtonSlopes (hφ : φ.IsEisensteinAt 𝓂[K])
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤) :
    wildSegments (φ.map (algebraMap 𝒪[K] K)) α =
      (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
        (valuation L).normalizedRealAddVal).toFinset.filter (· < 0)).card := by
  classical
  have hfe := finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen
  have himage : (((ramificationPolynomial (φ.map (algebraMap 𝒪[K] K)) α).newtonSlopes
        (valuation L).normalizedRealAddVal).toFinset.filter (· < 0)) =
      (rams (φ.map (algebraMap 𝒪[K] K)) α).toFinset.image fun r : ℚ ↦ -(r : ℝ) := by
    ext s
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_newtonSlopes, Finset.mem_image,
      List.mem_toFinset, hfe, Set.mem_Ico]
    constructor
    · rintro ⟨⟨i, ⟨hi1, hin⟩, rfl⟩, hneg⟩
      have hiw := lt_pow_of_unitSlope_neg hφ hroot hgen hin hneg
      have hi0 : i ≠ 0 := by omega
      have hlog := Nat.log_lt_of_lt_pow hi0 hiw
      refine ⟨(rams (φ.map (algebraMap 𝒪[K] K)) α)[padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 -
        Nat.log (ringChar 𝓀[K]) i]'(by rw [length_rams_map]; omega), List.getElem_mem _, ?_⟩
      rw [cast_getElem_rams_eq_neg_unitSlope_pow hφ hroot hgen, Nat.sub_sub_self
        (by omega : Nat.log (ringChar 𝓀[K]) i ≤ padicValNat (ringChar 𝓀[K]) φ.natDegree - 1),
        neg_neg]
      exact (unitSlope_eq_unitSlope_pow_log hφ hroot hgen hi0 hin).symm
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      have hk' : k < padicValNat (ringChar 𝓀[K]) φ.natDegree := length_rams_map φ α ▸ hk
      refine ⟨⟨ringChar 𝓀[K] ^ (padicValNat (ringChar 𝓀[K]) φ.natDegree - 1 - k),
        Set.mem_Ico.mp (hfe ▸
          pow_mem_finiteEdges_newtonPolygon_ramificationPolynomial hφ hroot hgen (by omega)),
        by rw [cast_getElem_rams_eq_neg_unitSlope_pow hφ hroot hgen hk, neg_neg]⟩, ?_⟩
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

/-- **Counting conjugates by rams.** When `φ` splits over `M`, for `t > 0` exactly
`p ^ #{k | t ≤ r_k} - 1` of the breaks `v_M(σ α - α) / e(M/L) - 1` of the `K`-embeddings `σ ≠ id`
of `L = K(α)` into `M` are at least `t`. -/
theorem card_filter_conjugateBreaks_ge {φ : 𝒪[K][X]} (hφ : φ.IsEisensteinAt 𝓂[K]) {α : L}
    (hroot : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K L)).IsRoot α) (hgen : K⟮α⟯ = ⊤)
    (hsplit : ((φ.map (algebraMap 𝒪[K] K)).map (algebraMap K M)).Splits) {t : ℚ} (ht : 0 < t) :
    letI : Module.Finite K L := finite_of_valuativeExtension K L
    ((conjugateBreaks K L M α).filter (t ≤ ·)).card =
      ringChar 𝓀[K] ^ (rams (φ.map (algebraMap 𝒪[K] K)) α).countP (fun r ↦ t ≤ r) - 1 := by
  have hcount := card_filter_newtonSlopes_ramificationPolynomial_le_neg hφ hroot hgen
    (t := (t : ℝ)) (by exact_mod_cast ht)
  simp only [Rat.cast_le] at hcount
  rw [← hcount, newtonSlopes_ramificationPolynomial_eq_map_conjugateBreaks hφ hroot hgen hsplit,
    Multiset.filter_map, Multiset.card_map]
  congr 1
  exact Multiset.filter_congr fun q _ ↦ by simp

end Tower

end TauCeti
