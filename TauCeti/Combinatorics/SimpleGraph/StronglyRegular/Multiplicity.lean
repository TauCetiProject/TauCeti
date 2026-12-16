/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Multiplicity
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Spectrum

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Eigenvalue multiplicities of strongly regular graphs

A noncomplete strongly regular graph with positive common-neighbour parameter `μ` has the
three distinct adjacency eigenvalues `k > r > s`. The degree `k` has multiplicity one, and the
dimension and trace identities give explicit formulas for the multiplicities of `r` and `s`.
Their integrality restricts the possible strongly regular parameters: for instance, every
strongly regular graph with `ℓ = μ = 1` is complete. The second spectral moment gives the Frame
quotient. Since the sorted adjacency spectrum is nonincreasing, the multiplicities determine it
entry by entry (`SimpleGraph.IsSRGWith.adjEigenvalues_eq`).

The dimension and trace identities are
`IsSRGWith.adjEigenMultiplicity_srgEigenvalueR_add_adjEigenMultiplicity_srgEigenvalueS` and
`IsSRGWith.adjEigenMultiplicity_srgEigenvalueR_mul_add_adjEigenMultiplicity_srgEigenvalueS_mul`.

Comparing the two multiplicities gives `IsSRGWith.conference_or_integral`: a strongly regular
graph on at least two vertices is a conference graph, with `n = 4μ + 1`, `k = 2μ` and
`ℓ + 1 = μ`, or both parameter roots `r` and `s` are integers. For `μ = 0` the parameter roots are
integers by `IsSRGWith.exists_int_eq_srgEigenvalues_of_mu_eq_zero`, and for a complete graph
`Δ = (ℓ - μ + 2)²` is a square. Otherwise, if the multiplicities
differ, `√Δ` is rational, so `Δ` is a square and `r`, `s` are integers; if they are equal, the
multiplicity formulas force the conference parameters. In a conference graph both
multiplicities are `2μ` (`IsSRGWith.adjEigenMultiplicity_eq_of_conference`).

## Main results

* `SimpleGraph.IsSRGWith.sub_mul_sqrt_srgDiscriminant`: in a noncomplete strongly regular graph
  with `0 < μ`, the restricted multiplicities `f`, `g` satisfy
  `(f - g) √Δ = -(2k + (n - 1)(ℓ - μ))`.
* `SimpleGraph.IsSRGWith.adjEigenMultiplicity_eq_iff_conference`: under the same hypotheses,
  `f = g` exactly when the graph is a conference graph
  (`SimpleGraph.IsSRGWith.conference_of_adjEigenMultiplicity_eq` is the forward direction).
* `SimpleGraph.IsSRGWith.conference_or_integral`: a strongly regular graph on at least two
  vertices is a conference graph or has integral parameter roots.
* `SimpleGraph.IsSRGWith.adjEigenMultiplicity_eq_of_conference`: in a conference graph both
  restricted multiplicities are `2μ`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Theorem 9.1.3, §9.1.6 and §9.1.8.
-/

public section

open Finset Matrix TauCeti

namespace SimpleGraph.IsSRGWith

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (htop : G ≠ ⊤)

local notation "r" => srgEigenvalueR k ℓ μ
local notation "s" => srgEigenvalueS k ℓ μ
local notation "f" => (G.adjEigenMultiplicity r : ℝ)
local notation "g" => (G.adjEigenMultiplicity s : ℝ)

include h hμ htop in
/-- The degree of a noncomplete strongly regular graph with `0 < μ` is a simple eigenvalue. -/
theorem adjEigenMultiplicity_degree : G.adjEigenMultiplicity k = 1 := by
  have ⟨u, v, huv, _⟩ := ne_top_iff_exists_not_adj.mp htop
  let : Nontrivial V := ⟨u, v, huv⟩
  have hconn : G.Connected := G.connected_iff_ediam_ne_top.mpr (by
    classical
    rw [h.ediam_eq_two htop hμ.ne']
    norm_num)
  rw [h.regular.adjEigenMultiplicity_eq_card_connectedComponent]
  exact G.card_connectedComponent_eq_one_iff.mpr hconn

include h hμ htop in
private theorem sum_adjEigenvalues_apply [DecidableEq V] (F : ℝ → ℝ) :
    ∑ i, F (G.adjEigenvalues i) = F k + f * F r + g * F s := by
  classical
  have hbot := h.ne_bot hμ htop
  have hrk := h.srgEigenvalueR_lt hμ hbot
  have hsr := h.srgEigenvalueS_lt_srgEigenvalueR htop hbot
  have hsk := hsr.trans hrk
  have hmaps : (↑(univ : Finset (Fin (Fintype.card V))) : Set _).MapsTo
      G.adjEigenvalues (↑({(k : ℝ), r, s} : Finset ℝ) : Set ℝ) := by
    intro i _
    have hi := G.adjEigenvalues_mem_spectrum i
    rw [h.spectrum_adjMatrix htop hbot] at hi
    simpa only [mem_coe, mem_insert, mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      using hi
  rw [← sum_fiberwise_of_maps_to' hmaps F]
  simp [sum_const, ← G.adjEigenMultiplicity_eq_card_filter, h.adjEigenMultiplicity_degree hμ htop,
    hrk.ne', hsk.ne', hsr.ne', nsmul_eq_mul, add_assoc]

include h hμ htop in
/-- The two restricted adjacency multiplicities sum to the number of vertices minus one. -/
theorem adjEigenMultiplicity_srgEigenvalueR_add_adjEigenMultiplicity_srgEigenvalueS :
    f + g = (n : ℝ) - 1 := by
  classical
  have hdim : (n : ℝ) = 1 + f + g := by
    simpa [h.card] using h.sum_adjEigenvalues_apply hμ htop (fun _ ↦ 1)
  linarith only [hdim]

include h hμ htop in
/-- The restricted eigenvalues weighted by their multiplicities sum to the negative degree. -/
theorem adjEigenMultiplicity_srgEigenvalueR_mul_add_adjEigenMultiplicity_srgEigenvalueS_mul :
    f * r + g * s = -(k : ℝ) := by
  classical
  have htrace : 0 = (k : ℝ) + f * r + g * s := by
    simpa using h.sum_adjEigenvalues_apply hμ htop id
  linarith only [htrace]

include h hμ htop in
/-- For a noncomplete strongly regular graph with `0 < μ`, the degree has multiplicity one.
The multiplicities of the two restricted eigenvalues satisfy the indicated formulas after
multiplication by twice the square root of the discriminant. -/
theorem adjEigenMultiplicity_spec :
    G.adjEigenMultiplicity k = 1 ∧
      2 * f * Real.sqrt (srgDiscriminant k ℓ μ) =
        ((n : ℝ) - 1) * Real.sqrt (srgDiscriminant k ℓ μ) -
          (2 * k + ((n : ℝ) - 1) * ((ℓ : ℝ) - μ)) ∧
      2 * g * Real.sqrt (srgDiscriminant k ℓ μ) =
        ((n : ℝ) - 1) * Real.sqrt (srgDiscriminant k ℓ μ) +
          (2 * k + ((n : ℝ) - 1) * ((ℓ : ℝ) - μ)) := by
  have hdim := h.adjEigenMultiplicity_srgEigenvalueR_add_adjEigenMultiplicity_srgEigenvalueS hμ htop
  have htrace :=
    h.adjEigenMultiplicity_srgEigenvalueR_mul_add_adjEigenMultiplicity_srgEigenvalueS_mul hμ htop
  have hsum : r + s = (ℓ : ℝ) - μ := srgEigenvalueR_add_srgEigenvalueS
  have hdiff : r - s = Real.sqrt (srgDiscriminant k ℓ μ) := srgEigenvalueR_sub_srgEigenvalueS
  refine ⟨h.adjEigenMultiplicity_degree hμ htop, ?_, ?_⟩
  · rw [← hdiff, ← hsum, ← hdim]
    linear_combination 2 * htrace
  · rw [← hdiff, ← hsum, ← hdim]
    linear_combination -2 * htrace

include h hμ htop in
/-- The Frame quotient of a noncomplete strongly regular graph with `0 < μ`. The product of
the restricted multiplicities times the squared eigenvalue gap is `n k (n - 1 - k)`. -/
theorem frame_quotient :
    f * g * (r - s) ^ 2 = (n : ℝ) * k * ((n : ℝ) - 1 - k) := by
  classical
  have hdim := h.adjEigenMultiplicity_srgEigenvalueR_add_adjEigenMultiplicity_srgEigenvalueS hμ htop
  have htrace :=
    h.adjEigenMultiplicity_srgEigenvalueR_mul_add_adjEigenMultiplicity_srgEigenvalueS_mul hμ htop
  have hedge : 2 * (#G.edgeFinset : ℝ) = (n : ℝ) * k := by
    have hcount := h.regular.two_mul_card_edgeFinset
    rw [h.card] at hcount
    exact_mod_cast hcount
  have hsq : (n : ℝ) * k = (k : ℝ) ^ 2 + f * r ^ 2 + g * s ^ 2 := by
    rw [← hedge, ← G.sum_adjEigenvalues_sq]
    exact h.sum_adjEigenvalues_apply hμ htop (fun θ ↦ θ ^ 2)
  calc
    _ = (f + g) * (f * r ^ 2 + g * s ^ 2) - (f * r + g * s) ^ 2 := by ring
    _ = ((n : ℝ) - 1) * ((n : ℝ) * k - (k : ℝ) ^ 2) - (-(k : ℝ)) ^ 2 := by
      have hs : f * r ^ 2 + g * s ^ 2 = (n : ℝ) * k - (k : ℝ) ^ 2 := by
        linarith only [hsq]
      rw [hdim, htrace, hs]
    _ = _ := by ring

include h hμ htop in
/-- In a noncomplete strongly regular graph with `0 < μ`, the difference of the restricted
multiplicities satisfies `(f - g) √Δ = -(2k + (n - 1)(ℓ - μ))`. -/
theorem sub_mul_sqrt_srgDiscriminant :
    (f - g) * √(srgDiscriminant k ℓ μ) = -(2 * k + ((n : ℝ) - 1) * ((ℓ : ℝ) - μ)) := by
  obtain ⟨-, hf, hg⟩ := h.adjEigenMultiplicity_spec hμ htop
  linear_combination (hf - hg) / 2

/-- A strongly regular graph in which any two distinct vertices, adjacent or not, have exactly
one common neighbour (`ℓ = μ = 1`) is complete. -/
theorem eq_top_of_one_one (h : G.IsSRGWith n k 1 1) : G = ⊤ := by
  -- Otherwise the restricted eigenvalues are `±√(k - 1)`, and the multiplicity formulas for
  -- their multiplicities `a` and `b` give `(a - b)² (k - 1) = k²`.
  by_contra htop
  obtain ⟨v, w, hvw, hadj⟩ := ne_top_iff_exists_not_adj.1 htop
  have hk : 1 ≤ k := h.le_of_ne_top htop
  have hΔ : √(srgDiscriminant k 1 1) ^ 2 = 4 * ((k : ℝ) - 1) := by
    rw [Real.sq_sqrt (srgDiscriminant_nonneg hk), srgDiscriminant_def]
    push_cast
    ring
  set a := G.adjEigenMultiplicity (srgEigenvalueR k 1 1)
  set b := G.adjEigenMultiplicity (srgEigenvalueS k 1 1)
  have hfg : ((a : ℝ) - b) * √(srgDiscriminant k 1 1) = -2 * k := by
    linear_combination h.sub_mul_sqrt_srgDiscriminant one_pos htop
  have hreal : ((a : ℝ) - b) ^ 2 * ((k : ℝ) - 1) = (k : ℝ) ^ 2 := by
    linear_combination (((a : ℝ) - b) * √(srgDiscriminant k 1 1) - 2 * k) / 4 * hfg -
      ((a : ℝ) - b) ^ 2 / 4 * hΔ
  -- So `k - 1` divides `k² = (k - 1)(k + 1) + 1`, hence `k = 2`, and then the graph has three
  -- vertices and every vertex is adjacent to the two others.
  have hint : ((a : ℤ) - b) ^ 2 * ((k : ℤ) - 1) = (k : ℤ) ^ 2 := by exact_mod_cast hreal
  have hk2 : k = 2 := by
    have hunit : ((k : ℤ) - 1) * (((a : ℤ) - b) ^ 2 - k - 1) = 1 := by
      linear_combination hint
    have := Int.eq_one_of_mul_eq_one_right (by omega) hunit
    omega
  have hn : n = 3 := by
    have := h.param_eq_cast (R := ℤ) (h.card ▸ Fintype.card_pos_iff.2 ⟨v⟩)
    rw [hk2] at this
    push_cast at this
    omega
  have hv : G.IsUniversal v := (G.degree_eq_card_sub_one v).1 (by rw [h.regular v, h.card, hn, hk2])
  exact hadj (hv hvw)

include h hμ htop in
/-- **The sorted spectrum of a strongly regular graph.** For a noncomplete strongly regular graph
with `0 < μ`, the sorted adjacency eigenvalues are the degree `k` at index `0`, then
`r = srgEigenvalueR k ℓ μ` at the indices `1, …, f`, where `f` is the multiplicity of `r`, and
`s = srgEigenvalueS k ℓ μ` at the remaining indices. -/
theorem adjEigenvalues_eq [DecidableEq V] (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i =
      if (i : ℕ) = 0 then (k : ℝ) else if (i : ℕ) ≤ G.adjEigenMultiplicity r then r else s := by
  have hbot := h.ne_bot hμ htop
  have hrk := h.srgEigenvalueR_lt hμ hbot
  have hsr := h.srgEigenvalueS_lt_srgEigenvalueR htop hbot
  have hmem (j : Fin (Fintype.card V)) :
      G.adjEigenvalues j = k ∨ G.adjEigenvalues j = r ∨ G.adjEigenvalues j = s := by
    simpa [h.spectrum_adjMatrix htop hbot] using G.adjEigenvalues_mem_spectrum j
  -- Since the list is nonincreasing, `θ ≤ λᵢ` exactly when `i` is less than the number of
  -- indices carrying an eigenvalue at least `θ`; count these for `θ = k` and `θ = r`.
  have hk : #{j | (k : ℝ) ≤ G.adjEigenvalues j} = 1 := by
    rw [← h.adjEigenMultiplicity_degree hμ htop, G.adjEigenMultiplicity_eq_card_filter]
    refine congrArg Finset.card (filter_congr fun j _ ↦ ?_)
    rcases hmem j with hj | hj | hj <;> grind
  have hr : #{j | r ≤ G.adjEigenvalues j} = 1 + G.adjEigenMultiplicity r := by
    rw [← h.adjEigenMultiplicity_degree hμ htop, G.adjEigenMultiplicity_eq_card_filter,
      G.adjEigenMultiplicity_eq_card_filter, ← card_union_of_disjoint
        (disjoint_filter.2 fun j _ hjk hjr ↦ hrk.ne (hjr.symm.trans hjk)), ← filter_or]
    refine congrArg Finset.card (filter_congr fun j _ ↦ ?_)
    rcases hmem j with hj | hj | hj <;> grind
  have h0 := Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := i) (a := (k : ℝ))
    G.adjEigenvalues_antitone
  have h1 := Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := i) (a := r)
    G.adjEigenvalues_antitone
  rw [hk] at h0
  rw [hr] at h1
  split_ifs with hi0 hif
  · have hle := h0.1 (by omega)
    rcases hmem i with hj | hj | hj <;> rw [hj] at hle ⊢ <;> linarith
  · have hle := h1.1 (by omega)
    have hlt := not_le.1 (mt h0.2 (by omega))
    rcases hmem i with hj | hj | hj <;> rw [hj] at hle hlt ⊢ <;> linarith
  · have hlt := not_le.1 (mt h1.2 (by omega))
    rcases hmem i with hj | hj | hj <;> rw [hj] at hlt ⊢ <;> linarith

include h hμ htop in
/-- If the two restricted eigenvalues of a noncomplete strongly regular graph with `0 < μ` have
equal multiplicities, the graph is a conference graph. -/
theorem conference_of_adjEigenMultiplicity_eq
    (hfg : G.adjEigenMultiplicity r = G.adjEigenMultiplicity s) :
    n = 4 * μ + 1 ∧ k = 2 * μ ∧ ℓ + 1 = μ := by
  have hℓk := h.lt_of_ne_bot (h.ne_bot hμ htop)
  have hkn := h.two_mul_sub_add_two_le_of_ne_top htop
  have hμk := h.le_of_ne_top htop
  -- `(μ - ℓ)(n - 1) = 2k` with `0 < k < n - 1` forces `μ - ℓ = 1` and `n - 1 = 2k`, and the
  -- parameter relation then gives `k = 2μ`.
  have hfg' : f = g := by rw [hfg]
  have hz : (2 * k + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) : ℤ) = 0 := by
    have : ((2 * k + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) : ℤ) : ℝ) = 0 := by
      push_cast
      linear_combination h.sub_mul_sqrt_srgDiscriminant hμ htop - √(srgDiscriminant k ℓ μ) * hfg'
    exact_mod_cast this
  have hpar := h.param_eq_cast (R := ℤ) (by omega)
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (Nat.zero_le ℓ).trans_lt hℓk
  have hkn' : (k : ℤ) + 2 ≤ n := by omega
  have hd1 : (μ : ℤ) - ℓ = 1 := by
    have hpos : 0 < (μ : ℤ) - ℓ := by nlinarith
    have hlt : (μ : ℤ) - ℓ < 2 := by nlinarith
    omega
  have hn1 : (n : ℤ) - 1 = 2 * k := by linear_combination -hz - ((n : ℤ) - 1) * hd1
  have hk : (k : ℤ) = 2 * μ := by
    have : (k : ℤ) * ((k : ℤ) - ℓ - 1 - μ) = 0 := by
      linear_combination hpar + (μ : ℤ) * hn1
    rcases mul_eq_zero.1 this with h0 | h0 <;> omega
  omega

include h in
/-- **Conference graphs and integral parameter roots.** A strongly regular graph on at least two
vertices is a conference graph, with `n = 4μ + 1`, `k = 2μ` and `ℓ + 1 = μ`, or its two parameter
roots `r` and `s` are integers. -/
theorem conference_or_integral (hn : 1 < n) :
    (n = 4 * μ + 1 ∧ k = 2 * μ ∧ ℓ + 1 = μ) ∨ ∃ a b : ℤ, (a : ℝ) = r ∧ (b : ℝ) = s := by
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · exact .inr (h.exists_int_eq_srgEigenvalues_of_mu_eq_zero (by omega))
  by_cases htop : G = ⊤
  · -- A complete graph has `k = n - 1` and `ℓ = k - 1`, so `√Δ = |ℓ - μ + 2|` is an integer.
    have hk : k = n - 1 := h.eq_card_sub_one_of_eq_top htop (by omega)
    have hpar := h.param_eq_cast (R := ℤ) (by omega)
    have hℓ : (ℓ : ℝ) = k - 1 := by
      rw [show (n : ℤ) - k - 1 = 0 by omega, zero_mul, mul_eq_zero] at hpar
      have : (ℓ : ℤ) = k - 1 := by omega
      exact_mod_cast this
    have hsq : srgDiscriminant k ℓ μ = ((ℓ : ℝ) - μ + 2) ^ 2 := by
      rw [srgDiscriminant_def, hℓ]
      ring
    refine .inr (exists_int_eq_srgEigenvalues_of_not_irrational (by rw [hsq]; positivity) ?_)
    rw [hsq, Real.sqrt_sq_eq_abs]
    exact_mod_cast Int.not_irrational |(ℓ : ℤ) - μ + 2|
  by_cases hfg : G.adjEigenMultiplicity r = G.adjEigenMultiplicity s
  · exact .inl (h.conference_of_adjEigenMultiplicity_eq hμ htop hfg)
  -- Otherwise `√Δ = -(2k + (n - 1)(ℓ - μ)) / (f - g)` is rational.
  refine .inr (exists_int_eq_srgEigenvalues_of_not_irrational
    (srgDiscriminant_nonneg (h.le_of_ne_top htop))
    fun hirr ↦ hirr ⟨-(2 * k + ((n : ℚ) - 1) * ((ℓ : ℚ) - μ)) /
      ((G.adjEigenMultiplicity r : ℚ) - G.adjEigenMultiplicity s), ?_⟩)
  push_cast
  rw [div_eq_iff (sub_ne_zero.2 (by exact_mod_cast hfg))]
  linear_combination -h.sub_mul_sqrt_srgDiscriminant hμ htop

include h in
/-- In a conference graph, with `n = 4μ + 1` and `ℓ + 1 = μ` (which force `k = 2μ`), both
restricted eigenvalues have multiplicity `2μ`. -/
theorem adjEigenMultiplicity_eq_of_conference (hn : n = 4 * μ + 1) (hℓ : ℓ + 1 = μ) :
    G.adjEigenMultiplicity r = 2 * μ ∧ G.adjEigenMultiplicity s = 2 * μ := by
  have hμ : 0 < μ := by omega
  -- The parameter relation `k (k - μ) = (4μ - k) μ` gives `k² = 4μ²`.
  have hk : k = 2 * μ := by
    have hpar := h.param_eq_cast (R := ℤ) (by omega)
    have hℓ' : (ℓ : ℤ) = μ - 1 := by omega
    have hn' : (n : ℤ) = 4 * μ + 1 := by exact_mod_cast hn
    rw [hℓ', hn'] at hpar
    have : ((k : ℤ) - 2 * μ) * ((k : ℤ) + 2 * μ) = 0 := by linear_combination hpar
    rcases mul_eq_zero.1 this with h0 | h0 <;> omega
  -- The complete graph has `k = n - 1`, while here `k = 2μ < 4μ = n - 1`.
  have htop : G ≠ ⊤ := fun htop ↦ by
    have := h.eq_card_sub_one_of_eq_top htop (by omega)
    omega
  have hdim := h.adjEigenMultiplicity_srgEigenvalueR_add_adjEigenMultiplicity_srgEigenvalueS hμ htop
  have hdiff := h.sub_mul_sqrt_srgDiscriminant hμ htop
  have hΔ := h.srgDiscriminant_pos hμ htop
  have hrhs : (2 * k + ((n : ℝ) - 1) * ((ℓ : ℝ) - μ)) = 0 := by
    have hn' : (n : ℝ) = 4 * μ + 1 := by exact_mod_cast hn
    have hk' : (k : ℝ) = 2 * μ := by exact_mod_cast hk
    have hℓ' : (ℓ : ℝ) + 1 = μ := by exact_mod_cast hℓ
    rw [hn', hk', ← hℓ']
    ring
  -- So `(f - g) √Δ = 0`, and `√Δ ≠ 0` gives `f = g`.
  have hzero : (f - g) * √(srgDiscriminant k ℓ μ) = 0 := by rw [hdiff, hrhs, neg_zero]
  have hfg := (mul_eq_zero.1 hzero).resolve_right (Real.sqrt_pos.2 hΔ).ne'
  have hn' : (n : ℝ) = 4 * μ + 1 := by exact_mod_cast hn
  constructor
  · exact_mod_cast (by linarith only [hdim, hfg, hn'] : f = 2 * μ)
  · exact_mod_cast (by linarith only [hdim, hfg, hn'] : g = 2 * μ)

include h hμ htop in
/-- A noncomplete strongly regular graph with `0 < μ` has equal restricted multiplicities exactly
when it is a conference graph, with `n = 4μ + 1`, `k = 2μ` and `ℓ + 1 = μ`. -/
theorem adjEigenMultiplicity_eq_iff_conference :
    G.adjEigenMultiplicity r = G.adjEigenMultiplicity s ↔
      n = 4 * μ + 1 ∧ k = 2 * μ ∧ ℓ + 1 = μ := by
  refine ⟨h.conference_of_adjEigenMultiplicity_eq hμ htop, fun ⟨hn, _, hℓ⟩ ↦ ?_⟩
  obtain ⟨hr, hs⟩ := h.adjEigenMultiplicity_eq_of_conference hn hℓ
  rw [hr, hs]

end SimpleGraph.IsSRGWith
