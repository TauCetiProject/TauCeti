/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Multiplicity
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.RestrictedEigenvalues

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Imprimitive
import TauCeti.LinearAlgebra.Eigenspace.Quadratic

/-!
# Eigenvalue multiplicities of strongly regular graphs

A noncomplete strongly regular graph with positive common-neighbour parameter `μ` has the
three distinct adjacency eigenvalues `k > r > s`. The degree `k` has multiplicity one, and the
dimension and trace identities give explicit formulas for the multiplicities of `r` and `s`.
Their integrality restricts the possible strongly regular parameters: for instance, every
strongly regular graph with `ℓ = μ = 1` is complete. The second spectral moment gives the Frame
quotient. Since the sorted adjacency spectrum is nonincreasing, the multiplicities determine it
entry by entry (`SimpleGraph.IsSRGWith.adjEigenvalues_eq`); as a multiset the spectrum is
`k¹ r^f s^g` (`SimpleGraph.IsSRGWith.adjSpectrum_eq`). For concrete parameters,
`SimpleGraph.IsSRGWith.adjSpectrum_eq_of_add_eq_of_mul_eq` reads the spectrum off from candidate
eigenvalues and multiplicities satisfying four numeric identities.

Since for `0 < μ` and a noncomplete graph the multiplicities are given by the parameters, two
strongly regular graphs with the same parameters are cospectral
(`SimpleGraph.IsSRGWith.adjSpectrum_eq_adjSpectrum`). This holds for all parameters: complete
graphs on equally many vertices are isomorphic, and for `μ = 0` both graphs are disjoint unions of
`n / (k + 1)` complete graphs on `k + 1` vertices.

The dimension and trace identities are
`IsSRGWith.adjEigenMultiplicity_srgEigenvalueR_add_adjEigenMultiplicity_srgEigenvalueS` and
`IsSRGWith.adjEigenMultiplicity_srgEigenvalueR_mul_add_adjEigenMultiplicity_srgEigenvalueS_mul`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Theorem 9.1.3 and §9.1.8.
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
/-- **The adjacency spectrum of a strongly regular graph.** For a noncomplete strongly regular
graph with `0 < μ`, the adjacency spectrum consists of the degree `k` once, of
`r = srgEigenvalueR k ℓ μ` with multiplicity `f` and of `s = srgEigenvalueS k ℓ μ` with
multiplicity `g`. -/
theorem adjSpectrum_eq [DecidableEq V] :
    G.adjSpectrum = (k : ℝ) ::ₘ (Multiset.replicate (G.adjEigenMultiplicity r) r +
      Multiset.replicate (G.adjEigenMultiplicity s) s) := by
  have hbot := h.ne_bot hμ htop
  have hrk := h.srgEigenvalueR_lt hμ hbot
  have hsr := h.srgEigenvalueS_lt_srgEigenvalueR htop hbot
  have hsk := hsr.trans hrk
  ext θ
  rw [← G.adjEigenMultiplicity_eq_count_adjSpectrum]
  by_cases hθk : θ = k
  · subst hθk
    simp [h.adjEigenMultiplicity_degree hμ htop, Multiset.count_replicate, hrk.ne, hsk.ne]
  by_cases hθr : θ = r
  · subst hθr
    simp [Multiset.count_replicate, hrk.ne, hsr.ne]
  by_cases hθs : θ = s
  · subst hθs
    simp [Multiset.count_replicate, hsk.ne, hsr.ne']
  have hθ : θ ∉ G.adjSpectrum := by
    rw [mem_adjSpectrum_iff, h.spectrum_adjMatrix htop hbot]
    simp [hθk, hθr, hθs]
  rw [G.adjEigenMultiplicity_eq_count_adjSpectrum, Multiset.count_eq_zero.2 hθ, eq_comm,
    Multiset.count_eq_zero]
  simp [Multiset.mem_replicate, hθk, hθr, hθs]

/-- If `θ` and `τ` are the two roots of `x² - (ℓ - μ) x - (k - μ)`, then the adjacency spectrum
of a strongly regular graph with a vertex consists of `k` and of copies of `θ` and `τ`. -/
private theorem exists_adjSpectrum_eq [DecidableEq V] [Nonempty V] (h : G.IsSRGWith n k ℓ μ)
    {θ τ : ℝ} (hadd : θ + τ = (ℓ : ℝ) - μ) (hmul : θ * τ = (μ : ℝ) - k) :
    ∃ a b : ℕ, G.adjSpectrum =
      (k : ℝ) ::ₘ (Multiset.replicate a θ + Multiset.replicate b τ) := by
  have hres : G.restrictedEigenvalues ⊆ {θ, τ} := by
    refine h.regular.restrictedEigenvalues_subset_pair_iff.2 ⟨μ, ?_⟩
    rw [sub_smul_one_mul_sub_smul_one, ← sq, (isSRGWith_iff_adjMatrix_sq_eq.1 h).2, hadd, hmul]
    module
  obtain ⟨M, hM⟩ := Multiset.exists_cons_of_mem
    (G.mem_adjSpectrum_iff.2 (h.regular.mem_spectrum_adjMatrix (R := ℝ)))
  have hmem : ∀ x ∈ M, x = θ ∨ x = τ := fun x hx ↦ by
    have hx' := G.mem_adjSpectrum_iff.1 (hM ▸ Multiset.mem_cons_of_mem hx)
    rw [h.regular.spectrum_adjMatrix_eq_insert] at hx'
    refine hx'.elim (fun hxk ↦ ?_) fun hxr ↦ hres hxr
    subst hxk
    rcases Nat.eq_zero_or_pos μ with rfl | hμ
    · -- For `μ = 0` the degree `k` is itself a root of the quadratic.
      have hparam := h.param_eq_cast (R := ℝ) (h.card ▸ Fintype.card_pos)
      rw [← sub_eq_zero, ← sub_eq_zero (b := τ), ← mul_eq_zero]
      push_cast at hparam hadd hmul
      linear_combination hparam - k * hadd + hmul
    · -- For `0 < μ` the graph is connected, so `k` is a simple eigenvalue.
      have hconn : G.Connected := by
        by_cases htop : G = ⊤
        · exact htop ▸ connected_top
        · exact (h.connected_iff htop).2 hμ
      have hone := h.regular.adjEigenMultiplicity_eq_card_connectedComponent
      rw [G.card_connectedComponent_eq_one_iff.2 hconn, adjEigenMultiplicity_eq_count_adjSpectrum,
        hM, Multiset.count_cons_self] at hone
      exact absurd hx (Multiset.count_eq_zero.1 (by omega))
  refine ⟨_, _, hM.trans (congrArg _ ((Multiset.filter_add_not (· = θ) M).symm.trans (congrArg₂ _
    (Multiset.eq_replicate_card.2 fun x hx ↦ (Multiset.mem_filter.1 hx).2)
    (Multiset.eq_replicate_card.2 fun x hx ↦ ?_))))⟩
  exact (hmem x (Multiset.mem_filter.1 hx).1).resolve_left (Multiset.mem_filter.1 hx).2

/-- **The adjacency spectrum of a strongly regular graph from numeric identities.** If `θ` and `τ`
are the two roots of `x² - (ℓ - μ) x - (k - μ)`, and the natural numbers `a` and `b` satisfy the
dimension identity `a + b + 1 = n` and the trace identity `a θ + b τ = -k`, then the adjacency
spectrum is `k¹ θ^a τ^b`. Here the graph may be complete, `μ` may be zero, and the two roots may be
given in either order. -/
theorem adjSpectrum_eq_of_add_eq_of_mul_eq [DecidableEq V] (h : G.IsSRGWith n k ℓ μ)
    {θ τ : ℝ} {a b : ℕ} (hadd : θ + τ = (ℓ : ℝ) - μ) (hmul : θ * τ = (μ : ℝ) - k)
    (hdim : a + b + 1 = n) (htrace : a * θ + b * τ = -(k : ℝ)) :
    G.adjSpectrum = (k : ℝ) ::ₘ (Multiset.replicate a θ + Multiset.replicate b τ) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [h.card]; omega)
  obtain ⟨a', b', hM⟩ := h.exists_adjSpectrum_eq hadd hmul
  have hcard : a' + b' + 1 = n := by simpa [hM, h.card] using G.card_adjSpectrum
  have hsum : a' * θ + b' * τ = -(k : ℝ) := by
    have h0 : G.adjSpectrum.sum = 0 := by rw [adjSpectrum_def]; exact G.sum_adjEigenvalues
    rw [hM] at h0
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul] at h0
    linear_combination h0
  rw [hM]
  obtain rfl | hne := eq_or_ne θ τ
  · rw [← Multiset.replicate_add, ← Multiset.replicate_add, show a' + b' = a + b by omega]
  · have hab : (a' : ℝ) + b' = a + b := by exact_mod_cast (by omega : a' + b' = a + b)
    obtain rfl : a' = a := by
      exact_mod_cast mul_right_cancel₀ (sub_ne_zero.2 hne)
        (by linear_combination hsum - htrace - τ * hab : (a' : ℝ) * (θ - τ) = a * (θ - τ))
    obtain rfl : b' = b := by omega
    rfl

include h hμ htop in
private theorem sum_adjEigenvalues_apply [DecidableEq V] (F : ℝ → ℝ) :
    ∑ i, F (G.adjEigenvalues i) = F k + f * F r + g * F s := by
  have hsum : ∑ i, F (G.adjEigenvalues i) = (G.adjSpectrum.map F).sum := by
    rw [Finset.sum_eq_multiset_sum, adjSpectrum_def, Multiset.map_map, Function.comp_def]
  rw [hsum, h.adjSpectrum_eq hμ htop]
  simp [nsmul_eq_mul, add_assoc]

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
/-- The difference of the restricted multiplicities, times the square root of the discriminant,
is `-(2k + (n - 1)(ℓ - μ))`. When the two multiplicities differ this expresses `√Δ` as a rational
number, which is the source of the integrality of the restricted eigenvalues. -/
theorem adjEigenMultiplicity_srgEigenvalueR_sub_adjEigenMultiplicity_srgEigenvalueS_mul_sqrt :
    (f - g) * √(srgDiscriminant k ℓ μ) = -(2 * k + ((n : ℝ) - 1) * ((ℓ : ℝ) - μ)) := by
  obtain ⟨-, hf, hg⟩ := h.adjEigenMultiplicity_spec hμ htop
  linear_combination (hf - hg) / 2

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

/-- A strongly regular graph in which any two distinct vertices, adjacent or not, have exactly
one common neighbour (`ℓ = μ = 1`) is complete. -/
theorem eq_top_of_one_one (h : G.IsSRGWith n k 1 1) : G = ⊤ := by
  -- Otherwise the restricted eigenvalues are `±√(k - 1)`, and the multiplicity formulas for
  -- their multiplicities `a` and `b` give `(a - b)² (k - 1) = k²`.
  by_contra htop
  obtain ⟨v, -⟩ := ne_top_iff_exists_not_adj.1 htop
  have hk : 1 ≤ k := h.le_of_ne_top htop
  have hΔ : √(srgDiscriminant k 1 1) ^ 2 = 4 * ((k : ℝ) - 1) := by
    rw [Real.sq_sqrt (srgDiscriminant_nonneg hk), srgDiscriminant_def]
    push_cast
    ring
  set a := G.adjEigenMultiplicity (srgEigenvalueR k 1 1)
  set b := G.adjEigenMultiplicity (srgEigenvalueS k 1 1)
  have hfg : ((a : ℝ) - b) * √(srgDiscriminant k 1 1) = -2 * k := by
    linear_combination
      h.adjEigenMultiplicity_srgEigenvalueR_sub_adjEigenMultiplicity_srgEigenvalueS_mul_sqrt
        one_pos htop
  have hreal : ((a : ℝ) - b) ^ 2 * ((k : ℝ) - 1) = (k : ℝ) ^ 2 := by
    linear_combination (((a : ℝ) - b) * √(srgDiscriminant k 1 1) - 2 * k) / 4 * hfg -
      ((a : ℝ) - b) ^ 2 / 4 * hΔ
  -- So `k - 1` divides `k² = (k - 1)(k + 1) + 1`, hence `k = 2`, and then the graph has three
  -- vertices, so it is complete.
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
  exact htop (h.eq_top_iff.2 fun _ ↦ by omega)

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

section Cospectral

variable {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Two noncomplete strongly regular graphs with the same parameters and `0 < μ` have the same
multiplicities of the restricted eigenvalues, since these are determined by the parameters. -/
private theorem adjEigenMultiplicity_eq (hG : G.IsSRGWith n k ℓ μ) (hH : H.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hGtop : G ≠ ⊤) (hHtop : H ≠ ⊤) :
    G.adjEigenMultiplicity r = H.adjEigenMultiplicity r ∧
      G.adjEigenMultiplicity s = H.adjEigenMultiplicity s := by
  obtain ⟨-, hfG, hgG⟩ := hG.adjEigenMultiplicity_spec hμ hGtop
  obtain ⟨-, hfH, hgH⟩ := hH.adjEigenMultiplicity_spec hμ hHtop
  have hΔ : √(srgDiscriminant k ℓ μ) ≠ 0 := by
    rw [← srgEigenvalueR_sub_srgEigenvalueS]
    exact hG.srgEigenvalueR_sub_srgEigenvalueS_ne_zero hGtop (hG.ne_bot hμ hGtop)
  constructor
  · have : f * √(srgDiscriminant k ℓ μ) =
        H.adjEigenMultiplicity r * √(srgDiscriminant k ℓ μ) := by linarith
    exact_mod_cast mul_right_cancel₀ hΔ this
  · have : g * √(srgDiscriminant k ℓ μ) =
        H.adjEigenMultiplicity s * √(srgDiscriminant k ℓ μ) := by linarith
    exact_mod_cast mul_right_cancel₀ hΔ this

/-- **Strongly regular graphs with the same parameters are cospectral.** Two strongly regular
graphs with parameters `(n, k, ℓ, μ)` have the same adjacency spectrum, with multiplicities. -/
theorem adjSpectrum_eq_adjSpectrum [DecidableEq V] [DecidableEq W] (hG : G.IsSRGWith n k ℓ μ)
    (hH : H.IsSRGWith n k ℓ μ) : G.adjSpectrum = H.adjSpectrum := by
  -- For `μ = 0` both graphs are disjoint unions of `n / (k + 1)` copies of `K_(k + 1)`.
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · obtain ⟨eG⟩ := hG.nonempty_iso_compl_completeEquipartiteGraph
    obtain ⟨eH⟩ := hH.nonempty_iso_compl_completeEquipartiteGraph
    exact Iso.adjSpectrum_eq (eG.trans eH.symm)
  -- Complete graphs on equally many vertices are isomorphic.
  by_cases hGtop : G = ⊤
  · have hHtop := (hG.eq_top_iff_eq_top hH).1 hGtop
    subst hGtop hHtop
    exact (Iso.completeGraph (Fintype.equivOfCardEq (hG.card.trans hH.card.symm))).adjSpectrum_eq
  -- Otherwise both spectra are given by the parameters.
  have hHtop : H ≠ ⊤ := fun hHtop ↦ hGtop ((hG.eq_top_iff_eq_top hH).2 hHtop)
  obtain ⟨hf, hg⟩ := adjEigenMultiplicity_eq hG hH hμ hGtop hHtop
  rw [hG.adjSpectrum_eq hμ hGtop, hH.adjSpectrum_eq hμ hHtop, hf, hg]

end Cospectral

end SimpleGraph.IsSRGWith
