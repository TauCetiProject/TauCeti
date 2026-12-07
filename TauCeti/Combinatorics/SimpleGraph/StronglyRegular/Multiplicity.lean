/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Multiplicity
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Spectrum

import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Eigenvalue multiplicities of strongly regular graphs

A noncomplete strongly regular graph with positive common-neighbour parameter `μ` has the
three distinct adjacency eigenvalues `k > r > s`. The degree `k` has multiplicity one, and the
dimension and trace identities give explicit formulas for the multiplicities of `r` and `s`.
Their integrality restricts the possible strongly regular parameters: for instance, every
strongly regular graph with `ℓ = μ = 1` is complete. The second spectral moment gives the Frame
quotient.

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

/-- A strongly regular graph in which any two distinct vertices, adjacent or not, have exactly
one common neighbour (`ℓ = μ = 1`) is complete. -/
theorem eq_top_of_one_one (h : G.IsSRGWith n k 1 1) : G = ⊤ := by
  -- Otherwise the restricted eigenvalues are `±√(k - 1)`, and the trace identity on their
  -- multiplicities `a` and `b` gives `(a - b)² (k - 1) = k²`.
  by_contra htop
  obtain ⟨v, w, hvw, hadj⟩ := ne_top_iff_exists_not_adj.1 htop
  have hk : 1 ≤ k := h.le_of_ne_top htop
  have htrace :=
    h.adjEigenMultiplicity_srgEigenvalueR_mul_add_adjEigenMultiplicity_srgEigenvalueS_mul
      one_pos htop
  have hsum : srgEigenvalueR k 1 1 + srgEigenvalueS k 1 1 = 0 := by
    simpa using srgEigenvalueR_add_srgEigenvalueS (k := k) (ℓ := 1) (μ := 1)
  have hdiff := srgEigenvalueR_sub_srgEigenvalueS (k := k) (ℓ := 1) (μ := 1)
  have hΔ : √(srgDiscriminant k 1 1) ^ 2 = 4 * ((k : ℝ) - 1) := by
    rw [Real.sq_sqrt (srgDiscriminant_nonneg hk), srgDiscriminant_def]
    push_cast
    ring
  set a := G.adjEigenMultiplicity (srgEigenvalueR k 1 1)
  set b := G.adjEigenMultiplicity (srgEigenvalueS k 1 1)
  have hfg : ((a : ℝ) - b) * √(srgDiscriminant k 1 1) = -2 * k := by
    linear_combination 2 * htrace - ((a : ℝ) + b) * hsum - ((a : ℝ) - b) * hdiff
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

end SimpleGraph.IsSRGWith
