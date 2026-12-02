/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Multiplicity
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Spectrum

import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Eigenvalue multiplicities of strongly regular graphs

A noncomplete strongly regular graph with positive common-neighbour parameter `μ` has the
three distinct adjacency eigenvalues `k > r > s`. The degree `k` has multiplicity one, and the
dimension and trace give explicit formulas for the multiplicities of `r` and `s`. Their
integrality restricts the possible strongly regular parameters. The second spectral moment
gives the Frame quotient.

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
    have hi := (G.isHermitian_adjMatrix ℝ).eigenvalues_mem_spectrum_real
      (Fintype.equivOfCardEq (Fintype.card_fin _) i)
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, ← G.adjEigenvalues_def,
      h.spectrum_adjMatrix htop hbot] at hi
    simpa only [mem_coe, mem_insert, mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      using hi
  rw [← sum_fiberwise_of_maps_to' hmaps F]
  have hcard (θ : ℝ) :
      #{i ∈ (univ : Finset (Fin (Fintype.card V))) | G.adjEigenvalues i = θ} =
        G.adjEigenMultiplicity θ := by
    rw [G.adjEigenMultiplicity_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [sum_const, hcard, h.adjEigenMultiplicity_degree hμ htop, hrk.ne', hsk.ne', hsr.ne',
    nsmul_eq_mul, add_assoc]

include h hμ htop in
private theorem restricted_multiplicity_relations :
    f + g = (n : ℝ) - 1 ∧ f * r + g * s = -(k : ℝ) := by
  classical
  have hdim : (n : ℝ) = 1 + f + g := by
    simpa [h.card] using h.sum_adjEigenvalues_apply hμ htop (fun _ ↦ 1)
  have htrace : 0 = (k : ℝ) + f * r + g * s := by
    simpa using h.sum_adjEigenvalues_apply hμ htop id
  constructor
  · linarith only [hdim]
  · linarith only [htrace]

include h hμ htop in
/-- For a noncomplete strongly regular graph with `0 < μ`, the degree has multiplicity one.
The multiplicities of the two restricted eigenvalues satisfy the indicated formulas after
multiplication by twice the square root of the discriminant. -/
theorem adjEigenMultiplicity :
    G.adjEigenMultiplicity k = 1 ∧
      2 * f * Real.sqrt (srgDiscriminant k ℓ μ) =
        ((n : ℝ) - 1) * Real.sqrt (srgDiscriminant k ℓ μ) -
          (2 * k + ((n : ℝ) - 1) * ((ℓ : ℝ) - μ)) ∧
      2 * g * Real.sqrt (srgDiscriminant k ℓ μ) =
        ((n : ℝ) - 1) * Real.sqrt (srgDiscriminant k ℓ μ) +
          (2 * k + ((n : ℝ) - 1) * ((ℓ : ℝ) - μ)) := by
  obtain ⟨hdim, htrace⟩ := h.restricted_multiplicity_relations hμ htop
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
  obtain ⟨hdim, htrace⟩ := h.restricted_multiplicity_relations hμ htop
  have hedge : 2 * (#G.edgeFinset : ℝ) = (n : ℝ) * k := by
    exact_mod_cast h.card ▸ h.regular.two_mul_card_edgeFinset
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

end SimpleGraph.IsSRGWith
