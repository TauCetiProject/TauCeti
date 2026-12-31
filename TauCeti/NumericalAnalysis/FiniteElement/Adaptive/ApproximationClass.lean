/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.Analysis.SpecificLimits.Contraction

/-!
# Approximation classes for adaptive Lagrange elements

The approximation class measures the best error in the gradient norm with a budget of
`N` cells beyond an initial mesh. The weights `(N + 1)^s` count the initial error too.
When the initial mesh is admissible, functions representable on it already have zero
approximation cost.

The counting argument for adaptive refinement uses only lower bounds on the cost of
competitors that improve on an error threshold. It requires neither attainment of the
infimum over meshes nor finiteness of the approximation-class quasi-norm.

## References

* J. M. Cascón, C. Kreuzer, R. H. Nochetto and K. G. Siebert, *Quasi-optimal convergence rate
  for an adaptive finite element method*, SIAM J. Numer. Anal. 46 (2008), 2524–2550,
  §6.1, Lemma 6.8 and Theorem 6.9 (preprint numbering). We include budget zero and use
  Pietsch's weights as in `TauCeti.ApproximationScheme.approxNorm_top`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Finset
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {M₀ : SimplicialMesh d}
  {𝒯 : Set (SimplicialMesh d)} {k : ℕ} {s : ℝ} {u : W1p0 volume Ω 2}

/-- The approximation-class quasi-norm for degree `k` Lagrange elements. The budget is the
number of additional cells beyond `M₀`. A budget admitting no mesh has best error `∞`. -/
def approxClassNorm (M₀ : SimplicialMesh d) (𝒯 : Set (SimplicialMesh d)) (k : ℕ) (s : ℝ)
    (u : W1p0 volume Ω 2) : ℝ≥0∞ :=
  ⨆ N : ℕ, ((N : ℝ≥0∞) + 1) ^ s *
    ⨅ (M ∈ 𝒯) (_ : M.numCells ≤ M₀.numCells + N) (v ∈ M.lagrangeSubmoduleW1p0 k Ω 2),
      ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ₑ

theorem approxClassNorm_def :
    M₀.approxClassNorm 𝒯 k s u = ⨆ N : ℕ, ((N : ℝ≥0∞) + 1) ^ s *
      ⨅ (M ∈ 𝒯) (_ : M.numCells ≤ M₀.numCells + N) (v ∈ M.lagrangeSubmoduleW1p0 k Ω 2),
        ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ₑ :=
  (rfl)

/-- A uniform bound on the weighted best errors characterizes the approximation class. -/
theorem approxClassNorm_le_iff {A : ℝ≥0∞} :
    M₀.approxClassNorm 𝒯 k s u ≤ A ↔ ∀ N : ℕ, ((N : ℝ≥0∞) + 1) ^ s *
      (⨅ (M ∈ 𝒯) (_ : M.numCells ≤ M₀.numCells + N) (v ∈ M.lagrangeSubmoduleW1p0 k Ω 2),
        ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ₑ) ≤ A := by
  rw [approxClassNorm_def, iSup_le_iff]

/-- If every approximation within a budget has error at least `ε`, the weighted threshold
is a lower bound on the approximation-class quasi-norm. -/
theorem add_one_rpow_mul_le_approxClassNorm {N : ℕ} {ε : ℝ≥0∞}
    (h : ∀ M ∈ 𝒯, M.numCells ≤ M₀.numCells + N → ∀ v ∈ M.lagrangeSubmoduleW1p0 k Ω 2,
      ε ≤ ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ₑ) :
    ((N : ℝ≥0∞) + 1) ^ s * ε ≤ M₀.approxClassNorm 𝒯 k s u := by
  rw [approxClassNorm_def]
  refine le_iSup_of_le N (mul_le_mul_right ?_ _)
  exact le_iInf₂ fun M hM ↦ le_iInf fun hN ↦ le_iInf₂ (h M hM hN)

/-- A strict bound on the approximation cost yields an actual mesh and approximant. -/
theorem exists_enorm_gradient_sub_lt_of_approxClassNorm_lt {N : ℕ} {ε : ℝ≥0∞}
    (h : M₀.approxClassNorm 𝒯 k s u < ((N : ℝ≥0∞) + 1) ^ s * ε) :
    ∃ M ∈ 𝒯, M.numCells ≤ M₀.numCells + N ∧ ∃ v ∈ M.lagrangeSubmoduleW1p0 k Ω 2,
      ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ₑ < ε := by
  by_contra! hn
  exact h.not_ge (add_one_rpow_mul_le_approxClassNorm hn)

@[simp]
theorem approxClassNorm_empty : M₀.approxClassNorm ∅ k s u = ∞ := by
  apply top_unique
  simpa using add_one_rpow_mul_le_approxClassNorm (𝒯 := ∅) (M₀ := M₀) (k := k) (s := s)
    (u := u) (N := 0) (ε := ∞) (by simp)

/-- An exact representation at zero additional cost suffices for every budget. -/
theorem approxClassNorm_eq_zero_of_mem {M : SimplicialMesh d} (hM : M ∈ 𝒯)
    (hsize : M.numCells ≤ M₀.numCells) (hu : u ∈ M.lagrangeSubmoduleW1p0 k Ω 2) :
    M₀.approxClassNorm 𝒯 k s u = 0 := by
  refine nonpos_iff_eq_zero.mp (approxClassNorm_le_iff.mpr fun N ↦ ?_)
  have hN := hsize.trans (Nat.le_add_right M₀.numCells N)
  refine le_trans (mul_le_mul_right (iInf₂_le_of_le M hM (iInf_le_of_le hN
    (iInf₂_le_of_le u hu le_rfl))) _) ?_
  simp

/-! ## Counting marked cells -/

/-- **Cost of one marking step.** Suppose that any competitor with error below `ε` pays for
a nonempty set of cells carrying at least `b` of the squared indicators, and `marked` has
cardinality within a factor `c` of minimal for this bulk criterion. Then the approximation
class controls the number of marked cells at scale `ε`.

For Dörfler marking, `η` lists the squared indicators and `b = θ ^ 2 * ∑ i, η i`. The
comparison premise is needed only for strict improvement, so also applies at `ε = 0`. -/
theorem card_add_one_rpow_mul_le_mul_approxClassNorm (hs : 0 ≤ s)
    {ι : Type*} {marked : Finset ι} {η : ι → ℝ} {b : ℝ} {c : ℕ} {ε : ℝ≥0∞}
    (hmin : ∀ S : Finset ι, b ≤ ∑ i ∈ S, η i → marked.card ≤ c * S.card)
    (hcomp : ∀ M ∈ 𝒯, ∀ v ∈ M.lagrangeSubmoduleW1p0 k Ω 2,
      ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ₑ < ε →
      ∃ S : Finset ι, S.Nonempty ∧ b ≤ ∑ i ∈ S, η i ∧ S.card ≤ M.numCells - M₀.numCells) :
    ((marked.card : ℝ≥0∞) + 1) ^ s * ε ≤
      ((c : ℝ≥0∞) + 1) ^ s * M₀.approxClassNorm 𝒯 k s u := by
  -- Choose a budget too small to pay for any such set, including when nothing is marked.
  let N := marked.card / (c + 1)
  have hcost : ((N : ℝ≥0∞) + 1) ^ s * ε ≤ M₀.approxClassNorm 𝒯 k s u := by
    apply add_one_rpow_mul_le_approxClassNorm
    intro M hM hN v hv
    by_contra! hlt
    obtain ⟨S, hS, hb, hcard⟩ := hcomp M hM v hv hlt
    have hlt' : marked.card < (c + 1) * S.card := by
      rw [add_mul, one_mul]
      exact lt_of_le_of_lt (hmin S hb) (Nat.lt_add_of_pos_right (card_pos.mpr hS))
    have hle := hcard.trans (Nat.sub_le_iff_le_add'.mpr hN)
    exact hlt'.not_ge ((Nat.mul_le_mul_left _ hle).trans (Nat.mul_div_le _ _))
  have hround : (marked.card : ℝ≥0∞) + 1 ≤ ((c : ℝ≥0∞) + 1) * (N + 1) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_mul_div_succ marked.card (Nat.succ_pos c))
  refine le_trans (mul_le_mul_left (ENNReal.rpow_le_rpow hround hs) _) ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs, mul_assoc]
  exact mul_le_mul_right hcost _

/-- **Adaptive counting estimate.** Suppose a sequence of error thresholds contracts by
`ρ < 1`. Let `F n` be a family of admissible refinements of the current mesh. Every competitor
must admit an overlay in `F n` preserving its trial space at no greater additional cost.
Whenever a trial function on such a refinement beats the threshold, the additional cells
must pay for a nonempty Dörfler set.

Under quasi-minimal marking and the cumulative closure estimate, the thresholds decay at
the approximation-class rate in the number of added cells. The constant is uniform in the
meshes, the function, the indicators and the thresholds. For the Poisson problem the
threshold is a fixed small multiple of the square root of the contracting quasi-error. -/
theorem exists_le_mul_approxClassNorm_of_contraction (hs : 0 < s) {ρ : ℝ≥0∞} (hρ : ρ < 1)
    (cMark cRef : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
      (T : ℕ → SimplicialMesh d) (𝒯 : Set (SimplicialMesh d))
      (F : ℕ → Set (SimplicialMesh d)) (k : ℕ) (u : W1p0 volume Ω 2)
      (ε : ℕ → ℝ≥0∞) (η : (n : ℕ) → Fin (T n).numCells → ℝ) (θ : ℝ)
      (marked : (n : ℕ) → Finset (Fin (T n).numCells)),
      (∀ n, ε (n + 1) ≤ ρ * ε n) →
      (∀ n, ∀ M ∈ 𝒯, ∃ M' ∈ F n, M.lagrangeSubmoduleW1p0 k Ω 2 ≤
        M'.lagrangeSubmoduleW1p0 k Ω 2 ∧
        M'.numCells + (T 0).numCells ≤ (T n).numCells + M.numCells) →
      (∀ n, ∀ M ∈ F n, ∀ v ∈ M.lagrangeSubmoduleW1p0 k Ω 2,
        ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ₑ < ε n →
        ∃ S : Finset (Fin (T n).numCells), S.Nonempty ∧
          θ ^ 2 * ∑ i, η n i ≤ ∑ i ∈ S, η n i ∧ S.card ≤ M.numCells - (T n).numCells) →
      (∀ n (S : Finset (Fin (T n).numCells)), θ ^ 2 * ∑ i, η n i ≤ ∑ i ∈ S, η n i →
        (marked n).card ≤ cMark * S.card) →
      (∀ n, (T (n + 1)).numCells ≤ (T 0).numCells +
        cRef * ∑ i ∈ range (n + 1), (marked i).card) →
      ∀ n, ε n ≤ C * (T 0).approxClassNorm 𝒯 k s u *
        ((((T n).numCells - (T 0).numCells : ℕ) : ℝ≥0∞) + 1) ^ (-s) := by
  let K := ((1 - ρ ^ s⁻¹)⁻¹) ^ s
  refine ⟨((cRef : ℝ≥0∞) + 1) ^ s * K * ((cMark : ℝ≥0∞) + 1) ^ s, ?_, ?_⟩
  · have hpos := tsub_pos_of_lt (ENNReal.rpow_lt_one hρ (inv_pos.mpr hs))
    have hinv := ENNReal.inv_ne_top.mpr hpos.ne'
    unfold K
    finiteness
  intro d Ω T 𝒯 F k u ε η θ marked hε hover hbulk hmin hclose n
  let w (i : ℕ) := ((marked i).card : ℝ≥0∞) + 1
  have hw (i : ℕ) : w i ^ s * ε i ≤
      ((cMark : ℝ≥0∞) + 1) ^ s * (T 0).approxClassNorm 𝒯 k s u := by
    apply card_add_one_rpow_mul_le_mul_approxClassNorm hs.le (hmin i)
    intro M hM v hv hlt
    obtain ⟨M', hM', hle, hsize⟩ := hover i M hM
    obtain ⟨S, hS, hb, hc⟩ := hbulk i M' hM' v (hle hv) hlt
    exact ⟨S, hS, hb, by omega⟩
  have hsize : (T n).numCells - (T 0).numCells ≤ cRef * ∑ i ∈ range n, (marked i).card := by
    cases n with
    | zero => simp
    | succ n => exact Nat.sub_le_iff_le_add'.mpr (hclose n)
  let m := (((T n).numCells - (T 0).numCells : ℕ) : ℝ≥0∞) + 1
  have hm : m ≤ ((cRef : ℝ≥0∞) + 1) * ∑ i ∈ range (n + 1), w i := by
    have hcast : (((T n).numCells - (T 0).numCells : ℕ) : ℝ≥0∞) ≤
        cRef * ∑ i ∈ range n, ((marked i).card : ℝ≥0∞) := by exact_mod_cast hsize
    rw [add_mul, one_mul, sum_range_succ]
    refine add_le_add (hcast.trans (mul_le_mul_right ?_ _)) ?_
    · exact le_add_right (sum_le_sum fun i _ ↦ le_self_add)
    · exact le_add_left (le_add_left le_rfl)
  rw [ENNReal.rpow_neg, ← div_eq_mul_inv]
  refine (ENNReal.le_div_iff_mul_le (.inl ?_) (.inl ?_)).mpr ?_
  · exact (ENNReal.rpow_pos_of_nonneg (by positivity) hs.le).ne'
  · finiteness
  rw [mul_comm (ε n)]
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow hm hs.le) _).trans ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hs.le, mul_assoc]
  exact mul_le_mul_right (ENNReal.sum_range_rpow_mul_le_of_le_mul hs hε hw n) _

end TauCeti.SimplicialMesh
