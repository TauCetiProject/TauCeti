/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# The Laplacian spectrum of the path

The Laplacian of the path `Pₙ = pathGraph n` has the `n` simple eigenvalues `2 - 2 cos (π j / n)`,
`j = 0, …, n - 1` (Brouwer–Haemers, *Spectra of Graphs*, §1.4.4, p. 9).

For `j < n` the vector `x ↦ cos (π j (2x + 1) / (2n))` is an eigenvector of
`(pathGraph n).lapMatrix ℝ` with eigenvalue `2 - 2 cos (π j / n)`. At an interior vertex this is
the product formula `cos (a - b) + cos (a + b) = 2 cos a cos b`. At the two ends the same
identity applies to the vector extended by reflection, since its values at `-1` and `0` agree, and
so do its values at `n - 1` and `n`. These `n` eigenvalues are distinct, because `cos` is injective
on `[0, π]`. A multiset without repetitions whose elements are all roots of the characteristic
polynomial, and which has as many elements as the vertex count, is the whole Laplacian spectrum.

## Main results

- `TauCeti.pathCosVec` : the `j`-th cosine vector of `pathGraph n`.
- `SimpleGraph.lapMatrix_pathGraph_mulVec_pathCosVec` : the cosine vectors are eigenvectors.
- `SimpleGraph.lapSpectrum_pathGraph` : `L(Pₙ)` has spectrum `{2 - 2 cos (π j / n) | j < n}`.
- `SimpleGraph.algebraicConnectivity_pathGraph` : `a(Pₙ) = 2 - 2 cos (π / n)` for `n ≥ 2`.
- `SimpleGraph.ncard_isWeakNodalDomain_pathCosVec_one` : the Fiedler vector `pathCosVec n 1` has exactly two weak nodal domains, attaining the bound of LaplacianEigenvaluesOfGraphs 6.3 at `k = 2`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4.
* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Math. J. 23 (1973), 298–305.
* M. Fiedler, *A property of eigenvectors of nonnegative symmetric matrices and its application to graph theory*, Czechoslovak Math. J. 25 (1975), 619–633.
-/

public section

open Finset Matrix Real

namespace TauCeti

/-- The `j`-th cosine vector of the path on `n` vertices, `x ↦ cos (π j (2x + 1) / (2n))`. -/
noncomputable def pathCosVec (n j : ℕ) (x : Fin n) : ℝ :=
  cos (π * j / (2 * n) * (2 * x + 1))

/-- Evaluation of `pathCosVec n j` at vertex `x`. -/
@[simp]
theorem pathCosVec_apply (n j : ℕ) (x : Fin n) :
    pathCosVec n j x = cos (π * j / (2 * n) * (2 * x + 1)) := by
  rfl

/-- For `j < n`, the cosine vector `pathCosVec n j` is nonzero: its value at vertex `0` is
`cos (π j / (2n)) > 0`. -/
theorem pathCosVec_ne_zero {n j : ℕ} (hj : j < n) : pathCosVec n j ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, Nat.zero_lt_of_lt hj⟩
  simp only [pathCosVec, Nat.cast_zero, mul_zero, zero_add, mul_one,
    Pi.zero_apply] at h0
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hlt : π * j / (2 * n) < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (j : ℝ) < n := by exact_mod_cast hj
    nlinarith [pi_pos]
  have hpos : 0 < cos (π * j / (2 * n)) :=
    cos_pos_of_mem_Ioo ⟨by linarith [show 0 ≤ π * j / (2 * n) by positivity, pi_pos], hlt⟩
  linarith

end TauCeti

namespace SimpleGraph

open TauCeti

private lemma cos_three_term_recurrence (α t : ℝ) :
    2 * cos (α * (2 * t + 1)) - cos (α * (2 * (t - 1) + 1)) - cos (α * (2 * (t + 1) + 1)) =
      (2 - 2 * cos (2 * α)) * cos (α * (2 * t + 1)) := by
  have h := Real.two_mul_cos_mul_cos (α * (2 * t + 1)) (2 * α)
  rw [show α * (2 * t + 1) - 2 * α = α * (2 * (t - 1) + 1) by ring,
    show α * (2 * t + 1) + 2 * α = α * (2 * (t + 1) + 1) by ring] at h
  linarith

private lemma cos_reflect_left (α : ℝ) :
    cos (α * (2 * (-1 : ℝ) + 1)) = cos (α * (2 * (0 : ℝ) + 1)) := by
  rw [show α * (2 * (-1 : ℝ) + 1) = -(α * (2 * (0 : ℝ) + 1)) by ring, cos_neg]

private lemma cos_reflect_right {n : ℕ} (hn : (n : ℝ) ≠ 0) (j : ℕ) :
    cos (π * j / (2 * n) * (2 * (n : ℝ) + 1)) =
      cos (π * j / (2 * n) * (2 * ((n : ℝ) - 1) + 1)) := by
  set α := π * j / (2 * n) with hα
  have hπ : α * (2 * n) = j * π := by rw [hα]; field_simp
  have e1 : α * (2 * (n : ℝ) + 1) = j * π + α := by linarith
  have e2 : α * (2 * ((n : ℝ) - 1) + 1) = j * π - α := by linarith
  simp only [e1, e2, cos_add, cos_sub, sin_nat_mul_pi]
  ring

/-- **The cosine vectors are eigenvectors of the Laplacian of the path**: for every `j`, the
vector `pathCosVec n j` satisfies `L(Pₙ) v = (2 - 2 cos (π j / n)) v`; it is nonzero for `j < n`
(`TauCeti.pathCosVec_ne_zero`). -/
theorem lapMatrix_pathGraph_mulVec_pathCosVec (n j : ℕ) :
    (pathGraph n).lapMatrix ℝ *ᵥ pathCosVec n j =
      (2 - 2 * cos (π * j / n)) • pathCosVec n j := by
  ext x
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt x.isLt).ne'
  set α := π * j / (2 * n) with hα
  have h2α : π * j / n = 2 * α := by rw [hα]; field_simp
  have hrec := cos_three_term_recurrence α
  have hleft := cos_reflect_left α
  have hright : cos (α * (2 * (n : ℝ) + 1)) = cos (α * (2 * ((n : ℝ) - 1) + 1)) :=
    cos_reflect_right hn j
  rw [lapMatrix_mulVec_apply, degree_pathGraph, sum_neighborFinset_pathGraph, Pi.smul_apply,
    smul_eq_mul, pathCosVec_apply, h2α, ← hα]
  have hx := x.isLt
  split_ifs with h0 h1 <;> (try simp only [pathCosVec_apply, ← hα]) <;> push_cast
  · -- Interior vertex: `0 < x` and `x + 1 < n`.
    rw [Nat.cast_sub (by omega)]; push_cast
    linarith [hrec x]
  · -- Right endpoint: `0 < x` and `x = n - 1`.
    have hxn : (x : ℝ) = n - 1 := by
      rw [show (n : ℝ) = ((x : ℕ) + 1 : ℕ) by norm_cast; omega]; push_cast; ring
    rw [Nat.cast_sub (by omega)]; push_cast
    have := hrec x
    rw [show (x : ℝ) + 1 = n by linarith, hright, ← hxn] at this
    linarith
  · -- Left endpoint: `x = 0` and `1 < n`.
    have hx0 : (x : ℝ) = 0 := by norm_cast; omega
    have := hrec x
    rw [hx0, zero_sub, hleft] at this
    rw [hx0]
    linarith
  · -- Isolated vertex: `x = 0` and `n = 1`.
    have hx0 : (x : ℝ) = 0 := by norm_cast; omega
    have hn1 : (n : ℝ) = 1 := by norm_cast; omega
    have := hrec x
    have hf1 : cos (α * (2 * (1 : ℝ) + 1)) = cos (α * (2 * (0 : ℝ) + 1)) := by
      simpa [hn1] using hright
    rw [hx0, zero_sub, zero_add, hleft, hf1] at this
    rw [hx0]
    linarith

/-- **The Laplacian spectrum of the path** (Brouwer–Haemers, §1.4.4): `L(Pₙ)` has the `n`
simple eigenvalues `2 - 2 cos (π j / n)` for `j = 0, …, n - 1`. -/
theorem lapSpectrum_pathGraph (n : ℕ) :
    (pathGraph n).lapSpectrum =
      (Multiset.range n).map fun j : ℕ ↦ 2 - 2 * cos (π * j / n) := by
  set g : ℕ → ℝ := fun j ↦ 2 - 2 * cos (π * j / n) with hg
  have hmem {j : ℕ} (hj : j < n) : g j ∈ (pathGraph n).lapSpectrum := by
    rw [mem_lapSpectrum_iff]
    exact mem_spectrum_iff_exists_mulVec_eq_smul.2
      ⟨pathCosVec n j, pathCosVec_ne_zero hj, lapMatrix_pathGraph_mulVec_pathCosVec n j⟩
  have hinj : ∀ a ∈ Multiset.range n, ∀ b ∈ Multiset.range n, g a = g b → a = b := by
    intro a ha b hb hab
    rw [Multiset.mem_range] at ha hb
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt ha
    have hI {k : ℕ} (hk : k < n) : π * k / n ∈ Set.Icc 0 π := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn]
      have : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      nlinarith [pi_pos]
    have hc : cos (π * a / n) = cos (π * b / n) := by
      simp only [hg] at hab; linarith
    have := injOn_cos (hI ha) (hI hb) hc
    rw [div_left_inj₀ hn.ne', mul_right_inj' pi_pos.ne'] at this
    exact_mod_cast this
  have hnodup : ((Multiset.range n).map g).Nodup := (Multiset.nodup_range n).map_on hinj
  symm
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnodup).2 ?_) (by simp)
  intro μ hμ
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hμ
  exact hmem (Multiset.mem_range.1 hj)

/-- **A weak nodal domain of `ψ`** (LaplacianEigenvaluesOfGraphs 6.3): a set of vertices
maximal among those that induce a connected subgraph and on which `ψ` takes no two values of
opposite strict signs. -/
def IsWeakNodalDomain {V : Type*} (G : SimpleGraph V) (ψ : V → ℝ) (D : Set V) : Prop :=
  Maximal (fun D : Set V => (G.induce D).Connected ∧ ∀ x ∈ D, ∀ y ∈ D, 0 ≤ ψ x * ψ y) D

private lemma pathCosVec_one_eq {n : ℕ} (x : Fin n) :
    pathCosVec n 1 x = cos (π * (2 * (x : ℕ) + 1) / (2 * n)) := by
  rw [pathCosVec_apply]
  congr 1
  push_cast
  rw [div_mul_eq_mul_div, mul_one]

private lemma pathCosVec_one_angle_lt_pi {n : ℕ} (hn : 0 < n) (x : Fin n) :
    π * (2 * (x : ℕ) + 1) / (2 * n) < π := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by linarith [hn0] : (0 : ℝ) < 2 * n)]
  have hlt : ((2 * (x : ℕ) + 1 : ℕ) : ℝ) < 2 * n := by
    have := x.isLt
    exact_mod_cast (by omega)
  have h := mul_lt_mul_of_pos_left hlt pi_pos
  push_cast at h
  linarith [h]

private lemma pathCosVec_one_pos {n : ℕ} {x : Fin n} (hx : 2 * (x : ℕ) + 1 < n) :
    0 < pathCosVec n 1 x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
  rw [pathCosVec_one_eq]
  apply cos_pos_of_mem_Ioo
  refine ⟨?_, ?_⟩
  · have hpos : 0 < π * (2 * (x : ℕ) + 1) / (2 * n) := by
      apply div_pos _ (by linarith [hn])
      apply mul_pos pi_pos
      exact_mod_cast Nat.succ_pos _
    linarith [pi_pos]
  · rw [div_lt_iff₀ (by linarith [hn] : (0 : ℝ) < 2 * n)]
    have hlt : ((2 * (x : ℕ) + 1 : ℕ) : ℝ) < n := by exact_mod_cast hx
    have h := mul_lt_mul_of_pos_left hlt pi_pos
    push_cast at h
    nlinarith [h]

private lemma pathCosVec_one_neg {n : ℕ} {x : Fin n} (hx : n < 2 * (x : ℕ) + 1) :
    pathCosVec n 1 x < 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
  rw [pathCosVec_one_eq]
  have hθ1 : π / 2 < π * (2 * (x : ℕ) + 1) / (2 * n) := by
    rw [lt_div_iff₀ (by linarith [hn] : (0 : ℝ) < 2 * n)]
    have hgt : (n : ℝ) < ((2 * (x : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast hx
    have h := mul_lt_mul_of_pos_left hgt pi_pos
    push_cast at h
    nlinarith [h]
  have hθ2 : π * (2 * (x : ℕ) + 1) / (2 * n) < π :=
    pathCosVec_one_angle_lt_pi (Nat.zero_lt_of_lt x.isLt) x
  have h := cos_pos_of_mem_Ioo (x := π - π * (2 * (x : ℕ) + 1) / (2 * n))
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [Real.cos_pi_sub] at h
  linarith

private lemma pathCosVec_one_eq_zero {n : ℕ} {x : Fin n} (hx : 2 * (x : ℕ) + 1 = n) :
    pathCosVec n 1 x = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
  rw [pathCosVec_one_eq]
  have hθ : π * (2 * (x : ℕ) + 1) / (2 * n) = π / 2 := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) (ne_of_gt hn))]
    have hcast : (2 * (x : ℝ) + 1) = n := by exact_mod_cast hx
    rw [hcast]
    ring
  rw [hθ, Real.cos_pi_div_two]

private lemma pathCosVec_one_nonneg {n : ℕ} {x : Fin n} (hx : 2 * (x : ℕ) + 1 ≤ n) :
    0 ≤ pathCosVec n 1 x := by
  rcases lt_or_eq_of_le hx with h | h
  · exact (pathCosVec_one_pos h).le
  · rw [pathCosVec_one_eq_zero h]

private lemma pathCosVec_one_nonpos {n : ℕ} {x : Fin n} (hx : n ≤ 2 * (x : ℕ) + 1) :
    pathCosVec n 1 x ≤ 0 := by
  rcases lt_or_eq_of_le hx with h | h
  · exact (pathCosVec_one_neg h).le
  · rw [pathCosVec_one_eq_zero h.symm]

private lemma reachable_induce_pathGraph {n : ℕ} {D : Set (Fin n)} {a : Fin n} (ha : a ∈ D) :
    ∀ (m : ℕ) (ham : (a : ℕ) ≤ m), ∀ (hm : m < n)
      (hseg : ∀ k : ℕ, (a : ℕ) ≤ k → k ≤ m → ∀ hk : k < n, (⟨k, hk⟩ : Fin n) ∈ D),
      ((pathGraph n).induce D).Reachable ⟨a, ha⟩ ⟨⟨m, hm⟩, hseg m ham le_rfl hm⟩ := by
  intro m ham
  induction m, ham using Nat.le_induction with
  | base =>
    intro hm hseg
    exact ⟨Walk.nil⟩
  | succ m ham ih =>
    intro hm hseg
    have hm' : m < n := by omega
    have hstep := ih hm' (fun k hk1 hk2 hk ↦ hseg k hk1 (by omega) hk)
    have hadj : ((pathGraph n).induce D).Adj
        ⟨⟨m, hm'⟩, hseg m ham (Nat.le_succ m) hm'⟩
        ⟨⟨m + 1, hm⟩, hseg (m + 1) (ham.trans (Nat.le_succ m)) le_rfl hm⟩ := by
      show (pathGraph n).Adj ⟨m, hm'⟩ ⟨m + 1, hm⟩
      rw [pathGraph_adj]
      exact Or.inl (by simp)
    exact hstep.trans hadj.reachable

private lemma connected_induce_pathGraph_nonneg {n : ℕ} (hn : 2 ≤ n) :
    ((pathGraph n).induce {x : Fin n | 2 * (x : ℕ) + 1 ≤ n}).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨⟨0, by omega⟩, by simp only [Set.mem_ofPred_eq, Fin.val_mk]; omega⟩, ?_⟩
  intro w
  have hw2 : 2 * (w.1 : ℕ) + 1 ≤ n := w.2
  exact reachable_induce_pathGraph (a := ⟨0, by omega⟩)
    (by simp only [Set.mem_ofPred_eq, Fin.val_mk]; omega) (w.1 : ℕ) (Nat.zero_le _) w.1.isLt
    (fun k _ hk2 _ ↦ by simp only [Set.mem_ofPred_eq, Fin.val_mk]; omega)

private lemma connected_induce_pathGraph_nonpos {n : ℕ} (hn : 2 ≤ n) :
    ((pathGraph n).induce {x : Fin n | n ≤ 2 * (x : ℕ) + 1}).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨⟨n - 1, by omega⟩, by simp only [Set.mem_ofPred_eq, Fin.val_mk]; omega⟩, ?_⟩
  intro w
  have hw2 : n ≤ 2 * (w.1 : ℕ) + 1 := w.2
  exact (reachable_induce_pathGraph (a := w.1) w.2 (n - 1) (by
    have := w.1.isLt
    omega) (by omega)
    (fun k hk1 _ _ ↦ by simp only [Set.mem_ofPred_eq, Fin.val_mk]; omega)).symm

private lemma isWeakNodalDomain_pathCosVec_one_nonneg {n : ℕ} (hn : 2 ≤ n) :
    IsWeakNodalDomain (pathGraph n) (pathCosVec n 1) {x : Fin n | 2 * (x : ℕ) + 1 ≤ n} := by
  refine ⟨⟨connected_induce_pathGraph_nonneg hn, ?_⟩, ?_⟩
  · intro x hx y hy
    exact mul_nonneg (pathCosVec_one_nonneg hx) (pathCosVec_one_nonneg hy)
  · intro E hE hDE y hy
    simp only [Set.mem_ofPred_eq]
    by_contra hc
    push Not at hc
    have h0E : (⟨0, by omega⟩ : Fin n) ∈ E :=
      hDE (by simp only [Set.mem_ofPred_eq, Fin.val_mk]; omega)
    have h := hE.2 _ h0E _ hy
    have h0pos : 0 < pathCosVec n 1 ⟨0, by omega⟩ :=
      pathCosVec_one_pos (by simp only [Fin.val_mk]; omega)
    have hyneg : pathCosVec n 1 y < 0 := pathCosVec_one_neg hc
    have := mul_neg_of_pos_of_neg h0pos hyneg
    linarith

private lemma isWeakNodalDomain_pathCosVec_one_nonpos {n : ℕ} (hn : 2 ≤ n) :
    IsWeakNodalDomain (pathGraph n) (pathCosVec n 1) {x : Fin n | n ≤ 2 * (x : ℕ) + 1} := by
  refine ⟨⟨connected_induce_pathGraph_nonpos hn, ?_⟩, ?_⟩
  · intro x hx y hy
    exact mul_nonneg_of_nonpos_of_nonpos (pathCosVec_one_nonpos hx)
      (pathCosVec_one_nonpos hy)
  · intro E hE hDE y hy
    simp only [Set.mem_ofPred_eq]
    by_contra hc
    push Not at hc
    have htE : (⟨n - 1, by omega⟩ : Fin n) ∈ E :=
      hDE (by simp only [Set.mem_ofPred_eq, Fin.val_mk]; omega)
    have h := hE.2 _ htE _ hy
    have htneg : pathCosVec n 1 ⟨n - 1, by omega⟩ < 0 :=
      pathCosVec_one_neg (by simp only [Fin.val_mk]; omega)
    have hypos : 0 < pathCosVec n 1 y := pathCosVec_one_pos hc
    have := mul_neg_of_neg_of_pos htneg hypos
    linarith

/-- **The weak nodal domains of the Fiedler vector of the path**: for `n ≥ 2`, the weak nodal
domains of `pathCosVec n 1` are exactly the initial segment `{x | 2x + 1 ≤ n}`, where the
vector is nonnegative, and the final segment `{x | n ≤ 2x + 1}`, where it is nonpositive. At
odd `n` the middle vertex, where the vector vanishes, lies in both. -/
theorem isWeakNodalDomain_pathCosVec_one {n : ℕ} (hn : 2 ≤ n) (D : Set (Fin n)) :
    IsWeakNodalDomain (pathGraph n) (pathCosVec n 1) D ↔
      D = {x : Fin n | 2 * (x : ℕ) + 1 ≤ n} ∨ D = {x : Fin n | n ≤ 2 * (x : ℕ) + 1} := by
  constructor
  · intro hD
    by_cases hpos : ∃ x ∈ D, 0 < pathCosVec n 1 x
    · left
      obtain ⟨x, hxD, hxpos⟩ := hpos
      have hsub : D ⊆ {x : Fin n | 2 * (x : ℕ) + 1 ≤ n} := by
        intro y hy
        simp only [Set.mem_ofPred_eq]
        have h := hD.1.2 x hxD y hy
        have hy0 : 0 ≤ pathCosVec n 1 y := by
          by_contra hc
          push Not at hc
          have := mul_neg_of_pos_of_neg hxpos hc
          linarith
        by_contra hc
        push Not at hc
        exact absurd (pathCosVec_one_neg hc) (not_lt.2 hy0)
      exact Set.Subset.antisymm hsub (hD.2 (isWeakNodalDomain_pathCosVec_one_nonneg hn).1 hsub)
    · right
      push Not at hpos
      have hsub : D ⊆ {x : Fin n | n ≤ 2 * (x : ℕ) + 1} := by
        intro y hy
        simp only [Set.mem_ofPred_eq]
        by_contra hc
        push Not at hc
        exact absurd (pathCosVec_one_pos hc) (not_lt.2 (hpos y hy))
      exact Set.Subset.antisymm hsub (hD.2 (isWeakNodalDomain_pathCosVec_one_nonpos hn).1 hsub)
  · rintro (rfl | rfl)
    · exact isWeakNodalDomain_pathCosVec_one_nonneg hn
    · exact isWeakNodalDomain_pathCosVec_one_nonpos hn

/-- **The Fiedler vector of the path has exactly two weak nodal domains** (the `k = 2` check
of LaplacianEigenvaluesOfGraphs 6.3). -/
theorem ncard_isWeakNodalDomain_pathCosVec_one {n : ℕ} (hn : 2 ≤ n) :
    {D | IsWeakNodalDomain (pathGraph n) (pathCosVec n 1) D}.ncard = 2 := by
  have hset : {D | IsWeakNodalDomain (pathGraph n) (pathCosVec n 1) D}
      = {{x : Fin n | 2 * (x : ℕ) + 1 ≤ n}, {x : Fin n | n ≤ 2 * (x : ℕ) + 1}} := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact isWeakNodalDomain_pathCosVec_one hn D
  rw [hset]
  apply Set.ncard_pair
  intro hEq
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ {x : Fin n | 2 * (x : ℕ) + 1 ≤ n} := by
    simp only [Set.mem_ofPred_eq, Fin.val_mk]
    omega
  rw [hEq] at h0
  simp only [Set.mem_ofPred_eq, Fin.val_mk] at h0
  omega

/-- The path Laplacian values `2 - 2 cos (π j / n)` are strictly increasing in
`j < n`, since `cos` is strictly antitone on `[0, π]`. -/
private lemma lapPathValue_strictMono {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a < b) :
    2 - 2 * cos (π * a / n) < 2 - 2 * cos (π * b / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt ha
  have hI : ∀ k : ℕ, k < n → π * k / n ∈ Set.Icc 0 π := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn0]
    have : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    exact mul_le_mul_of_nonneg_left this pi_pos.le
  have hangle : π * a / n < π * b / n := by
    rw [div_lt_div_right hn0]
    have : (a : ℝ) < b := by exact_mod_cast hab
    exact mul_lt_mul_of_pos_left this pi_pos
  have hcos := Real.strictAntiOn_cos (hI a ha) (hI b hb) hangle
  linarith

/-- Only the index `0` has path Laplacian value strictly below the value at
index `1`. -/
private lemma filter_range_lapPathValue_lt_one {n : ℕ} (hn : 2 ≤ n) :
    (Multiset.range n).filter
        ((· < 2 - 2 * cos (π / n)) ∘ fun j ↦ 2 - 2 * cos (π * j / n)) = {0} := by
  have hg1 : (2 - 2 * cos (π * (1 : ℕ) / n) : ℝ) = 2 - 2 * cos (π / n) := by simp
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset ((Multiset.nodup_range n).filter _)]
    intro j hj
    simp only [Multiset.mem_filter, Multiset.mem_range, Function.comp_apply] at hj
    have hj1 : j < 1 := by
      by_contra hc
      push Not at hc
      rcases eq_or_lt_of_le hc with rfl | h
      · exact absurd hj.2 (by rw [hg1]; exact lt_irrefl _)
      · have hlt := lapPathValue_strictMono (n := n) (by omega) hj.1 h
        rw [hg1] at hlt
        exact absurd hlt (not_lt.2 hj.2.le)
    simp [Nat.lt_one_iff.1 hj1]
  · simp only [Multiset.card_singleton]
    exact Multiset.one_le_card_iff_nonempty.2 ⟨0, by
      simp only [Multiset.mem_filter, Multiset.mem_range, Function.comp_apply]
      refine ⟨by omega, ?_⟩
      have hlt := lapPathValue_strictMono (n := n) (by omega) (by omega) (by norm_num)
      rw [hg1] at hlt
      simpa using hlt⟩

/-- Counting eigenvalues below a threshold as a `Finset.filter` agrees with
counting them in the mapped multiset of eigenvalues. -/
private lemma card_filter_lapEigenvalues_eq_card_filter_map {n : ℕ} (c : ℝ) :
    #{i | (pathGraph n).lapEigenvalues i < c}
      = ((Finset.univ.val.map (pathGraph n).lapEigenvalues).filter (· < c)).card := by
  show ((Finset.univ.filter (fun i ↦ (pathGraph n).lapEigenvalues i < c)).val).card = _
  rw [Finset.filter_val, Multiset.filter_map, Multiset.card_map]
  congr 1
  congr 1
  funext i
  rfl

private lemma card_filter_lapEigenvalues_pathGraph_lt {n : ℕ} (hn : 2 ≤ n) :
    #{i | (pathGraph n).lapEigenvalues i < 2 - 2 * cos (π / n)} = 1 := by
  have hcount : ((Multiset.range n).map fun j ↦ 2 - 2 * cos (π * j / n)).filter
      (· < 2 - 2 * cos (π / n)) = {2 - 2 * cos (π * (0 : ℕ) / n)} := by
    rw [Multiset.filter_map, filter_range_lapPathValue_lt_one hn, Multiset.map_singleton]
  calc #{i | (pathGraph n).lapEigenvalues i < 2 - 2 * cos (π / n)}
      = ((Finset.univ.val.map (pathGraph n).lapEigenvalues).filter
          (· < 2 - 2 * cos (π / n))).card :=
        card_filter_lapEigenvalues_eq_card_filter_map _
    _ = (((Multiset.range n).map fun j ↦ 2 - 2 * cos (π * j / n)).filter
          (· < 2 - 2 * cos (π / n))).card := by
        rw [← lapSpectrum_eq_map_lapEigenvalues, lapSpectrum_pathGraph]
    _ = 1 := by rw [hcount, Multiset.card_singleton]

/-- The penultimate sorted eigenvalue is not below `2 - 2 cos (π / n)`: that
would put two eigenvalues below the threshold, contradicting the count `1`. -/
private lemma not_lapEigenvalues_penultimate_lt {n : ℕ} (hn : 2 ≤ n)
    (hfilter : #{i | (pathGraph n).lapEigenvalues i < 2 - 2 * cos (π / n)} = 1) :
    ¬ (pathGraph n).lapEigenvalues ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
      < 2 - 2 * cos (π / n) := by
  intro h
  have hab : (pathGraph n).lapEigenvalues ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
      ≤ (pathGraph n).lapEigenvalues ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ :=
    (pathGraph n).lapEigenvalues_antitone (by simp only [Fin.le_def, Fin.val_mk]; omega)
  have hsub : ({⟨n - 2, by rw [Fintype.card_fin]; omega⟩,
      ⟨n - 1, by rw [Fintype.card_fin]; omega⟩} : Finset (Fin (Fintype.card (Fin n))))
      ⊆ Finset.univ.filter
        (fun i ↦ (pathGraph n).lapEigenvalues i < 2 - 2 * cos (π / n)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    rcases hi with rfl | rfl
    · exact h
    · exact lt_of_le_of_lt hab h
  have hcard2 := Finset.card_le_card hsub
  rw [hfilter] at hcard2
  have hne : (⟨n - 2, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n)))
      ≠ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
    intro hc
    simp only [Fin.mk.injEq] at hc
    omega
  rw [Finset.card_pair hne] at hcard2
  omega

/-- The penultimate sorted eigenvalue is not above `2 - 2 cos (π / n)`: the
threshold is itself an eigenvalue, and sortedness would then leave no
eigenvalue below it, contradicting the count `1`. -/
private lemma not_lt_lapEigenvalues_penultimate {n : ℕ} (hn : 2 ≤ n)
    (hfilter : #{i | (pathGraph n).lapEigenvalues i < 2 - 2 * cos (π / n)} = 1) :
    ¬ 2 - 2 * cos (π / n)
      < (pathGraph n).lapEigenvalues ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ := by
  intro h
  obtain ⟨k, hk⟩ : ∃ k : Fin (Fintype.card (Fin n)),
      (pathGraph n).lapEigenvalues k = 2 - 2 * cos (π / n) := by
    have hmem : 2 - 2 * cos (π / n) ∈ (pathGraph n).lapSpectrum := by
      rw [lapSpectrum_pathGraph]
      exact Multiset.mem_map.2 ⟨1, Multiset.mem_range.2 (by omega), by simp⟩
    rw [lapSpectrum_eq_map_lapEigenvalues] at hmem
    obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 hmem
    exact ⟨k, hk⟩
  have hklt : (k : ℕ) < n := by
    have := k.isLt
    rwa [Fintype.card_fin] at this
  rcases (by omega : (k : ℕ) ≤ n - 2 ∨ (k : ℕ) = n - 1) with hk2 | hk2
  · have hle : (pathGraph n).lapEigenvalues ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
        ≤ (pathGraph n).lapEigenvalues k :=
      (pathGraph n).lapEigenvalues_antitone (by simp only [Fin.le_def, Fin.val_mk]; omega)
    rw [hk] at hle
    linarith
  · have hbk : (pathGraph n).lapEigenvalues ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
        = 2 - 2 * cos (π / n) := by
      have hfin : (⟨n - 1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))) = k :=
        Fin.ext (by simp only [Fin.val_mk, hk2])
      rw [hfin]
      exact hk
    have hempty : Finset.univ.filter
        (fun i ↦ (pathGraph n).lapEigenvalues i < 2 - 2 * cos (π / n)) = ∅ := by
      rw [Finset.filter_false_of_mem]
      intro i _
      by_cases hi : (i : ℕ) ≤ n - 2
      · have hle : (pathGraph n).lapEigenvalues ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
            ≤ (pathGraph n).lapEigenvalues i :=
          (pathGraph n).lapEigenvalues_antitone (by simp only [Fin.le_def, Fin.val_mk]; omega)
        exact not_lt.2 (le_trans h.le hle)
      · have hfin : i = ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
          apply Fin.ext
          have hi_lt : (i : ℕ) < n := by
            have := i.isLt
            rwa [Fintype.card_fin] at this
          simp only [Fin.val_mk]
          omega
        rw [hfin, hbk]
        exact lt_irrefl _
    rw [hempty] at hfilter
    simp at hfilter

/-- **The algebraic connectivity of the path** (Fiedler): for `n ≥ 2`,
`a(Pₙ) = 2 - 2 cos (π / n)`, the second smallest Laplacian eigenvalue. The check
`a(P₃) = 1` of LaplacianEigenvaluesOfGraphs 1.1 is the case `n = 3`. -/
theorem algebraicConnectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).algebraicConnectivity = 2 - 2 * cos (π / n) := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [algebraicConnectivity_of_two_le (by rw [hcard]; exact hn)]
  have hfin : (⟨Fintype.card (Fin n) - 2, by rw [hcard]; omega⟩ : Fin (Fintype.card (Fin n)))
      = ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ := Fin.ext (by simp [hcard])
  rw [hfin]
  have hfilter := card_filter_lapEigenvalues_pathGraph_lt hn
  exact le_antisymm (not_lt.1 (not_lt_lapEigenvalues_penultimate hn hfilter))
    (not_lt.1 (not_lapEigenvalues_penultimate_lt hn hfilter))

/-- Exactly one Laplacian eigenvalue of `Pₙ` lies strictly below its algebraic connectivity,
so the two weak nodal domains of `pathCosVec n 1` attain the bound
`#{i | νᵢ < a(Pₙ)} + 1 = 2` of LaplacianEigenvaluesOfGraphs 6.3. -/
theorem card_filter_lapEigenvalues_lt_algebraicConnectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    #{i | (pathGraph n).lapEigenvalues i < (pathGraph n).algebraicConnectivity} = 1 := by
  rw [algebraicConnectivity_pathGraph hn]
  exact card_filter_lapEigenvalues_pathGraph_lt hn

/-- **The Fiedler vector of the path**: `pathCosVec n 1` is an eigenvector of `L(Pₙ)` for the
algebraic connectivity `a(Pₙ)`. -/
theorem lapMatrix_pathGraph_mulVec_pathCosVec_one {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).lapMatrix ℝ *ᵥ pathCosVec n 1 =
      (pathGraph n).algebraicConnectivity • pathCosVec n 1 := by
  rw [lapMatrix_pathGraph_mulVec_pathCosVec, algebraicConnectivity_pathGraph hn]
  congr 1
  simp

end SimpleGraph
