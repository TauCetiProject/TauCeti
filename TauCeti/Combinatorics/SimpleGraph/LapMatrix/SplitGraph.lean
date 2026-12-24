/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.Spectral.Projection
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.IndepSet

/-!
# The sign lemma of Bai on split graphs

Let `H` be a split graph: its vertices are partitioned into a clique `K` and an independent set
`Kᶜ`. Suppose every vertex outside `K` has degree at most `δ`, and `δ` lies below the Laplacian
eigenvalue `ν_{#K}`, the eigenvalue at index `#K - 1` in the antitone order. The span `W` of the
Laplacian eigenvectors with eigenvalue above `δ` then has dimension `#K` and projects isomorphically
onto the coordinates in `K`. This file proves *Bai's sign lemma*: a vector of `W` that is
nonnegative on `K` is nonpositive outside `K`. Equivalently, writing `W` as the column space of
`[[I], [X]]` in the blocks of `K` and `Kᶜ`, `X ≤ 0` entrywise.

The proof follows Brouwer–Haemers. The weighted graphs `(1 - s) H + s J` (`0 ≤ s ≤ 1`) join `H`
to the complete split graph `J` with clique `K`. Along this path the eigenvalue at index `#K`
stays at most `(1 - s) δ + s #K`, by Courant–Fischer on the vectors vanishing on `K`, and the
eigenvalue at index `#K - 1` stays above it. So the top eigenspace keeps dimension `#K` and
moves continuously. At `s = 1` the matrix `X` is `-1 / (n - #K)`, and for `s > 0` an entry of
`X` cannot reach `0` from below. By the intermediate value theorem `X ≤ 0` persists back to
`s = 0`.

Together with the trace identity of Brouwer–Haemers Lemma 3.11.3, this is the step of Bai's proof
of the Grone–Merris inequality that handles split graphs.

## Main results

* `SimpleGraph.IsClique.apply_nonpos_of_mem_pointSpectralSubspace`: Bai's sign lemma.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §3.11.2,
  Lemma 3.11.4 and its proof, pp. 61–62.
* H. Bai, *The Grone–Merris conjecture*, Trans. Amer. Math. Soc. 363 (2011), 4463–4474.
-/

public section

open Finset Matrix Module.End
open scoped InnerProductSpace

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The complete split graph and the weighted path to it -/

/-- The complete split graph with clique `K`: two distinct vertices are adjacent when one of them
lies in `K`. -/
private def splitTop (K : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (u ∈ K ∨ v ∈ K)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private instance (K : Finset V) : DecidableRel (splitTop K).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u ∈ K ∨ v ∈ K)))

variable (H : SimpleGraph V) [DecidableRel H.Adj] (K : Finset V)

/-- The Laplacian of the weighted graph `(1 - s) H + s J`, where `J` is the complete split graph
with clique `K`, as an operator on Euclidean space. -/
private noncomputable def splitPath (s : ℝ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  (1 - s) • toEuclideanCLM (𝕜 := ℝ) (H.lapMatrix ℝ) +
    s • toEuclideanCLM (𝕜 := ℝ) ((splitTop K).lapMatrix ℝ)

/-- The edge weights of `splitPath H K s`. -/
private def splitWeight (s : ℝ) (u v : V) : ℝ :=
  (1 - s) * (if H.Adj u v then 1 else 0) + s * (if (splitTop K).Adj u v then 1 else 0)

private theorem lapMatrix_mulVec_apply_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) (u : V) :
    (G.lapMatrix ℝ *ᵥ x) u = ∑ v, (if G.Adj u v then 1 else 0) * (x u - x v) := by
  rw [lapMatrix_mulVec_apply', neighborFinset_eq_filter, sum_filter]
  exact sum_congr rfl fun v _ ↦ by split_ifs <;> simp

private theorem splitPath_apply (s : ℝ) (x : EuclideanSpace ℝ V) (u : V) :
    splitPath H K s x u = ∑ v, splitWeight H K s u v * (x u - x v) := by
  have h (A : Matrix V V ℝ) : toEuclideanCLM (𝕜 := ℝ) A x u = (A *ᵥ x.ofLp) u := rfl
  simp only [splitPath]
  simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h,
    lapMatrix_mulVec_apply_eq_sum, mul_sum, ← sum_add_distrib, splitWeight]
  exact sum_congr rfl fun v _ ↦ by ring

private theorem isSymmetric_splitPath (s : ℝ) :
    (splitPath H K s).toLinearMap.IsSymmetric := by
  have h (G : SimpleGraph V) [DecidableRel G.Adj] :
      (toEuclideanLin (G.lapMatrix ℝ)).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  simpa [splitPath, coe_toEuclideanCLM_eq_toEuclideanLin] using
    ((h H).smul (by simp : starRingEnd ℝ (1 - s) = 1 - s)).add ((h _).smul (by simp))

private theorem isSelfAdjoint_splitPath (s : ℝ) : IsSelfAdjoint (splitPath H K s) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_splitPath H K s)

variable {H K}

omit [Fintype V] in
private theorem splitWeight_of_mem (hK : H.IsClique (K : Set V)) {s : ℝ} {u v : V} (hu : u ∈ K)
    (hv : v ∈ K) (huv : u ≠ v) : splitWeight H K s u v = 1 := by
  simp [splitWeight, hK (mem_coe.2 hu) (mem_coe.2 hv) huv, splitTop, huv, hu]

omit [Fintype V] in
private theorem splitWeight_of_notMem (hKc : H.IsIndepSet (K : Set V)ᶜ) {s : ℝ} {u v : V}
    (hu : u ∉ K) (hv : v ∉ K) : splitWeight H K s u v = 0 := by
  have : ¬H.Adj u v := fun h ↦ hKc (by simpa using hu) (by simpa using hv) h.ne h
  simp [splitWeight, this, splitTop, hu, hv]

omit [Fintype V] in
private theorem splitWeight_nonneg {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (u v : V) :
    0 ≤ splitWeight H K s u v := by
  have := hs.1; have := hs.2
  unfold splitWeight
  split_ifs <;> nlinarith

omit [Fintype V] in
private theorem splitWeight_le_one {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (u v : V) :
    splitWeight H K s u v ≤ 1 := by
  have := hs.1; have := hs.2
  unfold splitWeight
  split_ifs <;> nlinarith

omit [Fintype V] in
private theorem splitWeight_pos {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) {u v : V} (hu : u ∉ K)
    (hv : v ∈ K) : 0 < splitWeight H K s u v := by
  have hadj : (splitTop K).Adj u v := ⟨fun h ↦ hu (h ▸ hv), Or.inr hv⟩
  have := hs.1; have := hs.2
  simp only [splitWeight, hadj, ite_true]
  split_ifs <;> nlinarith

/-! ### Quadratic form bounds -/

omit [DecidableEq V] in
private theorem inner_eq_sum (x y : EuclideanSpace ℝ V) : ⟪x, y⟫_ℝ = ∑ u, x u * y u := by
  simp [PiLp.inner_apply, mul_comm]

/-- The vectors vanishing on `K`. -/
private def vanishOn (K : Finset V) : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {x | ∀ k ∈ K, x k = 0}
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  zero_mem' := by simp
  smul_mem' c x hx k hk := by simp [hx k hk]

omit [Fintype V] [DecidableEq V] in
private theorem mem_vanishOn {x : EuclideanSpace ℝ V} : x ∈ vanishOn K ↔ ∀ k ∈ K, x k = 0 :=
  Iff.rfl

omit [DecidableEq V] in
/-- The vectors vanishing on `K` form a space of dimension at least `n - #K`. -/
private theorem card_sub_card_le_finrank_vanishOn :
    Fintype.card V - #K ≤ Module.finrank ℝ (vanishOn K) := by
  classical
  let b := EuclideanSpace.basisFun V ℝ
  let f : (Kᶜ : Finset V) → EuclideanSpace ℝ V := fun v ↦ b.toBasis v
  have hf : LinearIndependent ℝ f := b.toBasis.linearIndependent.comp _ Subtype.val_injective
  have hle : Submodule.span ℝ (Set.range f) ≤ vanishOn K := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨v, hv⟩, rfl⟩ k hk
    have : k ≠ v := fun h ↦ (mem_compl.1 hv) (h ▸ hk)
    simp [f, b, this]
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hf, Fintype.card_coe, card_compl] at this
  exact this

/-- For `u ∉ K`, the weights at `u` add up to `(1 - s) d(u) + s #K`. -/
private theorem sum_splitWeight_of_notMem (s : ℝ) {u : V} (hu : u ∉ K) :
    ∑ v, splitWeight H K s u v = (1 - s) * H.degree u + s * #K := by
  classical
  have hJ (v : V) : (splitTop K).Adj u v ↔ v ∈ K :=
    ⟨fun h ↦ h.2.resolve_left hu, fun h ↦ ⟨fun e ↦ hu (e ▸ h), Or.inr h⟩⟩
  simp only [splitWeight, sum_add_distrib, ← mul_sum, ← degree_eq_sum_if_adj, hJ]
  simp

/-- On the vectors vanishing on `K`, the form of `splitPath H K s` is at most
`(1 - s) δ + s #K` times the squared norm, when `Kᶜ` is independent with degrees at most `δ`. -/
private theorem inner_splitPath_le_of_mem_vanishOn (hKc : H.IsIndepSet (K : Set V)ᶜ) {δ : ℝ}
    (hout : ∀ v ∉ K, (H.degree v : ℝ) ≤ δ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ V} (hx : x ∈ vanishOn K) :
    ⟪splitPath H K s x, x⟫_ℝ ≤ ((1 - s) * δ + s * #K) * ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum, inner_eq_sum, mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  by_cases hu : u ∈ K
  · simp [hx u hu]
  -- Off `K`, row `u` of the operator only sees `x u`: the weights to `Kᶜ` vanish, and `x` vanishes
  -- on `K`.
  have hrow : splitPath H K s x u = (∑ v, splitWeight H K s u v) * x u := by
    rw [splitPath_apply, sum_mul]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ K
    · rw [hx v hv, sub_zero]
    · rw [splitWeight_of_notMem hKc hu hv, zero_mul, zero_mul]
  rw [hrow, sum_splitWeight_of_notMem s hu]
  have hxx := mul_self_nonneg (x u)
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hout u hu)
    (sub_nonneg.2 hs.2)) hxx]

omit [Fintype V] [DecidableEq V] in
private theorem sum_sum_sub_mul (x : EuclideanSpace ℝ V) (T : Finset V) :
    ∑ u ∈ T, ∑ v ∈ T, (x u - x v) * x u = #T * ∑ u ∈ T, x u ^ 2 - (∑ u ∈ T, x u) ^ 2 := by
  simp only [sub_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum, sq]

/-- On the vectors summing to `0`, the Laplacian form of the complete split graph with clique `K`
is at least `#K` times the squared norm. -/
private theorem card_mul_le_inner_splitTop {x : EuclideanSpace ℝ V} (hx : ∑ u, x u = 0) :
    (#K : ℝ) * ‖x‖ ^ 2 ≤
      ⟪toEuclideanCLM (𝕜 := ℝ) ((splitTop K).lapMatrix ℝ) x, x⟫_ℝ := by
  classical
  set S : Finset V := Kᶜ
  have h (A : Matrix V V ℝ) (u : V) : toEuclideanCLM (𝕜 := ℝ) A x u = (A *ᵥ x.ofLp) u := rfl
  -- An edge of the complete split graph is a pair of distinct vertices not both in `S`.
  have hterm (u v : V) : (if (splitTop K).Adj u v then (1 : ℝ) else 0) * (x u - x v) * x u =
      (x u - x v) * x u - if u ∈ S then (if v ∈ S then (x u - x v) * x u else 0) else 0 := by
    by_cases huv : u = v
    · subst huv; simp
    by_cases hS : u ∈ S ∧ v ∈ S
    · have : ¬(splitTop K).Adj u v := fun hadj ↦ by
        rcases hadj.2 with h | h
        · exact mem_compl.1 hS.1 h
        · exact mem_compl.1 hS.2 h
      simp [this, hS]
    · have : (splitTop K).Adj u v := ⟨huv, by
        by_contra! h'
        exact hS ⟨mem_compl.2 h'.1, mem_compl.2 h'.2⟩⟩
      have hv : u ∈ S → v ∉ S := fun hu hv ↦ hS ⟨hu, hv⟩
      by_cases hu : u ∈ S <;> simp [this, hu, hv]
  have hform : ⟪toEuclideanCLM (𝕜 := ℝ) ((splitTop K).lapMatrix ℝ) x, x⟫_ℝ =
      (Fintype.card V * ∑ u, x u ^ 2 - (∑ u, x u) ^ 2) -
        (#S * ∑ u ∈ S, x u ^ 2 - (∑ u ∈ S, x u) ^ 2) := by
    rw [inner_eq_sum, ← card_univ, ← sum_sum_sub_mul, ← sum_sum_sub_mul]
    simp only [h, lapMatrix_mulVec_apply_eq_sum, sum_mul, hterm, sum_sub_distrib]
    congr 1
    simp [sum_ite_mem]
  have hS : ∑ u ∈ S, x u ^ 2 ≤ ∑ u, x u ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun u _ _ ↦ sq_nonneg _
  have hcard : (#S : ℝ) + #K = Fintype.card V := by
    rw [card_compl]
    have := card_le_univ K
    push_cast [this]
    ring
  rw [hform, hx, ← real_inner_self_eq_norm_sq, inner_eq_sum]
  simp only [← sq]
  have := sum_nonneg fun u (_ : u ∈ S) ↦ sq_nonneg (x u)
  nlinarith [sq_nonneg (∑ u ∈ S, x u), Nat.cast_nonneg (α := ℝ) #S]

/-! ### The spectral gap along the path -/

variable (H K) in
/-- The sorted eigenvalues of `splitPath H K s`. -/
private noncomputable def splitEig (s : ℝ) : Fin (Fintype.card V) → ℝ :=
  (isSymmetric_splitPath H K s).eigenvalues finrank_euclideanSpace

private theorem splitPath_zero :
    (splitPath H K 0).toLinearMap = toEuclideanLin (H.lapMatrix ℝ) := by
  simp [splitPath, coe_toEuclideanCLM_eq_toEuclideanLin]

private theorem splitEig_zero : splitEig H K 0 = H.lapEigenvalues := by
  rw [lapEigenvalues_def, IsHermitian.eigenvalues₀_eq_eigenvalues]
  exact LinearMap.IsSymmetric.eigenvalues_congr splitPath_zero _ _ _

private theorem splitEig_one : splitEig H K 1 = (splitTop K).lapEigenvalues := by
  rw [lapEigenvalues_def, IsHermitian.eigenvalues₀_eq_eigenvalues]
  exact LinearMap.IsSymmetric.eigenvalues_congr
    (by simp [splitPath, coe_toEuclideanCLM_eq_toEuclideanLin]) _ _ _

/-- **The eigenvalue at index `#K` stays below the threshold.** If `Kᶜ` is independent with
degrees at most `δ`, the eigenvalue of `splitPath H K s` at index `#K` is at most
`(1 - s) δ + s #K`: the form is at most that on the `(n - #K)`-dimensional space of vectors
vanishing on `K` (Courant–Fischer). -/
private theorem splitEig_le (hKc : H.IsIndepSet (K : Set V)ᶜ) {δ : ℝ}
    (hout : ∀ v ∉ K, (H.degree v : ℝ) ≤ δ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hc : #K < Fintype.card V) :
    splitEig H K s ⟨#K, hc⟩ ≤ (1 - s) * δ + s * #K := by
  obtain ⟨W, hW, hWle⟩ :=
    (isSymmetric_splitPath H K s).exists_submodule_forall_unit_eigenvalue_le_re_inner
      finrank_euclideanSpace ⟨#K, hc⟩
  have hU := card_sub_card_le_finrank_vanishOn (K := K)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.inf_ne_bot_of_finrank_lt (V := W) (W := vanishOn K)
      (by rw [finrank_euclideanSpace, hW]; simp only at hU ⊢; omega))
  obtain ⟨hzW, hzU⟩ := Submodule.mem_inf.1 hz
  set x : EuclideanSpace ℝ V := (‖z‖⁻¹ : ℝ) • z
  have hx1 : ‖x‖ = 1 := by simp [x, norm_smul, hz0]
  have h1 := hWle x (W.smul_mem (‖z‖⁻¹ : ℝ) hzW) hx1
  have h2 := inner_splitPath_le_of_mem_vanishOn hKc hout hs
    ((vanishOn K).smul_mem (‖z‖⁻¹ : ℝ) hzU)
  rw [hx1] at h2
  simp only [RCLike.re_to_real, ContinuousLinearMap.coe_coe] at h1
  unfold splitEig
  linarith

/-- At `s = 1`, the clique `K ∪ {v₀}` of the complete split graph puts the eigenvalue at index
`i` (`i + 1 = #K`) above `#K`. -/
private theorem card_lt_splitEig_one {v₀ : V} (hv₀ : v₀ ∉ K) {i : Fin (Fintype.card V)}
    (hi : (i : ℕ) + 1 = #K) : (#K : ℝ) < splitEig H K 1 i := by
  have hcl : (splitTop K).IsClique ((insert v₀ K : Finset V) : Set V) := by
    intro a ha b hb hab
    refine ⟨hab, ?_⟩
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    rcases ha with rfl | ha
    · exact Or.inr (hb.resolve_left (Ne.symm hab))
    · exact Or.inl ha
  have := hcl.card_le_lapEigenvalues (i := i) (by rw [card_insert_of_notMem hv₀]; omega)
  rw [splitEig_one]
  rw [card_insert_of_notMem hv₀] at this
  push_cast at this
  linarith

/-- **The eigenvalue at index `#K - 1` stays above the threshold.** Let `K` be a clique whose
complement is independent with degrees at most `δ < ν_{#K}` (index `i`, `i + 1 = #K`), and let
some vertex lie outside `K`. Then the eigenvalue of `splitPath H K s` at index `i` exceeds
`(1 - s) δ + s #K` for `0 ≤ s ≤ 1`. For `s < 1` the form is at least `(1 - s) ν_{#K} + s #K` on
the span of the eigenvectors of `H` with eigenvalue at least `ν_{#K}`, which is orthogonal to the
all-ones vector; for `s = 1`, the clique `K ∪ {v}` of the complete split graph applies. -/
private theorem lt_splitEig {δ : ℝ}
    (hout : ∀ v ∉ K, (H.degree v : ℝ) ≤ δ) {v₀ : V} (hv₀ : v₀ ∉ K)
    {i : Fin (Fintype.card V)} (hi : (i : ℕ) + 1 = #K) (hδ : δ < H.lapEigenvalues i) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) * δ + s * #K < splitEig H K s i := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · have := card_lt_splitEig_one (H := H) hv₀ hi
    linarith
  set ν := H.lapEigenvalues i
  set L := toEuclideanLin (H.lapMatrix ℝ)
  have hL : L.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (H.isHermitian_lapMatrix ℝ)
  have hLev : hL.eigenvalues finrank_euclideanSpace = H.lapEigenvalues := by
    rw [lapEigenvalues_def, IsHermitian.eigenvalues₀_eq_eigenvalues]
  set W₁ := pointSpectralSubspace L (Set.Ici ν)
  have hν : 0 < ν := lt_of_le_of_lt ((Nat.cast_nonneg _).trans (hout v₀ hv₀)) hδ
  have hdim : (i : ℕ) + 1 ≤ Module.finrank ℝ W₁ := by
    rw [hL.finrank_pointSpectralSubspace finrank_euclideanSpace, hLev]
    have hsub : Set.Iic i ⊆ {j | H.lapEigenvalues j ∈ Set.Ici ν} :=
      fun j hj ↦ H.lapEigenvalues_antitone hj
    calc (i : ℕ) + 1 = (Set.Iic i).ncard := by
          rw [Set.ncard_eq_toFinset_card', Set.toFinset_Iic, Fin.card_Iic]
      _ ≤ _ := Set.ncard_le_ncard hsub
  have hform (x : EuclideanSpace ℝ V) (hx : x ∈ W₁) : ν * ‖x‖ ^ 2 ≤ ⟪L x, x⟫_ℝ := by
    simpa using hL.le_re_inner_apply_self_of_pointSpectrumIn
      (fun y hy ↦ map_pointSpectralSubspace_le (Submodule.mem_map_of_mem hy))
      (pointSpectrumIn_pointSpectralSubspace _ _) hx
  -- The all-ones vector lies in the kernel, hence is orthogonal to `W₁`.
  have hsum (x : EuclideanSpace ℝ V) (hx : x ∈ W₁) : ∑ u, x u = 0 := by
    have h1 : (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) : EuclideanSpace ℝ V) ∈
        pointSpectralSubspace L {0} := by
      rw [pointSpectralSubspace_singleton, mem_eigenspace_iff]
      ext u
      have : (L (WithLp.toLp 2 fun _ ↦ (1 : ℝ))) u = (H.lapMatrix ℝ *ᵥ fun _ ↦ 1) u := rfl
      rw [this, show (fun _ : V ↦ (1 : ℝ)) = 1 from rfl]
      simpa using congrFun (H.lapMatrix_mulVec_one_eq_zero ℝ) u
    have := (hL.isOrtho_pointSpectralSubspace
      (Set.disjoint_singleton_right.2 (by simpa using hν.not_ge))).inner_eq hx h1
    rw [inner_eq_sum] at this
    simpa using this
  obtain ⟨x, hxW, hx1, hxle⟩ :=
    (isSymmetric_splitPath H K s).exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
      finrank_euclideanSpace i W₁ hdim
  have hJ := card_mul_le_inner_splitTop (K := K) (hsum x hxW)
  have hH := hform x hxW
  rw [hx1] at hJ hH
  have hdecomp : ⟪splitPath H K s x, x⟫_ℝ =
      (1 - s) * ⟪L x, x⟫_ℝ +
        s * ⟪toEuclideanCLM (𝕜 := ℝ) ((splitTop K).lapMatrix ℝ) x, x⟫_ℝ := by
    simp [splitPath, inner_add_left, inner_smul_left, L]
  simp only [RCLike.re_to_real, ContinuousLinearMap.coe_coe, hdecomp] at hxle
  unfold splitEig
  nlinarith [hs.1, sub_pos.2 hs1]

/-! ### The top eigenspaces along the path -/

variable (H K) in
/-- The span of the eigenvectors of `splitPath H K s` with eigenvalue above
`(1 - s) δ + s #K`. -/
private noncomputable def splitSpace (δ s : ℝ) : Submodule ℝ (EuclideanSpace ℝ V) :=
  pointSpectralSubspace (splitPath H K s).toLinearMap (Set.Ioi ((1 - s) * δ + s * #K))

section Space

variable (hKc : H.IsIndepSet (K : Set V)ᶜ) {δ : ℝ} (hout : ∀ v ∉ K, (H.degree v : ℝ) ≤ δ)
  {v₀ : V} (hv₀ : v₀ ∉ K) {i : Fin (Fintype.card V)} (hi : (i : ℕ) + 1 = #K)
  (hδ : δ < H.lapEigenvalues i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
include hKc hout hv₀ hi hδ hs

/-- Along the path, the eigenvalues above `(1 - s) δ + s #K` are exactly the first `#K`. -/
private theorem lt_splitEig_iff (j : Fin (Fintype.card V)) :
    (1 - s) * δ + s * #K < splitEig H K s j ↔ (j : ℕ) < #K := by
  have hc : #K < Fintype.card V := card_lt_univ_of_notMem hv₀
  refine ⟨fun h ↦ ?_, fun h ↦ (lt_splitEig hout hv₀ hi hδ hs).trans_le
    ((isSymmetric_splitPath H K s).eigenvalues_antitone _ (Fin.le_def.2 (by omega)))⟩
  by_contra hj
  have := (isSymmetric_splitPath H K s).eigenvalues_antitone finrank_euclideanSpace
    (show (⟨#K, hc⟩ : Fin (Fintype.card V)) ≤ j from Fin.le_def.2 (by simp only; omega))
  have := splitEig_le hKc hout hs hc
  unfold splitEig at *
  linarith

/-- Along the path, the top eigenspace has dimension `#K`. -/
private theorem finrank_splitSpace : Module.finrank ℝ (splitSpace H K δ s) = #K := by
  have hc : #K < Fintype.card V := card_lt_univ_of_notMem hv₀
  rw [splitSpace, (isSymmetric_splitPath H K s).finrank_pointSpectralSubspace
    finrank_euclideanSpace]
  have := lt_splitEig_iff hKc hout hv₀ hi hδ hs
  simp only [Set.mem_Ioi]
  unfold splitEig at this
  simp only [this]
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Fin.card_filter_val_lt, min_eq_right hc.le]

/-- The form of `splitPath H K s` exceeds `(1 - s) δ + s #K` times the squared norm at every
nonzero vector of the top eigenspace. -/
private theorem lt_inner_splitPath {x : EuclideanSpace ℝ V} (hx : x ∈ splitSpace H K δ s)
    (hx0 : x ≠ 0) : ((1 - s) * δ + s * #K) * ‖x‖ ^ 2 < ⟪splitPath H K s x, x⟫_ℝ := by
  have hT := isSymmetric_splitPath H K s
  rw [splitSpace, hT.pointSpectralSubspace_eq_eigenvectorSpan finrank_euclideanSpace,
    hT.eigenvectorSpan_eq_spanIndices] at hx
  have hge := hT.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
    (c := splitEig H K s i) (fun j hj ↦ hT.eigenvalues_antitone _ (Fin.le_def.2 (by
      have := (lt_splitEig_iff hKc hout hv₀ hi hδ hs j).1 hj
      omega))) hx
  have hlt := lt_splitEig hout hv₀ hi hδ hs
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  simp only [RCLike.re_to_real, ContinuousLinearMap.coe_coe] at hge
  nlinarith

/-- The top eigenspace meets the vectors vanishing on `K` only in `0`. -/
private theorem disjoint_splitSpace_vanishOn : Disjoint (splitSpace H K δ s) (vanishOn K) :=
  Submodule.disjoint_def.2 fun _ hx hxU ↦ by_contra fun hx0 ↦
    (lt_inner_splitPath hKc hout hv₀ hi hδ hs hx hx0).not_ge
      (inner_splitPath_le_of_mem_vanishOn hKc hout hs hxU)

/-- The top eigenspace and the vectors vanishing on `K` together span the space. -/
private theorem splitSpace_sup_vanishOn : splitSpace H K δ s ⊔ vanishOn K = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (splitSpace H K δ s) (vanishOn K)
  rw [(disjoint_splitSpace_vanishOn hKc hout hv₀ hi hδ hs).eq_bot, finrank_bot,
    finrank_splitSpace hKc hout hv₀ hi hδ hs] at h
  have := card_sub_card_le_finrank_vanishOn (K := K)
  have := card_le_univ K
  rw [finrank_euclideanSpace]
  omega

/-- A vector of the top eigenspace is determined by its entries on `K`: if `w k` is a vector of
the top eigenspace that is the indicator of `k` on `K`, then every vector `z` of the top
eigenspace is `∑_{k ∈ K} z k • w k`. -/
private theorem eq_sum_of_mem_splitSpace {w : K → EuclideanSpace ℝ V}
    (hw : ∀ k, w k ∈ splitSpace H K δ s) (hwK : ∀ k : K, ∀ j ∈ K, w k j = if j = k then 1 else 0)
    {z : EuclideanSpace ℝ V} (hz : z ∈ splitSpace H K δ s) : z = ∑ k : K, z k • w k := by
  rw [← sub_eq_zero]
  refine Submodule.disjoint_def.1 (disjoint_splitSpace_vanishOn hKc hout hv₀ hi hδ hs) _
    (Submodule.sub_mem _ hz (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hw k))) ?_
  intro j hj
  simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [sub_eq_zero, eq_comm]
  simp only [hwK _ j hj, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single ⟨j, hj⟩ fun k hk ↦ by
    simp [show j ≠ k from fun h ↦ hk (Subtype.ext h.symm)]]
  simp

omit hKc hi hδ in
/-- The top eigenspace is orthogonal to the all-ones vector. -/
private theorem sum_eq_zero_of_mem_splitSpace {x : EuclideanSpace ℝ V}
    (hx : x ∈ splitSpace H K δ s) : ∑ u, x u = 0 := by
  have hT := isSymmetric_splitPath H K s
  have hθ : 0 ≤ (1 - s) * δ + s * #K := by
    have := (Nat.cast_nonneg _).trans (hout v₀ hv₀)
    have := hs.1; have := hs.2
    positivity
  have h1 : (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) : EuclideanSpace ℝ V) ∈
      pointSpectralSubspace (splitPath H K s).toLinearMap {0} := by
    rw [pointSpectralSubspace_singleton, mem_eigenspace_iff]
    ext u
    simp [splitPath_apply]
  have := (hT.isOrtho_pointSpectralSubspace
    (Set.disjoint_singleton_right.2 (by simpa using hθ))).inner_eq hx h1
  rw [inner_eq_sum] at this
  simpa using this

end Space

/-! ### The sign of the entries outside `K` -/

section Sign

variable (hK : H.IsClique (K : Set V)) (hKc : H.IsIndepSet (K : Set V)ᶜ) {δ : ℝ}
  (hout : ∀ v ∉ K, (H.degree v : ℝ) ≤ δ) {v₀ : V} (hv₀ : v₀ ∉ K) {i : Fin (Fintype.card V)}
  (hi : (i : ℕ) + 1 = #K) (hδ : δ < H.lapEigenvalues i) {s : ℝ}
  {w : K → EuclideanSpace ℝ V}
include hKc hout hv₀ hi hδ

/-- The entry outside `K` of the image of a vector of the top eigenspace, written through the
entries on `K`. -/
private theorem splitPath_apply_eq_sum (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ k, w k ∈ splitSpace H K δ s) (hwK : ∀ k : K, ∀ j ∈ K, w k j = if j = k then 1 else 0)
    (k : K) (v : V) :
    splitPath H K s (w k) v = ∑ j : K, splitPath H K s (w k) j * w j v := by
  have hmem : splitPath H K s (w k) ∈ splitSpace H K δ s :=
    map_pointSpectralSubspace_le (Submodule.mem_map_of_mem (hw k))
  conv_lhs => rw [eq_sum_of_mem_splitSpace hKc hout hv₀ hi hδ hs hw hwK hmem]
  simp [Finset.sum_apply]

include hK in
/-- **Sign propagation** (Brouwer–Haemers, proof of Lemma 3.11.4). For `0 < s ≤ 1`, if the
vectors `w k` of the top eigenspace that are the indicators of `k` on `K` are nonpositive outside
`K`, then they are negative outside `K`. -/
private theorem splitVec_neg (hs : s ∈ Set.Ioc (0 : ℝ) 1) (hw : ∀ k, w k ∈ splitSpace H K δ s)
    (hwK : ∀ k : K, ∀ j ∈ K, w k j = if j = k then 1 else 0)
    (hle : ∀ k : K, ∀ v ∉ K, w k v ≤ 0) (k : K) {v : V} (hv : v ∉ K) : w k v < 0 := by
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  refine (hle k v hv).lt_of_ne fun h0 ↦ ?_
  have hsum := splitPath_apply_eq_sum hKc hout hv₀ hi hδ hs' hw hwK k v
  -- The entry at `v` of the image of `w k` is `-wₛ(v, k) < 0`.
  have hyv : splitPath H K s (w k) v = -splitWeight H K s v k := by
    rw [splitPath_apply, h0, Fintype.sum_eq_single (k : V) fun u hu ↦ ?_]
    · rw [hwK k k k.property, ite_eq_left rfl]
      ring
    · by_cases huK : u ∈ K
      · rw [hwK k u huK, ite_eq_right hu]
        ring
      · rw [splitWeight_of_notMem hKc hv huK, zero_mul]
  -- Each other term is a product of two nonpositive numbers.
  have hterm (j : K) : 0 ≤ splitPath H K s (w k) j * w j v := by
    by_cases hjk : j = k
    · rw [hjk, h0, mul_zero]
    have hjk' : (j : V) ≠ k := fun h ↦ hjk (Subtype.ext h)
    refine mul_nonneg_of_nonpos_of_nonpos ?_ (hle j v hv)
    have hsum0 := sum_eq_zero_of_mem_splitSpace hout hv₀ hs' (hw k)
    have hrow : splitPath H K s (w k) j = ∑ u, (1 - splitWeight H K s j u) * w k u := by
      rw [splitPath_apply, hwK k j j.property, ite_eq_right hjk']
      simp only [zero_sub, mul_neg, sub_mul, one_mul, sum_sub_distrib, hsum0, zero_sub,
        sum_neg_distrib]
    rw [hrow]
    refine sum_nonpos fun u _ ↦ ?_
    by_cases huK : u ∈ K
    · by_cases huj : u = j
      · rw [huj, hwK k j j.property, ite_eq_right hjk', mul_zero]
      · rw [splitWeight_of_mem hK j.property huK (Ne.symm huj), sub_self, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (splitWeight_le_one hs' _ _))
        (hle k u huK)
  have := splitWeight_pos (H := H) hs hv k.property
  have := sum_nonneg fun j (_ : j ∈ univ) ↦ hterm j
  linarith

/-- **The base point** (Brouwer–Haemers, proof of Lemma 3.11.4). For the complete split graph
(`s = 1`), the vectors `w k` of the top eigenspace that are the indicators of `k` on `K` equal
`-1 / (n - #K)` outside `K`; in particular they are negative there. -/
private theorem splitVec_one_neg (hw : ∀ k, w k ∈ splitSpace H K δ 1)
    (hwK : ∀ k : K, ∀ j ∈ K, w k j = if j = k then 1 else 0) (k : K) {v : V} (hv : v ∉ K) :
    w k v < 0 := by
  have hs : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsum := splitPath_apply_eq_sum hKc hout hv₀ hi hδ hs hw hwK k v
  have hsum0 := sum_eq_zero_of_mem_splitSpace hout hv₀ hs (hw k)
  have hJ (u w' : V) : splitWeight H K 1 u w' = if (splitTop K).Adj u w' then 1 else 0 := by
    simp [splitWeight]
  -- On `K`, the image of `w k` is `n` times `w k`.
  have hyj (j : K) : splitPath H K 1 (w k) j = Fintype.card V * w k j := by
    rw [splitPath_apply]
    have hadj (u : V) : splitWeight H K 1 j u * (w k j - w k u) = w k j - w k u := by
      by_cases hju : (j : V) = u
      · rw [hju, sub_self, mul_zero]
      · rw [hJ, ite_eq_left ⟨hju, Or.inl j.property⟩, one_mul]
    simp only [hadj, sum_sub_distrib, hsum0, sum_const, card_univ, nsmul_eq_mul, sub_zero]
  -- At `v`, the image of `w k` is `#K w_k(v) - 1`.
  have hyv : splitPath H K 1 (w k) v = #K * w k v - 1 := by
    rw [splitPath_apply]
    have hadj (u : V) : splitWeight H K 1 v u * (w k v - w k u) =
        if u ∈ K then w k v - (if u = k then 1 else 0) else 0 := by
      by_cases huK : u ∈ K
      · rw [hJ, ite_eq_left ⟨fun h ↦ hv (h ▸ huK), Or.inr huK⟩, one_mul, ite_eq_left huK,
          hwK k u huK]
      · rw [splitWeight_of_notMem hKc hv huK, zero_mul, ite_eq_right huK]
    simp only [hadj, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_sub_distrib, sum_const,
      nsmul_eq_mul]
    simp [filter_eq']
  have hc : #K < Fintype.card V := card_lt_univ_of_notMem hv₀
  simp only [hyj, hwK _ _ (Subtype.property _)] at hsum
  rw [hyv, Fintype.sum_eq_single k fun j hj ↦ by
    simp [show (j : V) ≠ k from fun h ↦ hj (Subtype.ext h)]] at hsum
  simp only [ite_true, mul_one] at hsum
  have : (#K : ℝ) < Fintype.card V := by exact_mod_cast hc
  nlinarith

end Sign

/-! ### Continuity along the path -/

variable (H K) in
/-- The `K × K` block of the orthogonal projection onto the top eigenspace. -/
private noncomputable def splitBlock (δ s : ℝ) : Matrix K K ℝ :=
  Matrix.of fun j k ↦ (splitSpace H K δ s).starProjection (EuclideanSpace.single (k : V) 1) j

variable (H K) in
/-- The vector of the top eigenspace that is the indicator of `k` on `K`. -/
private noncomputable def splitVec (δ s : ℝ) (k : K) : EuclideanSpace ℝ V :=
  (splitSpace H K δ s).starProjection
    (∑ j : K, (splitBlock H K δ s)⁻¹ j k • EuclideanSpace.single (j : V) 1)

private theorem continuous_splitPath : Continuous (splitPath H K) := by
  unfold splitPath
  fun_prop

/-- The eigenvalue of `splitPath H K s` at index `j` depends continuously on `s`. -/
private theorem continuous_splitEig_apply (j : Fin (Fintype.card V)) :
    Continuous fun s ↦ splitEig H K s j := by
  have := LinearMap.IsSymmetric.continuous_eigenvalues (isSymmetric_splitPath H K)
    (by
      convert (continuous_splitPath (H := H) (K := K)) using 1
      funext x
      ext y
      rfl) finrank_euclideanSpace
  exact (continuous_apply j).comp this

private theorem starProjection_sum_single_apply (δ s : ℝ) (a : K → ℝ) (j : K) :
    (splitSpace H K δ s).starProjection (∑ k : K, a k • EuclideanSpace.single (k : V) 1) j =
      (splitBlock H K δ s *ᵥ a) j := by
  simp [map_sum, map_smul, splitBlock, mulVec, dotProduct, mul_comm]

section Continuity

variable (hKc : H.IsIndepSet (K : Set V)ᶜ) {δ : ℝ} (hout : ∀ v ∉ K, (H.degree v : ℝ) ≤ δ)
  {v₀ : V} (hv₀ : v₀ ∉ K) {i : Fin (Fintype.card V)} (hi : (i : ℕ) + 1 = #K)
  (hδ : δ < H.lapEigenvalues i)
include hKc hout hv₀ hi hδ

/-- The block of the projection onto the top eigenspace is invertible: a vector supported on `K`
and orthogonal to the top eigenspace is orthogonal to everything, since the top eigenspace and the
vectors vanishing on `K` span the space. -/
private theorem det_splitBlock_ne_zero {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (splitBlock H K δ s).det ≠ 0 := by
  intro hdet
  obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set W := splitSpace H K δ s
  set y : EuclideanSpace ℝ V := ∑ k : K, a k • EuclideanSpace.single (k : V) 1
  have hyK (k : K) : y k = a k := by
    simp only [y, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single k fun j hj ↦ by
      simp [show (k : V) ≠ j from fun h ↦ hj (Subtype.ext h.symm)]]
    simp
  have hyout (u : V) (hu : u ∉ K) : y u = 0 := by
    simp only [y, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact sum_eq_zero fun k _ ↦ by simp [show u ≠ k from fun h ↦ hu (h ▸ k.property)]
  have hPy (j : K) : W.starProjection y j = 0 := by
    rw [starProjection_sum_single_apply, ha, Pi.zero_apply]
  -- The vector `P y` vanishes on `K` and `y` vanishes off `K`, so `⟪P y, y⟫ = 0`.
  have hinner : ⟪W.starProjection y, y⟫_ℝ = 0 := by
    rw [inner_eq_sum]
    refine sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u ∈ K
    · rw [hPy ⟨u, hu⟩, zero_mul]
    · rw [hyout u hu, mul_zero]
  have hP0 : W.starProjection y = 0 := by
    have := W.re_inner_starProjection_eq_normSq y
    rw [hinner, RCLike.re_to_real, eq_comm, sq_eq_zero_iff, norm_eq_zero] at this
    rw [Submodule.starProjection_apply, this, Submodule.coe_zero]
  have hyW : y ∈ Wᗮ := (Submodule.starProjection_apply_eq_zero_iff W).1 hP0
  have hyU : y ∈ (vanishOn K)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [inner_eq_sum]
    refine sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u ∈ K
    · rw [hx u hu, zero_mul]
    · rw [hyout u hu, mul_zero]
  have hy0 : y = 0 := by
    have := Submodule.mem_inf.2 ⟨hyW, hyU⟩
    rwa [Submodule.inf_orthogonal, splitSpace_sup_vanishOn hKc hout hv₀ hi hδ hs,
      Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at this
  exact ha0 (funext fun k ↦ by rw [← hyK, hy0]; rfl)

omit hKc hout hv₀ hi hδ in
/-- The vector `splitVec H K δ s k` lies in the top eigenspace. -/
private theorem splitVec_mem (s : ℝ) (k : K) : splitVec H K δ s k ∈ splitSpace H K δ s :=
  Submodule.starProjection_apply_mem _ _

/-- The vector `splitVec H K δ s k` is the indicator of `k` on `K`. -/
private theorem splitVec_apply_of_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (k : K) {j : V}
    (hj : j ∈ K) : splitVec H K δ s k j = if j = k then 1 else 0 := by
  have hdet := det_splitBlock_ne_zero hKc hout hv₀ hi hδ hs
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv (splitBlock H K δ s)
    (isUnit_iff_ne_zero.2 hdet)) ⟨j, hj⟩) k
  rw [splitVec, starProjection_sum_single_apply (j := ⟨j, hj⟩)]
  simp only [mulVec, dotProduct]
  rw [Matrix.mul_apply] at h
  rw [h, Matrix.one_apply]
  simp [Subtype.ext_iff]

/-- Inside the spectral gap at `s`, the top eigenspace is the positive spectral subspace of
`splitPath H K s - θ₀`. -/
private theorem splitSpace_eq_pointSpectralSubspace_sub {s θ₀ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h1 : (1 - s) * δ + s * #K < θ₀) (h2 : θ₀ < splitEig H K s i) :
    splitSpace H K δ s = pointSpectralSubspace
      (splitPath H K s - θ₀ • ContinuousLinearMap.id ℝ _).toLinearMap (Set.Ioi 0) := by
  have hT := isSymmetric_splitPath H K s
  have hA : (splitPath H K s - θ₀ • ContinuousLinearMap.id ℝ _).toLinearMap =
      (splitPath H K s).toLinearMap - θ₀ • LinearMap.id := by
    simp
  have hsub := pointSpectralSubspace_sub_smul_id (𝕜 := ℝ) (A := (splitPath H K s).toLinearMap)
    (Ω := Set.Ioi 0) θ₀
  rw [RCLike.ofReal_real_eq_id, id] at hsub
  rw [hA, hsub, splitSpace,
    hT.pointSpectralSubspace_eq_eigenvectorSpan finrank_euclideanSpace,
    hT.pointSpectralSubspace_eq_eigenvectorSpan finrank_euclideanSpace]
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_preimage, sub_pos]
  have hiff := lt_splitEig_iff hKc hout hv₀ hi hδ hs j
  unfold splitEig at hiff h2
  constructor
  · intro h
    have := hT.eigenvalues_antitone finrank_euclideanSpace
      (show j ≤ i from Fin.le_def.2 (by have := hiff.1 h; omega))
    linarith
  · exact fun h ↦ h1.trans h

/-- Inside the spectral gap at `s`, the operator `splitPath H K s - θ₀` is invertible. -/
private theorem isUnit_splitPath_sub {s θ₀ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h1 : (1 - s) * δ + s * #K < θ₀) (h2 : θ₀ < splitEig H K s i) :
    IsUnit (splitPath H K s - θ₀ • ContinuousLinearMap.id ℝ _) := by
  have hT := isSymmetric_splitPath H K s
  have hne (j : Fin (Fintype.card V)) : splitEig H K s j ≠ θ₀ := by
    have hiff := lt_splitEig_iff hKc hout hv₀ hi hδ hs j
    by_cases hj : (j : ℕ) < #K
    · have := hT.eigenvalues_antitone finrank_euclideanSpace
        (show j ≤ i from Fin.le_def.2 (by omega))
      unfold splitEig at h2 ⊢
      linarith
    · have := mt hiff.1 hj
      linarith
  refine ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.2 ((LinearMap.isUnit_iff_ker_eq_bot
    _).2 (ContinuousLinearMap.ker_sub_smul_id_eq_bot_of_not_hasEigenvalue ?_))
  have hsing := pointSpectralSubspace_singleton (𝕜 := ℝ) (A := (splitPath H K s).toLinearMap)
    (μ := θ₀)
  rw [RCLike.ofReal_real_eq_id, id] at hsing
  rw [hasEigenvalue_iff, not_not, ← hsing,
    hT.pointSpectralSubspace_eq_eigenvectorSpan finrank_euclideanSpace]
  have hempty : {j | hT.eigenvalues finrank_euclideanSpace j ∈ ({θ₀} : Set ℝ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun j hj ↦ hne j hj
  rw [hempty, hT.eigenvectorSpan_empty]

/-- The orthogonal projection onto the top eigenspace depends continuously on `s ∈ [0, 1]`. Near
`s₀` the top eigenspace is the positive spectral subspace of `splitPath H K s - θ₀` for a fixed
`θ₀` inside the spectral gap at `s₀`, and these projections depend smoothly on `s`. -/
private theorem continuousWithinAt_starProjection_splitSpace {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousWithinAt (fun s ↦ (splitSpace H K δ s).starProjection) (Set.Icc 0 1) s₀ := by
  set θ : ℝ → ℝ := fun s ↦ (1 - s) * δ + s * #K
  have hθ : Continuous θ := by fun_prop
  set θ₀ := (θ s₀ + splitEig H K s₀ i) / 2
  have hgap := lt_splitEig hout hv₀ hi hδ hs₀
  set N := {s | θ s < θ₀} ∩ {s | θ₀ < splitEig H K s i}
  have hN : IsOpen N := (isOpen_lt hθ continuous_const).inter
    (isOpen_lt continuous_const (continuous_splitEig_apply i))
  have hs₀N : s₀ ∈ N := ⟨by simp only [Set.mem_ofPred_eq, θ₀]; linarith,
    by simp only [Set.mem_ofPred_eq, θ₀]; linarith⟩
  set A : ℝ → EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
    fun s ↦ splitPath H K s - θ₀ • ContinuousLinearMap.id ℝ _
  have hself (s : ℝ) : IsSelfAdjoint (A s) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (ContinuousLinearMap.isSymmetric_sub_smul_id (isSymmetric_splitPath H K s) (by simp))
  have hAd : ContDiffOn ℝ 0 A (N ∩ Set.Icc 0 1) := by
    have : ContDiff ℝ 0 A := by
      unfold A splitPath
      fun_prop
    exact this.contDiffOn
  have hcont := (hAd.starProjection_pointSpectralSubspace_Ioi_zero (fun s _ ↦ hself s)
    fun s hs ↦ isUnit_splitPath_sub hKc hout hv₀ hi hδ hs.2 hs.1.1 hs.1.2).continuousOn
  have hset : N ∩ Set.Icc 0 1 ∈ nhdsWithin s₀ (Set.Icc 0 1) :=
    Set.inter_comm _ _ ▸ inter_mem_nhdsWithin _ (hN.mem_nhds hs₀N)
  refine ((hcont.congr fun s hs ↦ ?_) s₀ ⟨hs₀N, hs₀⟩).mono_of_mem_nhdsWithin hset
  rw [splitSpace_eq_pointSpectralSubspace_sub hKc hout hv₀ hi hδ hs.2 hs.1.1 hs.1.2]

/-- Each entry of `splitVec H K δ s k` depends continuously on `s ∈ [0, 1]`. -/
private theorem continuousOn_splitVec_apply (k : K) (v : V) :
    ContinuousOn (fun s ↦ splitVec H K δ s k v) (Set.Icc 0 1) := by
  intro s₀ hs₀
  have hP := continuousWithinAt_starProjection_splitSpace hKc hout hv₀ hi hδ hs₀
  have hB : ContinuousWithinAt (splitBlock H K δ) (Set.Icc 0 1) s₀ :=
    continuousWithinAt_pi.2 fun j ↦ continuousWithinAt_pi.2 fun k ↦
      (EuclideanSpace.proj (j : V)).continuous.continuousAt.comp_continuousWithinAt
        (hP.clm_apply continuousWithinAt_const)
  have hdet : ContinuousAt Ring.inverse (splitBlock H K δ s₀).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (det_splitBlock_ne_zero hKc hout hv₀ hi hδ hs₀)
  have hinv : ContinuousWithinAt (fun s ↦ (splitBlock H K δ s)⁻¹) (Set.Icc 0 1) s₀ :=
    (continuousAt_matrix_inv _ hdet).comp_continuousWithinAt hB
  have hsum : ContinuousWithinAt
      (fun s ↦ ∑ j : K, (splitBlock H K δ s)⁻¹ j k • EuclideanSpace.single (j : V) (1 : ℝ))
      (Set.Icc 0 1) s₀ :=
    tendsto_finsetSum _ fun j _ ↦
      (((continuous_apply k).comp (continuous_apply j) :
        Continuous fun M : Matrix K K ℝ ↦ M j k).continuousAt.comp_continuousWithinAt hinv).smul
        continuousWithinAt_const
  exact (EuclideanSpace.proj v).continuous.continuousAt.comp_continuousWithinAt
    (hP.clm_apply hsum)

end Continuity

/-! ### Bai's sign lemma -/

/-- **Bai's sign lemma for split graphs** (Brouwer–Haemers, Lemma 3.11.4). Let `K` be a clique of
`H` whose complement is an independent set, and suppose that every vertex outside `K` has degree
at most `δ`, where `δ < ν_{#K}` (the Laplacian eigenvalue at index `i`, `i + 1 = #K`). Let `w` lie
in the span `W` of the Laplacian eigenvectors with eigenvalue above `δ`. If `w` is nonnegative on
`K`, then it is nonpositive outside `K`.

Equivalently, writing `W` as the column space of `[[I], [X]]` in the blocks of `K` and its
complement, `X ≤ 0` entrywise. The proof deforms `H` into the complete split graph `J` with clique
`K` along the weighted graphs `(1 - s) H + s J`, whose spectral gap at index `#K` persists, and
follows the sign of `X` from `s = 1`, where `X = -1 / (n - #K)`, back to `s = 0`. -/
theorem IsClique.apply_nonpos_of_mem_pointSpectralSubspace (hK : H.IsClique (K : Set V))
    (hKc : H.IsIndepSet (K : Set V)ᶜ) {δ : ℝ} (hout : ∀ v ∉ K, (H.degree v : ℝ) ≤ δ)
    {i : Fin (Fintype.card V)} (hi : (i : ℕ) + 1 = #K) (hδ : δ < H.lapEigenvalues i)
    {w : EuclideanSpace ℝ V}
    (hw : w ∈ pointSpectralSubspace (toEuclideanLin (H.lapMatrix ℝ)) (Set.Ioi δ))
    (hwK : ∀ k ∈ K, 0 ≤ w k) {v : V} (hv : v ∉ K) : w v ≤ 0 := by
  -- The largest entry outside `K` of the vectors `splitVec H K δ s k`.
  have hne : (univ : Finset ((Kᶜ : Finset V) × K)).Nonempty := by
    obtain ⟨k, hk⟩ := card_pos.1 (show 0 < #K by omega)
    exact ⟨(⟨v, mem_compl.2 hv⟩, ⟨k, hk⟩), mem_univ _⟩
  set F : ℝ → ℝ := fun s ↦ univ.sup' hne fun p ↦ splitVec H K δ s p.2 p.1
  have hF : ContinuousOn F (Set.Icc 0 1) :=
    ContinuousOn.finset_sup'_apply hne fun p _ ↦
      continuousOn_splitVec_apply hKc hout hv hi hδ p.2 p.1
  have hvec (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (k : K) (j : V) (hj : j ∈ K) :
      splitVec H K δ s k j = if j = k then 1 else 0 :=
    splitVec_apply_of_mem hKc hout hv hi hδ hs k hj
  have hF1 : F 1 < 0 :=
    (sup'_lt_iff hne).2 fun p _ ↦ splitVec_one_neg hKc hout hv hi hδ (fun k ↦ splitVec_mem _ k)
      (hvec 1 ⟨zero_le_one, le_rfl⟩) p.2 (mem_compl.1 p.1.property)
  -- By the intermediate value theorem, `F` cannot become positive on `[0, 1]`: at a zero of `F`
  -- in `(0, 1]` all entries outside `K` are nonpositive, hence negative.
  have hF0 : F 0 ≤ 0 := by
    by_contra h
    obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc' zero_le_one hF ⟨hF1.le, (not_le.1 h).le⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact h hFs.le
    have hle : ∀ k : K, ∀ u ∉ K, splitVec H K δ s k u ≤ 0 := fun k u hu ↦
      hFs ▸ le_sup' (fun p : (Kᶜ : Finset V) × K ↦ splitVec H K δ s p.2 p.1)
        (mem_univ (⟨u, mem_compl.2 hu⟩, k))
    have hneg := (sup'_lt_iff hne).2 fun p _ ↦ splitVec_neg hK hKc hout hv hi hδ
      ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩ (fun k ↦ splitVec_mem _ k) (hvec s hs) hle p.2
      (v := p.1) (mem_compl.1 p.1.property)
    exact hneg.ne hFs
  have hs0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hw0 : w ∈ splitSpace H K δ 0 := by
    rw [splitSpace, splitPath_zero]
    simpa using hw
  rw [eq_sum_of_mem_splitSpace hKc hout hv hi hδ hs0 (fun k ↦ splitVec_mem _ k) (hvec 0 hs0) hw0]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hwK k k.property)
    ((le_sup' (fun p : (Kᶜ : Finset V) × K ↦ splitVec H K δ 0 p.2 p.1)
      (mem_univ (⟨v, mem_compl.2 hv⟩, k))).trans hF0)

end SimpleGraph
