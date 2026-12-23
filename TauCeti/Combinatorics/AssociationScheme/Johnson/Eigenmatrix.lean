/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.Idempotents
public import TauCeti.Combinatorics.AssociationScheme.Johnson.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Data.Nat.Choose.Unimodal
import TauCeti.Data.Set.PowersetCard
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The eigenmatrix of the Johnson association scheme

For a finite type `α` with `2 * k ≤ Fintype.card α`, the Johnson relations on the `k`-element
subsets of `α` form a symmetric association scheme with `k` classes, and its primitive
idempotents can be indexed as `E_0, …, E_k` so that `P_ji = eberlein (Fintype.card α) k i j`
for all `i, j ≤ k`, the trace of `E_0 + ⋯ + E_j` is `(Fintype.card α).choose j`, and the range
of `E_0 + ⋯ + E_j` is spanned by the vectors `containsVec k T` over all `j`-element subsets `T`
of `α`.

The proof decomposes the containment filtration into the common eigenspaces of the adjacency
matrices, aligns an arbitrary primitive idempotent family with those eigenspaces through its
action scalars, and reads off the eigenmatrix, trace and range clauses.

## Main results

* `TauCeti.johnson_eigenmatrix_general`: the eigenmatrix theorem for any finite ground type.
* `TauCeti.johnson_eigenmatrix`: the roadmap-target specialization to `Fin n`.

## References

* P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips Res.
  Rep. Suppl. 10 (1973), §4.2.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §12.4.2.
-/

public section

open Matrix

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- The class function of the Johnson scheme on the `k`-subsets of `α`, with `α` and `k` explicit.
-/
private abbrev JRel (α : Type*) [DecidableEq α] (k : ℕ) :
    Set.powersetCard α k → Set.powersetCard α k → Fin (k + 1) :=
  johnsonRel (α := α)

/-- For `2k ≤ |α|` the Johnson relations form an association scheme. -/
private theorem isAssocScheme_JRel (hn : 2 * k ≤ Fintype.card α) :
    IsAssocScheme (JRel α k) := by
  simpa [JRel] using isAssocScheme_johnsonRel (α := α) (k := k) hn

/-- Real functions on the `k`-subsets of `α`. -/
private abbrev JX (α : Type*) (k : ℕ) := Set.powersetCard α k → ℝ

/-- Real matrices indexed by the `k`-subsets of `α`. -/
private abbrev JMat (α : Type*) (k : ℕ) :=
  Matrix (Set.powersetCard α k) (Set.powersetCard α k) ℝ

/-- The layer `U_j` of the containment filtration: the span of the vectors `T.containsVec k` with
`#T = j`. -/
private noncomputable def johnsonLayer (α : Type*) [DecidableEq α] (k j : ℕ) :
    Submodule ℝ (JX α k) :=
  Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)

omit [Fintype α] in
/-- Unfolds `johnsonLayer` to the span defining it. -/
private theorem johnsonLayer_def (j : ℕ) : johnsonLayer α k j =
      Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k) :=
  rfl

omit [Fintype α] in
/-- The bottom layer `U_0` is spanned by the constant function `1`. -/
private theorem johnsonLayer_zero :
    johnsonLayer α k 0 = Submodule.span ℝ {(1 : Set.powersetCard α k → ℝ)} := by
  rw [johnsonLayer_def]
  congr 1
  ext v
  constructor
  · rintro ⟨T, rfl⟩
    rw [Set.mem_singleton_iff]
    change T.val.containsVec k = 1
    have hT : T.val = ∅ := Finset.card_eq_zero.mp T.property
    rw [hT, Finset.containsVec_empty]
  · rintro rfl
    exact ⟨⟨∅, by simp⟩, by simp⟩

omit [Fintype α] in
/-- The members of `U_0` are the constant functions. -/
private theorem mem_johnsonLayer_zero_iff (v : Set.powersetCard α k → ℝ) :
    v ∈ johnsonLayer α k 0 ↔ ∃ c : ℝ, c • (1 : Set.powersetCard α k → ℝ) = v := by
  rw [johnsonLayer_zero, Submodule.mem_span_singleton]

omit [Fintype α] in
/-- The top layer `U_k` is the whole function space. -/
private theorem johnsonLayer_top [Finite α] : johnsonLayer α k k = ⊤ := by
  rw [johnsonLayer_def]
  exact Finset.span_range_containsVec_self_eq_top (α := α) k

/-- For `j ≤ k` and `2k ≤ |α|` the layer `U_j` has dimension `C(|α|, j)`. -/
private theorem johnsonLayer_finrank {j : ℕ} (hj : j ≤ k) (hn : 2 * k ≤ Fintype.card α) :
    Module.finrank ℝ (johnsonLayer α k j) = (Fintype.card α).choose j := by
  rw [johnsonLayer_def]
  have h : j + k ≤ Fintype.card α := by omega
  simpa using Finset.finrank_span_range_containsVec (α := α) (j := j) hj h

omit [Fintype α] in
/-- The layers increase: `U_i ≤ U_j` for `i ≤ j ≤ k`. -/
private theorem johnsonLayer_mono [Finite α] {i j : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    johnsonLayer α k i ≤ johnsonLayer α k j := by
  rw [johnsonLayer_def, johnsonLayer_def]
  exact Finset.span_range_containsVec_mono hij hjk

/-- The matrix of class `i` acts on `U_(j + 1) / U_j` as the Eberlein value of index `j + 1`. -/
private theorem adjMat_johnsonLayer_sub_eberlein_mem (i : Fin (k + 1)) {j : ℕ}
    {v : Set.powersetCard α k → ℝ} (hv : v ∈ johnsonLayer α k (j + 1)) :
    adjMat (JRel α k) i *ᵥ v -
        (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • v ∈
      johnsonLayer α k j := by
  rw [johnsonLayer_def]
  simpa [JRel] using
    adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec (α := α) i
      (j := j) hv

/-- The matrix of class `i` acts on `U_0` as the Eberlein value of index `0`, the valency. -/
private theorem adjMat_johnsonLayer_zero (hn : 2 * k ≤ Fintype.card α)
    (i : Fin (k + 1)) {v : Set.powersetCard α k → ℝ}
    (hv : v ∈ johnsonLayer α k 0) :
    adjMat (JRel α k) i *ᵥ v = (eberlein (Fintype.card α) k i.val 0 : ℝ) • v := by
  have h : IsAssocScheme (JRel α k) := isAssocScheme_JRel hn
  rcases (mem_johnsonLayer_zero_iff v).1 hv with ⟨c, rfl⟩
  have hk : k ≤ Fintype.card α := by omega
  have hev : valency (JRel α k) i = (eberlein (Fintype.card α) k i.val 0 : ℝ) := by
    rw [show JRel α k = johnsonRel (α := α) from rfl]
    rw [valency_johnsonRel (α := α) hk i, eberlein_zero_right]
    simp
  have hone : adjMat (JRel α k) i *ᵥ (1 : Set.powersetCard α k → ℝ) =
      (eberlein (Fintype.card α) k i.val 0 : ℝ) • (1 : Set.powersetCard α k → ℝ) := by
    funext x
    have hrow : (adjMat (JRel α k) i *ᵥ (1 : Set.powersetCard α k → ℝ)) x =
        valency (JRel α k) i := by
      rw [show JRel α k = johnsonRel (α := α) from rfl]
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      exact h.sum_adjMat_apply_eq_valency i x
    simp [hrow, hev]
  calc
    adjMat (JRel α k) i *ᵥ (c • 1) =
        c • (adjMat (JRel α k) i *ᵥ (1 : Set.powersetCard α k → ℝ)) :=
      Matrix.mulVec_smul _ _ _
    _ = c • ((eberlein (Fintype.card α) k i.val 0 : ℝ) • (1 : Set.powersetCard α k → ℝ)) := by
      rw [hone]
    _ = (eberlein (Fintype.card α) k i.val 0 : ℝ) • (c • (1 : Set.powersetCard α k → ℝ)) := by
      rw [smul_smul, smul_smul, mul_comm]

/-- The part `V_j` of the layer `U_j` on which the matrix of every class `i` acts as the Eberlein
value of `i` and `j`. -/
private noncomputable def johnsonEigenspace (α : Type*) [Fintype α] [DecidableEq α] (k j : ℕ) :
    Submodule ℝ (JX α k) :=
  johnsonLayer α k j ⊓ ⨅ i : Fin (k + 1),
    LinearMap.ker (Matrix.mulVecLin (adjMat (JRel α k) i) -
      (eberlein (Fintype.card α) k i.val j : ℝ) •
        (LinearMap.id : JX α k →ₗ[ℝ]
          JX α k))

/-- Membership in `V_j`: lying in `U_j` and being an eigenvector of the matrix of every class for
its Eberlein value of index `j`. -/
private theorem mem_johnsonEigenspace {j : ℕ} {v : Set.powersetCard α k → ℝ} :
    v ∈ johnsonEigenspace α k j ↔ v ∈ johnsonLayer α k j ∧ ∀ i : Fin (k + 1),
        adjMat (JRel α k) i *ᵥ v = (eberlein (Fintype.card α) k i.val j : ℝ) • v := by
  simp [johnsonEigenspace, sub_eq_zero]

/-- The eigenspace `V_j` lies in the layer `U_j`. -/
private theorem johnsonEigenspace_le_layer (j : ℕ) :
    johnsonEigenspace α k j ≤ johnsonLayer α k j :=
  inf_le_left

/-- The matrix of class `i` acts on `V_j` as the Eberlein value of `i` and `j`. -/
private theorem adjMat_mulVec_eq_smul_of_mem_johnsonEigenspace {j : ℕ}
    {v : Set.powersetCard α k → ℝ}
    (hv : v ∈ johnsonEigenspace α k j) (i : Fin (k + 1)) :
    adjMat (JRel α k) i *ᵥ v = (eberlein (Fintype.card α) k i.val j : ℝ) • v :=
  ((mem_johnsonEigenspace).1 hv).2 i

/-- The eigenspace `V_0` is the whole bottom layer `U_0`. -/
private theorem johnsonEigenspace_zero_eq_layer (hn : 2 * k ≤ Fintype.card α) :
    johnsonEigenspace α k 0 = johnsonLayer α k 0 := by
  refine le_antisymm inf_le_left ?_
  intro v hv
  refine (mem_johnsonEigenspace).2 ⟨hv, fun i => ?_⟩
  exact adjMat_johnsonLayer_zero hn i hv

/-- The eigenspaces `V_0, …, V_j` are independent: they belong to distinct eigenvalues of the matrix
of class `1`. -/
private theorem johnsonEigenspace_iSupIndep {j : ℕ} (hj : j + 1 ≤ k) :
    iSupIndep (fun l : Fin (j + 1) => johnsonEigenspace α k l.val) := by
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let f : Module.End ℝ (JX α k) := Matrix.toLin' (adjMat (JRel α k) i1)
  have hle : (fun l : Fin (j + 1) => johnsonEigenspace α k l.val) ≤
      (fun l : Fin (j + 1) => f.eigenspace (eberlein (Fintype.card α) k 1 l.val : ℝ)) := by
    intro l v hv
    rw [Module.End.mem_eigenspace_iff]
    have hA := adjMat_mulVec_eq_smul_of_mem_johnsonEigenspace hv i1
    simpa [f, i1, Matrix.toLin'_apply'] using hA
  have hinj : Function.Injective (fun l : Fin (j + 1) =>
      (eberlein (Fintype.card α) k 1 l.val : ℝ)) := by
    intro l m hlm
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : eberlein (Fintype.card α) k 1 m.val <
          eberlein (Fintype.card α) k 1 l.val := eberlein_one_lt hlt (by omega)
      have hcast : (eberlein (Fintype.card α) k 1 m.val : ℝ) <
          (eberlein (Fintype.card α) k 1 l.val : ℝ) := by exact_mod_cast hlt'
      linarith
    · have hlt' : eberlein (Fintype.card α) k 1 l.val <
          eberlein (Fintype.card α) k 1 m.val := eberlein_one_lt hgt (by omega)
      have hcast : (eberlein (Fintype.card α) k 1 l.val : ℝ) <
          (eberlein (Fintype.card α) k 1 m.val : ℝ) := by exact_mod_cast hlt'
      linarith
  exact ((Module.End.eigenspaces_iSupIndep f).comp hinj).mono hle

/-- If vectors of `V_0, …, V_j` sum to zero, then each of them is zero. -/
private theorem johnsonEigenspace_sum_eq_zero {j : ℕ} (hj : j + 1 ≤ k)
    {u : Fin (j + 1) → JX α k}
    (hu : ∀ l, u l ∈ johnsonEigenspace α k l.val)
    (hsum : (∑ l, u l) = 0) : ∀ l, u l = 0 := by
  have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
    (p := fun l : Fin (j + 1) => johnsonEigenspace α k l.val)).1
    (johnsonEigenspace_iSupIndep hj) Finset.univ u (fun l _ => hu l) (by simpa using hsum)
  simpa using hind

/-- Base case of the decomposition of `U_j` into eigenspaces: every vector of `U_0` lies in `V_0`.
-/
private theorem johnsonLayer_decomp_zero (hn : 2 * k ≤ Fintype.card α) :
    ∀ v ∈ johnsonLayer α k 0, ∃ w : Fin 1 → JX α k,
      (∀ l : Fin 1, w l ∈ johnsonEigenspace α k l.val) ∧ v = ∑ l : Fin 1, w l := by
  intro v hv
  refine ⟨fun _ => v, ?_, by simp⟩
  intro l
  have hl : l = 0 := Fin.ext (by omega)
  subst hl
  simpa [johnsonEigenspace_zero_eq_layer hn] using hv

/-- If `w` is an eigenvector of `A_1` for the Eberlein value of index `j + 1`, then so is `A_i w`
minus the Eberlein multiple of `w` for class `i`, because `A_1` and `A_i` commute. -/
private theorem adjMat_sub_eberlein_comm_eigen (hn : 2 * k ≤ Fintype.card α) {j : ℕ}
    (hj : j + 1 ≤ k) (i : Fin (k + 1)) {w : JX α k}
    (hwA1 : adjMat (JRel α k) ⟨1, by omega⟩ *ᵥ w =
      (eberlein (Fintype.card α) k 1 (j + 1) : ℝ) • w) :
    adjMat (JRel α k) ⟨1, by omega⟩ *ᵥ
        (adjMat (JRel α k) i *ᵥ w - (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • w) =
      (eberlein (Fintype.card α) k 1 (j + 1) : ℝ) •
        (adjMat (JRel α k) i *ᵥ w - (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • w) := by
  have h : IsAssocScheme (JRel α k) := isAssocScheme_JRel hn
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let lam : ℕ → ℝ := fun m => (eberlein (Fintype.card α) k 1 m : ℝ)
  have hwA1' : adjMat (JRel α k) i1 *ᵥ w = lam (j + 1) • w := by
    simpa [i1, lam] using hwA1
  have hcomm : adjMat (JRel α k) i1 * adjMat (JRel α k) i =
      adjMat (JRel α k) i * adjMat (JRel α k) i1 := h.adjMat_mul_comm i1 i
  calc
    adjMat (JRel α k) i1 *ᵥ
        (adjMat (JRel α k) i *ᵥ w - (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • w)
        = adjMat (JRel α k) i1 *ᵥ (adjMat (JRel α k) i *ᵥ w) -
            (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • (adjMat (JRel α k) i1 *ᵥ w) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    _ = (adjMat (JRel α k) i1 * adjMat (JRel α k) i) *ᵥ w -
          (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • (adjMat (JRel α k) i1 *ᵥ w) := by
          rw [Matrix.mulVec_mulVec]
    _ = (adjMat (JRel α k) i * adjMat (JRel α k) i1) *ᵥ w -
          (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • (adjMat (JRel α k) i1 *ᵥ w) := by
          rw [hcomm]
    _ = adjMat (JRel α k) i *ᵥ (adjMat (JRel α k) i1 *ᵥ w) -
          (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • (adjMat (JRel α k) i1 *ᵥ w) := by
          rw [← Matrix.mulVec_mulVec]
    _ = adjMat (JRel α k) i *ᵥ (lam (j + 1) • w) -
          (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • (lam (j + 1) • w) := by
          rw [hwA1']
    _ = lam (j + 1) • (adjMat (JRel α k) i *ᵥ w) -
          (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • (lam (j + 1) • w) := by
          rw [Matrix.mulVec_smul]
    _ = lam (j + 1) • (adjMat (JRel α k) i *ᵥ w) -
          lam (j + 1) • ((eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • w) := by
          rw [smul_smul, smul_smul,
            mul_comm (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) (lam (j + 1))]
    _ = lam (j + 1) • (adjMat (JRel α k) i *ᵥ w -
          (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • w) := by
          conv_rhs => rw [smul_sub]

/-- An eigenvector of `A_1` in `U_(j + 1)` for the Eberlein value of index `j + 1` lies in `V_(j +
1)`, provided that every vector of `U_j` is a sum of vectors of `V_0, …, V_j`. -/
private theorem mem_johnsonEigenspace_succ_of_action
    (hn : 2 * k ≤ Fintype.card α) {j : ℕ} (hj : j + 1 ≤ k)
    {w : JX α k} (hwU : w ∈ johnsonLayer α k (j + 1))
    (hwA1 : adjMat (JRel α k) ⟨1, by omega⟩ *ᵥ w = (eberlein (Fintype.card α) k 1 (j + 1) : ℝ) • w)
    (hex : ∀ v ∈ johnsonLayer α k j, ∃ u : Fin (j + 1) → JX α k,
      (∀ l, u l ∈ johnsonEigenspace α k l.val) ∧ v = ∑ l, u l) :
    w ∈ johnsonEigenspace α k (j + 1) := by
  refine (mem_johnsonEigenspace).2 ⟨hwU, fun i => ?_⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let lam : ℕ → ℝ := fun m => (eberlein (Fintype.card α) k 1 m : ℝ)
  have hziU : adjMat (JRel α k) i *ᵥ w - (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • w ∈
      johnsonLayer α k j := by
    simpa using adjMat_johnsonLayer_sub_eberlein_mem i (j := j) hwU
  obtain ⟨u, hu_mem, hu_sum⟩ := hex _ hziU
  have hzi_eigen := adjMat_sub_eberlein_comm_eigen hn hj i hwA1
  have hsum_zero : ∑ l : Fin (j + 1), (lam l.val - lam (j + 1)) • u l = 0 := by
    have hcalc : adjMat (JRel α k) i1 *ᵥ (∑ l, u l) - lam (j + 1) • (∑ l, u l) =
        ∑ l : Fin (j + 1), (lam l.val - lam (j + 1)) • u l := by
      rw [Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      have hAu : adjMat (JRel α k) i1 *ᵥ u l = lam l.val • u l := by
        simpa [lam, i1] using adjMat_mulVec_eq_smul_of_mem_johnsonEigenspace (hu_mem l) i1
      rw [hAu, ← sub_smul]
    have hzero : adjMat (JRel α k) i1 *ᵥ (∑ l, u l) - lam (j + 1) • (∑ l, u l) = 0 := by
      rw [← hu_sum]
      simpa [i1, lam, sub_eq_zero] using hzi_eigen
    rw [← hcalc]
    exact hzero
  have hcoeff_zero : ∀ l : Fin (j + 1), (lam l.val - lam (j + 1)) • u l = 0 :=
    johnsonEigenspace_sum_eq_zero hj
      (fun l => Submodule.smul_mem _ _ (hu_mem l)) hsum_zero
  have hu_zero : ∀ l : Fin (j + 1), u l = 0 := fun l =>
    (smul_eq_zero.mp (hcoeff_zero l)).resolve_left (eberlein_one_sub_ne l.isLt hj)
  have hzi_zero : adjMat (JRel α k) i *ᵥ w -
      (eberlein (Fintype.card α) k i.val (j + 1) : ℝ) • w = 0 := by
    rw [hu_sum]
    simp [hu_zero]
  exact sub_eq_zero.mp hzi_zero

/-- The inverse of the difference of the Eberlein values of class `1` of index `l` and `j + 1`. -/
private noncomputable def eberleinCoeff (α : Type*) [Fintype α] (k : ℕ) {j : ℕ}
    (l : Fin (j + 1)) : ℝ :=
  ((eberlein (Fintype.card α) k 1 l.val : ℝ) - (eberlein (Fintype.card α) k 1 (j + 1) : ℝ))⁻¹

/-- If `(A_1 - θ) v` is a sum of vectors `wz l` of the eigenspaces `V_l` with `l ≤ j`, where `θ` is
the Eberlein value of index `j + 1`, then the combination of the `wz l` with coefficients
`eberleinCoeff` has the same image as `v` under `A_1 - θ`. -/
private theorem adjMat_preimage_sum {j : ℕ} (hj : j + 1 ≤ k)
    {v : JX α k} {wz : Fin (j + 1) → JX α k} (hwz_mem : ∀ l, wz l ∈ johnsonEigenspace α k l.val)
    (hwz_sum : adjMat (JRel α k) ⟨1, by omega⟩ *ᵥ v -
        (eberlein (Fintype.card α) k 1 (j + 1) : ℝ) • v = ∑ l, wz l) :
      adjMat (JRel α k) ⟨1, by omega⟩ *ᵥ
          (∑ l : Fin (j + 1), eberleinCoeff α k l • wz l) -
        (eberlein (Fintype.card α) k 1 (j + 1) : ℝ) •
          (∑ l : Fin (j + 1), eberleinCoeff α k l • wz l) =
      adjMat (JRel α k) ⟨1, by omega⟩ *ᵥ v -
        (eberlein (Fintype.card α) k 1 (j + 1) : ℝ) • v := by
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let lam : ℕ → ℝ := fun m => (eberlein (Fintype.card α) k 1 m : ℝ)
  have hterm (l : Fin (j + 1)) :
      adjMat (JRel α k) i1 *ᵥ (eberleinCoeff α k l • wz l) -
        lam (j + 1) • (eberleinCoeff α k l • wz l) = wz l := by
    have hA : adjMat (JRel α k) i1 *ᵥ wz l = lam l.val • wz l := by
      simpa [lam, i1] using adjMat_mulVec_eq_smul_of_mem_johnsonEigenspace (hwz_mem l) i1
    calc
      adjMat (JRel α k) i1 *ᵥ (eberleinCoeff α k l • wz l) -
          lam (j + 1) • (eberleinCoeff α k l • wz l)
          = (lam l.val - lam (j + 1)) • (eberleinCoeff α k l • wz l) := by
            rw [Matrix.mulVec_smul, hA, smul_smul, smul_smul,
              mul_comm (eberleinCoeff α k l) (lam l.val), ← sub_smul, smul_smul, sub_mul]
      _ = wz l := by
            rw [smul_smul]
            simp only [eberleinCoeff]
            rw [mul_inv_cancel₀ (eberlein_one_sub_ne l.isLt hj), one_smul]
  calc
    adjMat (JRel α k) i1 *ᵥ (∑ l : Fin (j + 1), eberleinCoeff α k l • wz l) -
        lam (j + 1) • (∑ l : Fin (j + 1), eberleinCoeff α k l • wz l)
        = ∑ l : Fin (j + 1),
            (adjMat (JRel α k) i1 *ᵥ (eberleinCoeff α k l • wz l) -
              lam (j + 1) • (eberleinCoeff α k l • wz l)) := by
          simp [Matrix.mulVec_sum, Finset.smul_sum, Finset.sum_sub_distrib]
    _ = ∑ l : Fin (j + 1), wz l := Finset.sum_congr rfl fun l _ => hterm l
    _ = adjMat (JRel α k) i1 *ᵥ v - lam (j + 1) • v := hwz_sum.symm

/-- In the situation of `adjMat_preimage_sum`, the combination `y` lies in `U_j`, and `v - y` is an
eigenvector of `A_1` for the Eberlein value of index `j + 1`. -/
private theorem exists_johnsonLayer_preimage {j : ℕ} (hj : j + 1 ≤ k)
    {v : JX α k} {wz : Fin (j + 1) → JX α k}
    (hwz_mem : ∀ l, wz l ∈ johnsonEigenspace α k l.val)
    (hwz_sum : adjMat (JRel α k) ⟨1, by omega⟩ *ᵥ v -
        (eberlein (Fintype.card α) k 1 (j + 1) : ℝ) • v = ∑ l, wz l) :
      ∃ y : JX α k, y ∈ johnsonLayer α k j ∧
        y = (∑ l : Fin (j + 1), eberleinCoeff α k l • wz l) ∧
        adjMat (JRel α k) ⟨1, by omega⟩ *ᵥ (v - y) =
          (eberlein (Fintype.card α) k 1 (j + 1) : ℝ) • (v - y) := by
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let lam : ℕ → ℝ := fun m => (eberlein (Fintype.card α) k 1 m : ℝ)
  let y : JX α k := ∑ l : Fin (j + 1), eberleinCoeff α k l • wz l
  have hyU : y ∈ johnsonLayer α k j := by
    refine Submodule.sum_mem _ fun l _ => ?_
    exact Submodule.smul_mem _ _
      (johnsonLayer_mono (i := l.val) (j := j) (by omega) (by omega)
        (johnsonEigenspace_le_layer l.val (hwz_mem l)))
  have hy_action := adjMat_preimage_sum hj hwz_mem hwz_sum
  refine ⟨y, hyU, rfl, ?_⟩
  have hzero : adjMat (JRel α k) i1 *ᵥ (v - y) - lam (j + 1) • (v - y) = 0 := by
    have h' : adjMat (JRel α k) i1 *ᵥ (v - y) - lam (j + 1) • (v - y) =
        (adjMat (JRel α k) i1 *ᵥ v - lam (j + 1) • v) -
          (adjMat (JRel α k) i1 *ᵥ y - lam (j + 1) • y) := by
      simp only [Matrix.mulVec_sub, smul_sub]
      abel
    rw [h', hy_action, sub_self]
  exact sub_eq_zero.mp hzero

/-- Induction step of the decomposition: if every vector of `U_j` is a sum of vectors of `V_0, …,
V_j`, then every vector of `U_(j + 1)` is a sum of vectors of `V_0, …, V_(j + 1)`. -/
private theorem johnsonLayer_decomp_step_exists
    (hn : 2 * k ≤ Fintype.card α) {j : ℕ} (hj : j + 1 ≤ k)
    {v : JX α k} (hv : v ∈ johnsonLayer α k (j + 1))
    (hex : ∀ v ∈ johnsonLayer α k j, ∃ w : Fin (j + 1) → JX α k,
      (∀ l, w l ∈ johnsonEigenspace α k l.val) ∧ v = ∑ l, w l) :
    ∃ w : Fin (j + 2) → JX α k, (∀ l, w l ∈ johnsonEigenspace α k l.val) ∧ v = ∑ l, w l := by
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let z : JX α k := adjMat (JRel α k) i1 *ᵥ v - (eberlein (Fintype.card α) k 1 (j + 1) : ℝ) • v
  have hzU : z ∈ johnsonLayer α k j := by
    simpa [z, i1] using adjMat_johnsonLayer_sub_eberlein_mem i1 (j := j) hv
  obtain ⟨wz, hwz_mem, hwz_sum⟩ := hex z hzU
  obtain ⟨y, hyU, hy_eq, hyA⟩ := exists_johnsonLayer_preimage hj hwz_mem hwz_sum
  let w : JX α k := v - y
  have hwU : w ∈ johnsonLayer α k (j + 1) :=
    Submodule.sub_mem _ hv (johnsonLayer_mono (by omega) hj hyU)
  have hwA1 : adjMat (JRel α k) i1 *ᵥ w = (eberlein (Fintype.card α) k 1 (j + 1) : ℝ) • w := by
    simpa [w, i1] using hyA
  have hw_mem : w ∈ johnsonEigenspace α k (j + 1) := by
    refine mem_johnsonEigenspace_succ_of_action hn hj hwU ?_ hex
    simpa [i1] using hwA1
  let yvec : Fin (j + 2) → JX α k :=
    Fin.snoc (fun l : Fin (j + 1) => eberleinCoeff α k l • wz l) w
  refine ⟨yvec, ?_, ?_⟩
  · intro l
    refine Fin.lastCases ?_ ?_ l
    · simpa [yvec, Fin.snoc_last, Fin.val_last] using hw_mem
    · intro l0
      simpa [yvec, Fin.snoc_castSucc] using
        Submodule.smul_mem _ (eberleinCoeff α k l0) (hwz_mem l0)
  · have hsum_cast : (∑ l : Fin (j + 2), yvec l) =
        (∑ l : Fin (j + 1), eberleinCoeff α k l • wz l) + w := by
      rw [Fin.sum_univ_castSucc (n := j + 1)]
      simp [yvec, Fin.snoc_castSucc, Fin.snoc_last]
    calc
      v = y + w := by simp [w]
      _ = (∑ l : Fin (j + 1), eberleinCoeff α k l • wz l) + w := by rw [hy_eq]
      _ = ∑ l : Fin (j + 2), yvec l := hsum_cast.symm

/-- For `j ≤ k`, every vector of `U_j` is a sum of vectors of `V_0, …, V_j`. -/
private theorem johnsonLayer_decomp_aux (hn : 2 * k ≤ Fintype.card α) :
    ∀ j, j ≤ k → ∀ v ∈ johnsonLayer α k j, ∃ w : Fin (j + 1) → JX α k,
      (∀ l : Fin (j + 1), w l ∈ johnsonEigenspace α k l.val) ∧
        v = ∑ l : Fin (j + 1), w l := by
  intro j
  induction j with
  | zero => intro _ v hv; exact johnsonLayer_decomp_zero hn v hv
  | succ j ih =>
    intro hj v hv
    have hj' : j ≤ k := by omega
    exact johnsonLayer_decomp_step_exists hn hj hv (ih hj')

/-- The eigenspaces `V_0, …, V_k` are nonzero, since the dimensions of the layers increase strictly.
-/
private theorem johnsonEigenspace_ne_bot
    (hn : 2 * k ≤ Fintype.card α) {j : ℕ} (hj : j ≤ k) :
    johnsonEigenspace α k j ≠ ⊥ := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [johnsonEigenspace_zero_eq_layer hn]
    intro hbot
    have hk : k ≤ Fintype.card α := by omega
    have hX : Nonempty (Set.powersetCard α k) := by
      rw [← Fintype.card_pos_iff, Set.powersetCard.fintypeCard]
      exact Nat.choose_pos hk
    obtain ⟨x⟩ := hX
    have h1 : (1 : Set.powersetCard α k → ℝ) ∈ johnsonLayer α k 0 := by
      rw [mem_johnsonLayer_zero_iff]
      exact ⟨1, one_smul _ _⟩
    rw [hbot] at h1
    have h1zero : (1 : ℝ) = 0 := by
      simpa using congrFun h1 x
    exact one_ne_zero h1zero
  · have hex := johnsonLayer_decomp_aux hn j hj
    intro hbot
    have hle : johnsonLayer α k j ≤ johnsonLayer α k (j - 1) := by
      intro v hv
      obtain ⟨w, hwmem, hwsum⟩ := hex v hv
      have hlast_mem : w (Fin.last j) ∈ (⊥ : Submodule ℝ (JX α k)) := by
        rw [← hbot]
        simpa using hwmem (Fin.last j)
      have hlast_zero : w (Fin.last j) = 0 := by simpa using hlast_mem
      rw [hwsum, Fin.sum_univ_castSucc, hlast_zero, add_zero]
      refine Submodule.sum_mem _ fun l _ => ?_
      exact johnsonLayer_mono (by omega) (by omega)
        (johnsonEigenspace_le_layer l.val (hwmem l.castSucc))
    have heq : johnsonLayer α k j = johnsonLayer α k (j - 1) :=
      le_antisymm hle (johnsonLayer_mono (by omega) hj)
    have hfr := johnsonLayer_finrank (j := j) hj hn
    have hfr' := johnsonLayer_finrank (j := j - 1) (by omega) hn
    rw [heq] at hfr
    have heqchoose : (Fintype.card α).choose (j - 1) = (Fintype.card α).choose j := by
      rw [← hfr', hfr]
    have hlt := Nat.choose_lt_choose_succ_of_two_mul_succ_le (n := Fintype.card α)
      (r := j - 1) (by omega)
    rw [Nat.sub_add_cancel hjpos] at hlt
    exact (ne_of_lt hlt) heqchoose

/-- Coefficients of the idempotent `E l` in the adjacency matrices of the classes. -/
private noncomputable def idempotentCoeff
    {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) (l : Fin (k + 1)) : Fin (k + 1) → ℝ :=
  Classical.choose ((mem_bmAlgebra_iff_exists_sum (rel := JRel α k)).1 (hE.mem_bmAlgebra l))

/-- The idempotent `E l` is the combination of the adjacency matrices with coefficients
`idempotentCoeff hE l`. -/
private theorem idempotentCoeff_spec {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) (l : Fin (k + 1)) :
    ∑ i, idempotentCoeff hE l i • adjMat (JRel α k) i = E l :=
  Classical.choose_spec ((mem_bmAlgebra_iff_exists_sum (rel := JRel α k)).1 (hE.mem_bmAlgebra l))

/-- The scalar by which the idempotent `E l` acts on the eigenspace `V_j`. -/
private noncomputable def eigenScalar {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) (l j : Fin (k + 1)) : ℝ :=
  ∑ i, idempotentCoeff hE l i * (eberlein (Fintype.card α) k i.val j.val : ℝ)

/-- The idempotent `E l` acts on `V_j` as the scalar `eigenScalar hE l j`. -/
private theorem idempotent_mulVec_eq_eigenScalar
    {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) (l j : Fin (k + 1))
    {w : Set.powersetCard α k → ℝ} (hw : w ∈ johnsonEigenspace α k j.val) :
    E l *ᵥ w = eigenScalar hE l j • w := by
  rw [← idempotentCoeff_spec hE l, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, adjMat_mulVec_eq_smul_of_mem_johnsonEigenspace hw, smul_smul]
  rw [← Finset.sum_smul]
  simp [eigenScalar, Finset.sum_smul]

/-- The scalars `eigenScalar hE l j` are idempotent. -/
private theorem eigenScalar_mul_self_eq_self (hn : 2 * k ≤ Fintype.card α)
    {E : Fin (k + 1) → JMat α k} (hE : IsPrimitiveIdempotents (JRel α k) E) (l j : Fin (k + 1)) :
    eigenScalar hE l j * eigenScalar hE l j = eigenScalar hE l j := by
  obtain ⟨w, hwmem, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (johnsonEigenspace_ne_bot hn (by omega : j.val ≤ k))
  have h1 := idempotent_mulVec_eq_eigenScalar hE l j hwmem
  have h2 : E l *ᵥ (E l *ᵥ w) = E l *ᵥ w := by
    rw [Matrix.mulVec_mulVec, (hE.complete.idem l).eq]
  rw [h1, Matrix.mulVec_smul, h1, smul_smul] at h2
  exact smul_left_injective ℝ hwne h2

/-- Each scalar `eigenScalar hE l j` is `0` or `1`. -/
private theorem eigenScalar_eq_zero_or_one (hn : 2 * k ≤ Fintype.card α)
    {E : Fin (k + 1) → JMat α k} (hE : IsPrimitiveIdempotents (JRel α k) E) (l j : Fin (k + 1)) :
    eigenScalar hE l j = 0 ∨ eigenScalar hE l j = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one.1 (eigenScalar_mul_self_eq_self hn hE l j)

/-- For fixed `j` the scalars `eigenScalar hE l j` sum to `1`, since the idempotents sum to the
identity. -/
private theorem sum_eigenScalar_eq_one (hn : 2 * k ≤ Fintype.card α)
    {E : Fin (k + 1) → JMat α k} (hE : IsPrimitiveIdempotents (JRel α k) E) (j : Fin (k + 1)) :
    ∑ l, eigenScalar hE l j = 1 := by
  obtain ⟨w, hwmem, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (johnsonEigenspace_ne_bot hn (by omega : j.val ≤ k))
  have hsum := hE.complete.complete
  have h1 : (∑ l, E l) *ᵥ w = w := by
    rw [hsum]
    simp
  have h2 : (∑ l, E l) *ᵥ w = (∑ l, eigenScalar hE l j) • w := by
    rw [Matrix.sum_mulVec]
    simp_rw [idempotent_mulVec_eq_eigenScalar hE _ j hwmem, Finset.sum_smul]
  rw [h2] at h1
  have h3 : (∑ l, eigenScalar hE l j) • w = (1 : ℝ) • w := by
    simpa using h1
  exact smul_left_injective ℝ hwne h3

/-- For each `j` exactly one idempotent `E l` acts on `V_j` as the identity. -/
private theorem eigenScalar_unique_one (hn : 2 * k ≤ Fintype.card α)
    {E : Fin (k + 1) → JMat α k} (hE : IsPrimitiveIdempotents (JRel α k) E) (j : Fin (k + 1)) :
    ∃! l : Fin (k + 1), eigenScalar hE l j = 1 := by
  have hsum := sum_eigenScalar_eq_one hn hE j
  have hex : ∃ l, eigenScalar hE l j = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ l, eigenScalar hE l j = 0 := by
      intro l
      rcases eigenScalar_eq_zero_or_one hn hE l j with h0 | h1
      · exact h0
      · exact absurd h1 (hnone l)
    have : (∑ l, eigenScalar hE l j) = 0 := by simp [hzero]
    linarith
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, hl, fun l' hl' => ?_⟩
  by_contra hne
  have hnonneg : ∀ x ∈ Finset.univ.erase l, 0 ≤ eigenScalar hE x j := by
    intro x _
    rcases eigenScalar_eq_zero_or_one hn hE x j with h0 | h1
    · simp [h0]
    · simp [h1]
  have hrest : (∑ x ∈ Finset.univ.erase l, eigenScalar hE x j) = 0 := by
    have h := Finset.add_sum_erase (Finset.univ : Finset (Fin (k + 1)))
      (fun x => eigenScalar hE x j) (Finset.mem_univ l)
    rw [hl, hsum] at h
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrest l'
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ l'⟩)
  linarith

/-- The constant function `1` lies in `V_0`. -/
private theorem one_mem_johnsonEigenspace_zero (hn : 2 * k ≤ Fintype.card α) :
    (1 : Set.powersetCard α k → ℝ) ∈ johnsonEigenspace α k 0 := by
  have hU : (1 : Set.powersetCard α k → ℝ) ∈ johnsonLayer α k 0 := by
    rw [mem_johnsonLayer_zero_iff]
    exact ⟨1, one_smul ℝ _⟩
  exact (mem_johnsonEigenspace).2 ⟨hU, fun i => adjMat_johnsonLayer_zero hn i hU⟩

/-- The idempotent `E 0` acts on `V_0` as the identity. -/
private theorem eigenScalar_zero_zero_eq_one (hn : 2 * k ≤ Fintype.card α)
    {E : Fin (k + 1) → JMat α k} (hE : IsPrimitiveIdempotents (JRel α k) E) :
    eigenScalar hE 0 0 = 1 := by
  let X := Set.powersetCard α k
  have hX : Nonempty X := by
    rw [← Fintype.card_pos_iff, Set.powersetCard.fintypeCard]
    exact Nat.choose_pos (by omega : k ≤ Fintype.card α)
  obtain ⟨x⟩ := hX
  have hwmem : (1 : X → ℝ) ∈ johnsonEigenspace α k 0 := one_mem_johnsonEigenspace_zero hn
  have hact := idempotent_mulVec_eq_eigenScalar hE 0 0 hwmem
  have hE0 : E 0 *ᵥ (1 : X → ℝ) = 1 := by
    rw [hE.apply_zero, Matrix.smul_mulVec]
    funext y
    have hcard : (Fintype.card X : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one,
      Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [inv_mul_cancel₀ hcard]
  have hone_scalar : eigenScalar hE 0 0 • (1 : X → ℝ) = 1 := by
    rw [← hact, hE0]
  have := congrFun hone_scalar x
  simpa using this

/-- Each idempotent `E l` acts as the identity on some eigenspace `V_j`. -/
private theorem row_exists_eigenScalar_one (hn : 2 * k ≤ Fintype.card α)
    {E : Fin (k + 1) → JMat α k} (hE : IsPrimitiveIdempotents (JRel α k) E) (l : Fin (k + 1)) :
    ∃ j : Fin (k + 1), eigenScalar hE l j = 1 := by
  have hnonzero : ∃ v : Set.powersetCard α k → ℝ, E l *ᵥ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hE.ne_zero l
    ext x y
    have hv := congrFun (hcon (Pi.single y 1)) x
    rw [Matrix.mulVec_single_one] at hv
    simpa using hv
  obtain ⟨v, hv⟩ := hnonzero
  have hex := johnsonLayer_decomp_aux hn k le_rfl
  have hvtop : v ∈ johnsonLayer α k k := by
    rw [johnsonLayer_top]
    exact Submodule.mem_top
  obtain ⟨w, hwmem, hwsum⟩ := hex v hvtop
  have hsum : E l *ᵥ v = ∑ j : Fin (k + 1), eigenScalar hE l j • w j := by
    rw [hwsum, Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact idempotent_mulVec_eq_eigenScalar hE l j (hwmem j)
  have hsum_ne : (∑ j : Fin (k + 1), eigenScalar hE l j • w j) ≠ 0 := by
    rwa [← hsum]
  by_contra hnone
  push Not at hnone
  have hzero : ∀ j : Fin (k + 1), eigenScalar hE l j = 0 := by
    intro j
    rcases eigenScalar_eq_zero_or_one hn hE l j with h0 | h1
    · exact h0
    · exact absurd h1 (hnone j)
  apply hsum_ne
  simp [hzero]

/-- Every function on the `k`-subsets is a sum of vectors of `V_0, …, V_k`. -/
private theorem exists_johnson_decomp (hn : 2 * k ≤ Fintype.card α) (v : Set.powersetCard α k → ℝ) :
    ∃ w : Fin (k + 1) → JX α k,
      (∀ m, w m ∈ johnsonEigenspace α k m.val) ∧ v = ∑ m, w m :=
  johnsonLayer_decomp_aux hn k le_rfl v (by rw [johnsonLayer_top]; exact Submodule.mem_top)

/-- If `σ j` is the unique index of an idempotent acting on `V_j` as the identity, then `E (σ j)` is
the identity on `V_j` and zero on the other eigenspaces. -/
private theorem reindexed_idempotent_mulVec_of_mem (hn : 2 * k ≤ Fintype.card α)
    {E : Fin (k + 1) → JMat α k} (hE : IsPrimitiveIdempotents (JRel α k) E)
    (σ : Fin (k + 1) ≃ Fin (k + 1)) (hσ_spec : ∀ j, eigenScalar hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar hE l j = 1 → l = σ j)
    (m j : Fin (k + 1)) {w : Set.powersetCard α k → ℝ}
    (hw : w ∈ johnsonEigenspace α k m.val) : E (σ j) *ᵥ w = if j = m then w else 0 := by
  have hsc := idempotent_mulVec_eq_eigenScalar hE (σ j) m hw
  by_cases hjm : j = m
  · subst hjm
    simp [hsc, hσ_spec j]
  · rw [hsc]
    have hne : eigenScalar hE (σ j) m ≠ 1 := by
      intro h1
      exact hjm (σ.injective (hσ_unique m (σ j) h1))
    rcases eigenScalar_eq_zero_or_one hn hE (σ j) m with h0 | h1
    · simp [hjm, h0]
    · exact absurd h1 hne

/-- The reindexed idempotent `E (σ j)` sends a sum of vectors `w m` of the eigenspaces `V_m` to its
component `w j`. -/
private theorem reindexed_idempotent_mulVec_of_decomp
    (hn : 2 * k ≤ Fintype.card α) {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar hE l j = 1 → l = σ j) (w : Fin (k + 1) → JX α k)
    (hw : ∀ m, w m ∈ johnsonEigenspace α k m.val) (j : Fin (k + 1)) :
    E (σ j) *ᵥ (∑ m, w m) = w j := by
  rw [Matrix.mulVec_sum]
  simp_rw [reindexed_idempotent_mulVec_of_mem hn hE σ hσ_spec hσ_unique _ j (hw _)]
  simp

/-- The reindexed idempotent `E (σ j)` sends `v` to its component in `V_j`. -/
private theorem reindexed_idempotent_mulVec_of_eq_sum
    (hn : 2 * k ≤ Fintype.card α) {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar hE l j = 1 → l = σ j) (v : Set.powersetCard α k → ℝ)
    {w : Fin (k + 1) → JX α k}
    (hw : ∀ m, w m ∈ johnsonEigenspace α k m.val) (hv : v = ∑ m, w m) (j : Fin (k + 1)) :
    E (σ j) *ᵥ v = w j := by
  rw [hv]
  exact reindexed_idempotent_mulVec_of_decomp hn hE σ hσ_spec hσ_unique w hw j

omit [Fintype α] [DecidableEq α] in
/-- A sum over `Fin (k + 1)` whose terms of index above `j` vanish is the sum of its first `j + 1`
terms. -/
private theorem sum_fin_eq_sum_full {j : Fin (k + 1)} {w : Fin (k + 1) → JX α k}
    (hzero : ∀ l, j.val < l.val → w l = 0) :
    (∑ m : Fin (j.val + 1), w ⟨m.val, by omega⟩) = ∑ l : Fin (k + 1), w l := by
  rw [← Fin.sum_Iic_eq_sum_fin j w]
  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
  exact hzero l (by
    have hnot : ¬ l ≤ j := fun hle => hl (Finset.mem_Iic.mpr hle)
    exact Nat.lt_of_not_le (fun hle => hnot (Fin.le_def.mpr hle)))

/-- Every vector of `U_j` is a sum of vectors of `V_0, …, V_k` whose components of index above `j`
vanish. -/
private theorem exists_full_johnson_decomp
    (hn : 2 * k ≤ Fintype.card α) {j : Fin (k + 1)}
    {v : JX α k} (hv : v ∈ johnsonLayer α k j.val) :
    ∃ wfull : Fin (k + 1) → JX α k,
      (∀ l, wfull l ∈ johnsonEigenspace α k l.val) ∧
        (∀ l, j.val < l.val → wfull l = 0) ∧ v = ∑ l, wfull l := by
  obtain ⟨w, hwmem, hwv⟩ :=
    johnsonLayer_decomp_aux hn j.val (by omega) v hv
  let wfull : Fin (k + 1) → JX α k := fun l =>
    if hl : l.val ≤ j.val then w ⟨l.val, Nat.lt_succ_of_le hl⟩ else 0
  have hwfull_mem : ∀ l, wfull l ∈ johnsonEigenspace α k l.val := by
    intro l
    dsimp [wfull]
    split_ifs with hl
    · exact hwmem ⟨l.val, Nat.lt_succ_of_le hl⟩
    · exact Submodule.zero_mem _
  have hwfull_zero : ∀ l, j.val < l.val → wfull l = 0 := by
    intro l hl
    dsimp [wfull]
    have hnot : ¬ l.val ≤ j.val := by omega
    simp [hnot]
  refine ⟨wfull, hwfull_mem, hwfull_zero, ?_⟩
  rw [hwv, ← sum_fin_eq_sum_full hwfull_zero]
  apply Finset.sum_congr rfl
  intro m _
  dsimp [wfull]
  split_ifs with hl
  · rfl
  · exact absurd (Nat.lt_succ_iff.mp m.isLt) hl

/-- The partial sum `E (σ 0) + ⋯ + E (σ j)` fixes every vector of `U_j`. -/
private theorem sum_Iic_reindexed_idempotent_mulVec_eq_self_of_mem
    (hn : 2 * k ≤ Fintype.card α) {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar hE l j = 1 → l = σ j)
    (j : Fin (k + 1)) {v : JX α k} (hv : v ∈ johnsonLayer α k j.val) :
    (∑ l ∈ Finset.Iic j, E (σ l)) *ᵥ v = v := by
  obtain ⟨wfull, hwfull_mem, hwfull_zero, hwfull_sum⟩ := exists_full_johnson_decomp hn hv
  calc
    (∑ l ∈ Finset.Iic j, E (σ l)) *ᵥ v
        = ∑ m : Fin (j.val + 1), E (σ ⟨m.val, by omega⟩) *ᵥ v := by
            rw [Fin.sum_Iic_eq_sum_fin j (fun l => E (σ l)), Matrix.sum_mulVec]
    _ = ∑ m : Fin (j.val + 1), wfull ⟨m.val, by omega⟩ := by
            apply Finset.sum_congr rfl
            intro m _
            exact reindexed_idempotent_mulVec_of_eq_sum hn hE σ hσ_spec hσ_unique v
              hwfull_mem hwfull_sum _
    _ = v := by
            rw [sum_fin_eq_sum_full hwfull_zero]
            exact hwfull_sum.symm

/-- The partial sum `E (σ 0) + ⋯ + E (σ j)` sends every vector into `U_j`. -/
private theorem sum_Iic_reindexed_idempotents_mulVec_mem
    (hn : 2 * k ≤ Fintype.card α) {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar hE l j = 1 → l = σ j) (j : Fin (k + 1)) (v : JX α k) :
    (∑ l ∈ Finset.Iic j, E (σ l)) *ᵥ v ∈ johnsonLayer α k j.val := by
  obtain ⟨w, hwmem, hwv⟩ := exists_johnson_decomp hn v
  have hP : (∑ l ∈ Finset.Iic j, E (σ l)) *ᵥ v = ∑ l ∈ Finset.Iic j, w l := by
    rw [Matrix.sum_mulVec]
    apply Finset.sum_congr rfl
    intro l _
    exact reindexed_idempotent_mulVec_of_eq_sum hn hE σ hσ_spec hσ_unique v hwmem hwv l
  rw [hP]
  refine Submodule.sum_mem _ fun l hl => ?_
  exact johnsonLayer_mono (Fin.le_def.mp (Finset.mem_Iic.mp hl)) (by omega)
    (johnsonEigenspace_le_layer l.val (hwmem l))

/-- The range of `E (σ 0) + ⋯ + E (σ j)` is `U_j`. -/
private theorem range_sum_Iic_reindexed_idempotents
    (hn : 2 * k ≤ Fintype.card α) {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar hE l j = 1 → l = σ j) (j : Fin (k + 1)) :
    LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic j, E (σ l))) = johnsonLayer α k j.val := by
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    exact sum_Iic_reindexed_idempotents_mulVec_mem hn hE σ hσ_spec hσ_unique j v
  · intro v hv
    refine ⟨v, ?_⟩
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    exact sum_Iic_reindexed_idempotent_mulVec_eq_self_of_mem hn hE σ hσ_spec hσ_unique j hv

/-- A family of primitive idempotents can be reindexed by a permutation `σ` so that `E (σ j)` is the
only member acting on `V_j` as the identity; the reindexed family is again a family of primitive
idempotents. -/
private theorem exists_reindexed_primitiveIdempotents
    (hn : 2 * k ≤ Fintype.card α) {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) :
    ∃ (σ : Fin (k + 1) ≃ Fin (k + 1)) (E' : Fin (k + 1) → JMat α k),
      E' = (fun j => E (σ j)) ∧ IsPrimitiveIdempotents (JRel α k) E' ∧
        (∀ j, eigenScalar hE (σ j) j = 1) ∧ (∀ j l, eigenScalar hE l j = 1 → l = σ j) := by
  let f : Fin (k + 1) → Fin (k + 1) := fun j => (eigenScalar_unique_one hn hE j).choose
  have hf_spec : ∀ j, eigenScalar hE (f j) j = 1 := fun j =>
    (eigenScalar_unique_one hn hE j).choose_spec.1
  have hf_unique : ∀ j l, eigenScalar hE l j = 1 → l = f j := fun j l hl =>
    (eigenScalar_unique_one hn hE j).choose_spec.2 l hl
  have hf_surj : Function.Surjective f := by
    intro l
    obtain ⟨j, hj⟩ := row_exists_eigenScalar_one hn hE l
    exact ⟨j, (hf_unique j l hj).symm⟩
  let σ : Fin (k + 1) ≃ Fin (k + 1) := Equiv.ofBijective f hf_surj.bijective_of_finite
  have hσ_apply : ∀ j, σ j = f j := fun _ => rfl
  have hσ_spec : ∀ j, eigenScalar hE (σ j) j = 1 := fun j => by
    rw [hσ_apply j]; exact hf_spec j
  have hσ_unique : ∀ j l, eigenScalar hE l j = 1 → l = σ j := fun j l hl => by
    rw [hσ_apply j]; exact hf_unique j l hl
  have hσ_zero : σ 0 = 0 := by
    have h00 := eigenScalar_zero_zero_eq_one hn hE
    exact (hσ_unique 0 0 h00).symm
  let E' : Fin (k + 1) → JMat α k := fun j => E (σ j)
  refine ⟨σ, E', rfl, ?_, hσ_spec, hσ_unique⟩
  refine
    { complete := ?_
      ne_zero := fun j => hE.ne_zero (σ j)
      mem_bmAlgebra := fun j => hE.mem_bmAlgebra (σ j)
      apply_zero := ?_ }
  · have hcomp := (CompleteOrthogonalIdempotents.equiv (e := E) (i := σ)).2 hE.complete
    simpa [E', Function.comp_def] using hcomp
  · simpa [E', hσ_zero] using hE.apply_zero

/-- The entries of the first eigenmatrix of the reindexed family are the Eberlein values. -/
private theorem eigenmatrix_reindexed_idempotent
    (hn : 2 * k ≤ Fintype.card α) {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar hE l j = 1 → l = σ j)
    (hE' : IsPrimitiveIdempotents (JRel α k) (fun j => E (σ j))) (i j : Fin (k + 1)) :
    eigenmatrix (JRel α k) (fun j => E (σ j)) j i = (eberlein (Fintype.card α) k i j : ℝ) := by
  have hc : adjMat (JRel α k) i * (fun j => E (σ j)) j =
      (eberlein (Fintype.card α) k i.val j.val : ℝ) • (fun j => E (σ j)) j := by
    apply Matrix.mulVecLin_inj.mp
    apply LinearMap.ext
    intro v
    simp only [Matrix.mulVecLin_apply]
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    obtain ⟨w, hwmem, hwv⟩ := exists_johnson_decomp hn v
    have hEj : E (σ j) *ᵥ v = w j :=
      reindexed_idempotent_mulVec_of_eq_sum hn hE σ hσ_spec hσ_unique v hwmem hwv j
    rw [hEj]
    exact adjMat_mulVec_eq_smul_of_mem_johnsonEigenspace (hwmem j) i
  exact eigenmatrix_eq_of_adjMat_mul_eq_smul (rel := JRel α k) hE' (i := j) (j := i) hc

/-- The partial sum `E (σ 0) + ⋯ + E (σ j)` has trace `C(|α|, j)`, the dimension of `U_j`. -/
private theorem trace_sum_Iic_reindexed_idempotent
    (hn : 2 * k ≤ Fintype.card α) {E : Fin (k + 1) → JMat α k}
    (hE : IsPrimitiveIdempotents (JRel α k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar hE l j = 1 → l = σ j)
    (hE' : IsPrimitiveIdempotents (JRel α k) (fun j => E (σ j))) (j : Fin (k + 1)) :
    ∑ l ∈ Finset.Iic j, (E (σ l)).trace = (Fintype.card α).choose j := by
  have hidem : IsIdempotentElem (∑ l ∈ Finset.Iic j, E (σ l)) :=
    hE'.complete.toOrthogonalIdempotents.isIdempotentElem_sum
  have htrace := Matrix.IsIdempotentElem.trace_eq_rank hidem
  have hrange := range_sum_Iic_reindexed_idempotents hn hE σ hσ_spec hσ_unique j
  rw [← Matrix.trace_sum, htrace, ← Matrix.finrank_range_mulVecLin]
  have hrange' : (∑ l ∈ Finset.Iic j, E (σ l)).mulVecLin.range = johnsonLayer α k j.val := by
    simpa [Matrix.toLin'_apply'] using hrange
  rw [hrange', johnsonLayer_finrank (j := j.val) (by omega) hn]

/-- **The eigenmatrix of the Johnson scheme.** For `2k ≤ card α`, the primitive idempotents of
the Johnson scheme on the `k`-subsets of a finite type `α` can be indexed as `E_0, …, E_k` so
that `P_ji = eberlein (Fintype.card α) k i j`, the cumulative sums of the idempotents have trace
`(Fintype.card α).choose j`, and the range of `E_0 + ⋯ + E_j` is spanned by the vectors
`containsVec k T` over all `j`-element subsets `T` of `α`. -/
theorem johnson_eigenmatrix_general {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hn : 2 * k ≤ Fintype.card α) :
    IsAssocScheme (johnsonRel (α := α) (k := k)) ∧
      ∃ E : Fin (k + 1) → Matrix (Set.powersetCard α k) (Set.powersetCard α k) ℝ,
        IsPrimitiveIdempotents (johnsonRel (α := α) (k := k)) E ∧
        (∀ i j : Fin (k + 1),
          eigenmatrix (johnsonRel (α := α) (k := k)) E j i =
            (eberlein (Fintype.card α) k i j : ℝ)) ∧
        ∀ j : Fin (k + 1),
          ∑ l ∈ Finset.Iic j, (E l).trace = (Fintype.card α).choose j ∧
            LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic j, E l)) =
              Submodule.span ℝ
                (Set.range fun T : {T : Finset α // T.card = j} => T.val.containsVec k) := by
  classical
  have h : IsAssocScheme (JRel α k) := isAssocScheme_JRel hn
  refine ⟨by simpa [JRel] using h, ?_⟩
  obtain ⟨E, hE⟩ := h.exists_isPrimitiveIdempotents
  obtain ⟨σ, E', hE'_eq, hE', hσ_spec, hσ_unique⟩ :=
    exists_reindexed_primitiveIdempotents hn hE
  refine ⟨E', hE', ?_, ?_⟩
  · intro i j
    have hEm := eigenmatrix_reindexed_idempotent hn hE σ hσ_spec hσ_unique
      (by simpa [hE'_eq] using hE') i j
    simpa [hE'_eq, JRel] using hEm
  · intro j
    have hE'' : IsPrimitiveIdempotents (JRel α k) (fun j => E (σ j)) := by
      simpa [hE'_eq] using hE'
    constructor
    · simpa [hE'_eq] using
        trace_sum_Iic_reindexed_idempotent hn hE σ hσ_spec hσ_unique hE'' j
    · have hrange := range_sum_Iic_reindexed_idempotents hn hE σ hσ_spec hσ_unique j
      rw [hE'_eq]
      have hrange_set : Set.range (fun T : {T : Finset α // T.card = j} => T.val.containsVec k) =
          Set.range (fun T : Set.powersetCard α j => T.val.containsVec k) := by
        let e : Set.powersetCard α j ≃ {T : Finset α // T.card = j} :=
          Equiv.subtypeEquivRight (fun s : Finset α => Set.powersetCard.mem_iff)
        have hcomp : (fun T : {T : Finset α // T.card = j} => T.val.containsVec k) ∘ e =
            (fun T : Set.powersetCard α j => T.val.containsVec k) := rfl
        rw [← hcomp, EquivLike.range_comp]
      have hspan : Submodule.span ℝ
          (Set.range fun T : {T : Finset α // T.card = j} => T.val.containsVec k) =
          johnsonLayer α k j.val := by
        rw [hrange_set, johnsonLayer_def]
      rw [hspan]
      exact hrange

/-- **The eigenmatrix of the Johnson scheme** (roadmap target): for `2k ≤ n`, the Johnson
relations on the `k`-subsets of `Fin n` form a symmetric association scheme with `k` classes,
and its primitive idempotents can be indexed as `E_0, …, E_k` so that
`P_ji = eberlein n k i j`, `tr (E_0 + ⋯ + E_j) = C(n, j)`, and the range of `E_0 + ⋯ + E_j` is
spanned by the indicators `containsVec k T` of the `k`-sets containing a `j`-set `T`. -/
theorem johnson_eigenmatrix {n k : ℕ} (hn : 2 * k ≤ n) :
    IsAssocScheme (johnsonRel (α := Fin n) (k := k)) ∧
      ∃ E : Fin (k + 1) → Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℝ,
        IsPrimitiveIdempotents (johnsonRel (α := Fin n) (k := k)) E ∧
        (∀ i j : Fin (k + 1),
          eigenmatrix (johnsonRel (α := Fin n) (k := k)) E j i = (eberlein n k i j : ℝ)) ∧
        ∀ j : Fin (k + 1),
          ∑ l ∈ Finset.Iic j, (E l).trace = n.choose j ∧
            LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic j, E l)) =
              Submodule.span ℝ
                (Set.range fun T : {T : Finset (Fin n) // T.card = j} => T.val.containsVec k) := by
  simpa [Fintype.card_fin] using
    johnson_eigenmatrix_general (α := Fin n) (k := k) (by simpa using hn)

end TauCeti
