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
import TauCeti.Data.Set.PowersetCard
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The eigenmatrix of the Johnson association scheme

For `2 * k <= n`, the Johnson scheme on the `k`-element subsets of `Fin n` has primitive
idempotents whose first eigenmatrix entries are the Eberlein values. The cumulative sums of
these idempotents have trace `n.choose j` and range the span of the indicators of the `k`-sets
containing a fixed `j`-set.

The proof decomposes the containment filtration into the common eigenspaces of the adjacency
matrices, aligns an arbitrary primitive idempotent family with those eigenspaces through its
action scalars, and reads off the eigenmatrix, trace and range clauses.
-/

public section

open Matrix

namespace TauCeti

variable {n k : ℕ}

private abbrev JRel (n k : ℕ) :
    Set.powersetCard (Fin n) k → Set.powersetCard (Fin n) k → Fin (k + 1) :=
  johnsonRel (α := Fin n) (k := k)

private abbrev JX (n k : ℕ) : Type := Set.powersetCard (Fin n) k → ℝ

private abbrev JMat (n k : ℕ) : Type :=
  Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℝ

private noncomputable def johnsonLayer (n k j : ℕ) : Submodule ℝ (JX n k) :=
  Submodule.span ℝ (Set.range fun T : Set.powersetCard (Fin n) j => T.val.containsVec k)

private theorem johnsonLayer_def (j : ℕ) : johnsonLayer n k j =
      Submodule.span ℝ (Set.range fun T : Set.powersetCard (Fin n) j => T.val.containsVec k) :=
  rfl

private theorem johnsonLayer_zero :
    johnsonLayer n k 0 = Submodule.span ℝ {(1 : Set.powersetCard (Fin n) k → ℝ)} := by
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

private theorem mem_johnsonLayer_zero_iff (v : Set.powersetCard (Fin n) k → ℝ) :
    v ∈ johnsonLayer n k 0 ↔ ∃ c : ℝ, c • (1 : Set.powersetCard (Fin n) k → ℝ) = v := by
  rw [johnsonLayer_zero, Submodule.mem_span_singleton]

private theorem johnsonLayer_top : johnsonLayer n k k = ⊤ := by
  rw [johnsonLayer_def]
  exact Finset.span_range_containsVec_self_eq_top (α := Fin n) k

private theorem johnsonLayer_finrank {j : ℕ} (hj : j ≤ k) (hn : 2 * k ≤ n) :
    Module.finrank ℝ (johnsonLayer n k j) = n.choose j := by
  rw [johnsonLayer_def]
  have h : j + k ≤ Fintype.card (Fin n) := by simp [Fintype.card_fin]; omega
  simpa using Finset.finrank_span_range_containsVec (α := Fin n) (j := j) (k := k) hj h

private theorem johnsonLayer_mono {i j : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    johnsonLayer n k i ≤ johnsonLayer n k j := by
  rw [johnsonLayer_def, johnsonLayer_def]
  exact Finset.span_range_containsVec_mono hij hjk

private theorem adjMat_johnsonLayer_sub_eberlein_mem (i : Fin (k + 1)) {j : ℕ}
    {v : Set.powersetCard (Fin n) k → ℝ} (hv : v ∈ johnsonLayer n k (j + 1)) :
    adjMat (JRel n k) i *ᵥ v - (eberlein n k i.val (j + 1) : ℝ) • v ∈ johnsonLayer n k j := by
  rw [johnsonLayer_def]
  simpa [JRel, Fintype.card_fin] using
    adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec (α := Fin n) (k := k) i
      (j := j) hv

private theorem adjMat_johnsonLayer_zero (h : IsAssocScheme (JRel n k))
    (hn : 2 * k ≤ n) (i : Fin (k + 1)) {v : Set.powersetCard (Fin n) k → ℝ}
    (hv : v ∈ johnsonLayer n k 0) :
    adjMat (JRel n k) i *ᵥ v = (eberlein n k i.val 0 : ℝ) • v := by
  rcases (mem_johnsonLayer_zero_iff v).1 hv with ⟨c, rfl⟩
  have hk : k ≤ Fintype.card (Fin n) := by simp [Fintype.card_fin]; omega
  have hev : valency (JRel n k) i = (eberlein n k i.val 0 : ℝ) := by
    rw [show JRel n k = johnsonRel (α := Fin n) (k := k) from rfl]
    rw [valency_johnsonRel (α := Fin n) (k := k) hk i, eberlein_zero_right]
    simp [Fintype.card_fin]
  have hone : adjMat (JRel n k) i *ᵥ (1 : Set.powersetCard (Fin n) k → ℝ) =
      (eberlein n k i.val 0 : ℝ) • (1 : Set.powersetCard (Fin n) k → ℝ) := by
    funext x
    have hrow : (adjMat (JRel n k) i *ᵥ (1 : Set.powersetCard (Fin n) k → ℝ)) x =
        valency (JRel n k) i := by
      rw [show JRel n k = johnsonRel (α := Fin n) (k := k) from rfl]
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      exact h.sum_adjMat_apply_eq_valency i x
    simp [hrow, hev]
  calc
    adjMat (JRel n k) i *ᵥ (c • 1) =
        c • (adjMat (JRel n k) i *ᵥ (1 : Set.powersetCard (Fin n) k → ℝ)) :=
      Matrix.mulVec_smul _ _ _
    _ = c • ((eberlein n k i.val 0 : ℝ) • (1 : Set.powersetCard (Fin n) k → ℝ)) := by
      rw [hone]
    _ = (eberlein n k i.val 0 : ℝ) • (c • (1 : Set.powersetCard (Fin n) k → ℝ)) := by
      rw [smul_smul, smul_smul, mul_comm]

private noncomputable def johnsonEigenspace (n k j : ℕ) : Submodule ℝ (JX n k) :=
  johnsonLayer n k j ⊓ ⨅ i : Fin (k + 1),
    LinearMap.ker (Matrix.mulVecLin (adjMat (JRel n k) i) -
      (eberlein n k i.val j : ℝ) •
        (LinearMap.id : JX n k →ₗ[ℝ]
          JX n k))

private theorem mem_johnsonEigenspace {j : ℕ} {v : Set.powersetCard (Fin n) k → ℝ} :
    v ∈ johnsonEigenspace n k j ↔ v ∈ johnsonLayer n k j ∧ ∀ i : Fin (k + 1),
        adjMat (JRel n k) i *ᵥ v = (eberlein n k i.val j : ℝ) • v := by
  simp [johnsonEigenspace, sub_eq_zero]

private theorem johnsonEigenspace_le_layer (j : ℕ) :
    johnsonEigenspace n k j ≤ johnsonLayer n k j :=
  inf_le_left

private theorem mem_johnsonEigenspace_iff_eigen {j : ℕ} {v : Set.powersetCard (Fin n) k → ℝ}
    (hv : v ∈ johnsonEigenspace n k j) (i : Fin (k + 1)) :
    adjMat (JRel n k) i *ᵥ v = (eberlein n k i.val j : ℝ) • v :=
  ((mem_johnsonEigenspace).1 hv).2 i

private theorem johnsonEigenspace_zero_eq_layer (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) :
    johnsonEigenspace n k 0 = johnsonLayer n k 0 := by
  refine le_antisymm inf_le_left ?_
  intro v hv
  refine (mem_johnsonEigenspace).2 ⟨hv, fun i => ?_⟩
  exact adjMat_johnsonLayer_zero h hn i hv

private theorem eberlein_one_lt {n k j l : ℕ} (hn : 2 * k ≤ n) (hjl : j < l) (hlk : l ≤ k) :
    eberlein n k 1 l < eberlein n k 1 j := by
  rw [eberlein_one_left, eberlein_one_left]
  have hjk : j ≤ k := by omega
  have hlk' : k ≤ n := by omega
  have hlj : j ≤ n - k := by omega
  have hll : l ≤ n - k := by omega
  have h1 : ((k - j : ℕ) : ℤ) = (k : ℤ) - j := by rw [Nat.cast_sub hjk]
  have h2 : ((n - k - j : ℕ) : ℤ) = (n : ℤ) - k - j := by
    rw [Nat.cast_sub hlj, Nat.cast_sub hlk']
  have h3 : ((k - l : ℕ) : ℤ) = (k : ℤ) - l := by rw [Nat.cast_sub hlk]
  have h4 : ((n - k - l : ℕ) : ℤ) = (n : ℤ) - k - l := by
    rw [Nat.cast_sub hll, Nat.cast_sub hlk']
  rw [h1, h2, h3, h4]
  have hZ : (j : ℤ) < (l : ℤ) := by exact_mod_cast hjl
  have hL : (l : ℤ) ≤ (k : ℤ) := by exact_mod_cast hlk
  have hN : (2 : ℤ) * (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  nlinarith [hZ, hL, hN]

private theorem eberlein_one_sub_ne {n k l m : ℕ} (hn : 2 * k ≤ n) (hlm : l < m)
    (hmk : m ≤ k) : (eberlein n k 1 l : ℝ) - (eberlein n k 1 m : ℝ) ≠ 0 := by
  have hlt : eberlein n k 1 m < eberlein n k 1 l := eberlein_one_lt hn hlm hmk
  have hne : (eberlein n k 1 l : ℝ) ≠ (eberlein n k 1 m : ℝ) := by
    intro h
    have h' : eberlein n k 1 l = eberlein n k 1 m := by exact_mod_cast h
    exact (ne_of_lt hlt).symm h'
  exact sub_ne_zero.mpr hne

private theorem johnsonLayer_decomp_zero (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) :
    (∀ v ∈ johnsonLayer n k 0, ∃ w : Fin 1 → JX n k,
        (∀ l : Fin 1, w l ∈ johnsonEigenspace n k l.val) ∧ v = ∑ l : Fin 1, w l) ∧
      (∀ w : Fin 1 → JX n k, (∀ l : Fin 1, w l ∈ johnsonEigenspace n k l.val) →
        (∑ l : Fin 1, w l) = 0 → ∀ l, w l = 0) := by
  constructor
  · intro v hv
    refine ⟨fun _ => v, ?_, by simp⟩
    intro l
    have hl : l = 0 := Fin.ext (by omega)
    subst hl
    change v ∈ johnsonEigenspace n k 0
    rwa [johnsonEigenspace_zero_eq_layer h hn]
  · intro w _ hsum l
    have hl : l = 0 := Fin.ext (by omega)
    subst hl
    simpa using hsum

private theorem adjMat_sub_eberlein_comm_eigen (h : IsAssocScheme (JRel n k)) {j : ℕ}
    (hj : j + 1 ≤ k) (i : Fin (k + 1)) {w : JX n k}
    (hwA1 : adjMat (JRel n k) ⟨1, by omega⟩ *ᵥ w = (eberlein n k 1 (j + 1) : ℝ) • w) :
    adjMat (JRel n k) ⟨1, by omega⟩ *ᵥ
        (adjMat (JRel n k) i *ᵥ w - (eberlein n k i.val (j + 1) : ℝ) • w) =
      (eberlein n k 1 (j + 1) : ℝ) •
        (adjMat (JRel n k) i *ᵥ w - (eberlein n k i.val (j + 1) : ℝ) • w) := by
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let lam : ℕ → ℝ := fun m => (eberlein n k 1 m : ℝ)
  have hwA1' : adjMat (JRel n k) i1 *ᵥ w = lam (j + 1) • w := by
    simpa [i1, lam] using hwA1
  have hcomm : adjMat (JRel n k) i1 * adjMat (JRel n k) i =
      adjMat (JRel n k) i * adjMat (JRel n k) i1 := h.adjMat_mul_comm i1 i
  calc
    adjMat (JRel n k) i1 *ᵥ
        (adjMat (JRel n k) i *ᵥ w - (eberlein n k i.val (j + 1) : ℝ) • w)
        = adjMat (JRel n k) i1 *ᵥ (adjMat (JRel n k) i *ᵥ w) -
            (eberlein n k i.val (j + 1) : ℝ) • (adjMat (JRel n k) i1 *ᵥ w) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    _ = (adjMat (JRel n k) i1 * adjMat (JRel n k) i) *ᵥ w -
          (eberlein n k i.val (j + 1) : ℝ) • (adjMat (JRel n k) i1 *ᵥ w) := by
          rw [Matrix.mulVec_mulVec]
    _ = (adjMat (JRel n k) i * adjMat (JRel n k) i1) *ᵥ w -
          (eberlein n k i.val (j + 1) : ℝ) • (adjMat (JRel n k) i1 *ᵥ w) := by
          rw [hcomm]
    _ = adjMat (JRel n k) i *ᵥ (adjMat (JRel n k) i1 *ᵥ w) -
          (eberlein n k i.val (j + 1) : ℝ) • (adjMat (JRel n k) i1 *ᵥ w) := by
          rw [← Matrix.mulVec_mulVec]
    _ = adjMat (JRel n k) i *ᵥ (lam (j + 1) • w) -
          (eberlein n k i.val (j + 1) : ℝ) • (lam (j + 1) • w) := by
          rw [hwA1']
    _ = lam (j + 1) • (adjMat (JRel n k) i *ᵥ w) -
          (eberlein n k i.val (j + 1) : ℝ) • (lam (j + 1) • w) := by
          rw [Matrix.mulVec_smul]
    _ = lam (j + 1) • (adjMat (JRel n k) i *ᵥ w) -
          lam (j + 1) • ((eberlein n k i.val (j + 1) : ℝ) • w) := by
          rw [smul_smul, smul_smul, mul_comm (eberlein n k i.val (j + 1) : ℝ) (lam (j + 1))]
    _ = lam (j + 1) • (adjMat (JRel n k) i *ᵥ w -
          (eberlein n k i.val (j + 1) : ℝ) • w) := by
          conv_rhs => rw [smul_sub]

private theorem mem_johnsonEigenspace_succ_of_action
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {j : ℕ} (hj : j + 1 ≤ k)
    {w : JX n k} (hwU : w ∈ johnsonLayer n k (j + 1))
    (hwA1 : adjMat (JRel n k) ⟨1, by omega⟩ *ᵥ w = (eberlein n k 1 (j + 1) : ℝ) • w)
    (hex : ∀ v ∈ johnsonLayer n k j, ∃ u : Fin (j + 1) → JX n k,
      (∀ l, u l ∈ johnsonEigenspace n k l.val) ∧ v = ∑ l, u l)
    (huniq : ∀ u : Fin (j + 1) → JX n k,
      (∀ l, u l ∈ johnsonEigenspace n k l.val) → (∑ l, u l) = 0 → ∀ l, u l = 0) :
    w ∈ johnsonEigenspace n k (j + 1) := by
  refine (mem_johnsonEigenspace).2 ⟨hwU, fun i => ?_⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let lam : ℕ → ℝ := fun m => (eberlein n k 1 m : ℝ)
  have hziU : adjMat (JRel n k) i *ᵥ w - (eberlein n k i.val (j + 1) : ℝ) • w ∈
      johnsonLayer n k j := by
    simpa using adjMat_johnsonLayer_sub_eberlein_mem (n := n) (k := k) i (j := j) hwU
  obtain ⟨u, hu_mem, hu_sum⟩ := hex _ hziU
  have hzi_eigen := adjMat_sub_eberlein_comm_eigen h hj i hwA1
  have hsum_zero : ∑ l : Fin (j + 1), (lam l.val - lam (j + 1)) • u l = 0 := by
    have hcalc : adjMat (JRel n k) i1 *ᵥ (∑ l, u l) - lam (j + 1) • (∑ l, u l) =
        ∑ l : Fin (j + 1), (lam l.val - lam (j + 1)) • u l := by
      rw [Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      have hAu : adjMat (JRel n k) i1 *ᵥ u l = lam l.val • u l := by
        simpa [lam, i1] using mem_johnsonEigenspace_iff_eigen (hu_mem l) i1
      rw [hAu, ← sub_smul]
    have hzero : adjMat (JRel n k) i1 *ᵥ (∑ l, u l) - lam (j + 1) • (∑ l, u l) = 0 := by
      rw [← hu_sum]
      simpa [i1, lam, sub_eq_zero] using hzi_eigen
    rw [← hcalc]
    exact hzero
  have hcoeff_zero := huniq (fun l => (lam l.val - lam (j + 1)) • u l)
    (fun l => Submodule.smul_mem _ _ (hu_mem l)) hsum_zero
  have hu_zero : ∀ l : Fin (j + 1), u l = 0 := fun l =>
    (smul_eq_zero.mp (hcoeff_zero l)).resolve_left (eberlein_one_sub_ne hn l.isLt hj)
  have hzi_zero : adjMat (JRel n k) i *ᵥ w - (eberlein n k i.val (j + 1) : ℝ) • w = 0 := by
    rw [hu_sum]
    simp [hu_zero]
  exact sub_eq_zero.mp hzi_zero

private noncomputable def eberleinCoeff (n k : ℕ) {j : ℕ} (l : Fin (j + 1)) : ℝ :=
  ((eberlein n k 1 l.val : ℝ) - (eberlein n k 1 (j + 1) : ℝ))⁻¹

private theorem adjMat_preimage_sum (hn : 2 * k ≤ n) {j : ℕ} (hj : j + 1 ≤ k)
    {v : JX n k} {wz : Fin (j + 1) → JX n k} (hwz_mem : ∀ l, wz l ∈ johnsonEigenspace n k l.val)
    (hwz_sum : adjMat (JRel n k) ⟨1, by omega⟩ *ᵥ v -
        (eberlein n k 1 (j + 1) : ℝ) • v = ∑ l, wz l) : adjMat (JRel n k) ⟨1, by omega⟩ *ᵥ
        (∑ l : Fin (j + 1), eberleinCoeff n k l • wz l) - (eberlein n k 1 (j + 1) : ℝ) •
        (∑ l : Fin (j + 1), eberleinCoeff n k l • wz l) =
      adjMat (JRel n k) ⟨1, by omega⟩ *ᵥ v - (eberlein n k 1 (j + 1) : ℝ) • v := by
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let lam : ℕ → ℝ := fun m => (eberlein n k 1 m : ℝ)
  have hterm (l : Fin (j + 1)) :
      adjMat (JRel n k) i1 *ᵥ (eberleinCoeff n k l • wz l) -
        lam (j + 1) • (eberleinCoeff n k l • wz l) = wz l := by
    have hA : adjMat (JRel n k) i1 *ᵥ wz l = lam l.val • wz l := by
      simpa [lam, i1] using mem_johnsonEigenspace_iff_eigen (hwz_mem l) i1
    calc
      adjMat (JRel n k) i1 *ᵥ (eberleinCoeff n k l • wz l) -
          lam (j + 1) • (eberleinCoeff n k l • wz l)
          = (lam l.val - lam (j + 1)) • (eberleinCoeff n k l • wz l) := by
            rw [Matrix.mulVec_smul, hA, smul_smul, smul_smul,
              mul_comm (eberleinCoeff n k l) (lam l.val), ← sub_smul, smul_smul, sub_mul]
      _ = wz l := by
            rw [smul_smul]
            simp only [eberleinCoeff]
            rw [mul_inv_cancel₀ (eberlein_one_sub_ne hn l.isLt hj), one_smul]
  calc
    adjMat (JRel n k) i1 *ᵥ (∑ l : Fin (j + 1), eberleinCoeff n k l • wz l) -
        lam (j + 1) • (∑ l : Fin (j + 1), eberleinCoeff n k l • wz l)
        = ∑ l : Fin (j + 1),
            (adjMat (JRel n k) i1 *ᵥ (eberleinCoeff n k l • wz l) -
              lam (j + 1) • (eberleinCoeff n k l • wz l)) := by
          simp [Matrix.mulVec_sum, Finset.smul_sum, Finset.sum_sub_distrib]
    _ = ∑ l : Fin (j + 1), wz l := Finset.sum_congr rfl fun l _ => hterm l
    _ = adjMat (JRel n k) i1 *ᵥ v - lam (j + 1) • v := hwz_sum.symm

private theorem exists_johnsonLayer_preimage
    (hn : 2 * k ≤ n) {j : ℕ} (hj : j + 1 ≤ k)
    {v : JX n k} {wz : Fin (j + 1) → JX n k}
    (hwz_mem : ∀ l, wz l ∈ johnsonEigenspace n k l.val)
    (hwz_sum : adjMat (JRel n k) ⟨1, by omega⟩ *ᵥ v -
        (eberlein n k 1 (j + 1) : ℝ) • v = ∑ l, wz l) : ∃ y : JX n k, y ∈ johnsonLayer n k j ∧
      y = (∑ l : Fin (j + 1), eberleinCoeff n k l • wz l) ∧
      adjMat (JRel n k) ⟨1, by omega⟩ *ᵥ (v - y) = (eberlein n k 1 (j + 1) : ℝ) • (v - y) := by
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let lam : ℕ → ℝ := fun m => (eberlein n k 1 m : ℝ)
  let y : JX n k := ∑ l : Fin (j + 1), eberleinCoeff n k l • wz l
  have hyU : y ∈ johnsonLayer n k j := by
    refine Submodule.sum_mem _ fun l _ => ?_
    exact Submodule.smul_mem _ _
      (johnsonLayer_mono (i := l.val) (j := j) (by omega) (by omega)
        (johnsonEigenspace_le_layer l.val (hwz_mem l)))
  have hy_action := adjMat_preimage_sum (n := n) (k := k) hn hj hwz_mem hwz_sum
  refine ⟨y, hyU, rfl, ?_⟩
  have hzero : adjMat (JRel n k) i1 *ᵥ (v - y) - lam (j + 1) • (v - y) = 0 := by
    have h' : adjMat (JRel n k) i1 *ᵥ (v - y) - lam (j + 1) • (v - y) =
        (adjMat (JRel n k) i1 *ᵥ v - lam (j + 1) • v) -
          (adjMat (JRel n k) i1 *ᵥ y - lam (j + 1) • y) := by
      simp only [Matrix.mulVec_sub, smul_sub]
      abel
    rw [h', hy_action, sub_self]
  exact sub_eq_zero.mp hzero

private theorem johnsonLayer_decomp_step_exists
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {j : ℕ} (hj : j + 1 ≤ k)
    {v : JX n k} (hv : v ∈ johnsonLayer n k (j + 1))
    (hex : ∀ v ∈ johnsonLayer n k j, ∃ w : Fin (j + 1) → JX n k,
      (∀ l, w l ∈ johnsonEigenspace n k l.val) ∧ v = ∑ l, w l)
    (huniq : ∀ w : Fin (j + 1) → JX n k,
      (∀ l, w l ∈ johnsonEigenspace n k l.val) → ∑ l, w l = 0 → ∀ l, w l = 0) :
    ∃ w : Fin (j + 2) → JX n k, (∀ l, w l ∈ johnsonEigenspace n k l.val) ∧ v = ∑ l, w l := by
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let z : JX n k := adjMat (JRel n k) i1 *ᵥ v - (eberlein n k 1 (j + 1) : ℝ) • v
  have hzU : z ∈ johnsonLayer n k j := by
    simpa [z, i1] using adjMat_johnsonLayer_sub_eberlein_mem (n := n) (k := k) i1 (j := j) hv
  obtain ⟨wz, hwz_mem, hwz_sum⟩ := hex z hzU
  obtain ⟨y, hyU, hy_eq, hyA⟩ := exists_johnsonLayer_preimage hn hj hwz_mem hwz_sum
  let w : JX n k := v - y
  have hwU : w ∈ johnsonLayer n k (j + 1) :=
    Submodule.sub_mem _ hv (johnsonLayer_mono (by omega) hj hyU)
  have hwA1 : adjMat (JRel n k) i1 *ᵥ w = (eberlein n k 1 (j + 1) : ℝ) • w := by
    simpa [w, i1] using hyA
  have hw_mem : w ∈ johnsonEigenspace n k (j + 1) := by
    refine mem_johnsonEigenspace_succ_of_action h hn hj hwU ?_ hex huniq
    simpa [i1] using hwA1
  let yvec : Fin (j + 2) → JX n k :=
    Fin.snoc (fun l : Fin (j + 1) => eberleinCoeff n k l • wz l) w
  refine ⟨yvec, ?_, ?_⟩
  · intro l
    refine Fin.lastCases ?_ ?_ l
    · simpa [yvec, Fin.snoc_last, Fin.val_last] using hw_mem
    · intro l0
      simpa [yvec, Fin.snoc_castSucc] using
        Submodule.smul_mem _ (eberleinCoeff n k l0) (hwz_mem l0)
  · have hsum_cast : (∑ l : Fin (j + 2), yvec l) =
        (∑ l : Fin (j + 1), eberleinCoeff n k l • wz l) + w := by
      rw [Fin.sum_univ_castSucc (n := j + 1)]
      simp [yvec, Fin.snoc_castSucc, Fin.snoc_last]
    calc
      v = y + w := by simp [w]
      _ = (∑ l : Fin (j + 1), eberleinCoeff n k l • wz l) + w := by rw [hy_eq]
      _ = ∑ l : Fin (j + 2), yvec l := hsum_cast.symm

private theorem johnsonLayer_decomp_unique_last (hn : 2 * k ≤ n) {j : ℕ} (hj : j + 1 ≤ k)
    {w' : Fin (j + 2) → JX n k} (hw' : ∀ l, w' l ∈ johnsonEigenspace n k l.val)
    (hsum : (∑ l : Fin (j + 2), w' l) = 0) (huniq : ∀ u : Fin (j + 1) → JX n k,
      (∀ l, u l ∈ johnsonEigenspace n k l.val) → (∑ l, u l) = 0 → ∀ l, u l = 0) :
    w' (Fin.last (j + 1)) = 0 := by
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let lam : ℕ → ℝ := fun m => (eberlein n k 1 m : ℝ)
  have hlam_ne : ∀ m : Fin (j + 1), lam m.val - lam (j + 1) ≠ 0 := fun m =>
    eberlein_one_sub_ne hn m.isLt hj
  have hsum_split : (∑ m : Fin (j + 1), w' m.castSucc) + w' (Fin.last (j + 1)) = 0 := by
    simpa [Fin.sum_univ_castSucc] using hsum
  have hsc : (∑ m : Fin (j + 1), w' m.castSucc) = -w' (Fin.last (j + 1)) :=
    eq_neg_iff_add_eq_zero.mpr hsum_split
  have hkill_last : adjMat (JRel n k) i1 *ᵥ w' (Fin.last (j + 1)) -
      lam (j + 1) • w' (Fin.last (j + 1)) = 0 := by
    have hA := mem_johnsonEigenspace_iff_eigen (hw' (Fin.last (j + 1))) i1
    have hA' : adjMat (JRel n k) i1 *ᵥ w' (Fin.last (j + 1)) =
        lam (j + 1) • w' (Fin.last (j + 1)) := by
      simpa [lam, i1, Fin.val_last] using hA
    rw [hA', sub_self]
  have hzero : ∑ m : Fin (j + 1),
      (lam m.val - lam (j + 1)) • w' m.castSucc = 0 := by
    have hcalc : adjMat (JRel n k) i1 *ᵥ (∑ m : Fin (j + 1), w' m.castSucc) -
        lam (j + 1) • (∑ m : Fin (j + 1), w' m.castSucc) =
        ∑ m : Fin (j + 1), (lam m.val - lam (j + 1)) • w' m.castSucc := by
      rw [Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      have hA : adjMat (JRel n k) i1 *ᵥ w' m.castSucc = lam m.val • w' m.castSucc := by
        simpa [lam, i1] using mem_johnsonEigenspace_iff_eigen (hw' m.castSucc) i1
      rw [hA, ← sub_smul]
    have hzero0 : adjMat (JRel n k) i1 *ᵥ (∑ m : Fin (j + 1), w' m.castSucc) -
        lam (j + 1) • (∑ m : Fin (j + 1), w' m.castSucc) = 0 := by
      rw [hsc, Matrix.mulVec_neg, smul_neg]
      have h := congrArg Neg.neg hkill_last
      rw [neg_sub, neg_zero] at h
      simpa [sub_eq_add_neg, add_comm] using h
    rw [← hcalc]
    exact hzero0
  have hcoeff_zero := huniq (fun m => (lam m.val - lam (j + 1)) • w' m.castSucc)
    (fun m => Submodule.smul_mem _ _ (hw' m.castSucc)) hzero
  have hcast_zero : ∀ m : Fin (j + 1), w' m.castSucc = 0 := fun m =>
    (smul_eq_zero.mp (hcoeff_zero m)).resolve_left (hlam_ne m)
  have h' := hsum_split
  rw [show (∑ m : Fin (j + 1), w' m.castSucc) = 0 by simp [hcast_zero]] at h'
  simpa using h'

private theorem johnsonLayer_decomp_unique_castSucc (hn : 2 * k ≤ n) {j : ℕ} (hj : j + 1 ≤ k)
    {w' : Fin (j + 2) → JX n k} (hw' : ∀ l, w' l ∈ johnsonEigenspace n k l.val)
    (hsum : (∑ l : Fin (j + 2), w' l) = 0) (hlast : w' (Fin.last (j + 1)) = 0)
    (huniq : ∀ u : Fin (j + 1) → JX n k,
      (∀ l, u l ∈ johnsonEigenspace n k l.val) → (∑ l, u l) = 0 → ∀ l, u l = 0) :
    ∀ m : Fin (j + 1), w' m.castSucc = 0 := by
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let lam : ℕ → ℝ := fun m => (eberlein n k 1 m : ℝ)
  have hlam_ne : ∀ m : Fin (j + 1), lam m.val - lam (j + 1) ≠ 0 := fun m =>
    eberlein_one_sub_ne hn m.isLt hj
  have hsum_split : (∑ m : Fin (j + 1), w' m.castSucc) + w' (Fin.last (j + 1)) = 0 := by
    simpa [Fin.sum_univ_castSucc] using hsum
  have hsc : (∑ m : Fin (j + 1), w' m.castSucc) = 0 := by
    rw [hlast, add_zero] at hsum_split
    exact hsum_split
  have hzero : ∑ m : Fin (j + 1),
      (lam m.val - lam (j + 1)) • w' m.castSucc = 0 := by
    have hcalc : adjMat (JRel n k) i1 *ᵥ (∑ m : Fin (j + 1), w' m.castSucc) -
        lam (j + 1) • (∑ m : Fin (j + 1), w' m.castSucc) =
        ∑ m : Fin (j + 1), (lam m.val - lam (j + 1)) • w' m.castSucc := by
      rw [Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      have hA : adjMat (JRel n k) i1 *ᵥ w' m.castSucc = lam m.val • w' m.castSucc := by
        simpa [lam, i1] using mem_johnsonEigenspace_iff_eigen (hw' m.castSucc) i1
      rw [hA, ← sub_smul]
    rw [← hcalc, hsc]
    simp
  have hcoeff_zero := huniq (fun m => (lam m.val - lam (j + 1)) • w' m.castSucc)
    (fun m => Submodule.smul_mem _ _ (hw' m.castSucc)) hzero
  exact fun m => (smul_eq_zero.mp (hcoeff_zero m)).resolve_left (hlam_ne m)

private theorem johnsonLayer_decomp_step_unique (hn : 2 * k ≤ n) {j : ℕ} (hj : j + 1 ≤ k)
    {w' : Fin (j + 2) → JX n k} (hw' : ∀ l, w' l ∈ johnsonEigenspace n k l.val)
    (hsum : (∑ l : Fin (j + 2), w' l) = 0) (huniq : ∀ u : Fin (j + 1) → JX n k,
      (∀ l, u l ∈ johnsonEigenspace n k l.val) → (∑ l, u l) = 0 → ∀ l, u l = 0) :
    ∀ l, w' l = 0 := by
  have hlast := johnsonLayer_decomp_unique_last hn hj hw' hsum huniq
  have hcast := johnsonLayer_decomp_unique_castSucc hn hj hw' hsum hlast huniq
  intro l
  refine Fin.lastCases hlast ?_ l
  intro m
  simpa using hcast m

private theorem johnsonLayer_decomp_aux (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) :
    ∀ j, j ≤ k → (∀ v ∈ johnsonLayer n k j, ∃ w : Fin (j + 1) → JX n k,
        (∀ l : Fin (j + 1), w l ∈ johnsonEigenspace n k l.val) ∧ v = ∑ l : Fin (j + 1), w l) ∧
      (∀ w : Fin (j + 1) → JX n k, (∀ l : Fin (j + 1), w l ∈ johnsonEigenspace n k l.val) →
        (∑ l : Fin (j + 1), w l) = 0 → ∀ l, w l = 0) := by
  intro j
  induction j with
  | zero => intro _; exact johnsonLayer_decomp_zero h hn
  | succ j ih =>
    intro hj
    have hj' : j ≤ k := by omega
    obtain ⟨hex, huniq⟩ := ih hj'
    exact ⟨fun v hv => johnsonLayer_decomp_step_exists h hn hj hv hex huniq,
      fun w hw hsum => johnsonLayer_decomp_step_unique hn hj hw hsum huniq⟩

private theorem choose_pred_lt_choose {n j : ℕ} (hj : 1 ≤ j) (hn : 2 * j ≤ n) :
    n.choose (j - 1) < n.choose j := by
  have hpos : 0 < n.choose (j - 1) := Nat.choose_pos (by omega)
  have h := Nat.choose_succ_right_eq n (j - 1)
  have hj' : (j - 1) + 1 = j := by omega
  rw [hj'] at h
  have hlt : j < n - (j - 1) := by omega
  have hmul : n.choose (j - 1) * j < n.choose j * j := by
    calc
      n.choose (j - 1) * j < n.choose (j - 1) * (n - (j - 1)) :=
        Nat.mul_lt_mul_of_pos_left hlt hpos
      _ = n.choose j * j := h.symm
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem johnsonEigenspace_ne_bot
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {j : ℕ} (hj : j ≤ k) :
    johnsonEigenspace n k j ≠ ⊥ := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [johnsonEigenspace_zero_eq_layer h hn]
    intro hbot
    have hk : k ≤ n := by omega
    have hX : Nonempty (Set.powersetCard (Fin n) k) := by
      rw [← Fintype.card_pos_iff, Set.powersetCard.fintypeCard, Fintype.card_fin]
      exact Nat.choose_pos hk
    obtain ⟨x⟩ := hX
    have h1 : (1 : Set.powersetCard (Fin n) k → ℝ) ∈ johnsonLayer n k 0 := by
      rw [mem_johnsonLayer_zero_iff]
      exact ⟨1, one_smul _ _⟩
    rw [hbot] at h1
    have h1zero : (1 : ℝ) = 0 := by
      simpa using congrFun h1 x
    exact one_ne_zero h1zero
  · obtain ⟨hex, _⟩ := johnsonLayer_decomp_aux (n := n) (k := k) h hn j hj
    intro hbot
    have hle : johnsonLayer n k j ≤ johnsonLayer n k (j - 1) := by
      intro v hv
      obtain ⟨w, hwmem, hwsum⟩ := hex v hv
      have hlast_mem : w (Fin.last j) ∈ (⊥ : Submodule ℝ (JX n k)) := by
        rw [← hbot]
        simpa using hwmem (Fin.last j)
      have hlast_zero : w (Fin.last j) = 0 := by simpa using hlast_mem
      rw [hwsum, Fin.sum_univ_castSucc, hlast_zero, add_zero]
      refine Submodule.sum_mem _ fun l _ => ?_
      exact johnsonLayer_mono (by omega) (by omega)
        (johnsonEigenspace_le_layer l.val (hwmem l.castSucc))
    have heq : johnsonLayer n k j = johnsonLayer n k (j - 1) :=
      le_antisymm hle (johnsonLayer_mono (by omega) hj)
    have hfr := johnsonLayer_finrank (n := n) (k := k) (j := j) hj hn
    have hfr' := johnsonLayer_finrank (n := n) (k := k) (j := j - 1) (by omega) hn
    rw [heq] at hfr
    have heqchoose : n.choose (j - 1) = n.choose j := by
      rw [← hfr', hfr]
    exact (ne_of_lt (choose_pred_lt_choose hjpos (by omega : 2 * j ≤ n))) heqchoose

private noncomputable def idempotentCoeff
    (_h : IsAssocScheme (JRel n k)) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) (l : Fin (k + 1)) : Fin (k + 1) → ℝ :=
  Classical.choose ((mem_bmAlgebra_iff_exists_sum (rel := JRel n k)).1 (hE.mem_bmAlgebra l))

private theorem idempotentCoeff_spec (h : IsAssocScheme (JRel n k)) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) (l : Fin (k + 1)) :
    ∑ i, idempotentCoeff h hE l i • adjMat (JRel n k) i = E l :=
  Classical.choose_spec ((mem_bmAlgebra_iff_exists_sum (rel := JRel n k)).1 (hE.mem_bmAlgebra l))

private noncomputable def eigenScalar (h : IsAssocScheme (JRel n k)) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) (l j : Fin (k + 1)) : ℝ :=
  ∑ i, idempotentCoeff h hE l i * (eberlein n k i.val j.val : ℝ)

private theorem idempotent_mulVec_eq_eigenScalar
    (h : IsAssocScheme (JRel n k)) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) (l j : Fin (k + 1))
    {w : Set.powersetCard (Fin n) k → ℝ} (hw : w ∈ johnsonEigenspace n k j.val) :
    E l *ᵥ w = eigenScalar h hE l j • w := by
  rw [← idempotentCoeff_spec h hE l, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, mem_johnsonEigenspace_iff_eigen hw, smul_smul]
  rw [← Finset.sum_smul]
  rfl

private theorem eigenScalar_sq_eq_self (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n)
    {E : Fin (k + 1) → JMat n k} (hE : IsPrimitiveIdempotents (JRel n k) E) (l j : Fin (k + 1)) :
    eigenScalar h hE l j * eigenScalar h hE l j = eigenScalar h hE l j := by
  obtain ⟨w, hwmem, hwne⟩ : ∃ w : Set.powersetCard (Fin n) k → ℝ,
      w ∈ johnsonEigenspace n k j.val ∧ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply johnsonEigenspace_ne_bot (n := n) (k := k) h hn (by omega : j.val ≤ k)
    rw [Submodule.eq_bot_iff]
    intro w hw
    by_contra hw0
    exact hw0 (hcon w hw)
  have h1 := idempotent_mulVec_eq_eigenScalar h hE l j hwmem
  have h2 : E l *ᵥ (E l *ᵥ w) = E l *ᵥ w := by
    rw [Matrix.mulVec_mulVec, (hE.complete.idem l).eq]
  rw [h1, Matrix.mulVec_smul, h1, smul_smul] at h2
  exact smul_left_injective ℝ hwne h2

private theorem eigenScalar_eq_zero_or_one (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n)
    {E : Fin (k + 1) → JMat n k} (hE : IsPrimitiveIdempotents (JRel n k) E) (l j : Fin (k + 1)) :
    eigenScalar h hE l j = 0 ∨ eigenScalar h hE l j = 1 := by
  rcases eq_or_ne (eigenScalar h hE l j) 0 with h0 | h0
  · exact Or.inl h0
  · right
    have hs := eigenScalar_sq_eq_self h hn hE l j
    have : eigenScalar h hE l j * eigenScalar h hE l j = eigenScalar h hE l j * 1 := by
      simpa using hs
    exact mul_left_cancel₀ h0 this

private theorem sum_eigenScalar_eq_one (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n)
    {E : Fin (k + 1) → JMat n k} (hE : IsPrimitiveIdempotents (JRel n k) E) (j : Fin (k + 1)) :
    ∑ l, eigenScalar h hE l j = 1 := by
  obtain ⟨w, hwmem, hwne⟩ : ∃ w : Set.powersetCard (Fin n) k → ℝ,
      w ∈ johnsonEigenspace n k j.val ∧ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply johnsonEigenspace_ne_bot (n := n) (k := k) h hn (by omega : j.val ≤ k)
    rw [Submodule.eq_bot_iff]
    intro w hw
    by_contra hw0
    exact hw0 (hcon w hw)
  have hsum := hE.complete.complete
  have h1 : (∑ l, E l) *ᵥ w = w := by
    rw [hsum]
    simp
  have h2 : (∑ l, E l) *ᵥ w = (∑ l, eigenScalar h hE l j) • w := by
    rw [Matrix.sum_mulVec]
    simp_rw [idempotent_mulVec_eq_eigenScalar h hE _ j hwmem, Finset.sum_smul]
  rw [h2] at h1
  have h3 : (∑ l, eigenScalar h hE l j) • w = (1 : ℝ) • w := by
    simpa using h1
  exact smul_left_injective ℝ hwne h3

private theorem eigenScalar_unique_one (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n)
    {E : Fin (k + 1) → JMat n k} (hE : IsPrimitiveIdempotents (JRel n k) E) (j : Fin (k + 1)) :
    ∃! l : Fin (k + 1), eigenScalar h hE l j = 1 := by
  have hsum := sum_eigenScalar_eq_one h hn hE j
  have hex : ∃ l, eigenScalar h hE l j = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ l, eigenScalar h hE l j = 0 := by
      intro l
      rcases eigenScalar_eq_zero_or_one h hn hE l j with h0 | h1
      · exact h0
      · exact absurd h1 (hnone l)
    have : (∑ l, eigenScalar h hE l j) = 0 := by simp [hzero]
    linarith
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, hl, fun l' hl' => ?_⟩
  by_contra hne
  have hnonneg : ∀ x ∈ Finset.univ.erase l, 0 ≤ eigenScalar h hE x j := by
    intro x _
    rcases eigenScalar_eq_zero_or_one h hn hE x j with h0 | h1
    · simp [h0]
    · simp [h1]
  have hrest : (∑ x ∈ Finset.univ.erase l, eigenScalar h hE x j) = 0 := by
    have h := Finset.add_sum_erase (Finset.univ : Finset (Fin (k + 1)))
      (fun x => eigenScalar h hE x j) (Finset.mem_univ l)
    rw [hl, hsum] at h
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrest l'
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ l'⟩)
  linarith

private theorem one_mem_johnsonEigenspace_zero (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) :
    (1 : Set.powersetCard (Fin n) k → ℝ) ∈ johnsonEigenspace n k 0 := by
  have hU : (1 : Set.powersetCard (Fin n) k → ℝ) ∈ johnsonLayer n k 0 := by
    rw [mem_johnsonLayer_zero_iff]
    exact ⟨1, one_smul ℝ _⟩
  exact (mem_johnsonEigenspace).2 ⟨hU, fun i => adjMat_johnsonLayer_zero h hn i hU⟩

private theorem eigenScalar_zero_zero_eq_one (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n)
    {E : Fin (k + 1) → JMat n k} (hE : IsPrimitiveIdempotents (JRel n k) E) :
    eigenScalar h hE 0 0 = 1 := by
  let X := Set.powersetCard (Fin n) k
  have hX : Nonempty X := by
    rw [← Fintype.card_pos_iff, Set.powersetCard.fintypeCard, Fintype.card_fin]
    exact Nat.choose_pos (by omega : k ≤ n)
  obtain ⟨x⟩ := hX
  have hwmem : (1 : X → ℝ) ∈ johnsonEigenspace n k 0 := one_mem_johnsonEigenspace_zero h hn
  have hact := idempotent_mulVec_eq_eigenScalar h hE 0 0 hwmem
  have hE0 : E 0 *ᵥ (1 : X → ℝ) = 1 := by
    rw [hE.apply_zero, Matrix.smul_mulVec]
    funext y
    have hcard : (Fintype.card X : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one,
      Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [inv_mul_cancel₀ hcard]
  have hone_scalar : eigenScalar h hE 0 0 • (1 : X → ℝ) = 1 := by
    rw [← hact, hE0]
  have := congrFun hone_scalar x
  simpa using this

private theorem row_exists_eigenScalar_one (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n)
    {E : Fin (k + 1) → JMat n k} (hE : IsPrimitiveIdempotents (JRel n k) E) (l : Fin (k + 1)) :
    ∃ j : Fin (k + 1), eigenScalar h hE l j = 1 := by
  have hnonzero : ∃ v : Set.powersetCard (Fin n) k → ℝ, E l *ᵥ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hE.ne_zero l
    ext x y
    have hv := congrFun (hcon (Pi.single y 1)) x
    rw [Matrix.mulVec_single_one] at hv
    simpa using hv
  obtain ⟨v, hv⟩ := hnonzero
  obtain ⟨hex, _⟩ := johnsonLayer_decomp_aux (n := n) (k := k) h hn k le_rfl
  have hvtop : v ∈ johnsonLayer n k k := by
    rw [johnsonLayer_top]
    exact Submodule.mem_top
  obtain ⟨w, hwmem, hwsum⟩ := hex v hvtop
  have hsum : E l *ᵥ v = ∑ j : Fin (k + 1), eigenScalar h hE l j • w j := by
    rw [hwsum, Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact idempotent_mulVec_eq_eigenScalar h hE l j (hwmem j)
  have hsum_ne : (∑ j : Fin (k + 1), eigenScalar h hE l j • w j) ≠ 0 := by
    rwa [← hsum]
  by_contra hnone
  push Not at hnone
  have hzero : ∀ j : Fin (k + 1), eigenScalar h hE l j = 0 := by
    intro j
    rcases eigenScalar_eq_zero_or_one h hn hE l j with h0 | h1
    · exact h0
    · exact absurd h1 (hnone j)
  apply hsum_ne
  simp [hzero]

private theorem sum_Iic_fin {α : Type*} [AddCommMonoid α] (j : Fin (k + 1))
    (f : Fin (k + 1) → α) : ∑ l ∈ Finset.Iic j, f l =
      ∑ m : Fin (j.val + 1), f ⟨m.val, by omega⟩ := by
  classical
  symm
  refine Finset.sum_bij (fun m _ => (⟨m.val, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
  · intro m _
    simp only [Finset.mem_Iic, Fin.le_def]
    exact Nat.lt_succ_iff.mp m.isLt
  · intro m1 _ m2 _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro l hl
    refine ⟨⟨l.val, ?_⟩, Finset.mem_univ _, ?_⟩
    · exact Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hl))
    · exact Fin.ext rfl
  · intro m _
    rfl

private theorem exists_johnson_decomp (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n)
    (v : Set.powersetCard (Fin n) k → ℝ) : ∃ w : Fin (k + 1) → JX n k,
      (∀ m, w m ∈ johnsonEigenspace n k m.val) ∧ v = ∑ m, w m := by
  obtain ⟨hex, _⟩ := johnsonLayer_decomp_aux (n := n) (k := k) h hn k le_rfl
  exact hex v (by rw [johnsonLayer_top]; exact Submodule.mem_top)

private theorem reindexed_idempotent_mulVec_of_mem (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n)
    {E : Fin (k + 1) → JMat n k} (hE : IsPrimitiveIdempotents (JRel n k) E)
    (σ : Fin (k + 1) ≃ Fin (k + 1)) (hσ_spec : ∀ j, eigenScalar h hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar h hE l j = 1 → l = σ j)
    (m j : Fin (k + 1)) {w : Set.powersetCard (Fin n) k → ℝ}
    (hw : w ∈ johnsonEigenspace n k m.val) : E (σ j) *ᵥ w = if j = m then w else 0 := by
  have hsc := idempotent_mulVec_eq_eigenScalar h hE (σ j) m hw
  by_cases hjm : j = m
  · subst hjm
    simp [hsc, hσ_spec j]
  · rw [hsc]
    have hne : eigenScalar h hE (σ j) m ≠ 1 := by
      intro h1
      exact hjm (σ.injective (hσ_unique m (σ j) h1))
    rcases eigenScalar_eq_zero_or_one h hn hE (σ j) m with h0 | h1
    · simp [hjm, h0]
    · exact absurd h1 hne

private theorem reindexed_idempotent_mulVec_of_decomp
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar h hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar h hE l j = 1 → l = σ j) (w : Fin (k + 1) → JX n k)
    (hw : ∀ m, w m ∈ johnsonEigenspace n k m.val) (j : Fin (k + 1)) :
    E (σ j) *ᵥ (∑ m, w m) = w j := by
  rw [Matrix.mulVec_sum]
  simp_rw [reindexed_idempotent_mulVec_of_mem h hn hE σ hσ_spec hσ_unique _ j (hw _)]
  simp

private theorem reindexed_idempotent_mulVec_of_eq_sum
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar h hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar h hE l j = 1 → l = σ j) (v : Set.powersetCard (Fin n) k → ℝ)
    {w : Fin (k + 1) → JX n k}
    (hw : ∀ m, w m ∈ johnsonEigenspace n k m.val) (hv : v = ∑ m, w m) (j : Fin (k + 1)) :
    E (σ j) *ᵥ v = w j := by
  rw [hv]
  exact reindexed_idempotent_mulVec_of_decomp h hn hE σ hσ_spec hσ_unique w hw j

private theorem sum_fin_eq_sum_full {j : Fin (k + 1)} {w : Fin (k + 1) → JX n k}
    (hzero : ∀ l, j.val < l.val → w l = 0) :
    (∑ m : Fin (j.val + 1), w ⟨m.val, by omega⟩) = ∑ l : Fin (k + 1), w l := by
  rw [← sum_Iic_fin j w]
  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
  exact hzero l (by
    have hnot : ¬ l ≤ j := fun hle => hl (Finset.mem_Iic.mpr hle)
    exact Nat.lt_of_not_le (fun hle => hnot (Fin.le_def.mpr hle)))

private theorem exists_full_johnson_decomp
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {j : Fin (k + 1)}
    {v : JX n k} (hv : v ∈ johnsonLayer n k j.val) :
    ∃ wfull : Fin (k + 1) → JX n k,
      (∀ l, wfull l ∈ johnsonEigenspace n k l.val) ∧
        (∀ l, j.val < l.val → wfull l = 0) ∧ v = ∑ l, wfull l := by
  obtain ⟨w, hwmem, hwv⟩ :=
    (johnsonLayer_decomp_aux (n := n) (k := k) h hn j.val (by omega)).1 v hv
  let wfull : Fin (k + 1) → JX n k := fun l =>
    if hl : l.val ≤ j.val then w ⟨l.val, Nat.lt_succ_of_le hl⟩ else 0
  have hwfull_mem : ∀ l, wfull l ∈ johnsonEigenspace n k l.val := by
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

private theorem sum_Iic_reindexed_idempotent_mulVec_eq_self_of_mem
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar h hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar h hE l j = 1 → l = σ j)
    (j : Fin (k + 1)) {v : JX n k} (hv : v ∈ johnsonLayer n k j.val) :
    (∑ l ∈ Finset.Iic j, E (σ l)) *ᵥ v = v := by
  obtain ⟨wfull, hwfull_mem, hwfull_zero, hwfull_sum⟩ := exists_full_johnson_decomp h hn hv
  calc
    (∑ l ∈ Finset.Iic j, E (σ l)) *ᵥ v
        = ∑ m : Fin (j.val + 1), E (σ ⟨m.val, by omega⟩) *ᵥ v := by
            rw [sum_Iic_fin j (fun l => E (σ l)), Matrix.sum_mulVec]
    _ = ∑ m : Fin (j.val + 1), wfull ⟨m.val, by omega⟩ := by
            apply Finset.sum_congr rfl
            intro m _
            exact reindexed_idempotent_mulVec_of_eq_sum h hn hE σ hσ_spec hσ_unique v
              hwfull_mem hwfull_sum _
    _ = v := by
            rw [sum_fin_eq_sum_full hwfull_zero]
            exact hwfull_sum.symm

private theorem sum_Iic_reindexed_idempotents_mulVec_mem
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar h hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar h hE l j = 1 → l = σ j) (j : Fin (k + 1)) (v : JX n k) :
    (∑ l ∈ Finset.Iic j, E (σ l)) *ᵥ v ∈ johnsonLayer n k j.val := by
  obtain ⟨w, hwmem, hwv⟩ := exists_johnson_decomp h hn v
  have hP : (∑ l ∈ Finset.Iic j, E (σ l)) *ᵥ v = ∑ l ∈ Finset.Iic j, w l := by
    rw [Matrix.sum_mulVec]
    apply Finset.sum_congr rfl
    intro l _
    exact reindexed_idempotent_mulVec_of_eq_sum h hn hE σ hσ_spec hσ_unique v hwmem hwv l
  rw [hP]
  refine Submodule.sum_mem _ fun l hl => ?_
  exact johnsonLayer_mono (Fin.le_def.mp (Finset.mem_Iic.mp hl)) (by omega)
    (johnsonEigenspace_le_layer (n := n) (k := k) l.val (hwmem l))

private theorem range_sum_Iic_reindexed_idempotents
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar h hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar h hE l j = 1 → l = σ j) (j : Fin (k + 1)) :
    LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic j, E (σ l))) = johnsonLayer n k j.val := by
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    exact sum_Iic_reindexed_idempotents_mulVec_mem h hn hE σ hσ_spec hσ_unique j v
  · intro v hv
    refine ⟨v, ?_⟩
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    exact sum_Iic_reindexed_idempotent_mulVec_eq_self_of_mem h hn hE σ hσ_spec hσ_unique j hv

private theorem exists_reindexed_primitiveIdempotents
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) :
    ∃ (σ : Fin (k + 1) ≃ Fin (k + 1)) (E' : Fin (k + 1) → JMat n k),
      E' = (fun j => E (σ j)) ∧ IsPrimitiveIdempotents (JRel n k) E' ∧
        (∀ j, eigenScalar h hE (σ j) j = 1) ∧ (∀ j l, eigenScalar h hE l j = 1 → l = σ j) := by
  let f : Fin (k + 1) → Fin (k + 1) := fun j => (eigenScalar_unique_one h hn hE j).choose
  have hf_spec : ∀ j, eigenScalar h hE (f j) j = 1 := fun j =>
    (eigenScalar_unique_one h hn hE j).choose_spec.1
  have hf_unique : ∀ j l, eigenScalar h hE l j = 1 → l = f j := fun j l hl =>
    (eigenScalar_unique_one h hn hE j).choose_spec.2 l hl
  have hf_surj : Function.Surjective f := by
    intro l
    obtain ⟨j, hj⟩ := row_exists_eigenScalar_one h hn hE l
    exact ⟨j, (hf_unique j l hj).symm⟩
  let σ : Fin (k + 1) ≃ Fin (k + 1) := Equiv.ofBijective f hf_surj.bijective_of_finite
  have hσ_apply : ∀ j, σ j = f j := fun _ => rfl
  have hσ_spec : ∀ j, eigenScalar h hE (σ j) j = 1 := fun j => by
    rw [hσ_apply j]; exact hf_spec j
  have hσ_unique : ∀ j l, eigenScalar h hE l j = 1 → l = σ j := fun j l hl => by
    rw [hσ_apply j]; exact hf_unique j l hl
  have hσ_zero : σ 0 = 0 := by
    have h00 := eigenScalar_zero_zero_eq_one h hn hE
    exact (hσ_unique 0 0 h00).symm
  let E' : Fin (k + 1) → JMat n k := fun j => E (σ j)
  refine ⟨σ, E', rfl, ?_, hσ_spec, hσ_unique⟩
  refine
    { complete := ?_
      ne_zero := fun j => hE.ne_zero (σ j)
      mem_bmAlgebra := fun j => hE.mem_bmAlgebra (σ j)
      apply_zero := ?_ }
  · have hcomp := (CompleteOrthogonalIdempotents.equiv (e := E) (i := σ)).2 hE.complete
    simpa [E', Function.comp_def] using hcomp
  · change E (σ 0) = _
    rw [hσ_zero]
    exact hE.apply_zero

private theorem eigenmatrix_reindexed_idempotent
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar h hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar h hE l j = 1 → l = σ j)
    (hE' : IsPrimitiveIdempotents (JRel n k) (fun j => E (σ j))) (i j : Fin (k + 1)) :
    eigenmatrix (JRel n k) (fun j => E (σ j)) j i = (eberlein n k i j : ℝ) := by
  have hc : adjMat (JRel n k) i * (fun j => E (σ j)) j =
      (eberlein n k i.val j.val : ℝ) • (fun j => E (σ j)) j := by
    apply Matrix.mulVecLin_inj.mp
    apply LinearMap.ext
    intro v
    change (adjMat (JRel n k) i * E (σ j)) *ᵥ v =
      ((eberlein n k i.val j.val : ℝ) • E (σ j)) *ᵥ v
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    obtain ⟨w, hwmem, hwv⟩ := exists_johnson_decomp h hn v
    have hEj : E (σ j) *ᵥ v = w j :=
      reindexed_idempotent_mulVec_of_eq_sum h hn hE σ hσ_spec hσ_unique v hwmem hwv j
    rw [hEj]
    exact mem_johnsonEigenspace_iff_eigen (hwmem j) i
  exact eigenmatrix_eq_of_adjMat_mul_eq_smul (rel := JRel n k) hE' (i := j) (j := i) hc

private theorem trace_sum_Iic_reindexed_idempotent
    (h : IsAssocScheme (JRel n k)) (hn : 2 * k ≤ n) {E : Fin (k + 1) → JMat n k}
    (hE : IsPrimitiveIdempotents (JRel n k) E) (σ : Fin (k + 1) ≃ Fin (k + 1))
    (hσ_spec : ∀ j, eigenScalar h hE (σ j) j = 1)
    (hσ_unique : ∀ j l, eigenScalar h hE l j = 1 → l = σ j)
    (hE' : IsPrimitiveIdempotents (JRel n k) (fun j => E (σ j))) (j : Fin (k + 1)) :
    ∑ l ∈ Finset.Iic j, (E (σ l)).trace = n.choose j := by
  have hidem : IsIdempotentElem (∑ l ∈ Finset.Iic j, E (σ l)) :=
    hE'.complete.toOrthogonalIdempotents.isIdempotentElem_sum
  have htrace := Matrix.IsIdempotentElem.trace_eq_rank hidem
  have hrange := range_sum_Iic_reindexed_idempotents h hn hE σ hσ_spec hσ_unique j
  rw [← Matrix.trace_sum, htrace, ← Matrix.finrank_range_mulVecLin]
  have hrange' : (∑ l ∈ Finset.Iic j, E (σ l)).mulVecLin.range = johnsonLayer n k j.val := by
    simpa [Matrix.toLin'_apply'] using hrange
  rw [hrange', johnsonLayer_finrank (n := n) (k := k) (j := j.val) (by omega) hn]

/-- **The eigenmatrix of the Johnson scheme.** For `2k ≤ n`, the primitive idempotents of the
Johnson scheme `J(n, k)` have first eigenmatrix entries equal to the Eberlein values, and the
cumulative sums of the idempotents have trace `C(n, j)` and range the span of the indicators of
the `k`-sets containing a fixed `j`-set. -/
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
  classical
  have h : IsAssocScheme (JRel n k) := by
    simpa [JRel, Fintype.card_fin] using
      isAssocScheme_johnsonRel (α := Fin n) (k := k) (by simpa using hn)
  refine ⟨by simpa [JRel] using h, ?_⟩
  obtain ⟨E, hE⟩ := h.exists_isPrimitiveIdempotents
  obtain ⟨σ, E', hE'_eq, hE', hσ_spec, hσ_unique⟩ :=
    exists_reindexed_primitiveIdempotents h hn hE
  refine ⟨E', hE', ?_, ?_⟩
  · intro i j
    have hEm := eigenmatrix_reindexed_idempotent h hn hE σ hσ_spec hσ_unique
      (by simpa [hE'_eq] using hE') i j
    simpa [hE'_eq, JRel] using hEm
  · intro j
    have hE'' : IsPrimitiveIdempotents (JRel n k) (fun j => E (σ j)) := by
      simpa [hE'_eq] using hE'
    constructor
    · simpa [hE'_eq] using
        trace_sum_Iic_reindexed_idempotent h hn hE σ hσ_spec hσ_unique hE'' j
    · have hrange := range_sum_Iic_reindexed_idempotents h hn hE σ hσ_spec hσ_unique j
      rw [hE'_eq]
      change LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic j, E (σ l))) =
        Submodule.span ℝ (Set.range fun T : {T : Finset (Fin n) // T.card = j} =>
          T.val.containsVec k)
      rw [hrange, johnsonLayer_def]
      rfl

end TauCeti
