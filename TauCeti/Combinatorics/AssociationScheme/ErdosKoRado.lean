/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.ErdosKoRadoAux
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.IndepNum
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness in the Erdős–Ko–Rado theorem

The Johnson scheme on the `k`-subsets of `Fin n` has an invariant filtration `U_0 ⊆ ⋯ ⊆ U_n`
whose successive quotients are eigenspaces of the class-`k` adjacency matrix `A_k`, the Kneser
graph. On `U_j / U_(j-1)` the matrix `A_k` acts by the Eberlein value
`eberlein n k k j = (-1)^j C(n - k - j, k - j)`. For `2k < n` the eigenvalue `θ = -C(n - k - 1,
k - 1)` is the smallest one and its eigenspace lies in `U_1`. Equality in Hoffman's ratio bound
then turns the characteristic vector of a maximum intersecting family into a `θ`-eigenvector,
so the family is a star after the classification in `ErdosKoRadoAux`.

## Main result

* `TauCeti.eq_star_of_intersecting`: an intersecting family of `C(n - 1, k - 1)` subsets of
  size `k` in `Fin n`, for `2k < n`, consists of all `k`-subsets through one point.
-/

public section

noncomputable section

open Finset Matrix

namespace TauCeti

variable {n k : ℕ}

private abbrev KneserVertex (n k : ℕ) := {s : Finset (Fin n) | s.card = k}

private abbrev U (n k j : ℕ) : Submodule ℝ (Set.powersetCard (Fin n) k → ℝ) :=
  Submodule.span ℝ (Set.range fun T : Set.powersetCard (Fin n) j => T.val.containsVec k)

private abbrev johnsonMat (n k : ℕ) :
    Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℝ :=
  adjMat (johnsonRel (α := Fin n) (k := k)) ⟨k, Nat.lt_succ_self k⟩

private lemma mulVec_kneser_eq_johnson (hk : 0 < k) (v : KneserVertex n k → ℝ)
    (A : Set.powersetCard (Fin n) k) :
    ((kneserGraph (Fin n) k).adjMatrix ℝ *ᵥ v) (powersetCardEquiv n k A) =
      (johnsonMat n k *ᵥ (fun C => v (powersetCardEquiv n k C))) A := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (powersetCardEquiv n k)
    (fun B => (kneserGraph (Fin n) k).adjMatrix ℝ (powersetCardEquiv n k A) B * v B)]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [adjMatrix_kneserGraph_powersetCardEquiv_apply hk A C]

private lemma U_zero_eq :
    U n k 0 = Submodule.span ℝ ({1} : Set (Set.powersetCard (Fin n) k → ℝ)) := by
  unfold U
  congr 1
  ext v
  constructor
  · rintro ⟨T, rfl⟩
    have hT : T.val = ∅ := Finset.card_eq_zero.mp (Set.powersetCard.card_eq T)
    have hi : T.val.containsVec k = (1 : Set.powersetCard (Fin n) k → ℝ) := by
      rw [hT, Finset.containsVec_empty]
    change T.val.containsVec k ∈ ({1} : Set (Set.powersetCard (Fin n) k → ℝ))
    rw [hi]
    exact Set.mem_singleton _
  · intro hv
    rw [Set.mem_singleton_iff] at hv
    refine ⟨⟨∅, by simp⟩, ?_⟩
    rw [hv]
    ext B
    simp

private lemma U_top : U n k k = ⊤ :=
  Finset.span_range_containsVec_self_eq_top (α := Fin n) k

private lemma U_bot_of_lt {j : ℕ} (hj : k < j) : U n k j = ⊥ := by
  unfold U
  rw [Submodule.span_eq_bot]
  rintro v ⟨T, rfl⟩
  exact Finset.containsVec_eq_zero_of_lt_card (T := T.val) (k := k)
    (by rw [Set.powersetCard.card_eq T]; exact hj)

private lemma johnsonMat_mulVec_one (hk : 0 < k) :
    johnsonMat n k *ᵥ (1 : Set.powersetCard (Fin n) k → ℝ) =
      (((n - k).choose k : ℕ) : ℝ) • (1 : Set.powersetCard (Fin n) k → ℝ) := by
  funext A
  let e := powersetCardEquiv n k
  have hG : (kneserGraph (Fin n) k).IsRegularOfDegree ((n - k).choose k) := by
    simpa using isRegularOfDegree_kneserGraph (α := Fin n) (k := k) hk
  have h1 := congrFun (SimpleGraph.IsRegularOfDegree.adjMatrix_mulVec_one
    (G := kneserGraph (Fin n) k) (R := ℝ) hG) (e A)
  have h1' : ((kneserGraph (Fin n) k).adjMatrix ℝ *ᵥ
        (fun _ : KneserVertex n k => (1 : ℝ))) (e A) = (((n - k).choose k : ℕ) : ℝ) := by
    simpa using h1
  have hpull := mulVec_kneser_eq_johnson (n := n) (k := k) hk
    (fun _ : KneserVertex n k => (1 : ℝ)) A
  calc
    (johnsonMat n k *ᵥ (1 : Set.powersetCard (Fin n) k → ℝ)) A
        = (johnsonMat n k *ᵥ
            (fun C => (fun _ : KneserVertex n k => (1 : ℝ)) (e C))) A := rfl
    _ = ((kneserGraph (Fin n) k).adjMatrix ℝ *ᵥ
          (fun _ : KneserVertex n k => (1 : ℝ))) (e A) := hpull.symm
    _ = (((n - k).choose k : ℕ) : ℝ) := h1'
    _ = ((((n - k).choose k : ℕ) : ℝ) •
          (1 : Set.powersetCard (Fin n) k → ℝ)) A := by simp

private lemma eigenvalue_eq_eberlein_zero (hk : 0 < k)
    {v : Set.powersetCard (Fin n) k → ℝ} {μ : ℝ} (hv0 : v ≠ 0)
    (hv : johnsonMat n k *ᵥ v = μ • v) (hmem : v ∈ U n k 0) :
    μ = (eberlein n k k 0 : ℝ) := by
  rw [U_zero_eq] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hv1 : v = c • (1 : Set.powersetCard (Fin n) k → ℝ) := hc.symm
  have hAv : johnsonMat n k *ᵥ v = (((n - k).choose k : ℕ) : ℝ) • v := by
    rw [hv1, Matrix.mulVec_smul, johnsonMat_mulVec_one hk, smul_smul, smul_smul, mul_comm]
  have hEq : μ • v = (((n - k).choose k : ℕ) : ℝ) • v := by
    rw [← hv, hAv]
  have hzero : (μ - (((n - k).choose k : ℕ) : ℝ)) • v = 0 := by
    rw [sub_smul, hEq, sub_self]
  have hμd : μ = (((n - k).choose k : ℕ) : ℝ) := by
    rcases smul_eq_zero.mp hzero with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hv0
  rw [hμd, eberlein_zero_right]
  simp

private lemma eigenvalue_eq_eberlein (hk : 0 < k)
    {v : Set.powersetCard (Fin n) k → ℝ} {μ : ℝ} (hv0 : v ≠ 0)
    (hv : johnsonMat n k *ᵥ v = μ • v) :
    ∃ m ≤ k, μ = (eberlein n k k m : ℝ) := by
  classical
  have hvU : v ∈ U n k k := by
    rw [U_top]
    trivial
  let m := Nat.find (p := fun j => v ∈ U n k j) ⟨k, hvU⟩
  have hm_mem : v ∈ U n k m := by
    dsimp [m]
    exact Nat.find_spec (p := fun j => v ∈ U n k j) ⟨k, hvU⟩
  have hm_min : ∀ q < m, v ∉ U n k q := by
    intro q hq
    dsimp [m] at hq
    exact Nat.find_min (p := fun j => v ∈ U n k j) ⟨k, hvU⟩ hq
  have hm_le : m ≤ k := by
    dsimp [m]
    exact Nat.find_min' (p := fun j => v ∈ U n k j) ⟨k, hvU⟩ hvU
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hm_mem0 : v ∈ U n k 0 := by simpa [hm0] using hm_mem
    exact ⟨0, by omega, eigenvalue_eq_eberlein_zero hk hv0 hv hm_mem0⟩
  · have hm1 : 1 ≤ m := hmpos
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    have hvU' : v ∈ U n k ((m - 1) + 1) := by simpa [hsub] using hm_mem
    have hjm := adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec
      (α := Fin n) (k := k) ⟨k, Nat.lt_succ_self k⟩ (j := m - 1) (v := v) hvU'
    simp only [Fintype.card_fin] at hjm
    change johnsonMat n k *ᵥ v - ((eberlein n k k ((m - 1) + 1) : ℤ) : ℝ) • v ∈
      U n k (m - 1) at hjm
    rw [hv, hsub] at hjm
    have hdiff : (μ - (eberlein n k k m : ℝ)) • v ∈ U n k (m - 1) := by
      simpa [sub_smul] using hjm
    have hmu : μ = (eberlein n k k m : ℝ) := by
      by_contra hne
      have hscal : μ - (eberlein n k k m : ℝ) ≠ 0 := sub_ne_zero.mpr hne
      have hvprev : v ∈ U n k (m - 1) := by
        have := Submodule.smul_mem _ (μ - (eberlein n k k m : ℝ))⁻¹ hdiff
        simpa [inv_smul_smul₀ hscal] using this
      exact hm_min (m - 1) (by omega) hvprev
    exact ⟨m, hm_le, hmu⟩

private lemma choose_pred_lt_choose_pred {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a - 1) :
    (a - 1).choose (b - 1) < a.choose b := by
  have h := Nat.choose_succ_succ (a - 1) (b - 1)
  rw [show (a - 1).succ = a by omega, show (b - 1).succ = b by omega] at h
  have hpos : 0 < (a - 1).choose b := Nat.choose_pos hba
  omega

private lemma choose_sub_lt_choose (N K r : ℕ) (hKN : K + 1 ≤ N) (hr : 1 ≤ r) (hrK : r ≤ K) :
    (N - r).choose (K - r) < N.choose K := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst r
      simpa using choose_pred_lt_choose_pred (a := N) (b := K) (by omega) (by omega)
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hstep : (N - (r + 1)).choose (K - (r + 1)) < (N - r).choose (K - r) := by
        have h := choose_pred_lt_choose_pred (a := N - r) (b := K - r) (by omega) (by omega)
        rwa [Nat.sub_sub, Nat.sub_sub] at h
      exact hstep.trans (ih hr1 (by omega))

private lemma theta_lt_eberlein (hn : 2 * k < n) {m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k) :
    -(((n - k - 1).choose (k - 1)) : ℝ) < (eberlein n k k m : ℝ) := by
  have hcpos : (0 : ℝ) < ((n - k - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k - 1 ≤ n - k - 1 by omega)
  have hlt := choose_sub_lt_choose (N := n - k - 1) (K := k - 1) (r := m - 1)
    (by omega) (by omega) (by omega)
  have hN : n - k - 1 - (m - 1) = n - k - m := by omega
  have hK : k - 1 - (m - 1) = k - m := by omega
  rw [hN, hK] at hlt
  have hltR : (((n - k - m).choose (k - m) : ℕ) : ℝ) <
      ((n - k - 1).choose (k - 1) : ℝ) := by exact_mod_cast hlt
  rw [eberlein_self hmk]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hpow : (-1 : ℤ) ^ (r + r) = 1 := by
      rw [show r + r = 2 * r by ring, pow_mul]
      norm_num
    rw [hpow]
    norm_num
    linarith
  · have hpow : (-1 : ℤ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hpow]
    norm_num
    linarith

private lemma theta_le_eberlein (hn : 2 * k < n) {m : ℕ} (hmk : m ≤ k) :
    -(((n - k - 1).choose (k - 1)) : ℝ) ≤ (eberlein n k k m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have he : (eberlein n k k 0 : ℝ) = ((n - k).choose k : ℝ) := by
      rw [eberlein_zero_right]
      norm_num
    rw [he]
    have hcpos : (0 : ℝ) < ((n - k - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show k - 1 ≤ n - k - 1 by omega)
    linarith
  · by_cases hm1 : m = 1
    · subst m
      rw [eberlein_self (by omega)]
      norm_num
    · exact le_of_lt (theta_lt_eberlein hn (by omega) hmk)

private def theta (n k : ℕ) : ℝ := -(((n - k - 1).choose (k - 1) : ℝ))

private def ekrC (n k : ℕ) : ℝ := ((n - k - 1).choose (k - 1) : ℝ)

private def ekrD (n k : ℕ) : ℝ := ((n - k).choose k : ℝ)

private def ekrAlpha (n k : ℕ) : ℝ := ekrC n k / (ekrC n k + ekrD n k)

private lemma mem_U_one_of_mem_U_zero (hn : 2 * k < n) (hk : 0 < k)
    {w : Set.powersetCard (Fin n) k → ℝ} (hw : w ∈ U n k 0)
    (heig : johnsonMat n k *ᵥ w = theta n k • w) : w ∈ U n k 1 := by
  rw [U_zero_eq] at hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hA : johnsonMat n k *ᵥ (a • (1 : Set.powersetCard (Fin n) k → ℝ)) =
      (((n - k).choose k : ℕ) : ℝ) • (a • (1 : Set.powersetCard (Fin n) k → ℝ)) := by
    rw [Matrix.mulVec_smul, johnsonMat_mulVec_one hk, smul_smul, smul_smul, mul_comm]
  have heq : (((n - k).choose k : ℕ) : ℝ) • (a • (1 : Set.powersetCard (Fin n) k → ℝ)) =
      theta n k • (a • (1 : Set.powersetCard (Fin n) k → ℝ)) := by
    rw [← hA, heig]
  have hzero : ((((n - k).choose k : ℕ) : ℝ) - theta n k) •
      (a • (1 : Set.powersetCard (Fin n) k → ℝ)) = 0 := by
    rw [sub_smul, heq, sub_self]
  have hdpos : (0 : ℝ) < ((n - k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ n - k by omega)
  have hcpos : (0 : ℝ) < ((n - k - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k - 1 ≤ n - k - 1 by omega)
  have hne : (((n - k).choose k : ℕ) : ℝ) - theta n k ≠ 0 := by
    simp only [theta]
    linarith
  have hw0 : a • (1 : Set.powersetCard (Fin n) k → ℝ) = 0 := by
    rcases smul_eq_zero.mp hzero with h | h
    · exact absurd h hne
    · exact h
  rw [hw0]
  exact Submodule.zero_mem _

private lemma mem_U_one_of_eigenvector (hn : 2 * k < n) (hk : 0 < k)
    {v : Set.powersetCard (Fin n) k → ℝ}
    (hv : johnsonMat n k *ᵥ v = theta n k • v) : v ∈ U n k 1 := by
  have claim : ∀ m ≤ k, ∀ w : Set.powersetCard (Fin n) k → ℝ, w ∈ U n k m →
      johnsonMat n k *ᵥ w = theta n k • w → w ∈ U n k 1 := by
    intro m
    induction m with
    | zero =>
      intro _ w hw heig
      exact mem_U_one_of_mem_U_zero hn hk hw heig
    | succ m ih =>
      intro hmle w hw heig
      by_cases hm0 : m = 0
      · subst m
        exact hw
      · by_cases hgt : k < m + 1
        · rw [U_bot_of_lt hgt, Submodule.mem_bot] at hw
          rw [hw]
          exact Submodule.zero_mem _
        · have hm1le : m + 1 ≤ k := by omega
          have hmle' : m ≤ k := by omega
          have hjm := adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec
            (α := Fin n) (k := k) ⟨k, Nat.lt_succ_self k⟩ (j := m) (v := w) hw
          simp only [Fintype.card_fin] at hjm
          change johnsonMat n k *ᵥ w - ((eberlein n k k (m + 1) : ℤ) : ℝ) • w ∈
            U n k m at hjm
          rw [heig] at hjm
          have hdiff : (theta n k - (eberlein n k k (m + 1) : ℝ)) • w ∈ U n k m := by
            simpa [sub_smul] using hjm
          have hlt := theta_lt_eberlein hn (by omega : 2 ≤ m + 1) hm1le
          have hne : theta n k - (eberlein n k k (m + 1) : ℝ) ≠ 0 :=
            sub_ne_zero.mpr (ne_of_lt hlt)
          have hwprev : w ∈ U n k m := by
            have := Submodule.smul_mem _ (theta n k - (eberlein n k k (m + 1) : ℝ))⁻¹ hdiff
            simpa [inv_smul_smul₀ hne] using this
          exact ih hmle' w hwprev heig
  exact claim k le_rfl v (by rw [U_top]; trivial) hv

private lemma mulVec_sub_theta_mem_U_zero (_hn : 2 * k < n) (hk2 : 2 ≤ k)
    {v : Set.powersetCard (Fin n) k → ℝ} (hv : v ∈ U n k 1) :
    johnsonMat n k *ᵥ v - theta n k • v ∈ U n k 0 := by
  have hjm := adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec
    (α := Fin n) (k := k) ⟨k, Nat.lt_succ_self k⟩ (j := 0) (v := v) (by simpa using hv)
  simp only [Fintype.card_fin, Nat.zero_add] at hjm
  have hθ : (eberlein n k k 1 : ℝ) = theta n k := by
    have h := eberlein_self (n := n) (k := k) (j := 1) (by omega : 1 ≤ k)
    have hcast : ((eberlein n k k 1 : ℤ) : ℝ) =
        ((-1 : ℤ) ^ 1 * ((n - k - 1).choose (k - 1) : ℤ) : ℝ) := by
      exact_mod_cast h
    simpa [theta] using hcast
  change johnsonMat n k *ᵥ v - (eberlein n k k 1 : ℝ) • v ∈ U n k 0 at hjm
  rwa [hθ] at hjm

private lemma finrank_U_one_eq (hn : 2 * k < n) (hk2 : 2 ≤ k) :
    Module.finrank ℝ (U n k 1) = n := by
  have h := Finset.finrank_span_range_containsVec (α := Fin n) (j := 1) (k := k)
    (by omega) (by simp; omega)
  simpa [U, Nat.choose_one_right] using h

private lemma finrank_U_zero_le_one (hn : 2 * k < n) (hk2 : 2 ≤ k) :
    Module.finrank ℝ (U n k 0) ≤ 1 := by
  have hU0 := U_zero_eq (n := n) (k := k)
  have h1ne : (1 : Set.powersetCard (Fin n) k → ℝ) ≠ 0 := by
    intro h
    obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (n := k) (by simp; omega)
    have := congrFun h ⟨B, hB⟩
    simp at this
  rw [hU0, finrank_span_singleton h1ne]

private lemma exists_theta_eigenvector (hn : 2 * k < n) (hk2 : 2 ≤ k) :
    ∃ v : Set.powersetCard (Fin n) k → ℝ, v ≠ 0 ∧ johnsonMat n k *ᵥ v = theta n k • v := by
  have hmap := fun v : U n k 1 => mulVec_sub_theta_mem_U_zero hn hk2 v.property
  let L : U n k 1 →ₗ[ℝ] U n k 0 :=
    { toFun := fun v => ⟨johnsonMat n k *ᵥ (v : Set.powersetCard (Fin n) k → ℝ) -
          theta n k • (v : Set.powersetCard (Fin n) k → ℝ), hmap v⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        simp only [Submodule.coe_add, Matrix.mulVec_add, smul_add]
        abel
      map_smul' := by
        intro a v
        apply Subtype.ext
        simp only [Submodule.coe_smul, Matrix.mulVec_smul, smul_sub, smul_smul,
          RingHom.id_apply]
        rw [mul_comm (theta n k) a] }
  have hfin1 := finrank_U_one_eq hn hk2
  have hfin0 := finrank_U_zero_le_one hn hk2
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective (f := L) hinj
    omega
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro h
    exact hnotinj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨v, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨(v : Set.powersetCard (Fin n) k → ℝ), ?_, ?_⟩
  · intro h
    exact hvne (Subtype.ext h)
  · have hval : johnsonMat n k *ᵥ (v : Set.powersetCard (Fin n) k → ℝ) -
        theta n k • (v : Set.powersetCard (Fin n) k → ℝ) = 0 := congrArg Subtype.val hvker
    exact sub_eq_zero.mp hval

private lemma adjEigenvalues_ge_theta (hn : 2 * k < n) (hk2 : 2 ≤ k)
    (i : Fin (Fintype.card (KneserVertex n k))) :
    theta n k ≤ (kneserGraph (Fin n) k).adjEigenvalues i := by
  let G := kneserGraph (Fin n) k
  obtain ⟨v, hv1, hv⟩ := G.exists_dotProduct_self_eq_one_and_mulVec_eq_adjEigenvalues_smul i
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hv1
    simp at hv1
  let e := powersetCardEquiv n k
  let w : Set.powersetCard (Fin n) k → ℝ := fun C => v (e C)
  have hw0 : w ≠ 0 := by
    intro h
    apply hv0
    funext B
    have hB := congrFun h (e.symm B)
    simpa [w] using hB
  have hw : johnsonMat n k *ᵥ w = G.adjEigenvalues i • w := by
    funext A
    have hpull := mulVec_kneser_eq_johnson (n := n) (k := k) (by omega : 0 < k) v A
    rw [← hpull, hv]
    rfl
  obtain ⟨m, hmk, hμ⟩ := eigenvalue_eq_eberlein (n := n) (k := k) (by omega) hw0 hw
  rw [hμ]
  exact theta_le_eberlein hn hmk

private lemma kneser_smallestEigenvalue (hn : 2 * k < n) (hk2 : 2 ≤ k)
    [Nonempty (KneserVertex n k)] :
    (kneserGraph (Fin n) k).smallestEigenvalue = theta n k := by
  let G := kneserGraph (Fin n) k
  obtain ⟨w, hw0, hw⟩ := exists_theta_eigenvector (n := n) (k := k) hn hk2
  let e := powersetCardEquiv n k
  let v : KneserVertex n k → ℝ := fun B => w (e.symm B)
  have hv0 : v ≠ 0 := by
    intro h
    apply hw0
    funext A
    exact congrFun h (e A)
  have hv : G.adjMatrix ℝ *ᵥ v = theta n k • v := by
    funext B
    have hpull := mulVec_kneser_eq_johnson (n := n) (k := k) (by omega : 0 < k) v (e.symm B)
    rw [Equiv.apply_symm_apply] at hpull
    change (SimpleGraph.adjMatrix ℝ (kneserGraph (Fin n) k) *ᵥ v) B = (theta n k • v) B
    rw [hpull]
    have hcomp : (fun C : Set.powersetCard (Fin n) k => v (e C)) = w := by
      funext C
      simp [v]
    rw [hcomp]
    have hwB := congrFun hw (e.symm B)
    rw [hwB]
    simp [v]
  have hmem_spec : theta n k ∈ spectrum ℝ (G.adjMatrix ℝ) := by
    have heig : Module.End.HasEigenvalue (G.adjMatrix ℝ).mulVecLin (theta n k) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector
      refine ⟨?_, hv0⟩
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
      exact hv
    rw [← Matrix.spectrum_mulVecLin]
    exact heig.mem_spectrum
  obtain ⟨i, hi⟩ :=
    (G.isHermitian_adjMatrix ℝ).spectrum_real_eq_range_eigenvalues ▸ hmem_spec
  let efin := (Fintype.equivOfCardEq
    (Fintype.card_fin (Fintype.card (KneserVertex n k)))).symm i
  have hi0 : G.adjEigenvalues efin = theta n k := by
    rw [SimpleGraph.adjEigenvalues_def]
    rw [(G.isHermitian_adjMatrix ℝ).eigenvalues₀_equivOfCardEq_symm i]
    exact hi
  refine le_antisymm ?_ ?_
  · rw [← hi0]
    exact G.smallestEigenvalue_le_adjEigenvalues efin
  · rw [SimpleGraph.smallestEigenvalue_def]
    exact adjEigenvalues_ge_theta (n := n) (k := k) hn hk2 _

private lemma extremal_indicator_eigenvector (hn : 2 * k < n) (hkpos : 0 < k)
    {𝒜 : Finset (Finset (Fin n))} (hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    [Nonempty (KneserVertex n k)]
    (hS_indep : (kneserGraph (Fin n) k).IsIndepSet
      (kneserFamily 𝒜 hk : Set (KneserVertex n k)))
    (heq : ((kneserFamily 𝒜 hk).card : ℝ) *
        (ekrD n k - (kneserGraph (Fin n) k).smallestEigenvalue) =
      (Fintype.card (KneserVertex n k) : ℝ) *
        -(kneserGraph (Fin n) k).smallestEigenvalue)
    (htheta : (kneserGraph (Fin n) k).smallestEigenvalue = theta n k) :
    ∃ wK : KneserVertex n k → ℝ,
      wK = (fun B => if B ∈ kneserFamily 𝒜 hk then (1 : ℝ) else 0) -
        ekrAlpha n k • (1 : KneserVertex n k → ℝ) ∧
      (kneserGraph (Fin n) k).adjMatrix ℝ *ᵥ wK = (-ekrC n k) • wK := by
  let G := kneserGraph (Fin n) k
  let S := kneserFamily 𝒜 hk
  have hd : G.IsRegularOfDegree ((n - k).choose k) := by
    simpa using isRegularOfDegree_kneserGraph (α := Fin n) (k := k) hkpos
  have hcpos : 0 < ekrC n k := by
    dsimp [ekrC]
    exact_mod_cast Nat.choose_pos (show k - 1 ≤ n - k - 1 by omega)
  have hdpos : 0 < ekrD n k := by
    dsimp [ekrD]
    exact_mod_cast Nat.choose_pos (show k ≤ n - k by omega)
  have hcd : ekrC n k + ekrD n k ≠ 0 := ne_of_gt (add_pos hcpos hdpos)
  let χ : KneserVertex n k → ℝ := fun v => if v ∈ S then 1 else 0
  have houtside : ∀ v : KneserVertex n k, v ∉ S →
      (#(G.neighborFinset v ∩ S) : ℝ) = ekrC n k := by
    intro v hv
    have hbound := SimpleGraph.card_neighbor_inter_eq_of_eq hd hS_indep heq hv
    rw [htheta] at hbound
    simpa [S, ekrC, theta] using hbound
  have hinside : ∀ v ∈ S, (#(G.neighborFinset v ∩ S) : ℝ) = 0 := by
    intro v hv
    have hdisj : Disjoint (G.neighborFinset v) S := by
      rw [Finset.disjoint_left]
      intro w hw hvS
      have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
      exact hS_indep hv hvS (G.ne_of_adj hadj) hadj
    rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
    rw [hdisj]
    simp
  have hχeq : G.adjMatrix ℝ *ᵥ χ = ekrC n k • (1 - χ) := by
    funext v
    have h := mulVec_adjMatrix_indicator_eq G S (ekrC n k) houtside hinside v
    simpa [χ, Pi.smul_apply, smul_eq_mul] using h
  have hA1 : G.adjMatrix ℝ *ᵥ (1 : KneserVertex n k → ℝ) =
      ekrD n k • (1 : KneserVertex n k → ℝ) := by
    simpa [ekrD] using SimpleGraph.IsRegularOfDegree.adjMatrix_mulVec_one
      (G := G) (R := ℝ) hd
  refine ⟨χ - ekrAlpha n k • (1 : KneserVertex n k → ℝ), rfl, ?_⟩
  have h := mulVec_sub_smul_one_eigen_of_indicator (G.adjMatrix ℝ) χ
    (ekrC n k) (ekrD n k) hcd hχeq hA1
  simpa [G, ekrAlpha] using h

private lemma point_weights_of_extremal (hn : 2 * k < n) (hkpos : 0 < k)
    {𝒜 : Finset (Finset (Fin n))} (hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    {wK : KneserVertex n k → ℝ}
    (hwK_eq : wK = (fun B => if B ∈ kneserFamily 𝒜 hk then (1 : ℝ) else 0) -
      ekrAlpha n k • (1 : KneserVertex n k → ℝ))
    (hwK : (kneserGraph (Fin n) k).adjMatrix ℝ *ᵥ wK = (-ekrC n k) • wK) :
    ∃ x' : Fin n → ℝ, ∀ B : KneserVertex n k,
      (if B ∈ kneserFamily 𝒜 hk then (1 : ℝ) else 0) =
        ∑ p ∈ (B : Finset (Fin n)), x' p := by
  let G := kneserGraph (Fin n) k
  let S := kneserFamily 𝒜 hk
  let e := powersetCardEquiv n k
  let wV : Set.powersetCard (Fin n) k → ℝ := fun A => wK (e A)
  have hwV : johnsonMat n k *ᵥ wV = theta n k • wV := by
    funext A
    have hpull := mulVec_kneser_eq_johnson (n := n) (k := k) hkpos wK A
    have hL : (G.adjMatrix ℝ *ᵥ wK) (e A) = (-ekrC n k) * wK (e A) := by
      rw [hwK]
      rfl
    have hθc : theta n k = -ekrC n k := by simp [theta, ekrC]
    calc
      (johnsonMat n k *ᵥ wV) A = (G.adjMatrix ℝ *ᵥ wK) (e A) := hpull.symm
      _ = (-ekrC n k) * wK (e A) := hL
      _ = (theta n k • wV) A := by
        rw [hθc]
        rfl
  have hwV_U : wV ∈ U n k 1 := mem_U_one_of_eigenvector hn hkpos hwV
  obtain ⟨x, hx⟩ := exists_weights_of_mem_span_containsVec_one (α := Fin n) (k := k)
    (v := wV) hwV_U
  have hxW : ∀ B : KneserVertex n k, wV (e.symm B) = ∑ p ∈ (B : Finset (Fin n)), x p := by
    intro B
    have h := hx (e.symm B)
    have hval : ((e.symm B : Set.powersetCard (Fin n) k) : Finset (Fin n)) =
        (B : Finset (Fin n)) :=
      val_powersetCardEquiv_symm (n := n) (k := k) B
    simpa [hval] using h
  let x' : Fin n → ℝ := fun p => x p + ekrAlpha n k / (k : ℝ)
  refine ⟨x', fun B => ?_⟩
  have hkR : (k : ℝ) ≠ 0 := by positivity
  have hsum' : ∑ p ∈ (B : Finset (Fin n)), x' p =
      (∑ p ∈ (B : Finset (Fin n)), x p) + ekrAlpha n k := by
    simp only [x', Finset.sum_add_distrib]
    rw [Finset.sum_const, show (B : Finset (Fin n)).card = k from B.property,
      nsmul_eq_mul]
    have : (k : ℝ) * (ekrAlpha n k / (k : ℝ)) = ekrAlpha n k := by field_simp [hkR]
    rw [this]
  have hwB : wV (e.symm B) = wK B := by simp [wV]
  have h1 : wK B = ∑ p ∈ (B : Finset (Fin n)), x p := by
    rw [← hwB]
    exact hxW B
  have h2 : (if B ∈ S then (1 : ℝ) else 0) = wK B + ekrAlpha n k := by
    have := congrFun hwK_eq B
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
    linarith
  rw [hsum', h2, h1]

/-- **Erdős–Ko–Rado uniqueness.** If `2k < n` and `𝒜` is an intersecting family of
`C(n - 1, k - 1)` subsets of `Fin n` of size `k`, then `𝒜` is the star of one point. -/
theorem eq_star_of_intersecting {n k : ℕ} (hn : 2 * k < n) {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Intersecting)
    (hk : (𝒜 : Set (Finset (Fin n))).Sized k)
    (hcard : #𝒜 = (n - 1).choose (k - 1)) :
    ∃ a : Fin n, 𝒜 = Finset.univ.filter fun A : Finset (Fin n) => A.card = k ∧ a ∈ A := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact eq_star_of_intersecting_zero h𝒜 hk hcard
  · by_cases hkone : k = 1
    · subst k
      exact eq_star_of_intersecting_one h𝒜 hk hcard
    · have hk2 : 2 ≤ k := by omega
      have hcardW : 0 < Fintype.card (KneserVertex n k) := by
        rw [← Fintype.card_congr (powersetCardEquiv n k), Set.powersetCard.fintypeCard]
        simpa using Nat.choose_pos (n := n) (k := k) (by omega)
      have : Nonempty (KneserVertex n k) := Fintype.card_pos_iff.mp hcardW
      have hS_indep : (kneserGraph (Fin n) k).IsIndepSet
          (kneserFamily 𝒜 hk : Set (KneserVertex n k)) :=
        isIndepSet_kneserFamily h𝒜 hk hkpos
      have htheta : (kneserGraph (Fin n) k).smallestEigenvalue = theta n k :=
        kneser_smallestEigenvalue hn hk2
      have heq : ((kneserFamily 𝒜 hk).card : ℝ) *
            ((((n - k).choose k : ℕ) : ℝ) - (kneserGraph (Fin n) k).smallestEigenvalue) =
          (Fintype.card (KneserVertex n k) : ℝ) *
            -(kneserGraph (Fin n) k).smallestEigenvalue := by
        rw [htheta, card_kneserFamily hk, hcard,
          ← Fintype.card_congr (powersetCardEquiv n k), Set.powersetCard.fintypeCard]
        have h := hoffman_eq_real (n := n) (k := k) hkpos (by omega : k ≤ n - k)
        simpa [theta, Fintype.card_fin, sub_neg_eq_add, neg_neg] using h
      obtain ⟨wK, hwK_eq, hwK⟩ :=
        extremal_indicator_eigenvector hn hkpos hk hS_indep heq htheta
      obtain ⟨x', hx'⟩ := point_weights_of_extremal hn hkpos hk hwK_eq hwK
      refine eq_star_of_point_repr (x := x') hn hk2 hk hcard ?_
      intro B hB
      have hrepr := hx' ⟨B, hB⟩
      have hmem : (⟨B, hB⟩ : KneserVertex n k) ∈ kneserFamily 𝒜 hk ↔ B ∈ 𝒜 := by
        exact mem_kneserFamily (𝒜 := 𝒜) (hk := hk) (s := (⟨B, hB⟩ : KneserVertex n k))
      simpa [hmem] using hrepr.symm

end TauCeti
