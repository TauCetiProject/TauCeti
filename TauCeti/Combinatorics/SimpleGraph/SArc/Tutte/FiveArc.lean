/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SArc
import TauCeti.Combinatorics.SimpleGraph.SArc.Tutte.Regularity
import TauCeti.Combinatorics.SimpleGraph.SArc.Tutte.InvolutionFamily
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Index.Two
import Mathlib.Data.Fin.VecNotation
import TauCeti.Combinatorics.SimpleGraph.Degree
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Tutte's 5-arc theorem

A finite connected cubic `s`-arc-transitive simple graph has `s ≤ 5`.

## Main results

* `SimpleGraph.le_five_of_isSArcTransitive`: **Tutte's 5-arc theorem**.

## References

* W. T. Tutte, *A family of cubical graphs*, Proc. Cambridge Philos. Soc. 43 (1947), 459–474.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, Theorem 18.6,
  p. 143.
* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Theorem 4.3.3, p. 64.
* C. E. Praeger, *Finite symmetric graphs*, in L. W. Beineke, R. J. Wilson (eds.), *Topics in
  Algebraic Graph Theory*, Cambridge University Press, 2004, Theorem 2.3, p. 182.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Shunt automorphisms and segment stabilizers -/

private theorem relIndex_eq_of_card_eq_mul {Γ : Type*} [Group Γ] {H K : Subgroup Γ} [Finite K]
    {d : ℕ} (hHK : H ≤ K) (hcard : Nat.card K = d * Nat.card H) : H.relIndex K = d := by
  have : Finite H := Finite.Set.subset (K : Set Γ) hHK
  have hH' : Nat.card (H.subgroupOf K) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK)
  have hmul := Subgroup.card_mul_index (H.subgroupOf K)
  rw [hH', hcard] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
    (by rw [Subgroup.relIndex, hmul, mul_comm])

private theorem eq_of_adj_of_isRegularOfDegree_three [G.LocallyFinite]
    (h3 : G.IsRegularOfDegree 3) {v x y z w : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z) (hw : G.Adj v w) :
    w = x ∨ w = y ∨ w = z := by
  have hsub : ({x, y, z} : Set V) ⊆ G.neighborSet v := by
    intro u hu; rcases hu with rfl | rfl | rfl; exacts [hx, hy, hz]
  have hcard3 : ({x, y, z} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hyz]
  have hnb3 : (G.neighborSet v).ncard = 3 := by
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree, h3]
  have heq : ({x, y, z} : Set V) = G.neighborSet v :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard3, hnb3]) (Set.toFinite _)
  have hmem : w ∈ ({x, y, z} : Set V) := by rw [heq]; exact hw
  simpa using hmem

private theorem conj_cube_eq_self {Γ : Type*} [Group Γ] {r x : Γ} (hr : r ^ 3 = 1) :
    r * (r * (r * x * r⁻¹) * r⁻¹) * r⁻¹ = x := by
  calc r * (r * (r * x * r⁻¹) * r⁻¹) * r⁻¹ = r ^ 3 * x * (r ^ 3)⁻¹ := by
        rw [pow_succ, pow_succ, pow_one, mul_inv_rev, mul_inv_rev]; group
    _ = x := by rw [hr]; simp

private theorem comm_of_abs_le {Γ : Type*} [Group Γ] {a : ℤ → Γ} {h : Γ}
    (h_conj : ∀ k : ℤ, h * a k * h⁻¹ = a (k + 1)) {N : ℕ}
    (h0 : ∀ d : ℕ, 1 ≤ d → d ≤ N → a 0 * a d = a d * a 0) :
    ∀ i j : ℤ, |i - j| ≤ N → a i * a j = a j * a i := by
  intro i j hij
  rcases le_total i j with hle | hle
  · by_cases heq : i = j
    · subst heq; rfl
    · set d : ℕ := (j - i).toNat
      have hd_eq : (d : ℤ) = j - i := by omega
      have hd1 : 1 ≤ d := by omega
      have hdN : d ≤ N := by rw [abs_le] at hij; omega
      have hconj := congrArg (fun g => h ^ i * g * (h ^ i)⁻¹) (h0 d hd1 hdN)
      have h1 := zpow_conj_of_conj h_conj i 0
      have h2 := zpow_conj_of_conj h_conj i d
      simp only [zero_add, show (d : ℤ) + i = j by omega] at h1 h2
      set g := h ^ i
      calc a i * a j = (g * a 0 * g⁻¹) * (g * a d * g⁻¹) := by rw [h1, h2]
        _ = g * (a 0 * a d) * g⁻¹ := by group
        _ = g * (a d * a 0) * g⁻¹ := hconj
        _ = a j * a i := by rw [← h1, ← h2]; group
  · by_cases heq : j = i
    · subst heq; rfl
    · set d : ℕ := (i - j).toNat
      have hd_eq : (d : ℤ) = i - j := by omega
      have hd1 : 1 ≤ d := by omega
      have hdN : d ≤ N := by rw [abs_le] at hij; omega
      have hconj := congrArg (fun g => h ^ j * g * (h ^ j)⁻¹) (h0 d hd1 hdN)
      have h1 := zpow_conj_of_conj h_conj j 0
      have h2 := zpow_conj_of_conj h_conj j d
      simp only [zero_add, show (d : ℤ) + j = i by omega] at h1 h2
      set g := h ^ j
      calc a i * a j = (g * a d * g⁻¹) * (g * a 0 * g⁻¹) := by rw [h1, h2]
        _ = g * (a d * a 0) * g⁻¹ := by group
        _ = g * (a 0 * a d) * g⁻¹ := hconj.symm
        _ = a j * a i := by rw [← h1, ← h2]; group

private structure ShuntData (G : SimpleGraph V) (s : ℕ) where
  h : G ≃g G
  x : ℤ → V
  hx_shift : ∀ k : ℤ, h (x k) = x (k + 1)
  hx_arc : ∀ (k : ℤ) (d : ℕ), d ≤ s → G.IsSArc d (fun i : Fin (d + 1) => x (k + i))

namespace ShuntData

variable {s : ℕ} (D : ShuntData G s)

private def arc (k : ℤ) (d : ℕ) (hd : d ≤ s) : G.sArcs d :=
  ⟨fun i => D.x (k + i), mem_sArcs.2 (D.hx_arc k d hd)⟩

private def segStab (k : ℤ) (d : ℕ) : Subgroup (G ≃g G) where
  carrier := {φ | ∀ i : Fin (d + 1), φ (D.x (k + i)) = D.x (k + i)}
  mul_mem' {φ ψ} hφ hψ i := by rw [RelIso.mul_apply, hψ i, hφ i]
  one_mem' _ := rfl
  inv_mem' {φ} hφ i := (φ.eq_symm_apply.2 (hφ i)).symm

private theorem segStab_eq_sArcStabilizer (k : ℤ) (d : ℕ) (hd : d ≤ s) :
    D.segStab k d = G.sArcStabilizer (D.arc k d hd) :=
  Subgroup.ext fun _ => (mem_sArcStabilizer (G := G) (a := D.arc k d hd)).symm

private theorem mem_segStab_iff {k : ℤ} {d : ℕ} {φ : G ≃g G} :
    φ ∈ D.segStab k d ↔ ∀ j : ℤ, k ≤ j → j ≤ k + d → φ (D.x j) = D.x j := by
  constructor
  · intro hφ j hj1 hj2
    have hnat : (j - k).toNat < d + 1 := by omega
    have h := hφ ⟨(j - k).toNat, hnat⟩
    rwa [show k + ((j - k).toNat : ℤ) = j by omega] at h
  · intro hφ i
    exact hφ (k + i) (by omega) (by omega)

private theorem segStab_mono {k₁ k₂ : ℤ} {d₁ d₂ : ℕ}
    (hl : k₁ ≤ k₂) (hr : k₂ + d₂ ≤ k₁ + d₁) : D.segStab k₁ d₁ ≤ D.segStab k₂ d₂ := by
  intro φ hφ
  rw [D.mem_segStab_iff] at hφ ⊢
  intro j hj1 hj2
  exact hφ j (by omega) (by omega)

private theorem zpow_h_apply (n k : ℤ) : (D.h ^ n) (D.x k) = D.x (k + n) := by
  induction n using Int.induction_on generalizing k with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, RelIso.mul_apply, D.hx_shift, ih]; congr 1; ring
  | pred n ih =>
    have hinv : D.h⁻¹ (D.x k) = D.x (k - 1) := by
      have := D.hx_shift (k - 1)
      rw [show k - 1 + 1 = k by ring] at this
      exact (D.h.eq_symm_apply.2 this).symm
    rw [zpow_sub, zpow_one, RelIso.mul_apply, hinv, ih]; congr 1; ring

private theorem conj_mem_segStab {m k : ℤ} {d : ℕ} {φ : G ≃g G} :
    D.h ^ m * φ * (D.h ^ m)⁻¹ ∈ D.segStab (k + m) d ↔ φ ∈ D.segStab k d := by
  simp only [D.mem_segStab_iff]
  constructor
  · intro hφ j hj1 hj2
    have h := hφ (j + m) (by omega) (by omega)
    have h1 : (D.h ^ m * φ * (D.h ^ m)⁻¹) (D.x (j + m)) = (D.h ^ m) (φ (D.x j)) := by
      rw [← zpow_neg, RelIso.mul_apply, RelIso.mul_apply, D.zpow_h_apply,
        show j + m + -m = j by ring]
    rw [h1, ← D.zpow_h_apply m j] at h
    exact (D.h ^ m).injective h
  · intro hφ j hj1 hj2
    rw [← zpow_neg, RelIso.mul_apply, RelIso.mul_apply, D.zpow_h_apply,
      hφ (j + -m) (by omega) (by omega), D.zpow_h_apply, show j + -m + m = j by ring]

private theorem exists_shunt [G.LocallyFinite] (hG : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (hs : G.IsSArcTransitive s) : Nonempty (ShuntData G s) := by
  obtain ⟨v⟩ := hG.nonempty
  obtain ⟨α, hα, -⟩ := exists_sArc_from (fun u => by rw [h3 u]; omega) v s
  have hnt : (G.neighborSet (α (Fin.last s))).Nontrivial :=
    (neighborSet_nontrivial_iff_one_lt_degree _).2 (by rw [h3 _]; omega)
  obtain ⟨w, hw⟩ := hα.exists_isSArc_snoc hnt
  let β : Fin (s + 1) → V := fun i => Fin.snoc (α := fun _ => V) α w i.succ
  have hβ : G.IsSArc s β := hw.tail
  obtain ⟨h, hh⟩ := isSArcTransitive_iff.1 hs α β hα hβ
  have hx_eq : ∀ i : Fin (s + 1), (h ^ (i : ℤ)) (α 0) = α i := by
    intro ⟨n, hn⟩
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : h (α ⟨n, by omega⟩) = α ⟨n + 1, hn⟩ := by
        have h1 := congrFun hh ⟨n, by omega⟩
        have h2 : β ⟨n, by omega⟩ = α ⟨n + 1, hn⟩ :=
          Fin.snoc_castSucc (α := fun _ => V) w α ⟨n + 1, hn⟩
        exact h1.trans h2
      rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one]
      have hcomm : h ^ (n : ℤ) * h = h * h ^ (n : ℤ) := by
        rw [← zpow_add_one, ← zpow_one_add, add_comm]
      rw [hcomm, RelIso.mul_apply, ih (by omega), hstep]
  refine ⟨⟨h, fun k => (h ^ k) (α 0), fun k => ?_, fun k d hd => ?_⟩⟩
  · have hcomm : h * h ^ k = h ^ (k + 1) := by
      rw [← zpow_one_add, add_comm]
    exact congrArg (fun g => g (α 0)) hcomm
  · have h_s : G.IsSArc s (fun i : Fin (s + 1) => (h ^ (k + i)) (α 0)) := by
      have hcomp : (fun i : Fin (s + 1) => (h ^ (k + i)) (α 0)) = ⇑(h ^ k) ∘ α := by
        funext i
        rw [zpow_add, Function.comp_apply, ← hx_eq i]; rfl
      rw [hcomp]
      exact (Iso.isSArc_comp_iff (h ^ k)).2 hα
    rw [isSArc_iff]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · exact h_s.adj ⟨i.val, by omega⟩
    · exact h_s.ne (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩) (by simpa using hij)

private theorem card_segStab [Finite V] [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (hs1 : 1 ≤ s) (hs : G.IsSArcTransitive s)
    (hns : ¬ G.IsSArcTransitive (s + 1)) (k : ℤ) {d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ s) :
    Nat.card (D.segStab k d) = 2 ^ (s - d) := by
  have : Nonempty V := hG.nonempty
  have hdeg2 : ∀ v, 2 ≤ G.degree v := fun v => by rw [h3 v]; omega
  have hd_tr : G.IsSArcTransitive d := hs.of_le hdeg2 hds
  have hbot := sArcStabilizer_eq_bot hG h3 hs1 hs hns (D.arc k s le_rfl)
  have haut := card_aut_eq_card_sArcs_mul_card_sArcStabilizer hs (D.arc k s le_rfl)
  have hbot1 : Nat.card (⊥ : Subgroup (G ≃g G)) = 1 := Nat.card_unique
  rw [hbot, card_sArcs h3 hs1, hbot1, mul_one] at haut
  have hd_aut := card_aut_eq_card_sArcs_mul_card_sArcStabilizer hd_tr (D.arc k d hds)
  rw [← D.segStab_eq_sArcStabilizer k d hds, card_sArcs h3 hd1, haut] at hd_aut
  have hpos : 0 < Nat.card V * (3 * 2 ^ (d - 1)) := by
    have : 0 < Nat.card V := Nat.card_pos
    positivity
  have hpow : 3 * 2 ^ (s - 1) = (3 * 2 ^ (d - 1)) * 2 ^ (s - d) := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [hpow, ← mul_assoc] at hd_aut
  exact (Nat.eq_of_mul_eq_mul_left hpos hd_aut).symm

private theorem card_segStab_zero [Finite V] [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (hs1 : 1 ≤ s) (hs : G.IsSArcTransitive s)
    (hns : ¬ G.IsSArcTransitive (s + 1)) (k : ℤ) :
    Nat.card (D.segStab k 0) = 3 * 2 ^ (s - 1) := by
  have : Nonempty V := hG.nonempty
  have hdeg2 : ∀ v, 2 ≤ G.degree v := fun v => by rw [h3 v]; omega
  have h0_tr : G.IsSArcTransitive 0 := hs.of_le hdeg2 (Nat.zero_le s)
  have hbot := sArcStabilizer_eq_bot hG h3 hs1 hs hns (D.arc k s le_rfl)
  have haut := card_aut_eq_card_sArcs_mul_card_sArcStabilizer hs (D.arc k s le_rfl)
  have hbot1 : Nat.card (⊥ : Subgroup (G ≃g G)) = 1 := Nat.card_unique
  rw [hbot, card_sArcs h3 hs1, hbot1, mul_one] at haut
  have h0_aut := card_aut_eq_card_sArcs_mul_card_sArcStabilizer h0_tr (D.arc k 0 (Nat.zero_le s))
  rw [← D.segStab_eq_sArcStabilizer k 0 (Nat.zero_le s), card_sArcs_zero, haut] at h0_aut
  have hpos : 0 < Nat.card V := Nat.card_pos
  exact (Nat.eq_of_mul_eq_mul_left hpos h0_aut).symm

private theorem segStab_s_eq_bot [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (hs1 : 1 ≤ s) (hs : G.IsSArcTransitive s)
    (hns : ¬ G.IsSArcTransitive (s + 1)) (k : ℤ) : D.segStab k s = ⊥ := by
  rw [D.segStab_eq_sArcStabilizer k s le_rfl]
  exact sArcStabilizer_eq_bot hG h3 hs1 hs hns (D.arc k s le_rfl)

private theorem segStab_sup_eq_vertex [Finite V] [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (hs2 : 2 ≤ s) (hs : G.IsSArcTransitive s)
    (hns : ¬ G.IsSArcTransitive (s + 1)) (k : ℤ) :
    D.segStab (k - 1) 1 ⊔ D.segStab k 1 = D.segStab k 0 := by
  have : Finite (G ≃g G) := Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  have hle1 : D.segStab (k - 1) 1 ≤ D.segStab k 0 := D.segStab_mono (by omega) (by omega)
  have hle2 : D.segStab k 1 ≤ D.segStab k 0 := D.segStab_mono (by omega) (by omega)
  have hlt : D.segStab k 1 < D.segStab (k - 1) 1 ⊔ D.segStab k 1 := by
    refine lt_of_le_of_ne le_sup_right fun heq => ?_
    have hsub : D.segStab (k - 1) 1 ≤ D.segStab k 1 := le_sup_left.trans heq.symm.le
    have hsub2 : D.segStab (k - 1) 1 ≤ D.segStab (k - 1) 2 := by
      intro φ hφ
      have hφ' := D.mem_segStab_iff.1 (hsub hφ)
      rw [D.mem_segStab_iff] at hφ ⊢
      intro j hj1 hj2
      by_cases hj : j ≤ k
      · exact hφ j hj1 (by omega)
      · exact hφ' j (by omega) (by omega)
    have hc1 := D.card_segStab hG h3 (by omega) hs hns (k - 1) (d := 1) le_rfl (by omega)
    have hc2 := D.card_segStab hG h3 (by omega) hs hns (k - 1) (d := 2) (by omega) (by omega)
    have hdvd := Subgroup.card_dvd_of_le hsub2
    rw [hc1, hc2] at hdvd
    have hle : 2 ^ (s - 1) ≤ 2 ^ (s - 2) := Nat.le_of_dvd (by positivity) hdvd
    have : 2 ^ (s - 2) < 2 ^ (s - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hc0 := D.card_segStab_zero hG h3 (by omega) hs hns k
  have hc1 := D.card_segStab hG h3 (by omega) hs hns k (d := 1) le_rfl (by omega)
  exact Subgroup.eq_of_lt_of_relIndex_eq_prime Nat.prime_three hlt (sup_le hle1 hle2)
    (relIndex_eq_of_card_eq_mul hle2 (by rw [hc0, hc1]))

private theorem reach_zero_or_one [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (hs1 : 1 ≤ s) (hs : G.IsSArcTransitive s) (v : V) :
    ∃ g ∈ D.segStab 0 0 ⊔ D.segStab 1 0, g v = D.x 0 ∨ g v = D.x 1 := by
  have hdeg2 : ∀ u, 2 ≤ G.degree u := fun u => by rw [h3 u]; omega
  have h1 : G.IsSArcTransitive 1 := hs.of_le hdeg2 hs1
  obtain ⟨p⟩ := hG (D.x 0) v
  suffices ∀ {u w : V}, G.Walk u w →
      (∃ g ∈ D.segStab 0 0 ⊔ D.segStab 1 0, g u = D.x 0 ∨ g u = D.x 1) →
      (∃ g ∈ D.segStab 0 0 ⊔ D.segStab 1 0, g w = D.x 0 ∨ g w = D.x 1) from
    this p ⟨1, Subgroup.one_mem _, Or.inl rfl⟩
  intro u w q
  induction q with
  | nil => exact id
  | @cons u' v' _ hadj _ ih =>
    rintro ⟨g, hg, hgu | hgu⟩
    · apply ih
      have hadj' : G.Adj (D.x 0) (g v') := by rw [← hgu]; exact g.map_rel_iff.2 hadj
      have hadj01 : G.Adj (D.x 0) (D.x 1) := by simpa using (D.hx_arc 0 1 hs1).adj 0
      obtain ⟨k, hk⟩ := isSArcTransitive_iff.1 h1 ![D.x 0, g v'] ![D.x 0, D.x 1]
        ((isSArc_one_iff _).2 hadj') ((isSArc_one_iff _).2 hadj01)
      have hk0 : k ∈ D.segStab 0 0 := by
        rw [D.mem_segStab_iff]; intro j hj1 hj2
        have : j = 0 := by omega
        subst this; simpa using congrFun hk 0
      have hk1 : (k * g) v' = D.x 1 := by simpa using congrFun hk 1
      exact ⟨k * g, Subgroup.mul_mem _ (Subgroup.mem_sup_left hk0) hg, Or.inr hk1⟩
    · apply ih
      have hadj' : G.Adj (D.x 1) (g v') := by rw [← hgu]; exact g.map_rel_iff.2 hadj
      have hadj10 : G.Adj (D.x 1) (D.x 0) :=
        (by simpa using (D.hx_arc 0 1 hs1).adj 0 : G.Adj (D.x 0) (D.x 1)).symm
      obtain ⟨k, hk⟩ := isSArcTransitive_iff.1 h1 ![D.x 1, g v'] ![D.x 1, D.x 0]
        ((isSArc_one_iff _).2 hadj') ((isSArc_one_iff _).2 hadj10)
      have hk1 : k ∈ D.segStab 1 0 := by
        rw [D.mem_segStab_iff]; intro j hj1 hj2
        have : j = 1 := by omega
        subst this; simpa using congrFun hk 0
      have hk0 : (k * g) v' = D.x 0 := by simpa using congrFun hk 1
      exact ⟨k * g, Subgroup.mul_mem _ (Subgroup.mem_sup_right hk1) hg, Or.inl hk0⟩

private theorem eq_one_of_comm_vertex_stabs [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (hs1 : 1 ≤ s) (hs : G.IsSArcTransitive s)
    {z : G ≃g G} (hz : z ∈ D.segStab 0 1)
    (h0 : D.segStab 0 0 ≤ Subgroup.centralizer {z})
    (h1 : D.segStab 1 0 ≤ Subgroup.centralizer {z}) : z = 1 := by
  have hsup : D.segStab 0 0 ⊔ D.segStab 1 0 ≤ Subgroup.centralizer {z} := sup_le h0 h1
  ext v
  obtain ⟨g, hg, hgv | hgv⟩ := D.reach_zero_or_one hG h3 hs1 hs v
  · have hcomm : z * g = g * z := (Subgroup.mem_centralizer_singleton_iff.1 (hsup hg)).symm
    have hzv : g (z v) = g v := by
      calc g (z v) = (g * z) v := (RelIso.mul_apply g z v).symm
        _ = (z * g) v := by rw [← hcomm]
        _ = z (D.x 0) := by rw [RelIso.mul_apply, hgv]
        _ = D.x 0 := D.mem_segStab_iff.1 hz 0 le_rfl (by omega)
        _ = g v := hgv.symm
    exact g.injective hzv
  · have hcomm : z * g = g * z := (Subgroup.mem_centralizer_singleton_iff.1 (hsup hg)).symm
    have hzv : g (z v) = g v := by
      calc g (z v) = (g * z) v := (RelIso.mul_apply g z v).symm
        _ = (z * g) v := by rw [← hcomm]
        _ = z (D.x 1) := by rw [RelIso.mul_apply, hgv]
        _ = D.x 1 := D.mem_segStab_iff.1 hz 1 (by omega) (by omega)
        _ = g v := hgv.symm
    exact g.injective hzv

private theorem eq_one_of_comm_segStab_one [Finite V] [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (hs2 : 2 ≤ s) (hs : G.IsSArcTransitive s)
    (hns : ¬ G.IsSArcTransitive (s + 1)) {z : G ≃g G} (hz : z ∈ D.segStab 0 1)
    (hseg : ∀ k : ℤ, -1 ≤ k → k ≤ 1 → D.segStab k 1 ≤ Subgroup.centralizer {z}) : z = 1 := by
  have h0 : D.segStab 0 0 ≤ Subgroup.centralizer {z} := by
    rw [← D.segStab_sup_eq_vertex hG h3 hs2 hs hns 0]; simp only [zero_sub]
    exact sup_le (hseg (-1) le_rfl (by omega)) (hseg 0 (by omega) (by omega))
  have h1 : D.segStab 1 0 ≤ Subgroup.centralizer {z} := by
    rw [← D.segStab_sup_eq_vertex hG h3 hs2 hs hns 1]; simp only [sub_self]
    exact sup_le (hseg 0 (by omega) (by omega)) (hseg 1 (by omega) le_rfl)
  exact D.eq_one_of_comm_vertex_stabs hG h3 (by omega) hs hz h0 h1

private theorem segStab_two_normal_in_vertex [G.LocallyFinite] (h3 : G.IsRegularOfDegree 3)
    (hs2 : 2 ≤ s) (k : ℤ) {g φ : G ≃g G} (hg : g ∈ D.segStab k 0)
    (hφ : φ ∈ D.segStab (k - 1) 2) : g * φ * g⁻¹ ∈ D.segStab (k - 1) 2 := by
  have hfix_all : ∀ w, G.Adj (D.x k) w → φ w = w := by
    have hφk : φ (D.x k) = D.x k := D.mem_segStab_iff.1 hφ k (by omega) (by omega)
    have hφl : φ (D.x (k - 1)) = D.x (k - 1) := D.mem_segStab_iff.1 hφ (k - 1) le_rfl (by omega)
    have hφr : φ (D.x (k + 1)) = D.x (k + 1) := D.mem_segStab_iff.1 hφ (k + 1) (by omega) (by omega)
    have hadj_l : G.Adj (D.x k) (D.x (k - 1)) := by
      simpa using ((D.hx_arc (k - 1) 2 hs2).adj 0).symm
    have hadj_r : G.Adj (D.x k) (D.x (k + 1)) := by
      simpa [show k - 1 + 1 = k by ring, show k - 1 + 2 = k + 1 by ring] using
        (D.hx_arc (k - 1) 2 hs2).adj 1
    have hne_lr : D.x (k - 1) ≠ D.x (k + 1) := by
      simpa [show k - 1 + 2 = k + 1 by ring] using
        (D.hx_arc (k - 1) 2 hs2).ne (i := 0) (j := 2) rfl
    intro w hw
    by_cases h1 : w = D.x (k - 1)
    · rw [h1, hφl]
    by_cases h2 : w = D.x (k + 1)
    · rw [h2, hφr]
    have hφw_adj : G.Adj (D.x k) (φ w) := by rw [← hφk]; exact φ.map_rel_iff.2 hw
    rcases eq_of_adj_of_isRegularOfDegree_three h3 hne_lr (Ne.symm h1) (Ne.symm h2)
        hadj_l hadj_r hw hφw_adj with h | h | h
    · exact absurd (φ.injective (h.trans hφl.symm)) h1
    · exact absurd (φ.injective (h.trans hφr.symm)) h2
    · exact h
  have hgk : g (D.x k) = D.x k := D.mem_segStab_iff.1 hg k le_rfl (by omega)
  have hginv_k : g⁻¹ (D.x k) = D.x k := (g.eq_symm_apply.2 hgk).symm
  rw [D.mem_segStab_iff]
  intro j hj1 hj2
  have hcases : j = k - 1 ∨ j = k ∨ j = k + 1 := by omega
  rcases hcases with rfl | hjk | rfl
  · have hadj : G.Adj (D.x k) (D.x (k - 1)) := by
      simpa using ((D.hx_arc (k - 1) 2 hs2).adj 0).symm
    have hadj' : G.Adj (D.x k) (g⁻¹ (D.x (k - 1))) := by
      rw [← hginv_k]; exact g⁻¹.map_rel_iff.2 hadj
    rw [RelIso.mul_apply, RelIso.mul_apply, hfix_all _ hadj']
    exact g.apply_symm_apply _
  · rw [hjk, RelIso.mul_apply, RelIso.mul_apply, hginv_k,
      D.mem_segStab_iff.1 hφ k (by omega) (by omega), hgk]
  · have hadj : G.Adj (D.x k) (D.x (k + 1)) := by
      simpa [show k - 1 + 1 = k by ring, show k - 1 + 2 = k + 1 by ring] using
        (D.hx_arc (k - 1) 2 hs2).adj 1
    have hadj' : G.Adj (D.x k) (g⁻¹ (D.x (k + 1))) := by
      rw [← hginv_k]; exact g⁻¹.map_rel_iff.2 hadj
    rw [RelIso.mul_apply, RelIso.mul_apply, hfix_all _ hadj']
    exact g.apply_symm_apply _

/-! ### Involution generators and the `m = 4, s = 7` obstruction -/

private theorem segStab_eq_closure_of_involution_family [Finite V] [G.LocallyFinite]
    (hG : G.Connected) (h3 : G.IsRegularOfDegree 3) {s : ℕ} (hs6 : 6 ≤ s)
    (hs : G.IsSArcTransitive s) (hns : ¬ G.IsSArcTransitive (s + 1)) (D : ShuntData G s)
    (a : ℤ → (G ≃g G)) (ha_ne : ∀ k, a k ≠ 1) (ha_mem : ∀ k, a k ∈ D.segStab k (s - 1))
    (ha_moves : ∀ k, a k (D.x (k + s)) ≠ D.x (k + s)) :
    ∀ (k : ℤ) (d : ℕ), 1 ≤ d → d ≤ s - 1 →
      D.segStab k d = Subgroup.closure (a '' Set.Icc (k + d + 1 - s) k) := by
  have : Finite (G ≃g G) := Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  intro k d hd1 hds
  obtain ⟨r, hr⟩ : ∃ r, d = s - 1 - r := ⟨s - 1 - d, by omega⟩
  subst hr
  induction r with
  | zero =>
    simp only [Nat.sub_zero]
    have hle : Subgroup.closure (a '' Set.Icc (k + (s - 1 : ℕ) + 1 - s) k) ≤
        D.segStab k (s - 1) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      have hik : i = k := by have := hi.1; have := hi.2; omega
      rw [hik]; exact ha_mem k
    have hlt : (⊥ : Subgroup (G ≃g G)) <
        Subgroup.closure (a '' Set.Icc (k + (s - 1 : ℕ) + 1 - s) k) := by
      refine lt_of_le_of_ne bot_le fun h => ha_ne k ?_
      have hmem : a k ∈ Subgroup.closure (a '' Set.Icc (k + (s - 1 : ℕ) + 1 - s) k) :=
        Subgroup.subset_closure ⟨k, ⟨by omega, le_rfl⟩, rfl⟩
      rw [← h] at hmem; exact hmem
    have hc := D.card_segStab hG h3 (by omega) hs hns k (d := s - 1) (by omega) (by omega)
    rw [Nat.sub_sub_self (by omega)] at hc
    exact (Subgroup.eq_of_lt_of_relIndex_eq_prime Nat.prime_two hlt hle
      (relIndex_eq_of_card_eq_mul bot_le (by rw [hc, Nat.card_unique, mul_one, pow_one]))).symm
  | succ r ih =>
    have ih' := ih (by omega) (by omega)
    have hle_next : D.segStab k (s - 1 - r) ≤
        Subgroup.closure (a '' Set.Icc (k + (s - 1 - (r + 1) : ℕ) + 1 - s) k) := by
      rw [ih']
      exact Subgroup.closure_mono (Set.image_mono (Set.Icc_subset_Icc (by omega) le_rfl))
    have hle_all : Subgroup.closure (a '' Set.Icc (k + (s - 1 - (r + 1) : ℕ) + 1 - s) k) ≤
        D.segStab k (s - 1 - (r + 1)) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      exact D.segStab_mono (k₁ := i) (d₁ := s - 1) (by have := hi.2; omega)
        (by have := hi.1; omega) (ha_mem i)
    set idx : ℤ := k + (s - 1 - (r + 1) : ℕ) + 1 - s
    have hnot : a idx ∉ D.segStab k (s - 1 - r) := by
      intro hmem
      have hfix := D.mem_segStab_iff.1 hmem (idx + s) (by omega) (by omega)
      exact ha_moves idx hfix
    have hlt : D.segStab k (s - 1 - r) <
        Subgroup.closure (a '' Set.Icc idx k) := lt_of_le_of_ne hle_next fun h =>
      hnot (h ▸ Subgroup.subset_closure ⟨idx, ⟨le_rfl, by omega⟩, rfl⟩)
    have hc1 := D.card_segStab hG h3 (by omega) hs hns k (d := s - 1 - (r + 1)) (by omega)
      (by omega)
    have hc2 := D.card_segStab hG h3 (by omega) hs hns k (d := s - 1 - r) (by omega) (by omega)
    have h2 : Nat.card (D.segStab k (s - 1 - (r + 1))) =
        2 * Nat.card (D.segStab k (s - 1 - r)) := by
      rw [hc1, hc2, ← pow_succ']; congr 1; omega
    exact (Subgroup.eq_of_lt_of_relIndex_eq_prime Nat.prime_two hlt hle_all
      (relIndex_eq_of_card_eq_mul (D.segStab_mono le_rfl (by omega)) h2)).symm

private theorem comm_mem_of_involution_family [Finite V] [G.LocallyFinite]
    (hG : G.Connected) (h3 : G.IsRegularOfDegree 3) {s : ℕ} (hs6 : 6 ≤ s)
    (hs : G.IsSArcTransitive s) (hns : ¬ G.IsSArcTransitive (s + 1)) (D : ShuntData G s)
    (a : ℤ → (G ≃g G)) (hsq : ∀ k, a k * a k = 1) (ha_mem : ∀ k, a k ∈ D.segStab k (s - 1))
    (ha_gen : ∀ (k : ℤ) (d : ℕ), 1 ≤ d → d ≤ s - 1 →
      D.segStab k d = Subgroup.closure (a '' Set.Icc (k + d + 1 - s) k)) :
    ∀ (k : ℤ) (j : ℕ), 1 ≤ j → j + 2 ≤ s →
      a k * a (k + j) * a k * a (k + j) ∈
        Subgroup.closure (a '' Set.Icc (k + 1) (k + j - 1)) := by
  have : Finite (G ≃g G) := Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  intro k j hj1 hj2
  have hc_big := D.card_segStab hG h3 (by omega) hs hns (k + j) (d := s - 1 - j) (by omega)
    (by omega)
  have hc_l := D.card_segStab hG h3 (by omega) hs hns (k + j - 1) (d := s - j) (by omega)
    (by omega)
  have hc_r := D.card_segStab hG h3 (by omega) hs hns (k + j) (d := s - j) (by omega) (by omega)
  have h2l : Nat.card (D.segStab (k + j) (s - 1 - j)) =
      2 * Nat.card (D.segStab (k + j - 1) (s - j)) := by
    rw [hc_big, hc_l, ← pow_succ']; congr 1; omega
  have h2r : Nat.card (D.segStab (k + j) (s - 1 - j)) =
      2 * Nat.card (D.segStab (k + j) (s - j)) := by
    rw [hc_big, hc_r, ← pow_succ']; congr 1; omega
  have hak_l : a k ∈ D.segStab (k + j - 1) (s - j) :=
    D.segStab_mono (by omega) (by omega) (ha_mem k)
  have hakj_r : a (k + j) ∈ D.segStab (k + j) (s - j) :=
    D.segStab_mono le_rfl (by omega) (ha_mem (k + j))
  have hle_l : D.segStab (k + j - 1) (s - j) ≤ D.segStab (k + j) (s - 1 - j) :=
    D.segStab_mono (by omega) (by omega)
  have hle_r : D.segStab (k + j) (s - j) ≤ D.segStab (k + j) (s - 1 - j) :=
    D.segStab_mono le_rfl (by omega)
  have hconj_l : a (k + j) * a k * (a (k + j))⁻¹ ∈ D.segStab (k + j - 1) (s - j) :=
    Subgroup.conj_mem_of_relIndex_eq_two hle_l (relIndex_eq_of_card_eq_mul hle_l h2l)
      (hle_r hakj_r) hak_l
  have hconj_r : a k * a (k + j) * (a k)⁻¹ ∈ D.segStab (k + j) (s - j) :=
    Subgroup.conj_mem_of_relIndex_eq_two hle_r (relIndex_eq_of_card_eq_mul hle_r h2r)
      (hle_l hak_l) hakj_r
  have hinv_k : (a k)⁻¹ = a k := inv_eq_of_mul_eq_one_right (hsq k)
  have hinv_kj : (a (k + j))⁻¹ = a (k + j) := inv_eq_of_mul_eq_one_right (hsq (k + j))
  have hmem_l : a k * a (k + j) * a k * a (k + j) ∈ D.segStab (k + j - 1) (s - j) := by
    rw [hinv_kj] at hconj_l
    simpa [mul_assoc] using Subgroup.mul_mem _ hak_l hconj_l
  have hmem_r : a k * a (k + j) * a k * a (k + j) ∈ D.segStab (k + j) (s - j) := by
    rw [hinv_k] at hconj_r
    simpa [mul_assoc] using Subgroup.mul_mem _ hconj_r hakj_r
  have hmem_both : a k * a (k + j) * a k * a (k + j) ∈ D.segStab (k + j - 1) (s - j + 1) := by
    rw [D.mem_segStab_iff]; intro i hi1 hi2
    by_cases hi : i ≤ k + j - 1 + (s - j : ℕ)
    · exact D.mem_segStab_iff.1 hmem_l i hi1 hi
    · exact D.mem_segStab_iff.1 hmem_r i (by omega) (by omega)
  rcases eq_or_lt_of_le hj1 with rfl | hj2'
  · have hbot := D.segStab_s_eq_bot hG h3 (by omega) hs hns (k + 1 - 1)
    have heq : s - 1 + 1 = s := by omega
    simp only [Nat.cast_one] at hmem_both
    rw [heq, hbot] at hmem_both
    simp only [Nat.cast_one]
    rw [Subgroup.mem_bot.1 hmem_both]; exact Subgroup.one_mem _
  · rw [ha_gen (k + j - 1) (s - j + 1) (by omega) (by omega)] at hmem_both
    convert hmem_both using 3; ext i; simp only [Set.mem_Icc]; omega

-- Construct the shifted involution family `a k = h ^ k * a₀ * h ^ (-k)` from the unique
-- nontrivial element `a₀ ∈ segStab 0 (s - 1)`, then invoke the generation and commutator lemmas.
private theorem exists_involution_family [Finite V] [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) {s : ℕ} (hs6 : 6 ≤ s) (hs : G.IsSArcTransitive s)
    (hns : ¬ G.IsSArcTransitive (s + 1)) (D : ShuntData G s) :
    ∃ a : ℤ → (G ≃g G),
      (∀ k, D.h * a k * D.h⁻¹ = a (k + 1)) ∧
      (∀ k, a k ≠ 1 ∧ a k * a k = 1) ∧
      (∀ k, a k ∈ D.segStab k (s - 1)) ∧
      (∀ k, a k (D.x (k + s)) ≠ D.x (k + s) ∧ a k (D.x (k - 1)) ≠ D.x (k - 1)) ∧
      (∀ (k : ℤ) (d : ℕ), 1 ≤ d → d ≤ s - 1 →
        D.segStab k d = Subgroup.closure (a '' Set.Icc (k + d + 1 - s) k)) ∧
      (∀ (k : ℤ) (j : ℕ), 1 ≤ j → j + 2 ≤ s →
        a k * a (k + j) * a k * a (k + j) ∈
          Subgroup.closure (a '' Set.Icc (k + 1) (k + j - 1))) := by
  have : Finite (G ≃g G) := Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  have hc_top : Nat.card (D.segStab 0 (s - 1)) = 2 := by
    simpa [Nat.sub_sub_self (by omega : 1 ≤ s)] using
      D.card_segStab hG h3 (by omega) hs hns 0 (d := s - 1) (by omega) (by omega)
  have hnt : Nontrivial (D.segStab 0 (s - 1)) :=
    Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨⟨a0, ha0_mem⟩, ha0_ne⟩ := exists_ne (1 : D.segStab 0 (s - 1))
  have ha0_ne1 : a0 ≠ 1 := fun h => ha0_ne (Subtype.ext h)
  have ha0_sq : a0 * a0 = 1 := by
    have : Fintype (D.segStab 0 (s - 1)) := Fintype.ofFinite _
    have hpow : (⟨a0, ha0_mem⟩ : D.segStab 0 (s - 1)) ^ Fintype.card (D.segStab 0 (s - 1)) = 1 :=
      pow_card_eq_one
    rw [← Nat.card_eq_fintype_card, hc_top, sq] at hpow
    exact congrArg Subtype.val hpow
  let a : ℤ → (G ≃g G) := fun k => D.h ^ k * a0 * (D.h ^ k)⁻¹
  have ha_shift : ∀ k, D.h * a k * D.h⁻¹ = a (k + 1) := fun k => by
    simp only [a]
    have hcomm : D.h * D.h ^ k = D.h ^ (k + 1) := by
      rw [← zpow_one_add, add_comm]
    calc D.h * (D.h ^ k * a0 * (D.h ^ k)⁻¹) * D.h⁻¹
        = (D.h * D.h ^ k) * a0 * (D.h * D.h ^ k)⁻¹ := by rw [mul_inv_rev]; group
      _ = D.h ^ (k + 1) * a0 * (D.h ^ (k + 1))⁻¹ := by rw [hcomm]
  have ha_inv : ∀ k, a k ≠ 1 ∧ a k * a k = 1 := fun k => by
    refine ⟨fun h => ha0_ne1 ?_, ?_⟩
    · calc a0 = (D.h ^ k)⁻¹ * a k * D.h ^ k := by simp only [a]; group
        _ = 1 := by rw [h]; group
    · calc a k * a k = D.h ^ k * (a0 * a0) * (D.h ^ k)⁻¹ := by simp only [a]; group
        _ = 1 := by rw [ha0_sq, mul_one, mul_inv_cancel]
  have ha_mem : ∀ k, a k ∈ D.segStab k (s - 1) := fun k => by
    have := (D.conj_mem_segStab (m := k) (k := 0) (d := s - 1) (φ := a0)).2 ha0_mem
    simpa [a] using this
  have ha_moves : ∀ k, a k (D.x (k + s)) ≠ D.x (k + s) ∧ a k (D.x (k - 1)) ≠ D.x (k - 1) := by
    intro k
    have hbot := D.segStab_s_eq_bot hG h3 (by omega) hs hns
    constructor
    · intro hfix
      have hmem : a k ∈ D.segStab k s := by
        rw [D.mem_segStab_iff]; intro j hj1 hj2
        by_cases hj : j ≤ k + (s - 1 : ℕ)
        · exact D.mem_segStab_iff.1 (ha_mem k) j hj1 hj
        · have : j = k + s := by omega
          rwa [this]
      rw [hbot k] at hmem; exact (ha_inv k).1 hmem
    · intro hfix
      have hmem : a k ∈ D.segStab (k - 1) s := by
        rw [D.mem_segStab_iff]; intro j hj1 hj2
        by_cases hj : k ≤ j
        · exact D.mem_segStab_iff.1 (ha_mem k) j hj (by omega)
        · have : j = k - 1 := by omega
          rwa [this]
      rw [hbot (k - 1)] at hmem; exact (ha_inv k).1 hmem
  have ha_gen := D.segStab_eq_closure_of_involution_family hG h3 hs6 hs hns a
    (fun k => (ha_inv k).1) ha_mem (fun k => (ha_moves k).1)
  have ha_comm := D.comm_mem_of_involution_family hG h3 hs6 hs hns a
    (fun k => (ha_inv k).2) ha_mem ha_gen
  exact ⟨a, ha_shift, ha_inv, ha_mem, ha_moves, ha_gen, ha_comm⟩

-- In the `s = 7` case, `Z = segStab (-1) 4` is central and elementary abelian inside
-- `K₁ = segStab 0 2`, and `K₁` decomposes into four `Z`-cosets indexed by `a (-4)` and `a 0`.
private theorem seven_k1_coset_decomp (D : ShuntData G 7)
    (a : ℤ → (G ≃g G)) (hsq : ∀ k, a k * a k = 1)
    (ha_mem : ∀ k, a k ∈ D.segStab k 6)
    (hK1_eq : D.segStab 0 2 = Subgroup.closure (a '' Set.Icc (-4) 0))
    (hZ_eq : D.segStab (-1) 4 = Subgroup.closure (a '' Set.Icc (-3) (-1)))
    (hcomm_4 : a (-4) * a 0 * a (-4) * a 0 = a (-2))
    (hZ_comm : ∀ z ∈ D.segStab (-1) 4, ∀ g ∈ D.segStab 0 2, z * g = g * z)
    (hZ_sq : ∀ z ∈ D.segStab (-1) 4, z * z = 1) :
    ∀ g ∈ D.segStab 0 2, ∃ (α β : Bool) (z : G ≃g G), z ∈ D.segStab (-1) 4 ∧
      g = (if α then a (-4) else 1) * (if β then a 0 else 1) * z := by
  have hZ_le_K1 : D.segStab (-1) 4 ≤ D.segStab 0 2 := D.segStab_mono (by omega) (by omega)
  intro g hg; rw [hK1_eq] at hg
  have hza4 : ∀ w ∈ D.segStab (-1) 4, w * a (-4) = a (-4) * w := fun w hw =>
    hZ_comm w hw (a (-4)) (D.segStab_mono (by omega) (by omega) (ha_mem (-4)))
  have hza0 : ∀ w ∈ D.segStab (-1) 4, w * a 0 = a 0 * w := fun w hw =>
    hZ_comm w hw (a 0) (D.segStab_mono le_rfl (by omega) (ha_mem 0))
  have ha2_Z : a (-2) ∈ D.segStab (-1) 4 :=
    D.segStab_mono (by omega) (by omega) (ha_mem (-2))
  have hswap : a 0 * a (-4) = a (-4) * a 0 * a (-2) := by
    calc a 0 * a (-4) = (a (-4) * a (-4)) * (a 0 * a (-4)) * (a 0 * a 0) := by
          rw [hsq (-4), hsq 0, one_mul, mul_one]
      _ = a (-4) * (a (-4) * a 0 * a (-4) * a 0) * a 0 := by group
      _ = a (-4) * a (-2) * a 0 := by rw [hcomm_4]
      _ = a (-4) * a 0 * a (-2) := by
          rw [mul_assoc, hza0 (a (-2)) ha2_Z, ← mul_assoc]
  have hmul_a0 : ∀ (α β : Bool) (z : G ≃g G), z ∈ D.segStab (-1) 4 →
      ∃ (α' β' : Bool) (z' : G ≃g G), z' ∈ D.segStab (-1) 4 ∧
        ((if α then a (-4) else 1) * (if β then a 0 else 1) * z) * a 0 =
          (if α' then a (-4) else 1) * (if β' then a 0 else 1) * z' := by
    intro α β z hz
    refine ⟨α, !β, z, hz, ?_⟩
    cases β <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one]
    · rw [mul_assoc, hza0 z hz, ← mul_assoc]
    · rw [mul_assoc, hza0 z hz, ← mul_assoc, mul_assoc (if α then a (-4) else 1), hsq 0, mul_one]
  have hmul_a4 : ∀ (α β : Bool) (z : G ≃g G), z ∈ D.segStab (-1) 4 →
      ∃ (α' β' : Bool) (z' : G ≃g G), z' ∈ D.segStab (-1) 4 ∧
        ((if α then a (-4) else 1) * (if β then a 0 else 1) * z) * a (-4) =
          (if α' then a (-4) else 1) * (if β' then a 0 else 1) * z' := by
    intro α β z hz
    cases α <;> cases β <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
    · exact ⟨true, false, z, hz, by simp [hza4 z hz]⟩
    · exact ⟨true, true, a (-2) * z, Subgroup.mul_mem _ ha2_Z hz, by
        simp only [↓reduceIte]
        calc a 0 * z * a (-4) = a 0 * (z * a (-4)) := by group
          _ = (a 0 * a (-4)) * z := by rw [hza4 z hz]; group
          _ = a (-4) * a 0 * (a (-2) * z) := by rw [hswap]; group⟩
    · exact ⟨false, false, z, hz, by
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        calc a (-4) * z * a (-4) = a (-4) * (z * a (-4)) := by group
          _ = (a (-4) * a (-4)) * z := by rw [hza4 z hz]; group
          _ = z := by rw [hsq (-4), one_mul]⟩
    · exact ⟨false, true, a (-2) * z, Subgroup.mul_mem _ ha2_Z hz, by
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        calc a (-4) * a 0 * z * a (-4) = a (-4) * a 0 * (z * a (-4)) := by group
          _ = a (-4) * (a 0 * a (-4)) * z := by rw [hza4 z hz]; group
          _ = (a (-4) * a (-4)) * a 0 * (a (-2) * z) := by rw [hswap]; group
          _ = a 0 * (a (-2) * z) := by rw [hsq (-4), one_mul]⟩
  have hZ_mul : ∀ (α₁ β₁ α₂ β₂ : Bool) (z₁ z₂ : G ≃g G),
      z₁ ∈ D.segStab (-1) 4 → z₂ ∈ D.segStab (-1) 4 →
      ∃ (α β : Bool) (z : G ≃g G), z ∈ D.segStab (-1) 4 ∧
        ((if α₁ then a (-4) else 1) * (if β₁ then a 0 else 1) * z₁) *
        ((if α₂ then a (-4) else 1) * (if β₂ then a 0 else 1) * z₂) =
          (if α then a (-4) else 1) * (if β then a 0 else 1) * z := by
    intro α₁ β₁ α₂ β₂ z₁ z₂ hz₁ hz₂
    have h1 : ∃ (α' β' : Bool) (z' : G ≃g G), z' ∈ D.segStab (-1) 4 ∧
        ((if α₁ then a (-4) else 1) * (if β₁ then a 0 else 1) * z₁) *
          (if α₂ then a (-4) else 1) =
            (if α' then a (-4) else 1) * (if β' then a 0 else 1) * z' := by
      cases α₂
      · exact ⟨α₁, β₁, z₁, hz₁, by simp⟩
      · simpa using hmul_a4 α₁ β₁ z₁ hz₁
    obtain ⟨α', β', z', hz', h1⟩ := h1
    have h2 : ∃ (α'' β'' : Bool) (z'' : G ≃g G), z'' ∈ D.segStab (-1) 4 ∧
        ((if α' then a (-4) else 1) * (if β' then a 0 else 1) * z') *
          (if β₂ then a 0 else 1) =
            (if α'' then a (-4) else 1) * (if β'' then a 0 else 1) * z'' := by
      cases β₂
      · exact ⟨α', β', z', hz', by simp⟩
      · simpa using hmul_a0 α' β' z' hz'
    obtain ⟨α'', β'', z'', hz'', h2⟩ := h2
    refine ⟨α'', β'', z'' * z₂, Subgroup.mul_mem _ hz'' hz₂, ?_⟩
    rw [← mul_assoc _ _ z₂, ← mul_assoc _ (if α₂ then a (-4) else 1), h1, h2, mul_assoc]
  refine Subgroup.closure_induction
    (p := fun g _ => ∃ (α β : Bool) (z : G ≃g G), z ∈ D.segStab (-1) 4 ∧
      g = (if α then a (-4) else 1) * (if β then a 0 else 1) * z) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i, hi, rfl⟩
    have hi' : i = -4 ∨ i = 0 ∨ (-3 ≤ i ∧ i ≤ -1) := by have := hi.1; have := hi.2; omega
    rcases hi' with rfl | rfl | ⟨h1, h2⟩
    · exact ⟨true, false, 1, Subgroup.one_mem _, by simp⟩
    · exact ⟨false, true, 1, Subgroup.one_mem _, by simp⟩
    · exact ⟨false, false, a i,
        hZ_eq ▸ Subgroup.subset_closure ⟨i, ⟨h1, h2⟩, rfl⟩, by simp⟩
  · exact ⟨false, false, 1, Subgroup.one_mem _, by simp⟩
  · rintro _ _ _ _ ⟨α₁, β₁, z₁, hz₁, rfl⟩ ⟨α₂, β₂, z₂, hz₂, rfl⟩
    exact hZ_mul α₁ β₁ α₂ β₂ z₁ z₂ hz₁ hz₂
  · rintro _ _ ⟨α, β, z, hz, rfl⟩
    have hsq' : ∀ (α β : Bool) (z : G ≃g G), z ∈ D.segStab (-1) 4 →
        ∃ z', z' ∈ D.segStab (-1) 4 ∧
          ((if α then a (-4) else 1) * (if β then a 0 else 1) * z)⁻¹ =
            (if α then a (-4) else 1) * (if β then a 0 else 1) * z' := by
      intro α β z hz
      have ha2_Z : a (-2) ∈ D.segStab (-1) 4 :=
        D.segStab_mono (by omega) (by omega) (ha_mem (-2))
      cases α <;> cases β <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
      · exact ⟨z, hz, inv_eq_of_mul_eq_one_right (hZ_sq z hz)⟩
      · refine ⟨z, hz, inv_eq_of_mul_eq_one_right ?_⟩
        have hz0 := hZ_comm z hz (a 0) (D.segStab_mono le_rfl (by omega) (ha_mem 0))
        calc a 0 * z * (a 0 * z) = a 0 * (z * a 0) * z := by group
          _ = (a 0 * a 0) * (z * z) := by rw [hz0]; group
          _ = 1 := by rw [hsq 0, hZ_sq z hz, mul_one]
      · refine ⟨z, hz, inv_eq_of_mul_eq_one_right ?_⟩
        have hz4 := hZ_comm z hz (a (-4)) (D.segStab_mono (by omega) (by omega) (ha_mem (-4)))
        calc a (-4) * z * (a (-4) * z) = a (-4) * (z * a (-4)) * z := by group
          _ = (a (-4) * a (-4)) * (z * z) := by rw [hz4]; group
          _ = 1 := by rw [hsq (-4), hZ_sq z hz, mul_one]
      · refine ⟨a (-2) * z, Subgroup.mul_mem _ ha2_Z hz, inv_eq_of_mul_eq_one_right ?_⟩
        have hz4 := hZ_comm z hz (a (-4)) (D.segStab_mono (by omega) (by omega) (ha_mem (-4)))
        have hz0 := hZ_comm z hz (a 0) (D.segStab_mono le_rfl (by omega) (ha_mem 0))
        have h2z := hZ_comm (a (-2)) ha2_Z z (hZ_le_K1 hz)
        calc a (-4) * a 0 * z * (a (-4) * a 0 * (a (-2) * z))
            = a (-4) * a 0 * (z * a (-4)) * a 0 * (a (-2) * z) := by group
          _ = a (-4) * a 0 * a (-4) * (z * a 0) * (a (-2) * z) := by rw [hz4]; group
          _ = a (-4) * a 0 * a (-4) * a 0 * (z * a (-2)) * z := by rw [hz0]; group
          _ = (a (-4) * a 0 * a (-4) * a 0) * a (-2) * (z * z) := by rw [← h2z]; group
          _ = 1 := by rw [hcomm_4, hsq (-2), hZ_sq z hz, mul_one]
    obtain ⟨z', hz', hinv⟩ := hsq' α β z hz
    exact ⟨α, β, z', hz', hinv⟩

private theorem seven_k1_decomp (D : ShuntData G 7)
    (a : ℤ → (G ≃g G)) (hsq : ∀ k, a k * a k = 1)
    (ha_mem : ∀ k, a k ∈ D.segStab k 6)
    (ha_gen : ∀ (k : ℤ) (d : ℕ), 1 ≤ d → d ≤ 6 →
      D.segStab k d = Subgroup.closure (a '' Set.Icc (k + d + 1 - 7) k))
    (hcomm_lt : ∀ i j : ℤ, |i - j| < 4 → a i * a j = a j * a i)
    (hcomm_4 : a (-4) * a 0 * a (-4) * a 0 = a (-2)) :
    (∀ z ∈ D.segStab (-1) 4, ∀ g ∈ D.segStab 0 2, z * g = g * z) ∧
    (∀ z ∈ D.segStab (-1) 4, z * z = 1) ∧
    (∀ g ∈ D.segStab 0 2, ∃ (α β : Bool) (z : G ≃g G), z ∈ D.segStab (-1) 4 ∧
      g = (if α then a (-4) else 1) * (if β then a 0 else 1) * z) := by
  -- K₁ = segStab 0 2 = closure {a (-4)..a 0}, Z = segStab (-1) 4 = closure {a (-3)..a (-1)}
  have hK1_eq : D.segStab 0 2 = Subgroup.closure (a '' Set.Icc (-4) 0) := by
    simpa using ha_gen 0 2 (by omega) (by omega)
  have hZ_eq : D.segStab (-1) 4 = Subgroup.closure (a '' Set.Icc (-3) (-1)) := by
    simpa using ha_gen (-1) 4 (by omega) (by omega)
  have hZ_le_K1 : D.segStab (-1) 4 ≤ D.segStab 0 2 := D.segStab_mono (by omega) (by omega)
  have hZ_comm : ∀ z ∈ D.segStab (-1) 4, ∀ g ∈ D.segStab 0 2, z * g = g * z := by
    intro z hz g hg
    rw [hZ_eq] at hz; rw [hK1_eq] at hg
    have hg_cent : ∀ i ∈ Set.Icc (-3 : ℤ) (-1), g ∈ Subgroup.centralizer {a i} := fun i hi => by
      have hle : Subgroup.closure (a '' Set.Icc (-4) 0) ≤ Subgroup.centralizer {a i} :=
        (Subgroup.closure_le _).2 (by
          rintro _ ⟨j, hj, rfl⟩
          exact Subgroup.mem_centralizer_singleton_iff.2 (hcomm_lt i j (by
            rw [abs_lt]; have := hi.1; have := hi.2; have := hj.1; have := hj.2; omega)).symm)
      exact hle hg
    have hz_cent : Subgroup.closure (a '' Set.Icc (-3) (-1)) ≤ Subgroup.centralizer {g} :=
      (Subgroup.closure_le _).2 (by
        rintro _ ⟨i, hi, rfl⟩
        exact Subgroup.mem_centralizer_singleton_iff.2
          (Subgroup.mem_centralizer_singleton_iff.1 (hg_cent i hi)).symm)
    exact Subgroup.mem_centralizer_singleton_iff.1 (hz_cent hz)
  have hZ_sq : ∀ z ∈ D.segStab (-1) 4, z * z = 1 := by
    intro z hz
    rw [hZ_eq] at hz
    refine Subgroup.closure_induction (p := fun z _ => z * z = 1)
      (fun _ hx => by rcases hx with ⟨i, -, rfl⟩; exact hsq i) (by simp) ?_ ?_ hz
    · intro u v hu hv hsu hsv
      have huv : u * v = v * u := hZ_comm u (hZ_eq ▸ hu) v (hZ_le_K1 (hZ_eq ▸ hv))
      calc u * v * (u * v) = u * (v * u) * v := by group
        _ = (u * u) * (v * v) := by rw [← huv]; group
        _ = 1 := by rw [hsu, hsv, mul_one]
    · intro u _ hsu; rw [inv_eq_of_mul_eq_one_right hsu, hsu]
  -- Every g ∈ K₁ has the form (a (-4))^α * (a 0)^β * z for α, β ∈ Bool, z ∈ Z
  exact ⟨hZ_comm, hZ_sq, D.seven_k1_coset_decomp a hsq ha_mem hK1_eq hZ_eq hcomm_4 hZ_comm hZ_sq⟩

private theorem seven_exists_order3_rot [Finite V] [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (hs : G.IsSArcTransitive 7)
    (hns : ¬ G.IsSArcTransitive 8) (D : ShuntData G 7) :
    ∃ r ∈ D.segStab 1 0, r ^ 3 = 1 ∧ r (D.x 0) = D.x 2 := by
  have : Finite (G ≃g G) := Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  -- Pick r₁ ∈ segStab 1 0 of order 3
  have hc1 : Nat.card (D.segStab 1 0) = 3 * 2 ^ 6 := by
    simpa using D.card_segStab_zero hG h3 (by omega) hs hns 1
  have h3dvd : 3 ∣ Nat.card (D.segStab 1 0) := ⟨2 ^ 6, hc1⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨⟨r₁, hr₁_mem⟩, hr₁_ord⟩ := exists_prime_orderOf_dvd_card' 3 h3dvd
  have hr₁_pow3 : r₁ ^ 3 = 1 := by
    have := pow_orderOf_eq_one (⟨r₁, hr₁_mem⟩ : D.segStab 1 0)
    rw [hr₁_ord] at this
    exact congrArg Subtype.val this
  have hr₁_not_01 : r₁ ∉ D.segStab 0 1 := by
    intro hmem
    have hc01 : Nat.card (D.segStab 0 1) = 2 ^ 6 := by
      simpa using D.card_segStab hG h3 (by omega) hs hns 0 (d := 1) le_rfl (by omega)
    have : Fintype (D.segStab 0 1) := Fintype.ofFinite _
    have hpow : (⟨r₁, hmem⟩ : D.segStab 0 1) ^ (2 ^ 6) = 1 := by
      rw [← hc01, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have h1 : r₁ ^ (2 ^ 6) = 1 := by simpa using congrArg Subtype.val hpow
    have hpow1 : (⟨r₁, hr₁_mem⟩ : D.segStab 1 0) ^ (2 ^ 6) = 1 := Subtype.ext (by simpa using h1)
    have hord_dvd : orderOf (⟨r₁, hr₁_mem⟩ : D.segStab 1 0) ∣ 2 ^ 6 :=
      orderOf_dvd_of_pow_eq_one hpow1
    rw [hr₁_ord] at hord_dvd
    omega
  -- Choose r ∈ {r₁, r₁⁻¹} with r (D.x 0) = D.x 2
  have hex_r : ∃ r ∈ D.segStab 1 0, r ^ 3 = 1 ∧ r (D.x 0) = D.x 2 := by
    have hr₁_1 : r₁ (D.x 1) = D.x 1 := D.mem_segStab_iff.1 hr₁_mem 1 le_rfl (by omega)
    have hr₁_ne0 : r₁ (D.x 0) ≠ D.x 0 := by
      intro hfix; apply hr₁_not_01
      rw [D.mem_segStab_iff]; intro j hj1 hj2
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl; exacts [hfix, hr₁_1]
    by_cases h02 : r₁ (D.x 0) = D.x 2
    · exact ⟨r₁, hr₁_mem, hr₁_pow3, h02⟩
    · refine ⟨r₁⁻¹, Subgroup.inv_mem _ hr₁_mem, by rw [inv_pow, hr₁_pow3, inv_one], ?_⟩
      have hadj0 : G.Adj (D.x 1) (D.x 0) := by simpa using ((D.hx_arc 0 2 (by omega)).adj 0).symm
      have hadj2 : G.Adj (D.x 1) (D.x 2) := by simpa using (D.hx_arc 0 2 (by omega)).adj 1
      have hne02 : D.x 0 ≠ D.x 2 := by
        simpa using (D.hx_arc 0 2 (by omega)).ne (i := 0) (j := 2) rfl
      have hadj_r0 : G.Adj (D.x 1) (r₁ (D.x 0)) := by rw [← hr₁_1]; exact r₁.map_rel_iff.2 hadj0
      have hadj_r2 : G.Adj (D.x 1) (r₁ (D.x 2)) := by rw [← hr₁_1]; exact r₁.map_rel_iff.2 hadj2
      rcases eq_of_adj_of_isRegularOfDegree_three h3 hne02 (Ne.symm hr₁_ne0) (Ne.symm h02)
          hadj0 hadj2 hadj_r0 hadj_r2 with h | h | h
      · exact (r₁.eq_symm_apply.2 h).symm
      · exfalso
        have hfix2 : r₁ (D.x 2) = D.x 2 := h
        have hadj_rr0 : G.Adj (D.x 1) (r₁ (r₁ (D.x 0))) := by
          rw [← hr₁_1]; exact r₁.map_rel_iff.2 hadj_r0
        rcases eq_of_adj_of_isRegularOfDegree_three h3 hne02 (Ne.symm hr₁_ne0) (Ne.symm h02)
            hadj0 hadj2 hadj_r0 hadj_rr0 with h' | h' | h'
        · have : r₁ (D.x 0) = D.x 0 := by
            calc r₁ (D.x 0) = (r₁ ^ 3) (r₁ (D.x 0)) := by rw [hr₁_pow3]; rfl
              _ = r₁ (r₁ (r₁ (r₁ (D.x 0)))) := by rw [pow_succ, pow_succ, pow_one]; rfl
              _ = D.x 0 := by rw [h', h']
          exact hr₁_ne0 this
        · exact h02 (r₁.injective (h'.trans hfix2.symm))
        · exact hr₁_ne0 (r₁.injective h')
      · exact absurd (r₁.injective h) hne02.symm
  exact hex_r

private theorem seven_not_comm_a4_a0 {Γ : Type*} [Group Γ] {a : ℤ → Γ}
    (hsq : ∀ k, a k * a k = 1) (ha_ne : ∀ k, a k ≠ 1)
    (hcomm_4 : a (-4) * a 0 * a (-4) * a 0 = a (-2)) : a (-4) * a 0 ≠ a 0 * a (-4) := by
  intro hcomm
  apply ha_ne (-2)
  calc a (-2) = (a (-4) * a 0) * (a (-4) * a 0) := by rw [← hcomm_4, mul_assoc]
    _ = (a (-4) * a 0) * (a 0 * a (-4)) := congrArg ((a (-4) * a 0) * ·) hcomm
    _ = a (-4) * (a 0 * a 0) * a (-4) := by group
    _ = 1 := by rw [hsq 0, mul_one, hsq (-4)]

private theorem seven_a4_a0_z_sq (D : ShuntData G 7) (a : ℤ → (G ≃g G))
    (ha_mem : ∀ k, a k ∈ D.segStab k 6)
    (hcomm_4 : a (-4) * a 0 * a (-4) * a 0 = a (-2))
    (hZ_comm : ∀ z ∈ D.segStab (-1) 4, ∀ g ∈ D.segStab 0 2, z * g = g * z)
    (hZ_sq : ∀ z ∈ D.segStab (-1) 4, z * z = 1)
    {z : G ≃g G} (hz : z ∈ D.segStab (-1) 4) :
    (a (-4) * a 0 * z) * (a (-4) * a 0 * z) = a (-2) := by
  have hz4 := hZ_comm z hz (a (-4)) (D.segStab_mono (by omega) (by omega) (ha_mem (-4)))
  have hz0 := hZ_comm z hz (a 0) (D.segStab_mono le_rfl (by omega) (ha_mem 0))
  calc a (-4) * a 0 * z * (a (-4) * a 0 * z)
      = a (-4) * a 0 * (z * a (-4)) * a 0 * z := by group
    _ = a (-4) * a 0 * a (-4) * (z * a 0) * z := by rw [hz4]; group
    _ = (a (-4) * a 0 * a (-4) * a 0) * (z * z) := by rw [hz0]; group
    _ = a (-2) := by rw [hcomm_4, hZ_sq z hz, mul_one]

private theorem seven_conj_Z_mem [G.LocallyFinite] (h3 : G.IsRegularOfDegree 3) (D : ShuntData G 7)
    (a : ℤ → (G ≃g G)) (hsq : ∀ k, a k * a k = 1) (ha_ne : ∀ k, a k ≠ 1)
    (ha_mem : ∀ k, a k ∈ D.segStab k 6)
    (hcomm_4 : a (-4) * a 0 * a (-4) * a 0 = a (-2))
    (hZ_comm : ∀ z ∈ D.segStab (-1) 4, ∀ g ∈ D.segStab 0 2, z * g = g * z)
    (hK1_decomp : ∀ g ∈ D.segStab 0 2, ∃ (α β : Bool) (z : G ≃g G), z ∈ D.segStab (-1) 4 ∧
      g = (if α then a (-4) else 1) * (if β then a 0 else 1) * z)
    {r : G ≃g G} (hr_mem : r ∈ D.segStab 1 0) :
    (∀ g ∈ D.segStab 0 2, r * g * r⁻¹ ∈ D.segStab 0 2) ∧
    (∀ z ∈ D.segStab (-1) 4, r * z * r⁻¹ ∈ D.segStab (-1) 4) := by
  have hZ_le_K1 : D.segStab (-1) 4 ≤ D.segStab 0 2 := D.segStab_mono (by omega) (by omega)
  -- Conjugation by r preserves K₁ = segStab 0 2, and r * a 0 * r⁻¹ ∈ a 0 * Z
  have hconj_K1 : ∀ g ∈ D.segStab 0 2, r * g * r⁻¹ ∈ D.segStab 0 2 := fun g hg => by
    simpa using D.segStab_two_normal_in_vertex h3 (by omega) 1 hr_mem (by simpa using hg)
  have hconj_Z : ∀ z ∈ D.segStab (-1) 4, r * z * r⁻¹ ∈ D.segStab (-1) 4 := by
    intro z hz
    have hmemK : r * z * r⁻¹ ∈ D.segStab 0 2 := hconj_K1 z (hZ_le_K1 hz)
    obtain ⟨α, β, w, hw, heq⟩ := hK1_decomp (r * z * r⁻¹) hmemK
    have hcomm_all : ∀ g ∈ D.segStab 0 2, (r * z * r⁻¹) * g = g * (r * z * r⁻¹) := by
      intro g hg
      have hg' : r⁻¹ * g * r ∈ D.segStab 0 2 := by
        have := D.segStab_two_normal_in_vertex h3 (by omega) 1 (Subgroup.inv_mem _ hr_mem)
          (by simpa using hg)
        simpa using this
      have hc := hZ_comm z hz (r⁻¹ * g * r) hg'
      calc (r * z * r⁻¹) * g = r * (z * (r⁻¹ * g * r)) * r⁻¹ := by group
        _ = r * ((r⁻¹ * g * r) * z) * r⁻¹ := by rw [hc]
        _ = g * (r * z * r⁻¹) := by group
    have hα : α = false := by
      by_contra hαt
      have hα1 : α = true := by cases α with | false => exact absurd rfl hαt | true => rfl
      subst hα1
      have hc0 := hcomm_all (a 0) (D.segStab_mono le_rfl (by omega) (ha_mem 0))
      rw [heq] at hc0
      have hw0 := hZ_comm w hw (a 0) (D.segStab_mono le_rfl (by omega) (ha_mem 0))
      have hbad : a (-4) * a 0 = a 0 * a (-4) := by
        cases β <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hc0
        · have : a (-4) * a 0 * w = a 0 * a (-4) * w := by
            calc a (-4) * a 0 * w = a (-4) * (w * a 0) := by rw [hw0]; group
              _ = a 0 * (a (-4) * w) := by rw [← mul_assoc, hc0]
              _ = a 0 * a (-4) * w := by group
          exact mul_right_cancel this
        · have : a (-4) * a 0 * (a 0 * w) = a 0 * a (-4) * (a 0 * w) := by
            calc a (-4) * a 0 * (a 0 * w) = a (-4) * a 0 * (w * a 0) := by rw [hw0]
              _ = a 0 * (a (-4) * a 0 * w) := by rw [← mul_assoc, hc0]
              _ = a 0 * a (-4) * (a 0 * w) := by group
          exact mul_right_cancel this
      exact seven_not_comm_a4_a0 hsq ha_ne hcomm_4 hbad
    have hβ : β = false := by
      by_contra hβt
      have hβ1 : β = true := by cases β with | false => exact absurd rfl hβt | true => rfl
      subst hα hβ1
      have hc4 := hcomm_all (a (-4)) (D.segStab_mono (by omega) (by omega) (ha_mem (-4)))
      rw [heq] at hc4
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hc4
      have hw4 := hZ_comm w hw (a (-4)) (D.segStab_mono (by omega) (by omega) (ha_mem (-4)))
      have hbad : a 0 * a (-4) = a (-4) * a 0 := by
        have : a 0 * a (-4) * w = a (-4) * a 0 * w := by
          calc a 0 * a (-4) * w = a 0 * (w * a (-4)) := by rw [hw4]; group
            _ = a (-4) * (a 0 * w) := by rw [← mul_assoc, hc4]
            _ = a (-4) * a 0 * w := by group
        exact mul_right_cancel this
      exact seven_not_comm_a4_a0 hsq ha_ne hcomm_4 hbad.symm
    subst hα hβ; simpa [heq] using hw
  exact ⟨hconj_K1, hconj_Z⟩

private theorem seven_conj_a0_mem (D : ShuntData G 7)
    (a : ℤ → (G ≃g G)) (hsq : ∀ k, a k * a k = 1) (ha_ne : ∀ k, a k ≠ 1)
    (ha_mem : ∀ k, a k ∈ D.segStab k 6)
    (ha_moves : ∀ k, a k (D.x (k + 7)) ≠ D.x (k + 7) ∧ a k (D.x (k - 1)) ≠ D.x (k - 1))
    (hcomm_4 : a (-4) * a 0 * a (-4) * a 0 = a (-2))
    (hZ_comm : ∀ z ∈ D.segStab (-1) 4, ∀ g ∈ D.segStab 0 2, z * g = g * z)
    (hZ_sq : ∀ z ∈ D.segStab (-1) 4, z * z = 1)
    (hK1_decomp : ∀ g ∈ D.segStab 0 2, ∃ (α β : Bool) (z : G ≃g G), z ∈ D.segStab (-1) 4 ∧
      g = (if α then a (-4) else 1) * (if β then a 0 else 1) * z)
    {r : G ≃g G} (hr_pow3 : r ^ 3 = 1)
    (hconj_K1 : ∀ g ∈ D.segStab 0 2, r * g * r⁻¹ ∈ D.segStab 0 2)
    (hconj_Z : ∀ z ∈ D.segStab (-1) 4, r * z * r⁻¹ ∈ D.segStab (-1) 4) :
    ∃ z ∈ D.segStab (-1) 4, r * a 0 * r⁻¹ = a 0 * z := by
  -- Now r * a 0 * r⁻¹ must lie in a 0 * Z (since r has order 3 and fixes Z and a (-4) * a 0 * Z)
  have hr_a0_mem : r * a 0 * r⁻¹ ∈ D.segStab 0 2 :=
    hconj_K1 (a 0) (D.segStab_mono le_rfl (by omega) (ha_mem 0))
  obtain ⟨α, β, z, hz, hra0⟩ := hK1_decomp (r * a 0 * r⁻¹) hr_a0_mem
  have hnot_both : ¬ (α = true ∧ β = true) := by
    rintro ⟨rfl, rfl⟩
    have hsq1 : (r * a 0 * r⁻¹) * (r * a 0 * r⁻¹) = 1 := by
      calc r * a 0 * r⁻¹ * (r * a 0 * r⁻¹) = r * (a 0 * a 0) * r⁻¹ := by group
        _ = 1 := by rw [hsq 0, mul_one, mul_inv_cancel]
    rw [hra0] at hsq1
    simp only [↓reduceIte] at hsq1
    exact ha_ne (-2)
      ((D.seven_a4_a0_z_sq a ha_mem hcomm_4 hZ_comm hZ_sq hz).symm.trans hsq1)
  have hnot_neither : ¬ (α = false ∧ β = false) := by
    rintro ⟨rfl, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hra0
    have ha0_Z : a 0 ∈ D.segStab (-1) 4 := by
      have h1 := hconj_Z z hz
      have h2 := hconj_Z (r * z * r⁻¹) h1
      have h3' : r * (r * z * r⁻¹) * r⁻¹ = a 0 := by
        rw [← hra0]; exact conj_cube_eq_self hr_pow3
      rwa [h3'] at h2
    exact (ha_moves 0).2 (D.mem_segStab_iff.1 ha0_Z (-1) le_rfl (by omega))
  have hnot_swap : ¬ (α = true ∧ β = false) := by
    rintro ⟨rfl, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hra0
    have hr_a4_mem : r * a (-4) * r⁻¹ ∈ D.segStab 0 2 :=
      hconj_K1 (a (-4)) (D.segStab_mono (by omega) (by omega) (ha_mem (-4)))
    obtain ⟨α', β', z', hz', hra4⟩ := hK1_decomp (r * a (-4) * r⁻¹) hr_a4_mem
    have h1' : ¬ (α' = true ∧ β' = true) := by
      rintro ⟨rfl, rfl⟩
      have hsq1 : (r * a (-4) * r⁻¹) * (r * a (-4) * r⁻¹) = 1 := by
        calc r * a (-4) * r⁻¹ * (r * a (-4) * r⁻¹) = r * (a (-4) * a (-4)) * r⁻¹ := by group
          _ = 1 := by rw [hsq (-4), mul_one, mul_inv_cancel]
      rw [hra4] at hsq1; simp only [↓reduceIte] at hsq1
      exact ha_ne (-2)
        ((D.seven_a4_a0_z_sq a ha_mem hcomm_4 hZ_comm hZ_sq hz').symm.trans hsq1)
    have h2' : ¬ (α' = false ∧ β' = false) := by
      rintro ⟨rfl, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hra4
      have h1 := hconj_Z z' hz'
      have h2 := hconj_Z (r * z' * r⁻¹) h1
      have h3' : r * (r * z' * r⁻¹) * r⁻¹ = a (-4) := by
        rw [← hra4]; exact conj_cube_eq_self hr_pow3
      rw [h3'] at h2
      exact (ha_moves (-4)).1 (D.mem_segStab_iff.1 h2 3 (by omega) (by omega))
    have h3' : ¬ (α' = true ∧ β' = false) := by
      rintro ⟨rfl, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hra4
      -- Then r conjugates both a 0 and a (-4) into a (-4) * Z, so r * (a 0 * a (-4)) * r⁻¹ ∈ Z!
      have hprod : r * (a 0 * a (-4)) * r⁻¹ ∈ D.segStab (-1) 4 := by
        have : r * (a 0 * a (-4)) * r⁻¹ = (a (-4) * z) * (a (-4) * z') := by
          rw [← hra0, ← hra4]; group
        rw [this]
        have hz4 := hZ_comm z hz (a (-4)) (D.segStab_mono (by omega) (by omega) (ha_mem (-4)))
        have : a (-4) * z * (a (-4) * z') = z * z' := by
          calc a (-4) * z * (a (-4) * z') = a (-4) * (z * a (-4)) * z' := by group
            _ = (a (-4) * a (-4)) * (z * z') := by rw [hz4]; group
            _ = z * z' := by rw [hsq (-4), one_mul]
        rw [this]; exact Subgroup.mul_mem _ hz hz'
      have h1 := hconj_Z _ hprod
      have h2 := hconj_Z _ h1
      have h3'' : r * (r * (r * (a 0 * a (-4)) * r⁻¹) * r⁻¹) * r⁻¹ = a 0 * a (-4) :=
        conj_cube_eq_self hr_pow3
      rw [h3''] at h2
      have hsq_z := hZ_sq (a 0 * a (-4)) h2
      have : (a 0 * a (-4)) * (a 0 * a (-4)) = a (-2) := by
        have hinv := congrArg (·⁻¹) hcomm_4
        have hia0 : (a 0)⁻¹ = a 0 := inv_eq_of_mul_eq_one_right (hsq 0)
        have hia4 : (a (-4))⁻¹ = a (-4) := inv_eq_of_mul_eq_one_right (hsq (-4))
        have hia2 : (a (-2))⁻¹ = a (-2) := inv_eq_of_mul_eq_one_right (hsq (-2))
        simp only [mul_inv_rev, hia0, hia4, hia2, mul_assoc] at hinv
        simpa [mul_assoc] using hinv
      exact ha_ne (-2) (this.symm.trans hsq_z)
    -- Therefore α' = false, β' = true: r swaps a 0 * Z and a (-4) * Z, contradicting r^3 = 1!
    have hα'β' : α' = false ∧ β' = true := by
      cases α' <;> cases β'
      · exact absurd ⟨rfl, rfl⟩ h2'
      · exact ⟨rfl, rfl⟩
      · exact absurd ⟨rfl, rfl⟩ h3'
      · exact absurd ⟨rfl, rfl⟩ h1'
    obtain ⟨rfl, rfl⟩ := hα'β'
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hra4
    have hcube : r * (r * (r * a 0 * r⁻¹) * r⁻¹) * r⁻¹ = a 0 := conj_cube_eq_self hr_pow3
    -- Compute r^3 * a 0 * r^(-3) = a (-4) * z'' for some z'' ∈ Z!
    have hr3_eq : ∃ w ∈ D.segStab (-1) 4, a 0 = a (-4) * w := by
      have hstep2 : r * (r * a 0 * r⁻¹) * r⁻¹ = a 0 * (z' * (r * z * r⁻¹)) := by
        rw [hra0]
        calc r * (a (-4) * z) * r⁻¹ = (r * a (-4) * r⁻¹) * (r * z * r⁻¹) := by group
          _ = a 0 * (z' * (r * z * r⁻¹)) := by rw [hra4, mul_assoc]
      have hstep3 : r * (r * (r * a 0 * r⁻¹) * r⁻¹) * r⁻¹ =
          a (-4) * (z * (r * (z' * (r * z * r⁻¹)) * r⁻¹)) := by
        rw [hstep2]
        calc r * (a 0 * (z' * (r * z * r⁻¹))) * r⁻¹ =
              (r * a 0 * r⁻¹) * (r * (z' * (r * z * r⁻¹)) * r⁻¹) := by group
          _ = a (-4) * (z * (r * (z' * (r * z * r⁻¹)) * r⁻¹)) := by rw [hra0, mul_assoc]
      rw [hcube] at hstep3
      exact ⟨_, Subgroup.mul_mem _ hz (hconj_Z _ (Subgroup.mul_mem _ hz' (hconj_Z _ hz))), hstep3⟩
    obtain ⟨w, hw, ha0_eq⟩ := hr3_eq
    have hfix_neg1 : a 0 (D.x (-1)) = D.x (-1) := by
      rw [ha0_eq, RelIso.mul_apply, D.mem_segStab_iff.1 hw (-1) le_rfl (by omega),
        D.mem_segStab_iff.1 (ha_mem (-4)) (-1) (by omega) (by omega)]
    exact (ha_moves 0).2 hfix_neg1
  -- So α = false, β = true: r * a 0 * r⁻¹ = a 0 * z
  have hαβ : α = false ∧ β = true := by
    cases α <;> cases β
    · exact absurd ⟨rfl, rfl⟩ hnot_neither
    · exact ⟨rfl, rfl⟩
    · exact absurd ⟨rfl, rfl⟩ hnot_swap
    · exact absurd ⟨rfl, rfl⟩ hnot_both
  obtain ⟨rfl, rfl⟩ := hαβ
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hra0
  exact ⟨z, hz, hra0⟩

private theorem seven_case_contradiction [Finite V] [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (hs : G.IsSArcTransitive 7)
    (hns : ¬ G.IsSArcTransitive 8) (D : ShuntData G 7)
    (a : ℤ → (G ≃g G)) (hsq : ∀ k, a k * a k = 1) (ha_ne : ∀ k, a k ≠ 1)
    (ha_mem : ∀ k, a k ∈ D.segStab k 6)
    (ha_moves : ∀ k, a k (D.x (k + 7)) ≠ D.x (k + 7) ∧ a k (D.x (k - 1)) ≠ D.x (k - 1))
    (ha_gen : ∀ (k : ℤ) (d : ℕ), 1 ≤ d → d ≤ 6 →
      D.segStab k d = Subgroup.closure (a '' Set.Icc (k + d + 1 - 7) k))
    (hcomm_lt : ∀ i j : ℤ, |i - j| < 4 → a i * a j = a j * a i)
    (hcomm_4 : a (-4) * a 0 * a (-4) * a 0 = a (-2)) : False := by
  obtain ⟨hZ_comm, hZ_sq, hK1_decomp⟩ :=
    D.seven_k1_decomp a hsq ha_mem ha_gen hcomm_lt hcomm_4
  obtain ⟨r, hr_mem, hr_pow3, hr02⟩ := D.seven_exists_order3_rot hG h3 hs hns
  obtain ⟨hconj_K1, hconj_Z⟩ :=
    D.seven_conj_Z_mem h3 a hsq ha_ne ha_mem hcomm_4 hZ_comm hK1_decomp hr_mem
  obtain ⟨z, hz, hra0⟩ :=
    D.seven_conj_a0_mem a hsq ha_ne ha_mem ha_moves hcomm_4 hZ_comm hZ_sq hK1_decomp
      hr_pow3 hconj_K1 hconj_Z
  -- Thus r * a 0 * r⁻¹ fixes D.x 3, so a 0 fixes r⁻¹ (D.x 3)
  have hfix3 : (r * a 0 * r⁻¹) (D.x 3) = D.x 3 := by
    rw [hra0, RelIso.mul_apply, D.mem_segStab_iff.1 hz 3 (by omega) (by omega),
      D.mem_segStab_iff.1 (ha_mem 0) 3 (by omega) (by omega)]
  have ha0_fix_u : a 0 (r⁻¹ (D.x 3)) = r⁻¹ (D.x 3) := by
    apply r.injective
    calc r (a 0 (r⁻¹ (D.x 3))) = (r * a 0 * r⁻¹) (D.x 3) := rfl
      _ = D.x 3 := hfix3
      _ = r (r⁻¹ (D.x 3)) := by simp
  -- Contradiction: u = r⁻¹ (D.x 3) is a neighbor of D.x 0 other than D.x 1, and a 0 fixes neither!
  have hr1 : r (D.x 1) = D.x 1 := D.mem_segStab_iff.1 hr_mem 1 le_rfl (by omega)
  have hrinv_2 : r⁻¹ (D.x 2) = D.x 0 := (r.eq_symm_apply.2 hr02).symm
  have hrinv_1 : r⁻¹ (D.x 1) = D.x 1 := (r.eq_symm_apply.2 hr1).symm
  have hadj23 : G.Adj (D.x 2) (D.x 3) := by
    simpa [show (1 : ℤ) + 1 = 2 by ring, show (1 : ℤ) + 2 = 3 by ring] using
      (D.hx_arc 1 2 (by omega)).adj 1
  have hne13 : D.x 1 ≠ D.x 3 := by
    simpa [show (1 : ℤ) + 2 = 3 by ring] using (D.hx_arc 1 2 (by omega)).ne (i := 0) (j := 2) rfl
  have hu_adj : G.Adj (D.x 0) (r⁻¹ (D.x 3)) := by
    rw [← hrinv_2]; exact r⁻¹.map_rel_iff.2 hadj23
  have hu_ne1 : r⁻¹ (D.x 3) ≠ D.x 1 := fun h => hne13 (r⁻¹.injective (hrinv_1.trans h.symm))
  have ha0_0 : a 0 (D.x 0) = D.x 0 := D.mem_segStab_iff.1 (ha_mem 0) 0 le_rfl (by omega)
  have ha0_1 : a 0 (D.x 1) = D.x 1 := D.mem_segStab_iff.1 (ha_mem 0) 1 (by omega) (by omega)
  have hadj01 : G.Adj (D.x 0) (D.x 1) := by simpa using (D.hx_arc 0 1 (by omega)).adj 0
  have hadj0m1 : G.Adj (D.x 0) (D.x (-1)) := by
    simpa [show (-1 : ℤ) + 1 = 0 by ring] using ((D.hx_arc (-1) 1 (by omega)).adj 0).symm
  have hne1m1 : D.x 1 ≠ D.x (-1) := by
    simpa [show (-1 : ℤ) + 2 = 1 by ring] using
      ((D.hx_arc (-1) 2 (by omega)).ne (i := 0) (j := 2) rfl).symm
  have hu_nem1 : r⁻¹ (D.x 3) ≠ D.x (-1) := fun h => (ha_moves 0).2 (h ▸ ha0_fix_u)
  have ha0_m1_adj : G.Adj (D.x 0) (a 0 (D.x (-1))) := by
    rw [← ha0_0]; exact (a 0).map_rel_iff.2 hadj0m1
  rcases eq_of_adj_of_isRegularOfDegree_three h3 hne1m1 (Ne.symm hu_ne1) (Ne.symm hu_nem1)
      hadj01 hadj0m1 hu_adj ha0_m1_adj with h | h | h
  · exact hne1m1 ((a 0).injective (ha0_1.trans h.symm))
  · exact (ha_moves 0).2 h
  · exact hu_nem1 ((a 0).injective (ha0_fix_u.trans h.symm))

end ShuntData

/-! ### Tutte's 5-arc theorem -/

public section

/-- **Tutte's 5-arc theorem** (Biggs, Theorem 18.6; Godsil–Royle, Theorem 4.3.3; Praeger,
Theorem 2.3). A finite connected cubic `s`-arc-transitive simple graph has `s ≤ 5`. -/
theorem le_five_of_isSArcTransitive [Finite V] [G.LocallyFinite] (hG : G.Connected)
    (h3 : G.IsRegularOfDegree 3) {s : ℕ} (hs : G.IsSArcTransitive s) : s ≤ 5 := by
  -- 1. Pass to a maximal `t ≥ s` for which `G` is `t`-arc-transitive, and assume `t ≥ 6`.
  have : Nonempty V := hG.nonempty
  obtain ⟨t, hst, ht, hnt⟩ := exists_maximal_isSArcTransitive (fun v => by rw [h3 v]) hs
  suffices t ≤ 5 by omega
  by_contra ht5
  have ht6 : 6 ≤ t := by omega
  -- 2. Construct a shunt `D` and its shifted involution family `a : ℤ → (G ≃g G)`.
  obtain ⟨D⟩ := ShuntData.exists_shunt hG h3 ht
  obtain ⟨a, ha_shift, ha_inv, ha_mem, ha_moves, ha_gen, ha_comm⟩ :=
    D.exists_involution_family hG h3 ht6 ht hnt
  -- 3. Find the minimal non-commuting gap `m` (with `2 ≤ m ≤ t - 3` and `2 * m ≤ t + 1`).
  have hex_nc : ∃ j : ℕ, 1 ≤ j ∧ j + 2 ≤ t ∧ a 0 * a j ≠ a j * a 0 := by
    by_contra hall
    push Not at hall
    have hcomm_all := comm_of_abs_le ha_shift (N := t - 2) fun d hd1 hdN =>
      hall d hd1 (by omega)
    have hseg : ∀ k : ℤ, -1 ≤ k → k ≤ 1 →
        D.segStab k 1 ≤ Subgroup.centralizer {a (-1)} := fun k hk1 hk2 => by
      rw [ha_gen k 1 le_rfl (by omega), Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      exact Subgroup.mem_centralizer_singleton_iff.2
        (hcomm_all (-1) i (by rw [abs_le]; have := hi.1; have := hi.2; omega)).symm
    exact (ha_inv (-1)).1 (D.eq_one_of_comm_segStab_one hG h3 (by omega) ht hnt
      (D.segStab_mono (by omega) (by omega) (ha_mem (-1))) hseg)
  classical
  let m := Nat.find hex_nc
  obtain ⟨hm1, hm_le2, hm_ne⟩ := Nat.find_spec hex_nc
  have hm_min : ∀ j : ℕ, 1 ≤ j → j < m → a 0 * a j = a j * a 0 := fun j hj1 hjm => by
    by_contra hne
    exact Nat.find_min hex_nc hjm ⟨hj1, by omega, hne⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have h1 := ha_comm 0 1 le_rfl (by omega)
    have hempty : Set.Icc (0 + 1 : ℤ) (0 + (1 : ℕ) - 1) = ∅ := by ext x; simp
    rw [hempty, Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at h1
    apply hm_ne
    rw [show (m : ℤ) = 1 by omega]
    have hmul := congrArg (fun g => g * a 1 * a 0) h1
    simp only [Nat.cast_one, zero_add, one_mul, mul_assoc] at hmul
    rw [← mul_assoc (a 1) (a 1), (ha_inv 1).2, one_mul, (ha_inv 0).2, mul_one] at hmul
    exact hmul
  have hcomm_lt : ∀ i j : ℤ, |i - j| < m → a i * a j = a j * a i := fun i j hij =>
    comm_of_abs_le ha_shift (N := m - 1) (fun d hd1 hdN => hm_min d hd1 (by omega)) i j (by omega)
  have h2m : 2 * m ≤ t + 1 := by
    by_contra hbig
    push Not at hbig
    set j : ℤ := 2 - m
    have hseg : ∀ k : ℤ, -1 ≤ k → k ≤ 1 →
        D.segStab k 1 ≤ Subgroup.centralizer {a j} := fun k hk1 hk2 => by
      rw [ha_gen k 1 le_rfl (by omega), Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      exact Subgroup.mem_centralizer_singleton_iff.2
        (hcomm_lt j i (by rw [abs_lt]; have := hi.1; have := hi.2; omega)).symm
    exact (ha_inv j).1 (D.eq_one_of_comm_segStab_one hG h3 (by omega) ht hnt
      (D.segStab_mono (by omega) (by omega) (ha_mem j)) hseg)
  -- 4. Apply the commutator reduction to force `m = 4, t = 7`, then eliminate `t = 7`.
  let F : TutteInvFamily (G ≃g G) t m :=
    { a := a, h := D.h, h_conj := ha_shift, sq := fun k => (ha_inv k).2,
      hm_ge := hm_ge2, hm_le := by omega, h2m := h2m, comm_lt := hcomm_lt,
      comm_m_ne := hm_ne, comm_mem := ha_comm }
  have hinj : ∀ i j : ℤ, 0 < |i - j| → |i - j| ≤ t → a i ≠ a j := by
    intro i j hpos hle heq
    rcases lt_or_gt_of_ne (abs_pos.1 hpos |> sub_ne_zero.1) with hlt | hlt
    · have hfix := D.mem_segStab_iff.1 (ha_mem i) (j - 1) (by omega) (by rw [abs_le] at hle; omega)
      rw [heq] at hfix; exact (ha_moves j).2 hfix
    · have hfix := D.mem_segStab_iff.1 (ha_mem j) (i - 1) (by omega) (by rw [abs_le] at hle; omega)
      rw [← heq] at hfix; exact (ha_moves i).2 hfix
  obtain ⟨hm4, rfl⟩ := F.eq_four_and_seven hinj
  have hc0 : a 0 * a 4 * a 0 * a 4 = a 2 := by
    have h1 := F.c_zero_eq.symm.trans F.comm_zero_m_eq.2
    simpa [F, hm4] using h1
  have hcomm_neg4 : a (-4) * a 0 * a (-4) * a 0 = a (-2) := by
    have := congrArg (fun g => D.h ^ (-4 : ℤ) * g * (D.h ^ (-4 : ℤ))⁻¹) hc0
    have h0 := F.zpow_h_conj (-4) 0
    have h4 := F.zpow_h_conj (-4) 4
    have h2 := F.zpow_h_conj (-4) 2
    simp only [F, zero_add, show (4 : ℤ) + -4 = 0 by ring,
      show (2 : ℤ) + -4 = -2 by ring] at h0 h4 h2
    calc a (-4) * a 0 * a (-4) * a 0
        = D.h ^ (-4 : ℤ) * (a 0 * a 4 * a 0 * a 4) * (D.h ^ (-4 : ℤ))⁻¹ := by
            rw [← h0, ← h4]; group
      _ = D.h ^ (-4 : ℤ) * a 2 * (D.h ^ (-4 : ℤ))⁻¹ := this
      _ = a (-2) := h2
  exact D.seven_case_contradiction hG h3 ht hnt a (fun k => (ha_inv k).2) (fun k => (ha_inv k).1)
    ha_mem ha_moves ha_gen (fun i j h => hcomm_lt i j (by omega)) hcomm_neg4

end

end SimpleGraph
