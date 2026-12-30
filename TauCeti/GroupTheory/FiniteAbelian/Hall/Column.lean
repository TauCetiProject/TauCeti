/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.Hall.Number
public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Quotient
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.LinearAlgebra.Submodule.Flag.InfCard

/-!
# Hall coefficients for elementary abelian subgroups

The Hall coefficient `G^λ_{μ(1^m)}(p)` counts the subgroups of type `(1^m)` and cotype `μ` in the
finite abelian `p`-group `A_λ` of type `λ`. It is positive exactly when `λ / μ` is a vertical strip
of `m` cells, and then

`G^λ_{μ(1^m)}(p) = p ^ (n(λ) - n(μ) - m (m - 1) / 2) ∏ⱼ [λ'ⱼ - λ'ⱼ₊₁, λ'ⱼ - μ'ⱼ]_{p⁻¹}`,

with the Gaussian binomial coefficients `[n, k]_q` (`TauCeti.gaussianBinomial`), the lengths `λ'ⱼ`
of the columns `j ≥ 0` of `λ`, and `n(λ) = ∑ᵢ i λᵢ`, the rows being numbered from `0`.

## Main results

* `TauCeti.hallCoeff_columnClass_pos_iff`: the Hall coefficient is positive exactly for vertical
  strips of `m` cells.
* `TauCeti.hallCoeff_columnClass_eq_prod`: its value as a product of powers of `p` and Gaussian
  binomial coefficients at `p`.
* `TauCeti.hallCoeff_columnClass_add`: `G^{(1^{s+r})}_{(1^s)(1^r)}(p) = [s + r, r]_p`.
* `TauCeti.hallCoeff_columnClass`: its value in terms of Gaussian binomial coefficients at `p⁻¹`.

## Proof

The quotient criterion and the construction of a surjection for each strip are proved in
`TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Quotient`. By the criterion, the cotype of a
subgroup `R` of the socle `T = A_λ[p]` is determined by the dimensions of the intersections of `R`
with the flag `T ∩ p ^ j A_λ`, whose members have dimension `λ'ⱼ`. The subspaces of `T` with given
dimensions of these intersections are counted by `TauCeti.natCard_submodule_finrank_inf_flag`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter II, §4.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Example 2.4, for the analogous
  count for nilpotent modules.
-/

public section

namespace TauCeti

open Finset Module YoungDiagram FinAbPGroupClass

variable {p : ℕ}

/-- **Support of Hall coefficients with elementary subgroup.** A subgroup of type `(1^m)`
and cotype `B` occurs in type `A` exactly when `A / B` is a vertical strip of size `m`. -/
theorem hallCoeff_columnClass_pos_iff (hp : p.Prime) (A B : FinAbPGroupClass) (m : ℕ) :
    0 < hallCoeff p A B (columnClass m) ↔
      (ofPartition A.2).IsVerticalStrip (ofPartition B.2) ∧ A.1 = B.1 + m := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro h
    have ho := fst_eq_add_of_hallCoeff_ne_zero hp.one_lt h.ne'
    rw [fst_columnClass] at ho
    rw [hallCoeff_def, hallNumber_def] at h
    obtain ⟨R, ⟨e⟩, ⟨eR⟩⟩ := (Nat.card_ne_zero.mp h.ne').1
    exact ⟨isVerticalStrip_of_quotient hp.one_lt e
      (card_eq_and_le_torsionBy_of_addEquiv_columnClass hp eR).2, ho⟩
  · rintro ⟨h, hm⟩
    rw [hallCoeff_def, hallNumber_def, Nat.card_pos_iff, and_iff_left (by infer_instance)]
    obtain ⟨f, hf, hk⟩ := exists_surjective_of_isVerticalStrip p h
    refine ⟨f.ker, ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hf⟩,
      (nonempty_addEquiv_toGroup_columnClass_iff hp m).mpr ⟨?_, ?_⟩⟩
    · have hc := AddSubgroup.card_ker_mul_card_of_surjective hf
      rw [card_toGroup, card_toGroup, congrArg (p ^ ·) hm, pow_add, mul_comm] at hc
      exact mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hc
    · exact fun x ↦ Subtype.ext (hk x x.property)

section Count

/-- **Subgroups of an elementary abelian group with a given filtration.** For a finite `𝔽_p`-vector
space `X` with a chain of subgroups `X = Q₀ ≥ Q₁ ≥ ⋯ ≥ Q_N = 0`, this counts the subgroups `R` for
which `Qⱼ₊₁ ∩ R` has index `p ^ dⱼ` in `Qⱼ ∩ R`, for all `j < N`. -/
private theorem natCard_card_inf_eq_prod {X : Type*} [AddCommGroup X] [Finite X] (hp : p.Prime)
    [Module (ZMod p) X] {Q : ℕ → AddSubgroup X} (hQ : Antitone Q) (hQ0 : Q 0 = ⊤) {N : ℕ}
    (hQN : Q N = ⊥) {f : ℕ → ℕ} (hf : ∀ j, Nat.card (Q j) = p ^ f j) (d : ℕ → ℕ) :
    Nat.card {R : AddSubgroup X //
        ∀ j < N, Nat.card (Q j ⊓ R :) = Nat.card (Q (j + 1) ⊓ R :) * p ^ d j} =
      ∏ j ∈ range N, p ^ ((f (j + 1) - ∑ i ∈ Ico (j + 1) N, d i) * d j) *
        gaussianBinomial p (f j - f (j + 1)) (d j) := by
  have : Fact p.Prime := ⟨hp⟩
  let e := AddSubgroup.toZModSubmodule p (M := X)
  have hcard (R : AddSubgroup X) : Nat.card R = p ^ finrank (ZMod p) (e R) := by
    rw [← Nat.card_congr (Equiv.subtypeEquivRight fun x ↦
      AddSubgroup.mem_toZModSubmodule (S := R) (x := x) p), Module.natCard_eq_pow_finrank
        (K := ZMod p), Nat.card_zmod]
  have hdim (j : ℕ) : finrank (ZMod p) (e (Q j)) = f j :=
    (Nat.pow_right_injective hp.two_le ((hf j).symm.trans (hcard _))).symm
  have hQ0' : e (Q 0) = ⊤ := by rw [hQ0, map_top]
  have hinf (R : AddSubgroup X) (j : ℕ) :
      Nat.card (Q j ⊓ R :) = p ^ finrank (ZMod p) ↥(e R ⊓ e (Q j)) := by
    rw [hcard, OrderIso.map_inf, inf_comm]
  rw [Nat.card_congr (e.toEquiv.subtypeEquiv (q := fun W ↦ W ≤ e (Q 0) ∧ ∀ j < N,
      finrank (ZMod p) ↥(W ⊓ e (Q j)) = finrank (ZMod p) ↥(W ⊓ e (Q (j + 1))) + d j) fun R ↦ by
      simp only [OrderIso.coe_toEquiv, hQ0', le_top, true_and, hinf, ← pow_add,
        (Nat.pow_right_injective hp.two_le).eq_iff])]
  have hF : Antitone fun j ↦ e (Q j) := fun _ _ hij ↦ e.monotone (hQ hij)
  have h := natCard_submodule_finrank_inf_flag hF (N := N) (by rw [hQN, map_bot]) d
  simpa only [hdim, Nat.card_zmod] using h

/-- **Elementary abelian subgroups with a given filtration.** Let `T` be a finite subgroup killed
by the prime `p` and `P₀ ≥ P₁ ≥ ⋯` a chain with `T ≤ P₀` and `P_N ∩ T = 0`. This counts the
subgroups `R ≤ T` for which `Pⱼ₊₁ ∩ R` has index `p ^ dⱼ` in `Pⱼ ∩ R`, for all `j < N`. -/
private theorem natCard_le_card_inf_eq_prod {G : Type*} [AddCommGroup G] (hp : p.Prime)
    {P : ℕ → AddSubgroup G} (hP : Antitone P) {T : AddSubgroup G} [Finite T]
    (hT : ∀ x ∈ T, p • x = 0) (hT0 : T ≤ P 0) {N : ℕ} (hN : P N ⊓ T = ⊥) {f : ℕ → ℕ}
    (hf : ∀ j, Nat.card (P j ⊓ T :) = p ^ f j) (d : ℕ → ℕ) :
    Nat.card {R : AddSubgroup G // R ≤ T ∧
        ∀ j < N, Nat.card (P j ⊓ R :) = Nat.card (P (j + 1) ⊓ R :) * p ^ d j} =
      ∏ j ∈ range N, p ^ ((f (j + 1) - ∑ i ∈ Ico (j + 1) N, d i) * d j) *
        gaussianBinomial p (f j - f (j + 1)) (d j) := by
  let _ : Module (ZMod p) T := AddCommGroup.zmodModule fun x ↦ Subtype.ext (hT x x.property)
  have hcard (S : AddSubgroup T) (j : ℕ) :
      Nat.card ((P j).addSubgroupOf T ⊓ S :) = Nat.card (P j ⊓ S.map T.subtype :) := by
    rw [← AddSubgroup.card_map_of_injective T.subtype_injective,
      AddSubgroup.map_inf _ _ _ T.subtype_injective, AddSubgroup.addSubgroupOf_map_subtype,
      inf_assoc, inf_eq_right.2 (AddSubgroup.map_subtype_le S)]
  -- the subgroups of `G` contained in `T` are the subgroups of `T`
  rw [← natCard_card_inf_eq_prod hp (Q := fun j ↦ (P j).addSubgroupOf T)
    (fun i j hij ↦ AddSubgroup.comap_mono (hP hij)) (AddSubgroup.addSubgroupOf_eq_top.2 hT0)
    (AddSubgroup.addSubgroupOf_eq_bot.2 (disjoint_iff.2 hN))
    (fun j ↦ by rw [← hf, ← inf_top_eq ((P j).addSubgroupOf T), hcard, ← AddMonoidHom.range_eq_map,
      AddSubgroup.range_subtype]) d]
  -- `AddSubgroup.MapSubtype.orderIso T` sends `S` to `S.map T.subtype` by definition
  exact (Nat.card_congr (((AddSubgroup.MapSubtype.orderIso T).toEquiv.subtypeEquiv
    (q := fun R : {R // R ≤ T} ↦ ∀ j < N, Nat.card (P j ⊓ R.val :) =
      Nat.card (P (j + 1) ⊓ R.val :) * p ^ d j) fun S ↦ by simp only [hcard]; rfl).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ≤ T) fun R ↦ ∀ j < N,
        Nat.card (P j ⊓ R :) = Nat.card (P (j + 1) ⊓ R :) * p ^ d j))).symm

variable {A B : FinAbPGroupClass} {m : ℕ}

/-- For a vertical strip, the subgroups counted by the Hall coefficient are cut out inside the
socle by the orders of their intersections with the subgroups `p ^ j G`. -/
private theorem nonempty_quotient_and_nonempty_iff (hp : p.Prime)
    (h : (ofPartition A.2).IsVerticalStrip (ofPartition B.2)) (hm : A.1 = B.1 + m) {N : ℕ}
    (hN : (ofPartition A.2).rowLen 0 ≤ N) (R : AddSubgroup (A.toGroup p)) :
    (Nonempty ((A.toGroup p ⧸ R) ≃+ B.toGroup p) ∧
        Nonempty (R ≃+ (columnClass m).toGroup p)) ↔
      R ≤ AddSubgroup.torsionBy (A.toGroup p) (p : ℤ) ∧
        ∀ j < N, Nat.card ((nsmulAddMonoidHom (p ^ j)).range ⊓ R :) =
          Nat.card ((nsmulAddMonoidHom (p ^ (j + 1))).range ⊓ R :) *
            p ^ ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  -- one step of the cotype criterion, in terms of the orders of the intersections
  have hstep (j : ℕ) : p ^ (ofPartition B.2).colLen j *
        (nsmulAddMonoidHom (p ^ (j + 1))).range.relIndex
          ((nsmulAddMonoidHom (p ^ j)).range ⊓ R) = p ^ (ofPartition A.2).colLen j ↔
      Nat.card ((nsmulAddMonoidHom (p ^ j)).range ⊓ R :) =
        Nat.card ((nsmulAddMonoidHom (p ^ (j + 1))).range ⊓ R :) *
          p ^ ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j) := by
    have hi := (nsmulAddMonoidHom (α := A.toGroup p) (p ^ (j + 1))).range.relIndex_mul_card
      ((nsmulAddMonoidHom (p ^ j)).range ⊓ R)
    rw [← inf_assoc, inf_eq_left.2 (range_nsmulAddMonoidHom_le_of_dvd (pow_dvd_pow p j.le_succ))]
      at hi
    rw [← hi, mul_comm (Nat.card _), mul_left_inj' Nat.card_pos.ne',
      ← pow_mul_pow_sub p (colLen_le_of_le h.le j), mul_right_inj' (pow_ne_zero _ hp.ne_zero)]
  refine ⟨fun ⟨hq, ⟨eR⟩⟩ ↦ ⟨(card_eq_and_le_torsionBy_of_addEquiv_columnClass hp eR).2,
    fun j _ ↦ (hstep j).1 ((nonempty_quotient_addEquiv_toGroup_iff hp A B R).1 hq j)⟩,
    fun ⟨hR, hd⟩ ↦ ?_⟩
  have hq : Nonempty ((A.toGroup p ⧸ R) ≃+ B.toGroup p) := by
    refine (nonempty_quotient_addEquiv_toGroup_iff hp A B R).2 fun j ↦ (hstep j).2 ?_
    rcases lt_or_ge j N with hj | hj
    · exact hd j hj
    -- past the last column the socle flag is trivial
    have hbot (i : ℕ) (hi : N ≤ i) : Nat.card ((nsmulAddMonoidHom (p ^ i)).range ⊓ R :) = 1 := by
      refine Nat.le_antisymm ?_ Nat.card_pos
      refine (AddSubgroup.card_le_of_le (inf_le_inf_left _ hR)).trans_eq ?_
      rw [card_range_nsmul_pow_inf_torsionBy, colLen_eq_zero_iff.2 (hN.trans hi), pow_zero]
    rw [hbot j hj, hbot (j + 1) (by omega), colLen_eq_zero_iff.2 (hN.trans hj), Nat.zero_sub,
      pow_zero, one_mul]
  refine ⟨hq, (nonempty_addEquiv_toGroup_columnClass_iff hp m).2 ⟨?_, fun x ↦
    Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 (hR x.property))⟩⟩
  have hc := R.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr hq.some.toEquiv, card_toGroup, card_toGroup, congrArg (p ^ ·) hm,
    pow_add] at hc
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hc).symm

/-- **Hall coefficients with elementary abelian subgroup type**, as a natural number. If `A / B` is
a vertical strip of `m` cells, the subgroups of type `(1^m)` and cotype `B` in the group of type `A`
number `∏ⱼ p ^ ((A'ⱼ₊₁ - ∑_{i > j} dᵢ) dⱼ) [A'ⱼ - A'ⱼ₊₁, dⱼ]_p`, where `A'ⱼ` and `B'ⱼ` are the
lengths of the columns `j ≥ 0` and `dⱼ = A'ⱼ - B'ⱼ` is the number of cells of the strip in column
`j`. Any bound `N` on the largest part of `A` suffices, and no subtraction is truncated. The right
side is the value at `p` of a polynomial that does not depend on `p`. -/
theorem hallCoeff_columnClass_eq_prod (hp : p.Prime)
    (h : (ofPartition A.2).IsVerticalStrip (ofPartition B.2)) (hm : A.1 = B.1 + m) {N : ℕ}
    (hN : (ofPartition A.2).rowLen 0 ≤ N) :
    hallCoeff p A B (columnClass m) =
      ∏ j ∈ range N, p ^ (((ofPartition A.2).colLen (j + 1) -
            ∑ i ∈ Ico (j + 1) N, ((ofPartition A.2).colLen i - (ofPartition B.2).colLen i)) *
          ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j)) *
        gaussianBinomial p ((ofPartition A.2).colLen j - (ofPartition A.2).colLen (j + 1))
          ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [hallCoeff_def, hallNumber_def, Nat.card_congr
    (Equiv.subtypeEquivRight (nonempty_quotient_and_nonempty_iff hp h hm hN))]
  refine natCard_le_card_inf_eq_prod hp
    (fun i j hij ↦ range_nsmulAddMonoidHom_le_of_dvd (pow_dvd_pow p hij))
    (fun x hx ↦ AddSubgroup.torsionBy.nsmul_iff.1 hx) ?_ ?_
    (card_range_nsmul_pow_inf_torsionBy A)
    fun j ↦ (ofPartition A.2).colLen j - (ofPartition B.2).colLen j
  · intro x _
    exact ⟨x, by simp⟩
  · rw [← AddSubgroup.card_eq_one, card_range_nsmul_pow_inf_torsionBy,
      colLen_eq_zero_iff.2 hN, pow_zero]

/-- The subgroups of type `(1^r)` and cotype `(1^s)` in `(ZMod p) ^ (s + r)` are the
`r`-dimensional subspaces, so their number is the Gaussian binomial coefficient `[s + r, r]_p`. -/
theorem hallCoeff_columnClass_add (hp : p.Prime) (s r : ℕ) :
    hallCoeff p (columnClass (s + r)) (columnClass s) (columnClass r) =
      gaussianBinomial p (s + r) r := by
  rw [hallCoeff_columnClass_eq_prod (N := 1) hp
    (isVerticalStrip_iff_interlacedBy_transpose.2 <| interlacedBy_iff.2 fun j ↦ ?_) (by simp)
    (by simpa using rowLen_ofPartition_ones_le_one (s + r) 0)]
  · simp [← Multiset.coe_replicate, List.filter_replicate]
  · cases j <;> simp [rowLen_transpose, ← Multiset.coe_replicate]

/-- The exponents of `p` in the two forms of the count agree. -/
private theorem sum_exponent_add_eq {a b : ℕ → ℕ} {N : ℕ} (hba : ∀ j, b j ≤ a j)
    (hab : ∀ j, a (j + 1) ≤ b j) :
    ∑ j ∈ range N, ((a (j + 1) - ∑ i ∈ Ico (j + 1) N, (a i - b i)) * (a j - b j) +
        (b j - a (j + 1)) * (a j - b j)) + ∑ j ∈ range N, (b j).choose 2 +
        (∑ j ∈ range N, (a j - b j)).choose 2 =
      ∑ j ∈ range N, (a j).choose 2 := by
  have hr (k : ℕ) : ∑ i ∈ Ico k N, (a i - b i) ≤ a k := by
    refine sum_Ico_decreasingInduction (P := fun k r ↦ r ≤ a k) (fun k _ ↦ Nat.zero_le _)
      (fun k _ r ih ↦ ?_) k
    have := hba k
    have := hab k
    omega
  suffices h : ∀ k ≤ N, ∑ j ∈ Ico k N, ((a (j + 1) - ∑ i ∈ Ico (j + 1) N, (a i - b i)) *
      (a j - b j) + (b j - a (j + 1)) * (a j - b j)) + ∑ j ∈ Ico k N, (b j).choose 2 +
        (∑ j ∈ Ico k N, (a j - b j)).choose 2 = ∑ j ∈ Ico k N, (a j).choose 2 by
    simpa only [range_eq_Ico] using h 0 N.zero_le
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
    simp only [sum_eq_sum_Ico_succ_bot hk] at ih ⊢
    have h1 := hr (k + 1)
    rw [← ih, Nat.add_choose_two]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hba k)
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (hab k)
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h1
    have e1 : a k - b k = d := by omega
    have e2 : b k - a (k + 1) = c := by omega
    have e3 : a (k + 1) - ∑ i ∈ Ico (k + 1) N, (a i - b i) = s := by omega
    rw [e1, e2, e3, hd, Nat.add_choose_two, hc, hs]
    ring

/-- **Hall coefficients with elementary abelian subgroup type.** If `A / B` is a vertical strip of
`m` cells, the subgroups of type `(1^m)` and cotype `B` in the group of type `A` number
`p ^ (n(A) - n(B) - m (m - 1) / 2) ∏ⱼ [A'ⱼ - A'ⱼ₊₁, A'ⱼ - B'ⱼ]_{p⁻¹}`, where `A'ⱼ` and `B'ⱼ` are the
lengths of the columns `j ≥ 0` and `n` is the sum of the row indices of the cells, counted from
`0`. The identity holds in every semifield in which `p ≠ 0`. Any bound `N` on the largest part
of `A` suffices. Without a vertical strip of `m` cells there are no such subgroups
(`TauCeti.hallCoeff_columnClass_pos_iff`). -/
theorem hallCoeff_columnClass {K : Type*} [Semifield K] (hp : p.Prime) (hpK : (p : K) ≠ 0)
    (h : (ofPartition A.2).IsVerticalStrip (ofPartition B.2)) (hm : A.1 = B.1 + m) {N : ℕ}
    (hN : (ofPartition A.2).rowLen 0 ≤ N) :
    (hallCoeff p A B (columnClass m) : K) =
      (p : K) ^ (((∑ c ∈ (ofPartition A.2).cells, c.1 : ℕ) : ℤ) -
          (∑ c ∈ (ofPartition B.2).cells, c.1 : ℕ) - m.choose 2) *
        ∏ j ∈ range N, gaussianBinomial (p : K)⁻¹
          ((ofPartition A.2).colLen j - (ofPartition A.2).colLen (j + 1))
          ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j) := by
  have hba (j : ℕ) := colLen_le_of_le h.le j
  have hab (j : ℕ) : (ofPartition A.2).colLen (j + 1) ≤ (ofPartition B.2).colLen j := by
    simpa only [rowLen_transpose] using
      (interlacedBy_iff.1 (isVerticalStrip_iff_interlacedBy_transpose.1 h) j).1
  have hNB : (ofPartition B.2).rowLen 0 ≤ N := (h.rowLen_le 0).trans hN
  -- the strip has `m` cells
  have hsum : ∑ j ∈ range N, ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j) = m := by
    rw [sum_range_colLen_tsub_colLen h.le hN, card_ofPartition, card_ofPartition, hm,
      Nat.add_sub_cancel_left]
  have hexp := sum_exponent_add_eq (N := N) hba hab
  rw [hsum, ← sum_cells_fst_eq_sum_range_choose_colLen _ hNB,
    ← sum_cells_fst_eq_sum_range_choose_colLen _ hN] at hexp
  rw [← hexp, hallCoeff_columnClass_eq_prod hp h hm hN, Nat.cast_prod, Nat.cast_add,
    Nat.cast_add, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right, zpow_natCast,
    ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  have hsplit : (ofPartition A.2).colLen j - (ofPartition A.2).colLen (j + 1) =
      ((ofPartition B.2).colLen j - (ofPartition A.2).colLen (j + 1)) +
        ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j) := by
    have := hba j
    have := hab j
    omega
  have hrec := pow_mul_gaussianBinomial_inv (Units.mk0 (p : K) hpK)
    ((ofPartition B.2).colLen j - (ofPartition A.2).colLen (j + 1))
    ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j)
  rw [← hsplit, Units.val_inv_eq_inv_val, Units.val_mk0] at hrec
  have hcast := map_gaussianBinomial (Nat.castRingHom K) p
  simp only [eq_natCast] at hcast
  rw [Nat.cast_mul, Nat.cast_pow, hcast, ← hrec, pow_add, mul_assoc]

end Count

end TauCeti
