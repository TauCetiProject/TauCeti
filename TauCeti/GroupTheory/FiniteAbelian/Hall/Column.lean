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
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.LinearAlgebra.Submodule.CardFinrank

/-!
# Hall coefficients for elementary abelian subgroups

The Hall coefficient `G^λ_{μ(1^m)}(p)` counts the subgroups of type `(1^m)` and cotype `μ` in the
group `A_λ` of type `λ`. It is positive exactly for vertical strips `λ / μ` of size `m`. The
quotient criterion and the construction of a surjection for each strip are proved in
`TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Quotient`.

For a vertical strip this file computes the coefficient. Write `λ'ⱼ` and `μ'ⱼ` for the column
lengths (columns numbered from `0`) and `rⱼ = ∑_{i ≥ j} (λ'ᵢ - μ'ᵢ)`. A subgroup of type `(1^m)`
is a subspace `R` of the socle `A_λ[p]`, an `𝔽_p`-space with the flag `Kⱼ = A_λ[p] ∩ p^j A_λ` of
dimensions `λ'ⱼ`, and by the quotient criterion its cotype is `μ` exactly when
`dim (R ∩ Kⱼ) = rⱼ` for every `j`. Counting these subspaces along the flag
(`TauCeti.card_submodule_finrank_inf_eq_prod`) gives

`G^λ_{μ(1^m)}(p) = ∏ⱼ p ^ ((λ'ⱼ₊₁ - rⱼ₊₁)(λ'ⱼ - μ'ⱼ)) [λ'ⱼ - λ'ⱼ₊₁, λ'ⱼ - μ'ⱼ]_p`,

a product of powers of `p` and Gaussian binomial coefficients at `p` whose exponents and
indices depend only on `λ`, `μ` and `m`, not on `p`. Rewriting
`[n, k]_p = p ^ (k (n - k)) [n, k]_(p⁻¹)` and collecting the exponents gives Macdonald's form

`G^λ_{μ(1^m)}(p) = p ^ (n(λ) - n(μ) - m(m-1)/2) ∏ⱼ [λ'ⱼ - λ'ⱼ₊₁, λ'ⱼ - μ'ⱼ]_(p⁻¹)`,

where `n(λ) = ∑ᵢ (i - 1) λᵢ` is the sum of the row indices of the cells of `λ`.

## Main results

* `TauCeti.hallCoeff_columnClass_pos_iff`: the support, the vertical strips of size `m`.
* `TauCeti.hallCoeff_columnClass_eq_prod`: the coefficient for a vertical strip, as a product of
  powers of `p` and Gaussian binomial coefficients at `p`.
* `TauCeti.hallCoeff_columnClass`: the same coefficient in Macdonald's form, with the Gaussian
  binomial coefficients at `p⁻¹`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter II, §4.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Example 2.4, for the count in
  the analogous case of nilpotent `𝔽_q[t]`-modules.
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

/-- **Descending induction on tail sums.** A property `P j rⱼ` of the tail sums
`rⱼ = ∑_{j ≤ i < L} fᵢ` holds for every `j` if it holds from `L` on, where `rⱼ = 0`, and passes
from `j + 1` to `j` below `L`, where `rⱼ = fⱼ + rⱼ₊₁`. -/
private theorem forall_sum_Ico {f : ℕ → ℕ} {L : ℕ} {P : ℕ → ℕ → Prop}
    (hzero : ∀ j, L ≤ j → P j 0) (hstep : ∀ j < L, ∀ r, P (j + 1) r → P j (f j + r)) (j : ℕ) :
    P j (∑ i ∈ Ico j L, f i) := by
  rcases le_or_gt L j with hj | hj
  · rw [Ico_eq_empty_of_le hj, sum_empty]
    exact hzero j hj
  · refine Nat.decreasingInduction (motive := fun j _ ↦ P j (∑ i ∈ Ico j L, f i))
      (fun k hk ih ↦ ?_) ?_ hj.le
    · rw [sum_eq_sum_Ico_succ_bot hk]
      exact hstep k hk _ ih
    · rw [Ico_self, sum_empty]
      exact hzero L le_rfl

/-- The successive differences `b j + ρ j = a j + ρ (j + 1)` determine `ρ` as the tail sums of
`a - b`, when `b ≤ a`, `ρ ≤ a` and `a` vanishes from `L` on. -/
private theorem forall_add_eq_iff_forall_eq_sum_Ico {a b ρ : ℕ → ℕ} {L : ℕ}
    (hba : ∀ j, b j ≤ a j) (ha : ∀ j, L ≤ j → a j = 0) (hρ : ∀ j, ρ j ≤ a j) :
    (∀ j, b j + ρ j = a j + ρ (j + 1)) ↔ ∀ j, ρ j = ∑ i ∈ Ico j L, (a i - b i) := by
  constructor
  · intro h
    -- descend from `L`, where both sides vanish
    refine forall_sum_Ico (P := fun j r ↦ ρ j = r) (fun j hj ↦ ?_) (fun j _ r ih ↦ ?_)
    · exact Nat.eq_zero_of_le_zero (ha j hj ▸ hρ j)
    · have := h j
      have := hba j
      omega
  · intro h j
    rw [h, h]
    rcases le_or_gt L j with hj | hj
    · rw [Ico_eq_empty_of_le hj, Ico_eq_empty_of_le (hj.trans (Nat.le_succ j)), sum_empty,
        ha j hj]
      have := hba j
      rw [ha j hj] at this
      omega
    · rw [sum_eq_sum_Ico_succ_bot hj]
      have := hba j
      omega

/-- The cells of `λ / μ` number `∑ⱼ (λ'ⱼ - μ'ⱼ)`, summed over the columns of `λ`. -/
private theorem sum_range_colLen_tsub_colLen {A B : FinAbPGroupClass} {m : ℕ}
    (h : ofPartition B.2 ≤ ofPartition A.2) (hm : A.1 = B.1 + m) :
    ∑ j ∈ range ((ofPartition A.2).rowLen 0),
      ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j) = m := by
  have hA := sum_colLen_eq_card (ofPartition A.2) le_rfl
  have hB := sum_colLen_eq_card (ofPartition B.2) (rowLen_le_of_le h 0)
  rw [card_ofPartition, Fin.sum_univ_eq_sum_range] at hA hB
  rw [sum_tsub_distrib _ fun j _ ↦ colLen_le_of_le h j, hA, hB, hm, Nat.add_sub_cancel_left]

/-- The flag `A_λ[p] ∩ p^j A_λ` of the socle of `A_λ`, as subspaces over `ZMod p`. -/
private def socleFlag (p : ℕ) (A : FinAbPGroupClass)
    [Module (ZMod p) (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ))] (j : ℕ) :
    Submodule (ZMod p) (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)) :=
  AddSubgroup.toZModSubmodule p
    ((nsmulAddMonoidHom (p ^ j)).range.addSubgroupOf (AddSubgroup.torsionBy (A.toGroup p) p))

section Socle

variable {A : FinAbPGroupClass} [Module (ZMod p) (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ))]

/-- The flag of the socle starts with the whole socle. -/
private theorem socleFlag_zero : socleFlag p A 0 = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ ⟨x, by simp⟩

private theorem antitone_socleFlag : Antitone (socleFlag p A) :=
  antitone_nat_of_succ_le fun j _ hx ↦
    range_nsmulAddMonoidHom_le_of_dvd (pow_dvd_pow p j.le_succ) hx

/-- A subspace of the socle is a subgroup of order `p ^ dim`; so is its trace on `p^j A_λ`. -/
private theorem natCard_range_inf_map_subtype (hp : p.Prime)
    (X : Submodule (ZMod p) (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ))) (j : ℕ) :
    Nat.card ((nsmulAddMonoidHom (p ^ j)).range ⊓
        X.toAddSubgroup.map (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).subtype :) =
      p ^ finrank (ZMod p) ↥(X ⊓ socleFlag p A j) := by
  have : Fact p.Prime := ⟨hp⟩
  have hinf : (X ⊓ socleFlag p A j).toAddSubgroup = X.toAddSubgroup ⊓
      (nsmulAddMonoidHom (p ^ j)).range.addSubgroupOf (AddSubgroup.torsionBy (A.toGroup p) p) :=
    rfl
  have hmap : (nsmulAddMonoidHom (p ^ j)).range ⊓
      X.toAddSubgroup.map (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).subtype =
        (X ⊓ socleFlag p A j).toAddSubgroup.map
          (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).subtype := by
    rw [hinf, AddSubgroup.map_inf _ _ _ (AddSubgroup.torsionBy _ _).subtype_injective,
      AddSubgroup.addSubgroupOf_map_subtype, inf_comm _ (AddSubgroup.torsionBy _ _),
      ← inf_assoc, inf_eq_left.mpr (AddSubgroup.map_subtype_le _), inf_comm]
  rw [hmap, AddSubgroup.card_map_of_injective
    (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).subtype_injective]
  exact (Module.natCard_eq_pow_finrank (K := ZMod p) (V := ↥(X ⊓ socleFlag p A j))).trans
    (by rw [Nat.card_zmod])

/-- The `j`-th member of the flag of the socle has dimension `λ'ⱼ`. -/
private theorem finrank_socleFlag (hp : p.Prime) (j : ℕ) :
    finrank (ZMod p) (socleFlag p A j) = (ofPartition A.2).colLen j := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := natCard_range_inf_map_subtype (A := A) hp ⊤ j
  rw [top_inf_eq] at h
  refine Nat.pow_right_injective hp.two_le (h.symm.trans ?_)
  -- the image of the whole socle is the socle
  rw [Submodule.top_toAddSubgroup, ← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype]
  exact card_range_nsmul_pow_inf_torsionBy A j

/-- **Cotype of an elementary subgroup.** For a vertical strip `λ / μ` of size `m`, a subspace `X`
of the socle of `A_λ`, viewed as a subgroup, has type `(1^m)` and cotype `μ` exactly when its
intersections with the flag `A_λ[p] ∩ p^j A_λ` have dimensions `∑_{i ≥ j} (λ'ᵢ - μ'ᵢ)`. -/
private theorem nonempty_quotient_map_subtype_iff (hp : p.Prime) {B : FinAbPGroupClass} {m : ℕ}
    (h : (ofPartition A.2).IsVerticalStrip (ofPartition B.2)) (hm : A.1 = B.1 + m)
    (X : Submodule (ZMod p) (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ))) :
    (Nonempty ((A.toGroup p ⧸
        X.toAddSubgroup.map (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).subtype) ≃+
          B.toGroup p) ∧
      Nonempty (X.toAddSubgroup.map (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).subtype ≃+
        (columnClass m).toGroup p)) ↔
      X ≤ socleFlag p A 0 ∧ ∀ j, finrank (ZMod p) ↥(X ⊓ socleFlag p A j) =
        ∑ i ∈ Ico j ((ofPartition A.2).rowLen 0),
          ((ofPartition A.2).colLen i - (ofPartition B.2).colLen i) := by
  have : Fact p.Prime := ⟨hp⟩
  set ρ : ℕ → ℕ := fun j ↦ finrank (ZMod p) ↥(X ⊓ socleFlag p A j)
  have hba (j : ℕ) := colLen_le_of_le h.le j
  have haL (j : ℕ) (hj : (ofPartition A.2).rowLen 0 ≤ j) : (ofPartition A.2).colLen j = 0 := by
    rw [← rowLen_transpose, rowLen_eq_zero_iff, colLen_transpose]
    exact hj
  have hρ (j : ℕ) : ρ j ≤ (ofPartition A.2).colLen j :=
    finrank_socleFlag (A := A) hp j ▸ Submodule.finrank_mono inf_le_right
  -- the index at step `j` of the cotype criterion is `p ^ (ρ j - ρ (j + 1))`
  have hstep (j : ℕ) : p ^ (ofPartition B.2).colLen j *
        (nsmulAddMonoidHom (p ^ (j + 1))).range.relIndex
          ((nsmulAddMonoidHom (p ^ j)).range ⊓
            X.toAddSubgroup.map (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).subtype) =
        p ^ (ofPartition A.2).colLen j ↔
      (ofPartition B.2).colLen j + ρ j = (ofPartition A.2).colLen j + ρ (j + 1) := by
    have hrel := AddSubgroup.relIndex_mul_card (nsmulAddMonoidHom (p ^ (j + 1))).range
      ((nsmulAddMonoidHom (p ^ j)).range ⊓
        X.toAddSubgroup.map (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).subtype)
    rw [← inf_assoc, inf_eq_left.mpr (range_nsmulAddMonoidHom_le_of_dvd
      (pow_dvd_pow p j.le_succ)), natCard_range_inf_map_subtype hp,
      natCard_range_inf_map_subtype hp] at hrel
    rw [← (Nat.pow_right_injective hp.two_le).eq_iff (a := _ + ρ j),
      pow_add p ((ofPartition B.2).colLen j), pow_add p ((ofPartition A.2).colLen j), ← hrel,
      ← mul_assoc]
    exact (mul_left_inj' (pow_ne_zero _ hp.ne_zero)).symm
  have hcol : Nat.card (X.toAddSubgroup.map (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).subtype) =
      p ^ ρ 0 := by
    rw [← natCard_range_inf_map_subtype hp X 0, pow_zero]
    simp
  rw [nonempty_quotient_addEquiv_toGroup_iff hp, nonempty_addEquiv_toGroup_columnClass_iff hp,
    hcol, (Nat.pow_right_injective hp.two_le).eq_iff]
  refine (and_congr ((forall_congr' hstep).trans
    (forall_add_eq_iff_forall_eq_sum_Ico hba haL hρ)) Iff.rfl).trans ⟨?_, ?_⟩
  · rintro ⟨h1, -, -⟩
    exact ⟨(socleFlag_zero (p := p) (A := A)) ▸ le_top, h1⟩
  · rintro ⟨-, h1⟩
    refine ⟨h1, (h1 0).trans ?_, fun x ↦ Subtype.ext ?_⟩
    · rw [← Finset.range_eq_Ico]
      exact sum_range_colLen_tsub_colLen h.le hm
    · exact AddSubgroup.torsionBy.nsmul_iff.mp (AddSubgroup.map_subtype_le _ x.property)

/-- The subgroups counted by `G^λ_{μ(1^m)}(p)` are the subspaces of the socle with the
intersection dimensions of `nonempty_quotient_map_subtype_iff`. -/
private theorem hallCoeff_columnClass_eq_natCard_submodule (hp : p.Prime) {B : FinAbPGroupClass}
    {m : ℕ} (h : (ofPartition A.2).IsVerticalStrip (ofPartition B.2)) (hm : A.1 = B.1 + m) :
    hallCoeff p A B (columnClass m) =
      Nat.card {X : Submodule (ZMod p) (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)) //
        X ≤ socleFlag p A 0 ∧ ∀ j, finrank (ZMod p) ↥(X ⊓ socleFlag p A j) =
          ∑ i ∈ Ico j ((ofPartition A.2).rowLen 0),
            ((ofPartition A.2).colLen i - (ofPartition B.2).colLen i)} := by
  rw [hallCoeff_def, hallNumber_def]
  symm
  refine Nat.card_eq_of_bijective
    (fun X ↦ ⟨X.val.toAddSubgroup.map (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).subtype,
      (nonempty_quotient_map_subtype_iff hp h hm X.val).mpr X.property⟩)
    ⟨fun X Y hXY ↦ ?_, fun H ↦ ?_⟩
  · exact Subtype.ext (Submodule.toAddSubgroup_injective
      (AddSubgroup.map_injective (AddSubgroup.torsionBy _ _).subtype_injective
        (congrArg Subtype.val hXY)))
  · -- a subgroup of type `(1^m)` lies in the socle
    have hT : H.val ≤ AddSubgroup.torsionBy (A.toGroup p) (p : ℤ) :=
      (card_eq_and_le_torsionBy_of_addEquiv_columnClass hp H.property.2.some).2
    have hH : (AddSubgroup.toZModSubmodule p
        (H.val.addSubgroupOf (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)))).toAddSubgroup.map
          (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)).subtype = H.val :=
      AddSubgroup.map_addSubgroupOf_eq_of_le hT
    refine ⟨⟨AddSubgroup.toZModSubmodule p
        (H.val.addSubgroupOf (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ))),
      (nonempty_quotient_map_subtype_iff hp h hm _).mp (by rw [hH]; exact H.property)⟩,
      Subtype.ext hH⟩

end Socle

/-- **Hall coefficients with elementary subgroup.** If `λ / μ` is a vertical strip of size `m`,
then `G^λ_{μ(1^m)}(p) = ∏ⱼ p ^ ((λ'ⱼ₊₁ - rⱼ₊₁)(λ'ⱼ - μ'ⱼ)) [λ'ⱼ - λ'ⱼ₊₁, λ'ⱼ - μ'ⱼ]_p`, the product
over the columns `j` of `λ`, where `λ'ⱼ` and `μ'ⱼ` are the column lengths and
`rⱼ = ∑_{i ≥ j} (λ'ᵢ - μ'ᵢ)`. Otherwise the coefficient vanishes, by
`TauCeti.hallCoeff_columnClass_pos_iff`. -/
theorem hallCoeff_columnClass_eq_prod (hp : p.Prime) {A B : FinAbPGroupClass} {m : ℕ}
    (h : (ofPartition A.2).IsVerticalStrip (ofPartition B.2)) (hm : A.1 = B.1 + m) :
    hallCoeff p A B (columnClass m) =
      ∏ j ∈ range ((ofPartition A.2).rowLen 0),
        p ^ (((ofPartition A.2).colLen (j + 1) -
            ∑ i ∈ Ico (j + 1) ((ofPartition A.2).rowLen 0),
              ((ofPartition A.2).colLen i - (ofPartition B.2).colLen i)) *
            ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j)) *
          gaussianBinomial p ((ofPartition A.2).colLen j - (ofPartition A.2).colLen (j + 1))
            ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j) := by
  have : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (AddSubgroup.torsionBy (A.toGroup p) (p : ℤ)) :=
    AddSubgroup.torsionBy.zmodModule
  rw [hallCoeff_columnClass_eq_natCard_submodule hp h hm]
  refine (card_submodule_finrank_inf_eq_prod (antitone_socleFlag (p := p) (A := A))
    (r := fun j ↦ ∑ i ∈ Ico j ((ofPartition A.2).rowLen 0),
      ((ofPartition A.2).colLen i - (ofPartition B.2).colLen i))
    (fun i j hij ↦ sum_le_sum_of_subset (Ico_subset_Ico_left hij))
    (s := (ofPartition A.2).rowLen 0) (by simp)).trans ?_
  rw [ZMod.card]
  refine prod_congr rfl fun j hj ↦ ?_
  rw [finrank_socleFlag hp, finrank_socleFlag hp, sum_eq_sum_Ico_succ_bot (mem_range.mp hj),
    Nat.add_sub_cancel]

/-- The exponent identity behind `TauCeti.hallCoeff_columnClass`: for `aⱼ₊₁ ≤ bⱼ ≤ aⱼ`, with
`rⱼ = ∑_{j ≤ i < L} (aᵢ - bᵢ)`, the exponents `(aⱼ₊₁ - rⱼ₊₁)(aⱼ - bⱼ)` together with the
reciprocity exponents `(aⱼ - aⱼ₊₁ - (aⱼ - bⱼ))(aⱼ - bⱼ)` sum to
`∑ⱼ (aⱼ choose 2) - ∑ⱼ (bⱼ choose 2) - (r₀ choose 2)`. -/
private theorem cast_sum_exponent_eq {a b : ℕ → ℕ} (L : ℕ) (hba : ∀ j, b j ≤ a j)
    (hab : ∀ j, a (j + 1) ≤ b j) :
    ((∑ j ∈ range L, ((a (j + 1) - ∑ i ∈ Ico (j + 1) L, (a i - b i)) * (a j - b j) +
        (a j - a (j + 1) - (a j - b j)) * (a j - b j)) : ℕ) : ℚ) =
      ∑ j ∈ range L, ((a j).choose 2 : ℚ) - ∑ j ∈ range L, ((b j).choose 2 : ℚ) -
        ((∑ i ∈ range L, (a i - b i)).choose 2 : ℚ) := by
  -- name the tail sums `rⱼ = ∑_{j ≤ i < L} (aᵢ - bᵢ)` by an opaque function
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ j, ∑ i ∈ Ico j L, (a i - b i) = r j := ⟨_, fun _ ↦ rfl⟩
  have htail (j : ℕ) (hj : j < L) : r j = (a j - b j) + r (j + 1) := by
    rw [← hr, ← hr]
    exact sum_eq_sum_Ico_succ_bot hj _
  have hrL : r L = 0 := by rw [← hr, Ico_self, sum_empty]
  -- the tail sums stay below the column lengths
  have hrle (j : ℕ) : r j ≤ a j := by
    rw [← hr]
    refine forall_sum_Ico (P := fun j r ↦ r ≤ a j) (fun j _ ↦ Nat.zero_le _)
      (fun j _ r ih ↦ ?_) j
    have := hab j
    have := hba j
    omega
  -- telescope `(r₀ choose 2)` along the tail sums
  have htel : ((r 0).choose 2 : ℚ) =
      ∑ j ∈ range L, (((r j).choose 2 : ℚ) - (r (j + 1)).choose 2) := by
    rw [sum_range_sub', hrL]
    simp
  have hr0 : ∑ i ∈ range L, (a i - b i) = r 0 := by rw [range_eq_Ico, hr]
  rw [hr0]
  simp only [hr]
  push_cast
  rw [htel, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have h1 := hrle (j + 1)
  have h2 := hab j
  have h3 := hba j
  have h4 : a j - b j ≤ a j - a (j + 1) := by omega
  rw [htail j (mem_range.mp hj)]
  push_cast [Nat.cast_sub h1, Nat.cast_sub h3, Nat.cast_sub (h2.trans h3), Nat.cast_sub h4,
    Nat.cast_choose_two]
  ring

/-- **Hall coefficients with elementary subgroup, Macdonald's form.** If `λ / μ` is a vertical
strip of size `m`, then
`G^λ_{μ(1^m)}(p) = p ^ (n(λ) - n(μ) - m(m-1)/2) ∏ⱼ [λ'ⱼ - λ'ⱼ₊₁, λ'ⱼ - μ'ⱼ]_(p⁻¹)`, the product
over the columns `j` of `λ`, where `λ'ⱼ` and `μ'ⱼ` are the column lengths and
`n(λ) = ∑ᵢ (i - 1) λᵢ` is the sum of the row indices of the cells of `λ`. Otherwise the coefficient
vanishes, by `TauCeti.hallCoeff_columnClass_pos_iff`. -/
theorem hallCoeff_columnClass (hp : p.Prime) {A B : FinAbPGroupClass} {m : ℕ}
    (h : (ofPartition A.2).IsVerticalStrip (ofPartition B.2)) (hm : A.1 = B.1 + m) :
    (hallCoeff p A B (columnClass m) : ℚ) =
      (p : ℚ) ^ ((∑ c ∈ (ofPartition A.2).cells, c.1 : ℕ) -
          (∑ c ∈ (ofPartition B.2).cells, c.1 : ℕ) - (m.choose 2 : ℕ) : ℤ) *
        ∏ j ∈ range ((ofPartition A.2).rowLen 0),
          gaussianBinomial (p : ℚ)⁻¹
            ((ofPartition A.2).colLen j - (ofPartition A.2).colLen (j + 1))
            ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hab (j : ℕ) : (ofPartition A.2).colLen (j + 1) ≤ (ofPartition B.2).colLen j := by
    have hj := (interlacedBy_iff.mp (isVerticalStrip_iff_interlacedBy_transpose.mp h) j).1
    rwa [rowLen_transpose, rowLen_transpose] at hj
  have hG (n k : ℕ) : ((gaussianBinomial p n k : ℕ) : ℚ) = gaussianBinomial (p : ℚ) n k :=
    map_gaussianBinomial (Nat.castRingHom ℚ) p n k
  -- reciprocity `[n, k]_p = p ^ ((n - k) k) [n, k]_(p⁻¹)` in each factor
  have hrec (j : ℕ) : (p : ℚ) ^ (((ofPartition A.2).colLen j - (ofPartition A.2).colLen (j + 1) -
        ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j)) *
        ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j)) *
      gaussianBinomial (p : ℚ)⁻¹ ((ofPartition A.2).colLen j - (ofPartition A.2).colLen (j + 1))
        ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j) =
      gaussianBinomial (p : ℚ) ((ofPartition A.2).colLen j - (ofPartition A.2).colLen (j + 1))
        ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j) := by
    have h' := pow_mul_gaussianBinomial_inv (Units.mk0 (p : ℚ) hp0)
      ((ofPartition A.2).colLen j - (ofPartition A.2).colLen (j + 1) -
        ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j))
      ((ofPartition A.2).colLen j - (ofPartition B.2).colLen j)
    rwa [Units.val_inv_eq_inv_val, Units.val_mk0, Nat.sub_add_cancel (by have := hab j; omega)]
      at h'
  rw [hallCoeff_columnClass_eq_prod hp h hm,
    sum_cells_fst_eq_sum_range_choose _ (le_refl ((ofPartition A.2).rowLen 0)),
    sum_cells_fst_eq_sum_range_choose _ (rowLen_le_of_le h.le 0),
    ← sum_range_colLen_tsub_colLen h.le hm]
  push_cast [hG]
  rw [prod_congr rfl fun j _ ↦ by rw [← hrec j, ← mul_assoc, ← pow_add], prod_mul_distrib,
    prod_pow_eq_pow_sum, ← zpow_natCast]
  congr 2
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_natCast, cast_sum_exponent_eq _ (colLen_le_of_le h.le) hab]
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_natCast]

end TauCeti
