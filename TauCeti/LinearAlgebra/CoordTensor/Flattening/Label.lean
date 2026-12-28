/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.LinearAlgebra.CoordTensor.BlockFamily
public import TauCeti.LinearAlgebra.CoordTensor.Flattening.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.LinearAlgebra.Matrix.Rank.TwoErrors.Basic

/-!
# Flattenings of products of labels under two errors

On a finite set `S` of sites, the label `Δ_S(k)` is the diagonal tensor with one leg of dimension
`k` at each site of `S` and diagonal `1, …, 1` (`TauCeti.CoordTensor.diagonal`). Padded to a finite
set `T ⊇ S` of sites (`TauCeti.CoordTensor.pad`), labels generate the products of labels on `T`
under the Kronecker product (`TauCeti.CoordTensor.IsLabelProduct`).

Across a cut `A` of `T`, after deleting zero rows and columns and permuting, the flattening of a
label `Δ_S(k)` is the identity matrix `I_k` if `S` meets both sides of the cut, an all-ones column
of height `k` if `S` lies in `A`, and an all-ones row of length `k` otherwise. So the flattening of
a product of labels `Y` is, up to the same operations, `J ⊗ I_N`, with `J` an all-ones matrix of
some size `a × a'` and `N` the flattening rank of `Y` across `A`. The proof records only what it
uses, by induction on products of labels: the flattening of `Y` has `a a' ≥ 1` identity blocks of
size `N` with disjoint entries, the squared Frobenius norm of `Y` is `a a' N`
(`TauCeti.CoordTensor.sum_coeff_mul_sq`), and the flattening rank of `Y` is at most `N`
(`TauCeti.CoordTensor.flatRank_mul`). The blocks give the converse bound.

If `Y = Z + G + E` coordinatewise, with the coordinates of `Z` in `p ^ (-b) ℤ`, those of `G` in
`p ^ q ℤ` and `‖E‖_F ≤ ε ‖Y‖_F`, then one of these blocks carries at most `ε² N` of `‖E‖_F²`. The
bound of `Matrix.le_rank_of_add_add_eq_one_of_frobenius_norm_sq_le` for that block bounds the
flattening rank of `Z` from below (`Matrix.le_rank_of_add_add_eq_of_submatrix_eq_one`).

## Main definitions

* `TauCeti.CoordTensor.IsLabelProduct`: the products of labels on a finite set of sites. They are
  closed under padding (`TauCeti.CoordTensor.IsLabelProduct.pad`) and Kronecker powers
  (`TauCeti.CoordTensor.IsLabelProduct.npowRec`).

## Main results

* `TauCeti.CoordTensor.flatRank_diagonal_one`, `TauCeti.CoordTensor.flatRank_diagonal_one_eq_one`:
  the flattening rank of a label `Δ_S(k)` is `k` across a cut with sites of `S` on both sides, and
  `1` for `k ≠ 0` across a cut with `S` on one side.
* `TauCeti.CoordTensor.flatRank_pad_diagonal_one`,
  `TauCeti.CoordTensor.flatRank_pad_diagonal_one_eq_one`: the same for labels padded to `T ⊇ S`.
* `TauCeti.CoordTensor.IsLabelProduct.le_flatRank_of_add_add_eq`: if a product of labels `Y` is
  `Z + G + E` as above, then across every cut `A`, with `N` the flattening rank of `Y`,
  `rank_A Z ≥ (1 - ε²) N (q - log_p (1 + ε / √(1 - ε²))) / (q + b)`.

## References

* OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, Theorem 2.1 (p. 6), for
  `p = 2`; not peer reviewed.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti.CoordTensor

variable {X : Type*} [DecidableEq X] {T : Finset X}

/-- The products of labels on the finite set `T` of sites: the unit tensor, the label `Δ_S(k)` on
a nonempty `S ⊆ T` padded to `T` (the diagonal tensor with one leg of dimension `k` at each site
of `S` and diagonal `1, …, 1`), and the Kronecker products of two products of labels. -/
inductive IsLabelProduct {K : Type*} [Semiring K] : CoordTensor K T → Prop
  /-- The empty product of labels is the unit tensor. -/
  | one : IsLabelProduct 1
  /-- The label `Δ_S(k)` on a nonempty `S ⊆ T`, padded to `T`. -/
  | label {S : Finset X} (hS : S ⊆ T) (hne : S.Nonempty) (k : ℕ) :
      IsLabelProduct (pad hS (diagonal (fun _ => k) (1 : Fin k → K)))
  /-- The Kronecker product of two products of labels. -/
  | mul {Y Y' : CoordTensor K T} : IsLabelProduct Y → IsLabelProduct Y' → IsLabelProduct (Y * Y')

/-- Padding a product of labels on `S ⊆ T` gives a product of labels on `T`. -/
theorem IsLabelProduct.pad {K : Type*} [Semiring K] {S : Finset X} (h : S ⊆ T)
    {Y : CoordTensor K S} (hY : IsLabelProduct Y) : IsLabelProduct (pad h Y) := by
  induction hY with
  | one =>
    rw [pad_one]
    exact .one
  | @label S' hS' hne k =>
    rw [pad_pad]
    exact .label (hS'.trans h) hne k
  | mul _ _ ih ih' =>
    rw [pad_mul]
    exact ih.mul ih'

/-- The Kronecker powers `npowRec n Y` of a product of labels are products of labels. -/
theorem IsLabelProduct.npowRec {K : Type*} [Semiring K] {Y : CoordTensor K T}
    (hY : IsLabelProduct Y) (n : ℕ) : IsLabelProduct (npowRec n Y) := by
  induction n with
  | zero => exact .one
  | succ n ih => exact ih.mul hY

section Label

variable {ι K : Type*} [Fintype ι] {C : Finset ι} [DecidablePred (· ∈ C)]

/-- The index tuple `(j, …, j)` of the label `Δ_ι(k)`, whose format is `k` at every site. -/
private def constIndex (K : Type*) [Semiring K] {k : ℕ} (j : Fin k) (s : ι) :
    Fin ((diagonal (fun _ : ι => k) (1 : Fin k → K)).dim s) :=
  Fin.cast (congrFun (dim_diagonal _) s).symm j

@[simp]
private theorem val_constIndex [Semiring K] {k : ℕ} (j : Fin k) (s : ι) :
    (constIndex K j s : ℕ) = j :=
  Fin.val_cast ..

/-- If `ι` has sites on both sides of the cut `C`, the flattening of `Δ_ι(k)` across `C` is the
identity on the constant tuples. -/
private theorem submatrix_flattening_diagonal_of_cross [Semiring K] (k : ℕ) {a b : ι}
    (ha : a ∈ C) (hb : b ∉ C) :
    ((diagonal (fun _ : ι => k) (1 : Fin k → K)).flattening C).submatrix
      (fun i p => constIndex K i p.val) (fun j p => constIndex K j p.val) = 1 := by
  have : Nonempty ι := ⟨a⟩
  rw [submatrix_flattening _ C (constIndex K)]
  ext i j
  rw [Matrix.of_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    exact coeff_diagonal_of_forall_eq (j := i) 1 fun s => by simp
  · refine coeff_diagonal_eq_zero _ fun m hm => h (Fin.ext ?_)
    have hi := hm a
    have hj := hm b
    simp only [ha, hb, ite_true, ite_false, val_constIndex] at hi hj
    exact hi.trans hj.symm

/-- The flattening of `Δ_ι(k)` across any cut has the entry `1` at each constant tuple. -/
private theorem submatrix_flattening_diagonal_unit [Semiring K] [Nonempty ι] {k : ℕ}
    (j : Fin k) :
    ((diagonal (fun _ : ι => k) (1 : Fin k → K)).flattening C).submatrix
      (fun (_ : Unit) p => constIndex K j p.val) (fun (_ : Unit) p => constIndex K j p.val) =
        1 := by
  rw [submatrix_flattening _ C fun _ => constIndex K j]
  ext
  rw [Matrix.of_apply, Matrix.one_apply_eq]
  exact coeff_diagonal_of_forall_eq (j := j) 1 fun s => by simp

/-- **Flattening rank of a label across a cut that it crosses.** If the cut `C` contains a site and
misses another, the label `Δ_ι(k)`, the diagonal tensor with one leg of dimension `k` at every site
and diagonal `1, …, 1`, has flattening rank `k` across `C`. -/
theorem flatRank_diagonal_one [Semiring K] [StrongRankCondition K] (k : ℕ) {a b : ι}
    (ha : a ∈ C) (hb : b ∉ C) :
    (diagonal (fun _ : ι => k) (1 : Fin k → K)).flatRank C = k := by
  refine le_antisymm (flatRank_diagonal_le _) ?_
  have h := rank_submatrix_le_of_finite_width
    ((diagonal (fun _ : ι => k) (1 : Fin k → K)).flattening C)
    (fun i p => constIndex K i p.val) (fun j p => constIndex K j p.val)
  rwa [submatrix_flattening_diagonal_of_cross k ha hb, rank_one, Fintype.card_fin,
    ← flatRank_def] at h

/-- **Flattening rank of a label on one side of a cut.** If every site lies in the cut `C`, or none
does, the label `Δ_ι(k)` of level `k ≠ 0` on a nonempty `ι` has flattening rank `1` across `C`. -/
theorem flatRank_diagonal_one_eq_one [Semiring K] [StrongRankCondition K] [Nonempty ι] {k : ℕ}
    (hk : k ≠ 0) (hC : (∀ s, s ∈ C) ∨ ∀ s, s ∉ C) :
    (diagonal (fun _ : ι => k) (1 : Fin k → K)).flatRank C = 1 := by
  refine le_antisymm
    (hC.elim (flatRank_le_one_of_forall_mem _) (flatRank_le_one_of_forall_notMem _)) ?_
  obtain ⟨j⟩ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have h := rank_submatrix_le_of_finite_width
    ((diagonal (fun _ : ι => k) (1 : Fin k → K)).flattening C)
    (fun (_ : Unit) p => constIndex K j p.val) (fun (_ : Unit) p => constIndex K j p.val)
  rwa [submatrix_flattening_diagonal_unit, rank_one, Fintype.card_unit, ← flatRank_def] at h

variable {S : Finset X} {A : Finset T} [DecidablePred (· ∈ A)]

/-- If the cut `A` of `T` contains a site of `S ⊆ T` and misses another, the label `Δ_S(k)`, padded
to `T`, has flattening rank `k` across `A`. -/
theorem flatRank_pad_diagonal_one [Semiring K] [StrongRankCondition K] (hS : S ⊆ T) (k : ℕ)
    {a b : S} (ha : ⟨a, hS a.property⟩ ∈ A) (hb : ⟨b, hS b.property⟩ ∉ A) :
    (pad hS (diagonal (fun _ => k) (1 : Fin k → K))).flatRank A = k := by
  rw [flatRank_pad hS _ (C := Finset.univ.filter fun s : S => (⟨s, hS s.property⟩ : T) ∈ A)
    fun s => by simp]
  exact flatRank_diagonal_one k (a := a) (b := b) (by simpa using ha) (by simpa using hb)

/-- If all sites of a nonempty `S ⊆ T` lie in the cut `A` of `T`, or none does, the label `Δ_S(k)`
of level `k ≠ 0`, padded to `T`, has flattening rank `1` across `A`. -/
theorem flatRank_pad_diagonal_one_eq_one [Semiring K] [StrongRankCondition K] (hS : S ⊆ T)
    (hne : S.Nonempty) {k : ℕ} (hk : k ≠ 0)
    (hA : (∀ s : S, ⟨s, hS s.property⟩ ∈ A) ∨ ∀ s : S, ⟨s, hS s.property⟩ ∉ A) :
    (pad hS (diagonal (fun _ => k) (1 : Fin k → K))).flatRank A = 1 := by
  have : Nonempty S := hne.to_subtype
  rw [flatRank_pad hS _ (C := Finset.univ.filter fun s : S => (⟨s, hS s.property⟩ : T) ∈ A)
    fun s => by simp]
  exact flatRank_diagonal_one_eq_one hk (by simpa using hA)

end Label

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The flattening of `Y` across `A` has `|κ| ≥ 1` identity blocks of size `|ν|` with disjoint
entries, the squared Frobenius norm of `Y` is `|κ| |ν|`, and the flattening rank of `Y` across `A`
is at most `|ν|`. -/
private def HasIdentityBlocks (Y : CoordTensor ℝ ι) (A : Finset ι) : Prop :=
  ∃ (κ ν : Type) (_ : Fintype κ) (_ : Nonempty κ) (_ : Fintype ν) (_ : DecidableEq ν)
    (r : κ → ν → ∀ p : {p // p ∈ A}, Fin (Y.dim p))
    (c : κ → ν → ∀ p : {p // p ∉ A}, Fin (Y.dim p)),
    Function.Injective (fun x : κ × ν × ν => (r x.1 x.2.1, c x.1 x.2.2)) ∧
    (∀ k, (Y.flattening A).submatrix (r k) (c k) = 1) ∧
    ∑ x, Y.coeff x ^ 2 = Fintype.card κ * Fintype.card ν ∧ Y.flatRank A ≤ Fintype.card ν

/-- The unit tensor has one identity block of size `1`. -/
private theorem hasIdentityBlocks_one (A : Finset ι) : HasIdentityBlocks 1 A := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ _ _ => ⟨0, Nat.one_pos⟩, fun _ _ _ => ⟨0, Nat.one_pos⟩,
    Function.injective_of_subsingleton _, fun _ => ?_, ?_, by simp⟩
  · ext
    simp
  · simp

/-- Identity blocks multiply under the Kronecker product. -/
private theorem HasIdentityBlocks.mul {A : Finset ι} {s t : CoordTensor ℝ ι}
    (hs : HasIdentityBlocks s A) (ht : HasIdentityBlocks t A) : HasIdentityBlocks (s * t) A := by
  obtain ⟨κ, ν, _, _, _, _, r, c, hrc, hblk, hsq, hrk⟩ := hs
  obtain ⟨κ', ν', _, _, _, _, r', c', hrc', hblk', hsq', hrk'⟩ := ht
  refine ⟨κ × κ', ν × ν', inferInstance, inferInstance, inferInstance, inferInstance,
    fun k i p => finProdFinEquiv (r k.1 i.1 p, r' k.2 i.2 p),
    fun k j p => finProdFinEquiv (c k.1 j.1 p, c' k.2 j.2 p), ?_, fun k => ?_, ?_, ?_⟩
  · rintro ⟨⟨k, k'⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ ⟨⟨l, l'⟩, ⟨i₂, i₂'⟩, ⟨j₂, j₂'⟩⟩ h
    simp only [Prod.mk.injEq, funext_iff] at h
    have hr p := Prod.mk.inj (finProdFinEquiv.injective (h.1 p))
    have hc p := Prod.mk.inj (finProdFinEquiv.injective (h.2 p))
    have e := @hrc (k, i, j) (l, i₂, j₂)
      (Prod.ext (funext fun p => (hr p).1) (funext fun p => (hc p).1))
    have e' := @hrc' (k', i', j') (l', i₂', j₂')
      (Prod.ext (funext fun p => (hr p).2) (funext fun p => (hc p).2))
    simp only [Prod.mk.injEq] at e e'
    simp [e, e']
  · ext ⟨i, i'⟩ ⟨j, j'⟩
    rw [← one_kronecker_one, kroneckerMap_apply, ← hblk k.1, ← hblk' k.2]
    simp [flattening_mul, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv]
  · rw [sum_coeff_mul_sq, hsq, hsq', Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  · rw [flatRank_mul, Fintype.card_prod]
    exact Nat.mul_le_mul hrk hrk'

/-- Identity blocks of a tensor on `S` give identity blocks of the padded tensor on `T ⊇ S`. -/
private theorem HasIdentityBlocks.pad {S : Finset X} (h : S ⊆ T) {D : CoordTensor ℝ S}
    {C : Finset S} {A : Finset T} (hC : ∀ s : S, s ∈ C ↔ ⟨s, h s.property⟩ ∈ A)
    (hD : HasIdentityBlocks D C) : HasIdentityBlocks (pad h D) A := by
  obtain ⟨κ, ν, _, _, _, _, r, c, hrc, hblk, hsq, hrk⟩ := hD
  refine ⟨κ, ν, inferInstance, inferInstance, inferInstance, inferInstance,
    fun k i => (padSubtypeEquiv h D (· ∈ C) (· ∈ A) hC).symm (r k i),
    fun k j => (padSubtypeEquiv h D (· ∉ C) (· ∉ A) fun s => not_congr (hC s)).symm (c k j),
    fun x y hxy => hrc ?_, fun k => ?_, ?_, ?_⟩
  · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hxy ⊢
    exact hxy
  · rw [flattening_pad h D hC, submatrix_submatrix, ← hblk k]
    ext i j
    simp
  · simp only [coeff_pad]
    exact ((padEquiv h D).sum_comp fun y => D.coeff y ^ 2).trans hsq
  · rwa [flatRank_pad h D hC]

/-- A label `Δ_ι(k)` on a nonempty `ι` has squared Frobenius norm `k`. -/
private theorem sum_coeff_diagonal_one_sq [Nonempty ι] (k : ℕ) :
    ∑ x, (diagonal (fun _ : ι => k) (1 : Fin k → ℝ)).coeff x ^ 2 = k := by
  rw [← Fintype.sum_of_injective (constIndex ℝ) (fun i j h => Fin.ext ?_) (fun _ => (1 : ℝ)) _
    (fun x hx => ?_) fun j => ?_]
  · simp
  · simpa using congrArg Fin.val (congrFun h (Classical.arbitrary ι))
  · rw [coeff_diagonal_eq_zero _ fun j hj => hx ⟨j, funext fun s => Fin.ext ?_⟩,
      zero_pow two_ne_zero]
    rw [val_constIndex, hj s]
  · rw [coeff_diagonal_of_forall_eq 1 (val_constIndex j), Pi.one_apply, one_pow]

/-- If `ι` has sites on both sides of the cut `C`, the flattening of `Δ_ι(k)` across `C` has one
identity block of size `k`. -/
private theorem hasIdentityBlocks_diagonal_of_cross (k : ℕ) {C : Finset ι} {a b : ι}
    (ha : a ∈ C) (hb : b ∉ C) : HasIdentityBlocks (diagonal (fun _ => k) (1 : Fin k → ℝ)) C := by
  have : Nonempty ι := ⟨a⟩
  refine ⟨Unit, Fin k, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ i p => constIndex ℝ i p.val, fun _ j p => constIndex ℝ j p.val, ?_,
    fun _ => submatrix_flattening_diagonal_of_cross k ha hb,
    by rw [sum_coeff_diagonal_one_sq]; simp,
    (flatRank_diagonal_one k ha hb).le.trans_eq (Fintype.card_fin k).symm⟩
  rintro ⟨⟨⟩, i, j⟩ ⟨⟨⟩, i', j'⟩ hxy
  simp only [Prod.mk.injEq, funext_iff, Fin.ext_iff, val_constIndex] at hxy
  simp [Fin.ext_iff, hxy.1 ⟨a, ha⟩, hxy.2 ⟨b, hb⟩]

/-- If `ι` lies on one side of the cut `C` and `k ≠ 0`, the flattening of `Δ_ι(k)` across `C` has
`k` identity blocks of size `1`, its entries at the constant tuples. -/
private theorem hasIdentityBlocks_diagonal_of_side [Nonempty ι] {k : ℕ} (hk : k ≠ 0)
    {C : Finset ι} (hC : (∀ s, s ∈ C) ∨ ∀ s, s ∉ C) :
    HasIdentityBlocks (diagonal (fun _ => k) (1 : Fin k → ℝ)) C := by
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  refine ⟨Fin k, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    fun j _ p => constIndex ℝ j p.val, fun j _ p => constIndex ℝ j p.val, ?_,
    submatrix_flattening_diagonal_unit, by rw [sum_coeff_diagonal_one_sq]; simp,
    (flatRank_diagonal_one_eq_one hk hC).le.trans_eq Fintype.card_unit.symm⟩
  obtain ⟨s₀⟩ := ‹Nonempty ι›
  rintro ⟨j, ⟨⟩, ⟨⟩⟩ ⟨j', ⟨⟩, ⟨⟩⟩ h
  simp only [Prod.mk.injEq, funext_iff, Fin.ext_iff, val_constIndex] at h
  by_cases hs : s₀ ∈ C
  · simp [Fin.ext_iff, h.1 ⟨s₀, hs⟩]
  · simp [Fin.ext_iff, h.2 ⟨s₀, hs⟩]

/-- The flattening of a label across a cut has identity blocks: one of size `k` if there are sites
on both sides of the cut or `k = 0`, and `k` of size `1` otherwise. -/
private theorem hasIdentityBlocks_diagonal [Nonempty ι] (k : ℕ) (C : Finset ι) :
    HasIdentityBlocks (diagonal (fun _ => k) (1 : Fin k → ℝ)) C := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨Unit, Fin 0, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ i => i.elim0, fun _ j => j.elim0, fun x => x.2.1.elim0, fun _ => Subsingleton.elim _ _,
      by rw [sum_coeff_diagonal_one_sq]; simp,
      (flatRank_diagonal_le _).trans_eq (Fintype.card_fin 0).symm⟩
  by_cases hC : (∃ a, a ∈ C) ∧ ∃ b, b ∉ C
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := hC
    exact hasIdentityBlocks_diagonal_of_cross k ha hb
  · simp only [not_and_or, not_exists, not_not] at hC
    exact hasIdentityBlocks_diagonal_of_side hk hC.symm

/-- Every product of labels has identity blocks across every cut. -/
private theorem IsLabelProduct.hasIdentityBlocks {Y : CoordTensor ℝ T} (hY : IsLabelProduct Y)
    (A : Finset T) : HasIdentityBlocks Y A := by
  induction hY with
  | one => exact hasIdentityBlocks_one A
  | @label S hS hne k =>
    have : Nonempty S := hne.to_subtype
    exact (hasIdentityBlocks_diagonal k _).pad hS
      (C := Finset.univ.filter fun s : S => (⟨s, hS s.property⟩ : T) ∈ A) fun s => by simp
  | mul _ _ ih ih' => exact ih.mul ih'

end Blocks

/-- **Flattenings of products of labels under two errors.** Let `p > 1`, `b` and `q` be natural
numbers, and write a product of labels `Y` coordinatewise as `Z + G + E`, with the coordinates of
`Z` in `p ^ (-b) ℤ` and those of `G` in `p ^ q ℤ`. If `‖E‖_F² ≤ ε² ‖Y‖_F²` with `ε ≥ 0`, then
across every cut `A`, with `N` the flattening rank of `Y` across `A`, the flattening rank of `Z`
across `A` is at least `(1 - ε²) N (q - log_p (1 + ε / √(1 - ε²))) / (q + b)`. For `ε ≥ 1` the
bound is at most zero, as `√(1 - ε²) = 0` in Mathlib. -/
theorem IsLabelProduct.le_flatRank_of_add_add_eq {Y : CoordTensor ℝ T} (hY : IsLabelProduct Y)
    (A : Finset T) {p b q : ℕ} (hp : 1 < p) {Z G E : (∀ s, Fin (Y.dim s)) → ℝ}
    (hsum : Z + G + E = Y.coeff) (hZ : ∀ x, ∃ k : ℤ, Z x = k / (p : ℝ) ^ b)
    (hG : ∀ x, ∃ k : ℤ, G x = (p : ℝ) ^ q * k) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∑ x, E x ^ 2 ≤ ε ^ 2 * ∑ x, Y.coeff x ^ 2) :
    (1 - ε ^ 2) * Y.flatRank A * (q - Real.logb p (1 + ε / √(1 - ε ^ 2))) / (q + b) ≤
      (⟨Y.dim, Z⟩ : CoordTensor ℝ T).flatRank A := by
  obtain ⟨κ, ν, _, _, _, _, r, c, hrc, hblk, hsq, hrk⟩ := hY.hasIdentityBlocks A
  -- The flattening rank of `Y` is the size `|ν|` of its identity blocks.
  have hN : Y.flatRank A = Fintype.card ν := by
    refine le_antisymm hrk ?_
    obtain ⟨k⟩ := ‹Nonempty κ›
    rw [flatRank_def, ← rank_one (R := ℝ) (n := ν), ← hblk k]
    exact rank_submatrix_le_of_finite_width _ _ _
  -- The squared Frobenius norm of the flattening of `E` is the sum of the squares of `E`.
  have hEnorm : ‖(⟨Y.dim, E⟩ : CoordTensor ℝ T).flattening A‖ ^ 2 = ∑ x, E x ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq, ← Fintype.sum_prod_type',
      ← (Equiv.piEquivPiSubtypeProd (· ∈ A) fun p => Fin (Y.dim p)).symm.sum_comp]
    simp
  rw [hN, flatRank_def]
  refine le_rank_of_add_add_eq_of_submatrix_eq_one hp (Y := Y.flattening A)
    (G := (⟨Y.dim, G⟩ : CoordTensor ℝ T).flattening A)
    (E := (⟨Y.dim, E⟩ : CoordTensor ℝ T).flattening A) ?_
    (fun _ _ => by rw [flattening_apply]; exact hZ _)
    (fun _ _ => by rw [flattening_apply]; exact hG _)
    r c hrc hblk hε ?_
  · ext x y
    simp only [Matrix.add_apply, flattening_apply, ← hsum, Pi.add_apply]
  · rw [hEnorm, ← hsq]
    exact hE

end TauCeti.CoordTensor
