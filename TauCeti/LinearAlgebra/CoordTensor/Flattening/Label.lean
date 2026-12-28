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
import TauCeti.LinearAlgebra.Matrix.Rank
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
  the flattening rank of a label `Δ_S(k)` is `k` across a cut with sites of `S` on both sides, and `1`
  for `k ≠ 0` across a cut with `S` on one side. `TauCeti.CoordTensor.flatRank_pad_diagonal_one` and
  `TauCeti.CoordTensor.flatRank_pad_diagonal_one_eq_one` are the same for labels padded to `T ⊇ S`.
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

/-- The label `Δ_ι(k)` on all of `ι`, in the explicit form of
`TauCeti.CoordTensor.diagonal_def`, whose format is `k` at every site by definition. -/
private abbrev labelTensor (K : Type*) [Semiring K] (k : ℕ) : CoordTensor K ι :=
  ⟨fun _ => k, ∑ j : Fin k, fun x => if ∀ s, (x s : ℕ) = (j : ℕ) then (1 : Fin k → K) j else 0⟩

/-- The coordinates of a label are `1` at the constant tuples and `0` elsewhere. -/
private theorem coeff_labelTensor [Semiring K] {k : ℕ} (t : ι) (x : ι → Fin k) :
    (labelTensor K k).coeff x = if ∀ s, x s = x t then 1 else 0 := by
  simp only [Finset.sum_apply, Pi.one_apply]
  rw [Fintype.sum_eq_single (x t) fun j hj =>
    ite_eq_right_iff.2 fun h => absurd (Fin.ext (h t)).symm hj]
  simp [Fin.val_inj]

/-- The coordinate of a label at the tuple whose index is `i` on the sites of `C` and `j`
elsewhere, read through the flattening across `C`. -/
private theorem flattening_labelTensor_apply [Semiring K] {k : ℕ} (t : ι) (i j : Fin k) :
    (labelTensor K k).flattening C (fun _ => i) (fun _ => j) =
      if ∀ s, (if s ∈ C then i else j) = if t ∈ C then i else j then 1 else 0 := by
  have hglue (s : ι) : (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => Fin k).symm
      ((fun _ => i), (fun _ => j)) s = if s ∈ C then i else j := by
    by_cases hs : s ∈ C <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hs]
  rw [flattening_apply, coeff_labelTensor t]
  simp only [hglue]

/-- If the cut `C` meets both sides of `ι`, the flattening of `Δ_ι(k)` across `C` is the identity
on the constant tuples. -/
private theorem submatrix_flattening_labelTensor_of_cross [Semiring K] (k : ℕ) {a b : ι}
    (ha : a ∈ C) (hb : b ∉ C) :
    ((labelTensor K k).flattening C).submatrix (fun (i : Fin k) _ => i) (fun (j : Fin k) _ => j) =
      1 := by
  ext i j
  rw [submatrix_apply, flattening_labelTensor_apply a, Matrix.one_apply]
  simp only [ha, ite_true]
  refine if_congr ⟨fun h => ?_, fun h s => ?_⟩ rfl rfl
  · simpa [hb] using (h b).symm
  · subst h
    split_ifs <;> rfl

/-- The flattening of `Δ_ι(k)` across any cut has the entry `1` at each constant tuple. -/
private theorem submatrix_flattening_labelTensor_unit [Semiring K] [Nonempty ι] {k : ℕ}
    (j : Fin k) : ((labelTensor K k).flattening C).submatrix
      (fun (_ : Unit) _ => j) (fun (_ : Unit) _ => j) = 1 := by
  obtain ⟨s₀⟩ := ‹Nonempty ι›
  ext ⟨⟩ ⟨⟩
  rw [submatrix_apply, flattening_labelTensor_apply s₀]
  simp

/-- **Flattening rank of a label across a cut that it crosses.** If the cut `C` contains a site and
misses another, the label `Δ_ι(k)`, the diagonal tensor with one leg of dimension `k` at every site
and diagonal `1, …, 1`, has flattening rank `k` across `C`. -/
theorem flatRank_diagonal_one [Semiring K] [StrongRankCondition K] (k : ℕ) {a b : ι}
    (ha : a ∈ C) (hb : b ∉ C) :
    (diagonal (fun _ : ι => k) (1 : Fin k → K)).flatRank C = k := by
  refine le_antisymm (flatRank_diagonal_le _) ?_
  rw [diagonal_def]
  have h := rank_submatrix_le_of_finite_width ((labelTensor K k).flattening C)
    (fun (i : Fin k) _ => i) (fun (j : Fin k) _ => j)
  rwa [submatrix_flattening_labelTensor_of_cross k ha hb, rank_one, Fintype.card_fin,
    ← flatRank_def] at h

/-- **Flattening rank of a label on one side of a cut.** If every site lies in the cut `C`, or none
does, the label `Δ_ι(k)` of level `k ≠ 0` on a nonempty `ι` has flattening rank `1` across `C`. -/
theorem flatRank_diagonal_one_eq_one [Semiring K] [StrongRankCondition K] [Nonempty ι] {k : ℕ}
    (hk : k ≠ 0) (hC : (∀ s, s ∈ C) ∨ ∀ s, s ∉ C) :
    (diagonal (fun _ : ι => k) (1 : Fin k → K)).flatRank C = 1 := by
  refine le_antisymm
    (hC.elim (flatRank_le_one_of_forall_mem _) (flatRank_le_one_of_forall_notMem _)) ?_
  obtain ⟨j⟩ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  rw [diagonal_def]
  have h := rank_submatrix_le_of_finite_width ((labelTensor K k).flattening C)
    (fun (_ : Unit) _ => j) (fun (_ : Unit) _ => j)
  rwa [submatrix_flattening_labelTensor_unit, rank_one, Fintype.card_unit,
    ← flatRank_def] at h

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
private theorem sum_coeff_labelTensor_sq [Nonempty ι] (k : ℕ) :
    ∑ x, (labelTensor (ι := ι) ℝ k).coeff x ^ 2 = k := by
  obtain ⟨s₀⟩ := ‹Nonempty ι›
  have himage : (Finset.univ.filter fun x : ι → Fin k => ∀ s, x s = x s₀) =
      Finset.univ.image fun j _ => j := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨x s₀, funext fun s => (h s).symm⟩, fun ⟨j, hj⟩ s => by simp [← hj]⟩
  calc ∑ x, (labelTensor (ι := ι) ℝ k).coeff x ^ 2
      = ∑ x : ι → Fin k, if ∀ s, x s = x s₀ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun x _ => by rw [coeff_labelTensor s₀ x]; split_ifs <;> simp
    _ = k := by
      rw [Finset.sum_boole, himage, Finset.card_image_of_injective _ fun j j' h => congrFun h s₀,
        Finset.card_univ, Fintype.card_fin]

/-- If the cut `C` meets both sides of `ι`, the flattening of `Δ_ι(k)` across `C` has one identity
block of size `k`. -/
private theorem hasIdentityBlocks_diagonal_of_cross (k : ℕ) {C : Finset ι} {a b : ι}
    (ha : a ∈ C) (hb : b ∉ C) : HasIdentityBlocks (diagonal (fun _ => k) (1 : Fin k → ℝ)) C := by
  have : Nonempty ι := ⟨a⟩
  have hrk := (flatRank_diagonal_one (K := ℝ) k ha hb).le
  rw [diagonal_def] at hrk ⊢
  refine ⟨Unit, Fin k, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ i _ => i, fun _ j _ => j, ?_,
    fun _ => submatrix_flattening_labelTensor_of_cross k ha hb,
    by rw [sum_coeff_labelTensor_sq]; simp, by simpa using hrk⟩
  rintro ⟨⟨⟩, i, j⟩ ⟨⟨⟩, i', j'⟩ hxy
  dsimp only at hxy
  simp only [Prod.mk.injEq, funext_iff] at hxy
  simp [hxy.1 ⟨a, ha⟩, hxy.2 ⟨b, hb⟩]

/-- If `ι` lies on one side of the cut `C` and `k ≠ 0`, the flattening of `Δ_ι(k)` across `C` has
`k` identity blocks of size `1`, its entries at the constant tuples. -/
private theorem hasIdentityBlocks_diagonal_of_side [Nonempty ι] {k : ℕ} (hk : k ≠ 0)
    {C : Finset ι} (hC : (∀ s, s ∈ C) ∨ ∀ s, s ∉ C) :
    HasIdentityBlocks (diagonal (fun _ => k) (1 : Fin k → ℝ)) C := by
  have hrk := (flatRank_diagonal_one_eq_one (K := ℝ) hk hC).le
  rw [diagonal_def] at hrk ⊢
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  refine ⟨Fin k, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    fun j _ _ => j, fun j _ _ => j, ?_, submatrix_flattening_labelTensor_unit,
    by rw [sum_coeff_labelTensor_sq]; simp, by simpa using hrk⟩
  obtain ⟨s₀⟩ := ‹Nonempty ι›
  rintro ⟨j, ⟨⟩, ⟨⟩⟩ ⟨j', ⟨⟩, ⟨⟩⟩ h
  dsimp only at h
  simp only [Prod.mk.injEq, funext_iff] at h
  by_cases hs : s₀ ∈ C
  · simp [h.1 ⟨s₀, hs⟩]
  · simp [h.2 ⟨s₀, hs⟩]

/-- The flattening of a label across a cut has identity blocks: one of size `k` if the cut
meets both sides or `k = 0`, and `k` of size `1` otherwise. -/
private theorem hasIdentityBlocks_diagonal [Nonempty ι] (k : ℕ) (C : Finset ι) :
    HasIdentityBlocks (diagonal (fun _ => k) (1 : Fin k → ℝ)) C := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hrk := flatRank_diagonal_le (d := fun _ => 0) (S := C) (1 : Fin 0 → ℝ)
    rw [diagonal_def] at hrk ⊢
    exact ⟨Unit, Fin 0, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ i _ => i, fun _ j _ => j, fun x => x.2.1.elim0, fun _ => Subsingleton.elim _ _,
      by rw [sum_coeff_labelTensor_sq]; simp, by simp⟩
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
