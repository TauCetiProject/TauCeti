/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.SpectralObject.Abutment
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Homology.SpectralObject.ModuleCat

/-!
# Dimensions along the filtration of the abutment of a spectral object

Let `X` be a spectral object indexed by `EInt` in the category of modules over a ring `R` with the
rank-nullity property (`HasRankNullity`), such as a division ring or `ℤ`. Its abutment `H^n(⊥ ≤ ⊤)`
in degree `n` is filtered by the pieces `F_q H^n`
(`CategoryTheory.Abelian.SpectralObject.abutmentFiltration`), whose graded pieces
`F_{q+1} H^n / F_q H^n` are the limit objects `E∞` of the spectral sequence
(`CategoryTheory.Abelian.SpectralObject.EInftyIsoCokernel`). When the abutment is finitely
generated over a Noetherian ring with the strong rank condition, `Module.finrank` is additive along
this filtration: if `F_a H^n = 0`, then `dim F_b H^n` is the sum of the dimensions of the graded
pieces `F_{q+1} H^n / F_q H^n` for `a ≤ q < b`
(`CategoryTheory.Abelian.SpectralObject.finrank_abutmentFiltration_eq_sum`), and if moreover
`F_b H^n` is the whole abutment, so is `dim H^n`
(`CategoryTheory.Abelian.SpectralObject.finrank_abutment_eq_sum`). Without any finiteness, the
same holds for `Module.rank` over a ring with the rank-nullity property
(`CategoryTheory.Abelian.SpectralObject.rank_abutmentFiltration_eq_sum`,
`CategoryTheory.Abelian.SpectralObject.rank_abutment_eq_sum`). When the starting stage `F_a H^m`
and the graded pieces for `a ≤ q < b` have finite rank (`Module.rank R _ < Cardinal.aleph0`),
`Module.finrank` is likewise additive along the filtration without assuming a Noetherian ring or
the strong rank condition
(`CategoryTheory.Abelian.SpectralObject.finrank_abutmentFiltration_eq_add_sum_Ico`,
`CategoryTheory.Abelian.SpectralObject.finrank_abutment_eq_sum_Ico`). Over a Noetherian ring, a
finitely generated abutment guarantees finite generation of all filtration pieces
(`CategoryTheory.Abelian.SpectralObject.finite_abutmentFiltration`).

For a convergent spectral sequence this is the numerical form of convergence: the dimension of
the abutment is the sum of the dimensions of the objects of total degree `n` on a late enough page.
For the spectral sequence of a finite filtration of a space this says that the dimension of the
singular homology of the space is the sum of the dimensions of the limit page in that degree
(`Monotone.finrank_singularHomology_eq_sum_finrank_filteredSpaceSpectralSequence_page_X`).

## Main results

* `CategoryTheory.Abelian.SpectralObject.rank_abutmentFiltration_eq_sum`,
  `CategoryTheory.Abelian.SpectralObject.rank_abutment_eq_sum`: rank additivity along a
  filtration without finiteness.
* `CategoryTheory.Abelian.SpectralObject.finite_abutmentFiltration`: over a Noetherian ring, every
  filtration piece is finitely generated when the abutment is.
* `CategoryTheory.Abelian.SpectralObject.finrank_abutmentFiltration_eq_sum`: the dimension of a
  piece of a filtration starting at zero is the sum of the dimensions of the graded pieces below
  it.
* `CategoryTheory.Abelian.SpectralObject.finrank_abutment_eq_sum`: the dimension of the abutment
  is the sum of the dimensions of the graded pieces of a finite filtration.
* `CategoryTheory.Abelian.SpectralObject.finrank_abutmentFiltration_eq_add_sum_Ico`: the `finrank`
  of a piece of a filtration is the `finrank` of an earlier piece plus the sum of the `finrank`s of
  the graded pieces between them, assuming finite rank of the starting piece and graded pieces.
* `CategoryTheory.Abelian.SpectralObject.finrank_abutment_eq_sum_Ico`: the `finrank` of the
  abutment is the sum of the `finrank`s of the graded pieces of a finite filtration, assuming finite
  rank of the graded pieces.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  §2.2, convergence of the spectral sequence of a filtered complex.
-/

public section

universe u v

namespace CategoryTheory.Abelian.SpectralObject

open Limits Module

variable {k : Type*} [Ring k] (X : SpectralObject (ModuleCat.{v} k) EInt)

section Rank

variable [HasRankNullity.{v} k]

/-- **Ranks along the filtration of the abutment.** If the `a`th piece `F_a H^n` of the filtration
of the abutment of `X` in degree `n` vanishes, then for `a ≤ b` the rank of `F_b H^n` is the sum,
over `a ≤ q < b`, of the ranks of the graded pieces `F_{q+1} H^n / F_q H^n`. Unlike
`CategoryTheory.Abelian.SpectralObject.finrank_abutmentFiltration_eq_sum`, no finiteness is
assumed. -/
theorem rank_abutmentFiltration_eq_sum {a b n : ℤ} (hab : a ≤ b)
    (ha : IsZero (X.abutmentFiltration a n)) :
    Module.rank k (X.abutmentFiltration b n) =
      ∑ q ∈ Finset.Ico a b,
        Module.rank k (cokernel (X.abutmentFiltrationMap q n) : ModuleCat k) := by
  induction b, hab using Int.leInduction with
  | base =>
    have := ModuleCat.subsingleton_of_isZero ha
    simp
  | succ b hab ih =>
    -- `F_b H^n ⟶ F_{b+1} H^n ⟶ F_{b+1} H^n / F_b H^n` is short exact.
    have hS : (ShortComplex.mk _ _ (cokernel.condition (X.abutmentFiltrationMap b n))).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    rw [hS.moduleCat_rank_eq_add, ← Finset.sum_Ico_add_eq_sum_Ico_add_one hab, ← ih]

/-- **The rank of the abutment of a finite filtration.** If the `a`th piece `F_a H^n` of the
filtration of the abutment of `X` in degree `n` vanishes and the `b`th piece is the whole abutment,
then for `a ≤ b` the rank of the abutment is the sum, over `a ≤ q < b`, of the ranks of the graded
pieces `F_{q+1} H^n / F_q H^n`. -/
theorem rank_abutment_eq_sum {a b n : ℤ} (hab : a ≤ b) (ha : IsZero (X.abutmentFiltration a n))
    (hb : IsIso (X.abutmentFiltrationι b n)) :
    Module.rank k (X.abutment n) =
      ∑ q ∈ Finset.Ico a b,
        Module.rank k (cokernel (X.abutmentFiltrationMap q n) : ModuleCat k) := by
  rw [← (asIso (X.abutmentFiltrationι b n)).toLinearEquiv.rank_eq,
    X.rank_abutmentFiltration_eq_sum hab ha]

end Rank

section Noetherian

variable [IsNoetherianRing k]

/-- The `q`th piece of the filtration of the abutment embeds into the abutment, so it is finitely
generated when the abutment is. -/
instance finite_abutmentFiltration (q n : ℤ) [Module.Finite k (X.abutment n)] :
    Module.Finite k (X.abutmentFiltration q n) :=
  Module.Finite.of_injective (X.abutmentFiltrationι q n).hom
    ((ModuleCat.mono_iff_injective _).1 inferInstance)

variable [StrongRankCondition k] [HasRankNullity.{v} k]

/-- **Dimensions along the filtration of the abutment.** If the abutment of `X` in degree `n` is
finitely generated and the `a`th piece `F_a H^n` of its filtration vanishes, then for `a ≤ b` the
dimension of `F_b H^n` is the sum, over `a ≤ q < b`, of the dimensions of the graded pieces
`F_{q+1} H^n / F_q H^n`. -/
theorem finrank_abutmentFiltration_eq_sum {a b n : ℤ} (hab : a ≤ b)
    (ha : IsZero (X.abutmentFiltration a n)) [Module.Finite k (X.abutment n)] :
    finrank k (X.abutmentFiltration b n) =
      ∑ q ∈ Finset.Ico a b, finrank k (cokernel (X.abutmentFiltrationMap q n) : ModuleCat k) := by
  -- Take `Cardinal.toNat` of the rank identity: `F_b H^n` has finite rank, hence so does each
  -- graded piece, its rank being one summand of that of `F_b H^n`.
  have h := X.rank_abutmentFiltration_eq_sum hab ha
  have hlt : Module.rank k (X.abutmentFiltration b n) < Cardinal.aleph0 := rank_lt_aleph0 _ _
  apply Nat.cast_injective (R := Cardinal.{v})
  rw [Nat.cast_sum, finrank_eq_rank, h]
  refine Finset.sum_congr rfl fun q hq ↦ (Cardinal.cast_toNat_of_lt_aleph0 ?_).symm
  exact (Finset.single_le_sum (fun _ _ ↦ zero_le) hq).trans_lt (h ▸ hlt)

/-- **The dimension of the abutment of a finite filtration.** If the abutment of `X` in degree `n`
is finitely generated, the `a`th piece `F_a H^n` of its filtration vanishes and the `b`th piece is
the whole abutment, then for `a ≤ b` the dimension of the abutment is the sum, over `a ≤ q < b`,
of the dimensions of the graded pieces `F_{q+1} H^n / F_q H^n`. -/
theorem finrank_abutment_eq_sum {a b n : ℤ} (hab : a ≤ b) (ha : IsZero (X.abutmentFiltration a n))
    (hb : IsIso (X.abutmentFiltrationι b n)) [Module.Finite k (X.abutment n)] :
    finrank k (X.abutment n) =
      ∑ q ∈ Finset.Ico a b, finrank k (cokernel (X.abutmentFiltrationMap q n) : ModuleCat k) := by
  rw [← (asIso (X.abutmentFiltrationι b n)).toLinearEquiv.finrank_eq,
    X.finrank_abutmentFiltration_eq_sum hab ha]

end Noetherian

section Finrank

variable {R : Type u} [Ring R] (X : SpectralObject (ModuleCat.{v} R) EInt) [HasRankNullity.{v} R]

/-- Over a ring satisfying rank--nullity, if `F_a H^m` and every graded piece
`F_{q+1} H^m / F_q H^m` for `a ≤ q < b` have finite rank (`Module.rank R _ < Cardinal.aleph0`),
then for any `a ≤ b` the `finrank` of `F_b H^m` is the `finrank` of `F_a H^m` plus the sum of the
`finrank`s of those graded pieces. -/
theorem finrank_abutmentFiltration_eq_add_sum_Ico
    {a b m : ℤ} (hab : a ≤ b)
    (ha : Module.rank R (X.abutmentFiltration a m) < Cardinal.aleph0)
    (hrank : ∀ q ∈ Finset.Ico a b,
      Module.rank R ↑(cokernel (X.abutmentFiltrationMap q m)) < Cardinal.aleph0) :
    finrank R (X.abutmentFiltration b m) =
      finrank R (X.abutmentFiltration a m) +
        ∑ q ∈ Finset.Ico a b, finrank R ↑(cokernel (X.abutmentFiltrationMap q m)) := by
  suffices h : Module.rank R (X.abutmentFiltration b m) < Cardinal.aleph0 ∧
      finrank R (X.abutmentFiltration b m) =
        finrank R (X.abutmentFiltration a m) +
          ∑ q ∈ Finset.Ico a b, finrank R ↑(cokernel (X.abutmentFiltrationMap q m)) from h.2
  induction b, hab using Int.leInduction with
  | base => simp [ha]
  | succ s has ih =>
    obtain ⟨hs_rank, hs_fin⟩ := ih fun q hq ↦
      hrank q (Finset.Ico_subset_Ico_right (Int.le_add_one le_rfl) hq)
    have hcs_rank : Module.rank R ↑(cokernel (X.abutmentFiltrationMap s m)) < Cardinal.aleph0 :=
      hrank s (Finset.mem_Ico.2 ⟨has, Int.lt_succ s⟩)
    have hcard :=
      (TauCeti.cokernelSequence_shortExact (X.abutmentFiltrationMap s m)).moduleCat_rank_eq_add
    rw [ShortComplex.cokernelSequence_X₁, ShortComplex.cokernelSequence_X₂,
      ShortComplex.cokernelSequence_X₃] at hcard
    refine ⟨?_, ?_⟩
    · rw [hcard]
      exact Cardinal.add_lt_aleph0 hs_rank hcs_rank
    · rw [← Finset.sum_Ico_add_eq_sum_Ico_add_one has, ← add_assoc, ← hs_fin]
      simp only [finrank, hcard, Cardinal.toNat_add hs_rank hcs_rank]

/-- **`finrank` of the abutment from its graded pieces.** Over a ring satisfying rank--nullity, if
the filtration of `X.abutment m` starts at `0` at `a`, reaches the whole abutment at `b`, and has
graded pieces of finite rank (`Module.rank R _ < Cardinal.aleph0`) for `a ≤ q < b`, then the
`finrank` of `X.abutment m` is the sum of the `finrank`s of those graded pieces. -/
theorem finrank_abutment_eq_sum_Ico
    {a b m : ℤ} (ha : IsZero (X.abutmentFiltration a m))
    [IsIso (X.abutmentFiltrationι b m)]
    (hrank : ∀ q ∈ Finset.Ico a b,
      Module.rank R ↑(cokernel (X.abutmentFiltrationMap q m)) < Cardinal.aleph0) :
    finrank R (X.abutment m) =
      ∑ q ∈ Finset.Ico a b, finrank R ↑(cokernel (X.abutmentFiltrationMap q m)) := by
  rw [← (asIso (X.abutmentFiltrationι b m)).toLinearEquiv.finrank_eq]
  rcases le_total a b with hab | hba
  · have := ModuleCat.subsingleton_of_isZero ha
    have ha_rank : Module.rank R (X.abutmentFiltration a m) < Cardinal.aleph0 := by
      rw [rank_subsingleton']
      exact Cardinal.aleph0_pos
    rw [X.finrank_abutmentFiltration_eq_add_sum_Ico hab ha_rank hrank,
      ModuleCat.finrank_eq_zero_of_isZero ha, zero_add]
  · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty,
      ModuleCat.finrank_eq_zero_of_isZero (X.isZero_abutmentFiltration_of_le hba ha)]

end Finrank

end CategoryTheory.Abelian.SpectralObject
