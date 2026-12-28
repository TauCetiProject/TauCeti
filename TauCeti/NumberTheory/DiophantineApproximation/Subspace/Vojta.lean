/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.GeneralProd

import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Theorem
import TauCeti.NumberTheory.Height.Northcott

/-!
# The Subspace Theorem for forms in general position

For a number field `K` and `n ≥ 2`, Vojta's Subspace Theorem covers the nonzero points
`x ∈ Kⁿ` satisfying `generalProd Sinf Sfin w B L x ≤ C * mulHeight x ^ (-n - ε)` by finitely
many proper `K`-subspaces, for any real `C` and `ε > 0`.

At each chosen infinite or finite place the linear forms must be in general position.
Their number can vary from place to place. In particular, when there are more forms than
variables, the inequality can use all the forms at once without choosing a basis in advance.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Theorem 7.2.9.
* P. Vojta, *Diophantine approximations and value distribution theory*, Lecture Notes in Math.
  1239 (1987).
-/

public section

open Finset Height Module _root_.NumberField

namespace TauCeti.NumberField

variable {K F ι κ : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  [Fintype ι] [Nontrivial ι]

-- Reduce to finitely many independent systems. At large heights, half the excess exponent
-- absorbs both the comparison constant and C. Projective Northcott covers the remaining
-- points by finitely many lines.
/-- **The Subspace Theorem for forms in general position.** At each chosen infinite or finite
place `v` of `K`, let `w v` be an absolute value of `F` lying over `v` and let the forms indexed
by `B v` be in general position. For any real `C` and `ε > 0`, finitely many proper subspaces of
`ι → K` contain the nonzero points with general approximation product at most
`C * mulHeight x ^ (-card ι - ε)`. -/
theorem exists_finset_submodule_of_generalProd_le
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (B : AbsoluteValue K ℝ → Finset κ) (L : AbsoluteValue K ℝ → κ → Dual F (ι → F))
    (hLInf : ∀ v ∈ Sinf, Dual.IsGeneralPosition fun k : B v.val ↦ L v.val k)
    (hLFin : ∀ v ∈ Sfin, Dual.IsGeneralPosition fun k : B v.val ↦ L v.val k)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        generalProd Sinf Sfin w B L x ≤ C * mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  obtain ⟨T, C₀, hC₀, hT, hcompare⟩ :=
    exists_finset_forall_approxProd_le_mul_generalProd hwInf hwFin hLInf hLFin
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsystem (L' : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (hL' : L' ∈ T) :=
    exists_finset_submodule_of_approxProd_le_extension Sinf Sfin w hwInf hwFin L'
      (hT L' hL').1 (hT L' hL').2 hhalf
  choose! U hU hcover using hsystem
  -- At height at least `Q`, the combined factor costs at most half the excess exponent.
  let Q := (C₀ * max C 0) ^ (ε / 2)⁻¹
  obtain ⟨V, hV, hsmall⟩ :=
    Real.exists_finset_finrank_eq_one_forall_exists_mem_of_mulHeight_le (K := K) (ι := ι) Q
  refine ⟨V ∪ T.biUnion U, ?_, fun x hx hgeneral ↦ ?_⟩
  · simp only [forall_mem_union, mem_biUnion, forall_exists_index, and_imp]
    refine ⟨fun W hW ↦ (Submodule.lt_top_of_finrank_lt_finrank ?_).ne, fun W L' hL' ↦ hU L' hL' W⟩
    rw [hV W hW, Module.finrank_fintype_fun_eq_card]
    exact Fintype.one_lt_card
  by_cases hQ : mulHeight x ≤ Q
  · obtain ⟨W, hW, hxW⟩ := hsmall x hx hQ
    exact ⟨W, mem_union_left _ hW, hxW⟩
  have hCx : C₀ * C ≤ mulHeight x ^ (ε / 2) := by
    refine (mul_le_mul_of_nonneg_left (le_max_left C 0) hC₀.le).trans ?_
    exact (Real.rpow_inv_le_iff_of_pos (by positivity) (mulHeight_pos x).le hhalf).mp
      (le_of_not_ge hQ)
  obtain ⟨L', hL', happrox⟩ := hcompare x hx
  have hlarge : approxProd Sinf Sfin w L' x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε / 2) :=
    calc
      _ ≤ C₀ * generalProd Sinf Sfin w B L x := happrox
      _ ≤ C₀ * C * mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hgeneral hC₀.le
      _ ≤ mulHeight x ^ (ε / 2) * mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) :=
        mul_le_mul_of_nonneg_right hCx (Real.rpow_nonneg (mulHeight_pos x).le _)
      _ = _ := by
        rw [← Real.rpow_add (mulHeight_pos x)]
        congr 1
        ring
  obtain ⟨W, hW, hxW⟩ := hcover L' hL' x hx hlarge
  exact ⟨W, mem_union_right _ (mem_biUnion.mpr ⟨L', hL', hW⟩), hxW⟩

/-- The solutions of the general-position Subspace Theorem lie in a finite union of proper
subspaces. -/
theorem exists_finset_submodule_setOf_generalProd_le_subset
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (B : AbsoluteValue K ℝ → Finset κ) (L : AbsoluteValue K ℝ → κ → Dual F (ι → F))
    (hLInf : ∀ v ∈ Sinf, Dual.IsGeneralPosition fun k : B v.val ↦ L v.val k)
    (hLFin : ∀ v ∈ Sfin, Dual.IsGeneralPosition fun k : B v.val ↦ L v.val k)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧
        generalProd Sinf Sfin w B L x ≤ C * mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)} ⊆
      ⋃ W ∈ T, (W : Set (ι → K)) := by
  obtain ⟨T, hT, hcover⟩ :=
    exists_finset_submodule_of_generalProd_le Sinf Sfin w hwInf hwFin B L hLInf hLFin C hε
  refine ⟨T, hT, fun x ⟨hx, hgeneral⟩ ↦ ?_⟩
  obtain ⟨W, hW, hxW⟩ := hcover x hx hgeneral
  exact Set.mem_biUnion hW hxW

end TauCeti.NumberField
