/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.SpecialFunctions.Hat
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Interval
import TauCeti.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The hierarchical basis of sparse grids

For a level vector `l : Fin d → ℕ` and an index vector `i : Fin d → ℕ`, the tensor-product hat
function is `φ_{l,i}(x) = ∏ⱼ φ(2^{lⱼ} xⱼ − iⱼ)`, where `φ` is the hat function
`TauCeti.hatFunction`. It is the piecewise multilinear nodal function of the grid point
`x_{l,i} = (iⱼ 2^{-lⱼ})ⱼ` on the grid of mesh widths `2^{-lⱼ}`: it is `1` there and vanishes at
all other points of that grid. The hierarchical increment `W_l` is spanned by the `φ_{l,i}` whose
indices `iⱼ < 2^{lⱼ}` are all odd; these belong to the grid points of level `l` in the open unit
cube that are in no coarser grid. For levels `lⱼ ≥ 1` the increment has dimension
`2^{|l|₁ − d}`.

## Main definitions

* `TauCeti.tensorHat l i`: the tensor-product hat function `φ_{l,i}`.
* `TauCeti.hierarchicalIndices l`: the index set `I_l` of odd `i` with `iⱼ < 2^{lⱼ}`.
* `TauCeti.incrementSpace l`: the hierarchical increment `W_l`.

## Main results

* `TauCeti.tensorHat_natCast_div_two_pow`: `φ_{l,i}(x_{l,i'})` is `1` if `i = i'` and `0`
  otherwise.
* `TauCeti.linearIndependent_tensorHat`: for a fixed level, the functions `φ_{l,i}`, over all
  index vectors `i`, are linearly independent.
* `TauCeti.tensorHat_natCast_div_two_pow_eq_zero`: `φ_{l',i'}(x_{l,i}) = 0` if `l'ⱼ > lⱼ` and
  `i'ⱼ` is odd for some `j`.
* `TauCeti.linearIndependent_tensorHat_hierarchical`: the hierarchical hat functions of all levels
  together are linearly independent.
* `TauCeti.card_hierarchicalIndices`: `#I_l = ∏ⱼ 2^{lⱼ} / 2`.
* `TauCeti.finrank_incrementSpace`: `dim W_l = 2^{|l|₁ − d}` if all `lⱼ ≥ 1`.
* `TauCeti.incrementSpace_eq_bot`: `W_l = 0` if some `lⱼ = 0`.
* `TauCeti.iSupIndep_incrementSpace` shows that the increments form a direct sum.

## References

* H.-J. Bungartz, M. Griebel, *Sparse grids*, Acta Numerica 13 (2004), 147–269, §3:
  (3.7)–(3.9), p. 156, (3.11) and (3.13), p. 157, and (3.20), p. 158.
-/

public section

open Finset Module

namespace TauCeti

variable {d : ℕ}

/-- The tensor-product hat function `φ_{l,i}(x) = ∏ⱼ φ(2^{lⱼ} xⱼ − iⱼ)` of level `l` and index
`i`, where `φ` is the hat function `hatFunction`. -/
noncomputable def tensorHat (l i : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ j, hatFunction ((2 : ℝ) ^ l j * x j - i j)

/-- The defining formula of the tensor-product hat function. -/
theorem tensorHat_def (l i : Fin d → ℕ) (x : Fin d → ℝ) :
    tensorHat l i x = ∏ j, hatFunction ((2 : ℝ) ^ l j * x j - i j) := (rfl)

/-- The tensor-product hat function `φ_{l,i}` is the nodal function of the grid point
`x_{l,i} = (iⱼ 2^{-lⱼ})ⱼ` among the grid points of level `l`: it is `1` at `x_{l,i}` and `0` at
`x_{l,i'}` for `i' ≠ i`. -/
@[simp]
theorem tensorHat_natCast_div_two_pow [DecidableEq (Fin d → ℕ)] (l i i' : Fin d → ℕ) :
    tensorHat l i (fun j ↦ (i' j : ℝ) / 2 ^ l j) = if i = i' then 1 else 0 := by
  have hval (j : Fin d) :
      (2 : ℝ) ^ l j * ((i' j : ℝ) / 2 ^ l j) - i j = ((i' j - i j : ℤ) : ℝ) := by
    rw [mul_div_cancel₀ _ (by positivity)]
    push_cast
    rfl
  simp only [tensorHat_def, hval]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ j)
      (hatFunction_intCast_eq_zero (sub_ne_zero.mpr (by exact_mod_cast hj.symm)))

/-- For a fixed level `l`, the tensor-product hat functions `φ_{l,i}`, over all index vectors
`i`, are linearly independent: evaluation at the grid point `x_{l,i}` isolates the coefficient
of `φ_{l,i}`. -/
theorem linearIndependent_tensorHat (l : Fin d → ℕ) :
    LinearIndependent ℝ (tensorHat l : (Fin d → ℕ) → (Fin d → ℝ) → ℝ) := by
  classical
  refine LinearIndependent.of_pairwise_dual_eq_zero_one _
    (fun i ↦ LinearMap.proj (fun j ↦ (i j : ℝ) / 2 ^ l j)) ?_ ?_
  · intro i i' h
    simp [h.symm]
  · intro i
    simp

/-- The index set `I_l` of the hierarchical increment of level `l`: the index vectors `i` with
`iⱼ < 2^{lⱼ}` and `iⱼ` odd for all `j`. -/
def hierarchicalIndices (l : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun j ↦ (range (2 ^ l j)).filter Odd

/-- The defining formula of the index set `I_l`. -/
theorem hierarchicalIndices_def (l : Fin d → ℕ) :
    hierarchicalIndices l = Fintype.piFinset fun j ↦ (range (2 ^ l j)).filter Odd := (rfl)

/-- An index vector is in `I_l` if and only if every `iⱼ` is odd and less than `2^{lⱼ}`. -/
@[simp]
theorem mem_hierarchicalIndices {l i : Fin d → ℕ} :
    i ∈ hierarchicalIndices l ↔ ∀ j, i j < 2 ^ l j ∧ Odd (i j) := by
  simp [hierarchicalIndices_def]

/-- The indices in `I_l` belong to grid points in the open unit cube: `0 < iⱼ < 2^{lⱼ}`. -/
theorem mem_Ioo_of_mem_hierarchicalIndices {l i : Fin d → ℕ} (hi : i ∈ hierarchicalIndices l)
    (j : Fin d) : i j ∈ Set.Ioo 0 (2 ^ l j) :=
  have h := mem_hierarchicalIndices.1 hi j
  ⟨h.2.pos, h.1⟩

/-- The index set `I_l` has `∏ⱼ 2^{lⱼ} / 2` elements, with the division of natural numbers: no
element if some `lⱼ = 0`. -/
@[simp]
theorem card_hierarchicalIndices (l : Fin d → ℕ) :
    #(hierarchicalIndices l) = ∏ j, 2 ^ l j / 2 := by
  rw [hierarchicalIndices_def, Fintype.card_piFinset]
  exact prod_congr rfl fun j _ ↦ Nat.card_filter_odd_range _

/-- If some level is zero, the hierarchical index set is empty. -/
theorem hierarchicalIndices_eq_empty {l : Fin d → ℕ} {j : Fin d} (hj : l j = 0) :
    hierarchicalIndices l = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := mem_hierarchicalIndices.mp hi j
  simp only [hj, pow_zero, Nat.lt_one_iff] at h
  obtain ⟨h0, hodd⟩ := h
  simp [h0] at hodd

/-- The hierarchical increment `W_l` of level `l`: the span of the tensor-product hat functions
`φ_{l,i}` with `i` in the index set `I_l`. -/
noncomputable def incrementSpace (l : Fin d → ℕ) : Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  Submodule.span ℝ (tensorHat l '' (hierarchicalIndices l : Set (Fin d → ℕ)))

/-- The defining formula of the hierarchical increment. -/
theorem incrementSpace_def (l : Fin d → ℕ) : incrementSpace l =
    Submodule.span ℝ (tensorHat l '' (hierarchicalIndices l : Set (Fin d → ℕ))) := (rfl)

/-- The tensor-product hat functions with index in `I_l` are in the hierarchical increment
`W_l`. -/
theorem tensorHat_mem_incrementSpace {l i : Fin d → ℕ} (hi : i ∈ hierarchicalIndices l) :
    tensorHat l i ∈ incrementSpace l :=
  Submodule.subset_span (Set.mem_image_of_mem _ hi)

/-- An increment is contained in a submodule exactly when all its generators belong to it. -/
theorem incrementSpace_le_iff {l : Fin d → ℕ} {S : Submodule ℝ ((Fin d → ℝ) → ℝ)} :
    incrementSpace l ≤ S ↔ ∀ i ∈ hierarchicalIndices l, tensorHat l i ∈ S := by
  simp [incrementSpace_def, Submodule.span_le, Set.subset_def]

/-- A function belongs to an increment exactly when it is a linear combination of its hats. -/
theorem mem_incrementSpace_iff {l : Fin d → ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ incrementSpace l ↔
      ∃ c : hierarchicalIndices l → ℝ, ∑ i, c i • tensorHat l i = f := by
  rw [incrementSpace_def]
  exact Submodule.mem_span_image_finset_iff_exists_fun ℝ

/-- The hierarchical increment `W_l` has dimension `#I_l = ∏ⱼ 2^{lⱼ} / 2`, with the division of
natural numbers, for every level vector `l`. -/
theorem finrank_incrementSpace_eq_prod (l : Fin d → ℕ) :
    finrank ℝ (incrementSpace l) = ∏ j, 2 ^ l j / 2 := by
  have hli : LinearIndependent ℝ
      fun i : (hierarchicalIndices l : Set (Fin d → ℕ)) ↦ tensorHat l i :=
    (linearIndependent_tensorHat l).comp _ Subtype.val_injective
  rw [incrementSpace_def, Set.image_eq_range, finrank_span_eq_card hli]
  simp

/-- **The dimension of a hierarchical increment**: if all levels `lⱼ` are at least `1`, then
`W_l` has dimension `2^{|l|₁ − d}`. -/
theorem finrank_incrementSpace (l : Fin d → ℕ) (hl : ∀ j, 1 ≤ l j) :
    finrank ℝ (incrementSpace l) = 2 ^ (∑ j, l j - d) := by
  have hsum : ∑ j, l j - d = ∑ j, (l j - 1) := by
    rw [sum_tsub_distrib _ fun j _ ↦ hl j]
    simp
  rw [finrank_incrementSpace_eq_prod, hsum, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun j _ ↦ ?_
  exact (Nat.pow_sub_one (by decide) (Nat.ne_of_gt (hl j))).symm

/-- If some level `lⱼ` is `0`, the index set `I_l` is empty and the hierarchical increment `W_l`
is zero: the levels of the dimension formula `finrank_incrementSpace` are one-based. -/
theorem incrementSpace_eq_bot {l : Fin d → ℕ} {j : Fin d} (hj : l j = 0) :
    incrementSpace l = ⊥ := by
  simp [incrementSpace_def, hierarchicalIndices_eq_empty hj]

/-- At the grid point `x_{l,i} = (iⱼ 2^{-lⱼ})ⱼ`, the hat function `φ_{l',i'}` vanishes if some
level `l'ⱼ` exceeds `lⱼ` with `i'ⱼ` odd. -/
theorem tensorHat_natCast_div_two_pow_eq_zero {l l' i i' : Fin d → ℕ} {j : Fin d}
    (hj : l j < l' j) (hi' : Odd (i' j)) :
    tensorHat l' i' (fun j ↦ (i j : ℝ) / 2 ^ l j) = 0 := by
  -- `iⱼ 2^{-lⱼ}` is a grid point of level `l'ⱼ` with an even index, different from `i'ⱼ`
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hj
  have hval : (2 : ℝ) ^ l' j * ((i j : ℝ) / 2 ^ l j) - i' j =
      ((i j * 2 ^ (k + 1) - i' j : ℤ) : ℝ) := by
    rw [hk]
    push_cast
    field_simp
    ring
  rw [tensorHat_def]
  refine prod_eq_zero (mem_univ j) ?_
  rw [hval]
  refine hatFunction_intCast_eq_zero (sub_ne_zero.2 fun h ↦ ?_)
  have heven : Even ((i' j : ℕ) : ℤ) := by
    rw [← h, pow_succ, ← mul_assoc]
    exact even_two.mul_left _
  exact (Int.not_even_iff_odd.2 (by exact_mod_cast hi')) heven

/-- **Independence across levels**: the hierarchical hat functions `φ_{l,i}`, over all levels
`l` and all `i ∈ I_l`, are linearly independent. -/
theorem linearIndependent_tensorHat_hierarchical :
    LinearIndependent ℝ fun p : Σ l : Fin d → ℕ, hierarchicalIndices l ↦
      tensorHat p.1 p.2 := by
  classical
  refine LinearIndependent.of_dual_eq_zero_of_not_lt _
    (fun p ↦ LinearMap.proj (fun j ↦ (p.2.val j : ℝ) / 2 ^ p.1 j)) Sigma.fst ?_ ?_
  · rintro ⟨l, i⟩ ⟨m, k⟩ hne hlt
    simp only [LinearMap.proj_apply]
    by_cases h : m = l
    · subst m
      have hki : k.val ≠ i.val := fun he ↦ hne (by rw [Subtype.ext he])
      simp [hki]
    have hn : ¬ ∀ j, m j ≤ l j := fun hle ↦ hlt (lt_of_le_of_ne hle h)
    obtain ⟨j, hj⟩ := not_forall.mp hn
    exact tensorHat_natCast_div_two_pow_eq_zero (lt_of_not_ge hj)
      (mem_hierarchicalIndices.1 k.prop j).2
  · intro p
    simp

/-- Each increment is spanned by finitely many hierarchical hats. -/
instance (l : Fin d → ℕ) : FiniteDimensional ℝ (incrementSpace l) :=
  Module.Finite.span_of_finite ℝ ((hierarchicalIndices l).finite_toSet.image (tensorHat l))

/-- The hierarchical increments form a direct sum across all levels. -/
theorem iSupIndep_incrementSpace : iSupIndep (incrementSpace (d := d)) := by
  rw [iSupIndep_def]
  intro l
  have h := (linearIndependent_tensorHat_hierarchical (d := d)).iSupIndep_span_singleton
  refine (h.disjoint_biSup_biSup (s := {p | p.1 = l}) (t := {p | p.1 ≠ l})
    (Set.disjoint_left.2 fun _ he hn ↦ hn he)).mono ?_ ?_
  · refine incrementSpace_le_iff.2 fun i hi ↦ ?_
    rw [← Submodule.span_singleton_le_iff_mem]
    exact le_iSup₂_of_le ⟨l, i, hi⟩ rfl le_rfl
  · refine iSup₂_le fun m hm ↦ incrementSpace_le_iff.2 fun i hi ↦ ?_
    rw [← Submodule.span_singleton_le_iff_mem]
    exact le_iSup₂_of_le ⟨m, i, hi⟩ hm le_rfl

end TauCeti
