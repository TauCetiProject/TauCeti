/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Flat.Lattice

/-!
# Flats of a matroid simplification

Let `R ⊆ M.E` meet every nonloop parallel class of a matroid `M`. In other words, for every
nonloop `e` there is an `r ∈ R` with `M.closure {r} = M.closure {e}`. A simplification keeps
exactly one such representative per class and discards all loops.

`Matroid.Flat.restrictOrderIsoOfRepresentatives` identifies the flats of `M` with those of
`M ↾ R` by intersection with `R`. Its inverse takes closure in `M`, recovering all the loops.
Both maps preserve extended rank, even for infinite matroids. At finite rank,
`Matroid.Flat.grade_restrictOrderIsoOfRepresentatives` shows that intersection with `R`
preserves the grading of the lattice of flats.
-/

public section

open Set

namespace Matroid.Flat

variable {α : Type*} {M : Matroid α} {R : Set α}

/-- If `R` meets every nonloop parallel class in `F`, then `F ∩ R` spans `F`. -/
lemma closure_inter_eq_of_representatives (F : M.Flat)
    (h : ∀ e ∈ (F : Set α) \ M.loops, ∃ r ∈ R, M.closure {r} = M.closure {e}) :
    M.closure ((F : Set α) ∩ R) = F := by
  rw [← coe_closure, SetLike.coe_set_eq]
  refine (closure_le_of_subset inter_subset_left).antisymm ?_
  intro e he
  rw [mem_closure]
  by_contra he'
  -- A missing element is a nonloop, so its class has a representative in the same flat.
  have heN := isNonloop_of_notMem_closure he' (F.coe_subset_ground he)
  obtain ⟨r, hr, hre⟩ := h e ⟨he, (isNonloop_iff_mem_compl_loops.mp heN).2⟩
  have her : e ∈ M.closure {r} := hre.symm.subset (M.mem_closure_self e heN.mem_ground)
  have hrF : r ∈ F := closure_le_of_subset (singleton_subset_iff.mpr he)
    (mem_closure.mpr (heN.mem_closure_singleton her))
  exact he' (M.closure_subset_closure (singleton_subset_iff.mpr (mem_inter hrF hr)) her)

variable (hR : R ⊆ M.E) (h : ∀ e ∈ M.E \ M.loops, ∃ r ∈ R, M.closure {r} = M.closure {e})

/-- Restriction to a ground subset meeting every nonloop parallel class induces an order
isomorphism on flats, with inverse given by closure in the original matroid. -/
def restrictOrderIsoOfRepresentatives : M.Flat ≃o (M ↾ R).Flat :=
  Equiv.toOrderIso
    { toFun F := ⟨F ∩ R, F.isFlat.restrict_inter hR⟩
      invFun X := Flat.closure M X
      left_inv F := SetLike.coe_injective (by
        rw [coe_closure, coe_mk, F.closure_inter_eq_of_representatives (R := R)
          (fun e he ↦ h e (sdiff_subset_sdiff_left F.coe_subset_ground he))])
      right_inv X := SetLike.coe_injective (by
        rw [coe_mk, coe_closure, ← restrict_closure_eq M (R := R) X.coe_subset_ground hR,
          X.isFlat.closure]) }
    (fun _ _ hFG ↦ by
      simpa only [Equiv.coe_fn_mk, ← SetLike.coe_subset_coe, coe_mk] using
        inter_subset_inter_left R (SetLike.coe_mono hFG))
    (fun _ _ hXY ↦ by
      simpa only [Equiv.coe_fn_symm_mk] using closure_mono (SetLike.coe_mono hXY))

/-- The forward map intersects a flat with the representatives. -/
@[simp] lemma coe_restrictOrderIsoOfRepresentatives (F : M.Flat) :
    (restrictOrderIsoOfRepresentatives hR h F : Set α) = (F : Set α) ∩ R := by
  -- The defining `toFun` gives the flat with carrier `F ∩ R`.
  rfl

/-- The inverse map closes a flat of the restriction in the original matroid. -/
@[simp] lemma coe_restrictOrderIsoOfRepresentatives_symm (X : (M ↾ R).Flat) :
    ((restrictOrderIsoOfRepresentatives hR h).symm X : Set α) = M.closure X := by
  -- The defining `invFun` is `Flat.closure M`, whose carrier is the ambient closure.
  rfl

/-- Membership in the restricted flat amounts to membership in both `F` and `R`. -/
@[simp] lemma mem_restrictOrderIsoOfRepresentatives {F : M.Flat} {e : α} :
    e ∈ restrictOrderIsoOfRepresentatives hR h F ↔ e ∈ F ∧ e ∈ R := by
  rw [← SetLike.mem_coe, coe_restrictOrderIsoOfRepresentatives, mem_inter_iff, SetLike.mem_coe]

/-- The inverse flat contains exactly the elements spanned by `X` in `M`. -/
@[simp] lemma mem_restrictOrderIsoOfRepresentatives_symm {X : (M ↾ R).Flat} {e : α} :
    e ∈ (restrictOrderIsoOfRepresentatives hR h).symm X ↔ e ∈ M.closure X := by
  rw [← SetLike.mem_coe, coe_restrictOrderIsoOfRepresentatives_symm]

/-- Restriction to representatives preserves the extended rank of every flat. -/
@[simp↓] lemma eRk_restrictOrderIsoOfRepresentatives (F : M.Flat) :
    (M ↾ R).eRk (restrictOrderIsoOfRepresentatives hR h F) = M.eRk F := by
  rw [restrict_eRk_eq M (R := R) (restrictOrderIsoOfRepresentatives hR h F).coe_subset_ground,
    ← eRk_closure_eq, ← coe_restrictOrderIsoOfRepresentatives_symm hR h, OrderIso.symm_apply_apply]

-- Simplify the isomorphism before `grade_eq_toNat_eRk` expands the grade.
/-- For a matroid of finite rank, restriction to representatives preserves the grading of flats. -/
@[simp 1100] lemma grade_restrictOrderIsoOfRepresentatives [M.RankFinite] (F : M.Flat) :
    grade ℕ (restrictOrderIsoOfRepresentatives hR h F) = grade ℕ F := by
  rw [grade_eq_toNat_eRk, eRk_restrictOrderIsoOfRepresentatives, grade_eq_toNat_eRk]

end Matroid.Flat
