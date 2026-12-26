/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.ConvexHull
public import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.Analysis.Convex.Orbit
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# The convex hull of a Weyl orbit in a root system of type `A₁` in `ℝ²`

The roots `±(1, -1)` of `ℝ²`, paired with the coroots `±(1, -1)` by the dot product, form a root
pairing of type `A₁` whose roots span only a line: the direction `(1, 1)` is central. With the
simple root `(1, -1)`:

* the weight `(1/2, 1/2)` is dominant and lies below `(1, 0)`, so it lies in the convex hull of the
  Weyl orbit of `(1, 0)`, which contains `(0, 1)`; `(1, 0)` is an extreme point of that hull;
* the central weight `(1, 1)` is fixed by the Weyl group, so the convex hull of its orbit is a
  point.
-/

@[expose] public section

namespace TauCeti.Examples.WeylOrbitConvexHull

open RootPairing Matrix

/-- The root `(1, -1)` of `ℝ²`. -/
def alpha : Fin 2 → ℝ := ![1, -1]

/-- The roots `(1, -1)` and `(-1, 1)`, which also serve as the coroots. -/
def roots : Fin 2 ↪ (Fin 2 → ℝ) :=
  ⟨![alpha, -alpha], by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (have := congrFun h 0; norm_num [alpha] at this)⟩

/-- The root pairing of type `A₁` in `ℝ²` with roots and coroots `±(1, -1)`, paired by the dot
product. Its roots do not span `ℝ²`. -/
noncomputable def a1 : RootPairing (Fin 2) ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) where
  toLinearMap := dotProductBilin ℝ ℝ
  root := roots
  coroot := roots
  root_coroot_two i := by
    fin_cases i <;> norm_num [roots, alpha, dotProduct, Fin.sum_univ_two]
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [roots, alpha, dotProduct, Fin.sum_univ_two]
  reflectionPerm_coroot i j := by
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [roots, alpha, dotProduct, Fin.sum_univ_two]

/-- The first root is `(1, -1)`. -/
lemma root_zero : a1.root 0 = alpha := rfl

/-- The second root is `(-1, 1)`. -/
lemma root_one : a1.root 1 = -alpha := rfl

/-- The first coroot is `(1, -1)`. -/
lemma coroot_zero : a1.coroot 0 = alpha := rfl

/-- The second coroot is `(-1, 1)`. -/
lemma coroot_one : a1.coroot 1 = -alpha := rfl

/-- The pairing of a root with a coroot is `2` or `-2`. -/
lemma pairing_eq (i j : Fin 2) : a1.pairing i j = if i = j then 2 else -2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [a1, RootPairing.pairing, RootPairing.root', roots, alpha, dotProduct,
      Fin.sum_univ_two]

instance : a1.IsCrystallographic where
  exists_value i j := ⟨if i = j then 2 else -2, by rw [pairing_eq]; split_ifs <;> simp⟩

instance : a1.IsReduced where
  eq_or_eq_neg i j _ := by
    fin_cases i <;> fin_cases j <;> simp [root_zero, root_one]

/-- The base of `A₁` with the simple root `(1, -1)`. -/
noncomputable def base : a1.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact .singleton (by rw [root_zero]; exact fun h ↦ by simpa [alpha] using congrFun h 0)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact .singleton (by rw [coroot_zero]; exact fun h ↦ by simpa [alpha] using congrFun h 0)
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact .inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact .inr (AddSubmonoid.subset_closure ⟨0, by simp [root_zero, root_one]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact .inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact .inr (AddSubmonoid.subset_closure ⟨0, by simp [coroot_zero, coroot_one]⟩)

/-- The simple root of the base is the first root. -/
lemma base_support : base.support = {0} := rfl

/-- The pairing of weights with coweights is the dot product. -/
lemma toLinearMap_apply (x y : Fin 2 → ℝ) : a1.toLinearMap x y = x 0 * y 0 + x 1 * y 1 := by
  simp [a1, dotProduct, Fin.sum_univ_two]

/-- The simple reflection carries `(1, 0)` to `(0, 1)`. -/
lemma ofIdx_smul_one_zero : weylGroup.ofIdx a1 0 • (![1, 0] : Fin 2 → ℝ) = ![0, 1] := by
  ext k
  fin_cases k <;>
    simp [RootPairing.reflection_apply, toLinearMap_apply, root_zero, coroot_zero, alpha]

/-- `(1/2, 1/2)` is dominant and `(1, 0) - (1/2, 1/2) = (1/2) • (1, -1)`, so `(1/2, 1/2)` lies in
the convex hull of the Weyl orbit of `(1, 0)`, which contains `(1, 0)` and `(0, 1)`. -/
example : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ convexHull ℝ (MulAction.orbit a1.weylGroup ![1, 0]) := by
  refine a1.mem_convexHull_orbit_weylGroup_of_rootConeLE base ?_ ?_
  · rw [mem_dominantChamber, base_support]
    simp [toLinearMap_apply, coroot_zero, alpha]
  · rw [rootConeLE_iff_exists_nonneg, base_support]
    refine ⟨fun _ ↦ 1 / 2, by simp, ?_⟩
    ext k
    fin_cases k <;> norm_num [root_zero, alpha]

/-- `(0, 1)` lies in the Weyl orbit of `(1, 0)`. -/
example : (![0, 1] : Fin 2 → ℝ) ∈ MulAction.orbit a1.weylGroup ![1, 0] :=
  ⟨weylGroup.ofIdx a1 0, ofIdx_smul_one_zero⟩

/-- The weight `(1, 0)` of the orbit is an extreme point of its convex hull. -/
example : (![1, 0] : Fin 2 → ℝ) ∈
    (convexHull ℝ (MulAction.orbit a1.weylGroup ![1, 0])).extremePoints ℝ := by
  have := a1.finite_weylGroup_of_isCrystallographic
  rw [MulAction.extremePoints_convexHull_orbit (Finite.finite_mulAction_orbit _)]
  exact MulAction.mem_orbit_self _

/-- The central weight `(1, 1)` is fixed by the Weyl group, so the convex hull of its orbit is a
point. -/
example : convexHull ℝ (MulAction.orbit a1.weylGroup (![1, 1] : Fin 2 → ℝ)) = {![1, 1]} := by
  have hfix (w : a1.weylGroup) : w • (![1, 1] : Fin 2 → ℝ) = ![1, 1] :=
    smul_eq_self_of_forall_coroot'_eq_zero base (fun i hi ↦ by
      rw [base_support, Finset.mem_singleton] at hi
      simp [hi, toLinearMap_apply, coroot_zero, alpha]) w
  have horbit : MulAction.orbit a1.weylGroup (![1, 1] : Fin 2 → ℝ) = {![1, 1]} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨MulAction.mem_orbit_self _, fun _ ⟨w, hw⟩ ↦ hw ▸ hfix w⟩
  rw [horbit, convexHull_singleton]

end TauCeti.Examples.WeylOrbitConvexHull
