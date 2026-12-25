/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Disk
public import TauCeti.CategoryTheory.GrothendieckGroup.BoundedHomotopy.EulerCriterion
public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace
public import TauCeti.CategoryTheory.GrothendieckGroup.Split.ClassSubcategory
public import TauCeti.CategoryTheory.Products.Preadditive

/-!
# The Euler class criterion for modules over `k × k`

Finitely generated modules over `k × k`, for a field `k`, are pairs `(V, W)` of finite-dimensional
vector spaces. The free ones are the pairs with `dim V = dim W`
(`TauCeti.EulerCriterionChecks.freePairs`), and every pair is a direct summand of a free one, so
the category of all pairs is the idempotent completion of that of free pairs. The class of `(V, W)`
in `K₀ = ℤ²` is `(dim V, dim W)`, and the classes of free pairs lie on the diagonal.

This file checks `TauCeti.SplitK0.eulerChar_mem_range_map_iff` in this case.

* The projective pair `(k, 0)`, placed in degree zero, is not homotopy equivalent to a bounded
  complex of free pairs.
* The complex `(k, 0) = (k, 0)` is homotopy equivalent to a bounded complex of free pairs, although
  its two nonzero terms are not free: only the Euler characteristic matters, not the terms.

## Main results

* `TauCeti.EulerCriterionChecks.not_exists_homotopyEquiv_single`: the first check.
* `TauCeti.EulerCriterionChecks.exists_homotopyEquiv_disk`: the second check.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti.EulerCriterionChecks

variable (k : Type u) [Field k]

/-- The homomorphism `K₀ ⟶ ℤ` sending the class of a pair `(V, W)` to `dim V - dim W`. -/
noncomputable def finrankSub : SplitK0 (FGModuleCat.{u} k × FGModuleCat.{u} k) →+ ℤ :=
  (SplitK0.finrank k).comp (SplitK0.map (CategoryTheory.Prod.fst _ _)) -
    (SplitK0.finrank k).comp (SplitK0.map (CategoryTheory.Prod.snd _ _))

@[simp]
theorem finrankSub_of (X : FGModuleCat.{u} k × FGModuleCat.{u} k) :
    finrankSub k (SplitK0.of X) = Module.finrank k X.1 - Module.finrank k X.2 := by
  simp [finrankSub]

/-- The pairs `(V, W)` with `dim V = dim W`, that is, the finitely generated free modules over
`k × k`. -/
noncomputable abbrev freePairs : ObjectProperty (FGModuleCat.{u} k × FGModuleCat.{u} k) :=
  SplitK0.classSubcategory (finrankSub k).ker

theorem freePairs_iff (X : FGModuleCat.{u} k × FGModuleCat.{u} k) :
    freePairs k X ↔ Module.finrank k X.1 = Module.finrank k X.2 := by
  simp [sub_eq_zero]

/-- The pair `(k, 0)`. -/
noncomputable abbrev leftUnit : FGModuleCat.{u} k × FGModuleCat.{u} k :=
  (FGModuleCat.of k k, FGModuleCat.of k PUnit)

/-- The pair `(k, 0)` is not free. -/
theorem not_freePairs_leftUnit : ¬ freePairs k (leftUnit k) := by
  simp [Module.finrank_zero_of_subsingleton]

/-- Every pair `(V, W)` is a retract of the free pair `(V ⊞ W, V ⊞ W)`. -/
theorem retractClosure_freePairs : (freePairs k).ι.essImage.retractClosure = ⊤ := by
  refine top_le_iff.1 fun X _ ↦ ?_
  have hX : freePairs k (X.1 ⊞ X.2, X.1 ⊞ X.2) := (freePairs_iff k _).2 rfl
  exact ((freePairs k).ι.prop_retractClosure_essImage_iff).2
    ⟨⟨_, hX⟩, ⟨⟨(biprod.inl, biprod.inr), (biprod.fst, biprod.snd), by ext <;> simp⟩⟩⟩

/-- The image of `K₀` of the free pairs consists of classes on which `dim V = dim W`. -/
theorem range_map_ι_freePairs_le : (SplitK0.map (freePairs k).ι).range ≤ (finrankSub k).ker :=
  (SplitK0.essImage_le_classSubcategory_iff _).1
    (by rw [ObjectProperty.essImage_ι, ObjectProperty.isoClosure_eq_self])

/-- A free pair placed in degree zero satisfies the Euler class criterion. -/
example (X : (freePairs k).FullSubcategory) :
    SplitK0.eulerChar ((HomologicalComplex.single _ (.up ℤ) 0).obj X.obj) {0} ∈
      (SplitK0.map (freePairs k).ι).range :=
  ⟨SplitK0.of X, by simp [SplitK0.eulerChar_def]⟩

/-- **The pair `(k, 0)` does not return**: placed in degree zero, it is not homotopy equivalent to
a complex of free pairs with finitely many nonzero terms, since its class `(1, 0)` is not on the
diagonal. -/
theorem not_exists_homotopyEquiv_single :
    ¬ ∃ (L : CochainComplex (freePairs k).FullSubcategory ℤ) (t : Finset ℤ),
      (∀ n, n ∉ t → IsZero (L.X n)) ∧
        Nonempty (HomotopyEquiv ((HomologicalComplex.single _ (.up ℤ) 0).obj (leftUnit k))
          (((freePairs k).ι.mapHomologicalComplex (.up ℤ)).obj L)) := by
  rw [← SplitK0.eulerChar_mem_range_map_iff _ (retractClosure_freePairs k) _ (s := {0})
    fun n hn ↦ HomologicalComplex.isZero_single_obj_X (.up ℤ) _ _ _ (by simpa using hn)]
  intro h
  have := range_map_ι_freePairs_le k h
  simp [SplitK0.eulerChar_def, Module.finrank_zero_of_subsingleton] at this

/-- **The complex `(k, 0) = (k, 0)` returns**: it is homotopy equivalent to a complex of free pairs
with finitely many nonzero terms, although its two nonzero terms are not free
(`TauCeti.EulerCriterionChecks.not_freePairs_leftUnit`). -/
theorem exists_homotopyEquiv_disk :
    ∃ (L : CochainComplex (freePairs k).FullSubcategory ℤ) (t : Finset ℤ),
      (∀ n, n ∉ t → IsZero (L.X n)) ∧
        Nonempty (HomotopyEquiv (CochainComplex.disk (leftUnit k))
          (((freePairs k).ι.mapHomologicalComplex (.up ℤ)).obj L)) := by
  have hs : ∀ n ∉ ({-1, 0} : Finset ℤ), IsZero ((CochainComplex.disk (leftUnit k)).X n) :=
    fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact CochainComplex.isZero_disk_X _ n hn.1 hn.2
  rw [← SplitK0.eulerChar_mem_range_map_iff _ (retractClosure_freePairs k) _ hs,
    SplitK0.eulerChar_eq_zero_of_homotopy_id_zero_of_isZero
      (CochainComplex.diskHomotopyToZero _) hs]
  exact zero_mem _

end TauCeti.EulerCriterionChecks
