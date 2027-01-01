/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Generation
import TauCeti.CategoryTheory.Triangulated.IsoLocus
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds

/-!
# Testing derived comparisons on cohomology objects

For a shift-compatible comparison of left t-exact triangulated functors, invertibility
on a bounded-below complex follows from invertibility on its individual cohomology
objects in degree zero. Indeed each output degree only sees a bounded truncation,
where generation by cohomology applies. No common upper bound or preservation of
infinite sums is required.
-/

public section

open CategoryTheory DerivedCategory

universe w w'

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  {F G : DerivedCategory C ⥤ DerivedCategory D} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]
  [F.LeftTExact TStructure.t TStructure.t] [G.LeftTExact TStructure.t TStructure.t]
  (τ : F ⟶ G) [NatTrans.CommShift τ ℤ]

/-- A comparison of left t-exact triangulated functors is invertible on a bounded-below
object if it is invertible on each of its cohomology objects placed in degree zero. -/
theorem isIso_app_of_isIso_app_singleFunctor_homology {X : DerivedCategory C}
    (hX : TStructure.t.plus X)
    (h : ∀ i : ℤ, IsIso (τ.app ((singleFunctor C 0).obj ((homologyFunctor C i).obj X)))) :
    IsIso (τ.app X) := by
  obtain ⟨a, ha⟩ := hX
  refine (DerivedCategory.isIso_iff D _).2 fun n ↦ ?_
  let t := TStructure.t (C := C)
  have htr : τ.isoLocus ((t.truncLE n).obj X) := by
    refine τ.isoLocus.prop_of_bounded_of_homology
      ⟨⟨a, t.isGE_truncLE_obj X a n⟩, ⟨n, inferInstance⟩⟩ fun i ↦ ?_
    by_cases hi : i ≤ n
    · have := isIso_homologyFunctor_map_truncLTι_app X (hi.trans_lt (lt_add_one n))
      refine τ.isoLocus.prop_of_iso ((singleFunctor C i).mapIso
        ((homologyFunctor C i).mapIso ((t.truncLEIsoTruncLT n (n + 1) rfl).app X) ≪≫
          asIso ((homologyFunctor C i).map ((t.truncLTι (n + 1)).app X)))).symm ?_
      exact τ.isoLocus.prop_of_iso (((singleFunctors C).shiftIso (-i) i 0 (by lia)).app _)
        (τ.isoLocus.le_shift (-i) _ ((τ.isoLocus_iff _).2 (h i)))
    · exact τ.isoLocus.prop_of_isZero ((singleFunctor C i).map_isZero
        (isZero_of_isLE _ n i (by lia)))
  have := (τ.isoLocus_iff _).1 htr
  have := F.isIso_homologyFunctor_map_map_truncLEι_app t X (le_refl n)
  have := G.isIso_homologyFunctor_map_map_truncLEι_app t X (le_refl n)
  have hnat := τ.naturality ((t.truncLEι n).app X)
  dsimp only [Functor.id_obj] at hnat
  rw [← isIso_comp_left_iff ((homologyFunctor D n).map (F.map ((t.truncLEι n).app X))),
    ← Functor.map_comp, hnat, Functor.map_comp]
  infer_instance

end CategoryTheory.NatTrans
