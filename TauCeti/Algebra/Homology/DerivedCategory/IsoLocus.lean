/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.Homology.In.Bounded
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

/-- A shift-compatible comparison of left t-exact triangulated functors is invertible on
a bounded-below object if it is invertible on each cohomology object placed in degree zero. -/
theorem isIso_app_of_isIso_app_singleFunctor_homology {X : DerivedCategory C}
    (hX : TStructure.t.plus X)
    (h : ∀ i : ℤ, IsIso (τ.app ((singleFunctor C 0).obj ((homologyFunctor C i).obj X)))) :
    IsIso (τ.app X) := by
  obtain ⟨a, ha⟩ := hX
  refine (DerivedCategory.isIso_iff D _).2 fun n ↦ ?_
  let t := TStructure.t (C := C)
  let P := τ.isoLocus.inverseImage (singleFunctor C 0)
  have hP : homologyIn P X := (homologyIn_iff X).2 fun i ↦ (τ.isoLocus_iff _).2 (h i)
  have htr : τ.isoLocus ((t.truncLE n).obj X) :=
    prop_obj_of_bounded_inf_homologyIn (P := P) (Q := τ.isoLocus) (𝟭 _) (fun _ hY ↦ hY)
      ⟨⟨⟨a, t.isGE_truncLE_obj X a n⟩, ⟨n, inferInstance⟩⟩, homologyIn_truncLE_obj hP n⟩
  have := (τ.isoLocus_iff _).1 htr
  have := F.isIso_homologyFunctor_map_map_truncLEι_app t X (le_refl n)
  have := G.isIso_homologyFunctor_map_map_truncLEι_app t X (le_refl n)
  have hnat := τ.naturality ((t.truncLEι n).app X)
  dsimp only [Functor.id_obj] at hnat
  rw [← isIso_comp_left_iff ((homologyFunctor D n).map (F.map ((t.truncLEι n).app X))),
    ← Functor.map_comp, hnat, Functor.map_comp]
  infer_instance

end CategoryTheory.NatTrans
