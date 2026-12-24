/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.Relative.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Vanishing of relative cohomology after a coefficient push

Let `T` be an endofunctor of `C` with a unit `𝟭 C ⟶ T`. When the source `A` of `y : A ⟶ D` is
initial and every value of `T` receives a map from `D`, every point of `A` becomes, after `T`, a
point of `D`, so the unit vanishes on `CategoryTheory.relativeFreeOfHom y`. A coefficient map that
factors through this unit therefore kills relative cohomology. Almost descent applies this with
`T` the tensor product with a faithfully flat perfect algebra.

* `CategoryTheory.whiskerRight_relativeFreeOfHom_eq_zero`: the unit vanishes on the relative free
  functor.
* `CategoryTheory.postcomp_mk₀_eq_zero_of_whiskerRight_eq_zero`: a coefficient push through the
  unit vanishes on relative cohomology.

## Provenance

Adapted from `New.Variety.faithfullyFlat_descent` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u v t

open CategoryTheory Functor Limits Abelian

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{v})]
  {A D : C} {T : C ⥤ C} (y : A ⟶ D) (η : 𝟭 C ⟶ T)

omit [HasExt (C ⥤ AddCommGrpCat.{v})] in
/-- If `A` is initial and every value of `T` receives a map from `D`, then the unit of `T`
vanishes on the relative free abelian functor of `y : A ⟶ D`. -/
theorem whiskerRight_relativeFreeOfHom_eq_zero (hA : IsInitial A)
    (hD : ∀ E : C, Nonempty (D ⟶ T.obj E)) :
    Functor.whiskerRight η (relativeFreeOfHom y) = 0 := by
  let U := Subfunctor.range (coyoneda.map y.op)
  ext E : 2
  have h : Subsingleton ((relativeFreeOfHom y).obj (T.obj E)) :=
    U.subsingleton_cokernel_free_obj fun f ↦ by
      obtain ⟨g⟩ := hD E
      exact ⟨g, hA.hom_ext _ f⟩
  apply ConcreteCategory.hom_ext
  intro x
  exact @Subsingleton.elim _ h _ _

/-- A coefficient push factoring through the unit of an endofunctor vanishes when the unit
vanishes on the source functor. -/
theorem postcomp_mk₀_eq_zero_of_whiskerRight_eq_zero
    {K F G : C ⥤ AddCommGrpCat.{v}} (β : T ⋙ F ⟶ G) (hK : Functor.whiskerRight η K = 0)
    {n : ℕ} (z : Ext.{t} K F n) :
    z.comp (Ext.mk₀ (Functor.whiskerRight η F ≫ β)) (add_zero n) = 0 := by
  have h := extComparison_whiskerRight_comp (φ := 𝟭 C) η β (𝟙 K) z
  rw [extComparison_id_apply, Ext.mk₀_id_comp, hK, comp_zero, extComparison_apply,
    Ext.mk₀_zero, Ext.zero_comp] at h
  exact h

end CategoryTheory
