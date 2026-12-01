/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.IdealQuotCat.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Propagation along coefficient quotients

For a representation `ρ` on `M`, the quotient projections `M → M / IM` are equivariant.
Applying an `R`-linear functor on representations and taking the images of a fixed submodule
produces a subfunctor on `IdealQuotCat R M`. This is the functoriality of propagated local
conditions: a scalar-induced coefficient map preserves the images defining the conditions.

The functor receives representations and equivariant maps. The resulting subfunctor consists
of the underlying sets of the image submodules. `propagatedCondition` and
`map_propagatedCondition_scalarHom_one` work for any module-valued functor on representations.
The subfunctor construction requires an `R`-linear functor, such as the forgetful functor
`forget₂ (Rep R G) (ModuleCat R)`; no preservation of injections or surjections is required.
A general construction accepts any module-valued functor on coefficient quotients and a family
of projections satisfying the scalar compatibility square.

## References

* B. Mazur and K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. 168 (2004), no. 799,
  Example 1.1.3 and Definition 1.1.4.
-/

public section

universe u v v' w

open CategoryTheory TauCeti TauCeti.IdealQuotCat

namespace CategoryTheory.Functor

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  (H : IdealQuotCat R M ⥤ ModuleCat.{v'} R) {V : ModuleCat.{v'} R}
  (q : ∀ X, V ⟶ H.obj X) (L : Submodule R V)

/-- A scalar compatibility square makes every coefficient morphism preserve the images of
any fixed submodule under the coefficient projections. -/
theorem map_map_le_of_scalar_square
    (hq : ∀ {X Y} (r : R) (h : X.ideal ≤ Y.ideal.colon {r}),
      q X ≫ H.map (scalarHom r h) = (r • 𝟙 V) ≫ q Y)
    {X Y : IdealQuotCat R M} (f : X ⟶ Y) :
    (L.map (q X).hom).map (H.map f).hom ≤ L.map (q Y).hom := by
  obtain ⟨r, h, rfl⟩ := exists_eq_scalarHom f
  simp only [← Submodule.map_comp, ← ModuleCat.hom_comp, hq,
    Linear.smul_comp, Category.id_comp, ModuleCat.hom_smul]
  exact Submodule.map_smul_le_map _ _ _

/-- Images under a family of coefficient projections form a subfunctor when the projections
commute with scalar-induced coefficient maps. Here `H` is any module-valued functor on
`IdealQuotCat R M`. -/
def propagatedSubfunctor
    (hq : ∀ {X Y} (r : R) (h : X.ideal ≤ Y.ideal.colon {r}),
      q X ≫ H.map (scalarHom r h) = (r • 𝟙 V) ≫ q Y) :
    Subfunctor (H ⋙ forget (ModuleCat R)) where
  obj X := (L.map (q X).hom : Set (H.obj X))
  map f _ hx := by
    -- Forgetting to types expresses submodule preservation as pointwise membership.
    exact H.map_map_le_of_scalar_square q L hq f (Submodule.mem_map_of_mem hx)

/-- The fibre of the general propagated subfunctor is the underlying set of the image. -/
@[simp]
theorem propagatedSubfunctor_obj
    (hq : ∀ {X Y} (r : R) (h : X.ideal ≤ Y.ideal.colon {r}),
      q X ≫ H.map (scalarHom r h) = (r • 𝟙 V) ≫ q Y) (X : IdealQuotCat R M) :
    (H.propagatedSubfunctor q L hq).obj X = (L.map (q X).hom : Set (H.obj X)) :=
  (rfl)

end CategoryTheory.Functor

namespace Representation

variable {R : Type u} [CommRing R] {G : Type w} [Monoid G]
  {M : Type v} [AddCommGroup M] [Module R M] (ρ : Representation R G M)

variable (F : Rep.{v} R G ⥤ ModuleCat.{v'} R)
  (L : Submodule R (F.obj (Rep.of ρ)))

/-- Propagate a submodule by its image under the equivariant coefficient projection after
applying `F`. -/
def propagatedCondition (X : IdealQuotCat R M) : Submodule R (F.obj ((toRep ρ).obj X)) :=
  L.map (F.map (idealQuotientProjection ρ X)).hom

/-- The propagated condition is the image under coefficient reduction after applying `F`. -/
theorem propagatedCondition_def (X : IdealQuotCat R M) :
    propagatedCondition ρ F L X = L.map (F.map (idealQuotientProjection ρ X)).hom :=
  (rfl)

/-- Successive quotient reduction maps a propagated condition onto the target condition.
No linearity assumption on `F` is needed. -/
theorem map_propagatedCondition_scalarHom_one {X Y : IdealQuotCat R M}
    (h : X.ideal ≤ Y.ideal.colon {1}) :
    (propagatedCondition ρ F L X).map (F.map ((toRep ρ).map (scalarHom 1 h))).hom =
      propagatedCondition ρ F L Y := by
  have he : F.map (idealQuotientProjection ρ X) ≫ F.map ((toRep ρ).map (scalarHom 1 h)) =
      F.map (idealQuotientProjection ρ Y) := by
    rw [← F.map_comp, idealQuotientProjection_comp_map_scalarHom]
    simp
  simp only [propagatedCondition_def, ← Submodule.map_comp,
    ← ModuleCat.hom_comp, he]

variable [Functor.Linear R F]

/-- A linear functor preserves the scalar compatibility square for coefficient projections. -/
theorem map_idealQuotientProjection_comp_map_scalarHom {X Y : IdealQuotCat R M} (r : R)
    (h : X.ideal ≤ Y.ideal.colon {r}) :
    F.map (idealQuotientProjection ρ X) ≫ F.map ((toRep ρ).map (scalarHom r h)) =
      (r • 𝟙 (F.obj (Rep.of ρ))) ≫ F.map (idealQuotientProjection ρ Y) := by
  rw [← F.map_comp, idealQuotientProjection_comp_map_scalarHom]
  simp

/-- Every morphism of coefficient quotients preserves the propagated condition. -/
theorem map_propagatedCondition_le {X Y : IdealQuotCat R M} (f : X ⟶ Y) :
    (propagatedCondition ρ F L X).map (F.map ((toRep ρ).map f)).hom ≤
      propagatedCondition ρ F L Y := by
  simpa only [propagatedCondition_def, Functor.comp_map] using
    (toRep ρ ⋙ F).map_map_le_of_scalar_square
      (fun X ↦ F.map (idealQuotientProjection ρ X)) L
      (map_idealQuotientProjection_comp_map_scalarHom ρ F) f

/-- The subfunctor of `toRep ρ ⋙ F ⋙ forget (ModuleCat R)` whose fibre at `X` is the
underlying set of `propagatedCondition ρ F L X`. -/
def propagatedSubfunctor : Subfunctor (toRep ρ ⋙ F ⋙ forget (ModuleCat R)) :=
  (toRep ρ ⋙ F).propagatedSubfunctor (fun X ↦ F.map (idealQuotientProjection ρ X)) L
    (map_idealQuotientProjection_comp_map_scalarHom ρ F)

/-- The fibre of the propagated subfunctor is the underlying set of the propagated submodule. -/
@[simp]
theorem propagatedSubfunctor_obj (X : IdealQuotCat R M) :
    (propagatedSubfunctor ρ F L).obj X =
      (propagatedCondition ρ F L X : Set (F.obj ((toRep ρ).obj X))) :=
  (rfl)

end Representation
