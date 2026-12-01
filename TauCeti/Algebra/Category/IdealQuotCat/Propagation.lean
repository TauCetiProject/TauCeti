/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.IdealQuotCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Propagation along coefficient quotients

For a representation `ρ` on `M`, the quotient projections `M → M / IM` are equivariant.
Applying an `R`-linear functor on representations and taking the images of a fixed submodule
produces a subfunctor on `IdealQuotCat R M`. This is the functoriality of propagated local
conditions: a scalar-induced coefficient map preserves the images defining the conditions.

The functor is defined on representations, so the group action is retained. The construction
applies, for example, to group cohomology in any degree; it does not require that the functor
preserve injections or surjections.

## References

* B. Mazur and K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. 168 (2004), no. 799,
  Example 1.1.3 and Definition 1.1.4.
-/

public section

universe u v v' w

open CategoryTheory TauCeti TauCeti.IdealQuotCat

namespace Representation

variable {R : Type u} [CommRing R] {G : Type w} [Monoid G]
  {M : Type v} [AddCommGroup M] [Module R M] (ρ : Representation R G M)

/-- The equivariant coefficient projection from `M` to `M / IM`. -/
def idealQuotientProjection (X : IdealQuotCat R M) : Rep.of ρ ⟶ (toRep ρ).obj X :=
  Rep.mkQ (Rep.of ρ) (X.ideal • ⊤) fun g ↦ Submodule.smul_top_le_comap_smul_top _ (ρ g)

/-- The underlying linear map of coefficient reduction is the module quotient projection. -/
@[simp]
theorem idealQuotientProjection_hom_toLinearMap (X : IdealQuotCat R M) :
    (idealQuotientProjection ρ X).hom.toLinearMap = (X.ideal • (⊤ : Submodule R M)).mkQ :=
  (rfl)

/-- Scalar-induced coefficient maps lift the same scalar on the original representation. -/
theorem idealQuotientProjection_scalarHom {X Y : IdealQuotCat R M} (r : R)
    (h : X.ideal ≤ Y.ideal.colon {r}) :
    idealQuotientProjection ρ X ≫ (toRep ρ).map (scalarHom r h) =
      (r • 𝟙 (Rep.of ρ)) ≫ idealQuotientProjection ρ Y := by
  -- Evaluate the equivariant quotient maps on representatives in the original module.
  ext x
  simp [toRep, idealQuotientProjection, Rep.mkQ,
    LinearMap.intertwiningMap_of_isIntertwiningMap, Rep.smul_hom, hom_scalarHom,
    Ideal.smulMapQ_comp_mkQ, LinearMap.comp_smul]

variable (F : Rep.{v} R G ⥤ ModuleCat.{v'} R)
  (L : Submodule R (F.obj (Rep.of ρ)))

/-- Propagate a submodule by its image under the equivariant coefficient projection after
applying `F`. -/
def propagatedCondition (X : IdealQuotCat R M) : Submodule R (F.obj ((toRep ρ).obj X)) :=
  L.map (F.map (idealQuotientProjection ρ X)).hom

/-- A class satisfies the propagated condition exactly when it is the image of a class in the
original condition. -/
theorem mem_propagatedCondition (X : IdealQuotCat R M) (x : F.obj ((toRep ρ).obj X)) :
    x ∈ propagatedCondition ρ F L X ↔
      ∃ y ∈ L, (F.map (idealQuotientProjection ρ X)).hom y = x :=
  Submodule.mem_map

variable [Functor.Linear R F]

/-- Every morphism of coefficient quotients preserves the propagated condition. -/
theorem map_propagatedCondition_le {X Y : IdealQuotCat R M} (f : X ⟶ Y) :
    (propagatedCondition ρ F L X).map (F.map ((toRep ρ).map f)).hom ≤
      propagatedCondition ρ F L Y := by
  obtain ⟨r, h, rfl⟩ := exists_eq_scalarHom f
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := (mem_propagatedCondition ρ F L X x).mp hx
  apply (mem_propagatedCondition ρ F L Y _).mpr
  refine ⟨r • y, L.smul_mem r hy, ?_⟩
  have he : F.map (idealQuotientProjection ρ X) ≫ F.map ((toRep ρ).map (scalarHom r h)) =
      r • F.map (idealQuotientProjection ρ Y) := by
    rw [← F.map_comp, idealQuotientProjection_scalarHom, F.map_comp, F.map_smul, F.map_id]
    simp
  have hx := congrArg (fun k ↦ k.hom y) he
  simpa using hx.symm

/-- The images defining propagated conditions form a subfunctor on coefficient quotients. -/
def propagatedSubfunctor : Subfunctor (toRep ρ ⋙ F ⋙ forget (ModuleCat R)) where
  obj X := (propagatedCondition ρ F L X : Set (F.obj ((toRep ρ).obj X)))
  map f _ hx := map_propagatedCondition_le ρ F L f (Submodule.mem_map_of_mem hx)

/-- The fibre of the propagated subfunctor is the underlying set of the propagated submodule. -/
@[simp]
theorem propagatedSubfunctor_obj (X : IdealQuotCat R M) :
    (propagatedSubfunctor ρ F L).obj X =
      (propagatedCondition ρ F L X : Set (F.obj ((toRep ρ).obj X))) :=
  (rfl)

end Representation
