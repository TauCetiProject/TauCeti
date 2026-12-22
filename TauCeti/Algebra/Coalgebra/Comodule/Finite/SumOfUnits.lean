/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.CategoryTheory.Monoidal.SumOfUnits

/-!
# Finite comodules with trivial coaction and sums of units

Let `C` be a bialgebra over a commutative ring `R`. A finitely generated `C`-comodule has trivial
coaction when `ρ m = m ⊗ 1` for all `m`; for the coordinate ring of an affine group these are the
representations on which the group acts trivially. This file compares them with the sums of units
(`TauCeti.IsSumOfUnits`), that is, with the finite direct sums of copies of the tensor unit. If the
underlying module is free, then such a comodule is a sum of units; if it is projective, then it is a
retract of one; and in general it is a quotient of one.

## Main definitions

* `TauCeti.FGComoduleCat.ofFixed`: a linear map from a finite comodule with trivial coaction into
  the invariant vectors of another finite comodule, as a morphism.

## Main results

* `TauCeti.FGComoduleCat.isSumOfUnits_of_fixedSubcomodule_eq_top`: the free case.
* `TauCeti.FGComoduleCat.exists_isSumOfUnits_linearMap_surjective`: every finite module is the image
  of a sum of units under a linear map.
* `TauCeti.FGComoduleCat.exists_isSumOfUnits_nonempty_retract`: the projective case.
* `TauCeti.FGComoduleCat.exists_isSumOfUnits_surjective`: the general case.
* `TauCeti.FGComoduleCat.exists_nonempty_retract_tensor_biproduct`: tensoring with a projective
  comodule with trivial coaction gives a retract of a finite direct sum.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.Comodule

namespace TauCeti.FGComoduleCat

universe u v

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C]
variable {X Y : FGComoduleCat.{u, v, u} R C}

section OfFixed

variable (hX : fixedSubcomodule R C X = ⊤) (g : X →ₗ[R] Y) (hg : ∀ x, g x ∈ fixedSubcomodule R C Y)

/-- A linear map from a finite comodule with trivial coaction into the invariant vectors of `Y`, as
a morphism of finite comodules. -/
def ofFixed : X ⟶ Y :=
  ObjectProperty.homMk (ComoduleCat.ofHom (R := R) (C := C) (Hom.ofFixed hX g hg))

/-- The linear map underlying `ofFixed` is the given one. -/
@[simp]
theorem ofFixed_hom_toLinearMap : (ofFixed hX g hg).hom.toLinearMap = g :=
  Hom.ofFixed_toLinearMap hX g hg

/-- The morphism `ofFixed` acts as the given linear map. -/
@[simp]
theorem ofFixed_apply (x : X) : ofFixed hX g hg x = g x :=
  Hom.ofFixed_apply hX g hg x

/-- The morphism `ofFixed` is surjective if the given linear map is. -/
theorem ofFixed_surjective (hs : Function.Surjective g) : Function.Surjective (ofFixed hX g hg) :=
  fun y ↦ (hs y).imp fun x hx ↦ (ofFixed_apply hX g hg x).trans hx

end OfFixed

/-- The coaction of the tensor unit is trivial. -/
theorem fixedSubcomodule_tensorUnit_eq_top :
    fixedSubcomodule R C (𝟙_ (FGComoduleCat.{u, v, u} R C)) = ⊤ := by
  refine fixedSubcomodule_eq_top_iff.mpr fun r ↦ ?_
  let _ : Comodule R C R := trivial (R := R) (C := C) (M := R)
  -- The unit is `R` with the coaction `Comodule.trivial`.
  exact trivial_coact_apply (R := R) (C := C) (M := R) r

/-- A finite comodule with free underlying module and trivial coaction is a sum of units. -/
theorem isSumOfUnits_of_fixedSubcomodule_eq_top [Module.Free R X]
    (h : fixedSubcomodule R C X = ⊤) : IsSumOfUnits X := by
  classical
  -- The coordinates of a basis `b`, and the maps `r ↦ r • b i`, form a biproduct bicone.
  let b := (Module.Free.chooseBasis R X).reindex (Fintype.equivFin _)
  let π i : X ⟶ 𝟙_ (FGComoduleCat.{u, v, u} R C) := ofFixed h (b.coord i) fun _ ↦ by
    rw [fixedSubcomodule_tensorUnit_eq_top]
    exact Subcomodule.mem_top _
  let ι i : 𝟙_ (FGComoduleCat.{u, v, u} R C) ⟶ X := ofFixed fixedSubcomodule_tensorUnit_eq_top
    (LinearMap.toSpanSingleton R X (b i)) fun _ ↦ h ▸ Subcomodule.mem_top _
  have hπ i x : π i x = b.coord i x := ofFixed_apply _ _ _ x
  have hι i r : ι i r = r • b i := ofFixed_apply _ _ _ r
  let c : Bicone fun _ : Fin (Fintype.card (Module.Free.ChooseBasisIndex R X)) ↦
      𝟙_ (FGComoduleCat.{u, v, u} R C) :=
    { pt := X
      π := π
      ι := ι
      ι_π := fun j j' ↦ by
        refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
        rw [ConcreteCategory.comp_apply, hπ, hι, map_smul, Module.Basis.coord_apply,
          b.repr_self]
        split_ifs with hjj
        · subst hjj
          simp
        · simp [hjj] }
  have htotal : ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    simp [c, hπ, hι]
  exact .mk (biproduct.uniqueUpToIso _ (isBilimitOfTotal c htotal))

variable (C) in
/-- Every finite `R`-module `V` is the image, under a linear map, of a sum of units whose underlying
module is free. -/
theorem exists_isSumOfUnits_linearMap_surjective (V : Type*) [AddCommMonoid V] [Module R V]
    [Module.Finite R V] :
    ∃ Y : FGComoduleCat.{u, v, u} R C, IsSumOfUnits Y ∧ fixedSubcomodule R C Y = ⊤ ∧
      Module.Free R Y ∧ ∃ g : Y →ₗ[R] V, Function.Surjective g := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R V
  let _ : Comodule R C (Fin n → R) := trivial
  let Y : FGComoduleCat.{u, v, u} R C := of (Fin n → R)
  have hY : fixedSubcomodule R C Y = ⊤ := fixedSubcomodule_eq_top_iff.mpr trivial_coact_apply
  have : Module.Free R Y := inferInstanceAs (Module.Free R (Fin n → R))
  exact ⟨Y, isSumOfUnits_of_fixedSubcomodule_eq_top hY, hY, this, g, hg⟩

/-- A finite comodule with trivial coaction is a quotient of a sum of units. -/
theorem exists_isSumOfUnits_surjective (h : fixedSubcomodule R C X = ⊤) :
    ∃ Y : FGComoduleCat.{u, v, u} R C, IsSumOfUnits Y ∧
      ∃ p : Y ⟶ X, Function.Surjective p := by
  obtain ⟨Y, hY, hYfix, -, g, hg⟩ := exists_isSumOfUnits_linearMap_surjective (R := R) C X
  exact ⟨Y, hY, ofFixed hYfix g fun _ ↦ h ▸ Subcomodule.mem_top _, ofFixed_surjective _ _ _ hg⟩

/-- A finite comodule with projective underlying module and trivial coaction is a retract of a sum
of units. -/
theorem exists_isSumOfUnits_nonempty_retract [Module.Projective R X]
    (h : fixedSubcomodule R C X = ⊤) :
    ∃ Y : FGComoduleCat.{u, v, u} R C, IsSumOfUnits Y ∧ Nonempty (Retract X Y) := by
  obtain ⟨Y, hY, hYfix, -, g, hg⟩ := exists_isSumOfUnits_linearMap_surjective (R := R) C X
  obtain ⟨i, hgi⟩ := Module.projective_lifting_property g LinearMap.id hg
  refine ⟨Y, hY, ⟨{ i := ofFixed h i fun _ ↦ hYfix ▸ Subcomodule.mem_top _
                    r := ofFixed hYfix g fun _ ↦ h ▸ Subcomodule.mem_top _
                    retract := hom_ext_toLinearMap ?_ }⟩⟩
  rw [toLinearMap_comp, ofFixed_hom_toLinearMap, ofFixed_hom_toLinearMap, hgi, toLinearMap_id]

/-- Tensoring a finite comodule `W` with a finite projective comodule with trivial coaction gives a
retract of a finite direct sum of copies of `W`. -/
theorem exists_nonempty_retract_tensor_biproduct [Module.Projective R X]
    (h : fixedSubcomodule R C X = ⊤) (W : FGComoduleCat.{u, v, u} R C) :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (Retract (W ⊗ X) (⨁ fun _ : ι ↦ W)) := by
  obtain ⟨Y, hY, ⟨r⟩⟩ := exists_isSumOfUnits_nonempty_retract h
  obtain ⟨ι, _, ⟨e⟩⟩ := hY.exists_tensor_iso_biproduct_right W
  exact ⟨ι, inferInstance, ⟨(r.map (tensorLeft W)).trans (.ofIso e)⟩⟩

end TauCeti.FGComoduleCat
