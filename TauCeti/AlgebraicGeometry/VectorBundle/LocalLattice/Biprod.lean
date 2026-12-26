/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic
import TauCeti.LinearAlgebra.Prod

/-!
# Direct sums of local lattices of vector bundles

The canonical comparison from the generic fiber of a direct sum to the product of the
generic fibers carries the local lattice to the product of the two local lattices.
It does the same for the lattices pulled back by generic isomorphisms. Thus the
two lattices used to calculate the local Smith type split in the same coordinates.
Extension to a bundle isomorphism can be checked on the summands. At a codimension-one
point with Noetherian stalk, the length index measuring the order of the determinant
is the sum of the two indices, even when the point is singular.

The comparison uses the biproduct of the composite functor to modules, following
the construction of `TauCeti.FiniteProjectiveModules.biprodLinearEquiv`.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] (E F : FiniteLocallyFreeSheaf X)

attribute [local instance] preservesBinaryBiproduct_of_preservesBinaryCoproduct
noncomputable section

/-- Identify the generic fiber of a direct sum with the product of generic fibers. -/
def genericFiberBiprodEquiv :
    ((genericFiber X).obj (E ⊞ F)).obj ≃ₗ[X.functionField]
      ((genericFiber X).obj E).obj × ((genericFiber X).obj F).obj :=
  (((genericFiber X ⋙ (finiteProjectiveModules _).ι).mapBiprod E F) ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv

/-- The comparison is given by the generic fibers of the two projections. -/
theorem genericFiberBiprodEquiv_apply (v : ((genericFiber X).obj (E ⊞ F)).obj) :
    genericFiberBiprodEquiv E F v =
      (((genericFiber X).map biprod.fst).hom v, ((genericFiber X).map biprod.snd).hom v) := by
  let G := genericFiber X ⋙ (finiteProjectiveModules _).ι
  have h : (G.mapBiprod E F ≪≫ ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom ((G.map biprod.fst).hom.prod (G.map biprod.snd).hom) := by
    rw [Iso.trans_hom, ← Iso.eq_comp_inv]
    apply biprod.hom_ext <;> simp [← ModuleCat.ofHom_comp]
  -- The underlying map of the comparison is the composite in h.
  exact congr($h v)

/-- The inverse adds the images of both inclusions. -/
theorem genericFiberBiprodEquiv_symm_apply
    (p : ((genericFiber X).obj E).obj × ((genericFiber X).obj F).obj) :
    (genericFiberBiprodEquiv E F).symm p =
      ((genericFiber X).map biprod.inl).hom p.1 + ((genericFiber X).map biprod.inr).hom p.2 := by
  apply (genericFiberBiprodEquiv E F).injective
  rw [LinearEquiv.apply_symm_apply, genericFiberBiprodEquiv_apply]
  simp [map_add, ← ModuleCat.comp_apply, ← ObjectProperty.FullSubcategory.comp_hom,
    ← Functor.map_comp, -genericFiber_map_hom]

/-- The local lattice of a direct sum is the product in generic fiber coordinates. -/
@[simp] theorem localLattice_biprod (x : X) :
    ((E ⊞ F).localLattice x).map
        ((genericFiberBiprodEquiv E F).toLinearMap.restrictScalars (X.stalkSubring x)) =
      (E.localLattice x).prod (F.localLattice x) := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
      genericFiberBiprodEquiv_apply, Submodule.mem_prod]
    exact ⟨genericFiber_map_mem_localLattice biprod.fst x hv,
      genericFiber_map_mem_localLattice biprod.snd x hv⟩
  · rintro p ⟨hp, hq⟩
    rw [← LinearEquiv.restrictScalars_toLinearMap, Submodule.mem_map_equiv,
      LinearEquiv.restrictScalars_symm_apply]
    rw [genericFiberBiprodEquiv_symm_apply]
    exact Submodule.add_mem _ (genericFiber_map_mem_localLattice biprod.inl x hp)
      (genericFiber_map_mem_localLattice biprod.inr x hq)

variable {E F} {E' F' : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj E')
    (h : (genericFiber X).obj F ≅ (genericFiber X).obj F')

/-- The direct sum of two generic isomorphisms between vector bundles. -/
def biprodGenericIso :
    (genericFiber X).obj (E ⊞ F) ≅ (genericFiber X).obj (E' ⊞ F') :=
  (genericFiber X).mapBiprod E F ≪≫ biprod.mapIso g h ≪≫
    ((genericFiber X).mapBiprod E' F').symm

@[simp] theorem biprodGenericIso_symm :
    (biprodGenericIso g h).symm = biprodGenericIso g.symm h.symm := by
  ext
  simp [biprodGenericIso]

@[simp] theorem biprodGenericIso_mapIso (e : E ≅ E') (f : F ≅ F') :
    biprodGenericIso ((genericFiber X).mapIso e) ((genericFiber X).mapIso f) =
      (genericFiber X).mapIso (biprod.mapIso e f) := by
  apply Iso.ext
  rw [biprodGenericIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    Iso.comp_inv_eq]
  apply biprod.hom_ext <;> simp [← Functor.map_comp]

/-- In product coordinates the direct sum acts componentwise. -/
@[simp] theorem genericFiberBiprodEquiv_biprodGenericIso_hom
    (v : ((genericFiber X).obj (E ⊞ F)).obj) :
    genericFiberBiprodEquiv E' F' ((biprodGenericIso g h).hom.hom v) =
      (g.hom.hom ((genericFiberBiprodEquiv E F v).1),
        h.hom.hom ((genericFiberBiprodEquiv E F v).2)) := by
  rw [genericFiberBiprodEquiv_apply, genericFiberBiprodEquiv_apply]
  have hfst : (biprodGenericIso g h).hom ≫ (genericFiber X).map biprod.fst =
      (genericFiber X).map biprod.fst ≫ g.hom := by simp [biprodGenericIso]
  have hsnd : (biprodGenericIso g h).hom ≫ (genericFiber X).map biprod.snd =
      (genericFiber X).map biprod.snd ≫ h.hom := by simp [biprodGenericIso]
  -- Evaluate the two identities of morphisms on the underlying module.
  exact Prod.ext (congrArg (fun k ↦ k.hom v) hfst) (congrArg (fun k ↦ k.hom v) hsnd)

/-- The pullback of a direct sum lattice by a direct sum map splits componentwise. -/
@[simp] theorem modifiedLattice_biprodGenericIso (x : X) :
    (modifiedLattice (biprodGenericIso g h) x).map
        ((genericFiberBiprodEquiv E F).toLinearMap.restrictScalars (X.stalkSubring x)) =
      (modifiedLattice g x).prod (modifiedLattice h x) := by
  ext p
  rw [← LinearEquiv.restrictScalars_toLinearMap, Submodule.mem_map_equiv,
    LinearEquiv.restrictScalars_symm_apply, mem_modifiedLattice_iff, Submodule.mem_prod,
    mem_modifiedLattice_iff, mem_modifiedLattice_iff]
  have hm (w : ((genericFiber X).obj (E' ⊞ F')).obj) :
      w ∈ (E' ⊞ F').localLattice x ↔ genericFiberBiprodEquiv E' F' w ∈
        (E'.localLattice x).prod (F'.localLattice x) := by
    rw [← localLattice_biprod, ← LinearEquiv.restrictScalars_toLinearMap,
      Submodule.mem_map_equiv, LinearEquiv.restrictScalars_symm_apply, LinearEquiv.symm_apply_apply]
  rw [hm, genericFiberBiprodEquiv_biprodGenericIso_hom, LinearEquiv.apply_symm_apply,
    Submodule.mem_prod]

/-- The length index splits over direct sums whenever each lattice is commensurable
with the inverse image of the corresponding target lattice. For the order of the
determinant, apply this to the inverse isomorphisms. -/
theorem lengthIndex_biprodGenericIso (x : X)
    (hg : (E.localLattice x).Commensurable (modifiedLattice g x))
    (hh : (F.localLattice x).Commensurable (modifiedLattice h x)) :
    ((E ⊞ F).localLattice x).lengthIndex (modifiedLattice (biprodGenericIso g h) x) =
      (E.localLattice x).lengthIndex (modifiedLattice g x) +
        (F.localLattice x).lengthIndex (modifiedLattice h x) := by
  rw [← Submodule.lengthIndex_map
    (f := (genericFiberBiprodEquiv E F).toLinearMap.restrictScalars (X.stalkSubring x))
    (genericFiberBiprodEquiv E F).injective, localLattice_biprod, modifiedLattice_biprodGenericIso]
  exact hg.lengthIndex_prod hh

/-- A direct sum identifies the local lattices exactly when each summand does. -/
@[simp] theorem modifiedLattice_biprodGenericIso_eq_localLattice_iff (x : X) :
    modifiedLattice (biprodGenericIso g h) x = (E ⊞ F).localLattice x ↔
      modifiedLattice g x = E.localLattice x ∧ modifiedLattice h x = F.localLattice x := by
  have hi : Function.Injective ((genericFiberBiprodEquiv E F).toLinearMap.restrictScalars
      (X.stalkSubring x)) := (genericFiberBiprodEquiv E F).injective
  rw [← (Submodule.map_injective_of_injective hi).eq_iff,
    modifiedLattice_biprodGenericIso, localLattice_biprod]
  simp only [le_antisymm_iff, Submodule.prod_le_prod_iff]
  exact and_and_and_comm

/-- A direct sum extends uniquely to a bundle isomorphism if and only if both
summands extend uniquely. This works on any integral scheme. -/
theorem existsUnique_genericFiber_mapIso_eq_biprodGenericIso_iff :
    (∃! φ : E ⊞ F ≅ E' ⊞ F', (genericFiber X).mapIso φ = biprodGenericIso g h) ↔
      (∃! φ : E ≅ E', (genericFiber X).mapIso φ = g) ∧
        ∃! ψ : F ≅ F', (genericFiber X).mapIso ψ = h := by
  simp only [existsUnique_genericFiber_mapIso_eq_iff_forall_point,
    ← modifiedLattice_symm, biprodGenericIso_symm,
    modifiedLattice_biprodGenericIso_eq_localLattice_iff, forall_and]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
