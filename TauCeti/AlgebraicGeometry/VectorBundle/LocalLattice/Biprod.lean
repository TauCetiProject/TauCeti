/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.DeterminantDivisor
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Smith
import TauCeti.Algebra.Module.Lattice.ElementaryDivisors.DirectSum
import TauCeti.LinearAlgebra.Prod

/-!
# Direct sums of local lattices of vector bundles

The canonical comparison from the generic fiber of a direct sum to the product of the
generic fibers carries the local lattice to the product of the two local lattices.
It does the same for the lattices pulled back by generic isomorphisms. Thus the
two lattices used to calculate the local Smith type split in the same coordinates.
At a DVR stalk the Smith multiset is the multiset sum of the two Smith multisets.
Extension to a bundle isomorphism can be checked on the summands. At a codimension-one
point with Noetherian stalk, the length index measuring the order of the determinant
is the sum of the two indices, even when the point is singular.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] (E F : FiniteLocallyFreeSheaf X)

noncomputable section

/-- The local lattice of a direct sum is the product in generic fiber coordinates. -/
@[simp] theorem map_localLattice_biprod (x : X) :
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

/-- A vector lies in the lattice of a direct sum exactly when both projections lie in
the corresponding lattices. -/
@[simp↓] theorem mem_localLattice_biprod_iff (x : X) (w : ((genericFiber X).obj (E ⊞ F)).obj) :
    w ∈ (E ⊞ F).localLattice x ↔
      (genericFiberBiprodEquiv E F w).1 ∈ E.localLattice x ∧
        (genericFiberBiprodEquiv E F w).2 ∈ F.localLattice x := by
  rw [← Submodule.mem_prod, ← map_localLattice_biprod, ← LinearEquiv.restrictScalars_toLinearMap,
    Submodule.mem_map_equiv, LinearEquiv.restrictScalars_symm_apply, LinearEquiv.symm_apply_apply]

variable {E F} {E' F' : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj E')
    (h : (genericFiber X).obj F ≅ (genericFiber X).obj F')

/-- The pullback of a direct sum lattice by a direct sum map splits componentwise. -/
@[simp] theorem map_modifiedLattice_biprodGenericIso (x : X) :
    (modifiedLattice (biprodGenericIso g h) x).map
        ((genericFiberBiprodEquiv E F).toLinearMap.restrictScalars (X.stalkSubring x)) =
      (modifiedLattice g x).prod (modifiedLattice h x) := by
  ext p
  rw [← LinearEquiv.restrictScalars_toLinearMap, Submodule.mem_map_equiv,
    LinearEquiv.restrictScalars_symm_apply, mem_modifiedLattice_iff, Submodule.mem_prod,
    mem_modifiedLattice_iff, mem_modifiedLattice_iff]
  rw [mem_localLattice_biprod_iff, genericFiberBiprodEquiv_biprodGenericIso_hom,
    LinearEquiv.apply_symm_apply]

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
    (genericFiberBiprodEquiv E F).injective, map_localLattice_biprod,
    map_modifiedLattice_biprodGenericIso]
  exact hg.lengthIndex_prod hh

/-- A direct sum identifies the local lattices exactly when each summand does. -/
@[simp] theorem modifiedLattice_biprodGenericIso_eq_localLattice_iff (x : X) :
    modifiedLattice (biprodGenericIso g h) x = (E ⊞ F).localLattice x ↔
      modifiedLattice g x = E.localLattice x ∧ modifiedLattice h x = F.localLattice x := by
  have hi : Function.Injective ((genericFiberBiprodEquiv E F).toLinearMap.restrictScalars
      (X.stalkSubring x)) := (genericFiberBiprodEquiv E F).injective
  rw [← (Submodule.map_injective_of_injective hi).eq_iff,
    map_modifiedLattice_biprodGenericIso, map_localLattice_biprod]
  simp only [le_antisymm_iff, Submodule.prod_le_prod_iff]
  exact and_and_and_comm

/-- A direct sum extends uniquely to a bundle isomorphism if and only if both
summands extend uniquely. This works on any integral scheme. -/
theorem existsUnique_genericFiber_mapIso_eq_biprodGenericIso_iff :
    (∃! φ : E ⊞ F ≅ E' ⊞ F', (genericFiber X).mapIso φ = biprodGenericIso g h) ↔
      (∃! φ : E ≅ E', (genericFiber X).mapIso φ = g) ∧
        ∃! ψ : F ≅ F', (genericFiber X).mapIso ψ = h := by
  simp only [existsUnique_genericFiber_mapIso_eq_iff_forall_point,
    ← modifiedLattice_symm, Functor.mapBiprodIso_symm,
    modifiedLattice_biprodGenericIso_eq_localLattice_iff, forall_and]

/-- At a DVR stalk, direct sum combines the two multisets of Smith exponents,
including exponents of either sign and their multiplicities. -/
@[simp] theorem smithExponents_biprodGenericIso (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    smithExponents (biprodGenericIso g h) x = smithExponents g x + smithExponents h x := by
  rw [smithExponents_def, ← Submodule.latticeElementaryDivisors_map _ _
    (genericFiberBiprodEquiv E F), smithExponents_def, smithExponents_def,
    ← Submodule.latticeElementaryDivisors_prod]
  congr 1
  · exact map_modifiedLattice_biprodGenericIso g h x
  · exact map_localLattice_biprod E F x

variable [NoetherianSpace X]

/-- At a codimension-one point with Noetherian stalk, the determinant orders add.
The stalk need not be a DVR. -/
theorem coeff_determinantDivisor_biprodGenericIso (p : CodimensionOnePoint X)
    [IsNoetherianRing (X.presheaf.stalk (p : X))] :
    WeilDivisor.coeff (determinantDivisor (biprodGenericIso g h)) p =
      WeilDivisor.coeff (determinantDivisor g) p +
        WeilDivisor.coeff (determinantDivisor h) p := by
  simp only [coeff_determinantDivisor, Functor.mapBiprodIso_symm]
  have := krullDimLE_of_coheight_le p.property.le
  exact lengthIndex_biprodGenericIso _ _ _
    (Submodule.IsFullLattice.commensurable X.functionField _ _)
    (Submodule.IsFullLattice.commensurable X.functionField _ _)

/-- The determinant divisor of a direct sum is the sum of the determinant divisors
when all codimension-one stalks are Noetherian. -/
@[simp] theorem determinantDivisor_biprodGenericIso
    [∀ p : CodimensionOnePoint X, IsNoetherianRing (X.presheaf.stalk (p : X))] :
    determinantDivisor (biprodGenericIso g h) = determinantDivisor g + determinantDivisor h := by
  apply WeilDivisor.ext
  intro p
  rw [WeilDivisor.coeff_add, coeff_determinantDivisor_biprodGenericIso]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
