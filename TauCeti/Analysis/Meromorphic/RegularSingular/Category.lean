/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import TauCeti.Analysis.Meromorphic.RegularSingular.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# The category of regular singular q-difference modules

For a complex unit `q`, regular singular `q`-difference modules over `ℂ({z})` form a full
subcategory `(isRegularSingular q).FullSubcategory` of
`FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom`.
Because regular singularity is closed under isomorphisms, subobjects, quotients, direct sums,
tensor products, duals, and contains the zero module and unit module, this full subcategory is
both an abelian category (with exact inclusion into all difference modules) and a rigid symmetric
monoidal category.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003),
  §2.1.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TauCeti.FrobeniusModuleCat

open holomorphicStructureSheaf

/-- The object property selecting regular singular `q`-difference modules over `ℂ({z})`. -/
def isRegularSingular (q : ℂˣ) :
    ObjectProperty (FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom) :=
  fun M ↦ M.IsRegularSingular

@[simp] theorem isRegularSingular_iff {q : ℂˣ}
    {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom} :
    isRegularSingular q M ↔ M.IsRegularSingular := Iff.rfl

instance (q : ℂˣ) : (isRegularSingular q).IsClosedUnderIsomorphisms where
  of_iso e h := (isRegularSingular_iff_of_iso e).mp h

instance (q : ℂˣ) : (isRegularSingular q).ContainsZero where
  exists_zero := by
    let Z := (MatrixDifferenceSystem.ofConstant q (1 : GL (Fin 0) ℂ)).toFrobeniusModule
    have : IsEmpty (Fin (MatrixDifferenceSystem.ofConstant q (1 : GL (Fin 0) ℂ)).size) := by
      rw [MatrixDifferenceSystem.ofConstant_size]
      infer_instance
    -- The carrier of `Z` is the space of functions on the empty index type `Fin 0`.
    have : Subsingleton Z.carrier := inferInstanceAs (Subsingleton (Fin _ → meromorphicGerms ℂ 0))
    refine ⟨Z, Limits.IsZero.mk (fun Y ↦ ⟨⟨0⟩, fun f ↦ hom_ext (ModuleCat.hom_ext
        (LinearMap.ext fun x ↦ ?_))⟩) (fun Y ↦ ⟨⟨0⟩, fun f ↦ hom_ext (ModuleCat.hom_ext
        (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))⟩),
      MatrixDifferenceSystem.isRegularSingular_ofConstant q (1 : GL (Fin 0) ℂ)⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero]

instance (q : ℂˣ) : (isRegularSingular q).IsClosedUnderSubobjects where
  prop_of_mono {M N} f _ hN := by
    have : Mono ((forget _).map f) := inferInstance
    exact IsRegularSingular.of_injective hN f ((ModuleCat.mono_iff_injective _).mp this)

instance (q : ℂˣ) : (isRegularSingular q).IsClosedUnderQuotients where
  prop_of_epi {M N} f _ hM := by
    have : Epi ((forget _).map f) := inferInstance
    exact IsRegularSingular.of_surjective hM f ((ModuleCat.epi_iff_surjective _).mp this)

instance (q : ℂˣ) : (isRegularSingular q).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ hM hN ↦
    IsRegularSingular.biprod hM hN

instance (q : ℂˣ) : (isRegularSingular q).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

instance (q : ℂˣ) : (isRegularSingular q).IsMonoidal where
  prop_unit := by
    refine hasInvariantLattice_of_systemMatrix_eq_map
      (ρ := (holomorphicStructureSheaf.rescale q).toRingEquiv) (toMeromorphicGerms_rescale q)
      (Module.Basis.singleton Unit (meromorphicGerms ℂ 0)) (1 : GL Unit _) ?_
    rw [map_one]
    exact systemMatrix_tensorUnit
      (σ := (meromorphicGerms.rescale q).toRingEquiv.toRingHom)
  prop_tensor _ _ hM hN := IsRegularSingular.tensor hM hN

instance (q : ℂˣ) : HasDuals (isRegularSingular q) where
  le_isFiniteProjective M hM := by
    have _ := HasInvariantLattice.finiteDimensional hM
    rw [← isFG_eq_isFiniteProjective]
    exact isFG_iff.mpr inferInstance
  prop_dual _ _ _ hM := IsRegularSingular.dual hM

/-- A short complex of regular singular `q`-difference modules is short exact precisely when its
image in all `q`-difference modules is short exact. -/
theorem shortExact_map_ι_isRegularSingular_iff (q : ℂˣ)
    (S : ShortComplex (isRegularSingular q).FullSubcategory) :
    (S.map (isRegularSingular q).ι).ShortExact ↔ S.ShortExact :=
  ShortExact.shortExact_map_iff (isRegularSingular q).ι

end TauCeti.FrobeniusModuleCat
