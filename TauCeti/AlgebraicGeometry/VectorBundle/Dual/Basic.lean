/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Duals of finite locally free sheaves

A finite locally free sheaf `E` on a scheme `X` is dualizable, with left dual its internal Hom
`𝓗om(E, 𝒪_X)` into the structure sheaf. The evaluation `E ⊗ 𝓗om(E, 𝒪_X) ⟶ 𝒪_X` is the evaluation
of the internal Hom, and the coevaluation is the preimage of the identity of `E` under the
dual-tensor comparison `𝓗om(E, 𝒪_X) ⊗ E ⟶ 𝓗om(E, E)`, which is invertible because `E` is finite
locally free (`AlgebraicGeometry.Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree`).

Consequently the symmetric monoidal category `FiniteLocallyFreeSheaf X` is rigid, and a
quasicoherent sheaf whose underlying module is finite locally free has the left dual
`𝓗om(E, 𝒪_X)` in the symmetric monoidal category `QuasicoherentSheaf X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual`: the dual `𝓗om(E, 𝒪_X)` of a finite
  locally free sheaf;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingDual`: the exact pairing between
  `E` and its dual;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingDualObj` and
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingObjDual`: the same pairing, and its
  swap, between the underlying sheaves of modules;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rigidCategory`: finite locally free sheaves
  form a rigid category;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeIsoDual`: the free sheaf on a finite type
  is isomorphic to its dual;
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.nonempty_hasLeftDual_of_isFiniteLocallyFree`: a
  finite locally free quasicoherent sheaf is dualizable in `QuasicoherentSheaf X`;
* `AlgebraicGeometry.Scheme.Modules.shortExact_map_tensorLeft`: tensoring with a finite locally
  free sheaf preserves short exact sequences of sheaves of modules.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

namespace FiniteLocallyFreeSheaf

/-- The dual `𝓗om(E, 𝒪_X)` of a finite locally free sheaf `E`: the internal Hom from `E` into the
structure sheaf, which is again finite locally free.

This is an abbreviation so that instance search sees its underlying internal Hom, and hence the
exact pairing of that sheaf with `E`. -/
abbrev dual (E : FiniteLocallyFreeSheaf X) : FiniteLocallyFreeSheaf X :=
  ⟨(ihom E.obj).obj (𝟙_ X.Modules),
    _root_.SheafOfModules.isFiniteLocallyFree_ihom_unit (R := X.sheaf) E.obj⟩

/-- The underlying sheaf of the dual of `E` is the internal Hom from `E` into `𝒪_X`. -/
@[simp]
theorem dual_obj (E : FiniteLocallyFreeSheaf X) :
    (dual E).obj = (ihom E.obj).obj (𝟙_ X.Modules) :=
  (rfl)

/-! Instance search sees through the abbreviation `dual E` to the internal Hom, so the instances
for the underlying sheaf of a finite locally free sheaf do not apply to `(dual E).obj`; they are
restated for it here. -/

/-- The dual of a finite locally free sheaf is locally free. -/
instance (E : FiniteLocallyFreeSheaf X) : (dual E).obj.IsLocallyFree :=
  (dual E).property.1

/-- The dual of a finite locally free sheaf is of finite presentation. -/
instance (E : FiniteLocallyFreeSheaf X) : (dual E).obj.IsFinitePresentation :=
  (dual E).property.2

/-- The dual of a finite locally free sheaf is of finite type. -/
instance (E : FiniteLocallyFreeSheaf X) : (dual E).obj.IsFiniteType :=
  -- As for any finite locally free sheaf, the underlying object is rebound with the type of
  -- sheaves of modules so that finite type follows from finite presentation.
  let F : _root_.SheafOfModules X.ringCatSheaf := (dual E).obj
  inferInstanceAs F.IsFiniteType

/-- The dual of a finite locally free sheaf is quasi-coherent. -/
instance (E : FiniteLocallyFreeSheaf X) : (dual E).obj.IsQuasicoherent :=
  -- As for any finite locally free sheaf, the underlying object is rebound with the type of
  -- sheaves of modules so that quasi-coherence follows from local freeness.
  let F : _root_.SheafOfModules X.ringCatSheaf := (dual E).obj
  have : F.IsLocallyFree := (dual E).property.1
  inferInstanceAs F.IsQuasicoherent

/-- In the category of sheaves of modules, the underlying sheaf of a finite locally free sheaf
`E` has left dual `𝓗om(E, 𝒪_X)`. The evaluation is the evaluation of the internal Hom, and the
coevaluation is the preimage of the identity of `E` under the invertible dual-tensor comparison. -/
abbrev exactPairingDualObj (E : FiniteLocallyFreeSheaf X) : ExactPairing (dual E).obj E.obj :=
  exactPairingOfIsIsoDualTensorIhom (Y := E.obj)

/-- In the category of sheaves of modules, the underlying sheaf of a finite locally free sheaf
`E` is left dual to `𝓗om(E, 𝒪_X)`, through the symmetry from `exactPairingDualObj`. Tensoring with
`𝓗om(E, 𝒪_X)` is then left adjoint to tensoring with `E`. -/
abbrev exactPairingObjDual (E : FiniteLocallyFreeSheaf X) : ExactPairing E.obj (dual E).obj :=
  letI := exactPairingDualObj E
  BraidedCategory.exactPairing_swap _ _

/-- A finite locally free sheaf `E` has left dual `𝓗om(E, 𝒪_X)`. The evaluation is the evaluation
of the internal Hom, and the coevaluation is the preimage of the identity of `E` under the
invertible dual-tensor comparison. -/
instance exactPairingDual (E : FiniteLocallyFreeSheaf X) : ExactPairing (dual E) E :=
  letI := exactPairingDualObj E
  ObjectProperty.exactPairingFullSubcategory _ _

/-- Finite locally free sheaves form a rigid category: the left and right duals of `E` are both
`𝓗om(E, 𝒪_X)`, the right duality obtained from the left one through the symmetry. -/
instance rigidCategory : RigidCategory (FiniteLocallyFreeSheaf X) :=
  letI : LeftRigidCategory (FiniteLocallyFreeSheaf X) := { leftDual E := ⟨dual E⟩ }
  BraidedCategory.rigidCategoryOfLeftRigidCategory

/-- The chosen left dual of a finite locally free sheaf is its dual `𝓗om(E, 𝒪_X)`. -/
@[simp]
theorem leftDual_eq_dual (E : FiniteLocallyFreeSheaf X) : (ᘁE) = dual E :=
  (rfl)

/-- The chosen right dual of a finite locally free sheaf is its dual `𝓗om(E, 𝒪_X)`. -/
@[simp]
theorem rightDual_eq_dual (E : FiniteLocallyFreeSheaf X) : (Eᘁ) = dual E :=
  (rfl)

/-- The evaluation `E ⊗ ᘁE ⟶ 𝒪_X` of the rigid structure is the evaluation of the internal Hom
`𝓗om(E, 𝒪_X)`. -/
theorem evaluation_leftDual_hom (E : FiniteLocallyFreeSheaf X) :
    (ε_ (ᘁE) E).hom = (ihom.ev E.obj).app (𝟙_ X.Modules) := by
  -- The chosen left dual is `dual E` by definition, but `ᘁE` cannot be rewritten under the
  -- dependent exact-pairing instance.
  change (ε_ (dual E) E).hom = _
  rw [ObjectProperty.exactPairingFullSubcategory_evaluation_hom]
  exact exactPairingOfIsIsoDualTensorIhom_evaluation

/-- The coevaluation `𝒪_X ⟶ ᘁE ⊗ E` of the rigid structure is the preimage of the identity of `E`
under the dual-tensor comparison `𝓗om(E, 𝒪_X) ⊗ E ⟶ 𝓗om(E, E)`. -/
theorem coevaluation_leftDual_hom (E : FiniteLocallyFreeSheaf X) :
    (η_ (ᘁE) E).hom = MonoidalClosed.id E.obj ≫ inv ((dualTensorIhom E.obj).app E.obj) := by
  -- As for the evaluation, the chosen left dual is `dual E` by definition.
  change (η_ (dual E) E).hom = _
  rw [ObjectProperty.exactPairingFullSubcategory_coevaluation_hom]
  exact exactPairingOfIsIsoDualTensorIhom_coevaluation

variable (X) in
/-- The free sheaf `𝒪_X^I` on a finite type is isomorphic to its dual `𝓗om(𝒪_X^I, 𝒪_X)`: the
inverse of `TauCeti.SheafOfModules.dualFreeIso`, which sends the basis sections of `𝒪_X^I` to the
dual basis sections `TauCeti.SheafOfModules.dualFreeι`. -/
def freeIsoDual (I : Type u) [Finite I] : free X I ≅ dual (free X I) :=
  ObjectProperty.isoMk _ (eqToIso (free_obj X I) ≪≫
    (SheafOfModules.dualFreeIso (R := X.sheaf) I).symm ≪≫ eqToIso (by rw [dual_obj, free_obj]; rfl))

/-- The underlying map of `freeIsoDual X I` is the inverse of
`TauCeti.SheafOfModules.dualFreeIso`, up to the identification `free_obj` of the underlying sheaf
of `free X I` with the free sheaf of modules. -/
theorem freeIsoDual_hom_hom (I : Type u) [Finite I] :
    (freeIsoDual X I).hom.hom =
      eqToHom (free_obj X I) ≫ (SheafOfModules.dualFreeIso (R := X.sheaf) I).inv ≫
        eqToHom (by rw [dual_obj, free_obj]; rfl) :=
  (rfl)

end FiniteLocallyFreeSheaf

namespace QuasicoherentSheaf

/-- A quasicoherent sheaf whose underlying module is finite locally free has a left dual in the
symmetric monoidal category `QuasicoherentSheaf X`, namely `𝓗om(E, 𝒪_X)` with the exact pairing of
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingDual`. -/
theorem nonempty_hasLeftDual_of_isFiniteLocallyFree (E : QuasicoherentSheaf X)
    (hE : Scheme.Modules.isFiniteLocallyFree X E.obj) : Nonempty (HasLeftDual E) :=
  let F : FiniteLocallyFreeSheaf X := ⟨E.obj, hE⟩
  -- `QuasicoherentSheaf X` is a full subcategory of `X.Modules`, so the pairing is restricted
  -- from the underlying pairing in `X.Modules` of the finite locally free sheaf `F`.
  letI : ExactPairing (FiniteLocallyFreeSheaf.dual F).obj F.obj :=
    exactPairingOfIsIsoDualTensorIhom (Y := F.obj)
  ⟨{ leftDual := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj (FiniteLocallyFreeSheaf.dual F)
     exact := @ObjectProperty.exactPairingFullSubcategory X.Modules _ _ _
      (Scheme.Modules.isMonoidal_isQuasicoherent X) _ E this }⟩

end QuasicoherentSheaf

end

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}}

/-- Tensoring with a finite locally free sheaf `E` preserves short exact sequences of sheaves of
modules: `E` is dualizable, so tensoring with it is right adjoint to tensoring with its dual, as
well as a left adjoint. -/
theorem shortExact_map_tensorLeft (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) : (S.map (tensorLeft E)).ShortExact := by
  let : ExactPairing ((ihom E).obj (𝟙_ X.Modules)) E :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := E)
  let : ExactPairing E ((ihom E).obj (𝟙_ X.Modules)) :=
    BraidedCategory.exactPairing_swap _ _
  have : Limits.PreservesLimits (tensorLeft E) :=
    (tensorLeftAdjunction E ((ihom E).obj (𝟙_ X.Modules))).rightAdjoint_preservesLimits
  exact hS.map_of_exact (tensorLeft E)

end AlgebraicGeometry.Scheme.Modules
