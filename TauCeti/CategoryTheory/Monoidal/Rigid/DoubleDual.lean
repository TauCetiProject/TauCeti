/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# The double-dual map in a closed braided monoidal category

For closed `A` and `[A, D]` in a braided monoidal category, the map
`doubleDualMapTo A D` transposes braided evaluation into `D`.
It is natural in `A` between objects with these
closedness assumptions. Taking `D = 𝟙_ C` gives the usual double-dual map.

Let `C` be a braided monoidal category and `Y` an object for which both `Y` and its internal dual
`Yᵛ := (Y ⟶[C] 𝟙_ C)` are closed. The *double-dual map*

```text
Y ⟶ (Yᵛ ⟶[C] 𝟙_ C)
```

is the transpose of the braided evaluation `Yᵛ ⊗ Y ⟶ Y ⊗ Yᵛ ⟶ 𝟙_ C`. For modules over a
commutative ring it is the evaluation map `m ↦ (φ ↦ φ m)` into the double dual, `Module.Dual.eval`
in Mathlib; for sheaves of modules it is the map `𝓔 ⟶ 𝓗om(𝓗om(𝓔, 𝒪), 𝒪)`.

The map is natural in `Y`, satisfies the triangle identity `Yᵛ ⟶ Yᵛᵛᵛ ⟶ Yᵛ` in a symmetric
monoidal category, commutes with braided monoidal functors up to their internal Hom
comparisons, and it is an isomorphism whenever `Y` has a left or a right dual. So in
a closed symmetric monoidal category such as `QCoh(X)` or modules over a commutative ring, every
dualizable object is canonically isomorphic to its double dual, with the duals computed by
internal homs into the unit. The `IsIso` instances are found by instance search, so
`asIso (doubleDualMap Y)` is available for any object with a `HasLeftDual` or `HasRightDual`
instance, for example a finite projective module.

## Main declarations

* `TauCeti.doubleDualMapTo`: the biduality map `A ⟶ ((A ⟶[C] D) ⟶[C] D)` for a target `D`;
* `TauCeti.whiskerLeft_doubleDualMapTo_comp_ev` and `TauCeti.doubleDualMapTo_naturality`:
  its evaluation rule and naturality in `A`;
* `TauCeti.uncurry_doubleDualMapTo`: uncurrying gives the braided evaluation into `D`;
* `TauCeti.doubleDualMapTo_unit`: the specialization to `D = 𝟙_ C` is `doubleDualMap`;
* `TauCeti.doubleDualMap`: the canonical map `Y ⟶ ((Y ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)`, characterized by
  `TauCeti.whiskerLeft_doubleDualMap_comp_ev`;
* `TauCeti.doubleDualMap_comp_whiskerRight_comp_ev`: evaluating the double dual at a global
  section `t` of the dual is the morphism `Y ⟶ 𝟙_ C` of `t`;
* `TauCeti.doubleDualMap_naturality`: its naturality in `Y`;
* `CategoryTheory.Functor.map_doubleDualMap_comp_ihomComparison_app`: a braided monoidal functor
  carries the double-dual map of `Y` to that of its image, up to the comparisons of duals;
* `TauCeti.isIso_doubleDualMap_of_iso`: invertibility of the double-dual map transports along
  isomorphisms;
* `TauCeti.doubleDualMap_comp_pre_doubleDualMap`: in a symmetric monoidal category, the triangle
  identity relating the double-dual maps of `Y` and of `Yᵛ`;
* `TauCeti.doubleDualMap_comp_pre_ihomUnitIso_inv_app`: its form for a chosen left dual `D`, the
  transpose of the braided pairing `D ⊗ Y ⟶ 𝟙_ C`;
* `TauCeti.isIso_doubleDualMap_of_exactPairing`, `TauCeti.isIso_doubleDualMap` and
  `TauCeti.isIso_doubleDualMap_of_hasRightDual`: it is an isomorphism for an object with a left or
  a right dual;
* `TauCeti.isIso_doubleDualMap_ihomUnit`: in a symmetric monoidal category, if the double-dual map
  of `Y` is an isomorphism, so is that of `Yᵛ`.

## References

* [A. Dold and D. Puppe, *Duality, trace, and transfer*][doldpuppe1980], §1
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C]

section Map

variable (Y : C) [Closed Y] [Closed (Y ⟶[C] 𝟙_ C)]

/-- The canonical map `Y ⟶ ((Y ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)` from an object to its double dual: the
transpose of the evaluation `(Y ⟶[C] 𝟙_ C) ⊗ Y ⟶ Y ⊗ (Y ⟶[C] 𝟙_ C) ⟶ 𝟙_ C`, braided so that the
dual acts on the left. -/
def doubleDualMap : Y ⟶ ((Y ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) :=
  curry ((β_ (Y ⟶[C] 𝟙_ C) Y).hom ≫ (ihom.ev Y).app (𝟙_ C))

section Target

variable (A D : C) [Closed A] [Closed (A ⟶[C] D)]

/-- The transpose of evaluation into `D` with the two factors exchanged. -/
def doubleDualMapTo : A ⟶ ((A ⟶[C] D) ⟶[C] D) :=
  curry ((β_ (A ⟶[C] D) A).hom ≫ (ihom.ev A).app D)

/-- Uncurrying recovers evaluation after the exchange of factors. -/
@[simp]
theorem uncurry_doubleDualMapTo :
    uncurry (doubleDualMapTo A D) = (β_ (A ⟶[C] D) A).hom ≫ (ihom.ev A).app D :=
  uncurry_curry _

/-- Evaluation of the biduality map for `D` is evaluation after exchanging the factors. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_doubleDualMapTo_comp_ev :
    (A ⟶[C] D) ◁ doubleDualMapTo A D ≫ (ihom.ev (A ⟶[C] D)).app D =
      (β_ (A ⟶[C] D) A).hom ≫ (ihom.ev A).app D :=
  whiskerLeft_curry_ihom_ev_app _ _ _

end Target

/-- The biduality map is natural in `A` for fixed target `D`, with precomposition twice. -/
theorem doubleDualMapTo_naturality (D : C) {A A' : C} [Closed A] [Closed (A ⟶[C] D)]
    [Closed A'] [Closed (A' ⟶[C] D)] (f : A ⟶ A') :
    f ≫ doubleDualMapTo A' D = doubleDualMapTo A D ≫ (pre ((pre f).app D)).app D := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app, uncurry_doubleDualMapTo, uncurry_doubleDualMapTo]
  rw [braiding_naturality_right_assoc, braiding_naturality_left_assoc, id_tensor_pre_app_comp_ev]

/-- For the unit, the map is the usual double-dual map. -/
@[simp]
theorem doubleDualMapTo_unit : doubleDualMapTo Y (𝟙_ C) = doubleDualMap Y := by
  rfl

/-- Evaluation characterizes the double-dual map: evaluating the double dual of `y` at `φ` is
evaluating `φ` at `y`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_doubleDualMap_comp_ev :
    (Y ⟶[C] 𝟙_ C) ◁ doubleDualMap Y ≫ (ihom.ev (Y ⟶[C] 𝟙_ C)).app (𝟙_ C) =
      (β_ (Y ⟶[C] 𝟙_ C) Y).hom ≫ (ihom.ev Y).app (𝟙_ C) := by
  simpa only [doubleDualMapTo_unit] using whiskerLeft_doubleDualMapTo_comp_ev Y (𝟙_ C)

/-- Uncurrying the double-dual map gives the braided evaluation. -/
@[simp]
theorem uncurry_doubleDualMap :
    uncurry (doubleDualMap Y) = (β_ (Y ⟶[C] 𝟙_ C) Y).hom ≫ (ihom.ev Y).app (𝟙_ C) := by
  simpa only [doubleDualMapTo_unit] using uncurry_doubleDualMapTo Y (𝟙_ C)

/-- Evaluating the double dual at a global section `t : 𝟙_ C ⟶ (Y ⟶[C] 𝟙_ C)` of the dual is the
morphism `uncurry' t : Y ⟶ 𝟙_ C` that `t` names: `y ↦ t(y)`. -/
theorem doubleDualMap_comp_whiskerRight_comp_ev (t : 𝟙_ C ⟶ (Y ⟶[C] 𝟙_ C)) :
    doubleDualMap Y ≫ (λ_ _).inv ≫ t ▷ _ ≫ (ihom.ev (Y ⟶[C] 𝟙_ C)).app (𝟙_ C) = uncurry' t := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whiskerLeft_doubleDualMap_comp_ev,
    braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc, uncurry', uncurry_eq]

end Map

/-- The double-dual map is natural: for `f : Y ⟶ Y'`, following `f` by the double-dual map of
`Y'` is the double-dual map of `Y` followed by the double transpose of `f`, obtained by
precomposing twice. -/
theorem doubleDualMap_naturality {Y Y' : C} [Closed Y] [Closed (Y ⟶[C] 𝟙_ C)] [Closed Y']
    [Closed (Y' ⟶[C] 𝟙_ C)] (f : Y ⟶ Y') :
    f ≫ doubleDualMap Y' =
      doubleDualMap Y ≫ (pre ((pre f).app (𝟙_ C))).app (𝟙_ C) := by
  simpa only [doubleDualMapTo_unit] using doubleDualMapTo_naturality (𝟙_ C) f

/-- Invertibility of the double-dual map transports along isomorphisms: by naturality, the
double-dual map of `Y'` is that of `Y` conjugated by `e` and its double transpose. -/
theorem isIso_doubleDualMap_of_iso {Y Y' : C} [Closed Y] [Closed (Y ⟶[C] 𝟙_ C)] [Closed Y']
    [Closed (Y' ⟶[C] 𝟙_ C)] (e : Y ≅ Y') [IsIso (doubleDualMap Y)] :
    IsIso (doubleDualMap Y') := by
  have h : doubleDualMap Y' =
      e.inv ≫ doubleDualMap Y ≫ (pre ((pre e.hom).app (𝟙_ C))).app (𝟙_ C) := by
    rw [← doubleDualMap_naturality, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- **The double-dual map under a braided monoidal functor.** For a braided monoidal functor `F`,
the image of the double-dual map of `Y`, followed by the comparison `F Yᵛᵛ ⟶ (F Yᵛ)ᵛ` of duals, is
the double-dual map of `F Y` followed by the dual of the comparison `F Yᵛ ⟶ (F Y)ᵛ`. The comparison
of duals is the internal Hom comparison `Functor.ihomComparison` at the unit, followed by the unit
comparison `F (𝟙_ C) ⟶ 𝟙_ D`. -/
@[reassoc]
theorem _root_.CategoryTheory.Functor.map_doubleDualMap_comp_ihomComparison_app {D : Type*}
    [Category D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided] (Y : C)
    [Closed Y] [Closed (Y ⟶[C] 𝟙_ C)] [Closed (F.obj Y)] [Closed (F.obj (Y ⟶[C] 𝟙_ C))]
    [Closed (F.obj Y ⟶[D] 𝟙_ D)] :
    F.map (doubleDualMap Y) ≫ (F.ihomComparison (Y ⟶[C] 𝟙_ C)).app (𝟙_ C) ≫
        (ihom (F.obj (Y ⟶[C] 𝟙_ C))).map (Functor.OplaxMonoidal.η F) =
      doubleDualMap (F.obj Y) ≫ (pre (B := F.obj (Y ⟶[C] 𝟙_ C))
        ((F.ihomComparison Y).app (𝟙_ C) ≫ (ihom (F.obj Y)).map (Functor.OplaxMonoidal.η F))).app
          (𝟙_ D) := by
  -- both sides evaluate `φ ⊗ y` to `F (φ y)`: compare the uncurried forms
  apply uncurry_injective
  rw [uncurry_eq, uncurry_eq, MonoidalCategory.whiskerLeft_comp_assoc,
    Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc,
    whiskerLeft_doubleDualMap_comp_ev, F.map_comp_assoc, Functor.LaxBraided.braided_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, id_tensor_pre_app_comp_ev, whisker_exchange_assoc,
    whiskerLeft_doubleDualMap_comp_ev, braiding_naturality_left_assoc,
    Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev]

section IsIso

variable {Y : C} [Closed Y] [Closed (Y ⟶[C] 𝟙_ C)]

/-- For a left dual `D` of `Y`, identifying `(Y ⟶[C] 𝟙_ C)` with `D` through
`TauCeti.ihomUnitIso` turns the double-dual map into the transpose of the braided pairing
`D ⊗ Y ⟶ Y ⊗ D ⟶ 𝟙_ C`. -/
theorem doubleDualMap_comp_pre_ihomUnitIso_inv_app (D : C) [ExactPairing D Y] [Closed D] :
    doubleDualMap Y ≫ (pre (ihomUnitIso D Y).inv).app (𝟙_ C) =
      curry ((β_ D Y).hom ≫ ε_ D Y) := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_doubleDualMap, uncurry_curry, braiding_naturality_left_assoc,
    whiskerLeft_ihomUnitIso_inv_comp_ev]

/-- The double-dual map of an object with a left dual `D` is an isomorphism: `Y` is a left dual
of `(Y ⟶[C] 𝟙_ C)`, and the double-dual map is the inverse of the comparison
`TauCeti.ihomUnitIso` for that pairing. -/
theorem isIso_doubleDualMap_of_exactPairing (D : C) [ExactPairing D Y] :
    IsIso (doubleDualMap Y) := by
  -- `(Y ⟶[C] 𝟙_ C)` is a left dual of `Y` with the internal-hom evaluation; swap it.
  let := exactPairingIhomUnit D Y
  let := exactPairing_swap (Y ⟶[C] 𝟙_ C) Y
  have h : doubleDualMap Y = (ihomUnitIso Y (Y ⟶[C] 𝟙_ C)).inv := by
    rw [ihomUnitIso_inv, doubleDualMap]
    congr 1
    -- By definition of `exactPairing_swap`, the evaluation of the swapped pairing is the
    -- braiding followed by the evaluation of `exactPairingIhomUnit D Y`, which is the
    -- internal-hom evaluation.
    exact congrArg ((β_ (Y ⟶[C] 𝟙_ C) Y).hom ≫ ·) (exactPairingIhomUnit_evaluation D Y).symm
  rw [h]
  infer_instance

/-- The double-dual map of an object with a left dual is an isomorphism. -/
instance isIso_doubleDualMap [HasLeftDual Y] : IsIso (doubleDualMap Y) :=
  isIso_doubleDualMap_of_exactPairing (ᘁY)

/-- The double-dual map of an object with a right dual is an isomorphism. -/
instance isIso_doubleDualMap_of_hasRightDual [HasRightDual Y] : IsIso (doubleDualMap Y) :=
  letI : HasLeftDual Y := hasLeftDualOfHasRightDual
  isIso_doubleDualMap

end IsIso

end Braided

/-- **Triangle identity of dualization.** In a symmetric monoidal category, the double-dual map
of the dual `Yᵛ` followed by the dual of the double-dual map of `Y` is the identity of `Yᵛ`. -/
@[reassoc (attr := simp)]
theorem doubleDualMap_comp_pre_doubleDualMap [SymmetricCategory C] (Y : C) [Closed Y]
    [Closed (Y ⟶[C] 𝟙_ C)] [Closed ((Y ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)] :
    doubleDualMap (Y ⟶[C] 𝟙_ C) ≫ (pre (doubleDualMap Y)).app (𝟙_ C) = 𝟙 _ := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_doubleDualMap, braiding_naturality_left_assoc,
    whiskerLeft_doubleDualMap_comp_ev, SymmetricCategory.symmetry_assoc, uncurry_id_eq_ev]

/-- In a symmetric monoidal category, if the double-dual map of `Y` is an isomorphism then so is
that of its dual `Yᵛ`: by the triangle identity it is the inverse of the dual of the double-dual
map of `Y`. -/
instance isIso_doubleDualMap_ihomUnit [SymmetricCategory C] (Y : C) [Closed Y]
    [Closed (Y ⟶[C] 𝟙_ C)] [Closed ((Y ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)] [IsIso (doubleDualMap Y)] :
    IsIso (doubleDualMap (Y ⟶[C] 𝟙_ C)) := by
  have h : doubleDualMap (Y ⟶[C] 𝟙_ C) = inv ((pre (doubleDualMap Y)).app (𝟙_ C)) := by
    rw [← cancel_mono ((pre (doubleDualMap Y)).app (𝟙_ C)), doubleDualMap_comp_pre_doubleDualMap,
      IsIso.inv_hom_id]
  rw [h]
  infer_instance

end TauCeti
