/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.RingTheory.Kaehler.Separable

/-!
# Algebra structures induced by a scheme over an affine base

For a scheme `X` over `Spec k`, this file records the canonical `k`-algebra structures on the
function field of an integral `X`, on its stalks, and on its residue fields. It also proves that
the base, stalk, and function-field algebra structures form a scalar tower.

## Main definitions and results

* `Scheme.baseRingToFunctionField`: the canonical map from the base ring to the function field.
* `Scheme.Hom.functionFieldMap_algebraMap_of_comp_eq`: compatibility with a change of base rings
  in a commuting square of schemes.
* `Scheme.globalRationalFunctionsEquivFunctionField`: global rational functions as a module
  over the base ring.
* `Scheme.germToFunctionField_baseRingToStructurePresheaf_app`: a scalar, seen as a section over a
  nonempty open, has germ the scalar in the function field.
* `Scheme.baseRingToStalk`: the canonical map from the base ring to a stalk.
* `TauCeti.AlgebraicGeometry.Scheme.stalkBaseAlgebra_genericPoint`: the canonical base algebra
  on the generic stalk agrees with that on the function field.
* `TauCeti.AlgebraicGeometry.Scheme.baseRingToStalk_eq_stalkMap_comp`: the map from the base
  ring to a stalk factors through the localization at the image point and the stalk map of the
  structure morphism.
* `TauCeti.AlgebraicGeometry.Scheme.isScalarTower_globalSections_residueField`: compatibility of
  the base, global-function, and residue-field algebra structures.
* `Scheme.functionFieldBaseAlgebra_toSpecΓ`: the function-field algebra induced by the
  canonical map to the spectrum of global functions is induced by taking the generic germ.
* `Scheme.isSeparable_globalSections_of_isSeparable_residueField`: when the global
  functions form a field they embed in each residue field, and are separable over the
  ground field if any residue field is separable over it.
* `Scheme.fromSpecStalk_comp_over`: the spectrum of a stalk maps to `X` over the affine base.
* `Scheme.fromSpecResidueField_comp_over`: the spectrum of a residue field maps to `X` over the
  affine base.
* `Scheme.specMap_comp_fromSpecStalk_genericPoint_comp_over_iff`: a map of function fields is a
  `k`-algebra map exactly when it gives a morphism over the affine base between the spectra of the
  function fields; `Scheme.specMap_comp_fromSpecStalk_genericPoint_comp_over` is one direction.
* `Scheme.Hom.functionFieldAlgHom`: conversely, the pullback of rational functions along a
  dominant morphism over the affine base is a `k`-algebra map of function fields.
* `Scheme.Hom.functionFieldAlgEquiv`: when that pullback is an isomorphism, for instance along a
  modification or an open immersion, it is a `k`-algebra isomorphism of function fields.
* `Scheme.Hom.residueFieldMap_algebraMap`: the residue field maps of a morphism over the affine
  base are compatible with the base-ring algebra structures;
  `Scheme.Hom.residueFieldMap_algebraMap_of_comp_eq` is the version for a change of base rings.
* `Scheme.Hom.residueFieldAlgEquivOfIsIsoResidueFieldMap`: a morphism over the affine base inducing
  an isomorphism of residue fields at a point identifies them as algebras over the base ring.
* `Scheme.Hom.stalkMap_algebraMap`: the stalk maps of a morphism over the affine base are
  compatible with the base-ring algebra structures.
* `TauCeti.AlgebraicGeometry.Scheme.stalkSpecializes_algebraMap`: over a base ring `k`, the
  specialization map is a map of `k`-algebras.
* `Scheme.Hom.stalkAlgHom`: for a morphism `f` over `Spec k` with `f x = y`, the pullback of germs
  `𝒪_{Y,y} → 𝒪_{X,x}` as a map of `k`-algebras, respecting identity and composition.
* `Scheme.Hom.stalkAlgEquivOfIsOpenImmersion`: an open immersion over `Spec k` identifies the
  local rings as `k`-algebras.
* `Scheme.baseStalkResidueFieldIsScalarTower`: compatibility of the base, stalk, and residue-field
  algebra structures.
* `Scheme.algebraMap_residueField_surjective_iff`: `k → κ(x)` is surjective exactly when `k` maps
  onto the residue field of the local ring `𝒪_{X,x}`.
* `Scheme.algebraMap_residueField_apply`: the image of a scalar in `κ(x)` is the value at `x` of the
  corresponding global function.
* `Scheme.baseStalkFunctionFieldIsScalarTower`: compatibility of the base, stalk, and
  function-field algebra structures.
* `TauCeti.AlgebraicGeometry.formallyUnramified_residueField`: a residue field separable over the
  base ring is formally unramified over it.
* `Scheme.residueFieldBaseAlgebra_eq_compHom`: the base-ring algebra structure on a residue field
  is the one used by Mathlib's `Scheme.Hom.residueDegree_eq_finrank`.
* `Scheme.residueDegree_over_eq_finrank`: the residue degree over a field is the dimension
  for this algebra structure.
* `Scheme.Hom.residueFieldAlgEquivOfIsOpenImmersion`: an affine open immersion over `Spec k`
  identifies the residue fields of `X` with those of the chart as `k`-algebras.
* `Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion`: the function field of an integral scheme
  over `Spec k` is, as a `k`-algebra, the fraction field of any affine chart over `Spec k`.
* `TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing`: an integral scheme over `Spec k`
  has a nonempty affine open `U` whose sections are a `k`-algebra with fraction field the function
  field, compatibly with the structure morphism.
* `TauCeti.AlgebraicGeometry.finiteType_sections_of_locallyOfFiniteType`: if `X` is locally of
  finite type over `Spec k`, the functions on every affine open form a finitely generated
  `k`-algebra.
* `TauCeti.AlgebraicGeometry.essFiniteType_stalk`: if `X` is locally of finite type over
  `Spec k`, every local ring of `X` is essentially of finite type over `k`.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

section CommRing

variable (k : Type u) [CommRing k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- The canonical map from the base ring of a scheme to its function field. It is the pullback
to global sections followed by the inclusion of global functions into rational functions. -/
def baseRingToFunctionField [IsIntegral X] :
    k →+* X.functionField :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  (X.germToFunctionField ⊤).hom.comp (Scheme.Modules.baseRingToGlobalSections k X)

/-- The base-ring map to the function field sends a scalar to the rational function induced by
the corresponding global function. -/
@[simp]
lemma baseRingToFunctionField_apply [IsIntegral X] (c : k) :
    haveI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
    Scheme.baseRingToFunctionField k X c =
      X.germToFunctionField ⊤ (Scheme.Modules.baseRingToGlobalSections k X c) := by
  rfl

/-- The base-ring map to the function field factors through the sections over any nonempty open
`U`: pull functions on `Spec k` back to `Γ(X, U)` along the structure morphism, then pass to
rational functions. -/
lemma baseRingToFunctionField_eq_comp_appLE [IsIntegral X]
    (U : X.Opens) [Nonempty U] :
    Scheme.baseRingToFunctionField k X = (X.germToFunctionField U).hom.comp
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U le_top).hom := by
  have h : (X ↘ Spec (.of k)).appLE ⊤ U le_top ≫ X.germToFunctionField U =
      (X ↘ Spec (.of k)).appTop ≫ X.germToFunctionField ⊤ := by
    simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    -- What remains compares germs on `(X ↘ Spec k) ⁻¹ᵁ ⊤` and on `⊤`, which are the same open
    -- by definition; rewriting along `Scheme.Hom.preimage_top` would need to transport the
    -- membership proof inside `germ`.
    rfl
  ext c
  rw [Scheme.baseRingToFunctionField_apply, Scheme.Modules.baseRingToGlobalSections_apply]
  exact congr($h ((Scheme.ΓSpecIso (.of k)).inv c)).symm

/-- The function field of an integral scheme over `Spec k` is canonically a `k`-algebra. -/
instance (priority := 900) functionFieldBaseAlgebra
    [IsIntegral X] : Algebra k X.functionField :=
  (Scheme.baseRingToFunctionField k X).toAlgebra

/-- The canonical map from the base ring of a scheme to its stalk at `x`. -/
def baseRingToStalk (x : X) : k →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x trivial).hom.comp (Scheme.Modules.baseRingToGlobalSections k X)

/-- The image of a base-ring element in a stalk is the germ of the corresponding global
function. -/
@[simp]
lemma baseRingToStalk_apply (x : X) (c : k) :
    Scheme.baseRingToStalk k X x c =
      X.presheaf.germ ⊤ x trivial (Scheme.Modules.baseRingToGlobalSections k X c) :=
  by simp only [Scheme.baseRingToStalk, RingHom.comp_apply]

/-- On an affine preimage, the base-ring map into the original stalk factors through
the germ of the base and the stalk map of the morphism. -/
theorem Hom.baseRingToStalk_comp_stalkIso_hom_eq_germ_comp_stalkMap
    {Y S : Scheme.{u}} (f : Y ⟶ S) {U : S.Opens} (hU : IsAffineOpen U)
    (x : (f ⁻¹ᵁ U).toScheme) :
    let W := f ⁻¹ᵁ U
    let := f.preimageOverAffineOpen hU
    CommRingCat.ofHom (W.toScheme.baseRingToStalk Γ(S, U) x) ≫ (W.stalkIso x).hom =
      S.presheaf.germ U (f (W.ι x)) x.property ≫ f.stalkMap (W.ι x) := by
  intro W _
  have hx : x ∈ (⊤ : W.toScheme.Opens) := TopologicalSpace.Opens.mem_top x
  have hgerm : W.topIso.inv ≫ W.toScheme.presheaf.germ ⊤ x hx ≫ (W.stalkIso x).hom =
      Y.presheaf.germ W (W.ι x) x.property := by
    refine (congrArg (W.topIso.inv ≫ ·) (W.germ_stalkIso_hom (V := ⊤) x hx)).trans ?_
    rw [Scheme.Opens.topIso_inv]
    exact Y.presheaf.germ_res' (eqToHom W.ι_image_top).op (W.ι x) ⟨x, hx, rfl⟩
  refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
  have hbase : Scheme.Modules.baseRingToGlobalSections Γ(S, U) W.toScheme r =
      W.topIso.inv (f.app U r) := f.baseRingToGlobalSections_preimage hU r
  have hpoint : (W.stalkIso x).hom (W.toScheme.baseRingToStalk Γ(S, U) x r) =
      f.stalkMap (W.ι x) (S.presheaf.germ U (f (W.ι x)) x.property r) := by
    rw [Scheme.baseRingToStalk_apply, hbase]
    simpa only [CommRingCat.comp_apply] using (ConcreteCategory.congr_hom hgerm (f.app U r)).trans
      (f.germ_stalkMap_apply U (W.ι x) x.property r).symm
  rw [CommRingCat.comp_apply, CommRingCat.ofHom_apply]
  exact hpoint.trans (CommRingCat.comp_apply (S.presheaf.germ U (f (W.ι x)) x.property)
    (f.stalkMap (W.ι x)) r).symm

/-- Every stalk of a scheme over `Spec k` is canonically a `k`-algebra. -/
instance (priority := 900) stalkBaseAlgebra (x : X) :
    Algebra k (X.presheaf.stalk x) :=
  (Scheme.baseRingToStalk k X x).toAlgebra

/-- The residue field at a point of a scheme over `Spec k` is canonically a `k`-algebra. -/
instance (priority := 900) residueFieldBaseAlgebra (x : X) :
    Algebra k (X.residueField x) :=
  ((X.residue x).hom.comp (Scheme.baseRingToStalk k X x)).toAlgebra

variable {k X} in
/-- If the residue field `κ(x)` of a scheme over a commutative ring `k` is separable over `k`, it is
formally unramified over `k`. -/
instance _root_.TauCeti.AlgebraicGeometry.formallyUnramified_residueField (x : X)
    [Algebra.IsSeparable k (X.residueField x)] : Algebra.FormallyUnramified k (X.residueField x) :=
  Algebra.FormallyUnramified.of_isSeparable' k _

/-- The base-ring action on a local ring factors through the sections on any
neighbourhood of the point. -/
lemma isScalarTower_base_section_stalk {U : X.Opens}
    (x : U) :
    letI : Algebra k Γ(X, U) :=
      ((X.baseRingToStructurePresheaf k).app (.op U)).hom.toAlgebra
    IsScalarTower k Γ(X, U) (X.presheaf.stalk x) := by
  let : Algebra k Γ(X, U) :=
    ((X.baseRingToStructurePresheaf k).app (.op U)).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro r
  -- Expose the chosen section algebra: its map is the base map restricted to `U`.
  change X.baseRingToStalk k x r =
    X.presheaf.germ U x x.property ((X.baseRingToStructurePresheaf k).app (.op U) r)
  rw [Scheme.baseRingToStalk_apply, Scheme.baseRingToStructurePresheaf_app]
  exact (X.presheaf.germ_res_apply U.leTop x x.property _).symm

/-- The residue field at a point is canonically an algebra over its stalk. -/
instance residueFieldStalkAlgebra (x : X) :
    Algebra (X.presheaf.stalk x) (X.residueField x) :=
  (X.residue x).hom.toAlgebra

/-- The algebra map to the function field is the canonical composite from the base ring. -/
@[simp]
lemma algebraMap_functionField_eq_baseRingToFunctionField
    [IsIntegral X] : algebraMap k X.functionField = Scheme.baseRingToFunctionField k X :=
  rfl

variable {k X} in
/-- A scalar `r` of the base ring, seen as a section of the structure sheaf of an integral scheme
over a nonempty open, has germ `r` in the function field. Not a simp lemma: simp already proves
it by unfolding `Scheme.baseRingToStructurePresheaf_app` and `Scheme.baseRingToFunctionField_apply`.
-/
theorem germToFunctionField_baseRingToStructurePresheaf_app [IsIntegral X] (U : X.Opens)
    [Nonempty U] (r : k) :
    X.germToFunctionField U ((X.baseRingToStructurePresheaf k).app (Opposite.op U) r) =
      algebraMap k X.functionField r := by
  rw [algebraMap_functionField_eq_baseRingToFunctionField,
    baseRingToFunctionField_eq_comp_appLE k X U, baseRingToStructurePresheaf_app_eq_appLE]
  simp

/-- The algebra map to a stalk is the canonical composite from the base ring. -/
@[simp]
lemma algebraMap_stalk_eq_baseRingToStalk (x : X) :
    algebraMap k (X.presheaf.stalk x) = Scheme.baseRingToStalk k X x :=
  rfl

/-- The canonical base algebra on the generic stalk is the canonical base algebra on the
function field. -/
lemma _root_.TauCeti.AlgebraicGeometry.Scheme.stalkBaseAlgebra_genericPoint [IsIntegral X] :
    stalkBaseAlgebra k X (genericPoint X) = functionFieldBaseAlgebra k X := by
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  apply Algebra.algebra_ext
  intro r
  -- `germToFunctionField ⊤` is the germ at the generic point, by definition.
  rw [algebraMap_stalk_eq_baseRingToStalk, algebraMap_functionField_eq_baseRingToFunctionField,
    baseRingToStalk, baseRingToFunctionField]

/-- The algebra map to a residue field is the residue of the canonical composite from the base
ring. -/
@[simp]
lemma algebraMap_residueField_eq_residue_comp_baseRingToStalk
    (x : X) :
    algebraMap k (X.residueField x) = (X.residue x).hom.comp (Scheme.baseRingToStalk k X x) :=
  rfl

/-- The algebra map from a stalk to its residue field is the residue map. -/
@[simp]
lemma algebraMap_stalk_residueField_eq_residue (x : X) :
    algebraMap (X.presheaf.stalk x) (X.residueField x) = (X.residue x).hom :=
  rfl

/-- The canonical maps from the base ring through a stalk to its residue field form a scalar
tower. -/
instance baseStalkResidueFieldIsScalarTower (x : X) :
    IsScalarTower k (X.presheaf.stalk x) (X.residueField x) := by
  apply IsScalarTower.of_algebraMap_eq'
  rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
    Scheme.algebraMap_stalk_residueField_eq_residue,
    Scheme.algebraMap_stalk_eq_baseRingToStalk]

/-- The map `k → κ(x)` is surjective exactly when `k` maps onto the residue field of the local ring
`𝒪_{X,x}`. When `k` is a field, this says that the residue field at `x` is `k`. -/
lemma algebraMap_residueField_surjective_iff (x : X) :
    Function.Surjective (algebraMap k (X.residueField x)) ↔
      Function.Surjective (algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x))) := by
  rw [IsScalarTower.algebraMap_eq k (X.presheaf.stalk x) (X.residueField x),
    IsScalarTower.algebraMap_eq k (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x))]
  -- `X.residueField x` is by definition the residue field of the stalk, and the algebra maps from
  -- the stalk to both are the residue map. No lemma states this equality of types.
  exact .rfl

/-- The residue at `x` of the image of a base ring element in the stalk is the evaluation at `x`
of the corresponding global function: both are the germ at `x` followed by the residue map. -/
lemma residue_baseRingToStalk (x : X) (c : k) :
    X.residue x (Scheme.baseRingToStalk k X x c) =
      X.Γevaluation x (Scheme.Modules.baseRingToGlobalSections k X c) := by
  have h : X.presheaf.germ ⊤ x trivial ≫ X.residue x = X.Γevaluation x :=
    X.germ_residue (U := ⊤) x trivial
  simp only [Scheme.baseRingToStalk, RingHom.comp_apply, ← CommRingCat.comp_apply, h]

/-- The image of `c : k` in the residue field `κ(x)` is the value at `x` of the global function `c`
on `X`. -/
lemma algebraMap_residueField_apply (x : X) (c : k) :
    algebraMap k (X.residueField x) c =
      X.Γevaluation x (Scheme.Modules.baseRingToGlobalSections k X c) := by
  rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply,
    Scheme.residue_baseRingToStalk]

/-- The base-ring algebra structure on a residue field evaluates at `x` the pullback of a
function on `Spec k` along the structure morphism. This is the algebra structure in Mathlib's
`Scheme.Hom.residueDegree_eq_finrank`, so over a field `finrank k κ(x)` is the residue degree of
the structure morphism at `x`. -/
lemma residueFieldBaseAlgebra_eq_compHom (x : X) :
    Scheme.residueFieldBaseAlgebra k X x = Algebra.compHom (X.residueField x)
      ((X.Γevaluation x).hom.comp
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop).hom) := by
  refine Algebra.algebra_ext _ _ fun c ↦ ?_
  rw [Scheme.algebraMap_residueField_apply,
    Algebra.compHom_algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Scheme.Modules.baseRingToGlobalSections_apply, RingHom.comp_apply, CommRingCat.hom_comp,
    RingHom.comp_apply]

/-- The canonical maps from the base ring through a stalk to the function field form a scalar
tower. -/
instance baseStalkFunctionFieldIsScalarTower [IsIntegral X]
    (x : X) : IsScalarTower k (X.presheaf.stalk x) X.functionField := by
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  apply IsScalarTower.of_algebraMap_eq'
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.algebraMap_stalk_eq_baseRingToStalk]
  ext c
  simp only [Scheme.baseRingToFunctionField, Scheme.baseRingToStalk, RingHom.comp_apply]
  exact (X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial _).symm

variable {X} in
/-- Let `X` be a scheme over a commutative ring `k`. For each point `y` of `X`, the `k`-algebra
structure of the residue field `κ(y)` is the one obtained from its `Γ(X, 𝒪_X)`-algebra structure
and the `k`-algebra structure of `Γ(X, 𝒪_X)`. -/
lemma _root_.TauCeti.AlgebraicGeometry.Scheme.isScalarTower_globalSections_residueField (y : X) :
    letI : Algebra k Γ(X, ⊤) := (Scheme.Modules.baseRingToGlobalSections k X).toAlgebra
    letI : X.Over (Spec (.of Γ(X, ⊤))) := ⟨X.toSpecΓ⟩
    IsScalarTower k Γ(X, ⊤) (X.residueField y) := by
  let _ : Algebra k Γ(X, ⊤) := (Scheme.Modules.baseRingToGlobalSections k X).toAlgebra
  let _ : X.Over (Spec (.of Γ(X, ⊤))) := ⟨X.toSpecΓ⟩
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  rw [Scheme.algebraMap_residueField_apply, Scheme.algebraMap_residueField_apply,
    RingHom.algebraMap_toAlgebra, Scheme.baseRingToGlobalSections_toSpecΓ]

/-- The algebra structure induced by the canonical map to the spectrum of global functions
is the algebra structure given by taking the generic germ of a global function. -/
theorem functionFieldBaseAlgebra_toSpecΓ (X : Scheme.{u}) [IsIntegral X] :
    letI : X.Over (Spec (.of Γ(X, ⊤))) := ⟨X.toSpecΓ⟩
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    Scheme.functionFieldBaseAlgebra Γ(X, ⊤) X = (X.germToFunctionField ⊤).hom.toAlgebra := by
  let _ : X.Over (Spec (.of Γ(X, ⊤))) := ⟨X.toSpecΓ⟩
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  apply Algebra.algebra_ext
  intro r
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply, RingHom.algebraMap_toAlgebra]
  exact congrArg (X.germToFunctionField ⊤) (Scheme.baseRingToGlobalSections_toSpecΓ X r)

/-- The canonical morphism from the spectrum of a stalk to a scheme over `Spec k` is a morphism
over `Spec k`; on rings, its composite with the structure morphism is the algebra map from `k`
to the stalk. -/
theorem fromSpecStalk_comp_over (x : X) :
    X.fromSpecStalk x ≫ (X ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (X.presheaf.stalk x))) := by
  rw [← X.toSpecΓ_SpecMap_baseRingToGlobalSections k, ← Category.assoc,
    Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, Spec.map_inj,
    Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk,
    CommRingCat.ofHom_comp, CommRingCat.ofHom_hom]

/-- The canonical morphism from the spectrum of a residue field to a scheme over `Spec k` is a
morphism over `Spec k`; on rings, its composite with the structure morphism is the algebra map
from `k` to the residue field. -/
theorem fromSpecResidueField_comp_over (x : X) :
    X.fromSpecResidueField x ≫ (X ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField x))) := by
  rw [Scheme.fromSpecResidueField, Category.assoc, X.fromSpecStalk_comp_over (k := k),
    ← Spec.map_comp, IsScalarTower.algebraMap_eq k (X.presheaf.stalk x) (X.residueField x),
    CommRingCat.ofHom_comp, Scheme.algebraMap_stalk_residueField_eq_residue,
    CommRingCat.ofHom_hom]

/-- At the generic point of an integral scheme, `fromSpecStalk` is a morphism from the spectrum
of the function field over the affine base. -/
theorem fromSpecStalk_genericPoint_comp_over [IsIntegral X] :
    X.fromSpecStalk (genericPoint X) ≫ (X ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) := by
  rw [X.fromSpecStalk_comp_over (k := k),
    TauCeti.AlgebraicGeometry.Scheme.stalkBaseAlgebra_genericPoint]

/-- Through the generic points of integral schemes over `Spec k`, `Spec` of a map of function
fields is compatible with the structure morphisms to `Spec k` exactly when the map is compatible
with the `k`-algebra structures. -/
theorem specMap_comp_fromSpecStalk_genericPoint_comp_over_iff
    {Y Z : Scheme.{u}} [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))] [IsIntegral Y]
    [IsIntegral Z] (f : Z.functionField ⟶ Y.functionField) :
    (Spec.map f ≫ Z.fromSpecStalk _) ≫ Z ↘ Spec (.of k) =
        Y.fromSpecStalk _ ≫ Y ↘ Spec (.of k) ↔
      ∀ c : k, f (algebraMap k Z.functionField c) = algebraMap k Y.functionField c := by
  rw [Category.assoc, Scheme.fromSpecStalk_genericPoint_comp_over,
    Scheme.fromSpecStalk_genericPoint_comp_over, ← Spec.map_comp, Spec.map_inj]
  exact ⟨fun h c ↦ congr($h c), fun h ↦ CommRingCat.hom_ext (RingHom.ext h)⟩

/-- Through the generic points of integral schemes over `Spec k`, `Spec` of a map of function
fields compatible with the `k`-algebra structures is compatible with the structure morphisms to
`Spec k`. -/
theorem specMap_comp_fromSpecStalk_genericPoint_comp_over
    {Y Z : Scheme.{u}} [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))] [IsIntegral Y]
    [IsIntegral Z] (f : Z.functionField ⟶ Y.functionField)
    (hf : ∀ c : k, f (algebraMap k Z.functionField c) = algebraMap k Y.functionField c) :
    (Spec.map f ≫ Z.fromSpecStalk _) ≫ Z ↘ Spec (.of k) =
      Y.fromSpecStalk _ ≫ Y ↘ Spec (.of k) :=
  (specMap_comp_fromSpecStalk_genericPoint_comp_over_iff k f).mpr hf

end CommRing

/-- The residue degree over a field is the dimension of the residue field equipped with
the algebra structure of the scheme over that field. -/
theorem residueDegree_over_eq_finrank {k : Type u} [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (x : X) :
    (X ↘ Spec (.of k)).residueDegree x = Module.finrank k (X.residueField x) := by
  rw [X.residueFieldBaseAlgebra_eq_compHom k x]
  exact (X ↘ Spec (.of k)).residueDegree_eq_finrank x

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The field of global functions of a scheme over `k` is separable over `k` if a point has
separable residue field. -/
theorem isSeparable_globalSections_of_isSeparable_residueField (X : Scheme.{u})
    [X.Over (Spec (.of k))] (x : X) (h : IsField Γ(X, ⊤))
    [Algebra.IsSeparable k (X.residueField x)] :
    letI := h.toField
    letI : Algebra k Γ(X, ⊤) := (Modules.baseRingToGlobalSections k X).toAlgebra
    Algebra.IsSeparable k Γ(X, ⊤) := by
  let _ := h.toField
  let _ : Algebra k Γ(X, ⊤) := (Modules.baseRingToGlobalSections k X).toAlgebra
  let g : Γ(X, ⊤) →ₐ[k] X.residueField x :=
    { (X.Γevaluation x).hom with
      commutes' := fun c ↦ (X.residue_baseRingToStalk k x c).symm }
  exact Algebra.IsSeparable.of_algHom k (X.residueField x) g

end Field

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

section OpenImmersion

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- An open immersion `g : Spec R ⟶ X` over `Spec k`, where `Spec.map φ = g ≫ X ↘ Spec k`,
identifies the residue field of `X` at `g y` with the residue field of the prime `y` of `R`, as
`k`-algebras for the `k`-algebra structure of `R` given by `φ`. -/
def residueFieldAlgEquivOfIsOpenImmersion
    {R : CommRingCat.{u}} (g : Spec R ⟶ X) [IsOpenImmersion g] (φ : CommRingCat.of k ⟶ R)
    (hφ : Spec.map φ = g ≫ X ↘ Spec (.of k)) (y : Spec R) :
    letI := φ.hom.toAlgebra
    haveI := y.isPrime
    X.residueField (g y) ≃ₐ[k] y.asIdeal.ResidueField :=
  letI := φ.hom.toAlgebra
  haveI := y.isPrime
  let e : X.residueField (g y) ≅ .of y.asIdeal.ResidueField :=
    asIso (g.residueFieldMap y) ≪≫ Scheme.Spec.residueFieldIso R y
  -- On `k`, the composite `k → Γ(X) → κ(g y) → κ(y)` is `k → Γ(Spec R) → κ(y)` by naturality of
  -- evaluation at a point, and the latter is the algebra map `k → R → κ(y)`. The two steps are
  -- glued by `congrArg` rather than `rw`: goals mentioning `y.asIdeal` for `y : Spec R` are not
  -- type-correct at the transparency `rw` uses for its motive.
  have h₁ : (Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop ≫ X.Γevaluation (g y) ≫
      g.residueFieldMap y = φ ≫ (Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation y := by
    rw [Scheme.Γevaluation_naturality, ← Scheme.Hom.comp_appTop_assoc, ← hφ,
      Scheme.ΓSpecIso_inv_naturality_assoc]
  have h₂ : ((Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation y) ≫
      (Scheme.Spec.residueFieldIso R y).hom =
        CommRingCat.ofHom (algebraMap R y.asIdeal.ResidueField) :=
    ((Iso.comp_inv_eq _).mp (Scheme.Spec.algebraMap_residueFieldIso_inv R y)).symm
  have he : ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop ≫ X.Γevaluation (g y) ≫
      g.residueFieldMap y) ≫ (Scheme.Spec.residueFieldIso R y).hom =
        φ ≫ CommRingCat.ofHom (algebraMap R y.asIdeal.ResidueField) :=
    (congrArg (· ≫ (Scheme.Spec.residueFieldIso R y).hom) h₁).trans
      ((Category.assoc _ _ _).trans (congrArg (φ ≫ ·) h₂))
  AlgEquiv.ofCommutes (e := e.commRingCatIsoToRingEquiv) fun c ↦ by
    have hc : algebraMap k (X.residueField (g y)) c =
        X.Γevaluation (g y) ((X ↘ Spec (.of k)).appTop ((Scheme.ΓSpecIso (.of k)).inv c)) := by
      rw [Scheme.algebraMap_residueField_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    refine (congrArg e.commRingCatIsoToRingEquiv hc).trans ?_
    refine congr($he c).trans ?_
    exact (IsScalarTower.algebraMap_apply k R y.asIdeal.ResidueField c).symm

/-- The residue-field algebra equivalence of an open immersion is residue-field pullback along
`g`, followed by Mathlib's identification of the residue field of `Spec R` at `y` with
`y.asIdeal.ResidueField`. -/
@[simp]
lemma residueFieldAlgEquivOfIsOpenImmersion_apply
    {R : CommRingCat.{u}} (g : Spec R ⟶ X) [IsOpenImmersion g] (φ : CommRingCat.of k ⟶ R)
    (hφ : Spec.map φ = g ≫ X ↘ Spec (.of k)) (y : Spec R) (a : X.residueField (g y)) :
    letI := φ.hom.toAlgebra
    haveI := y.isPrime
    g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y a =
      (Scheme.Spec.residueFieldIso R y).hom (g.residueFieldMap y a) := by
  unfold Scheme.Hom.residueFieldAlgEquivOfIsOpenImmersion
  rfl

end OpenImmersion

end AlgebraicGeometry.Scheme.Hom

section FunctionFieldChart

namespace AlgebraicGeometry.Scheme.Hom

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {Y : Scheme.{u}}
  [Y.Over (Spec (.of k))] [IsIntegral Y] (ι : Spec (.of R) ⟶ Y) [IsOpenImmersion ι]
  (hι : ι ≫ (Y ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k R)))
  (L : Type*) [CommRing L] [Nontrivial L] [Algebra k L] [Algebra R L] [IsScalarTower k R L]
  [IsFractionRing R L]

include hι in
/-- **The function field of an integral scheme is the fraction field of an affine chart.** If
`ι : Spec R ⟶ Y` is an open immersion over `Spec k` into an integral scheme `Y`, then the function
field of `Y` is, as a `k`-algebra, every nontrivial fraction ring `L` of `R`: the map of fraction
rings induced by the identification of the sections of `Y` over the image of `ι` with `R`
(`AlgebraicGeometry.Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion_germToFunctionField`). -/
def functionFieldAlgEquivOfIsOpenImmersion : Y.functionField ≃ₐ[k] L :=
  haveI : Nontrivial R := (IsFractionRing.nontrivial_iff_nontrivial R L).mpr inferInstance
  haveI : Nonempty (ι ''ᵁ ⊤) := ⟨⟨ι (Classical.arbitrary _), ⟨_, trivial, rfl⟩⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen Y _
    ((isAffineOpen_top _).image_of_isOpenImmersion ι)
  AlgEquiv.ofCommutes (e := IsFractionRing.ringEquivOfRingEquiv
      ((ι.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv)
    fun c ↦ by
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_eq_comp_appLE k _ (ι ''ᵁ ⊤), RingHom.comp_apply]
      -- `germToFunctionField` is by definition the algebra map of `Γ(Y, U)` to `k(Y)`.
      refine (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _).trans ?_
      rw [CommRingCat.hom_comp, RingHom.comp_apply]
      refine congr(algebraMap R L $(Scheme.ΓSpecIso_appIso_hom_appLE ι _ _ hι _)).trans ?_
      rw [Iso.inv_hom_id_apply]
      exact (IsScalarTower.algebraMap_apply k R L c).symm

/-- `AlgebraicGeometry.Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion` sends the germ of a
function on the image of `ι` to the corresponding element of `R ⊆ L`. -/
@[simp]
theorem functionFieldAlgEquivOfIsOpenImmersion_germToFunctionField [Nonempty (ι ''ᵁ ⊤)]
    (a : Γ(Y, ι ''ᵁ ⊤)) :
    ι.functionFieldAlgEquivOfIsOpenImmersion hι L (Y.germToFunctionField _ a) =
      algebraMap R L ((Scheme.ΓSpecIso (.of R)).hom ((ι.appIso ⊤).hom a)) := by
  have := functionField_isFractionRing_of_isAffineOpen Y _
    ((isAffineOpen_top _).image_of_isOpenImmersion ι)
  -- `germToFunctionField` is by definition the algebra map of `Γ(Y, U)` to `k(Y)`.
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

/-- **An affine chart presenting the function field.** An integral scheme `X` over `Spec k` has a
nonempty affine open `U` such that, with the `k`-algebra structure on `Γ(X, U)` coming from the
structure morphism, the function field of `X` is the fraction field of `Γ(X, U)` compatibly with
`k`, and `Spec Γ(X, U) ⟶ X` lies over `Spec k`. -/
theorem exists_affineOpen_isFractionRing {k : Type u} [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] :
    ∃ (U : X.Opens) (hU : IsAffineOpen U) (_ : Nonempty U) (_ : Algebra k Γ(X, U))
      (_ : IsScalarTower k Γ(X, U) X.functionField) (_ : IsFractionRing Γ(X, U) X.functionField),
      hU.fromSpec ≫ (X ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  replace hU : IsAffineOpen U := hU
  -- `Γ(X, U)` is a `k`-algebra through the structure morphism, compatibly with `k(X)`.
  let _ : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.toAlgebra
  refine ⟨U, hU, inferInstance, inferInstance,
    .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE k X U),
    functionField_isFractionRing_of_isAffineOpen X U hU, ?_⟩
  rw [hU.fromSpec_comp_eq_SpecMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]

end TauCeti.AlgebraicGeometry

end FunctionFieldChart

namespace AlgebraicGeometry.Scheme.Hom

section FunctionFieldMap

/-- If a dominant morphism of integral schemes lies over the map of spectra induced by
`φ : R →+* S`, the induced map of function fields sends the image of `r` to that of `φ r`. -/
theorem functionFieldMap_algebraMap_of_comp_eq
    {R S : Type u} [CommRing R] [CommRing S] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] [IsIntegral X] [IsIntegral Y]
    (g : Y ⟶ X) [IsDominant g] {φ : R →+* S}
    (h : g ≫ (X ↘ Spec (.of R)) = (Y ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom φ))
    (r : R) :
    g.functionFieldMap (algebraMap R X.functionField r) = algebraMap S Y.functionField (φ r) := by
  have happ := Scheme.baseRingToStructurePresheaf_app_comp_appLE_apply h
    (W := ⊤) (W' := ⊤) le_top r
  have h' := congr($(g.appLE_germToFunctionField ⊤ ⊤ le_top).hom
    ((X.baseRingToStructurePresheaf R).app (Opposite.op ⊤) r))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h'
  rw [← Scheme.germToFunctionField_baseRingToStructurePresheaf_app ⊤, ← h', happ,
    Scheme.germToFunctionField_baseRingToStructurePresheaf_app]

variable (k : Type u) [CommRing k] {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))] [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

/-- The pullback of rational functions along a dominant morphism of integral schemes over
`Spec k` is compatible with the `k`-algebra structures of the function fields. -/
theorem functionFieldMap_algebraMap (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] [IsDominant f] (c : k) :
    f.functionFieldMap (algebraMap k Y.functionField c) = algebraMap k X.functionField c := by
  simpa only [RingHom.id_apply] using
    f.functionFieldMap_algebraMap_of_comp_eq (φ := RingHom.id k)
      (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, comp_over]) c

/-- The pullback of rational functions `f^* : k(Y) → k(X)` along a dominant morphism `f : X ⟶ Y`
of integral schemes over `Spec k`, as a `k`-algebra homomorphism. -/
def functionFieldAlgHom (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] [IsDominant f] : Y.functionField →ₐ[k] X.functionField where
  __ := f.functionFieldMap.hom
  commutes' := f.functionFieldMap_algebraMap k

@[simp]
theorem functionFieldAlgHom_apply (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] [IsDominant f] (a : Y.functionField) :
    f.functionFieldAlgHom k a = f.functionFieldMap a :=
  (rfl)

@[simp]
theorem functionFieldAlgHom_id :
    Scheme.Hom.functionFieldAlgHom k (𝟙 X) = AlgHom.id k X.functionField := by
  ext
  simp

@[simp]
theorem functionFieldAlgHom_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [f.IsOver (Spec (.of k))] [g.IsOver (Spec (.of k))] [IsDominant f] [IsDominant g] :
    (f ≫ g).functionFieldAlgHom k = (f.functionFieldAlgHom k).comp (g.functionFieldAlgHom k) := by
  ext
  simp

/-- The pullback of rational functions `f^* : k(Y) ≃ k(X)` along a dominant morphism `f : X ⟶ Y`
of integral schemes over `Spec k` inducing an isomorphism of function fields (for instance a
modification, or an open immersion), as a `k`-algebra isomorphism. -/
noncomputable def functionFieldAlgEquiv (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsDominant f]
    [IsIso f.functionFieldMap] : Y.functionField ≃ₐ[k] X.functionField :=
  AlgEquiv.ofCommutes f.functionFieldEquiv fun c ↦ by
    rw [functionFieldEquiv_apply, functionFieldMap_algebraMap]

/-- `f.functionFieldAlgEquiv k` applies the pullback of rational functions along `f`. -/
@[simp]
theorem functionFieldAlgEquiv_apply (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsDominant f]
    [IsIso f.functionFieldMap] (a : Y.functionField) :
    f.functionFieldAlgEquiv k a = f.functionFieldMap a :=
  f.functionFieldEquiv_apply a

/-- The `k`-algebra homomorphism underlying `f.functionFieldAlgEquiv k` is
`f.functionFieldAlgHom k`. -/
@[simp]
theorem functionFieldAlgEquiv_toAlgHom (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsDominant f]
    [IsIso f.functionFieldMap] :
    (f.functionFieldAlgEquiv k : Y.functionField →ₐ[k] X.functionField) =
      f.functionFieldAlgHom k :=
  AlgHom.ext fun a ↦ f.functionFieldAlgEquiv_apply k a

/-- The inverse of `f.functionFieldAlgEquiv k` applies the inverse of the pullback. -/
@[simp]
theorem functionFieldAlgEquiv_symm_apply (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsDominant f]
    [IsIso f.functionFieldMap] (a : X.functionField) :
    (f.functionFieldAlgEquiv k).symm a = (inv f.functionFieldMap).hom a :=
  f.functionFieldEquiv_symm_apply a

end FunctionFieldMap

section ResidueFieldMap

/-- If a morphism of schemes lies over the map of spectra induced by `φ : R →+* S`, its residue
field maps send the image of `r` to that of `φ r`. -/
theorem residueFieldMap_algebraMap_of_comp_eq
    {R S : Type u} [CommRing R] [CommRing S] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] (g : Y ⟶ X) {φ : R →+* S}
    (h : g ≫ (X ↘ Spec (.of R)) = (Y ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom φ))
    (y : Y) (r : R) :
    g.residueFieldMap y (algebraMap R (X.residueField (g y)) r) =
      algebraMap S (Y.residueField y) (φ r) := by
  have h' : Spec.map (CommRingCat.ofHom (algebraMap R (X.residueField (g y))) ≫
      g.residueFieldMap y) =
      Spec.map (CommRingCat.ofHom ((algebraMap S (Y.residueField y)).comp φ)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecResidueField_comp_over,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc, h, CommRingCat.ofHom_comp,
      Spec.map_comp, ← Scheme.fromSpecResidueField_comp_over, Category.assoc]
  exact congr($(Spec.map_injective h') r)

variable (k : Type u) [CommRing k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))]

/-- The residue field maps of a morphism over `Spec k` are compatible with the `k`-algebra
structures of the residue fields. -/
theorem residueFieldMap_algebraMap (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] (x : X) (c : k) :
    f.residueFieldMap x (algebraMap k (Y.residueField (f x)) c) =
      algebraMap k (X.residueField x) c :=
  f.residueFieldMap_algebraMap_of_comp_eq (φ := RingHom.id k)
    (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, comp_over]) x c

/-- Let `f : X ⟶ Y` be a morphism over `Spec k` which induces an isomorphism of residue fields at
`x`, for instance an open immersion. Then `f` identifies the residue field of `Y` at `f x` with the
residue field of `X` at `x`, as `k`-algebras. -/
def residueFieldAlgEquivOfIsIsoResidueFieldMap (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X)
    [IsIso (f.residueFieldMap x)] : Y.residueField (f x) ≃ₐ[k] X.residueField x :=
  .ofCommutes (e := (asIso (f.residueFieldMap x)).commRingCatIsoToRingEquiv) fun c ↦
    f.residueFieldMap_algebraMap k x c

/-- `residueFieldAlgEquivOfIsIsoResidueFieldMap` is the map of residue fields. -/
@[simp]
lemma residueFieldAlgEquivOfIsIsoResidueFieldMap_apply (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X)
    [IsIso (f.residueFieldMap x)] (a : Y.residueField (f x)) :
    f.residueFieldAlgEquivOfIsIsoResidueFieldMap k x a = f.residueFieldMap x a :=
  (rfl)

/-- The inverse of `residueFieldAlgEquivOfIsIsoResidueFieldMap` is the inverse of the map of residue
fields. -/
@[simp]
lemma residueFieldAlgEquivOfIsIsoResidueFieldMap_symm_apply (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    (x : X) [IsIso (f.residueFieldMap x)] (a : X.residueField x) :
    (f.residueFieldAlgEquivOfIsIsoResidueFieldMap k x).symm a = (inv (f.residueFieldMap x)).hom a :=
  (rfl)

end ResidueFieldMap

section StalkMap

variable (k : Type u) [CommRing k] {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]

/-- For a specialization `x ⤳ y` of a scheme over `Spec k`, the specialization map
`𝒪_{X,y} ⟶ 𝒪_{X,x}` is compatible with the `k`-algebra structures of the stalks. -/
theorem _root_.TauCeti.AlgebraicGeometry.Scheme.stalkSpecializes_algebraMap {x y : X} (h : x ⤳ y)
    (c : k) :
    X.presheaf.stalkSpecializes h (algebraMap k (X.presheaf.stalk y) c) =
      algebraMap k (X.presheaf.stalk x) c := by
  simp only [algebraMap_stalk_eq_baseRingToStalk, baseRingToStalk_apply]
  exact congr($(X.presheaf.germ_stalkSpecializes trivial h) _)

/-- The stalk maps of a morphism over `Spec k` are compatible with the `k`-algebra structures of
the stalks. -/
theorem stalkMap_algebraMap (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X) (c : k) :
    f.stalkMap x (algebraMap k (Y.presheaf.stalk (f x)) c) =
      algebraMap k (X.presheaf.stalk x) c := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap k (Y.presheaf.stalk (f x))) ≫
      f.stalkMap x) = Spec.map (CommRingCat.ofHom (algebraMap k (X.presheaf.stalk x))) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_comp_over, ← Scheme.fromSpecStalk_comp_over,
      ← Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, comp_over]
  exact congr($(Spec.map_injective h) c)

/-- For a morphism `f : X ⟶ Y` over `Spec k` and points with `f x = y`, the pullback of germs
`𝒪_{Y,y} → 𝒪_{X,x}`, as a `k`-algebra homomorphism. It is the algebra map of
`stalkAlgebraOfApplyEq`. The image point `y` is specified separately, so that no transport is
needed when `f x = y` only holds propositionally. -/
def stalkAlgHom (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) : Y.presheaf.stalk y →ₐ[k] X.presheaf.stalk x :=
  letI := f.stalkAlgebraOfApplyEq h
  haveI : IsScalarTower k (Y.presheaf.stalk y) (X.presheaf.stalk x) := .of_algebraMap_eq fun c ↦ by
    rw [f.algebraMap_stalkAlgebraOfApplyEq h, CommRingCat.comp_apply,
      TauCeti.AlgebraicGeometry.Scheme.stalkSpecializes_algebraMap, stalkMap_algebraMap]
  IsScalarTower.toAlgHom k (Y.presheaf.stalk y) (X.presheaf.stalk x)

/-- The ring homomorphism underlying `stalkAlgHom` is the specialization map along `f x = y`
followed by the stalk map. -/
theorem toRingHom_stalkAlgHom (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) :
    (f.stalkAlgHom k h : Y.presheaf.stalk y →+* X.presheaf.stalk x) =
      (Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap x).hom := by
  rw [stalkAlgHom, IsScalarTower.coe_toAlgHom, f.algebraMap_stalkAlgebraOfApplyEq h]

/-- `stalkAlgHom` applies the specialization map along `f x = y` and then the stalk map. -/
theorem stalkAlgHom_apply (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y} (h : f x = y)
    (a : Y.presheaf.stalk y) :
    f.stalkAlgHom k h a =
      f.stalkMap x (Y.presheaf.stalkSpecializes (specializes_of_eq h) a) := by
  rw [← AlgHom.coe_toRingHom, toRingHom_stalkAlgHom, ← CommRingCat.comp_apply]

/-- At the image point itself, `stalkAlgHom` is the stalk map, as functions. -/
theorem coe_stalkAlgHom_rfl (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X) :
    ⇑(f.stalkAlgHom k (rfl : f x = f x)) = f.stalkMap x := by
  rw [stalkAlgHom, IsScalarTower.coe_toAlgHom', f.algebraMap_stalkAlgebraOfApplyEq_rfl x]

/-- At the image point itself, `stalkAlgHom` is the stalk map. -/
@[simp]
theorem stalkAlgHom_rfl_apply (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X)
    (a : Y.presheaf.stalk (f x)) : f.stalkAlgHom k rfl a = f.stalkMap x a :=
  congrFun (f.coe_stalkAlgHom_rfl k x) a

/-- `stalkAlgHom` takes the germ at `y` of a section to the germ at `x` of its pullback. -/
@[simp]
theorem stalkAlgHom_germ (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y} (h : f x = y)
    (U : Y.Opens) (hy : y ∈ U) (s : Γ(Y, U)) :
    f.stalkAlgHom k h (Y.presheaf.germ U y hy s) =
      X.presheaf.germ (f ⁻¹ᵁ U) x (f.mem_preimage.mpr (h ▸ hy)) (f.app U s) := by
  subst h
  rw [stalkAlgHom_rfl_apply, germ_stalkMap_apply]

/-- The pullback of germs is a local homomorphism. -/
instance isLocalHom_stalkAlgHom (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) : IsLocalHom (f.stalkAlgHom k h) where
  map_nonunit := by
    rw [stalkAlgHom, IsScalarTower.coe_toAlgHom']
    exact (f.isLocalHom_algebraMap_stalkAlgebraOfApplyEq h).map_nonunit

/-- Pulling back germs along the identity does nothing. -/
@[simp]
theorem stalkAlgHom_id {x : X} (h : (𝟙 X : X ⟶ X) x = x) :
    stalkAlgHom k (𝟙 X) h = AlgHom.id k (X.presheaf.stalk x) := by
  ext a
  rw [AlgHom.id_apply]
  -- `𝟙 X x` is `x` by definition, so the statement is about the stalk map at `x`.
  exact ((𝟙 X : X ⟶ X).stalkAlgHom_rfl_apply k x a).trans
    (congr($(stalkMap_id X x) a).trans (CommRingCat.id_apply _ a))

/-- Pulling back germs along a composite is the composite of the pullbacks. -/
theorem stalkAlgHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] {x : X} {y : Y} {z : Z} (hf : f x = y) (hg : g y = z)
    (h : (f ≫ g) x = z) :
    (f ≫ g).stalkAlgHom k h = (f.stalkAlgHom k hf).comp (g.stalkAlgHom k hg) := by
  subst hf hg
  ext a
  -- `(f ≫ g) x` is `g (f x)` by definition, so the left side is the stalk map of `f ≫ g` at `x`.
  refine ((f ≫ g).stalkAlgHom_rfl_apply k x a).trans
    (congr($(stalkMap_comp f g x) a).trans ((CommRingCat.comp_apply _ _ a).trans ?_))
  simp

/-- The pullback of germs is bijective when the stalk map is an isomorphism, for instance for an
open immersion. -/
theorem stalkAlgHom_bijective (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) [IsIso (f.stalkMap x)] : Function.Bijective (f.stalkAlgHom k h) := by
  subst h
  rw [f.coe_stalkAlgHom_rfl k x]
  exact ConcreteCategory.bijective_of_isIso (f.stalkMap x)

/-- An open immersion `f : X ⟶ Y` over `Spec k` identifies the local ring of `Y` at `f x` with
the local ring of `X` at `x`, as `k`-algebras. -/
def stalkAlgEquivOfIsOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] [f.IsOver (Spec (.of k))]
    (x : X) : Y.presheaf.stalk (f x) ≃ₐ[k] X.presheaf.stalk x :=
  .ofBijective (f.stalkAlgHom k rfl) (f.stalkAlgHom_bijective k rfl)

/-- `stalkAlgEquivOfIsOpenImmersion` is the stalk map. -/
@[simp]
lemma stalkAlgEquivOfIsOpenImmersion_apply (f : X ⟶ Y) [IsOpenImmersion f]
    [f.IsOver (Spec (.of k))] (x : X) (a : Y.presheaf.stalk (f x)) :
    f.stalkAlgEquivOfIsOpenImmersion k x a = f.stalkMap x a := by
  rw [stalkAlgEquivOfIsOpenImmersion, AlgEquiv.ofBijective_apply, stalkAlgHom_rfl_apply]

end StalkMap

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

section RationalFunctions

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X]

/-- Global rational functions are the function field, also as modules over the base ring. -/
def globalRationalFunctionsEquivFunctionField :
    Γ(Scheme.rationalFunctions X, ⊤) ≃ₗ[k] X.functionField := by
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  exact {
    toFun := Scheme.rationalFunctionsEquiv ⊤
    invFun := (Scheme.rationalFunctionsEquiv ⊤).symm
    left_inv := (Scheme.rationalFunctionsEquiv ⊤).left_inv
    right_inv := (Scheme.rationalFunctionsEquiv ⊤).right_inv
    map_add' := (Scheme.rationalFunctionsEquiv ⊤).map_add
    map_smul' c f := by
      rw [Scheme.Modules.base_smul_globalSections,
        (Scheme.rationalFunctionsEquiv ⊤).map_smul]
      -- The scalar action through global functions is the germ in the function field.
      change X.germToFunctionField ⊤ (Scheme.Modules.baseRingToGlobalSections k X c) *
          Scheme.rationalFunctionsEquiv ⊤ f =
        algebraMap k X.functionField c * Scheme.rationalFunctionsEquiv ⊤ f
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField]
      rw [Scheme.baseRingToFunctionField_apply]
  }

/-- The linear equivalence sends a global rational function to its value in the function field. -/
@[simp]
theorem globalRationalFunctionsEquivFunctionField_apply
    (f : Γ(Scheme.rationalFunctions X, ⊤)) :
    haveI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
    Scheme.globalRationalFunctionsEquivFunctionField (k := k) (X := X) f =
      Scheme.rationalFunctionsEquiv ⊤ f := by
  rfl

end RationalFunctions

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

section FiniteType

variable (k : Type u) [CommRing k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- If `X` is locally of finite type over `Spec k`, then the ring of functions `Γ(X, U)` on every
affine open `U` is a finitely generated `k`-algebra. -/
theorem finiteType_sections_of_locallyOfFiniteType [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (U : X.affineOpens) :
    letI : Algebra k Γ(X, U) :=
      ((X.baseRingToStructurePresheaf k).app (.op U.val)).hom.toAlgebra
    Algebra.FiniteType k Γ(X, U) := by
  let : Algebra k Γ(X, U) :=
    ((X.baseRingToStructurePresheaf k).app (.op U.val)).hom.toAlgebra
  let : U.property.fromSpec.IsOver (Spec (.of k)) := isOver_fromSpec k X U
  have : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.property
  have hc : LocallyOfFiniteType (U.property.fromSpec ≫ X ↘ Spec (.of k)) := inferInstance
  rw [HomIsOver.comp_over (f := U.property.fromSpec) (S := Spec (.of k))] at hc
  exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hc)

/-- If `X` is locally of finite type over `Spec k`, then every local ring `𝒪_{X,x}` is essentially
of finite type over `k`: it is a localization of the finitely generated `k`-algebra of functions on
an affine open neighbourhood of `x`. In particular `Ω[𝒪_{X,x}⁄k]` is a finitely generated
`𝒪_{X,x}`-module. -/
instance essFiniteType_stalk [LocallyOfFiniteType (X ↘ Spec (.of k))] (x : X) :
    Algebra.EssFiniteType k (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  let : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (.op U)).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := finiteType_sections_of_locallyOfFiniteType k X ⟨U, hU⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    Scheme.isScalarTower_base_section_stalk k X (⟨x, hxU⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have : Algebra.EssFiniteType Γ(X, U) (X.presheaf.stalk x) :=
    .of_isLocalization _ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  exact .comp k Γ(X, U) _

end FiniteType

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Scheme

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The canonical map `k → 𝒪_{X,x}` factors as the localization `k → k_p` at the image `p` of
`x`, the identification `k_p ≅ 𝒪_{Spec k, p}`, and the stalk map of the structure morphism. -/
theorem baseRingToStalk_eq_stalkMap_comp (x : X) :
    X.baseRingToStalk k x = (Scheme.Hom.stalkMap (X ↘ Spec (.of k)) x).hom.comp
      ((Spec.stalkIso (.of k) ((X ↘ Spec (.of k)) x)).inv.hom.comp
        (algebraMap k _)) := by
  ext r
  have h₀ := ConcreteCategory.congr_hom
    (Spec.algebraMap_stalkIso_inv (R := .of k) ((X ↘ Spec (.of k)) x)) r
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h₀
  rw [RingHom.comp_apply, RingHom.comp_apply, h₀, Scheme.baseRingToStalk_apply,
    Scheme.Modules.baseRingToGlobalSections_apply]
  exact ((X ↘ Spec (.of k)).germ_stalkMap_apply ⊤ x trivial _).symm

end TauCeti.AlgebraicGeometry.Scheme

end
