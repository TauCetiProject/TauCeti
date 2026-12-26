/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# Invertible sheaves on a scheme

This file begins the scheme-level line-bundle lane of the Jacobian challenge. An invertible
sheaf on a scheme `X` is an `𝒪_X`-module which is locally free of rank one.

The rank-one condition itself is not specific to schemes: it is
`TauCeti.SheafOfModules.IsInvertible` from
`TauCeti/Algebra/Category/ModuleCat/Sheaf/Invertible/Basic.lean`, stated for a sheaf of modules
over an arbitrary site. This file only packages it over a scheme:

* `TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X` is the `ObjectProperty` on `X.Modules`
  cut out by the predicate (closed under isomorphisms, by the site-level transport theorem, so
  `ObjectProperty.prop_of_iso` and `ObjectProperty.prop_iff_of_iso` apply to it);
* `TauCeti.AlgebraicGeometry.InvertibleSheaf X` is the full subcategory it cuts out, whose
  underlying sheaves are automatically quasi-coherent, finitely presented, and of finite type;
* `InvertibleSheaf.free X I` is the free sheaf on an indexing type with exactly one element, and
  `InvertibleSheaf.trivial X` is the globally free rank-one sheaf;
* `SheafOfModules.isInvertible_unit` records that the structure sheaf `𝒪_X`, as a sheaf of
  modules over itself, is invertible;
* `Scheme.Modules.isLocallyFree_of_isInvertible`,
  `Scheme.Modules.isFinitePresentation_of_isInvertible`,
  `SheafOfModules.isQuasicoherent_of_isInvertible` and
  `SheafOfModules.isFiniteType_of_isInvertible` record that an invertible `𝒪_X`-module is
  locally free, finitely presented, quasi-coherent, and of finite type;
* `SheafOfModules.isInvertible_iff_exists_isOpenCover` characterizes invertible sheaves on a
  scheme as those whose restrictions to the open subschemes of some open cover are isomorphic to
  the structure sheaves of those open subschemes;
* `SheafOfModules.LocalTrivializations.ofIsOpenCover` and
  `SheafOfModules.LocalTrivializations.ofForallMem` build a rank-one atlas of an `𝒪_X`-module
  from an open cover, respectively from a neighbourhood of each point, together with a
  trivialization over each member, and `TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict`
  turns a free rank-one trivialization over an open `U` into an isomorphism from the structure
  sheaf of the open subscheme `U` to the restriction of the module to `U`.

A free rank-one trivialization of an `𝒪_X`-module `M` over an open `V` gives local coordinates:

* `Scheme.Modules.trivializationCoordinate` is the linear isomorphism `Γ(M, W) ≃ Γ(X, W)` it
  induces on every open `W ≤ V`, compatible with restriction in both directions
  (`Scheme.Modules.trivializationCoordinate_map` and
  `Scheme.Modules.map_trivializationCoordinate_symm`), and
  `Scheme.Modules.trivializationGenerator` is the basis section of `M` over `V` with coordinate
  one;
* `Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator` writes every section over
  `W ≤ V` uniquely as a regular multiple of the restricted basis section, and
  `Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul` shows that the basis sections
  of two trivializations differ by a unique regular unit on any common open subset;
* `Scheme.Modules.trivializationCoordinateIso` is the isomorphism `M.over U ≅ 𝒪_U` from which
  `Scheme.Modules.trivializationCoordinate` is read off on each open `W ≤ U`;
* `Scheme.Modules.trivializationGenerator_ne_zero` says that the basis section is nonzero on a
  nonempty open subset, and `Scheme.Modules.exists_mem_trivialization` that every point of a
  scheme lies in the domain of a rank-one trivialization of an invertible sheaf.

These local rank-one coordinates describe transition functions between local bases and provide
normal forms for sections used in line-bundle constructions.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace SheafOfModules

variable (X : Scheme.{u})

/-- Construct a rank-one atlas from an open cover and a trivialization on each member. -/
def LocalTrivializations.ofIsOpenCover {M : X.Modules} {ι : Type u} (W : ι → X.Opens)
    (hW : IsOpenCover W)
    (e : ∀ i, _root_.SheafOfModules.unit (X.ringCatSheaf.over (W i)) ≅ M.over (W i)) :
    TauCeti.SheafOfModules.LocalTrivializations.{u, u, u} M :=
  { I := ι
    X := W
    coversTop := (Opens.coversTop_iff (X : Type u) W).mpr hW
    iso := fun i ↦ TauCeti.SheafOfModules.freePUnitIsoUnit
      (X.ringCatSheaf.over (W i)) ≪≫ e i }

/-- Construct a rank-one atlas from a neighbourhood of each point and a trivialization there. -/
def LocalTrivializations.ofForallMem {M : X.Modules} (V : X → X.Opens)
    (hx : ∀ x, x ∈ V x)
    (e : ∀ x, _root_.SheafOfModules.unit (X.ringCatSheaf.over (V x)) ≅ M.over (V x)) :
    TauCeti.SheafOfModules.LocalTrivializations.{u, u, u} M :=
  LocalTrivializations.ofIsOpenCover X V
    (TopologicalSpace.IsOpenCover.mk (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩)) e

/-- The object property of being an invertible sheaf on a scheme. -/
abbrev isInvertible : ObjectProperty X.Modules :=
  TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf)

instance : (isInvertible X).IsClosedUnderIsomorphisms where
  of_iso e hM := by
    have := hM
    exact TauCeti.SheafOfModules.IsInvertible.of_iso (R := X.ringCatSheaf) e

/-- The structure sheaf, regarded as a sheaf of modules over itself, is an invertible sheaf: it is
the free sheaf on one generator. -/
instance isInvertible_unit :
    isInvertible X (_root_.SheafOfModules.unit X.ringCatSheaf) :=
  TauCeti.SheafOfModules.IsInvertible.of_iso
    (M := _root_.SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1})
    (N := _root_.SheafOfModules.unit X.ringCatSheaf)
    (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf)

open MonoidalCategory in
/-- The monoidal unit `𝟙_ X.Modules`, the structure sheaf, is an invertible sheaf. Instance search
does not identify it with `SheafOfModules.unit X.ringCatSheaf` of `isInvertible_unit`. -/
instance isInvertible_tensorUnit : isInvertible X (𝟙_ X.Modules) :=
  isInvertible_unit X

-- Scheme modules need these specializations because typeclass search does not unfold
-- `Scheme.Modules` to match the corresponding sheaf-of-modules instances.
/-- An invertible scheme module is locally free. -/
instance (priority := 100) _root_.AlgebraicGeometry.Scheme.Modules.isLocallyFree_of_isInvertible
    {X : Scheme.{u}} (M : X.Modules) [hM : isInvertible X M] : M.IsLocallyFree :=
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := hM
  let F : _root_.SheafOfModules X.ringCatSheaf := M
  inferInstanceAs F.IsLocallyFree

/-- An invertible scheme module is finitely presented. -/
instance (priority := 100)
    _root_.AlgebraicGeometry.Scheme.Modules.isFinitePresentation_of_isInvertible
    {X : Scheme.{u}} (M : X.Modules) [hM : isInvertible X M] : M.IsFinitePresentation :=
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := hM
  TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M)

variable {X} in
/-- An invertible `𝒪_X`-module is quasicoherent. -/
instance (priority := 100) isQuasicoherent_of_isInvertible
    {M : X.Modules} [hM : isInvertible X M] : M.IsQuasicoherent :=
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := hM
  let F : _root_.SheafOfModules X.ringCatSheaf := M
  inferInstanceAs F.IsQuasicoherent

variable {X} in
/-- An invertible `𝒪_X`-module is of finite type. -/
instance (priority := 100) isFiniteType_of_isInvertible
    {M : X.Modules} [hM : isInvertible X M] : M.IsFiniteType :=
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := hM
  let F : _root_.SheafOfModules X.ringCatSheaf := M
  inferInstanceAs F.IsFiniteType

end SheafOfModules

variable {X : Scheme.{u}}

/-- The full category of invertible sheaves on `X`. Its morphisms are morphisms of
`𝒪_X`-modules. -/
abbrev InvertibleSheaf (X : Scheme.{u}) : Type _ :=
  ObjectProperty.FullSubcategory (SheafOfModules.isInvertible X)

namespace InvertibleSheaf

instance (L : InvertibleSheaf X) : SheafOfModules.isInvertible X L.obj :=
  L.property

/-- The underlying sheaf of a line bundle is quasicoherent. -/
instance isQuasicoherent_obj (L : InvertibleSheaf X) : L.obj.IsQuasicoherent :=
  SheafOfModules.isQuasicoherent_of_isInvertible

/-- The underlying sheaf of a line bundle is finitely presented. -/
instance isFinitePresentation_obj (L : InvertibleSheaf X) : L.obj.IsFinitePresentation :=
  Scheme.Modules.isFinitePresentation_of_isInvertible L.obj

/-- The underlying sheaf of a line bundle is of finite type. -/
instance isFiniteType_obj (L : InvertibleSheaf X) : L.obj.IsFiniteType :=
  SheafOfModules.isFiniteType_of_isInvertible

/-- The invertible sheaf given by the free sheaf on an indexing type with exactly one element. -/
def free (X : Scheme.{u}) (I : Type u) [Nonempty I] [Subsingleton I] :
    InvertibleSheaf X :=
  ⟨SheafOfModules.free (R := X.ringCatSheaf) I, inferInstance⟩

@[simp]
lemma free_obj (X : Scheme.{u}) (I : Type u) [Nonempty I] [Subsingleton I] :
    (free X I).obj = SheafOfModules.free (R := X.ringCatSheaf) I :=
  (rfl)

/-- The globally free rank-one invertible sheaf. -/
def trivial (X : Scheme.{u}) : InvertibleSheaf X :=
  free X PUnit

@[simp]
lemma trivial_obj (X : Scheme.{u}) :
    (trivial X).obj = SheafOfModules.free (R := X.ringCatSheaf) PUnit :=
  (rfl)

end InvertibleSheaf

end

end AlgebraicGeometry

namespace SheafOfModules.LocalTrivializations

universe u

variable {X : AlgebraicGeometry.Scheme.{u}} {M : X.Modules} {U : X.Opens}

/-- A free rank-one trivialization over an open is an isomorphism from the structure sheaf of
the open subscheme to the restricted module sheaf. -/
noncomputable def unitIsoRestrict
    (e : _root_.SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U) :
    _root_.SheafOfModules.unit (U : AlgebraicGeometry.Scheme).ringCatSheaf ≅
      M.restrict (AlgebraicGeometry.Scheme.Opens.ι U) :=
  (AlgebraicGeometry.Scheme.Modules.overEquiv U).functor.mapIso
      ((TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over U)).symm ≪≫ e) ≪≫
    (AlgebraicGeometry.Scheme.Modules.overFunctorEquiv U).app M

end SheafOfModules.LocalTrivializations

namespace AlgebraicGeometry.SheafOfModules

open _root_.AlgebraicGeometry TopologicalSpace

universe u

variable {X : Scheme.{u}} {M : X.Modules}

/-- A sheaf of modules on a scheme is invertible exactly when an open cover of the scheme
trivializes it: on every member `W` of the cover, its restriction to the open subscheme `W` is
isomorphic to the structure sheaf `𝒪_W`. -/
theorem isInvertible_iff_exists_isOpenCover :
    isInvertible X M ↔ ∃ (ι : Type u) (W : ι → X.Opens), IsOpenCover W ∧
      ∀ i, Nonempty (_root_.SheafOfModules.unit (W i : Scheme).ringCatSheaf ≅
        M.restrict (W i).ι) := by
  constructor
  · intro hM
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
    exact ⟨t.I, t.X, (Opens.coversTop_iff (X : Type u) t.X).mp t.coversTop,
      fun i ↦ ⟨TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict (t.iso i)⟩⟩
  · rintro ⟨ι, W, hW, e⟩
    -- On each `W i`, transport the trivialization `𝒪_{W i} ≅ M|_{W i}` of `(W i).toScheme`-modules
    -- back to the slice site over `W i` along the equivalence `Scheme.Modules.overEquiv`.
    exact (LocalTrivializations.ofIsOpenCover X W hW fun i ↦
      (Scheme.Modules.overEquiv (W i)).fullyFaithfulFunctor.preimageIso
        ((e i).some ≪≫ ((Scheme.Modules.overFunctorEquiv (W i)).app M).symm)).isInvertible

end AlgebraicGeometry.SheafOfModules

end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory Opposite

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- The coordinate isomorphism from a locally trivial rank-one module sheaf to the structure
sheaf on the trivializing open subset. -/
def trivializationCoordinateIso (M : X.Modules) {U : X.Opens}
    (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U) :
    M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) :=
  e.symm ≪≫ TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over U)

/-- For a trivialization obtained from an isomorphism `e` of the structure sheaf with `M` over `U`,
the coordinate isomorphism is the inverse of `e`. -/
@[simp]
theorem trivializationCoordinateIso_freePUnitIsoUnit_trans (M : X.Modules) {U : X.Opens}
    (e : SheafOfModules.unit (X.ringCatSheaf.over U) ≅ M.over U) :
    trivializationCoordinateIso M
        (TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over U) ≪≫ e) = e.symm := by
  ext1
  simp [trivializationCoordinateIso]

/-- The coordinate of a free rank-one trivialization over `U`, read on an open subset `W ≤ U`:
the linear isomorphism between sections of the module sheaf and regular functions on `W`. -/
def trivializationCoordinate (M : X.Modules) {U W : X.Opens}
    (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U) (i : W ⟶ U) :
    Γ(M, W) ≃ₗ[Γ(X, W)] Γ(X, W) where
  -- Sections of `M.over U` and of the unit sheaf over `Over.mk i` are, by definition of the
  -- pushforward along `Over.forget U`, sections of `M` and of `𝒪_X` over `W`; over each open the
  -- unit sheaf is the ring of sections as a module over itself.
  toFun s := (trivializationCoordinateIso M e).hom.val.app (op (Over.mk i)) s
  invFun r := (trivializationCoordinateIso M e).inv.val.app (op (Over.mk i)) r
  map_add' := map_add _
  map_smul' := ((trivializationCoordinateIso M e).hom.val.app (op (Over.mk i))).hom.map_smul
  left_inv s := Iso.hom_inv_id_apply ((SheafOfModules.forget _ ⋙
    PresheafOfModules.toPresheaf _).mapIso (trivializationCoordinateIso M e) |>.app
      (op (Over.mk i))) (s : Γ(M, W))
  right_inv r := Iso.inv_hom_id_apply ((SheafOfModules.forget _ ⋙
    PresheafOfModules.toPresheaf _).mapIso (trivializationCoordinateIso M e) |>.app
      (op (Over.mk i))) (r : Γ(X, W))

/-- The coordinate on `W ≤ U` is the component of the coordinate isomorphism at `W`. -/
theorem trivializationCoordinate_apply (M : X.Modules) {U W : X.Opens}
    (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U) (i : W ⟶ U)
    (s : Γ(M, W)) :
    trivializationCoordinate M e i s =
      (trivializationCoordinateIso M e).hom.val.app (op (Over.mk i)) s := by
  rfl

/-- The inverse coordinate on a smaller open is the component of the inverse isomorphism. -/
theorem trivializationCoordinate_symm_apply (M : X.Modules) {U W : X.Opens}
    (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U) (i : W ⟶ U)
    (r : Γ(X, W)) :
    (trivializationCoordinate M e i).symm r =
      (trivializationCoordinateIso M e).inv.val.app (op (Over.mk i)) r := by
  rfl

/-- The coordinate of a free rank-one trivialization commutes with restriction to a smaller open
subset. -/
@[simp]
theorem trivializationCoordinate_map (M : X.Modules) {U W W' : X.Opens}
    (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U) (i : W ⟶ U)
    (j : W' ⟶ W) (s : Γ(M, W)) :
    trivializationCoordinate M e (j ≫ i) (M.presheaf.map j.op s) =
      X.presheaf.map j.op (trivializationCoordinate M e i s) :=
  -- Restriction in `M.over U` and in the unit sheaf along `Over.homMk j` is, by definition of
  -- the pushforward along `Over.forget U`, restriction in `M` and in `𝒪_X` along `j`.
  ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
    (trivializationCoordinateIso M e).hom).naturality_apply
      (Over.homMk j : Over.mk (j ≫ i) ⟶ Over.mk i).op s

/-- The inverse coordinate of a free rank-one trivialization commutes with restriction to a
smaller open subset. -/
@[simp]
theorem map_trivializationCoordinate_symm (M : X.Modules) {U W W' : X.Opens}
    (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U) (i : W ⟶ U)
    (j : W' ⟶ W) (r : Γ(X, W)) :
    M.presheaf.map j.op ((trivializationCoordinate M e i).symm r) =
      (trivializationCoordinate M e (j ≫ i)).symm (X.presheaf.map j.op r) := by
  rw [LinearEquiv.eq_symm_apply, trivializationCoordinate_map, LinearEquiv.apply_symm_apply]

/-- The basis section of a line bundle over an open subset carrying a chosen rank-one
trivialization. -/
def trivializationGenerator (M : X.Modules) {V : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) : Γ(M, V) :=
  (trivializationCoordinate M t (𝟙 V)).symm 1

/-- For a trivialization from the unit sheaf, its basis section is the image of one. -/
theorem trivializationGenerator_freePUnitIsoUnit_trans (M : X.Modules) {U : X.Opens}
    (f : SheafOfModules.unit (X.ringCatSheaf.over U) ≅ M.over U) :
    trivializationGenerator M (TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ f) =
      f.hom.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U)) := by
  rw [trivializationGenerator, trivializationCoordinate_symm_apply,
    trivializationCoordinateIso_freePUnitIsoUnit_trans, Iso.symm_inv]

/-- The chosen trivialization reads the restriction of its basis section to any open subset
`W ≤ V` as the constant coordinate one. -/
@[simp]
theorem trivializationCoordinate_map_trivializationGenerator (M : X.Modules) {V W : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) (i : W ⟶ V) :
    trivializationCoordinate M t i (M.presheaf.map i.op (trivializationGenerator M t)) = 1 := by
  let c := (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
    (trivializationCoordinateIso M t).inv
  have h := c.naturality_apply (Over.homMk i : Over.mk i ⟶ Over.mk (𝟙 V)).op (1 : Γ(X, V))
  -- Restriction in `M.over V` and in the unit sheaf along `Over.homMk i` is, by definition of
  -- the pushforward along `Over.forget V`, restriction in `M` and in `𝒪_X` along `i`.
  have h' : M.presheaf.map i.op (trivializationGenerator M t) =
      (trivializationCoordinate M t i).symm (X.presheaf.map i.op 1) := by
    have hM : M.presheaf.map i.op (trivializationGenerator M t) =
        (M.over V).val.presheaf.map (Over.homMk i : Over.mk i ⟶ Over.mk (𝟙 V)).op
          (trivializationGenerator M t) := rfl
    have hX : (X.presheaf.map i.op 1 : Γ(X, W)) =
        (SheafOfModules.unit (X.ringCatSheaf.over V)).val.presheaf.map
          (Over.homMk i : Over.mk i ⟶ Over.mk (𝟙 V)).op (1 : Γ(X, V)) := rfl
    rw [hM, hX]
    exact h.symm
  rw [h', map_one, LinearEquiv.apply_symm_apply]

/-- The basis section of a rank-one trivialization has coordinate one. -/
@[simp]
theorem trivializationCoordinate_trivializationGenerator (M : X.Modules) {V : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) :
    trivializationCoordinate M t (𝟙 V) (trivializationGenerator M t) = 1 := by
  have h := trivializationCoordinate_map_trivializationGenerator M t (𝟙 V)
  rwa [op_id, M.presheaf.map_id, ConcreteCategory.id_apply] at h

/-- A section is its coordinate times the restricted basis section of a rank-one
trivialization. -/
theorem eq_trivializationCoordinate_smul_map_trivializationGenerator (M : X.Modules)
    {V W : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) (i : W ⟶ V)
    (s : Γ(M, W)) :
    s = trivializationCoordinate M t i s •
      M.presheaf.map i.op (trivializationGenerator M t) := by
  apply (trivializationCoordinate M t i).injective
  rw [LinearEquiv.map_smul, trivializationCoordinate_map_trivializationGenerator,
    smul_eq_mul, mul_one]

/-- On an open subset `W ≤ V`, every section is a unique regular-function multiple of the
restriction of the basis section of a rank-one trivialization over `V`. -/
theorem existsUnique_eq_smul_map_trivializationGenerator (M : X.Modules) {V W : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) (i : W ⟶ V)
    (s : Γ(M, W)) :
    ∃! r : Γ(X, W), s = r • M.presheaf.map i.op (trivializationGenerator M t) := by
  refine ⟨trivializationCoordinate M t i s,
    eq_trivializationCoordinate_smul_map_trivializationGenerator M t i s, ?_⟩
  intro r hr
  rw [hr, LinearEquiv.map_smul, trivializationCoordinate_map_trivializationGenerator,
    smul_eq_mul, mul_one]

section

open TopologicalSpace

variable (M : X.Modules) {U : X.Opens}
  (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U)
  (hU : Dense (U : Set X))

/-- Multiplication by a regular unit on a smaller open gives another local basis. -/
theorem exists_trivializationGenerator_eq_smul {W : X.Opens} (i : W ⟶ U)
    (b : Γ(X, W)) (hb : IsUnit b) :
    ∃ t : SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W,
      trivializationGenerator M t = b • M.presheaf.map i.op (trivializationGenerator M e) := by
  let s := b • M.presheaf.map i.op (trivializationGenerator M e)
  have hs (T : X.Opens) (j : T ⟶ W) :
      Function.Bijective fun a : Γ(X, T) ↦ a • M.presheaf.map j.op s := by
    let l := trivializationCoordinate M e (j ≫ i)
    apply (Function.Bijective.of_comp_iff' l.bijective _).mp
    have hu := hb.map (X.presheaf.map j.op).hom
    simpa only [Function.comp_def, l, s, LinearEquiv.map_smul, M.map_smul,
      ← Functor.map_comp_apply, ← op_comp, trivializationCoordinate_map_trivializationGenerator,
      smul_eq_mul, mul_one] using (IsUnit.isUnit_iff_mulRight_bijective.mp hu)
  let f := TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul s hs
  refine ⟨TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ f, ?_⟩
  rw [trivializationGenerator_freePUnitIsoUnit_trans]
  -- The sheaf on the slice uses M.val.map. On underlying sections over T this
  -- is the same restriction as M.presheaf.map, with the module action forgotten.
  rw [show f.hom.val.app (op (Over.mk (𝟙 W))) (1 : Γ(X, W)) =
      (1 : Γ(X, W)) • M.presheaf.map (𝟙 W).op s from
    TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul_hom_val_app s hs (Over.mk (𝟙 W)) 1]
  simp [s]

include hU in
/-- Given a trivialization on a dense open `U`, each section over a nonempty open `V`
is a regular multiple of the chosen basis section after restricting both to some
nonempty open contained in `U` and `V`. -/
theorem exists_restrict_eq_smul_trivializationGenerator {V : X.Opens} [Nonempty V]
    (s : Γ(M, V)) :
    ∃ (W : X.Opens) (_ : Nonempty W) (i : W ⟶ V) (j : W ⟶ U) (r : Γ(X, W)),
      M.presheaf.map i.op s = r • M.presheaf.map j.op (trivializationGenerator M e) := by
  have h : Nonempty (V ⊓ U : X.Opens) := Opens.nonempty_coeSort.mpr
    (hU.inter_open_nonempty V V.isOpen (Opens.nonempty_coeSort.mp ‹_›))
  let i : V ⊓ U ⟶ V := homOfLE inf_le_left
  let j : V ⊓ U ⟶ U := homOfLE inf_le_right
  obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M e j
    (M.presheaf.map i.op s)
  exact ⟨_, h, i, j, r, hr⟩

end

/-- On an open subset `W` contained in the domains of two rank-one trivializations, the
restrictions of their basis sections differ by a unique unit of the regular functions on `W`. -/
theorem existsUnique_map_trivializationGenerator_eq_smul (M : X.Modules) {V₁ V₂ W : X.Opens}
    (t₁ : SheafOfModules.free (R := X.ringCatSheaf.over V₁) PUnit ≅ M.over V₁)
    (t₂ : SheafOfModules.free (R := X.ringCatSheaf.over V₂) PUnit ≅ M.over V₂)
    (i₁ : W ⟶ V₁) (i₂ : W ⟶ V₂) :
    ∃! u : Γ(X, W)ˣ, M.presheaf.map i₁.op (trivializationGenerator M t₁) =
      (u : Γ(X, W)) • M.presheaf.map i₂.op (trivializationGenerator M t₂) := by
  obtain ⟨r, hr, hr_unique⟩ := existsUnique_eq_smul_map_trivializationGenerator M t₂ i₂
    (M.presheaf.map i₁.op (trivializationGenerator M t₁))
  obtain ⟨s, hs, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M t₁ i₁
    (M.presheaf.map i₂.op (trivializationGenerator M t₂))
  obtain ⟨r₁, -, h_unique⟩ := existsUnique_eq_smul_map_trivializationGenerator M t₁ i₁
    (M.presheaf.map i₁.op (trivializationGenerator M t₁))
  have hrs : r * s = 1 := by
    refine (h_unique (r * s) ?_).trans (h_unique 1 (one_smul _ _).symm).symm
    beta_reduce
    rw [mul_smul, ← hs, ← hr]
  refine ⟨Units.mkOfMulEqOne r s hrs, hr, fun u hu ↦ Units.ext ?_⟩
  rw [Units.val_mkOfMulEqOne]
  exact hr_unique _ hu

/-- The distinguished basis section of a rank-one trivialization is nonzero on a nonempty open
subset. -/
theorem trivializationGenerator_ne_zero (M : X.Modules) {V : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V)
    [Nonempty V] :
    trivializationGenerator M t ≠ 0 := by
  intro h
  have hcoord := trivializationCoordinate_map_trivializationGenerator M t (𝟙 V)
  rw [op_id, M.presheaf.map_id, ConcreteCategory.id_apply, h, map_zero] at hcoord
  exact zero_ne_one (α := Γ(X, V)) hcoord

open TopologicalSpace in
/-- Every point of a scheme lies in the domain of a rank-one trivialization of an invertible
sheaf. -/
theorem exists_mem_trivialization (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (x : X) :
    ∃ (V : X.Opens) (_ : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V),
      x ∈ V := by
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
  have ht : ⨆ i, t.X i = ⊤ := by
    simpa only [IsOpenCover] using (Opens.coversTop_iff (X : Type u) t.X).mp t.coversTop
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (ht ▸ Opens.mem_top x : x ∈ ⨆ i, t.X i)
  exact ⟨t.X i, t.iso i, hi⟩

end

end AlgebraicGeometry.Scheme.Modules
