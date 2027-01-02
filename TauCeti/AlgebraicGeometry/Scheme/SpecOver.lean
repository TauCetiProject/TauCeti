/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.RingTheory.Spectrum.Prime.Point
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Schemes and morphisms over an affine base

For a scheme with an explicit structure morphism `π : X ⟶ Spec R`, sections over each open
carry an `R`-algebra structure, and restriction maps are algebra homomorphisms. These algebra
structures are supplied explicitly and can be installed locally, without a global instance.

For commutative `R`-algebras `A` and `B`, the scheme `Spec B` is a scheme over `Spec R` through
Mathlib's `AlgebraicGeometry.specOverSpec`. This file identifies the morphisms
`Spec B ⟶ Spec A` over `Spec R`, in the vocabulary `Scheme.Hom.IsOver` of schemes over a base,
with the `R`-algebra homomorphisms `A →ₐ[R] B`. It is the `OverClass` form of Mathlib's
`AlgebraicGeometry.Spec.homEquivAlgHom`, whose compatibility condition is the explicit equation
of structure morphisms.

In particular, for a field `K`, the `K`-points of an affine `K`-scheme `Spec A` in the
functor-of-points sense, the morphisms `Spec K ⟶ Spec A` over `Spec K`, are the
`K`-algebra homomorphisms `A →ₐ[K] K`. A bare scheme morphism `Spec K ⟶ Spec A` is a ring
homomorphism `A →+* K` and need not be `K`-linear.

A morphism `Spec B ⟶ X` over `Spec R` whose image lies in an affine open `Spec A ⟶ X` over
`Spec R` factors through it by a unique `R`-algebra homomorphism `A →ₐ[R] B`. For a field `L`, an
`L`-valued point of a scheme locally of finite type over `Spec R` therefore factors through the
spectrum of a finitely generated `R`-algebra, by an affine chart around its image.

The same correspondence is stated for Mathlib's bundled spectrum functor
`AlgebraicGeometry.algSpec`, whose morphisms are morphisms in the category of schemes over
`Spec R`: maps `algSpec B ⟶ algSpec A` are the `R`-algebra homomorphisms `A →ₐ[R] B`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.sectionsAlgebra`: the algebra of sections over an arbitrary
  open induced by an explicit morphism to `Spec R`.
* `CategoryTheory.Over.sectionsAlgebra`: the same algebra for an object of the category of schemes
  over `Spec R`, for use as a local instance.
* `AlgebraicGeometry.Scheme.Hom.algebraMap_sections`: the ring map underlying that algebra.
* `AlgebraicGeometry.Scheme.Hom.fromSpec_toSpec`: an affine open chart respects its induced
  algebra structure over `R`.
* `AlgebraicGeometry.IsAffineOpen.fromSpecOver`: the canonical affine open chart as a morphism
  over the affine base.
* `AlgebraicGeometry.IsAffineOpen.exists_isOpenImmersion_range_eq`: an affine open of a scheme over
  `Spec R` is the image of an open immersion `Spec A ⟶ X` over `Spec R`;
  `AlgebraicGeometry.Scheme.Hom.exists_isOpenImmersion_mem_range` gives one through each point.
* `AlgebraicGeometry.Scheme.Hom.resₐ`: restriction of sections as an algebra homomorphism.
* `AlgebraicGeometry.Scheme.Hom.resₐ_toRingHom`: the underlying restriction ring homomorphism.
* `AlgebraicGeometry.Scheme.Hom.isScalarTower_restrictionAlgebra`: the induced algebras form a
  scalar tower with restriction of functions.
* `AlgebraicGeometry.Scheme.Hom.appLEₐ`: the pullback of sections `Γ(X, U) → Γ(Y, V)` along a
  morphism over `Spec R`, as an algebra homomorphism.
* `AlgebraicGeometry.Spec.map_algebraMap_self`: `Spec.map (CommRingCat.ofHom (algebraMap R R))` is
  the identity of `Spec R`.
* `AlgebraicGeometry.Scheme.Hom.commSq_specMap_algebraMap_self`: a morphism over `Spec R` forms a
  commutative square with the structure morphisms and
  `Spec.map (CommRingCat.ofHom (algebraMap R R))`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_specMap_algebraMap_self`: for an isomorphism over
  `Spec R`, that square is cartesian.
* `AlgebraicGeometry.Scheme.Hom.overSpecPullback`: a base change `Y ×_X Spec R` along a morphism
  `Spec R ⟶ X` lies over `Spec R` through its second projection
  (`AlgebraicGeometry.Scheme.Hom.pullback_Spec_over`).
* `AlgebraicGeometry.Scheme.Hom.isOver_left`: the underlying morphism of a morphism
  `Over.mk (X ↘ S) ⟶ Over.mk (Y ↘ S)` is a morphism over `S`.
* `AlgebraicGeometry.Scheme.isOver_spec`: the structure morphism `X ↘ Spec R` is a morphism over
  `Spec R` (where `Spec R` lies over itself via `AlgebraicGeometry.specOverSpec`).
* `CategoryTheory.IsPullback.comp_toSpecΓ`: a cartesian square over a morphism
  `t : T ⟶ Spec R` with `T` affine is cartesian over the corresponding `Spec Γ(T, ⊤) ⟶ Spec R`.
* `TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom`: morphisms `Spec B ⟶ Spec A` over `Spec R`
  are the `R`-algebra homomorphisms `A →ₐ[R] B`.
* `TauCeti.AlgebraicGeometry.specOverMap`: the morphism `Spec B ⟶ Spec A` of schemes over
  `Spec R` of an `R`-algebra homomorphism `A →ₐ[R] B`.
* `TauCeti.AlgebraicGeometry.overMapObjOverMkIsoOverMk`: for a tower `R → A → B`, the
  scheme `Spec B` over `Spec A`, viewed over `Spec R`, is `Spec B` over `Spec R`.
* `TauCeti.AlgebraicGeometry.existsUnique_spec_map_comp_eq_of_range_subset`: a morphism over
  `Spec R` with image in an affine open over `Spec R` factors through it by a unique algebra
  homomorphism.
* `CategoryTheory.Over.exists_finiteType_spec_map_comp_eq`: a point of a scheme locally
  of finite type over `Spec R` with values in a local ring factors through an affine open chart
  over `Spec R`, the spectrum of a finitely generated `R`-algebra.
* `CategoryTheory.Over.exists_finset_specOverMap_comp_eq`: such a point has finitely many
  coordinates, which determine its images under homomorphisms of `R`-algebras.
* `TauCeti.AlgebraicGeometry.exists_algHom_SpecMap_eq`: a morphism `Spec B ⟶ Spec A` over
  `Spec R` is `Spec.map` of an `R`-algebra homomorphism; `SpecMap_quotient_mk_comp_SpecMap_algHom`
  and `SpecMap_algHom_comp_quotient` compute its restriction to `Spec (B ⧸ I)`.
* `TauCeti.AlgebraicGeometry.exists_comp_SpecMap_algHom_eq_iff`: a homomorphism of `R`-algebras
  factors through another one exactly when its morphism of spectra does.
* `TauCeti.AlgebraicGeometry.specOverPointEquivPrimeSpectrum`: for an algebra integral over an
  algebraically closed field `k`, the points of its spectrum over `Spec k` with values in the
  spectrum of a domain are its underlying scheme points.
* `TauCeti.algSpec_map_left_ofAlgHom`: the underlying spectrum map of an algebra morphism.
* `TauCeti.AlgebraicGeometry.algSpecHomEquivAlgHom`: morphisms `algSpec B ⟶ algSpec A` of schemes
  over `Spec R` are the `R`-algebra homomorphisms `A →ₐ[R] B`.
* `AlgebraicGeometry.isAffine_algSpec_obj_left`: the underlying scheme of `algSpec A` is affine.
* `AlgebraicGeometry.algSpecΓIso`: the global sections of `algSpec A` are `A`.
* `TauCeti.AlgebraicGeometry.algSpecObjIsoOverMk`: `algSpec A` is `Spec A` with structure
  morphism `Spec.algebraMap R A`.
* `TauCeti.AlgebraicGeometry.algSpecCompOverMapIso`: `Spec A` of a `k`-algebra, viewed over `Spec R`
  through `Spec k ⟶ Spec R`, is `Spec A` of `A` regarded as an `R`-algebra.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))

/-- The sections over an open `U` form an `R`-algebra through the structure morphism `π`.
Install this structure locally when using the associated restriction algebra homomorphisms. -/
@[instance_reducible]
noncomputable def sectionsAlgebra (U : X.Opens) : Algebra R Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appLE ⊤ U fun _ _ ↦ trivial).hom.toAlgebra

/-- The ring of functions on an open of a scheme `X` over `R`, as an `R`-algebra. This is
`AlgebraicGeometry.Scheme.Hom.sectionsAlgebra` for an object `X` of the category of schemes over
`Spec R`, which unlike a morphism to `Spec R` is determined by the type `Γ(X, U)`. So it can be used
as a local instance. -/
noncomputable abbrev _root_.CategoryTheory.Over.sectionsAlgebra (X : Over (Spec (.of R)))
    (U : X.left.Opens) : Algebra R Γ(X.left, U) :=
  X.hom.sectionsAlgebra U

/-- The algebra map on sections is the pullback from the global sections of `Spec R`. -/
theorem algebraMap_sections (U : X.Opens) :
    @algebraMap R Γ(X, U) _ _ (sectionsAlgebra π U) =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appLE ⊤ U fun _ _ ↦ trivial).hom := by
  rfl

/-- The inclusion `Spec Γ(X, U) ⟶ X` of an affine open respects its induced `R`-algebra. -/
theorem fromSpec_toSpec {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ π =
      Spec.map (CommRingCat.ofHom (@algebraMap R Γ(X, U) _ _ (sectionsAlgebra π U))) := by
  rw [IsAffineOpen.fromSpec_comp_eq_SpecMap, algebraMap_sections, CommRingCat.ofHom_hom]

/-- Restriction of sections as a map of the `R`-algebras induced by `π`. -/
noncomputable def resₐ {U V : X.Opens} (h : V ≤ U) :
    letI := sectionsAlgebra π U
    letI := sectionsAlgebra π V
    Γ(X, U) →ₐ[R] Γ(X, V) := by
  letI := sectionsAlgebra π U
  letI := sectionsAlgebra π V
  exact {
    toRingHom := (X.presheaf.map (homOfLE h).op).hom
    commutes' := fun r ↦ by
      exact congr(($(π.appLE_map (U := ⊤) (fun _ _ ↦ trivial) (homOfLE h).op)).hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom r)) }

/-- The ring homomorphism underlying algebraic restriction is presheaf restriction. -/
theorem resₐ_toRingHom {U V : X.Opens} (h : V ≤ U) :
    letI := sectionsAlgebra π U
    letI := sectionsAlgebra π V
    (π.resₐ h).toRingHom = (X.presheaf.map (homOfLE h).op).hom := by
  rfl

/-- For opens `V ≤ U`, the `R`-algebra structures induced by `π` on `Γ(X, U)` and `Γ(X, V)` form
a scalar tower with restriction of functions `Γ(X, U) → Γ(X, V)`. -/
theorem isScalarTower_restrictionAlgebra {U V : X.Opens} (h : V ≤ U) :
    letI := π.sectionsAlgebra U
    letI := π.sectionsAlgebra V
    letI := Scheme.restrictionAlgebra h
    IsScalarTower R Γ(X, U) Γ(X, V) :=
  letI := π.sectionsAlgebra U
  letI := π.sectionsAlgebra V
  letI := Scheme.restrictionAlgebra h
  .of_algebraMap_eq fun r ↦ by
    rw [Scheme.algebraMap_restrictionAlgebra, ← (π.resₐ h).commutes r]
    exact RingHom.congr_fun (π.resₐ_toRingHom h) _

section appLE

variable {π} {Y : Scheme.{u}} {π' : Y ⟶ Spec (.of R)} (g : Y ⟶ X)

/-- For `g : Y ⟶ X` over `Spec R`, the pullback of functions `g.appLE U V h : Γ(X, U) → Γ(Y, V)`
as a map of the `R`-algebras induced by the structure morphisms. -/
noncomputable def appLEₐ (hπ : g ≫ π = π') {U : X.Opens} {V : Y.Opens} (h : V ≤ g ⁻¹ᵁ U) :
    letI := sectionsAlgebra π U
    letI := sectionsAlgebra π' V
    Γ(X, U) →ₐ[R] Γ(Y, V) :=
  letI := sectionsAlgebra π U
  letI := sectionsAlgebra π' V
  { toRingHom := (g.appLE U V h).hom
    commutes' r := by
      subst hπ
      exact congr(($(Scheme.Hom.appLE_comp_appLE g π ⊤ U V (fun _ _ ↦ trivial) h)).hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom r)) }

/-- The ring homomorphism underlying `appLEₐ` is `appLE`. -/
theorem appLEₐ_toRingHom (hπ : g ≫ π = π') {U : X.Opens} {V : Y.Opens} (h : V ≤ g ⁻¹ᵁ U) :
    letI := sectionsAlgebra π U
    letI := sectionsAlgebra π' V
    (appLEₐ g hπ h).toRingHom = (g.appLE U V h).hom :=
  (rfl)

/-- `appLEₐ` acts on sections by `appLE`. -/
@[simp]
theorem appLEₐ_apply (hπ : g ≫ π = π') {U : X.Opens} {V : Y.Opens} (h : V ≤ g ⁻¹ᵁ U)
    (x : Γ(X, U)) :
    letI := sectionsAlgebra π U
    letI := sectionsAlgebra π' V
    appLEₐ g hπ h x = g.appLE U V h x :=
  (rfl)

end appLE

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.IsAffineOpen

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] {U : X.Opens}

/-- The canonical affine chart, regarded as a morphism of schemes over the affine base. -/
noncomputable def fromSpecOver (hU : IsAffineOpen U) :
    letI := (X ↘ Spec (.of R)).sectionsAlgebra U
    Over.mk (Spec.algebraMap R Γ(X, U)) ⟶ Over.mk (X ↘ Spec (.of R)) :=
  Over.homMk hU.fromSpec ((X ↘ Spec (.of R)).fromSpec_toSpec hU)

/-- The underlying scheme morphism of the chart over the base is its open immersion. -/
@[simp]
theorem fromSpecOver_left (hU : IsAffineOpen U) :
    (hU.fromSpecOver (R := R)).left = hU.fromSpec := by
  unfold fromSpecOver
  exact Over.homMk_left _ _

/-- The underlying morphism of the canonical affine chart over the base is an open immersion. -/
instance isOpenImmersion_fromSpecOver (hU : IsAffineOpen U) :
    IsOpenImmersion (hU.fromSpecOver (R := R)).left := by
  rw [fromSpecOver_left]
  infer_instance

omit [X.Over (Spec (.of R))] in
/-- Every affine open subset `U` of a scheme `X` over `Spec R` is the image of an open immersion
`ι : Spec A ⟶ X` over `Spec R`, namely `IsAffineOpen.fromSpec` for the `R`-algebra structure on
`Γ(X, U)` coming from the structure morphism. -/
theorem exists_isOpenImmersion_range_eq (hU : IsAffineOpen U) (π : X ⟶ Spec (.of R)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (ι : Spec (.of A) ⟶ X)
      (_ : IsOpenImmersion ι) (_ : ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R A))),
      Set.range ι = U :=
  letI := π.sectionsAlgebra U
  ⟨Γ(X, U), _, _, hU.fromSpec, inferInstance, π.fromSpec_toSpec hU, hU.range_fromSpec⟩

end AlgebraicGeometry.IsAffineOpen

/-- Every point of a scheme `X` over `Spec R` lies in the image of an open immersion
`ι : Spec A ⟶ X` over `Spec R`. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_isOpenImmersion_mem_range {R : Type u} [CommRing R]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) (x : X) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (ι : Spec (.of A) ⟶ X)
      (_ : IsOpenImmersion ι) (_ : ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R A))),
      x ∈ Set.range ι := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨A, _, _, ι, _, hι, hr⟩ := hU.exists_isOpenImmersion_range_eq π
  exact ⟨A, _, _, ι, inferInstance, hι, hr ▸ hxU⟩

namespace AlgebraicGeometry.Spec

/-- The structure morphism of `Spec R` as a scheme over `Spec R` is the identity. -/
theorem map_algebraMap_self (R : Type u) [CommRing R] :
    Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R)) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- The structure morphism of `Spec R` over itself, written with `algebraMap R R`, is an
isomorphism. -/
instance isIso_map_algebraMap_self (R : Type u) [CommRing R] :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
  rw [Spec.map_algebraMap_self]
  infer_instance

/-- The structure morphism `Spec R ↘ Spec R` of `Spec R` over itself is an isomorphism. In
particular it is proper. -/
instance isIso_specOverSpec_over (R : Type u) [CommRing R] :
    IsIso (Spec (.of R) ↘ Spec (.of R)) := by
  rw [specOverSpec_over]
  infer_instance

/-- The scheme morphism underlying `Spec.homEquivAlgHom.symm φ` is `Spec.map φ`. -/
@[simp]
theorem homEquivAlgHom_symm_apply_val {R A B : Type u}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) :
    (homEquivAlgHom.symm φ).val = Spec.map (CommRingCat.ofHom φ.toRingHom) :=
  -- The inverse equivalence forgets the algebra structure and applies `Spec.map` definitionally.
  (rfl)

/-- The algebra homomorphism associated to the spectrum of a ring map over the base
has that ring map as its underlying homomorphism. -/
@[simp]
theorem homEquivAlgHom_apply_specMap_toRingHom {R A B : Type u}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (g : CommRingCat.of A ⟶ CommRingCat.of B)
    (hg : Spec.map g ≫ Spec.algebraMap R A = Spec.algebraMap R B) :
    (homEquivAlgHom ⟨Spec.map g, hg⟩ : A →+* B) = g.hom := by
  have h := congrArg Subtype.val (homEquivAlgHom.symm_apply_apply ⟨Spec.map g, hg⟩)
  rw [homEquivAlgHom_symm_apply_val] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

end AlgebraicGeometry.Spec

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism `f : X ⟶ Y` over `Spec R` forms a commutative square with the structure morphisms
and `Spec.map (CommRingCat.ofHom (algebraMap R R))`. -/
theorem commSq_specMap_algebraMap_self {X Y : Scheme.{u}} (f : X ⟶ Y) (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [hf : f.IsOver (Spec (.of R))] :
    CommSq f (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
  refine ⟨?_⟩
  rw [Spec.map_algebraMap_self, Category.comp_id]
  exact hf.comp_over

/-- **An isomorphism over `Spec R` is a base change along the identity.** For an isomorphism
`f : X ⟶ Y` of schemes over `Spec R`, the square with sides `f`, the structure morphisms and
`Spec.map (CommRingCat.ofHom (algebraMap R R))` is cartesian. -/
theorem isPullback_specMap_algebraMap_self {X Y : Scheme.{u}} (f : X ⟶ Y) (R : Type u)
    [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [f.IsOver (Spec (.of R))]
    [IsIso f] :
    IsPullback f (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
  -- The bottom side is the identity of `Spec R`, so both horizontal sides are isomorphisms.
  exact IsPullback.of_horiz_isIso (f.commSq_specMap_algebraMap_self R)

/-- The underlying morphism of a morphism `Over.mk (X ↘ S) ⟶ Over.mk (Y ↘ S)` of schemes over `S`
is a morphism over `S`, for the given structure morphisms of `X` and `Y`. Mathlib's instance for
`g.left` uses the structure morphisms `OverClass.fromOver`, which instance search does not
identify with the given `X.Over S` and `Y.Over S`. -/
instance isOver_left {S X Y : Scheme.{u}} [X.Over S] [Y.Over S]
    (g : Over.mk (X ↘ S) ⟶ Over.mk (Y ↘ S)) : Scheme.Hom.IsOver (X := X) (Y := Y) g.left S :=
  ⟨Over.w g⟩

/-- A base change along a morphism from an affine scheme lies over that affine scheme through
the second projection. -/
noncomputable instance overSpecPullback {X Y : Scheme.{u}} (f : Y ⟶ X) {R : CommRingCat.{u}}
    (a : Spec R ⟶ X) : (Limits.pullback f a).Over (Spec R) :=
  ⟨Limits.pullback.snd f a⟩

/-- The structure morphism of a base change to an affine scheme is its second projection. -/
@[simp]
theorem pullback_Spec_over {X Y : Scheme.{u}} (f : Y ⟶ X) {R : CommRingCat.{u}}
    (a : Spec R ⟶ X) : Limits.pullback f a ↘ Spec R = Limits.pullback.snd f a := (rfl)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

/-- The structure morphism `X ↘ Spec R` of a scheme `X` over `Spec R` is a morphism over `Spec R`,
where `Spec R` lies over itself via `AlgebraicGeometry.specOverSpec`. -/
instance isOver_spec (X : Scheme.{u}) (R : Type u) [CommRing R] [X.Over (Spec (.of R))] :
    (X ↘ Spec (.of R)).IsOver (Spec (.of R)) where
  comp_over := by simp [specOverSpec_over]

end AlgebraicGeometry.Scheme

/-- For an affine scheme `T` with a morphism `t : T ⟶ Spec R`, a cartesian square over `t` stays
cartesian when `T` is replaced by the spectrum of its ring of functions, with the `R`-algebra
structure induced by `t`. -/
theorem CategoryTheory.IsPullback.comp_toSpecΓ {R : Type u} [CommRing R] {X Y T : Scheme.{u}}
    [IsAffine T] {a : Y ⟶ X} {p : Y ⟶ T} {f : X ⟶ Spec (.of R)} {t : T ⟶ Spec (.of R)}
    (H : IsPullback a p f t) :
    letI := t.sectionsAlgebra ⊤
    IsPullback a (p ≫ T.toSpecΓ) f (Spec.map (CommRingCat.ofHom (algebraMap R Γ(T, ⊤)))) := by
  let _ := t.sectionsAlgebra ⊤
  refine H.of_iso (Iso.refl _) (Iso.refl _) T.isoSpec (Iso.refl _) (by simp)
    (by simp [Scheme.isoSpec_hom]) (by simp) ?_
  rw [← t.fromSpec_toSpec (isAffineOpen_top T), IsAffineOpen.fromSpec_top, Iso.hom_inv_id_assoc,
    Iso.refl_hom, Category.comp_id]

namespace TauCeti.AlgebraicGeometry

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Morphisms `Spec B ⟶ Spec A` over `Spec R` are the `R`-algebra homomorphisms `A →ₐ[R] B`.
This is Mathlib's `AlgebraicGeometry.Spec.homEquivAlgHom`, with the compatibility with the
structure morphisms expressed by `Scheme.Hom.IsOver`. -/
noncomputable def specOverHomEquivAlgHom :
    {f : Spec (.of B) ⟶ Spec (.of A) // f.IsOver (Spec (.of R))} ≃ (A →ₐ[R] B) :=
  (Equiv.subtypeEquivRight fun f ↦ by
    rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over]).trans
    Spec.homEquivAlgHom

/-- The inverse of `specOverHomEquivAlgHom` applies `Spec` to an algebra homomorphism. -/
@[simp]
theorem coe_specOverHomEquivAlgHom_symm_apply (φ : A →ₐ[R] B) :
    (specOverHomEquivAlgHom.symm φ).val = Spec.map (CommRingCat.ofHom (φ : A →+* B)) :=
  (rfl)

/-- The morphism `Spec B ⟶ Spec A` over `Spec R`, in the category of schemes over `Spec R`, of a
homomorphism of `R`-algebras `A → B`; its underlying morphism is that of
`AlgebraicGeometry.Spec.homEquivAlgHom.symm ψ`. -/
noncomputable def specOverMap (ψ : A →ₐ[R] B) :
    Over.mk (Spec.algebraMap R B) ⟶ Over.mk (Spec.algebraMap R A) :=
  Over.homMk (Spec.homEquivAlgHom.symm ψ).val (Spec.homEquivAlgHom.symm ψ).property

/-- The underlying morphism of `specOverMap ψ` is the morphism of spectra of `ψ`. -/
@[simp]
theorem specOverMap_left (ψ : A →ₐ[R] B) :
    (specOverMap ψ).left = Spec.map (CommRingCat.ofHom ψ.toRingHom) :=
  (rfl)

/-- The identity of an algebra induces the identity of its spectrum over `Spec R`. -/
@[simp]
theorem specOverMap_id : specOverMap (AlgHom.id R A) = 𝟙 (Over.mk (Spec.algebraMap R A)) :=
  Over.OverMorphism.ext <| by
    simp only [specOverMap_left, AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom,
      CommRingCat.ofHom_id, Spec.map_id, Over.id_left, Over.mk_left]

/-- The spectrum over `Spec R` is contravariantly functorial in the algebra. -/
theorem specOverMap_comp {C : Type u} [CommRing C] [Algebra R C] (ψ : B →ₐ[R] C)
    (φ : A →ₐ[R] B) : specOverMap (ψ.comp φ) = specOverMap ψ ≫ specOverMap φ :=
  Over.OverMorphism.ext <| by
    simp only [Over.comp_left, specOverMap_left, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom,
      CommRingCat.ofHom_comp, Spec.map_comp]

section Tower

variable (R A B) [Algebra A B] [IsScalarTower R A B]

/-- For a tower `R → A → B` of algebras, `Spec B` over `Spec A`, viewed over `Spec R` through
`Spec A ⟶ Spec R`, is `Spec B` with its structure morphism over `Spec R`. -/
noncomputable def overMapObjOverMkIsoOverMk :
    (Over.map (Spec.algebraMap R A)).obj (Over.mk (Spec.algebraMap A B)) ≅
      Over.mk (Spec.algebraMap R B) :=
  Over.isoMk (Iso.refl _) <| by
    simp only [Iso.refl_hom, Category.id_comp, Over.mk_hom, Over.map_obj_hom, Spec.algebraMap,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq R A B]

/-- The underlying scheme morphism of `overMapObjOverMkIsoOverMk` is the identity of `Spec B`. -/
@[simp]
theorem overMapObjOverMkIsoOverMk_hom_left :
    (overMapObjOverMkIsoOverMk R A B).hom.left = 𝟙 (Spec (.of B)) :=
  (rfl)

/-- The underlying scheme morphism of the inverse of `overMapObjOverMkIsoOverMk` is the identity of
`Spec B`. -/
@[simp]
theorem overMapObjOverMkIsoOverMk_inv_left :
    (overMapObjOverMkIsoOverMk R A B).inv.left = 𝟙 (Spec (.of B)) :=
  (rfl)

end Tower

/-- The points of an affine scheme whose coordinate algebra is integral over an algebraically
closed field `k`, with values in the spectrum of any `k`-algebra that is a domain (for instance an
extension field of `k`), correspond to its underlying scheme points. This is the scheme-level form
of `TauCeti.algHomEquivPrimeSpectrumOfIsIntegral`. -/
noncomputable def specOverPointEquivPrimeSpectrum (k A Ω : Type u) [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.IsIntegral k A] [CommRing Ω] [IsDomain Ω]
    [Algebra k Ω] :
    {f : Spec (.of Ω) ⟶ Spec (.of A) // f.IsOver (Spec (.of k))} ≃ PrimeSpectrum A :=
  specOverHomEquivAlgHom.trans (algHomEquivPrimeSpectrumOfIsIntegral k A Ω)

section specOverPointEquivPrimeSpectrum

variable {k A Ω : Type u} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.IsIntegral k A] [CommRing Ω] [IsDomain Ω] [Algebra k Ω]

/-- The point assigned by the correspondence is the image of the generic point of the test
spectrum, which for a test field is its unique point. -/
@[simp]
theorem specOverPointEquivPrimeSpectrum_apply
    (f : {f : Spec (.of Ω) ⟶ Spec (.of A) // f.IsOver (Spec (.of k))}) :
    specOverPointEquivPrimeSpectrum k A Ω f = f.val (⊥ : PrimeSpectrum Ω) := by
  obtain ⟨φ, rfl⟩ := specOverHomEquivAlgHom.symm.surjective f
  ext1
  simp [specOverPointEquivPrimeSpectrum, RingHom.ker_eq_comap_bot,
    Spec.map_apply (CommRingCat.ofHom (φ : A →+* Ω)) (⊥ : PrimeSpectrum Ω)]

/-- The morphism assigned to a prime is `Spec.map` of the corresponding point of the algebra. -/
@[simp]
theorem coe_specOverPointEquivPrimeSpectrum_symm_apply (p : PrimeSpectrum A) :
    ((specOverPointEquivPrimeSpectrum k A Ω).symm p).val =
      Spec.map (CommRingCat.ofHom
        ((algHomEquivPrimeSpectrumOfIsIntegral k A Ω).symm p : A →+* Ω)) :=
  (rfl)

/-- Changing the test spectrum along `Spec` of a `k`-algebra map does not change the
corresponding scheme point. -/
theorem specOverPointEquivPrimeSpectrum_specMap_comp {Ω' : Type u} [CommRing Ω'] [IsDomain Ω']
    [Algebra k Ω'] (g : Ω →ₐ[k] Ω') (f : Spec (.of Ω) ⟶ Spec (.of A))
    [f.IsOver (Spec (.of k))] :
    specOverPointEquivPrimeSpectrum k A Ω'
        ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ f, inferInstance⟩ =
      specOverPointEquivPrimeSpectrum k A Ω ⟨f, inferInstance⟩ := by
  obtain ⟨φ, hφ⟩ := (specOverHomEquivAlgHom (R := k)).symm.surjective ⟨f, inferInstance⟩
  have hf : f = Spec.map (CommRingCat.ofHom (φ : A →+* Ω)) := congrArg Subtype.val hφ.symm
  have hcomp : (⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ f, inferInstance⟩ :
      {f : Spec (.of Ω') ⟶ Spec (.of A) // f.IsOver (Spec (.of k))}) =
      specOverHomEquivAlgHom.symm (g.comp φ) := by
    apply Subtype.ext
    simp only [coe_specOverHomEquivAlgHom_symm_apply, hf]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_toRingHom,
      AlgHom.toRingHom_eq_coe]
  simp only [hcomp, ← hφ, specOverPointEquivPrimeSpectrum, Equiv.trans_apply,
    Equiv.apply_symm_apply, algHomEquivPrimeSpectrumOfIsIntegral_comp_left]

end specOverPointEquivPrimeSpectrum

/-- Applying `Spec` to the algebra homomorphism of a morphism over `Spec R` recovers the
morphism. -/
@[simp]
theorem spec_map_specOverHomEquivAlgHom
    (f : {f : Spec (.of B) ⟶ Spec (.of A) // f.IsOver (Spec (.of R))}) :
    Spec.map (CommRingCat.ofHom (specOverHomEquivAlgHom f : A →+* B)) = f.val := by
  rw [← coe_specOverHomEquivAlgHom_symm_apply, Equiv.symm_apply_apply]

/-- A morphism `p : Spec B ⟶ X` over `Spec R` whose image lies in the image of an open immersion
`f : Spec A ⟶ X` over `Spec R` factors through `f` by a unique `R`-algebra homomorphism
`A →ₐ[R] B`. -/
theorem existsUnique_spec_map_comp_eq_of_range_subset {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (f : Spec (.of A) ⟶ X) [IsOpenImmersion f] [f.IsOver (Spec (.of R))]
    (p : Spec (.of B) ⟶ X) [p.IsOver (Spec (.of R))] (h : Set.range p ⊆ Set.range f) :
    ∃! φ : A →ₐ[R] B, Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f = p := by
  have hlift : (IsOpenImmersion.lift f p h).IsOver (Spec (.of R)) := by
    rw [Scheme.Hom.isOver_iff, ← comp_over f, IsOpenImmersion.lift_fac_assoc, comp_over]
  refine ⟨specOverHomEquivAlgHom ⟨_, hlift⟩, ?_, fun ψ hψ ↦ ?_⟩
  · beta_reduce
    rw [AlgHom.toRingHom_eq_coe, spec_map_specOverHomEquivAlgHom, IsOpenImmersion.lift_fac]
  · rw [← Equiv.symm_apply_eq]
    exact Subtype.ext <|
      (coe_specOverHomEquivAlgHom_symm_apply ψ).trans (IsOpenImmersion.lift_uniq f p h _ hψ)

/-- Every morphism `Spec B ⟶ Spec A` over `Spec R` is `Spec.map` of an `R`-algebra map
`A →ₐ[R] B`: the surjectivity half of Mathlib's `Spec.homEquivAlgHom`, in the form used to
rewrite a morphism of affine schemes. -/
theorem exists_algHom_SpecMap_eq (l : Spec (.of B) ⟶ Spec (.of A))
    (hl : l ≫ Spec.algebraMap R A = Spec.algebraMap R B) :
    ∃ f : A →ₐ[R] B, Spec.map (CommRingCat.ofHom f.toRingHom) = l :=
  ⟨Spec.homEquivAlgHom ⟨l, hl⟩, by
    rw [← Spec.homEquivAlgHom_symm_apply_val, Equiv.symm_apply_apply]⟩

/-- **Factorizations of `R`-algebra maps and of morphisms of spectra.** For `R`-algebra maps
`φ : A →ₐ[R] B` and `x : A →ₐ[R] C`, the morphism `Spec C ⟶ Spec A` of `x` factors through the
morphism `Spec B ⟶ Spec A` of `φ` exactly when `x` factors through `φ`. -/
theorem exists_comp_SpecMap_algHom_eq_iff {C : Type u} [CommRing C] [Algebra R C] (φ : A →ₐ[R] B)
    (x : A →ₐ[R] C) :
    (∃ q : Spec (.of C) ⟶ Spec (.of B), q ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
      Spec.map (CommRingCat.ofHom x.toRingHom)) ↔ ∃ f : B →ₐ[R] C, f.comp φ = x := by
  constructor
  · rintro ⟨q, hq⟩
    -- The morphism `q` is over `Spec R`, because those of `φ` and `x` are.
    have hφ := (Spec.homEquivAlgHom.symm φ).property
    have hx := (Spec.homEquivAlgHom.symm x).property
    rw [Spec.homEquivAlgHom_symm_apply_val] at hφ hx
    obtain ⟨f, rfl⟩ := exists_algHom_SpecMap_eq q (by rw [← hφ, ← hx, ← hq, Category.assoc])
    rw [← Spec.map_comp, Spec.map_inj] at hq
    exact ⟨f, AlgHom.ext (ConcreteCategory.congr_hom hq)⟩
  · rintro ⟨f, rfl⟩
    exact ⟨Spec.map (CommRingCat.ofHom f.toRingHom), by
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
        AlgHom.comp_toRingHom]⟩

/-- Restricting `Spec B ⟶ Spec A` along `Spec (B ⧸ I) ⟶ Spec B` composes the `R`-algebra map with
the quotient map. -/
theorem SpecMap_quotient_mk_comp_SpecMap_algHom (I : Ideal B) (f : A →ₐ[R] B) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mkₐ R I).comp f).toRingHom) := by
  rw [← Spec.map_comp]
  rfl

/-- The lifting problem for `Spec (B ⧸ I) ⟶ Spec B` over `Spec R` coming from an `R`-algebra map
`A →ₐ[R] B ⧸ I`. -/
theorem SpecMap_algHom_comp_quotient (I : Ideal B) (f : A →ₐ[R] B ⧸ I) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.algebraMap R A =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Spec.algebraMap R B := by
  exact (Spec.homEquivAlgHom.symm f).property.trans (by rw [← Spec.map_comp]; rfl)

section algSpec

/-- Applying `algSpec` to an algebra homomorphism has underlying scheme map `Spec.map` of its
underlying ring homomorphism.

Mathlib's `algSpec_map_left` leaves this map expressed through the `CommAlgCat`/under-category
equivalence, and no public computation lemma exposes the resulting `Under.Hom.right`. The final
reduction is therefore definitional and is localized here. -/
@[simp↓]
lemma _root_.TauCeti.algSpec_map_left_ofAlgHom (R : Type u) [CommRing R] {A B : Type u}
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) :
    ((algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom f).op).left =
        Spec.map (CommRingCat.ofHom f) := by
  rw [algSpec_map_left, ← AlgHom.toRingHom_eq_coe]
  rfl

variable {R : CommRingCat.{u}} {A B : CommAlgCat.{u} R}

/-- Transporting the target of an algebra homomorphism along an equality of algebras
transports the underlying scheme morphism of its spectrum. -/
theorem algSpec_map_left_heq {C : CommAlgCat.{u} R}
    {f : A ⟶ B} {g : A ⟶ C} (h : B = C) (hg : f ≫ eqToHom h = g) :
    HEq ((algSpec R).map f.op).left ((algSpec R).map g.op).left := by
  subst C
  rw [eqToHom_refl, Category.comp_id] at hg
  rw [hg]

/-- The underlying scheme of `(algSpec R).obj X` is `Spec X.unop`, hence affine. Instance search
does not see this without unfolding `algSpec`. The object is a variable `X` rather than `op A`
so that the instance also applies over a base written as `CommRingCat.of A`. -/
instance _root_.AlgebraicGeometry.isAffine_algSpec_obj_left {X : (CommAlgCat.{u} R)ᵒᵖ} :
    IsAffine ((algSpec R).obj X).left :=
  isAffine_Spec _

open MonoidalCategory CartesianMonoidalCategory in
/-- The spectrum of `S` as an `S`-algebra is the unit of the schemes over `Spec S`. -/
instance isIso_toUnit_algSpec_self {S : Type u} [CommRing S] :
    IsIso (toUnit ((algSpec (CommRingCat.of S)).obj (op (CommAlgCat.of S S)))) := by
  let : (algSpec (CommRingCat.of S)).Braided := braidedAlgSpec
  let e := Functor.Monoidal.εIso (algSpec (CommRingCat.of S))
  have he : toUnit ((algSpec (CommRingCat.of S)).obj (op (.of S S))) = e.inv := toUnit_unique _ _
  rw [he]
  infer_instance

variable (A) in
/-- The global sections of the `Spec R`-scheme `Spec A` of an `R`-algebra `A` are `A`. This is
Mathlib's `AlgebraicGeometry.Scheme.ΓSpecIso`, stated for the underlying scheme of
`(algSpec R).obj (op A)`, whose ring of global sections acts on the sections of modules over it. -/
noncomputable abbrev _root_.AlgebraicGeometry.algSpecΓIso :
    Γ(((algSpec R).obj (op A)).left, ⊤) ≅ CommRingCat.of A :=
  Scheme.ΓSpecIso (.of A)

variable (A) in
/-- Mathlib's `algSpec R` sends an `R`-algebra `A` to `Spec A` over `Spec R`, with structure
morphism `Spec.algebraMap R A`. The underlying scheme morphism is the identity, since
`algSpec_obj_hom` computes the structure morphism of `algSpec` as `Spec.map` of the algebra map,
which is how `Spec.algebraMap` is defined. -/
noncomputable def algSpecObjIsoOverMk : (algSpec R).obj (op A) ≅ Over.mk (Spec.algebraMap R A) :=
  Over.isoMk (Iso.refl _) (by
    simp only [Iso.refl_hom, algSpec_obj_hom, Over.mk_hom, Spec.algebraMap]
    exact Category.id_comp _)

/-- The underlying scheme morphism of `algSpecObjIsoOverMk A` is the identity of `Spec A`. -/
@[simp]
theorem algSpecObjIsoOverMk_hom_left : (algSpecObjIsoOverMk A).hom.left = 𝟙 _ :=
  (rfl)

/-- The underlying scheme morphism of the inverse of `algSpecObjIsoOverMk A` is the identity of
`Spec A`. -/
@[simp]
theorem algSpecObjIsoOverMk_inv_left : (algSpecObjIsoOverMk A).inv.left = 𝟙 _ :=
  (rfl)

variable (A B) in
/-- Morphisms `algSpec B ⟶ algSpec A` of schemes over `Spec R` are the `R`-algebra homomorphisms
`A →ₐ[R] B`, since Mathlib's `algSpec` is fully faithful. -/
noncomputable def algSpecHomEquivAlgHom :
    ((algSpec R).obj (op B) ⟶ (algSpec R).obj (op A)) ≃ (A →ₐ[R] B) :=
  (algSpec.fullyFaithful.homEquiv (X := op B) (Y := op A)).symm.trans <|
    Quiver.Hom.opEquiv.symm.trans (ConcreteCategory.homEquiv (C := CommAlgCat R))

/-- The inverse of `algSpecHomEquivAlgHom` applies `algSpec` to an algebra homomorphism. -/
@[simp]
theorem algSpecHomEquivAlgHom_symm_apply (φ : A →ₐ[R] B) :
    (algSpecHomEquivAlgHom A B).symm φ = (algSpec R).map (CommAlgCat.ofHom φ).op :=
  (rfl)

/-- The structure morphism of `Spec A` is locally of finite type if `A` is a finitely generated
algebra. -/
-- `R` is unbundled in this instance and the next one: the search cannot find a bundled `R` from
-- the type of `A`.
instance locallyOfFiniteType_algSpec_obj_hom (R : Type u) [CommRing R] (A : CommAlgCat.{u} R)
    [Algebra.FiniteType R A] :
    LocallyOfFiniteType ((algSpec (CommRingCat.of R)).obj (op A)).hom := by
  rw [algSpec_obj_hom]
  -- The structure morphism is by definition `Spec.algebraMap R A`, which has this instance.
  exact inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap R A))

/-- `Spec A` is quasi-compact. The functor `algSpec` hides the spectrum from instance search. -/
instance compactSpace_algSpec_obj_left (R : Type u) [CommRing R] (A : CommAlgCat.{u} R) :
    CompactSpace ((algSpec (CommRingCat.of R)).obj (op A)).left :=
  inferInstanceAs (CompactSpace (Spec (CommRingCat.of A)))

/-- Applying `algSpec` to the algebra homomorphism of a morphism over `Spec R` recovers the
morphism. -/
@[simp]
theorem algSpec_map_algSpecHomEquivAlgHom (g : (algSpec R).obj (op B) ⟶ (algSpec R).obj (op A)) :
    (algSpec R).map (CommAlgCat.ofHom (algSpecHomEquivAlgHom A B g)).op = g := by
  rw [← algSpecHomEquivAlgHom_symm_apply, Equiv.symm_apply_apply]

/-- The algebra homomorphism of an affine morphism is its pullback on global functions,
transported along the canonical global-section isomorphisms. -/
theorem algSpecHomEquivAlgHom_eq_appTop
    (p : (algSpec R).obj (op B) ⟶ (algSpec R).obj (op A)) (a : A) :
    algSpecHomEquivAlgHom A B p a =
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom
        (p.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) := by
  obtain ⟨φ, rfl⟩ := (algSpecHomEquivAlgHom A B).symm.surjective p
  have hφ : ((algSpec R).map (CommAlgCat.ofHom φ).op).left =
      Spec.map (CommRingCat.ofHom φ.toRingHom) := algSpec_map_left_ofAlgHom R φ
  rw [Equiv.apply_symm_apply, algSpecHomEquivAlgHom_symm_apply, hφ]
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)) a
  have h' := congrArg (Scheme.ΓSpecIso (CommRingCat.of B)).hom h
  simp only [CategoryTheory.comp_apply, CommRingCat.hom_ofHom, Iso.inv_hom_id_apply] at h'
  exact h'

/-- Composing with `algSpec` of an algebra homomorphism `h` precomposes the algebra homomorphism
with `h`. -/
@[simp]
theorem algSpecHomEquivAlgHom_comp {A' : CommAlgCat.{u} R} (h : A' ⟶ A)
    (g : (algSpec R).obj (op B) ⟶ (algSpec R).obj (op A)) :
    algSpecHomEquivAlgHom A' B (g ≫ (algSpec R).map h.op) =
      (algSpecHomEquivAlgHom A B g).comp h.hom := by
  rw [← Equiv.eq_symm_apply, algSpecHomEquivAlgHom_symm_apply, CommAlgCat.ofHom_comp,
    CommAlgCat.ofHom_hom, op_comp, Functor.map_comp, algSpec_map_algSpecHomEquivAlgHom]

/-- Changing the source test algebra postcomposes the corresponding algebra homomorphism. -/
@[simp]
theorem algSpecHomEquivAlgHom_map_comp {B' : CommAlgCat.{u} R} (h : B ⟶ B')
    (g : (algSpec R).obj (op B) ⟶ (algSpec R).obj (op A)) :
    algSpecHomEquivAlgHom A B' ((algSpec R).map h.op ≫ g) =
      h.hom.comp (algSpecHomEquivAlgHom A B g) := by
  rw [← Equiv.eq_symm_apply, algSpecHomEquivAlgHom_symm_apply, CommAlgCat.ofHom_comp,
    op_comp, Functor.map_comp, algSpec_map_algSpecHomEquivAlgHom, CommAlgCat.ofHom_hom]

end algSpec

section algSpecMap

variable (R k : Type u) [CommRing R] [CommRing k] [Algebra R k]

/-- The structure maps of `Spec A` over `Spec R` in `algSpecCompOverMapIso` agree: they are
`Spec` of `R → k → A` and of `R → A` for `A` as an `R`-algebra. -/
-- Each step is typed at `Spec A ⟶ Spec R`: the kernel times out if it has to compare the
-- underlying schemes of the two objects over `Spec R` directly, so this is a separate lemma with
-- that type rather than a proof inside `Over.isoMk`.
private theorem algSpecCompOverMapIso_hom_w (A : (CommAlgCat.{u} k)ᵒᵖ) :
    (Iso.refl (Spec (CommRingCat.of A.unop))).hom ≫
        (((_root_.CommAlgCat.restrictScalars (algebraMap R k)).op ⋙
          algSpec (CommRingCat.of R)).obj A).hom =
      ((algSpec (CommRingCat.of k) ⋙
        Over.map (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj A).hom := by
  have hk : @Eq (Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of R))
      ((algSpec (CommRingCat.of k) ⋙
        Over.map (Spec.map (CommRingCat.ofHom (algebraMap R k)))).obj A).hom
      (Spec.map (CommRingCat.ofHom (algebraMap k A.unop)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R k))) := by
    simp only [Functor.comp_obj, Over.map_obj_hom, algSpec_obj_hom]
    -- The sides now differ only in the bundling of `k` as `CommRingCat.of k`.
    rfl
  have hR : @Eq (Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of R))
      (((_root_.CommAlgCat.restrictScalars (algebraMap R k)).op ⋙
        algSpec (CommRingCat.of R)).obj A).hom
      (Spec.map (CommRingCat.ofHom (algebraMap R
        (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop)))) := by
    simp only [Functor.comp_obj, Functor.op_obj, algSpec_obj_hom]
  have h : @Eq (Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap k A.unop)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R k)))
      (Spec.map (CommRingCat.ofHom (algebraMap R
        (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop)))) := by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    exact (CommRingCat.ofHom_comp _ _).symm.trans (congrArg CommRingCat.ofHom
      (RingHom.ext fun r ↦ (_root_.CommAlgCat.algebraMap_restrictScalarsObj _ _ r).symm))
  exact (Category.id_comp _).trans (hR.trans (h.symm.trans hk.symm))

/-- `Spec A` of a `k`-algebra `A`, viewed over `Spec R` through `Spec k ⟶ Spec R`, is `Spec A` of
`A` regarded as an `R`-algebra, naturally in `A`. -/
noncomputable def algSpecCompOverMapIso :
    algSpec (CommRingCat.of k) ⋙ Over.map (Spec.map (CommRingCat.ofHom (algebraMap R k))) ≅
      (_root_.CommAlgCat.restrictScalars (algebraMap R k)).op ⋙ algSpec (CommRingCat.of R) :=
  NatIso.ofComponents
    (fun A ↦ Over.isoMk (Iso.refl (Spec (CommRingCat.of A.unop)))
      (algSpecCompOverMapIso_hom_w R k A))
    (fun {A B} φ ↦ by
      -- `φ` and its restriction of scalars have the same underlying ring map.
      have h : @Eq (Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of B.unop))
          (Spec.map (CommRingCat.ofHom φ.unop.hom.toRingHom))
          (Spec.map (CommRingCat.ofHom
            (_root_.CommAlgCat.restrictScalarsMap (algebraMap R k) φ.unop).hom.toRingHom)) := by
        rw [_root_.CommAlgCat.restrictScalarsMap_hom]
        -- Restricting scalars does not change the ring map (`AlgHom.coe_restrictScalars`).
        rfl
      ext1
      -- The underlying morphisms of both sides are computed by `algSpec_map_left_ofAlgHom`. This
      -- `exact` unfolds `algSpec` instead, since matching that lemma with the restriction of
      -- scalars of `φ` exceeds the heartbeat limit.
      exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm))

/-- The underlying scheme morphism of a component of `algSpecCompOverMapIso` is the identity. -/
@[simp]
theorem algSpecCompOverMapIso_hom_app_left (A : (CommAlgCat.{u} k)ᵒᵖ) :
    @Eq (Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of A.unop))
      ((algSpecCompOverMapIso R k).hom.app A).left (𝟙 (Spec (CommRingCat.of A.unop))) :=
  (rfl)

/-- The underlying scheme morphism of a component of the inverse of `algSpecCompOverMapIso` is the
identity. -/
@[simp]
theorem algSpecCompOverMapIso_inv_app_left (A : (CommAlgCat.{u} k)ᵒᵖ) :
    @Eq (Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of A.unop))
      ((algSpecCompOverMapIso R k).inv.app A).left (𝟙 (Spec (CommRingCat.of A.unop))) :=
  (rfl)

end algSpecMap

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.Over

/-- The source of a slice object constructed from a spectrum is affine. -/
instance isAffine_overMk_spec {B : CommRingCat.{u}} {S : Scheme.{u}} (f : Spec B ⟶ S) :
    IsAffine (Over.mk f).left :=
  isAffine_Spec B

variable {R L : Type u} [CommRing R] [CommRing L] [IsLocalRing L] [Algebra R L]
  (X : Over (Spec (.of R)))

/-- Let `x` be a point of a scheme `X` locally of finite type over `R` with values in a local
`R`-algebra `L`, for instance in a field. Then `x` factors through an affine open chart
`f : Spec A ⟶ X` over `Spec R`, for a finitely generated `R`-algebra `A`, by an `R`-algebra
homomorphism `A →ₐ[R] L`. -/
theorem exists_finiteType_spec_map_comp_eq [LocallyOfFiniteType X.hom]
    (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R L))) ⟶ X) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A), Algebra.FiniteType R A ∧
      ∃ (φ : A →ₐ[R] L) (f : Spec (.of A) ⟶ X.left), IsOpenImmersion f ∧
        f ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R A)) ∧
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f = x.left := by
  obtain ⟨A, g, _, y, φ, hφ, hgy, hA⟩ :=
    X.hom.exists_isOpenImmersion_finiteType (x.left (IsLocalRing.closedPoint L))
  let : Algebra R A := φ.hom.toAlgebra
  let : X.left.Over (Spec (.of R)) := ⟨X.hom⟩
  have : g.IsOver (Spec (.of R)) := ⟨hφ.symm⟩
  have : x.left.IsOver (Spec (.of R)) := ⟨Over.w x⟩
  obtain ⟨ψ, hψ, -⟩ :=
    TauCeti.AlgebraicGeometry.existsUnique_spec_map_comp_eq_of_range_subset (R := R)
      (A := A) (B := L) g x.left
      (Scheme.range_subset_range_of_closedPoint_mem x.left g ⟨y, hgy⟩)
  exact ⟨A, inferInstance, inferInstance, hA, ψ, g, inferInstance, hφ.symm, hψ⟩

/-- **A point with values in a local ring has finitely many coordinates.** For a point `x` of a
scheme locally of finite type over `R` with values in a local `R`-algebra `L`, for instance in a
field, there is a finite set of elements of `L` such that the image of `x` under a homomorphism of
`R`-algebras `f : L → M` depends only on the values of `f` on that set. -/
theorem exists_finset_specOverMap_comp_eq [LocallyOfFiniteType X.hom]
    (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R L))) ⟶ X) :
    ∃ s : Finset L, ∀ {M : Type u} [CommRing M] [Algebra R M] (f g : L →ₐ[R] M),
      (∀ a ∈ s, f a = g a) → TauCeti.AlgebraicGeometry.specOverMap f ≫ x =
        TauCeti.AlgebraicGeometry.specOverMap g ≫ x := by
  classical
  -- The point factors through `Spec A` for a finitely generated `R`-algebra `A`, and a
  -- homomorphism out of `L` is determined on `A` by the images of finitely many generators.
  obtain ⟨A, _, _, hA, φ, i, -, -, hfactor⟩ := exists_finiteType_spec_map_comp_eq X x
  obtain ⟨generators, hgen⟩ := hA.out
  refine ⟨generators.image φ, fun f g hfg ↦ Over.OverMorphism.ext ?_⟩
  have h : f.comp φ = g.comp φ :=
    AlgHom.ext_of_adjoin_eq_top hgen fun a ha ↦ hfg (φ a) (Finset.mem_image_of_mem φ ha)
  have h' : f.toRingHom.comp φ.toRingHom = g.toRingHom.comp φ.toRingHom :=
    congrArg AlgHom.toRingHom h
  simp only [Over.comp_left, TauCeti.AlgebraicGeometry.specOverMap_left, ← hfactor,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h']

end CategoryTheory.Over
