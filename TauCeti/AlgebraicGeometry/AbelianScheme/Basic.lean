/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Pullback

/-!
# Abelian schemes

An **abelian scheme** over a scheme `S` is a group object `A` in `Over S` whose structure
morphism is proper and smooth with geometrically connected fibres. No commutativity, relative
dimension or ample line bundle is part of the data: commutativity is a theorem, the relative
dimension is a locally constant function on `S`, and a polarization is extra structure. The base
`S` is arbitrary, nonreduced bases included.

The structure `AbelianScheme S` bundles the underlying object `toOver : Over S` with its group
law and the three properties of its structure morphism. The underlying scheme is `toScheme` and
the zero section is `zeroSection`, a section of the structure morphism.

The file also provides:

* `AbelianScheme.baseChange`: for `f : T ⟶ S`, the pullback of `A` along `f`, with the group law
  transported by the monoidal pullback functor. Its group object is
  `(Over.pullback f).mapGrp.obj (Grp.mk A.toOver)` (`grpMk_baseChange_toOver`), so the point-group
  identification `TauCeti.GroupScheme.baseChangePointMulEquiv` applies to it directly.
* `AbelianScheme.identity`: the base `S ⟶ S` with its trivial group law, the abelian scheme of
  relative dimension zero.
* the category of abelian schemes over `S`, whose morphisms are morphisms of `Over S` preserving
  the group law (`IsMonHom`), and the base-change functor `AbelianScheme.baseChangeFunctor`.
* `AbelianScheme.baseChangeι`: the base change `H_T ⟶ A_T` of a morphism `H ⟶ A` over `S`, for
  instance of the inclusion of a subgroup scheme.
* `AbelianScheme.baseChangeCompIsoOfEq`: base change along `g` followed by base change along `f` is
  base change along `f ≫ g`, and `AbelianScheme.baseChangeIsoOfComp` carries an isomorphism of
  base changes along a further base change.
* `AbelianScheme.baseChangeπ` and `AbelianScheme.baseChangeMap`: the projections `A ×_S S' ⟶ A` and
  `A ×_S S'' ⟶ A ×_S S'` of base changes. A homomorphism into a base change of `A` is determined by
  its composite with the projection to `A` (`AbelianScheme.hom_ext_baseChangeπ`).
* `AbelianScheme.baseChangeHomOfComp`: the pullback along `r : S'' ⟶ S'` of a homomorphism between
  base changes to `S'`, written as a homomorphism between base changes along the composites. It is
  functorial in `r` and in the homomorphism.

A smooth morphism with geometrically connected fibres is geometrically integral
(`TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral`). That instance lives in
`TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral`, which this file does not
import; once it is imported, as in `TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety`, the
structure morphism of an abelian scheme is geometrically integral by instance search. Together
with properness this is what identifies abelian schemes over a field with Tau Ceti's
`AbelianVariety`, in that file.

## References

* S. Kass, *Notes on abelian schemes*, §1.
* G. Faltings and C.-L. Chai, *Degeneration of abelian varieties*, Chapter I, §1.
* M. Olsson, *Compactifications of moduli of abelian varieties: an introduction*, §2.1.4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti

namespace AlgebraicGeometry

universe u

/-- An **abelian scheme** over a scheme `S`: a group object in `Over S` whose structure morphism
is proper and smooth with geometrically connected fibres.

The group-object structure lives on `toOver : Over S`; the underlying scheme is
`toScheme = toOver.left`. No commutativity, dimension or ample line bundle is part of the data. -/
structure AbelianScheme (S : Scheme.{u}) where
  /-- The underlying group scheme over `S`. -/
  toOver : Over S
  /-- The group law. -/
  grpObj : GrpObj toOver
  /-- The structure morphism is proper. -/
  isProper : IsProper toOver.hom
  /-- The structure morphism is smooth. -/
  smooth : Smooth toOver.hom
  /-- The structure morphism has geometrically connected fibres. -/
  geometricallyConnected : GeometricallyConnected toOver.hom

namespace AbelianScheme

variable {S T : Scheme.{u}}

attribute [instance] AbelianScheme.grpObj AbelianScheme.isProper AbelianScheme.smooth
  AbelianScheme.geometricallyConnected

/-- The underlying scheme of an abelian scheme. -/
noncomputable abbrev toScheme (A : AbelianScheme S) : Scheme.{u} :=
  A.toOver.left

/-- Two abelian schemes over `S` are equal when their underlying group objects are equal. -/
lemma ext {A B : AbelianScheme S} (h : Grp.mk A.toOver = Grp.mk B.toOver) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-! ### The zero section -/

/-- The zero section `S ⟶ A` of an abelian scheme, that is, the unit of its group law. -/
noncomputable abbrev zeroSection (A : AbelianScheme S) : S ⟶ A.toScheme :=
  η[A.toOver].left

/-- The zero section is a section of the structure morphism. Not a simp lemma: `Over.w` and
`Over.tensorUnit_hom` already prove it. -/
@[reassoc]
lemma zeroSection_comp_toOver_hom (A : AbelianScheme S) :
    A.zeroSection ≫ A.toOver.hom = 𝟙 S := by
  simpa only [Over.tensorUnit_hom] using η[A.toOver].w

/-! ### Base change -/

/-- The base change of an abelian scheme along a morphism `f : T ⟶ S`, obtained by pulling back
the group scheme along `f`.

Properness, smoothness and geometric connectedness are stable under base change, and the monoidal
pullback functor carries the group-object structure (`Functor.grpObjObj`). -/
@[expose] noncomputable def baseChange (A : AbelianScheme S) (f : T ⟶ S) : AbelianScheme T where
  toOver := (Over.pullback f).obj A.toOver
  grpObj := Functor.grpObjObj
  isProper := inferInstanceAs (IsProper (pullback.snd A.toOver.hom f))
  smooth := inferInstanceAs (Smooth (pullback.snd A.toOver.hom f))
  geometricallyConnected := inferInstanceAs (GeometricallyConnected (pullback.snd A.toOver.hom f))

@[simp]
lemma baseChange_toOver (A : AbelianScheme S) (f : T ⟶ S) :
    (A.baseChange f).toOver = (Over.pullback f).obj A.toOver :=
  (rfl)

/-- The underlying scheme of a base change is the fibre product of `A` with `T` over `S`. -/
lemma baseChange_toScheme (A : AbelianScheme S) (f : T ⟶ S) :
    (A.baseChange f).toScheme = pullback A.toOver.hom f :=
  (rfl)

/-- The group object underlying a base change is the image of the group object of `A` under the
pullback functor on group objects. In particular the points of the base change are identified
with points of `A` by `TauCeti.GroupScheme.baseChangePointMulEquiv`. -/
lemma grpMk_baseChange_toOver (A : AbelianScheme S) (f : T ⟶ S) :
    Grp.mk (A.baseChange f).toOver = (Over.pullback f).mapGrp.obj (Grp.mk A.toOver) :=
  (rfl)

/-- The zero section of a base change is the pullback of the zero section of `A`: the point of
`pullback A.toOver.hom f` given by `f ≫ A.zeroSection` and `𝟙 T`. -/
lemma zeroSection_baseChange (A : AbelianScheme S) (f : T ⟶ S) :
    (A.baseChange f).zeroSection = pullback.lift (f ≫ A.zeroSection) (𝟙 T) (by
      rw [Category.assoc, zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]) := by
  refine pullback.hom_ext ?_ ((A.baseChange f).zeroSection_comp_toOver_hom.trans
    (pullback.lift_snd _ _ _).symm)
  -- The unit of the transported group law is `ε (Over.pullback f) ≫ (Over.pullback f).map η`.
  have hη : η[(A.baseChange f).toOver] =
      Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map η[A.toOver] :=
    Functor.obj.η_def _
  rw [zeroSection, hη, Over.comp_left, Over.ε_pullback_left, Category.assoc, IsIso.inv_comp_eq,
    pullback.lift_fst]
  simp only [Over.pullback_map_left, pullback.lift_fst, Over.tensorUnit_hom]
  rw [← pullback.condition_assoc, Category.id_comp]

/-! ### The identity abelian scheme -/

/-- The **identity abelian scheme** over `S`: the base `S ⟶ S` with its trivial group law. It is
the abelian scheme of relative dimension zero. -/
@[expose] noncomputable def identity (S : Scheme.{u}) : AbelianScheme S where
  toOver := 𝟙_ (Over S)
  grpObj := inferInstance
  isProper := inferInstance
  smooth := inferInstance
  geometricallyConnected := inferInstance

@[simp]
lemma identity_toOver (S : Scheme.{u}) : (identity S).toOver = 𝟙_ (Over S) :=
  (rfl)

/-- The group object underlying the identity abelian scheme is the trivial group object. -/
lemma grpMk_identity_toOver (S : Scheme.{u}) :
    Grp.mk (identity S).toOver = Grp.trivial (Over S) :=
  (rfl)

/-- The zero section of the identity abelian scheme is the identity of `S`. -/
@[simp]
lemma zeroSection_identity (S : Scheme.{u}) : (identity S).zeroSection = 𝟙 S :=
  (rfl)

/-! ### Homomorphisms -/

noncomputable section

/-- Abelian schemes over `S` form a category whose morphisms are the morphisms of the underlying
group schemes over `S`, that is, morphisms of `Over S` preserving the group law. -/
instance : Category (AbelianScheme S) :=
  inferInstanceAs (Category (InducedCategory _ (fun A : AbelianScheme S ↦ Grp.mk A.toOver)))

/-- Construct a homomorphism of abelian schemes from a morphism over `S` and proofs that it
preserves the unit and multiplication. -/
def homMk {A B : AbelianScheme S} (f : A.toOver ⟶ B.toOver)
    (one_f : η[A.toOver] ≫ f = η[B.toOver] := by cat_disch)
    (mul_f : μ[A.toOver] ≫ f = (f ⊗ₘ f) ≫ μ[B.toOver] := by cat_disch) : A ⟶ B :=
  InducedCategory.homMk (Grp.homMk'' f one_f mul_f)

/-- The forgetful functor from abelian schemes to their underlying group schemes over `S`. -/
@[expose] def toGrpFunctor : AbelianScheme S ⥤ Grp (Over S) :=
  inducedFunctor (fun A : AbelianScheme S ↦ Grp.mk A.toOver)

/-- The underlying group scheme is the group object on `A.toOver`. -/
@[simp]
lemma toGrpFunctor_obj (A : AbelianScheme S) : toGrpFunctor.obj A = Grp.mk A.toOver :=
  (rfl)

/-- The forgetful functor from abelian schemes over `S` to schemes over `S`. -/
@[expose] def toOverFunctor : AbelianScheme S ⥤ Over S :=
  toGrpFunctor ⋙ Grp.forget (Over S)

@[simp]
lemma toOverFunctor_obj (A : AbelianScheme S) : toOverFunctor.obj A = A.toOver :=
  (rfl)

/-- The underlying morphism over `S` of a homomorphism of abelian schemes. -/
abbrev toOverHom {A B : AbelianScheme S} (f : A ⟶ B) : A.toOver ⟶ B.toOver :=
  toOverFunctor.map f

/-- Forgetting the group structure from `toGrpFunctor.map f` recovers `toOverHom f`. -/
@[simp]
lemma toGrpFunctor_map_hom_hom {A B : AbelianScheme S} (f : A ⟶ B) :
    (toGrpFunctor.map f).hom.hom = toOverHom f :=
  (rfl)

/-- `toOverHom` sends the identity homomorphism to the identity over `S`. Not a simp lemma:
`toOverHom` is reducible, so `Functor.map_id` and `toOverFunctor_obj` already prove it. -/
lemma toOverHom_id (A : AbelianScheme S) : toOverHom (𝟙 A) = 𝟙 A.toOver :=
  toOverFunctor.map_id A

/-- `toOverHom` sends composition to composition over `S`. Not a simp lemma: `toOverHom` is
reducible, so `Functor.map_comp` already proves it. -/
@[reassoc]
lemma toOverHom_comp {A B C : AbelianScheme S} (f : A ⟶ B) (g : B ⟶ C) :
    toOverHom (f ≫ g) = toOverHom f ≫ toOverHom g :=
  toOverFunctor.map_comp f g

/-- A morphism over `S` between abelian schemes, in particular a homomorphism, is locally of
finite presentation. -/
instance locallyOfFinitePresentation_left {A B : AbelianScheme S} (f : A.toOver ⟶ B.toOver) :
    LocallyOfFinitePresentation f.left := by
  have : LocallyOfFinitePresentation (f.left ≫ B.toOver.hom) := by
    rw [Over.w f]
    infer_instance
  exact locallyOfFinitePresentation_of_comp f.left B.toOver.hom

/-- A morphism over `S` between abelian schemes, in particular a homomorphism, is proper. -/
instance isProper_left {A B : AbelianScheme S} (f : A.toOver ⟶ B.toOver) : IsProper f.left := by
  exact f.isProper_left

/-! The underlying scheme morphism of `toGrpFunctor.map f` is `(toOverHom f).left`
(`toGrpFunctor_map_hom_hom`); the following instances transfer its properties, so that the
group-scheme API applies to `toGrpFunctor.map f`. -/

/-- The underlying morphism of the group-scheme homomorphism `toGrpFunctor.map f` is locally of
finite presentation. -/
instance locallyOfFinitePresentation_toGrpFunctor_map_hom_hom_left {A B : AbelianScheme S}
    (f : A ⟶ B) : LocallyOfFinitePresentation (toGrpFunctor.map f).hom.hom.left :=
  inferInstanceAs (LocallyOfFinitePresentation (toOverHom f).left)

/-- The underlying morphism of the group-scheme homomorphism `toGrpFunctor.map f` is proper. -/
instance isProper_toGrpFunctor_map_hom_hom_left {A B : AbelianScheme S} (f : A ⟶ B) :
    IsProper (toGrpFunctor.map f).hom.hom.left :=
  inferInstanceAs (IsProper (toOverHom f).left)

/-- Flatness of `(toOverHom f).left` transfers to the group-scheme homomorphism
`toGrpFunctor.map f`. -/
instance flat_toGrpFunctor_map_hom_hom_left {A B : AbelianScheme S} (f : A ⟶ B)
    [Flat (toOverHom f).left] : Flat (toGrpFunctor.map f).hom.hom.left :=
  inferInstanceAs (Flat (toOverHom f).left)

/-- Surjectivity of `(toOverHom f).left` transfers to the group-scheme homomorphism
`toGrpFunctor.map f`. -/
instance surjective_toGrpFunctor_map_hom_hom_left {A B : AbelianScheme S} (f : A ⟶ B)
    [Surjective (toOverHom f).left] : Surjective (toGrpFunctor.map f).hom.hom.left :=
  inferInstanceAs (Surjective (toOverHom f).left)

/-- The underlying group scheme of an abelian scheme is separated over the base, being proper. -/
instance isSeparated_toGrpFunctor_obj_X_hom (A : AbelianScheme S) :
    IsSeparated (toGrpFunctor.obj A).X.hom :=
  inferInstanceAs (IsSeparated A.toOver.hom)

/-- The underlying morphism of a homomorphism of abelian schemes preserves the group law. -/
instance {A B : AbelianScheme S} (f : A ⟶ B) : IsMonHom (toOverHom f) :=
  toGrpFunctor_map_hom_hom f ▸ (toGrpFunctor.map f).hom.isMonHom_hom

/-- A homomorphism of abelian schemes preserves the zero section. -/
@[reassoc]
lemma one_hom {A B : AbelianScheme S} (f : A ⟶ B) :
    η[A.toOver] ≫ toOverHom f = η[B.toOver] :=
  IsMonHom.one_hom _

/-- A homomorphism of abelian schemes preserves multiplication. -/
@[reassoc]
lemma mul_hom {A B : AbelianScheme S} (f : A ⟶ B) :
    μ[A.toOver] ≫ toOverHom f = (toOverHom f ⊗ₘ toOverHom f) ≫ μ[B.toOver] :=
  IsMonHom.mul_hom _

/-- A homomorphism of abelian schemes preserves inverses. -/
@[reassoc]
lemma inv_hom {A B : AbelianScheme S} (f : A ⟶ B) :
    ι[A.toOver] ≫ toOverHom f = toOverHom f ≫ ι[B.toOver] :=
  GrpObj.inv_hom _

/-- A homomorphism of abelian schemes carries the zero section of its source to the zero section
of its target. -/
@[reassoc]
lemma zeroSection_comp {A B : AbelianScheme S} (f : A ⟶ B) :
    A.zeroSection ≫ (toOverHom f).left = B.zeroSection := by
  rw [← Over.comp_left, one_hom]

/-- The underlying morphism over `S` of a homomorphism built by `homMk` is the supplied
morphism. -/
@[simp]
lemma toOverHom_homMk {A B : AbelianScheme S} (f : A.toOver ⟶ B.toOver)
    (one_f : η[A.toOver] ≫ f = η[B.toOver] := by cat_disch)
    (mul_f : μ[A.toOver] ≫ f = (f ⊗ₘ f) ≫ μ[B.toOver] := by cat_disch) :
    toOverHom (homMk f one_f mul_f) = f :=
  (rfl)

/-- Forgetting a homomorphism of abelian schemes to its underlying morphism over `S` is
faithful. -/
instance : (toOverFunctor (S := S)).Faithful := by
  have : (toGrpFunctor (S := S)).Faithful := InducedCategory.faithful _
  unfold toOverFunctor
  infer_instance

/-- Two homomorphisms of abelian schemes are equal when their underlying scheme morphisms are
equal. -/
@[ext]
lemma hom_ext {A B : AbelianScheme S} {f g : A ⟶ B}
    (h : (toOverHom f).left = (toOverHom g).left) : f = g :=
  toOverFunctor.map_injective (Over.OverMorphism.ext h)

/-- Two homomorphisms of abelian schemes with the same underlying morphism over `S` are equal. -/
lemma toOverHom_injective {A B : AbelianScheme S} {f g : A ⟶ B}
    (h : toOverHom f = toOverHom g) : f = g :=
  toOverFunctor.map_injective h

/-- A homomorphism of abelian schemes is a morphism over `S` that preserves the group law. -/
def homEquivIsMonHom (A B : AbelianScheme S) :
    (A ⟶ B) ≃ {f : A.toOver ⟶ B.toOver // IsMonHom f} where
  toFun f := ⟨toOverHom f, inferInstance⟩
  invFun f :=
    have := f.property
    homMk f.val (IsMonHom.one_hom f.val) (IsMonHom.mul_hom f.val)
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

@[simp]
lemma homEquivIsMonHom_apply_coe {A B : AbelianScheme S} (f : A ⟶ B) :
    (homEquivIsMonHom A B f : A.toOver ⟶ B.toOver) = toOverHom f :=
  (rfl)

/-- The homomorphism attached to a morphism over `S` preserving the group law has that morphism
as its morphism over `S`. -/
@[simp]
lemma toOverHom_homEquivIsMonHom_symm_apply {A B : AbelianScheme S}
    (g : {f : A.toOver ⟶ B.toOver // IsMonHom f}) :
    toOverHom ((homEquivIsMonHom A B).symm g) = g.val :=
  (rfl)

/-- Construct an isomorphism of abelian schemes from an isomorphism of the underlying schemes over
`S` that preserves the group law. -/
def isoMk {A B : AbelianScheme S} (e : A.toOver ≅ B.toOver) [IsMonHom e.hom] : A ≅ B :=
  InducedCategory.isoMk (Grp.mkIso' e)

@[simp]
lemma toOverHom_isoMk_hom {A B : AbelianScheme S} (e : A.toOver ≅ B.toOver) [IsMonHom e.hom] :
    toOverHom (isoMk e).hom = e.hom :=
  (rfl)

@[simp]
lemma toOverHom_isoMk_inv {A B : AbelianScheme S} (e : A.toOver ≅ B.toOver) [IsMonHom e.hom] :
    toOverHom (isoMk e).inv = e.inv :=
  (rfl)

/-- The base-change functor along `f : T ⟶ S`, sending an abelian scheme `A` to `A.baseChange f`
and a homomorphism to its pullback. -/
@[expose] def baseChangeFunctor (f : T ⟶ S) : AbelianScheme S ⥤ AbelianScheme T where
  obj A := A.baseChange f
  map g := InducedCategory.homMk ((Over.pullback f).mapGrp.map g.hom)
  map_id A := InducedCategory.hom_ext ((Over.pullback f).mapGrp.map_id (Grp.mk A.toOver))
  map_comp g h := InducedCategory.hom_ext ((Over.pullback f).mapGrp.map_comp g.hom h.hom)

@[simp]
lemma baseChangeFunctor_obj (f : T ⟶ S) (A : AbelianScheme S) :
    (baseChangeFunctor f).obj A = A.baseChange f :=
  (rfl)

/-- The base change of a homomorphism is its image under the pullback functor of `Over S`. -/
@[simp]
lemma toOverHom_baseChangeFunctor_map (f : T ⟶ S) {A B : AbelianScheme S} (g : A ⟶ B) :
    toOverHom ((baseChangeFunctor f).map g) = (Over.pullback f).map (toOverHom g) :=
  (rfl)

/-- The base change of a homomorphism, as a homomorphism of group schemes, is its image under the
pullback functor on group objects. -/
@[simp]
lemma toGrpFunctor_map_baseChangeFunctor_map (f : T ⟶ S) {A B : AbelianScheme S} (g : A ⟶ B) :
    toGrpFunctor.map ((baseChangeFunctor f).map g) =
      (Over.pullback f).mapGrp.map (toGrpFunctor.map g) :=
  (rfl)

section BaseChangeι

open scoped CategoryTheory.Obj

variable (A : AbelianScheme S) {H : Over S} (i : H ⟶ A.toOver) (f : T ⟶ S)

/-- The base change `H_T ⟶ A_T` of a morphism `i : H ⟶ A` along `f : T ⟶ S`. It is
`(Over.pullback f).map i` (`AbelianScheme.baseChangeι_def`), with the base change `A_T` as an
abelian scheme in its type. -/
noncomputable def baseChangeι : (Over.pullback f).obj H ⟶ (A.baseChange f).toOver :=
  (Over.pullback f).map i

theorem baseChangeι_def : baseChangeι A i f = (Over.pullback f).map i :=
  (rfl)

instance mono_baseChangeι [Mono i] : Mono (baseChangeι A i f) :=
  -- `baseChangeι A i f` is `(Over.pullback f).map i`, with the same group laws, by definition
  inferInstanceAs (Mono ((Over.pullback f).map i))

/-- The base change of a homomorphism of monoid schemes `H ⟶ A` is a homomorphism. -/
instance isMonHom_baseChangeι [MonObj H] [IsMonHom i] : IsMonHom (baseChangeι A i f) :=
  -- as in `mono_baseChangeι`
  inferInstanceAs (IsMonHom ((Over.pullback f).map i))

variable {A i} in
/-- If a homomorphism `g : A ⟶ C` kills `H`, its base change `A_T ⟶ C_T` kills `H_T`. -/
theorem baseChangeι_comp_map_eq_one {C : AbelianScheme S} (g : A ⟶ C)
    (hg : i ≫ toOverHom g = 1) :
    baseChangeι A i f ≫
      toOverHom (A := A.baseChange f) (B := C.baseChange f) ((baseChangeFunctor f).map g) = 1 := by
  -- `toOverHom ((baseChangeFunctor f).map g)` is by definition the pullback of `toOverHom g`
  have h : (Over.pullback f).map i ≫ (Over.pullback f).map (toOverHom g) = 1 := by
    rw [← Functor.map_comp, hg, Functor.map_one]
  exact h

end BaseChangeι

/-- Base change of an abelian scheme along `g : T ⟶ S` followed by base change along
`f : W ⟶ T` is base change along any `h : W ⟶ S` with `f ≫ g = h`. -/
noncomputable def baseChangeCompIsoOfEq {W : Scheme.{u}} (A : AbelianScheme S) (f : W ⟶ T)
    {g : T ⟶ S} {h : W ⟶ S} (w : f ≫ g = h) : (A.baseChange g).baseChange f ≅ A.baseChange h :=
  InducedCategory.isoMk ((Over.mapGrpPullbackCompOfEq f w).app (Grp.mk A.toOver))

/-- The morphism over `W` underlying `baseChangeCompIsoOfEq` is the comparison
`Over.pullbackCompIsoOfEq` of pullbacks. -/
@[simp]
lemma toOverHom_baseChangeCompIsoOfEq_hom {W : Scheme.{u}} (A : AbelianScheme S) (f : W ⟶ T)
    {g : T ⟶ S} {h : W ⟶ S} (w : f ≫ g = h) :
    toOverHom (A.baseChangeCompIsoOfEq f w).hom = (Over.pullbackCompIsoOfEq w).hom.app A.toOver :=
  Over.mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app f w (Grp.mk A.toOver)

/-- The morphism over `W` underlying the inverse of `baseChangeCompIsoOfEq` is the inverse of the
comparison `Over.pullbackCompIsoOfEq` of pullbacks. -/
@[simp]
lemma toOverHom_baseChangeCompIsoOfEq_inv {W : Scheme.{u}} (A : AbelianScheme S) (f : W ⟶ T)
    {g : T ⟶ S} {h : W ⟶ S} (w : f ≫ g = h) :
    toOverHom (A.baseChangeCompIsoOfEq f w).inv = (Over.pullbackCompIsoOfEq w).inv.app A.toOver :=
  Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app f w (Grp.mk A.toOver)

/-- An isomorphism between two base changes induces one between their base changes along a further
morphism `r : S'' ⟶ S'`, written as base changes along the composites. -/
noncomputable def baseChangeIsoOfComp {R S' S'' : Scheme.{u}} {A : AbelianScheme S}
    {C : AbelianScheme R} {q : S' ⟶ S} {g : S' ⟶ R} (e : A.baseChange q ≅ C.baseChange g)
    (r : S'' ⟶ S') {q' : S'' ⟶ S} {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g') :
    A.baseChange q' ≅ C.baseChange g' :=
  (A.baseChangeCompIsoOfEq r hq).symm ≪≫ (baseChangeFunctor r).mapIso e ≪≫
    C.baseChangeCompIsoOfEq r hg

/-- The morphism over `S''` underlying `baseChangeIsoOfComp` is the pullback of the morphism
underlying `e`, conjugated by the comparisons `Over.pullbackCompIsoOfEq` of pullbacks. -/
@[simp]
lemma toOverHom_baseChangeIsoOfComp_hom {R S' S'' : Scheme.{u}} {A : AbelianScheme S}
    {C : AbelianScheme R} {q : S' ⟶ S} {g : S' ⟶ R} (e : A.baseChange q ≅ C.baseChange g)
    (r : S'' ⟶ S') {q' : S'' ⟶ S} {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g') :
    toOverHom (baseChangeIsoOfComp e r hq hg).hom =
      (Over.pullbackCompIsoOfEq hq).inv.app A.toOver ≫ (Over.pullback r).map (toOverHom e.hom) ≫
        (Over.pullbackCompIsoOfEq hg).hom.app C.toOver := by
  -- Unfold `baseChangeIsoOfComp`, `Iso.trans_hom`, `Iso.symm_hom`, `Functor.mapIso_hom`,
  -- `toOverHom_comp` and `toOverHom_baseChangeFunctor_map`. Rewriting with these lemmas fails:
  -- the composite is typed with `(A.baseChange q).baseChange r`, but
  -- `(baseChangeFunctor r).mapIso e` with the definitionally equal
  -- `(baseChangeFunctor r).obj (A.baseChange q)`, so the pattern of `Iso.trans_hom` does not match.
  change toOverHom (A.baseChangeCompIsoOfEq r hq).inv ≫ (Over.pullback r).map (toOverHom e.hom) ≫
    toOverHom (C.baseChangeCompIsoOfEq r hg).hom = _
  rw [toOverHom_baseChangeCompIsoOfEq_inv, toOverHom_baseChangeCompIsoOfEq_hom]
  -- The two sides differ only in how the implicit objects are written (`A.baseChange q'` against
  -- `(Over.pullback q').obj A.toOver`), which agree definitionally.
  rfl

/-- The morphism over `S''` underlying the inverse of `baseChangeIsoOfComp` is the pullback of the
morphism underlying the inverse of `e`, conjugated by the comparisons `Over.pullbackCompIsoOfEq`
of pullbacks. -/
@[simp]
lemma toOverHom_baseChangeIsoOfComp_inv {R S' S'' : Scheme.{u}} {A : AbelianScheme S}
    {C : AbelianScheme R} {q : S' ⟶ S} {g : S' ⟶ R} (e : A.baseChange q ≅ C.baseChange g)
    (r : S'' ⟶ S') {q' : S'' ⟶ S} {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g') :
    toOverHom (baseChangeIsoOfComp e r hq hg).inv =
      (Over.pullbackCompIsoOfEq hg).inv.app C.toOver ≫ (Over.pullback r).map (toOverHom e.inv) ≫
        (Over.pullbackCompIsoOfEq hq).hom.app A.toOver := by
  -- The same unfolding as in `toOverHom_baseChangeIsoOfComp_hom`, for the inverses.
  change (toOverHom (C.baseChangeCompIsoOfEq r hg).inv ≫ (Over.pullback r).map (toOverHom e.inv)) ≫
    toOverHom (A.baseChangeCompIsoOfEq r hq).hom = _
  rw [toOverHom_baseChangeCompIsoOfEq_inv, toOverHom_baseChangeCompIsoOfEq_hom]
  -- Reassociate; `rw [Category.assoc]` fails for the same reason as above, the implicit objects
  -- being written differently on the two sides.
  exact Category.assoc _ _ _

/-! ### Projections of base changes, and pullback of homomorphisms between them -/

-- `(A.baseChange q).toOver` is by definition `(Over.pullback q).obj A.toOver`
-- (`baseChange_toOver`), whose total space and structure morphism are `pullback A.toOver.hom q` and
-- its second projection (`Over.pullback_obj_left`, `Over.pullback_obj_hom`). The proofs below apply
-- lemmas about fibre products with `exact`, up to these equalities: rewriting with them would
-- change the sources and targets of the morphisms in the goal.
variable {R S' S'' : Scheme.{u}}

/-- The projection `A ×_S S' ⟶ A` from the total space of the base change of `A` along `q`. -/
noncomputable def baseChangeπ (A : AbelianScheme S) (q : S' ⟶ S) :
    (A.baseChange q).toOver.left ⟶ A.toOver.left :=
  pullback.fst A.toOver.hom q

/-- The base-change projection is the first projection of the fibre product `A ×_S S'`. -/
theorem baseChangeπ_def (A : AbelianScheme S) (q : S' ⟶ S) :
    A.baseChangeπ q = pullback.fst A.toOver.hom q :=
  (rfl)

/-- The total space of the base change of `A` along `q : S' ⟶ S` is the fibre product `A ×_S S'`. -/
theorem isPullback_baseChangeπ (A : AbelianScheme S) (q : S' ⟶ S) :
    IsPullback (A.baseChangeπ q) (A.baseChange q).toOver.hom A.toOver.hom q := by
  rw [baseChangeπ_def]
  -- The structure morphism of `A.baseChange q` is by definition the second projection
  -- (`baseChange_toOver`, `Over.pullback_obj_hom`); `rw` fails since its source would change too.
  exact IsPullback.of_hasPullback A.toOver.hom q

/-- A homomorphism into the base change of `A` is determined by its composite with the projection
to `A`. -/
theorem hom_ext_baseChangeπ {D : AbelianScheme S'} {A : AbelianScheme S} {q : S' ⟶ S}
    {f₁ f₂ : D ⟶ A.baseChange q}
    (h : (toOverHom f₁).left ≫ A.baseChangeπ q = (toOverHom f₂).left ≫ A.baseChangeπ q) :
    f₁ = f₂ :=
  hom_ext <| (A.isPullback_baseChangeπ q).hom_ext h
    ((Over.w (toOverHom f₁)).trans (Over.w (toOverHom f₂)).symm)

/-- The base change of `f : A ⟶ B` lies over `f`. -/
@[reassoc]
theorem baseChangeFunctor_map_left_baseChangeπ {A B : AbelianScheme S} (f : A ⟶ B) (q : S' ⟶ S) :
    (toOverHom ((baseChangeFunctor q).map f)).left ≫ B.baseChangeπ q =
      A.baseChangeπ q ≫ (toOverHom f).left := by
  rw [toOverHom_baseChangeFunctor_map, baseChangeπ_def, baseChangeπ_def]
  exact (Over.isPullback_pullback_map_left q (toOverHom f)).w

/-- For `r : S'' ⟶ S'` over `S`, the projection `A ×_S S'' ⟶ A ×_S S'`. The structure morphism
`q' : S'' ⟶ S` is allowed to be any morphism equal to `r ≫ q`. -/
noncomputable def baseChangeMap (A : AbelianScheme S) {q : S' ⟶ S} (r : S'' ⟶ S') {q' : S'' ⟶ S}
    (hq : r ≫ q = q') : (A.baseChange q').toOver.left ⟶ (A.baseChange q).toOver.left :=
  pullback.mapSnd A.toOver.hom q q' r hq

/-- `AbelianScheme.baseChangeMap` is the map of fibre products that is the identity on `A` and `r`
on the second factor. -/
theorem baseChangeMap_def (A : AbelianScheme S) {q : S' ⟶ S} (r : S'' ⟶ S') {q' : S'' ⟶ S}
    (hq : r ≫ q = q') : A.baseChangeMap r hq = pullback.mapSnd A.toOver.hom q q' r hq :=
  (rfl)

/-- `AbelianScheme.baseChangeMap` is a morphism over `A`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_baseChangeπ (A : AbelianScheme S) {q : S' ⟶ S} (r : S'' ⟶ S')
    {q' : S'' ⟶ S} (hq : r ≫ q = q') :
    A.baseChangeMap r hq ≫ A.baseChangeπ q = A.baseChangeπ q' := by
  rw [baseChangeMap_def, baseChangeπ_def, baseChangeπ_def]
  exact pullback.mapSnd_fst _ _ _ _ _

/-- `AbelianScheme.baseChangeMap` lies over `r`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_hom (A : AbelianScheme S) {q : S' ⟶ S} (r : S'' ⟶ S')
    {q' : S'' ⟶ S} (hq : r ≫ q = q') :
    A.baseChangeMap r hq ≫ (A.baseChange q).toOver.hom = (A.baseChange q').toOver.hom ≫ r := by
  rw [baseChangeMap_def]
  exact pullback.mapSnd_snd _ _ _ _ _

/-- The identity of `S'` gives the identity of `A ×_S S'`. -/
@[simp]
theorem baseChangeMap_id (A : AbelianScheme S) (q : S' ⟶ S) :
    A.baseChangeMap (𝟙 S') (Category.id_comp q) = 𝟙 _ := by
  rw [baseChangeMap_def]
  exact pullback.mapSnd_id _ _

/-- The projections `A ×_S S'' ⟶ A ×_S S'` are compatible with composition. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_comp {W : Scheme.{u}} (A : AbelianScheme S) {q : S' ⟶ S} (r : S'' ⟶ S')
    {q' : S'' ⟶ S} (hq : r ≫ q = q') (t : W ⟶ S'') {q'' : W ⟶ S} (hq' : t ≫ q' = q'') :
    A.baseChangeMap t hq' ≫ A.baseChangeMap r hq =
      A.baseChangeMap (t ≫ r) (by rw [Category.assoc, hq, hq']) := by
  rw [baseChangeMap_def, baseChangeMap_def, baseChangeMap_def]
  exact pullback.mapSnd_comp _ _ _ _ _ _ _ _

/-- `AbelianScheme.baseChangeMap` is the base change of `r` to `A ×_S S'`: the total space
`A ×_S S''` is the fibre product of `A ×_S S'` and `S''` over `S'`. -/
theorem isPullback_baseChangeMap (A : AbelianScheme S) {q : S' ⟶ S} (r : S'' ⟶ S')
    {q' : S'' ⟶ S} (hq : r ≫ q = q') :
    IsPullback (A.baseChangeMap r hq) (A.baseChange q').toOver.hom (A.baseChange q).toOver.hom
      r := by
  rw [baseChangeMap_def]
  exact isPullback_mapSnd_snd r q hq A.toOver.hom

/-- **The pullback of a homomorphism between base changes.** For abelian schemes `A` over `S` and
`C` over `R`, morphisms `q : S' ⟶ S` and `g : S' ⟶ R`, and `r : S'' ⟶ S'`, a homomorphism
`f : A_{S'} ⟶ C_{S'}` is pulled back along `r` to a homomorphism between the base changes of `A` and
`C` along any morphisms `q'` and `g'` equal to `r ≫ q` and `r ≫ g`. For an isomorphism `f` this is
`AbelianScheme.baseChangeIsoOfComp`. -/
noncomputable def baseChangeHomOfComp {A : AbelianScheme S} {C : AbelianScheme R} {q : S' ⟶ S}
    {g : S' ⟶ R} (f : A.baseChange q ⟶ C.baseChange g) (r : S'' ⟶ S') {q' : S'' ⟶ S}
    {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g') : A.baseChange q' ⟶ C.baseChange g' :=
  (A.baseChangeCompIsoOfEq r hq).inv ≫ (baseChangeFunctor r).map f ≫
    (C.baseChangeCompIsoOfEq r hg).hom

/-- `AbelianScheme.baseChangeHomOfComp` is base change along `r`, conjugated by the comparisons of
the iterated with the direct base changes. -/
theorem baseChangeHomOfComp_def {A : AbelianScheme S} {C : AbelianScheme R} {q : S' ⟶ S}
    {g : S' ⟶ R} (f : A.baseChange q ⟶ C.baseChange g) (r : S'' ⟶ S') {q' : S'' ⟶ S}
    {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g') :
    baseChangeHomOfComp f r hq hg = (A.baseChangeCompIsoOfEq r hq).inv ≫
      (baseChangeFunctor r).map f ≫ (C.baseChangeCompIsoOfEq r hg).hom :=
  (rfl)

/-- `AbelianScheme.baseChangeIsoOfComp` pulls back the underlying homomorphism. -/
theorem baseChangeIsoOfComp_hom {A : AbelianScheme S} {C : AbelianScheme R} {q : S' ⟶ S}
    {g : S' ⟶ R} (e : A.baseChange q ≅ C.baseChange g) (r : S'' ⟶ S') {q' : S'' ⟶ S}
    {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g') :
    (baseChangeIsoOfComp e r hq hg).hom = baseChangeHomOfComp e.hom r hq hg :=
  (rfl)

/-- The comparison of the iterated with the direct base change is a morphism over `A`. -/
@[reassoc]
theorem baseChangeCompIsoOfEq_hom_left_baseChangeπ (A : AbelianScheme S) {q : S' ⟶ S}
    (r : S'' ⟶ S') {q' : S'' ⟶ S} (hq : r ≫ q = q') :
    (toOverHom (A.baseChangeCompIsoOfEq r hq).hom).left ≫ A.baseChangeπ q' =
      (A.baseChange q).baseChangeπ r ≫ A.baseChangeπ q := by
  rw [toOverHom_baseChangeCompIsoOfEq_hom, baseChangeπ_def, baseChangeπ_def, baseChangeπ_def]
  exact Over.pullbackCompIsoOfEq_hom_app_left_fst hq A.toOver

/-- The comparison of the direct with the iterated base change is the projection to `A ×_S S'` on
the first factor. -/
@[reassoc]
theorem baseChangeCompIsoOfEq_inv_left_baseChangeπ (A : AbelianScheme S) {q : S' ⟶ S}
    (r : S'' ⟶ S') {q' : S'' ⟶ S} (hq : r ≫ q = q') :
    (toOverHom (A.baseChangeCompIsoOfEq r hq).inv).left ≫ (A.baseChange q).baseChangeπ r =
      A.baseChangeMap r hq := by
  apply (A.isPullback_baseChangeπ q).hom_ext
  · rw [baseChangeMap_baseChangeπ, Category.assoc, toOverHom_baseChangeCompIsoOfEq_inv,
      baseChangeπ_def, baseChangeπ_def, baseChangeπ_def]
    exact Over.pullbackCompIsoOfEq_inv_app_left_fst_fst hq A.toOver
  · rw [baseChangeMap_hom, Category.assoc, ((A.baseChange q).isPullback_baseChangeπ r).w]
    exact Over.w_assoc (toOverHom (A.baseChangeCompIsoOfEq r hq).inv) r

/-- The composite of the pullback of `f` along `r` with the projection to `C`. By
`AbelianScheme.hom_ext_baseChangeπ` this determines the pullback. -/
@[reassoc (attr := simp)]
theorem baseChangeHomOfComp_left_baseChangeπ {A : AbelianScheme S} {C : AbelianScheme R}
    {q : S' ⟶ S} {g : S' ⟶ R} (f : A.baseChange q ⟶ C.baseChange g) (r : S'' ⟶ S')
    {q' : S'' ⟶ S} {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g') :
    (toOverHom (baseChangeHomOfComp f r hq hg)).left ≫ C.baseChangeπ g' =
      A.baseChangeMap r hq ≫ (toOverHom f).left ≫ C.baseChangeπ g := by
  -- `baseChangeFunctor`, `baseChangeCompIsoOfEq` and `baseChangeπ` are by definition the pullback
  -- of group objects, its comparison `Over.mapGrpPullbackCompOfEq` and the first projection.
  rw [baseChangeHomOfComp_def]
  exact (Over.mapGrpPullbackCompOfEq_hom_app_left_fst hg (Grp.mk C.toOver) (toOverHom f)
    (toOverHom (A.baseChangeCompIsoOfEq r hq).inv)).trans
      congr($(A.baseChangeCompIsoOfEq_inv_left_baseChangeπ r hq) ≫ _)

/-- **The pullback of `f` along `r` lies over `f`**, for the projections `A ×_S S'' ⟶ A ×_S S'` and
`C ×_R S'' ⟶ C ×_R S'`. -/
@[reassoc (attr := simp)]
theorem baseChangeHomOfComp_left_baseChangeMap {A : AbelianScheme S} {C : AbelianScheme R}
    {q : S' ⟶ S} {g : S' ⟶ R} (f : A.baseChange q ⟶ C.baseChange g) (r : S'' ⟶ S')
    {q' : S'' ⟶ S} {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g') :
    (toOverHom (baseChangeHomOfComp f r hq hg)).left ≫ C.baseChangeMap r hg =
      A.baseChangeMap r hq ≫ (toOverHom f).left := by
  apply (C.isPullback_baseChangeπ g).hom_ext
  · simp
  · simp only [Category.assoc, baseChangeMap_hom, Over.w (toOverHom f),
      Over.w_assoc (toOverHom (baseChangeHomOfComp f r hq hg)) r]

/-- Pulling back along the identity changes nothing. -/
@[simp]
theorem baseChangeHomOfComp_id_right {A : AbelianScheme S} {C : AbelianScheme R} {q : S' ⟶ S}
    {g : S' ⟶ R} (f : A.baseChange q ⟶ C.baseChange g) :
    baseChangeHomOfComp f (𝟙 S') (Category.id_comp q) (Category.id_comp g) = f := by
  apply hom_ext_baseChangeπ
  rw [baseChangeHomOfComp_left_baseChangeπ, baseChangeMap_id, Category.id_comp]

/-- Pullback along `r` is compatible with composition of homomorphisms. -/
theorem baseChangeHomOfComp_comp {Q : Scheme.{u}} {A : AbelianScheme S} {C : AbelianScheme R}
    {D : AbelianScheme Q} {q : S' ⟶ S} {g : S' ⟶ R} {k : S' ⟶ Q}
    (f : A.baseChange q ⟶ C.baseChange g) (f' : C.baseChange g ⟶ D.baseChange k)
    (r : S'' ⟶ S') {q' : S'' ⟶ S} {g' : S'' ⟶ R} {k' : S'' ⟶ Q} (hq : r ≫ q = q')
    (hg : r ≫ g = g') (hk : r ≫ k = k') :
    baseChangeHomOfComp (f ≫ f') r hq hk =
      baseChangeHomOfComp f r hq hg ≫ baseChangeHomOfComp f' r hg hk := by
  apply hom_ext_baseChangeπ
  simp only [baseChangeHomOfComp_left_baseChangeπ, toOverHom_comp, Over.comp_left, Category.assoc,
    baseChangeHomOfComp_left_baseChangeMap_assoc]

/-- Pulling back along `r` and then along `t` is pulling back along `t ≫ r`. -/
@[simp]
theorem baseChangeHomOfComp_baseChangeHomOfComp {W : Scheme.{u}} {A : AbelianScheme S}
    {C : AbelianScheme R} {q : S' ⟶ S} {g : S' ⟶ R} (f : A.baseChange q ⟶ C.baseChange g)
    (r : S'' ⟶ S') {q' : S'' ⟶ S} {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g')
    (t : W ⟶ S'') {q'' : W ⟶ S} {g'' : W ⟶ R} (hq' : t ≫ q' = q'') (hg' : t ≫ g' = g'') :
    baseChangeHomOfComp (baseChangeHomOfComp f r hq hg) t hq' hg' =
      baseChangeHomOfComp f (t ≫ r) (by rw [Category.assoc, hq, hq'])
        (by rw [Category.assoc, hg, hg']) := by
  apply hom_ext_baseChangeπ
  simp only [baseChangeHomOfComp_left_baseChangeπ, baseChangeMap_comp_assoc]

/-- Two homomorphisms have the same pullback along `r` if and only if they have the same base change
along `r`: the two differ by isomorphisms. -/
theorem baseChangeHomOfComp_eq_iff {A : AbelianScheme S} {C : AbelianScheme R} {q : S' ⟶ S}
    {g : S' ⟶ R} {f₁ f₂ : A.baseChange q ⟶ C.baseChange g} (r : S'' ⟶ S') {q' : S'' ⟶ S}
    {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g') :
    baseChangeHomOfComp f₁ r hq hg = baseChangeHomOfComp f₂ r hq hg ↔
      (baseChangeFunctor r).map f₁ = (baseChangeFunctor r).map f₂ := by
  rw [baseChangeHomOfComp_def, baseChangeHomOfComp_def, cancel_epi]
  -- `rw [cancel_mono]` fails: the source is written `(A.baseChange q).baseChange r` on one side and
  -- `(baseChangeFunctor r).obj (A.baseChange q)` on the other (`baseChangeFunctor_obj`).
  exact cancel_mono (C.baseChangeCompIsoOfEq r hg).hom

/-- The pullback along `r` of the base change of `f : A ⟶ B` to `S'` is the base change of `f` to
`S''`. -/
@[simp]
theorem baseChangeHomOfComp_map {A B : AbelianScheme S} (f : A ⟶ B) (q : S' ⟶ S) (r : S'' ⟶ S')
    {q' : S'' ⟶ S} (hq : r ≫ q = q') :
    baseChangeHomOfComp (A := A) (C := B) ((baseChangeFunctor q).map f) r hq hq =
      (baseChangeFunctor q').map f := by
  apply hom_ext_baseChangeπ
  -- The lemmas are applied as terms: `rw` does not identify `(baseChangeFunctor q).obj A` with
  -- `A.baseChange q`, to which it is equal by definition (`baseChangeFunctor_obj`).
  refine (baseChangeHomOfComp_left_baseChangeπ ..).trans ?_
  refine .trans ?_ (baseChangeFunctor_map_left_baseChangeπ f q').symm
  rw [← baseChangeMap_baseChangeπ_assoc A r hq]
  exact congr(_ ≫ $(baseChangeFunctor_map_left_baseChangeπ f q))

/-- The pullback of an identity is an identity. -/
@[simp]
theorem baseChangeHomOfComp_id (A : AbelianScheme S) {q : S' ⟶ S} (r : S'' ⟶ S')
    {q' : S'' ⟶ S} (hq : r ≫ q = q') :
    baseChangeHomOfComp (𝟙 (A.baseChange q)) r hq hq = 𝟙 (A.baseChange q') :=
  -- `(baseChangeFunctor q).obj A` is by definition `A.baseChange q` (`baseChangeFunctor_obj`).
  congr(baseChangeHomOfComp $((baseChangeFunctor q).map_id A) r hq hq).symm.trans <|
    (baseChangeHomOfComp_map (𝟙 A) q r hq).trans ((baseChangeFunctor q').map_id A)

/-- The inverse of `AbelianScheme.baseChangeIsoOfComp` pulls back the inverse homomorphism. -/
theorem baseChangeIsoOfComp_inv {A : AbelianScheme S} {C : AbelianScheme R} {q : S' ⟶ S}
    {g : S' ⟶ R} (e : A.baseChange q ≅ C.baseChange g) (r : S'' ⟶ S') {q' : S'' ⟶ S}
    {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g') :
    (baseChangeIsoOfComp e r hq hg).inv = baseChangeHomOfComp e.inv r hg hq := by
  symm
  rw [← Iso.comp_hom_eq_id, baseChangeIsoOfComp_hom, ← baseChangeHomOfComp_comp, e.inv_hom_id,
    baseChangeHomOfComp_id]

end

end AbelianScheme

end AlgebraicGeometry

end TauCeti
