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
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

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

* `AbelianScheme.mulBy`: the multiplication-by-`n` endomorphism `[n]` of the underlying group
  scheme over `S`, defined via `CategoryTheory.GrpObj.zpowMap`.
* `AbelianScheme.ofGroupScheme`: constructor packaging a proper, smooth, geometrically connected
  group scheme over `S` as an abelian scheme.
* `AbelianScheme.baseChange`: for `f : T ⟶ S`, the pullback of `A` along `f`, with the group law
  transported by the monoidal pullback functor. Its group object is
  `(Over.pullback f).mapGrp.obj (Grp.mk A.toOver)` (`grpMk_baseChange_toOver`), so the point-group
  identification `TauCeti.GroupScheme.baseChangePointMulEquiv` applies to it directly.
* `AbelianScheme.identity`: the base `S ⟶ S` with its trivial group law, the abelian scheme of
  relative dimension zero.
* the category of abelian schemes over `S`, whose morphisms are morphisms of `Over S` preserving
  the group law (`IsMonHom`), and the base-change functor `AbelianScheme.baseChangeFunctor`.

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
open scoped CategoryTheory.MonObj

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

/-- Multiplication by `n` on an abelian scheme, `[n] = GrpObj.zpowMap A.toOver n` on the
underlying group object in `Over S`. -/
noncomputable def mulBy (A : AbelianScheme S) (n : ℤ) : A.toOver ⟶ A.toOver :=
  GrpObj.zpowMap A.toOver n

/-- `A.mulBy n` is `GrpObj.zpowMap A.toOver n`. -/
lemma mulBy_eq_zpowMap (A : AbelianScheme S) (n : ℤ) :
    A.mulBy n = GrpObj.zpowMap A.toOver n :=
  (rfl)

/-- Multiplication by `n` is the `n`-th power of the identity morphism in the pointwise group of
morphisms `A.toOver ⟶ A.toOver`. -/
lemma mulBy_eq_zpow (A : AbelianScheme S) (n : ℤ) :
    A.mulBy n = 𝟙 A.toOver ^ n :=
  GrpObj.zpowMap_eq_zpow A.toOver n

/-- Multiplication by `0` is the constant morphism through the zero section. -/
@[simp]
lemma mulBy_zero (A : AbelianScheme S) : A.mulBy 0 = 1 :=
  GrpObj.zpowMap_zero A.toOver

/-- Multiplication by `1` is the identity morphism. -/
@[simp]
lemma mulBy_one (A : AbelianScheme S) : A.mulBy 1 = 𝟙 A.toOver :=
  GrpObj.zpowMap_one A.toOver

/-- Multiplication by `-1` is the inversion morphism of the group law. -/
@[simp]
lemma mulBy_neg_one (A : AbelianScheme S) : A.mulBy (-1) = ι[A.toOver] :=
  GrpObj.zpowMap_neg_one A.toOver

/-- Multiplication by a sum is the pointwise product of the multiplication maps. -/
@[simp]
lemma mulBy_add (A : AbelianScheme S) (m n : ℤ) :
    A.mulBy (m + n) = A.mulBy m * A.mulBy n :=
  GrpObj.zpowMap_add A.toOver m n

/-- Multiplication by `-n` is the pointwise inverse of multiplication by `n`. Not a simp lemma,
as it conflicts with `mulBy_neg_one`. -/
lemma mulBy_neg (A : AbelianScheme S) (n : ℤ) :
    A.mulBy (-n) = (A.mulBy n)⁻¹ :=
  GrpObj.zpowMap_neg A.toOver n

/-- Multiplication by a difference is the pointwise quotient of the multiplication maps. -/
@[simp]
lemma mulBy_sub (A : AbelianScheme S) (m n : ℤ) :
    A.mulBy (m - n) = A.mulBy m / A.mulBy n :=
  GrpObj.zpowMap_sub A.toOver m n

/-- Multiplication by a product of integers is the composition of the multiplication maps. -/
@[simp]
lemma mulBy_mul (A : AbelianScheme S) (m n : ℤ) :
    A.mulBy (m * n) = A.mulBy n ≫ A.mulBy m :=
  GrpObj.zpowMap_mul A.toOver m n

/-- Every homomorphism of group objects commutes with multiplication by `n`. -/
@[reassoc]
lemma mulBy_comp (A : AbelianScheme S) {H : Over S} [GrpObj H] (n : ℤ) (f : A.toOver ⟶ H)
    [IsMonHom f] : A.mulBy n ≫ f = f ≫ GrpObj.zpowMap H n :=
  GrpObj.zpowMap_comp n f

/-- Postcomposing a `T`-point with `[n]` raises that point to the `n`-th power. -/
@[simp]
lemma comp_mulBy (A : AbelianScheme S) {T : Over S} (x : T ⟶ A.toOver) (n : ℤ) :
    x ≫ A.mulBy n = x ^ n :=
  GrpObj.comp_zpowMap x n

/-- Multiplication by `n` on a commutative abelian scheme is a homomorphism of group schemes over
`S`. -/
instance isMonHom_mulBy (A : AbelianScheme S) [IsCommMonObj A.toOver] (n : ℤ) :
    IsMonHom (A.mulBy n) :=
  GrpObj.isMonHom_zpowMap A.toOver n

/-- Construct an abelian scheme from a group object in `Over S` whose structure morphism is proper
and smooth with geometrically connected fibres. -/
noncomputable def ofGroupScheme (G : Over S) [GrpObj G] [IsProper G.hom] [Smooth G.hom]
    [GeometricallyConnected G.hom] : AbelianScheme S where
  toOver := G
  grpObj := inferInstance
  isProper := inferInstance
  smooth := inferInstance
  geometricallyConnected := inferInstance

@[simp]
lemma ofGroupScheme_toOver (G : Over S) [GrpObj G] [IsProper G.hom] [Smooth G.hom]
    [GeometricallyConnected G.hom] : (ofGroupScheme G).toOver = G :=
  (rfl)

/-- The underlying scheme of `ofGroupScheme G` is `G.left`. -/
lemma ofGroupScheme_toScheme (G : Over S) [GrpObj G] [IsProper G.hom] [Smooth G.hom]
    [GeometricallyConnected G.hom] : (ofGroupScheme G).toScheme = G.left :=
  (rfl)

/-- The group object underlying `ofGroupScheme G` is `Grp.mk G`. -/
lemma grpMk_ofGroupScheme_toOver (G : Over S) [GrpObj G] [IsProper G.hom] [Smooth G.hom]
    [GeometricallyConnected G.hom] :
    Grp.mk (ofGroupScheme G).toOver = Grp.mk G :=
  (rfl)

/-- The zero section of `ofGroupScheme G` is the unit section `η[G].left` of `G`, after
transporting its codomain along `ofGroupScheme_toScheme G`. -/
@[reassoc (attr := simp)]
lemma zeroSection_ofGroupScheme (G : Over S) [GrpObj G] [IsProper G.hom] [Smooth G.hom]
    [GeometricallyConnected G.hom] :
    (ofGroupScheme G).zeroSection ≫ eqToHom (ofGroupScheme_toScheme G) = η[G].left := by
  -- `ofGroupScheme` is unexposed, so the statement needs `eqToHom (ofGroupScheme_toScheme G)` for
  -- downstream `module`s; inside this file `ofGroupScheme` unfolds definitionally.
  change η[G].left ≫ eqToHom (rfl : G.left = G.left) = η[G].left
  rw [eqToHom_refl, Category.comp_id]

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

/-- The scheme underlying the identity abelian scheme is the base `S`. -/
@[simp]
lemma identity_toScheme (S : Scheme.{u}) : (identity S).toScheme = S := by
  simp only [toScheme, identity_toOver, Over.tensorUnit_left]

/-- The scheme over `S` underlying the identity abelian scheme is terminal. -/
noncomputable def isTerminalIdentityToOver (S : Scheme.{u}) : IsTerminal (identity S).toOver :=
  IsTerminal.ofIso isTerminalTensorUnit (eqToIso (identity_toOver S).symm)

/-- Every integer multiplication map on the identity abelian scheme is the identity. -/
@[simp]
lemma identity_mulBy (S : Scheme.{u}) (n : ℤ) : (identity S).mulBy n = 𝟙 (identity S).toOver :=
  (mulBy_eq_zpowMap _ n).trans (GrpObj.zpowMap_eq_id_of_isTerminal (isTerminalIdentityToOver S) n)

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

/-- A homomorphism of abelian schemes is locally of finite presentation. -/
instance locallyOfFinitePresentation_toOverHom_left {A B : AbelianScheme S} (f : A ⟶ B) :
    LocallyOfFinitePresentation (toOverHom f).left := by
  let g := toOverHom f
  have : LocallyOfFinitePresentation (g.left ≫ B.toOver.hom) := by
    rw [Over.w g]
    infer_instance
  exact locallyOfFinitePresentation_of_comp g.left B.toOver.hom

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

/-- A homomorphism of abelian schemes commutes with multiplication by `n`. -/
@[reassoc]
lemma mulBy_comp_toOverHom {A B : AbelianScheme S} (f : A ⟶ B) (n : ℤ) :
    A.mulBy n ≫ toOverHom f = toOverHom f ≫ B.mulBy n := by
  rw [mulBy_eq_zpowMap, mulBy_eq_zpowMap, GrpObj.zpowMap_comp]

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

/-- Multiplication by `n` on a commutative abelian scheme, as a homomorphism `A ⟶ A` in
`AbelianScheme S`. -/
def mulByHom (A : AbelianScheme S) [IsCommMonObj A.toOver] (n : ℤ) : A ⟶ A :=
  homMk (A.mulBy n) (IsMonHom.one_hom _) (IsMonHom.mul_hom _)

/-- The morphism over `S` underlying `A.mulByHom n` is `A.mulBy n`. -/
@[simp]
lemma toOverHom_mulByHom (A : AbelianScheme S) [IsCommMonObj A.toOver] (n : ℤ) :
    toOverHom (A.mulByHom n) = A.mulBy n :=
  toOverHom_homMk _ _ _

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

end

end AbelianScheme

end AlgebraicGeometry

end TauCeti
