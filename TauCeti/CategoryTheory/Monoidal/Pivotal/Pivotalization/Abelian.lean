/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Pivotalization.Basic

/-!
# The pivotalization of an abelian rigid category is abelian

Let `C` be a right rigid monoidal category and `e` a natural isomorphism from the identity to the
fourth right dual functor. The pivotalization `TauCeti.Pivotalization e` inherits the linear
structure of `C`: a sum or scalar multiple of morphisms intertwining the structure isomorphisms
`X ≅ Xᘁᘁ` again intertwines them, because the double right dual functor is additive and linear.

The forgetful functor `TauCeti.Pivotalization.forget e` creates the limits and colimits which the
double right dual functor preserves. For a limit cone `c` of the underlying diagram of
`K : J ⥤ Pivotalization e`, the structure isomorphisms of the objects `K.obj j` form a natural
isomorphism of the underlying diagram with its double right dual, and the induced isomorphism of
limit points `c.pt ≅ c.ptᘁᘁ` squares to the component of `e` at `c.pt`, by naturality of `e`.
Dually for colimits. When `C` is abelian and the double right dual functor is exact, the
pivotalization therefore has finite limits and colimits computed in `C`. Mathematically this
exactness holds whenever `C` is rigid, but this library does not yet derive it, so the
`PreservesFiniteLimits` and `PreservesFiniteColimits` instances for the double right dual
functor must be supplied as hypotheses. Since the forgetful functor reflects isomorphisms, the
coimage-image comparison of a morphism of the pivotalization is an isomorphism because it is one
in `C`, and the pivotalization is abelian.

## Main declarations

* the instances `Preadditive (Pivotalization e)`, `Linear R (Pivotalization e)`,
  `MonoidalPreadditive (Pivotalization e)` and `MonoidalLinear R (Pivotalization e)`, with
  operations computed on underlying morphisms, and finite-dimensional morphism spaces
  `TauCeti.Pivotalization.instFiniteDimensionalHom` when those of `C` are;
* `TauCeti.Pivotalization.liftedCone` and `TauCeti.Pivotalization.isLimitLiftedCone`: the lift of
  a limit cone, with structure isomorphism `TauCeti.Pivotalization.limitIso`, giving the instance
  `TauCeti.Pivotalization.forgetCreatesLimit`; dually `TauCeti.Pivotalization.liftedCocone`,
  `TauCeti.Pivotalization.isColimitLiftedCocone` and
  `TauCeti.Pivotalization.forgetCreatesColimit`;
* `TauCeti.Pivotalization.instAbelian`: the pivotalization of an abelian category with exact
  double right dual functor is abelian, and the forgetful functor preserves finite limits and
  colimits.

The limit-creation and abelian-transfer proofs follow those for the Drinfeld centre
`CategoryTheory.Center` (`TauCeti/CategoryTheory/Monoidal/Center/Limits.lean` and
`TauCeti/CategoryTheory/Monoidal/Center/Abelian.lean`), and through them Sophie Morel's abelian
instance on `FGModuleCat` in Mathlib (`Mathlib/Algebra/Category/FGModuleCat/Abelian.lean`).

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 7.21.9
-/

public section

universe w' w v u

namespace TauCeti.Pivotalization

open CategoryTheory Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {e : 𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C}

/-- The forgetful functor from the pivotalization reflects isomorphisms: the inverse of an
underlying isomorphism intertwines the structure isomorphisms. -/
instance : (forget e).ReflectsIsomorphisms where
  reflects f _ := (isoMk (asIso ((forget e).map f)) f.comm).isIso_hom

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C] {X Y : Pivotalization e}

/-- The zero morphism of the pivotalization has zero underlying morphism. -/
instance instZeroHom : Zero (X ⟶ Y) where
  zero := ⟨0, by rw [Limits.zero_comp, Functor.map_zero, Limits.comp_zero]⟩

/-- Morphisms of the pivotalization are added on underlying morphisms. -/
instance instAddHom : Add (X ⟶ Y) where
  add f g := ⟨f.hom + g.hom, by
    rw [Preadditive.add_comp, f.comm, g.comm, Functor.map_add, Preadditive.comp_add]⟩

/-- Morphisms of the pivotalization are negated on underlying morphisms. -/
instance instNegHom : Neg (X ⟶ Y) where
  neg f := ⟨-f.hom, by rw [Preadditive.neg_comp, f.comm, Functor.map_neg, Preadditive.comp_neg]⟩

/-- Morphisms of the pivotalization are subtracted on underlying morphisms. -/
instance instSubHom : Sub (X ⟶ Y) where
  sub f g := ⟨f.hom - g.hom, by
    rw [Preadditive.sub_comp, f.comm, g.comm, Functor.map_sub, Preadditive.comp_sub]⟩

/-- Morphisms of the pivotalization are multiplied by natural numbers on underlying morphisms. -/
instance instSMulNatHom : SMul ℕ (X ⟶ Y) where
  smul n f := ⟨n • f.hom, by
    rw [Preadditive.nsmul_comp, f.comm, Functor.map_nsmul, Preadditive.comp_nsmul]⟩

/-- Morphisms of the pivotalization are multiplied by integers on underlying morphisms. -/
instance instSMulIntHom : SMul ℤ (X ⟶ Y) where
  smul n f := ⟨n • f.hom, by
    rw [Preadditive.zsmul_comp, f.comm, Functor.map_zsmul, Preadditive.comp_zsmul]⟩

/-- The underlying morphism of the zero morphism is zero. -/
@[simp] theorem zero_hom : (0 : X ⟶ Y).hom = 0 := rfl

/-- The underlying morphism of a sum is the sum of the underlying morphisms. -/
@[simp] theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl

/-- The underlying morphism of a negation is the negation of the underlying morphism. -/
@[simp] theorem neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := rfl

/-- The underlying morphism of a difference is the difference of the underlying morphisms. -/
@[simp] theorem sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := rfl

/-- The underlying morphism of a natural multiple is the multiple of the underlying morphism. -/
@[simp] theorem nsmul_hom (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := rfl

/-- The underlying morphism of an integer multiple is the multiple of the underlying morphism. -/
@[simp] theorem zsmul_hom (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := rfl

/-- The pivotalization of a monoidal preadditive category is preadditive, with the additive
structure on morphisms computed on underlying morphisms. -/
instance instPreadditive : Preadditive (Pivotalization e) where
  homGroup _ _ :=
    (forget e).map_injective.addCommGroup _ zero_hom add_hom neg_hom sub_hom (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

/-- The forgetful functor from the pivotalization is additive. -/
instance instAdditiveForget : (forget e).Additive where

/-- The pivotalization along a monoidal `e` of a monoidal preadditive category is monoidal
preadditive. -/
instance instMonoidalPreadditive [NatTrans.IsMonoidal e.hom] :
    MonoidalPreadditive (Pivotalization e) :=
  monoidalPreadditive_of_faithful (forget e)

end Preadditive

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {R : Type w} [Semiring R] [Linear R C]
  [MonoidalLinear R C]

/-- The pivotalization of a monoidal `R`-linear category is `R`-linear, with scalar multiplication
computed on underlying morphisms. -/
instance instLinear : Linear R (Pivotalization e) where
  homModule X Y :=
    { smul r f := ⟨r • f.hom, by
        rw [Linear.smul_comp, f.comm, Functor.map_smul, Linear.comp_smul]⟩
      one_smul _ := hom_ext (one_smul _ _)
      mul_smul _ _ _ := hom_ext (mul_smul _ _ _)
      smul_zero _ := hom_ext (smul_zero _)
      smul_add _ _ _ := hom_ext (smul_add _ _ _)
      add_smul _ _ _ := hom_ext (add_smul _ _ _)
      zero_smul _ := hom_ext (zero_smul _ _) }
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul _ _ _ _ _ _)

/-- The underlying morphism of a scalar multiple is the multiple of the underlying morphism. -/
@[simp]
theorem smul_hom {X Y : Pivotalization e} (r : R) (f : X ⟶ Y) : (r • f).hom = r • f.hom :=
  rfl

/-- The forgetful functor from the pivotalization is `R`-linear. -/
instance instLinearForget : (forget e).Linear R where

/-- The pivotalization along a monoidal `e` of a monoidal `R`-linear category is monoidal
`R`-linear. -/
instance instMonoidalLinear [NatTrans.IsMonoidal e.hom] : MonoidalLinear R (Pivotalization e) :=
  MonoidalLinear.ofFaithful R (forget e)

/-- A morphism space of the pivotalization is finite-dimensional whenever the corresponding
morphism space of `C` is. -/
instance instFiniteDimensionalHom {k : Type w} [DivisionRing k] [Linear k C] [MonoidalLinear k C]
    (X Y : Pivotalization e) [FiniteDimensional k (X.obj ⟶ Y.obj)] :
    FiniteDimensional k (X ⟶ Y) :=
  FiniteDimensional.of_injective ((forget e).mapLinearMap k) (forget e).map_injective

end Linear

variable {J : Type w} [Category.{w'} J] {K : J ⥤ Pivotalization e}

/-- The structure isomorphisms of the objects of a diagram in the pivotalization, as a natural
isomorphism of the underlying diagram with its double right dual. -/
private noncomputable def diagramIso (K : J ⥤ Pivotalization e) :
    K ⋙ forget e ≅ (K ⋙ forget e) ⋙ doubleRightDualFunctor C :=
  NatIso.ofComponents (fun j ↦ (K.obj j).iso) fun f ↦ (K.map f).comm

section Limit

variable {c : Cone (K ⋙ forget e)} (hc : IsLimit c)
  [PreservesLimitsOfShape J (doubleRightDualFunctor C)]

/-- The isomorphism of the point of a limit cone `c` of the underlying diagram of `K` with its
double right dual, induced by the structure isomorphisms of the objects `K.obj j`. -/
noncomputable def limitIso : c.pt ≅ (doubleRightDualFunctor C).obj c.pt :=
  hc.conePointsIsoOfNatIso (isLimitOfPreserves (doubleRightDualFunctor C) hc) (diagramIso K)

/-- The legs of `c` intertwine `limitIso hc` with the structure isomorphisms of the diagram. -/
@[reassoc]
theorem limitIso_hom_comp_map_π (j : J) :
    (limitIso hc).hom ≫ (doubleRightDualFunctor C).map (c.π.app j) =
      c.π.app j ≫ (K.obj j).iso.hom :=
  hc.conePointsIsoOfNatIso_hom_comp _ _ j

/-- The square of `limitIso hc` is the component of `e` at the limit point: this is checked on
the legs of the image of `c` under the fourth right dual functor, which is again a limit cone. -/
theorem limitIso_hom_comp_map_limitIso_hom :
    (limitIso hc).hom ≫ (doubleRightDualFunctor C).map (limitIso hc).hom = e.hom.app c.pt :=
  (isLimitOfPreserves (doubleRightDualFunctor C ⋙ doubleRightDualFunctor C) hc).hom_ext
    fun j ↦ by
      rw [Functor.mapCone_π_app, Functor.comp_map, Category.assoc, ← Functor.map_comp,
        limitIso_hom_comp_map_π, Functor.map_comp, limitIso_hom_comp_map_π_assoc,
        (K.obj j).iso_hom_comp_map_iso_hom]
      exact e.hom.naturality (c.π.app j)

/-- The lift to the pivotalization of a limit cone `c` of the underlying diagram of `K`, when the
double right dual functor preserves limits of its shape: its point is `c.pt` with the structure
isomorphism `limitIso hc`, and its legs are those of `c`. -/
@[expose, simps]
noncomputable def liftedCone : Cone K where
  pt := ⟨c.pt, limitIso hc, limitIso_hom_comp_map_limitIso_hom hc⟩
  π :=
    { app j := ⟨c.π.app j, (limitIso_hom_comp_map_π hc j).symm⟩
      naturality _ _ f := hom_ext ((Category.id_comp _).trans (c.w f).symm) }

/-- The morphism into the limit point induced by a cone `s` of the pivotalization intertwines the
structure isomorphism of `s.pt` with `limitIso hc`: this is checked on the legs of the image of
`c` under the double right dual functor. -/
theorem lift_comp_limitIso_hom (s : Cone K) :
    hc.lift ((forget e).mapCone s) ≫ (limitIso hc).hom =
      s.pt.iso.hom ≫ (doubleRightDualFunctor C).map (hc.lift ((forget e).mapCone s)) :=
  (isLimitOfPreserves (doubleRightDualFunctor C) hc).hom_ext fun j ↦ by
    rw [Functor.mapCone_π_app, Category.assoc, Category.assoc, limitIso_hom_comp_map_π,
      ← Functor.map_comp, hc.fac_assoc, hc.fac]
    exact (s.π.app j).comm

/-- The lift `liftedCone hc` of a limit cone is a limit cone in the pivotalization. -/
noncomputable def isLimitLiftedCone : IsLimit (liftedCone hc) where
  lift s := ⟨hc.lift ((forget e).mapCone s), lift_comp_limitIso_hom hc s⟩
  fac s j := hom_ext (hc.fac ((forget e).mapCone s) j)
  uniq s m hm := hom_ext (hc.uniq ((forget e).mapCone s) m.hom fun j ↦ congrArg Hom.hom (hm j))

/-- The forgetful functor from the pivotalization creates the limits which the double right dual
functor preserves. -/
noncomputable instance forgetCreatesLimit : CreatesLimit K (forget e) :=
  createsLimitOfReflectsIso fun _ hc ↦
    { liftedCone := liftedCone hc
      validLift := Cone.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm
      makesLimit := isLimitLiftedCone hc }

/-- The forgetful functor from the pivotalization creates the limits of the shapes whose limits
the double right dual functor preserves. -/
noncomputable instance forgetCreatesLimitsOfShape : CreatesLimitsOfShape J (forget e) where

end Limit

section Colimit

variable {c : Cocone (K ⋙ forget e)} (hc : IsColimit c)
  [PreservesColimitsOfShape J (doubleRightDualFunctor C)]

/-- The isomorphism of the point of a colimit cocone `c` of the underlying diagram of `K` with its
double right dual, induced by the structure isomorphisms of the objects `K.obj j`. -/
noncomputable def colimitIso : c.pt ≅ (doubleRightDualFunctor C).obj c.pt :=
  hc.coconePointsIsoOfNatIso (isColimitOfPreserves (doubleRightDualFunctor C) hc) (diagramIso K)

/-- The legs of `c` intertwine the structure isomorphisms of the diagram with `colimitIso hc`. -/
@[reassoc]
theorem ι_comp_colimitIso_hom (j : J) :
    c.ι.app j ≫ (colimitIso hc).hom =
      (K.obj j).iso.hom ≫ (doubleRightDualFunctor C).map (c.ι.app j) :=
  hc.comp_coconePointsIsoOfNatIso_hom _ _ j

/-- The square of `colimitIso hc` is the component of `e` at the colimit point: this is checked
on the legs of `c`. -/
theorem colimitIso_hom_comp_map_colimitIso_hom :
    (colimitIso hc).hom ≫ (doubleRightDualFunctor C).map (colimitIso hc).hom = e.hom.app c.pt :=
  hc.hom_ext fun j ↦ by
    rw [ι_comp_colimitIso_hom_assoc, ← Functor.map_comp, ι_comp_colimitIso_hom, Functor.map_comp,
      (K.obj j).iso_hom_comp_map_iso_hom_assoc]
    exact (e.hom.naturality (c.ι.app j)).symm

/-- The lift to the pivotalization of a colimit cocone `c` of the underlying diagram of `K`, when
the double right dual functor preserves colimits of its shape: its point is `c.pt` with the
structure isomorphism `colimitIso hc`, and its legs are those of `c`. -/
@[expose, simps]
noncomputable def liftedCocone : Cocone K where
  pt := ⟨c.pt, colimitIso hc, colimitIso_hom_comp_map_colimitIso_hom hc⟩
  ι :=
    { app j := ⟨c.ι.app j, ι_comp_colimitIso_hom hc j⟩
      naturality _ _ f := hom_ext ((c.w f).trans (Category.comp_id _).symm) }

/-- The morphism out of the colimit point induced by a cocone `s` of the pivotalization intertwines
`colimitIso hc` with the structure isomorphism of `s.pt`: this is checked on the legs of `c`. -/
theorem desc_comp_iso_hom (s : Cocone K) :
    hc.desc ((forget e).mapCocone s) ≫ s.pt.iso.hom =
      (colimitIso hc).hom ≫ (doubleRightDualFunctor C).map (hc.desc ((forget e).mapCocone s)) :=
  hc.hom_ext fun j ↦ by
    rw [ι_comp_colimitIso_hom_assoc, ← Functor.map_comp, hc.fac_assoc, hc.fac]
    exact (s.ι.app j).comm

/-- The lift `liftedCocone hc` of a colimit cocone is a colimit cocone in the pivotalization. -/
noncomputable def isColimitLiftedCocone : IsColimit (liftedCocone hc) where
  desc s := ⟨hc.desc ((forget e).mapCocone s), desc_comp_iso_hom hc s⟩
  fac s j := hom_ext (hc.fac ((forget e).mapCocone s) j)
  uniq s m hm := hom_ext (hc.uniq ((forget e).mapCocone s) m.hom fun j ↦ congrArg Hom.hom (hm j))

/-- The forgetful functor from the pivotalization creates the colimits which the double right dual
functor preserves. -/
noncomputable instance forgetCreatesColimit : CreatesColimit K (forget e) :=
  createsColimitOfReflectsIso fun _ hc ↦
    { liftedCocone := liftedCocone hc
      validLift := Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _
      makesColimit := isColimitLiftedCocone hc }

/-- The forgetful functor from the pivotalization creates the colimits of the shapes whose colimits
the double right dual functor preserves. -/
noncomputable instance forgetCreatesColimitsOfShape : CreatesColimitsOfShape J (forget e) where

end Colimit

section Finite

variable [HasFiniteLimits C] [PreservesFiniteLimits (doubleRightDualFunctor C)]

/-- If `C` has finite limits and the double right dual functor preserves them, then the
pivotalization has finite limits. -/
instance hasFiniteLimits : HasFiniteLimits (Pivotalization e) :=
  ⟨fun _ _ _ ↦ hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget e)⟩

/-- If `C` has finite limits and the double right dual functor preserves them, then the forgetful
functor from the pivotalization preserves finite limits. -/
instance preservesFiniteLimits_forget : PreservesFiniteLimits (forget e) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

end Finite

section FiniteColimits

variable [HasFiniteColimits C] [PreservesFiniteColimits (doubleRightDualFunctor C)]

/-- If `C` has finite colimits and the double right dual functor preserves them, then the
pivotalization has finite colimits. -/
instance hasFiniteColimits : HasFiniteColimits (Pivotalization e) :=
  ⟨fun _ _ _ ↦ hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget e)⟩

/-- If `C` has finite colimits and the double right dual functor preserves them, then the
forgetful functor from the pivotalization preserves finite colimits. -/
instance preservesFiniteColimits_forget : PreservesFiniteColimits (forget e) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

end FiniteColimits

variable [Abelian C] [MonoidalPreadditive C] [PreservesFiniteLimits (doubleRightDualFunctor C)]
  [PreservesFiniteColimits (doubleRightDualFunctor C)]

/-- The pivotalization of an abelian right rigid category whose double right dual functor is
exact is abelian. Its preadditive structure is the one induced from `C`, and kernels and cokernels
are computed in `C`. -/
noncomputable instance instAbelian : Abelian (Pivotalization e) :=
  -- The forgetful functor preserves kernels and cokernels, so it carries the coimage-image
  -- comparison of `f` to that of `f.hom`, which is an isomorphism; and it reflects isomorphisms.
  have (X Y : Pivotalization e) (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) :=
    have := IsIso.of_isIso_fac_right
      (Abelian.PreservesCoimage.hom_coimageImageComparison (forget e) f).symm
    isIso_of_reflects_iso _ (forget e)
  Abelian.ofCoimageImageComparisonIsIso

end TauCeti.Pivotalization
