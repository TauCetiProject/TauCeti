/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.LaurentLine.Basic
public import TauCeti.Algebra.MonoidAlgebra.LaurentGluing
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.Algebra.Homology.Ext.EquivFor
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
import TauCeti.CategoryTheory.Limits.Types.Products

/-!
# The gluing map of the Laurent line as an `Ext`-equivalence

Let `R` be a commutative ring, `G` a linearly ordered additive commutative group with nonnegative
cone `G₊`, `ψ` an endofunctor of `R`-algebras and `T : C ⥤ CommAlgCat R`. The gluing morphism
`CategoryTheory.LaurentLine.gluing T ψ : ℤ[torus ⊔ point] ⟶ ℤ[two discs]` of the cover of the
Laurent line by two discs is an `Ext`-equivalence for every coefficient `F'` with a comparison
`β : T ⋙ F ⟶ F'` when `ψ ⋙ F` is an additive functor of the underlying `R`-module and the
comparison `(T, β)` is bijective for the functors of points of the four algebras `ψ R`, `ψ R[G]`
and `ψ R[G₊]` (twice). Taking `β = 𝟙 _` gives the case `F' = T ⋙ F`.

On `R`-algebras themselves (`T = 𝟭 _`) the source and target are sums of corepresentable functors,
so they have no `Ext` in positive degrees, and in degree `0` the gluing morphism induces the map
`CategoryTheory.LaurentLine.gluingValueMap F ψ` on values, `(y₀, y₁) ↦ (y₀(0), y₀(T⁻¹) - y₁(T))`.
When `ψ ⋙ F` comes from an additive functor `U` of modules, this map is `U` applied to the Laurent
gluing equivalence `AddMonoidAlgebra.laurentGluing : R[G₊] × R[G₊] ≃ₗ[R] R × R[G]`, hence bijective.
Along `T`, the sums of functors of points split as coproducts, and the comparison maps along `T`
transfer the equivalence from `𝟭 _` to `T`.

## Main definitions

* `CategoryTheory.LaurentLine.pointsSumCofan`, `isColimitPointsSumCofan`: `pointsSum T B` as the
  coproduct of the two functors of points `c ↦ Hom(B b, T c)`.
* `CategoryTheory.LaurentLine.pointsSumComparison`, `pointsSumComparison_app`: the identification
  of `pointsSum T B` with `T ⋙ pointsSum (𝟭 _) B`, the identity on points.
* `CategoryTheory.LaurentLine.gluingValueMap`: the map on values induced by the gluing morphism.
* `CategoryTheory.LaurentLine.extZeroPointsSumAddEquiv`: classes of degree `0` on
  `ℤ[pointsSum (𝟭 _) B]` as families of values of the coefficient.

## Main results

* `CategoryTheory.LaurentLine.isExtEquivFor_gluing_id_iff`: the gluing morphism of `𝟭 _` is an
  `Ext`-equivalence for `F` if and only if `gluingValueMap F ψ` is bijective.
* `CategoryTheory.LaurentLine.bijective_gluingValueMap_forget₂_comp`,
  `bijective_gluingValueMap_of_iso`, `isExtEquivFor_gluing_id_of_iso`: this holds when `ψ ⋙ F` is
  an additive functor of the underlying module.
* `CategoryTheory.LaurentLine.isExtComparisonBijective_pointsSum`,
  `isExtEquivFor_gluing_of_isExtComparisonBijective`: transfer of the equivalence along a
  comparison `(T, β)` with `β : T ⋙ F ⟶ F'`.
* `CategoryTheory.LaurentLine.isExtEquivFor_gluing_of_iso`: the gluing morphism along `T` is an
  `Ext`-equivalence for `F'`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), as in
leanprover-community/riemann-hypothesis at `bc0e48a9c6`, file
`src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean` (`New.Variety.PerfectLine.glueLinear`,
`New.Variety.PerfectLine.bijective_glueLinear`,
`New.Variety.PerfectLine.subsingleton_H_freeAb_tiltPointsSum`,
`New.Variety.PerfectLine.gluing_comp_sectionOfMaps` and
`New.Variety.PerfectLine.isCohomEquiv_tensorCoeff_gluing`), generalized from tilts of `p`-adic tests
and `O^♭`-algebras with `ψ = c^♭ ⊗ -` and coefficients `b ↦ b ⊗ N` to any functor
`T : C ⥤ CommAlgCat R`, any `ψ` and coefficients whose composite with `ψ` is an additive functor of
the underlying module, with the acyclicity hypothesis stated as bijectivity of the comparison along
`T`.
-/

public section

open CategoryTheory Limits Abelian Opposite

universe t t' w'' w' u v w

namespace CategoryTheory.LaurentLine

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)

/-- `pointsSum T B` as the coproduct of the two functors of points `c ↦ Hom(B b, T c)`. -/
abbrev pointsSumCofan (B : Bool → CommAlgCat.{w} R) :
    Cofan fun b ↦ T ⋙ uliftCoyoneda.{w'}.obj (op (B b)) where
  pt := pointsSum.{w'} T B
  ι := Discrete.natTrans fun b ↦ { app _ := TypeCat.ofHom fun x ↦ ⟨b.as, x⟩ }

/-- `pointsSum T B` is the coproduct of the two functors of points `c ↦ Hom(B b, T c)`. -/
def isColimitPointsSumCofan (B : Bool → CommAlgCat.{w} R) :
    IsColimit (pointsSumCofan.{w'} T B) :=
  Cofan.IsColimit.mk _
    (fun s ↦
      { app c := TypeCat.ofHom fun x ↦ (s.inj x.1).app c x.2
        naturality c d f := by
          ext ⟨b, x⟩
          exact NatTrans.naturality_apply (s.inj b) f x })
    -- Both sides send `x` to `(s.inj b).app c x` by definition.
    (fun s b ↦ by ext c x; rfl)
    (fun s m hm ↦ by
      ext c ⟨b, x⟩
      exact congrArg (fun φ : _ ⟶ s.pt ↦ φ.app c x) (hm b))

/-- The identification of `pointsSum T B` with `T ⋙ pointsSum (𝟭 _) B`. -/
def pointsSumComparison (B : Bool → CommAlgCat.{w} R) :
    pointsSum.{w'} T B ⟶ T ⋙ pointsSum.{w'} (𝟭 (CommAlgCat.{w} R)) B where
  app _ := 𝟙 _

/-- `pointsSumComparison` is the identity on points. -/
theorem pointsSumComparison_app (B : Bool → CommAlgCat.{w} R) (c : C)
    (x : (pointsSum.{w'} T B).obj c) :
    (pointsSumComparison.{w'} T B).app c x = x :=
  (rfl)

/-- The free comparison map of `pointsSumComparison` fixes the generators. -/
private theorem freeComparisonMap_pointsSumComparison_app_freeMk (B : Bool → CommAlgCat.{w} R)
    (c : C) (x : (pointsSum.{w'} T B).obj c) :
    (Functor.freeComparisonMap T (pointsSumComparison.{w'} T B)).app c (AddCommGrpCat.freeMk x) =
      AddCommGrpCat.freeMk x := by
  rw [NatTrans.comp_app, Functor.associator_hom_app, Category.comp_id, Functor.whiskerRight_app,
    AddCommGrpCat.free_map_apply, pointsSumComparison_app]

variable {G : Type w} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- The gluing morphism along `T` is the gluing morphism of `𝟭 _` restricted along `T`. -/
theorem gluing_comp_freeComparisonMap (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) :
    gluing.{w'} (G := G) T ψ ≫
        Functor.freeComparisonMap T (pointsSumComparison.{w'} T fun b ↦ ψ.obj (twoDiscs R G b)) =
      Functor.freeComparisonMap T (pointsSumComparison.{w'} T fun b ↦ ψ.obj (torusOrPoint R G b)) ≫
        T.whiskerLeft (gluing.{w'} (G := G) (𝟭 _) ψ) := by
  ext c : 2
  exact AddCommGrpCat.free_hom_ext fun
    | ⟨true, ⟨t⟩⟩ => by
      rw [NatTrans.comp_app (gluing.{w'} (G := G) T ψ),
        NatTrans.comp_app (Functor.freeComparisonMap T _), AddCommGrpCat.comp_apply,
        AddCommGrpCat.comp_apply, freeComparisonMap_pointsSumComparison_app_freeMk,
        Functor.whiskerLeft_app, gluing_app_torus, gluing_app_torus, map_sub,
        freeComparisonMap_pointsSumComparison_app_freeMk,
        freeComparisonMap_pointsSumComparison_app_freeMk]
    | ⟨false, ⟨t⟩⟩ => by
      rw [NatTrans.comp_app (gluing.{w'} (G := G) T ψ),
        NatTrans.comp_app (Functor.freeComparisonMap T _), AddCommGrpCat.comp_apply,
        AddCommGrpCat.comp_apply, freeComparisonMap_pointsSumComparison_app_freeMk,
        Functor.whiskerLeft_app, gluing_app_point, gluing_app_point,
        freeComparisonMap_pointsSumComparison_app_freeMk]

section Values

/-- The map on values induced by the gluing morphism: a family `x b ∈ F(ψ (twoDiscs b))` goes to
`F(ψ evalZero) (x false)` on the point and to `F(ψ (T⁻¹)) (x false) - F(ψ T) (x true)` on the
torus. Through the additive Yoneda lemma it is precomposition with `gluing (𝟭 _) ψ`. -/
noncomputable def gluingValueMap (F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{w'})
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) :
    (∀ b, F.obj (ψ.obj (twoDiscs R G b))) → ∀ b, F.obj (ψ.obj (torusOrPoint R G b))
  | x, false => F.map (ψ.map (evalZero R G (CommAlgCat.of R R))) (x false)
  | x, true => F.map (ψ.map (discToTorus R G (-(AddSubmonoid.nonneg G).subtype))) (x false) -
      F.map (ψ.map (discToTorus R G (AddSubmonoid.nonneg G).subtype)) (x true)

/-- The point component of `gluingValueMap` is evaluation at `0` on the first disc. -/
@[simp]
theorem gluingValueMap_false (F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{w'})
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (x : ∀ b, F.obj (ψ.obj (twoDiscs R G b))) :
    gluingValueMap F ψ x false = F.map (ψ.map (evalZero R G (CommAlgCat.of R R))) (x false) := by
  rfl

/-- The torus component of `gluingValueMap` is `x false (T⁻¹) - x true (T)`. -/
@[simp]
theorem gluingValueMap_true (F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{w'})
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (x : ∀ b, F.obj (ψ.obj (twoDiscs R G b))) :
    gluingValueMap F ψ x true =
      F.map (ψ.map (discToTorus R G (-(AddSubmonoid.nonneg G).subtype))) (x false) -
        F.map (ψ.map (discToTorus R G (AddSubmonoid.nonneg G).subtype)) (x true) := by
  rfl

end Values

section Base

variable [HasExt.{t} (CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})]
  [EnoughInjectives (CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})]

/-- The corepresentation of `uliftCoyoneda.obj (op A)` by `A`. -/
private noncomputable abbrev coyonedaRepr (A : CommAlgCat.{w} R) :
    (uliftCoyoneda.{w'}.obj (op A)).CorepresentableBy A :=
  Functor.corepresentableByUliftFunctorEquiv.{w'}.symm (Functor.CorepresentableBy.coyoneda (op A))

/-- Classes of degree `0` on `ℤ[pointsSum (𝟭 _) B]` are families of elements of the `F(B b)`. -/
noncomputable def extZeroPointsSumAddEquiv (F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})
    (B : Bool → CommAlgCat.{w} R) :
    Ext.{t} (pointsSum.{w'} (𝟭 _) B ⋙ AddCommGrpCat.free) F 0 ≃+ ∀ b, F.obj (B b) :=
  (extFreeCoproductAddEquiv (isColimitPointsSumCofan.{w'} (𝟭 _) B) F 0).trans
    (AddEquiv.piCongrRight fun b ↦ (coyonedaRepr.{w'} (B b)).extZeroAddEquiv F)

private theorem extZeroPointsSumAddEquiv_apply (F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})
    (B : Bool → CommAlgCat.{w} R)
    (x : Ext.{t} (pointsSum.{w'} (𝟭 _) B ⋙ AddCommGrpCat.free) F 0) (b : Bool) :
    extZeroPointsSumAddEquiv F B x b = (coyonedaRepr.{w'} (B b)).extZeroAddEquiv F
      (extFreeCoproductAddEquiv (isColimitPointsSumCofan.{w'} (𝟭 _) B) F 0 x b) := by
  rfl

/-- `ℤ[pointsSum (𝟭 _) B]` has no `Ext` in positive degrees. -/
theorem subsingleton_ext_pointsSum (F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})
    (B : Bool → CommAlgCat.{w} R) (n : ℕ) :
    Subsingleton (Ext.{t} (pointsSum.{w'} (𝟭 _) B ⋙ AddCommGrpCat.free) F (n + 1)) := by
  have (b : Bool) : Subsingleton (Ext.{t}
      ((𝟭 _ ⋙ uliftCoyoneda.{w'}.obj (op (B b))) ⋙ AddCommGrpCat.free) F (n + 1)) := by
    have : (𝟭 (CommAlgCat.{w} R) ⋙ uliftCoyoneda.{w'}.obj (op (B b))).IsCorepresentable :=
      (coyonedaRepr.{w'} (B b)).isCorepresentable
    exact Ext.subsingleton_of_projective _ _ n
  exact (extFreeCoproductAddEquiv (isColimitPointsSumCofan.{w'} (𝟭 _) B) F (n + 1)).injective
    |>.subsingleton

omit [HasExt.{t} (CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})]
  [EnoughInjectives (CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})] in
/-- A morphism `ℤ[pointsSum (𝟭 _) B] ⟶ F` is determined by its values at the identities: its value
at the point `φ : B b ⟶ A` is `F(φ)` of its value at `𝟙 (B b)`. -/
theorem app_freeMk_pointsSum {F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'}}
    {B : Bool → CommAlgCat.{w} R} (f : pointsSum.{w'} (𝟭 _) B ⋙ AddCommGrpCat.free ⟶ F)
    {A : CommAlgCat.{w} R} (b : Bool) (φ : B b ⟶ A) :
    f.app A (AddCommGrpCat.freeMk ⟨b, ⟨φ⟩⟩) =
      F.map φ (f.app (B b) (AddCommGrpCat.freeMk ⟨b, ⟨𝟙 _⟩⟩)) := by
  have h := NatTrans.naturality_apply f φ (AddCommGrpCat.freeMk ⟨b, ⟨𝟙 (B b)⟩⟩)
  rw [Functor.comp_map, AddCommGrpCat.free_map_apply] at h
  simpa using h

/-- The degree-`0` class of a morphism `ℤ[pointsSum (𝟭 _) B] ⟶ F` corresponds to its values at the
identities. -/
@[simp]
theorem extZeroPointsSumAddEquiv_mk₀ {F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'}}
    {B : Bool → CommAlgCat.{w} R} (f : pointsSum.{w'} (𝟭 _) B ⋙ AddCommGrpCat.free ⟶ F) (b : Bool) :
    extZeroPointsSumAddEquiv.{t} F B (Ext.mk₀ f) b =
      f.app (B b) (AddCommGrpCat.freeMk ⟨b, ⟨𝟙 _⟩⟩) := by
  have h := extFreeCoproductAddEquiv_apply.{t} (isColimitPointsSumCofan.{w'} (𝟭 _) B) F 0
    (Ext.mk₀ f) b
  rw [extZeroPointsSumAddEquiv_apply, h, Ext.mk₀_comp_mk₀,
    Functor.CorepresentableBy.extZeroAddEquiv_apply, Ext.addEquiv₀_mk₀,
    Functor.CorepresentableBy.freeHomAddEquiv_apply, NatTrans.comp_app,
    AddCommGrpCat.free_comp_apply, AddCommGrpCat.whiskerRight_free_app_of,
    AddCommGrpCat.freeMk_eq_of]
  -- The universal element of `uliftCoyoneda.obj (op (B b))` is `⟨𝟙 _⟩`.
  rfl

/-- Under the additive Yoneda lemma, precomposition with `gluing (𝟭 _) ψ` in degree `0` is
`gluingValueMap F ψ`. -/
theorem extZeroPointsSumAddEquiv_precomp_gluing
    (F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'}) (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R)
    (x : Ext.{t} (pointsSum.{w'} (𝟭 _) (fun b ↦ ψ.obj (twoDiscs R G b)) ⋙ AddCommGrpCat.free)
      F 0) :
    extZeroPointsSumAddEquiv F _
        ((Ext.mk₀ (gluing.{w'} (G := G) (𝟭 _) ψ)).precomp F (zero_add 0) x) =
      gluingValueMap F ψ (extZeroPointsSumAddEquiv F _ x) := by
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  funext b
  rw [Ext.addEquiv₀_symm_apply, Ext.precomp, Ext.bilinearComp_apply_apply, Ext.mk₀_comp_mk₀,
    extZeroPointsSumAddEquiv_mk₀]
  cases b
  · rw [NatTrans.comp_app, AddCommGrpCat.comp_apply, gluing_app_point]
    simp only [Category.comp_id, extZeroPointsSumAddEquiv_mk₀, gluingValueMap]
    exact app_freeMk_pointsSum f false _
  · rw [NatTrans.comp_app, AddCommGrpCat.comp_apply, gluing_app_torus, map_sub]
    simp only [Category.comp_id, extZeroPointsSumAddEquiv_mk₀, gluingValueMap]
    rw [app_freeMk_pointsSum f false, app_freeMk_pointsSum f true]

/-- **The gluing equivalence on `R`-algebras.** The gluing morphism of `𝟭 _` is an
`Ext`-equivalence for `F` if and only if `gluingValueMap F ψ` is bijective. -/
theorem isExtEquivFor_gluing_id_iff (F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) :
    IsExtEquivFor.{t} F (gluing.{w'} (G := G) (𝟭 _) ψ) ↔
      Function.Bijective (gluingValueMap (G := G) F ψ) := by
  rw [isExtEquivFor_iff]
  have hsq : ⇑(extZeroPointsSumAddEquiv F _) ∘
      ⇑((Ext.mk₀ (gluing.{w'} (G := G) (𝟭 _) ψ)).precomp F (zero_add 0)) =
      gluingValueMap F ψ ∘ ⇑(extZeroPointsSumAddEquiv F _) :=
    funext (extZeroPointsSumAddEquiv_precomp_gluing F ψ)
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · have h₀ := (extZeroPointsSumAddEquiv F _).bijective.comp (h 0)
    rw [hsq] at h₀
    exact (Function.Bijective.of_comp_iff _ (extZeroPointsSumAddEquiv F _).bijective).mp h₀
  · cases n with
    | zero =>
      refine ((extZeroPointsSumAddEquiv F _).bijective.of_comp_iff' _).mp ?_
      rw [hsq]
      exact h.comp (extZeroPointsSumAddEquiv F _).bijective
    | succ n =>
      have := subsingleton_ext_pointsSum.{t, w'} F (fun b ↦ ψ.obj (torusOrPoint R G b)) n
      have := subsingleton_ext_pointsSum.{t, w'} F (fun b ↦ ψ.obj (twoDiscs R G b)) n
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end Base

variable [HasExt.{t} (CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})]
  [HasExt.{t'} (C ⥤ AddCommGrpCat.{max w w'})]
  [EnoughInjectives (CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})]
  [EnoughInjectives (C ⥤ AddCommGrpCat.{max w w'})]

/-- Let `β : T ⋙ F ⟶ F'`. If the comparison `(T, β)` is bijective for each of the functors of
points `Hom(B b, -)`, then it is bijective for their disjoint union `pointsSum (𝟭 _) B`. -/
theorem isExtComparisonBijective_pointsSum {F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'}}
    {F' : C ⥤ AddCommGrpCat.{max w w'}} (β : T ⋙ F ⟶ F') (B : Bool → CommAlgCat.{w} R)
    (h : ∀ b, Functor.IsExtComparisonBijective.{t, t'} T β
      (Functor.freeComparisonMap T (𝟙 (T ⋙ uliftCoyoneda.{w'}.obj (op (B b)))))) :
    Functor.IsExtComparisonBijective.{t, t'} T β
      (Functor.freeComparisonMap T (pointsSumComparison.{w'} T B)) :=
  Functor.isExtComparisonBijective_of_coproduct T β
    (isColimitPointsSumCofan.{w'} (𝟭 _) B) (isColimitPointsSumCofan.{w'} T B)
    (pointsSumComparison.{w'} T B) (fun b ↦ 𝟙 _)
    (fun b ↦ by ext c x; exact (pointsSumComparison_app T B c _).symm) h

/-- **Transfer of the gluing equivalence along `T`.** Let `β : T ⋙ F ⟶ F'`. If the gluing
morphism of `𝟭 _` is an `Ext`-equivalence for `F` on `R`-algebras, and the comparison `(T, β)` is
bijective for the functors of points of the four algebras `ψ (torusOrPoint R G b)` and
`ψ (twoDiscs R G b)`, then the gluing morphism along `T` is an `Ext`-equivalence for `F'`. -/
theorem isExtEquivFor_gluing_of_isExtComparisonBijective (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R)
    {F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'}} {F' : C ⥤ AddCommGrpCat.{max w w'}}
    (β : T ⋙ F ⟶ F') (h₀ : IsExtEquivFor.{t} F (gluing.{w'} (G := G) (𝟭 _) ψ))
    (hpt : ∀ b, Functor.IsExtComparisonBijective.{t, t'} T β
      (Functor.freeComparisonMap T
        (𝟙 (T ⋙ uliftCoyoneda.{w'}.obj (op (ψ.obj (torusOrPoint R G b)))))))
    (hdisc : ∀ b, Functor.IsExtComparisonBijective.{t, t'} T β
      (Functor.freeComparisonMap T
        (𝟙 (T ⋙ uliftCoyoneda.{w'}.obj (op (ψ.obj (twoDiscs R G b))))))) :
    IsExtEquivFor.{t'} F' (gluing.{w'} (G := G) T ψ) := by
  refine (isExtEquivFor_iff _).2 fun n ↦ ?_
  have h₁ := (isExtComparisonBijective_pointsSum.{t, t'} T β _ hpt).bijective n
  have h₂ := (isExtComparisonBijective_pointsSum.{t, t'} T β _ hdisc).bijective n
  -- Restricting along `T` turns precomposition with the gluing morphism of `𝟭 _` into
  -- precomposition with the gluing morphism along `T`.
  have hsq : ⇑((Ext.mk₀ (gluing.{w'} (G := G) T ψ)).precomp F' (zero_add n)) ∘
      ⇑(Functor.extComparison.{t, t'} T β
        (Functor.freeComparisonMap T (pointsSumComparison.{w'} T fun b ↦ ψ.obj (twoDiscs R G b)))
          n) =
      ⇑(Functor.extComparison.{t, t'} T β
        (Functor.freeComparisonMap T
          (pointsSumComparison.{w'} T fun b ↦ ψ.obj (torusOrPoint R G b))) n) ∘
        ⇑((Ext.mk₀ (gluing.{w'} (G := G) (𝟭 _) ψ)).precomp F (zero_add n)) :=
    funext fun x ↦ Functor.mk₀_comp_extComparison T β
      (gluing_comp_freeComparisonMap T ψ) x
  refine (Function.Bijective.of_comp_iff _ h₂).mp ?_
  rw [hsq]
  exact h₁.comp (h₀.bijective n)

end CategoryTheory.LaurentLine

namespace CategoryTheory.LaurentLine

variable {R : Type w} [CommRing R] {G : Type w} [AddCommGroup G] [LinearOrder G]
  [IsOrderedAddMonoid G]

/-- An additive functor `U` of `R`-modules turns two maps `f b : Y ⟶ P b` exhibiting `Y` as the
product of `P false` and `P true` into two maps exhibiting `U Y` as the product of their images:
`U` preserves binary products (`Functor.bijective_pi_prod_map_of_bijective`). -/
private theorem bijective_map_of_bijective_prod (U : ModuleCat.{w} R ⥤ AddCommGrpCat.{w'})
    [U.Additive] {Y : ModuleCat.{w} R} {P : Bool → ModuleCat.{w} R} (f : ∀ b, Y ⟶ P b)
    (hf : Function.Bijective fun y ↦ (f false y, f true y)) :
    Function.Bijective fun (x : U.obj Y) b ↦ U.map (f b) x := by
  have h := (U ⋙ forget AddCommGrpCat.{w'}).bijective_pi_prod_map_of_bijective
    (F := forget (ModuleCat.{w} R)) (f := f false) (g := f true) hf
  let e : (∀ b, U.obj (P b)) ≃ U.obj (P false) × U.obj (P true) :=
    { toFun y := (y false, y true)
      invFun z
        | false => z.1
        | true => z.2
      left_inv y := funext fun b ↦ by cases b <;> rfl
      right_inv _ := rfl }
  exact (e.bijective.of_comp_iff' _).mp h

/-- **The degree-zero gluing map for coefficients coming from modules.** For an additive functor
`U` of `R`-modules, `gluingValueMap` of the composite of the forgetful functor to modules with `U`
is bijective: it is `U` applied to the Laurent gluing equivalence `R[G₊] × R[G₊] ≃ R × R[G]`. -/
theorem bijective_gluingValueMap_forget₂_comp (U : ModuleCat.{w} R ⥤ AddCommGrpCat.{w'})
    [U.Additive] :
    Function.Bijective (gluingValueMap (G := G) (forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R) ⋙
      forget₂ (AlgCat.{w} R) (ModuleCat.{w} R) ⋙ U) (𝟭 _)) := by
  let L := forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R) ⋙ forget₂ (AlgCat.{w} R) (ModuleCat.{w} R)
  let D := AddMonoidAlgebra R (AddSubmonoid.nonneg G)
  let Y := ModuleCat.of R (D × D)
  let π : ∀ b, Y ⟶ L.obj (twoDiscs R G b)
    | false => ModuleCat.ofHom (LinearMap.fst R D D)
    | true => ModuleCat.ofHom (LinearMap.snd R D D)
  let g : ∀ b, Y ⟶ L.obj (torusOrPoint R G b)
    | false => π false ≫ L.map (evalZero R G (CommAlgCat.of R R))
    | true => π false ≫ L.map (discToTorus R G (-(AddSubmonoid.nonneg G).subtype)) -
        π true ≫ L.map (discToTorus R G (AddSubmonoid.nonneg G).subtype)
  have hπ₀ (y : Y) : π false y = y.1 := by
    simp only [π, ModuleCat.hom_ofHom]
    exact LinearMap.fst_apply R D D y
  have hπ₁ (y : Y) : π true y = y.2 := by
    simp only [π, ModuleCat.hom_ofHom]
    exact LinearMap.snd_apply R D D y
  have hπ : Function.Bijective fun (x : U.obj Y) b ↦ U.map (π b) x :=
    bijective_map_of_bijective_prod U π
      (by simpa only [hπ₀, hπ₁, Prod.mk.eta, Function.id_def] using Function.bijective_id)
  have hg : Function.Bijective fun (x : U.obj Y) b ↦ U.map (g b) x := by
    refine bijective_map_of_bijective_prod U g ?_
    have hfun : (fun y : Y ↦ (g false y, g true y)) =
        fun y ↦ AddMonoidAlgebra.laurentGluing G R y := by
      funext y
      rw [AddMonoidAlgebra.laurentGluing_apply]
      refine Prod.ext ?_ ?_
      · simp only [g, L, ModuleCat.hom_comp, LinearMap.comp_apply, hπ₀]
        simp [AddMonoidAlgebra.evalZeroNonneg_apply]
      · simp only [g, L, ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.sub_apply,
          LinearMap.comp_apply, hπ₀, hπ₁]
        simp [AddMonoidAlgebra.mapDomainAlgHom_apply]
    rw [hfun]
    exact (AddMonoidAlgebra.laurentGluing G R).bijective
  have hVπ : gluingValueMap (G := G) (L ⋙ U) (𝟭 _) ∘ (fun (x : U.obj Y) b ↦ U.map (π b) x) =
      fun x b ↦ U.map (g b) x := by
    funext x b
    cases b
    · rw [Function.comp_apply, gluingValueMap_false]
      simp only [g, Functor.comp_map, Functor.id_map, U.map_comp, ConcreteCategory.comp_apply]
    · rw [Function.comp_apply, gluingValueMap_true]
      simp only [g, Functor.comp_map, Functor.id_map, U.map_sub, U.map_comp, AddCommGrpCat.hom_sub,
        sub_apply, ConcreteCategory.comp_apply]
  have key : Function.Bijective
      (gluingValueMap (G := G) (L ⋙ U) (𝟭 _) ∘ fun (x : U.obj Y) b ↦ U.map (π b) x) := by
    rw [hVπ]
    exact hg
  exact (Function.Bijective.of_comp_iff _ hπ).mp key

/-- **The degree-zero gluing map for coefficients coming from modules.** If `ψ ⋙ F` is isomorphic
to an additive functor `U` of the underlying `R`-module, then `gluingValueMap F ψ` is bijective. -/
theorem bijective_gluingValueMap_of_iso (F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{w'})
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (U : ModuleCat.{w} R ⥤ AddCommGrpCat.{w'})
    [U.Additive]
    (e : ψ ⋙ F ≅ forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R) ⋙
      forget₂ (AlgCat.{w} R) (ModuleCat.{w} R) ⋙ U) :
    Function.Bijective (gluingValueMap (G := G) F ψ) := by
  -- `e` identifies the value map of `F` and `ψ` with that of `forget₂ ⋙ forget₂ ⋙ U` and `𝟭 _`.
  have heq : (fun y b ↦ e.hom.app (torusOrPoint R G b) (y b)) ∘ gluingValueMap (G := G) F ψ =
      gluingValueMap (G := G) (forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R) ⋙
        forget₂ (AlgCat.{w} R) (ModuleCat.{w} R) ⋙ U) (𝟭 _) ∘
        fun x b ↦ e.hom.app (twoDiscs R G b) (x b) := by
    funext x b
    cases b
    · rw [Function.comp_apply, Function.comp_apply, gluingValueMap_false, gluingValueMap_false]
      exact NatTrans.naturality_apply e.hom _ (x false)
    · rw [Function.comp_apply, Function.comp_apply, gluingValueMap_true, gluingValueMap_true,
        map_sub]
      exact congrArg₂ (· - ·) (NatTrans.naturality_apply e.hom _ (x false))
        (NatTrans.naturality_apply e.hom _ (x true))
  have hW (B : Bool → CommAlgCat.{w} R) :
      Function.Bijective fun (x : ∀ b, F.obj (ψ.obj (B b))) b ↦ e.hom.app (B b) (x b) :=
    Function.Bijective.piMap fun b ↦
      (ConcreteCategory.isIso_iff_bijective (e.hom.app (B b))).mp inferInstance
  refine (Function.Bijective.of_comp_iff' (hW _) _).mp ?_
  rw [heq]
  exact (bijective_gluingValueMap_forget₂_comp U).comp (hW _)

/-- **The gluing equivalence for coefficients coming from modules.** If `ψ ⋙ F` is isomorphic to an
additive functor of the underlying `R`-module, then the gluing morphism of `𝟭 _` is an
`Ext`-equivalence for `F`. -/
theorem isExtEquivFor_gluing_id_of_iso
    [HasExt.{t} (CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})]
    [EnoughInjectives (CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})]
    (F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'}) (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R)
    (U : ModuleCat.{w} R ⥤ AddCommGrpCat.{max w w'}) [U.Additive]
    (e : ψ ⋙ F ≅ forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R) ⋙
      forget₂ (AlgCat.{w} R) (ModuleCat.{w} R) ⋙ U) :
    IsExtEquivFor.{t} F (gluing.{w'} (G := G) (𝟭 _) ψ) :=
  (isExtEquivFor_gluing_id_iff F ψ).2 (bijective_gluingValueMap_of_iso F ψ U e)

/-- **The gluing equivalence along `T`.** Let `F` be a coefficient functor on `R`-algebras such
that `ψ ⋙ F` is an additive functor of the underlying `R`-module, and let `β : T ⋙ F ⟶ F'`. If
the comparison `(T, β)` is bijective for the functors of points of the algebras
`ψ (torusOrPoint R G b)` and `ψ (twoDiscs R G b)`, then the gluing morphism along `T` is an
`Ext`-equivalence for `F'`. With `β = 𝟙 _` this is the case `F' = T ⋙ F`. -/
theorem isExtEquivFor_gluing_of_iso {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    [HasExt.{t} (CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})]
    [HasExt.{t'} (C ⥤ AddCommGrpCat.{max w w'})]
    [EnoughInjectives (CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'})]
    [EnoughInjectives (C ⥤ AddCommGrpCat.{max w w'})]
    (F : CommAlgCat.{w} R ⥤ AddCommGrpCat.{max w w'}) (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R)
    (U : ModuleCat.{w} R ⥤ AddCommGrpCat.{max w w'}) [U.Additive]
    (e : ψ ⋙ F ≅ forget₂ (CommAlgCat.{w} R) (AlgCat.{w} R) ⋙
      forget₂ (AlgCat.{w} R) (ModuleCat.{w} R) ⋙ U)
    {F' : C ⥤ AddCommGrpCat.{max w w'}} (β : T ⋙ F ⟶ F')
    (hpt : ∀ b, Functor.IsExtComparisonBijective.{t, t'} T β
      (Functor.freeComparisonMap T
        (𝟙 (T ⋙ uliftCoyoneda.{w'}.obj (Opposite.op (ψ.obj (torusOrPoint R G b)))))))
    (hdisc : ∀ b, Functor.IsExtComparisonBijective.{t, t'} T β
      (Functor.freeComparisonMap T
        (𝟙 (T ⋙ uliftCoyoneda.{w'}.obj (Opposite.op (ψ.obj (twoDiscs R G b))))))) :
    IsExtEquivFor.{t'} F' (gluing.{w'} (G := G) T ψ) :=
  isExtEquivFor_gluing_of_isExtComparisonBijective.{t, t'} T ψ β
    (isExtEquivFor_gluing_id_of_iso.{t} F ψ U e) hpt hdisc

end CategoryTheory.LaurentLine
