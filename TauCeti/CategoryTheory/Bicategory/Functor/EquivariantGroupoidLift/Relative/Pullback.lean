/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Relative.Basic

/-!
# Restricting relative equivariant lifts to fewer coefficients

Let `K : A' ⥤ A` be a functor, for instance the inclusion of a full subcategory of coefficient
algebras such as those whose maximal ideal has a given power equal to zero. A relative equivariant
lift over `A` restricts along `K` to one over `A'`: its joint pseudofunctor is pulled back along the
induced functor of total index categories. The restricted lift has the same transport functors,
over `K R` for `R : A'`, so restriction preserves linearity.

## Main declarations

* `TauCeti.relativeParametersPre`, `TauCeti.prescribedParametersPre`: the functors induced by `K` on
  the index categories;
* `TauCeti.RelativeEquivariantLift.pullback`: the restriction of a relative lift along `K`;
* `TauCeti.RelativeEquivariantLift.pullback_lift_transport`: its transport functors;
* `TauCeti.RelativeEquivariantLift.prescribedBaseChange_prescribedParametersPre_comp`,
  `TauCeti.RelativeEquivariantLift.pullback_totalMapIso`: its base change functors, and their
  comparison with the total pseudofunctor.

## References

* Edward Frenkel,
  [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  Cambridge Studies in Advanced Mathematics 103 (2007), §1.3 and §10.
-/

public section

universe v₂ w₂ u₂ v₁ u₁ v' u' v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti

variable {A : Type u} [Category.{v} A] {A' : Type u'} [Category.{v'} A']
  {Γ : A ⥤ Cat.{v₁, u₁}} {H : A ⥤ MonCat.{u₂}} (K : A' ⥤ A)

/-- The functor of total index categories induced by a functor `K` of coefficient categories. -/
-- The body is exposed so that the objects of the pulled back pseudofunctors unfold.
@[expose] def relativeParametersPre :
    RelativeParameters (K ⋙ Γ) (K ⋙ H) ⥤ RelativeParameters Γ H :=
  Grothendieck.pre (equivariantParameters Γ H) K

@[simp]
theorem relativeParametersPre_obj (X : RelativeParameters (K ⋙ Γ) (K ⋙ H)) :
    (relativeParametersPre (Γ := Γ) (H := H) K).obj X = ⟨K.obj X.base, X.fiber⟩ :=
  rfl

@[simp]
theorem relativeParametersPre_map {X Y : RelativeParameters (K ⋙ Γ) (K ⋙ H)} (φ : X ⟶ Y) :
    (relativeParametersPre (Γ := Γ) (H := H) K).map φ = ⟨K.map φ.base, φ.fiber⟩ :=
  rfl

/-- The functor induced by `K` preserves the arrows with trivial component in the parameter
categories. -/
theorem parameterTrivial_relativeParametersPre_map {X Y : RelativeParameters (K ⋙ Γ) (K ⋙ H)}
    {φ : X ⟶ Y} (hφ : parameterTrivial (K ⋙ Γ) (K ⋙ H) φ) :
    parameterTrivial Γ H ((relativeParametersPre K).map φ) := by
  rw [parameterTrivial_iff] at hφ ⊢
  -- `relativeParametersPre K` keeps the fibre component of `φ`, and `(K ⋙ Γ).map φ.base` is
  -- `Γ.map (K.map φ.base)` by definition, so the two conditions are the same.
  exact hφ

/-- The functor of prescribed index categories induced by a functor `K` of coefficient
categories. -/
-- The body is exposed so that the objects of the pulled back pseudofunctors unfold.
@[expose] def prescribedParametersPre :
    PrescribedParameters (K ⋙ Γ) (K ⋙ H) ⥤ PrescribedParameters Γ H where
  obj X := ⟨(relativeParametersPre K).obj X.obj⟩
  map φ := ⟨(relativeParametersPre K).map φ.hom,
    parameterTrivial_relativeParametersPre_map K φ.property⟩
  map_id X := WideSubcategory.hom_ext _ ((relativeParametersPre K).map_id X.obj)
  map_comp φ ψ := WideSubcategory.hom_ext _ ((relativeParametersPre K).map_comp φ.hom ψ.hom)

@[simp]
theorem prescribedParametersPre_obj (X : PrescribedParameters (K ⋙ Γ) (K ⋙ H)) :
    (prescribedParametersPre (Γ := Γ) (H := H) K).obj X = ⟨(relativeParametersPre K).obj X.obj⟩ :=
  rfl

@[simp]
theorem prescribedParametersPre_map_hom {X Y : PrescribedParameters (K ⋙ Γ) (K ⋙ H)}
    (φ : X ⟶ Y) :
    ((prescribedParametersPre (Γ := Γ) (H := H) K).map φ).hom =
      (relativeParametersPre K).map φ.hom :=
  rfl

/-- The two induced functors agree on the prescribed arrows. -/
theorem prescribedParametersPre_comp_wideSubcategoryInclusion :
    prescribedParametersPre (Γ := Γ) (H := H) K ⋙ wideSubcategoryInclusion _ =
      wideSubcategoryInclusion _ ⋙ relativeParametersPre K :=
  rfl

/-- The functor induced by `K` sends the transport arrow over `u` to that over `K u`. -/
@[simp]
theorem prescribedParametersPre_map_prescribedTransport {R S : A'} (u : R ⟶ S)
    {p : Γ.obj (K.obj R)} {q : Γ.obj (K.obj S)}
    (h : (Γ.map (K.map u)).toFunctor.obj p = q) :
    (prescribedParametersPre K).map (prescribedTransport (Γ := K ⋙ Γ) (H := K ⋙ H) u h) =
      prescribedTransport (Γ := Γ) (H := H) (K.map u) h :=
  -- Both arrows are the pair of `K.map u` and an `eqToHom` in the fibre.
  rfl

/-- The functor induced by `K` sends the inclusion of the parameter category over `R : A'` to that
of the parameter category over `K R`. -/
theorem relativeParametersPre_map_parameterInclusion_map (R : A') {p q : Γ.obj (K.obj R)}
    (g : p ⟶ q) :
    (relativeParametersPre K).map
        ((parameterInclusion (Γ := K ⋙ Γ) (H := K ⋙ H) R).map g) =
      (parameterInclusion (Γ := Γ) (H := H) (K.obj R)).map g :=
  -- The base components are `K.map (𝟙 R)` and `𝟙 (K.obj R)`, and the fibre components are `g`
  -- preceded by `eqToHom`s.
  Grothendieck.ext _ _ (K.map_id R) (eqToHom_trans_assoc _ _ _)

namespace RelativeEquivariantLift

variable {P : LocallyDiscrete (PrescribedParameters Γ H) ⥤ᵖ Cat.{v₂, w₂}}
  (L : RelativeEquivariantLift P)

/-- The restriction of a relative lift along a functor `K` of coefficient categories. -/
-- The body is exposed because the types of `pullback_comparison_naturality` and
-- `pullback_fiberEquivalence` need `(L.pullback K).joint` and its comparison to unfold.
@[expose] noncomputable def pullback :
    RelativeEquivariantLift ((prescribedParametersPre K).toPseudofunctor.comp P) where
  joint := (relativeParametersPre K).toPseudofunctor.comp L.joint
  -- The two iterated pullbacks are pullbacks along the same functor, by
  -- `prescribedParametersPre_comp_wideSubcategoryInclusion`.
  comparison :=
    Pseudofunctor.pullbackCompInv (wideSubcategoryInclusion _) (relativeParametersPre K) L.joint ≫
      Pseudofunctor.pullbackCompHom (prescribedParametersPre K) (wideSubcategoryInclusion _)
          L.joint ≫
        (prescribedParametersPre K).toPseudofunctor.whiskerLeft L.comparison
  -- The first two transformations have identity components, so the components of the composite are
  -- those of `L.comparison`, by definition of the composition in `Cat`.
  isEquivalence_comparison X :=
    L.isEquivalence_comparison ⟨(prescribedParametersPre K).obj X.as⟩

@[simp]
theorem pullback_joint :
    (L.pullback K).joint = (relativeParametersPre K).toPseudofunctor.comp L.joint :=
  rfl

/-- The naturality isomorphisms of the comparison of the restriction are those of `L`. -/
@[simp]
theorem pullback_comparison_naturality {X Y : PrescribedParameters (K ⋙ Γ) (K ⋙ H)}
    (φ : X ⟶ Y) :
    (L.pullback K).comparison.naturality φ.toLoc =
      L.comparison.naturality ((prescribedParametersPre K).map φ).toLoc :=
  -- Both transformations in front of the restriction of `L.comparison` have identity components.
  -- The arguments are given because finding them by unification is slow.
  (Pseudofunctor.pullbackCompInv_comp_naturality (wideSubcategoryInclusion _)
    (relativeParametersPre K) L.joint
    (Pseudofunctor.pullbackCompHom (prescribedParametersPre K) (wideSubcategoryInclusion _)
      L.joint ≫ (prescribedParametersPre K).toPseudofunctor.whiskerLeft L.comparison)
    φ.toLoc).trans
    (Pseudofunctor.pullbackCompHom_comp_naturality (prescribedParametersPre K)
      (wideSubcategoryInclusion _) L.joint
      ((prescribedParametersPre K).toPseudofunctor.whiskerLeft L.comparison) φ.toLoc)

@[simp]
theorem pullback_fiberEquivalence (X : RelativeParameters (K ⋙ Γ) (K ⋙ H)) :
    (L.pullback K).fiberEquivalence X = L.fiberEquivalence ((relativeParametersPre K).obj X) :=
  rfl

/-- The total pseudofunctor of the restriction has the functors of that of `L`. -/
@[simp]
theorem pullback_total_map {X Y : RelativeParameters (K ⋙ Γ) (K ⋙ H)} (φ : X ⟶ Y) :
    (L.pullback K).total.map φ.toLoc = L.total.map ((relativeParametersPre K).map φ).toLoc :=
  rfl

/-- Over `R : A'`, the transport functors of the restriction are those of `L` over `K R`. -/
@[simp]
theorem pullback_lift_transport (R : A') {p q : Γ.obj (K.obj R)} (g : p ⟶ q) :
    ((L.pullback K).lift R).transport g = (L.lift (K.obj R)).transport g :=
  -- Both sides are values of `L.total`, by `lift_transport` and `pullback_total_map`, so it is
  -- enough to compare the index arrows.
  congrArg (fun φ : (parameterInclusion (Γ := Γ) (H := H) (K.obj R)).obj p ⟶
      (parameterInclusion (K.obj R)).obj q ↦ (L.total.map φ.toLoc).toFunctor)
    (relativeParametersPre_map_parameterInclusion_map K R g)

/-- The base change functors prescribed by the restriction of `P` along `u` are those prescribed by
`P` along `K u`. -/
theorem prescribedBaseChange_prescribedParametersPre_comp {R S : A'} (u : R ⟶ S)
    {p : Γ.obj (K.obj R)} {q : Γ.obj (K.obj S)}
    (h : (Γ.map (K.map u)).toFunctor.obj p = q) :
    prescribedBaseChange (Γ := K ⋙ Γ) (H := K ⋙ H)
        ((prescribedParametersPre K).toPseudofunctor.comp P) u h =
      prescribedBaseChange P (K.map u) h :=
  rfl

/-- The comparison of the total pseudofunctor of the restriction with the prescribed functors is
that of `L`. -/
@[simp]
theorem pullback_totalMapIso {X Y : PrescribedParameters (K ⋙ Γ) (K ⋙ H)} (φ : X ⟶ Y) :
    (L.pullback K).totalMapIso φ = L.totalMapIso ((prescribedParametersPre K).map φ) := by
  ext M
  refine ((L.pullback K).totalMapIso_hom_app φ M).trans (Eq.trans ?_
    (L.totalMapIso_hom_app ((prescribedParametersPre K).map φ) M).symm)
  rw [pullback_comparison_naturality]
  -- The fibre comparisons on the two sides are the same, by `pullback_fiberEquivalence`.
  rfl

variable (k : A → Type*) [∀ R, Semiring (k R)]
  [∀ R p, Preadditive (EquivariantGroupoidLift.fiber (prescribedAction P R) p)]
  [∀ R p, CategoryTheory.Linear (k R) (EquivariantGroupoidLift.fiber (prescribedAction P R) p)]

/-- The categories prescribed by the restriction of `P` along `K` are categories prescribed by `P`,
with the same preadditive structure. -/
instance preadditiveFiberPullback (R : A') (p : (K ⋙ Γ).obj R) :
    Preadditive (EquivariantGroupoidLift.fiber
      (prescribedAction ((prescribedParametersPre K).toPseudofunctor.comp P) R) p) :=
  inferInstanceAs (Preadditive (EquivariantGroupoidLift.fiber (prescribedAction P (K.obj R)) p))

/-- The categories prescribed by the restriction of `P` along `K` are categories prescribed by `P`,
with the same linear structure. -/
instance linearFiberPullback (R : A') (p : (K ⋙ Γ).obj R) :
    CategoryTheory.Linear (k (K.obj R)) (EquivariantGroupoidLift.fiber
      (prescribedAction ((prescribedParametersPre K).toPseudofunctor.comp P) R) p) :=
  inferInstanceAs (CategoryTheory.Linear (k (K.obj R))
    (EquivariantGroupoidLift.fiber (prescribedAction P (K.obj R)) p))

/-- Restriction along a functor of coefficient categories preserves linearity. -/
instance isLinear_pullback [L.IsLinear k] : (L.pullback K).IsLinear (fun R ↦ k (K.obj R)) where
  isLinear_lift R := ⟨fun g ↦ by
    rw [pullback_lift_transport]
    exact (IsLinear.isLinear_lift (k := k) (L := L) (K.obj R)).linear_transport g⟩

end RelativeEquivariantLift

end TauCeti
