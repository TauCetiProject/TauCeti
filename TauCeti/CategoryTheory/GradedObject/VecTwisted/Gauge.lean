/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted
public import TauCeti.CategoryTheory.GradedObject.Twisted.Equivalence

/-!
# Gauge equivalences of pointed graded categories

A normalized two-cochain relating two associator cocycles induces a strong monoidal equivalence
between their categories of finitely supported graded modules with finite projective components.
Both directions are linear over the coefficient ring.
The underlying graded modules and maps are unchanged; the tensorator acts on the summand of
bidegree `(i, j)` by the gauge scalar. Thus this construction applies over any commutative ring,
without finiteness of the grading monoid.

The construction restricts `TwistingCocycle.Gauge.equivalence` from unrestricted graded objects.
Normalized one-cochains give monoidal natural isomorphisms between the resulting gauge functors.
In particular it retains the explicit tensorator, rather than only asserting existence of an
abstract monoidal equivalence.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.6.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.VecTwisted

variable {R G : Type u} [CommRing R] [Monoid G]
  {c d : GradedObject.TwistingCocycle (Additive G) R}

/-- The change-of-associator functor on finite projective graded modules. It preserves the
underlying graded module, and hence its support and all its homogeneous components. -/
-- Expose the identity carrier so the scalar tensorator has its concrete graded source and target.
@[expose]
def gaugeFunctor (_g : GradedObject.TwistingCocycle.Gauge c d) :
    VecTwisted R G c ⥤ VecTwisted R G d where
  obj X := ⟨X.obj, (objects_iff d X.obj).mpr ((objects_iff c X.obj).mp X.property)⟩
  map f := ObjectProperty.homMk f.hom

/-- Changing the associator leaves the underlying graded module unchanged. -/
@[simp]
theorem gaugeFunctor_obj_obj (g : GradedObject.TwistingCocycle.Gauge c d)
    (X : VecTwisted R G c) : ((gaugeFunctor g).obj X).obj = X.obj := (rfl)

/-- Changing the associator leaves every graded morphism unchanged. -/
@[simp]
theorem gaugeFunctor_map_hom (g : GradedObject.TwistingCocycle.Gauge c d)
    {X Y : VecTwisted R G c} (f : X ⟶ Y) : ((gaugeFunctor g).map f).hom = f.hom := (rfl)

/-- The change-of-associator functor preserves addition of graded morphisms. -/
instance gaugeFunctorAdditive (g : GradedObject.TwistingCocycle.Gauge c d) :
    (gaugeFunctor g).Additive where
  map_add := rfl

/-- The change-of-associator functor is linear over the coefficient ring. -/
instance gaugeFunctorLinear (g : GradedObject.TwistingCocycle.Gauge c d) :
    (gaugeFunctor g).Linear R where
  map_smul _ _ := rfl

/-- The equivalence of pointed graded categories associated to a normalized gauge cochain. -/
def gaugeEquivalence (g : GradedObject.TwistingCocycle.Gauge c d) :
    VecTwisted R G c ≌ VecTwisted R G d where
  functor := gaugeFunctor g
  inverse := gaugeFunctor g.symm
  unitIso := NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (Iso.refl X.obj))
  counitIso := NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (Iso.refl X.obj))

/-- The forward functor uses the given gauge. -/
@[simp]
theorem gaugeEquivalence_functor (g : GradedObject.TwistingCocycle.Gauge c d) :
    (gaugeEquivalence g).functor = gaugeFunctor g := (rfl)

/-- The inverse functor uses the inverse cochain. -/
@[simp]
theorem gaugeEquivalence_inverse (g : GradedObject.TwistingCocycle.Gauge c d) :
    (gaugeEquivalence g).inverse = gaugeFunctor g.symm := (rfl)

/-- The forward functor of the gauge equivalence preserves addition. -/
instance gaugeEquivalenceFunctorAdditive (g : GradedObject.TwistingCocycle.Gauge c d) :
    (gaugeEquivalence g).functor.Additive :=
  inferInstanceAs (gaugeFunctor g).Additive

/-- The forward functor of the gauge equivalence is linear. -/
instance gaugeEquivalenceFunctorLinear (g : GradedObject.TwistingCocycle.Gauge c d) :
    (gaugeEquivalence g).functor.Linear R :=
  inferInstanceAs (Functor.Linear R (gaugeFunctor g))

/-- The gauge equivalence's unit is the identity on the underlying graded module. -/
@[simp]
theorem gaugeEquivalence_unitIso_hom_app_hom (g : GradedObject.TwistingCocycle.Gauge c d)
    (X : VecTwisted R G c) : ((gaugeEquivalence g).unitIso.hom.app X).hom =
      eqToHom (by simp) := (rfl)

/-- The inverse unit is the identity on the underlying graded module. -/
@[simp]
theorem gaugeEquivalence_unitIso_inv_app_hom (g : GradedObject.TwistingCocycle.Gauge c d)
    (X : VecTwisted R G c) : ((gaugeEquivalence g).unitIso.inv.app X).hom =
      eqToHom (by simp) := (rfl)

/-- The gauge equivalence's counit is the identity on the underlying graded module. -/
@[simp]
theorem gaugeEquivalence_counitIso_hom_app_hom (g : GradedObject.TwistingCocycle.Gauge c d)
    (X : VecTwisted R G d) : ((gaugeEquivalence g).counitIso.hom.app X).hom =
      eqToHom (by simp) := (rfl)

/-- The inverse counit is the identity on the underlying graded module. -/
@[simp]
theorem gaugeEquivalence_counitIso_inv_app_hom (g : GradedObject.TwistingCocycle.Gauge c d)
    (X : VecTwisted R G d) : ((gaugeEquivalence g).counitIso.inv.app X).hom =
      eqToHom (by simp) := (rfl)

/-- A one-cochain acts degreewise as a natural isomorphism between gauge functors. A normalized
coboundary comparison makes it monoidal, as proved in `gaugeNatIso_isMonoidal`. -/
def gaugeNatIso (g h : GradedObject.TwistingCocycle.Gauge c d) (t : Additive G → Rˣ) :
    gaugeFunctor g ≅ gaugeFunctor h :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _
    (CategoryTheory.GradedObject.isoMk X.obj X.obj fun n ↦
      { hom := (t n : R) • 𝟙 (X.obj n)
        inv := (((t n)⁻¹ : Rˣ) : R) • 𝟙 (X.obj n)
        hom_inv_id := by simp [Linear.comp_smul, smul_smul, ← Units.val_mul]
        inv_hom_id := by simp [Linear.comp_smul, smul_smul, ← Units.val_mul] }))
    (by
      intro X Y f
      apply ObjectProperty.hom_ext
      apply CategoryTheory.GradedObject.hom_ext
      intro n
      -- Unwrap the two gauge functors and the componentwise graded composition.
      change f.hom n ≫ ((t n : R) • 𝟙 (Y.obj n)) =
        ((t n : R) • 𝟙 (X.obj n)) ≫ f.hom n
      simp)

/-- The natural gauge comparison multiplies the degree `n` component by the one-cochain. -/
@[simp]
theorem gaugeNatIso_hom_app_hom (g h : GradedObject.TwistingCocycle.Gauge c d)
    (t : Additive G → Rˣ) (X : VecTwisted R G c) (n : Additive G) :
    ((gaugeNatIso g h t).hom.app X).hom n = (t n : R) • 𝟙 (X.obj n) := (rfl)

/-- The inverse natural gauge comparison uses inverse one-cochain scalars. -/
@[simp]
theorem gaugeNatIso_inv_app_hom (g h : GradedObject.TwistingCocycle.Gauge c d)
    (t : Additive G → Rˣ) (X : VecTwisted R G c) (n : Additive G) :
    ((gaugeNatIso g h t).inv.app X).hom n = (((t n)⁻¹ : Rˣ) : R) • 𝟙 (X.obj n) := (rfl)

variable [DecidableEq G]

/-- The scalar tensorator restricts to finite projective graded modules. -/
instance gaugeFunctorMonoidal (g : GradedObject.TwistingCocycle.Gauge c d) :
    (gaugeFunctor g).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := ObjectProperty.isoMk _ (Functor.Monoidal.εIso (g.functor (ModuleCat R)))
    μIso X Y := ObjectProperty.isoMk _
      (Functor.Monoidal.μIso (g.functor (ModuleCat R)) X.obj Y.obj)
    μIso_hom_natural_left f Z := by
      apply ObjectProperty.hom_ext
      exact Functor.LaxMonoidal.μ_natural_left (F := g.functor (ModuleCat R)) f.hom Z.obj
    μIso_hom_natural_right Z f := by
      apply ObjectProperty.hom_ext
      exact Functor.LaxMonoidal.μ_natural_right (F := g.functor (ModuleCat R)) Z.obj f.hom
    associativity X Y Z := by
      apply ObjectProperty.hom_ext
      exact Functor.LaxMonoidal.associativity (F := g.functor (ModuleCat R)) X.obj Y.obj Z.obj
    left_unitality X := by
      apply ObjectProperty.hom_ext
      exact Functor.LaxMonoidal.left_unitality (F := g.functor (ModuleCat R)) X.obj
    right_unitality X := by
      apply ObjectProperty.hom_ext
      exact Functor.LaxMonoidal.right_unitality (F := g.functor (ModuleCat R)) X.obj }

/-- The unit comparison of a gauge functor is the identity on the underlying graded unit. -/
@[simp]
theorem gaugeFunctor_ε_hom (g : GradedObject.TwistingCocycle.Gauge c d) :
    (Functor.LaxMonoidal.ε (gaugeFunctor g)).hom = 𝟙 _ := (rfl)

/-- The inverse unit comparison is the identity on the underlying graded unit. -/
@[simp]
theorem gaugeFunctor_η_hom (g : GradedObject.TwistingCocycle.Gauge c d) :
    (Functor.OplaxMonoidal.η (gaugeFunctor g)).hom = 𝟙 _ := (rfl)

/-- On underlying graded modules, the tensorator scales each homogeneous tensor summand by
its gauge scalar. -/
theorem gaugeFunctor_μ_hom (g : GradedObject.TwistingCocycle.Gauge c d)
    (X Y : VecTwisted R G c) :
    (Functor.LaxMonoidal.μ (gaugeFunctor g) X Y).hom =
      CategoryTheory.GradedObject.Monoidal.scaleTensorObj X.obj Y.obj
        (fun i j ↦ (g.u i j : R)) :=
  CategoryTheory.GradedObject.gaugeFunctor_μ X.obj Y.obj g

/-- The inverse tensorator scales each homogeneous tensor summand by the inverse gauge scalar. -/
theorem gaugeFunctor_δ_hom (g : GradedObject.TwistingCocycle.Gauge c d)
    (X Y : VecTwisted R G c) :
    (Functor.OplaxMonoidal.δ (gaugeFunctor g) X Y).hom =
      CategoryTheory.GradedObject.Monoidal.scaleTensorObj X.obj Y.obj
        (fun i j ↦ (((g.u i j)⁻¹ : Rˣ) : R)) :=
  CategoryTheory.GradedObject.gaugeFunctor_δ X.obj Y.obj g

/-- The gauge equivalence is strong monoidal in the forward direction. -/
instance gaugeEquivalenceFunctorMonoidal (g : GradedObject.TwistingCocycle.Gauge c d) :
    (gaugeEquivalence g).functor.Monoidal :=
  inferInstanceAs (gaugeFunctor g).Monoidal

/-- Its inverse is strong monoidal with the inverse cochain tensorator. -/
instance gaugeEquivalenceInverseMonoidal (g : GradedObject.TwistingCocycle.Gauge c d) :
    (gaugeEquivalence g).inverse.Monoidal :=
  inferInstanceAs (gaugeFunctor g.symm).Monoidal

/-- The identity unit and counit respect the two inverse gauge tensorators. -/
instance gaugeEquivalenceIsMonoidal (g : GradedObject.TwistingCocycle.Gauge c d) :
    (gaugeEquivalence g).IsMonoidal where
  leftAdjoint_ε := by
    -- The equivalence's unit is the identity, and its inverse functor is the inverse gauge.
    change Functor.LaxMonoidal.ε (gaugeFunctor g.symm) =
      ObjectProperty.homMk (𝟙 _) ≫ (gaugeFunctor g.symm).map
        (Functor.OplaxMonoidal.η (gaugeFunctor g))
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, gaugeFunctor_map_hom,
      gaugeFunctor_ε_hom, gaugeFunctor_η_hom]
    exact (Category.id_comp _).symm
  leftAdjoint_μ X Y := by
    -- Unwrap the identity unit and counit before comparing the two inverse tensorators.
    change Functor.LaxMonoidal.μ (gaugeFunctor g.symm) X Y =
      ObjectProperty.homMk (𝟙 _) ≫ (gaugeFunctor g.symm).map
        (Functor.OplaxMonoidal.δ (gaugeFunctor g) ((gaugeFunctor g.symm).obj X)
          ((gaugeFunctor g.symm).obj Y) ≫
            (ObjectProperty.homMk (𝟙 X.obj) ⊗ₘ ObjectProperty.homMk (𝟙 Y.obj)))
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, gaugeFunctor_map_hom,
      gaugeFunctor_μ_hom, gaugeFunctor_δ_hom]
    -- The tensor of identity morphisms in the full subcategory is the graded identity.
    change _ = 𝟙 _ ≫ (_ ≫ CategoryTheory.GradedObject.Monoidal.tensorHom (𝟙 X.obj) (𝟙 Y.obj))
    simp only [GradedObject.TwistingCocycle.Gauge.symm_u, Category.id_comp]
    exact ((congrArg (fun f ↦ CategoryTheory.GradedObject.Monoidal.scaleTensorObj X.obj Y.obj
      (fun i j ↦ (((g.u i j)⁻¹ : Rˣ) : R)) ≫ f)
      (CategoryTheory.GradedObject.Monoidal.id_tensorHom_id X.obj Y.obj)).trans
        (Category.comp_id _)).symm

/-- A normalized one-cochain relating the two tensorators gives a monoidal natural
isomorphism. The equation is `g(i,j) t(i+j) = t(i) t(j) h(i,j)`, fixing the coboundary
orientation independently of conventions for group cohomology. -/
theorem gaugeNatIso_isMonoidal (g h : GradedObject.TwistingCocycle.Gauge c d)
    (t : Additive G → Rˣ) (ht₀ : t 0 = 1)
    (ht : ∀ i j, g.u i j * t (i + j) = t i * t j * h.u i j) :
    NatTrans.IsMonoidal (gaugeNatIso g h t).hom where
  unit := by
    apply ObjectProperty.hom_ext
    apply CategoryTheory.GradedObject.hom_ext
    intro n
    -- Both unit comparison maps are identities; unwrap the graded composition.
    change 𝟙 _ ≫ ((t n : R) • 𝟙 ((𝟙_ (VecTwisted R G c)).obj n)) = 𝟙 _
    rw [Category.id_comp]
    by_cases hn : n = 0
    · subst n
      simp [ht₀]
    · exact (CategoryTheory.GradedObject.isInitialSingleObjApply 0
        (𝟙_ (ModuleCat R)) n hn).isZero.eq_of_src _ _
  tensor X Y := by
    apply ObjectProperty.hom_ext
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      gaugeFunctor_μ_hom, gaugeFunctor_μ_hom]
    -- The full subcategory's tensor map is the underlying graded tensor map.
    change _ = CategoryTheory.GradedObject.Monoidal.tensorHom
      ((gaugeNatIso g h t).hom.app X).hom ((gaugeNatIso g h t).hom.app Y).hom ≫ _
    have hs (Z : VecTwisted R G c) : ((gaugeNatIso g h t).hom.app Z).hom =
        (fun n ↦ (t n : R) • 𝟙 (Z.obj n)) :=
      funext (gaugeNatIso_hom_app_hom g h t Z)
    rw [hs, hs, hs]
    exact CategoryTheory.GradedObject.Monoidal.scaleTensorObj_comp_smul_id X.obj Y.obj
      (fun i j ↦ (g.u i j : R)) (fun i j ↦ (h.u i j : R)) (fun i ↦ (t i : R))
      (fun i j ↦ by simpa using congrArg (fun x : Rˣ ↦ (x : R)) (ht i j))

end TauCeti.VecTwisted
