/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Tower
public import TauCeti.Algebra.Category.ModuleCat.ConjLinearSpace
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Quaternion.ConjLinear
public import TauCeti.Algebra.Quaternion.LinearMap
public import TauCeti.CategoryTheory.Functor.LiftFaithful

/-!
# Complex spaces with a quaternionic structure

Restriction of scalars gives an equivalence between left Hamilton modules and complex spaces
with a conjugate-linear square root of minus the identity, in arbitrary dimension.
The category uses coalgebras for the conjugation twist with a prescribed real square.
The value one gives involutions and minus one gives quaternionic structures.

The fixed-space correspondence uses `TauCeti.Quaternion.conjLinearOfAction` and
`TauCeti.Quaternion.actionOfConjLinear`. The inverse on morphisms uses
`TauCeti.Quaternion.linearMapEquivCommuteJ`.

In the other direction `TauCeti.QuaternionicSpace.toHamiltonFunctor` extends the operator to a
Hamilton action on the same vectors and does not change the values of a morphism. It is the
lift `CategoryTheory.Functor.liftOfFaithful` of the identity along restriction of scalars.
-/

public noncomputable section

open CategoryTheory Quaternion TauCeti.Quaternion

universe u

namespace TauCeti

-- This abbreviation shares the induced category and all its morphism lemmas at square -1.
/-- A complex vector space with a quaternionic structure. -/
abbrev QuaternionicSpace := ConjLinearSpace (-1)

end TauCeti

open TauCeti TauCeti.ConjLinearSpace

local notation "𝐣" => (⟨0, 0, 1, 0⟩ : ℍ)

namespace ModuleCat

/-- The restricted action agrees with the action of the embedded complex scalar. -/
private theorem complex_smul (M : ModuleCat.{u} ℍ) (z : ℂ) (x : M) :
    -- The carrier annotation selects the restricted action before any rewrite can apply.
    (z : ℍ) • x = z • (show (ModuleCat.restrictScalars ofComplex.toRingHom).obj M from x) := by
  rw [restrictScalars.smul_def' ofComplex.toRingHom z x, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, coe_ofComplex]

/-- Restrict to the complex subfield and retain the second generator. -/
def restrictHamiltonObj (M : ModuleCat.{u} ℍ) : QuaternionicSpace.{u} :=
  letI := Module.compHom M ofComplex.toRingHom
  letI := Module.restrictScalars ℝ ℍ M
  letI := IsScalarTower.restrictScalars ℝ ℍ M
  letI := ofComplex.isScalarTower_compHom (M := M)
  let ρ : ℍ →ₐ[ℝ] Module.End ℝ M := Algebra.lsmul ℝ ℝ M
  have h : ρ.comp ofComplex = Algebra.lsmul ℝ ℝ M := (ρ.comp ofComplex).lsmul_compHom.symm
  have hj : (fun x : M ↦ 𝐣 • x) = ⇑(conjLinearOfAction ρ h) := by
    funext x
    rw [conjLinearOfAction_apply, Algebra.lsmul_apply]
  ⟨(ModuleCat.restrictScalars ofComplex.toRingHom).obj M, (conjLinearOfAction ρ h).copy _ hj, by
    rw [LinearMap.copy_eq]
    intro x
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using!
      conjLinearOfAction_conjLinearOfAction ρ h x⟩

/-- The underlying complex space is ordinary scalar restriction. -/
@[simp] theorem restrictHamiltonObj_space (M : ModuleCat.{u} ℍ) :
    M.restrictHamiltonObj.space = (ModuleCat.restrictScalars (ofComplex : ℂ →+* ℍ)).obj M := (rfl)

/-- The operator is multiplication by the second quaternion generator. -/
@[simp] theorem restrictHamiltonObj_j (M : ModuleCat.{u} ℍ) (x : M) :
    M.restrictHamiltonObj.j (eqToHom M.restrictHamiltonObj_space.symm x) =
      eqToHom M.restrictHamiltonObj_space.symm (𝐣 • x) := (rfl)

variable {M N : ModuleCat.{u} ℍ}

/-- The restricted linear map with source and target expressed through the lifted objects. -/
private def restrictedLinear (f : M ⟶ N) :
    M.restrictHamiltonObj.space ⟶ N.restrictHamiltonObj.space :=
  (restrictScalars ofComplex.toRingHom).map f

/-- The restricted morphism intertwines the second generators. -/
private theorem restrictedLinear_comm (f : M ⟶ N) (x : M.restrictHamiltonObj.space) :
    restrictedLinear f (M.restrictHamiltonObj.j x) =
      N.restrictHamiltonObj.j (restrictedLinear f x) := by
  -- The carrier annotation recovers the source module before evaluating its generator.
  have h := map_smul f.hom 𝐣 (show M from x)
  exact (congrArg (restrictedLinear f) (M.restrictHamiltonObj_j x)).trans
    (h.trans (N.restrictHamiltonObj_j (f x)).symm)

end ModuleCat

namespace TauCeti

open ModuleCat

/-- Restriction to complex scalars with the second generator as operator. -/
def restrictHamilton : ModuleCat.{u} ℍ ⥤ QuaternionicSpace.{u} where
  obj := restrictHamiltonObj
  map := fun {M N} f ↦ ConjLinearSpace.homMk
    (X := M.restrictHamiltonObj) (Y := N.restrictHamiltonObj)
    (restrictedLinear f) (restrictedLinear_comm f)
  map_id M := ConjLinearSpace.hom_ext (by
    rw [ConjLinearSpace.hom_homMk, ConjLinearSpace.hom_id]
    exact (restrictScalars ofComplex.toRingHom).map_id M)
  map_comp f g := ConjLinearSpace.hom_ext (by
    simp only [ConjLinearSpace.hom_comp, ConjLinearSpace.hom_homMk]
    exact (restrictScalars ofComplex.toRingHom).map_comp f g)

end TauCeti

namespace ModuleCat

variable {M N : ModuleCat.{u} ℍ}

/-- Restriction on objects retains the quaternionic operator. -/
@[simp] theorem restrictHamilton_obj (M : ModuleCat.{u} ℍ) :
    restrictHamilton.obj M = M.restrictHamiltonObj := (rfl)

/-- The carrier identification for the restriction functor. -/
theorem restrictHamilton_space (M : ModuleCat.{u} ℍ) :
    (restrictHamilton.obj M).space = (ModuleCat.restrictScalars (ofComplex : ℂ →+* ℍ)).obj M := by
  rw [restrictHamilton_obj, restrictHamiltonObj_space]

/-- Restricting a morphism preserves its values. -/
@[simp] theorem Hom.restrictHamilton_map_apply (f : M ⟶ N) (x : M) :
    ConjLinearSpace.hom (restrictHamilton.map f) (eqToHom M.restrictHamilton_space.symm x) =
      eqToHom N.restrictHamilton_space.symm (f x) := by
  have h := ConjLinearSpace.hom_homMk (X := M.restrictHamiltonObj) (Y := N.restrictHamiltonObj)
    (restrictedLinear f) (restrictedLinear_comm f)
  exact (ConcreteCategory.congr_hom h x).trans (restrictScalars.map_apply ofComplex.toRingHom f x)

/-- Hamilton-linear maps correspond to complex-linear maps between the restricted modules
that intertwine their quaternionic operators. -/
def restrictHamiltonHomEquiv (M N : ModuleCat.{u} ℍ) :
    (M ⟶ N) ≃ (restrictHamilton.obj M ⟶ restrictHamilton.obj N) :=
  letI := Module.compHom M ofComplex.toRingHom
  letI := Module.compHom N ofComplex.toRingHom
  let e := linearMapEquivCommuteJ (V := M) (W := N) (complex_smul M) (complex_smul N)
  let lift (f : restrictHamilton.obj M ⟶ restrictHamilton.obj N) :
      {g : M →ₗ[ℂ] N // ∀ x, g (𝐣 • x) = 𝐣 • g x} :=
    ⟨(ConjLinearSpace.hom f).hom, fun x ↦ by
      have h := ConjLinearSpace.comm f x
      exact (congrArg (ConjLinearSpace.hom f) (M.restrictHamiltonObj_j x).symm).trans
        (h.trans (N.restrictHamiltonObj_j (ConjLinearSpace.hom f x)))⟩
  { toFun := restrictHamilton.map
    invFun := fun f ↦ ofHom (e.symm (lift f))
    left_inv := fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      (linearMapEquivCommuteJ_symm_apply (complex_smul M) (complex_smul N)
        (lift (restrictHamilton.map f)) x).trans (Hom.restrictHamilton_map_apply f x))
    right_inv := fun f ↦ ConjLinearSpace.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦
      (Hom.restrictHamilton_map_apply (ofHom (e.symm (lift f))) x).trans
        (linearMapEquivCommuteJ_symm_apply (complex_smul M) (complex_smul N) (lift f) x))) }

/-- The forward hom equivalence is the restriction functor on morphisms. -/
@[simp] theorem restrictHamiltonHomEquiv_apply (M : ModuleCat.{u} ℍ) (f : M ⟶ N) :
    M.restrictHamiltonHomEquiv N f = restrictHamilton.map f := (rfl)

/-- The recovered Hamilton-linear map has the input morphism's values. -/
@[simp] theorem restrictHamiltonHomEquiv_symm_apply (M : ModuleCat.{u} ℍ)
    (f : restrictHamilton.obj M ⟶ restrictHamilton.obj N) (x : M) :
    eqToHom N.restrictHamilton_space.symm ((M.restrictHamiltonHomEquiv N).symm f x) =
      ConjLinearSpace.hom f (eqToHom M.restrictHamilton_space.symm x) := by
  have h := (M.restrictHamiltonHomEquiv N).apply_symm_apply f
  exact (Hom.restrictHamilton_map_apply ((M.restrictHamiltonHomEquiv N).symm f) x).symm.trans
    (congrArg (fun g ↦ ConjLinearSpace.hom g (eqToHom M.restrictHamilton_space.symm x)) h)

end ModuleCat

namespace TauCeti.QuaternionicSpace

open ModuleCat

variable (X : QuaternionicSpace.{u})

/-- At square minus one the scalar relation is negation. -/
private theorem square (x : X.space) : X.j (X.j x) = -x := by
  rw [X.j_sq, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

/-- Extend the operator to a left Hamilton action on the original vectors. -/
def toHamiltonModule : ModuleCat.{u} ℍ :=
  letI := Module.restrictScalars ℝ ℂ X.space
  letI := IsScalarTower.restrictScalars ℝ ℂ X.space
  letI := Module.compHom X.space (actionOfConjLinear X.j (square X)).toRingHom
  ModuleCat.of ℍ X.space

/-- Identify the original vectors with the vectors of the extended module. -/
def toHamilton : X.space ≃+ X.toHamiltonModule := AddEquiv.refl _

/-- On the original vectors the extended action has the usual two complex coefficients. -/
theorem smul_toHamilton (q : ℍ) (x : X.space) :
    q • X.toHamilton x =
      X.toHamilton ((⟨q.re, q.imI⟩ : ℂ) • x + (⟨q.imJ, q.imK⟩ : ℂ) • X.j x) := by
  let := Module.restrictScalars ℝ ℂ X.space
  let := IsScalarTower.restrictScalars ℝ ℂ X.space
  exact actionOfConjLinear_apply X.j (square X) q x

/-- The linear comparison before lifting it to the category with operator. -/
private def restrictHamiltonLinearIso :
    (restrictHamilton.obj X.toHamiltonModule).space ≅ X.space := by
  let := Module.restrictScalars ℝ ℂ X.space
  let := IsScalarTower.restrictScalars ℝ ℂ X.space
  exact ofComplex.toRingHom.restrictScalarsIsoOfAddEquiv
    (Z := X.toHamiltonModule) (W := X.space) X.toHamilton.symm fun z x ↦
      actionOfConjLinear_coeComplex X.j (square X) z x

/-- The comparison acts by the inverse of the identification of vectors. -/
private theorem restrictHamiltonLinearIso_hom_apply
    (x : (restrictHamilton.obj X.toHamiltonModule).space) :
    X.restrictHamiltonLinearIso.hom x = X.toHamilton.symm x := by
  let := Module.restrictScalars ℝ ℂ X.space
  let := IsScalarTower.restrictScalars ℝ ℂ X.space
  exact ofComplex.toRingHom.restrictScalarsIsoOfAddEquiv_hom_apply
    (Z := X.toHamiltonModule) (W := X.space) X.toHamilton.symm
    (fun z y ↦ actionOfConjLinear_coeComplex X.j (square X) z y) x

/-- The comparison of complex modules intertwines the quaternionic operators. -/
private theorem restrictHamiltonLinearIso_comm
    (x : (restrictHamilton.obj X.toHamiltonModule).space) :
    X.restrictHamiltonLinearIso.hom ((restrictHamilton.obj X.toHamiltonModule).j x) =
      X.j (X.restrictHamiltonLinearIso.hom x) := by
  let := Module.restrictScalars ℝ ℂ X.space
  let := IsScalarTower.restrictScalars ℝ ℂ X.space
  have hj (y : X.space) : 𝐣 • X.toHamilton y = X.toHamilton (X.j y) :=
    actionOfConjLinear_j X.j (square X) y
  rw [restrictHamiltonLinearIso_hom_apply, restrictHamiltonLinearIso_hom_apply]
  exact (congrArg X.toHamilton.symm (X.toHamiltonModule.restrictHamiltonObj_j x)).trans
    (hj x)

/-- Restricting the extension returns the given space by the identity on vectors. -/
def restrictHamiltonIso : restrictHamilton.obj X.toHamiltonModule ≅ X :=
  ConjLinearSpace.isoMk (restrictHamiltonLinearIso X) X.restrictHamiltonLinearIso_comm

/-- The comparison returns each original vector. -/
@[simp] theorem restrictHamiltonIso_hom_apply (x : X.space) :
    ConjLinearSpace.hom X.restrictHamiltonIso.hom
      (eqToHom X.toHamiltonModule.restrictHamilton_space.symm (X.toHamilton x)) = x := by
  have h := ConjLinearSpace.hom_isoMk_hom (X := restrictHamilton.obj X.toHamiltonModule)
    (Y := X) X.restrictHamiltonLinearIso X.restrictHamiltonLinearIso_comm
  exact (ConcreteCategory.congr_hom h
    (eqToHom X.toHamiltonModule.restrictHamilton_space.symm (X.toHamilton x))).trans
      ((X.restrictHamiltonLinearIso_hom_apply _).trans (X.toHamilton.symm_apply_apply x))

/-- A Hamilton-linear map whose restriction corresponds to an intertwining map has the values
of that map. -/
private theorem apply_toHamilton_of_comm {X Y : QuaternionicSpace.{u}}
    {g : X.toHamiltonModule ⟶ Y.toHamiltonModule} {f : X ⟶ Y}
    (h : restrictHamilton.map g ≫ Y.restrictHamiltonIso.hom = X.restrictHamiltonIso.hom ≫ f)
    (x : X.space) : g (X.toHamilton x) = Y.toHamilton (ConjLinearSpace.hom f x) := by
  obtain ⟨y, hy⟩ := Y.toHamilton.surjective (g (X.toHamilton x))
  have hx := ConcreteCategory.congr_hom (congrArg ConjLinearSpace.hom h)
    (eqToHom X.toHamiltonModule.restrictHamilton_space.symm (X.toHamilton x))
  simp only [ConjLinearSpace.hom_comp, ModuleCat.comp_apply, Hom.restrictHamilton_map_apply,
    ← hy, restrictHamiltonIso_hom_apply] at hx
  exact hy.symm.trans (congrArg Y.toHamilton hx)

end TauCeti.QuaternionicSpace

namespace TauCeti

/-- Restriction is an equivalence, packaged by `restrictHamilton.asEquivalence`. -/
instance : restrictHamilton.{u}.IsEquivalence where
  faithful := ⟨fun {M N} ↦ (M.restrictHamiltonHomEquiv N).injective⟩
  full := ⟨fun {M N} ↦ (M.restrictHamiltonHomEquiv N).surjective⟩
  essSurj := ⟨fun X ↦ ⟨X.toHamiltonModule, ⟨X.restrictHamiltonIso⟩⟩⟩

end TauCeti

namespace TauCeti.QuaternionicSpace

/-- Extend the operator to a Hamilton action, and view an intertwining map as a
Hamilton-linear map with the same values. -/
-- Exposed, because the value formula on maps uses that the object at X is X.toHamiltonModule.
@[expose] def toHamiltonFunctor : QuaternionicSpace.{u} ⥤ ModuleCat.{u} ℍ :=
  Functor.liftOfFaithful (𝟭 _) restrictHamilton toHamiltonModule restrictHamiltonIso
    fun _ _ _ ↦ restrictHamilton.map_surjective _

/-- The functor sends a quaternionic space to its extended module. -/
@[simp] theorem toHamiltonFunctor_obj (X : QuaternionicSpace.{u}) :
    toHamiltonFunctor.obj X = X.toHamiltonModule := (rfl)

/-- The extended morphism has the values of the given intertwining map. -/
@[simp] theorem toHamiltonFunctor_map_toHamilton {X Y : QuaternionicSpace.{u}} (f : X ⟶ Y)
    (x : X.space) :
    toHamiltonFunctor.map f (X.toHamilton x) = Y.toHamilton (ConjLinearSpace.hom f x) :=
  apply_toHamilton_of_comm ((Iso.eq_comp_inv Y.restrictHamiltonIso).mp
    ((Functor.map_liftOfFaithful_map (𝟭 _) restrictHamilton toHamiltonModule
      restrictHamiltonIso _ f).trans (Category.assoc _ _ _).symm)) x

/-- Extension followed by restriction is naturally the identity. -/
def toHamiltonFunctorCompRestrictHamilton :
    toHamiltonFunctor.{u} ⋙ restrictHamilton ≅ 𝟭 QuaternionicSpace.{u} :=
  Functor.liftOfFaithfulCompIso (𝟭 _) restrictHamilton toHamiltonModule restrictHamiltonIso _

/-- The forward components of the natural comparison are the comparison maps for each space. -/
@[simp] theorem toHamiltonFunctorCompRestrictHamilton_hom_app (X : QuaternionicSpace.{u}) :
    toHamiltonFunctorCompRestrictHamilton.hom.app X = X.restrictHamiltonIso.hom :=
  Functor.liftOfFaithfulCompIso_hom_app (𝟭 _) restrictHamilton toHamiltonModule
    restrictHamiltonIso _ X

/-- The inverse components of the natural comparison are the inverse maps for each space. -/
@[simp] theorem toHamiltonFunctorCompRestrictHamilton_inv_app (X : QuaternionicSpace.{u}) :
    toHamiltonFunctorCompRestrictHamilton.inv.app X = X.restrictHamiltonIso.inv :=
  Functor.liftOfFaithfulCompIso_inv_app (𝟭 _) restrictHamilton toHamiltonModule
    restrictHamiltonIso _ X

/-- The components of the natural comparison are the comparisons for each space. -/
@[simp] theorem toHamiltonFunctorCompRestrictHamilton_app (X : QuaternionicSpace.{u}) :
    toHamiltonFunctorCompRestrictHamilton.app X = X.restrictHamiltonIso :=
  Iso.ext (toHamiltonFunctorCompRestrictHamilton_hom_app X)

end TauCeti.QuaternionicSpace

namespace TauCeti

/-- Extension of the operator to a Hamilton action is an equivalence. -/
instance : QuaternionicSpace.toHamiltonFunctor.{u}.IsEquivalence :=
  have := Functor.isEquivalence_of_iso
    QuaternionicSpace.toHamiltonFunctorCompRestrictHamilton.{u}.symm
  Functor.isEquivalence_of_comp_right _ restrictHamilton

end TauCeti

namespace TauCeti.QuaternionicSpace

/-- Restriction is an equivalence from Hamilton modules to quaternionic spaces. -/
def moduleEquivalence : ModuleCat.{u} ℍ ≌ QuaternionicSpace.{u} :=
  restrictHamilton.asEquivalence

/-- The forward functor is scalar restriction with the second generator. -/
@[simp] theorem moduleEquivalence_functor :
    moduleEquivalence.{u}.functor = restrictHamilton := (rfl)

/-- The explicit extension agrees up to isomorphism with the inverse equivalence. -/
def inverseIso (X : QuaternionicSpace.{u}) :
    X.toHamiltonModule ≅ moduleEquivalence.inverse.obj X :=
  moduleEquivalence.functor.preimageIso
    (eqToIso (congrArg (fun F ↦ F.obj X.toHamiltonModule) moduleEquivalence_functor) ≪≫
      X.restrictHamiltonIso ≪≫ (moduleEquivalence.counitIso.app X).symm)

/-- The inverse comparison lifts the explicit restriction isomorphism followed by the
inverse counit, after identifying the forward functor with restriction. -/
theorem inverseIso_def (X : QuaternionicSpace.{u}) :
    X.inverseIso =
      moduleEquivalence.functor.preimageIso
        (eqToIso (congrArg (fun F ↦ F.obj X.toHamiltonModule) moduleEquivalence_functor) ≪≫
          X.restrictHamiltonIso ≪≫ (moduleEquivalence.counitIso.app X).symm) := (rfl)

end TauCeti.QuaternionicSpace
