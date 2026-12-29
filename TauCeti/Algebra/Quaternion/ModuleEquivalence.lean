/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.InducedCategory
public import TauCeti.Algebra.Quaternion.ConjLinear
public import TauCeti.Algebra.Quaternion.LinearMap

/-!
# Complex spaces with a quaternionic structure

Restriction of scalars gives an equivalence between left Hamilton modules and complex spaces
with a conjugate-linear square root of minus the identity, in arbitrary dimension.
The category uses coalgebras for the conjugation twist with a prescribed real square.
The value one gives involutions and minus one gives quaternionic structures.

The fixed-space correspondence uses `TauCeti.Quaternion.conjLinearOfAction` and
`TauCeti.Quaternion.actionOfConjLinear`. The inverse on morphisms uses
`TauCeti.Quaternion.linearMapEquivCommuteJ`.
-/

public noncomputable section

open CategoryTheory Quaternion TauCeti.Quaternion

universe u

namespace TauCeti

/-- A complex vector space with a conjugate-linear operator of prescribed square. -/
structure ConjLinearSpace (c : ℝ) where
  /-- The underlying complex space. -/
  space : ModuleCat.{u} ℂ
  /-- The conjugate-linear operator. -/
  j : space →ₛₗ[starRingEnd ℂ] space
  /-- The operator squares to multiplication by the real parameter. -/
  j_sq : ∀ x, j (j x) = (c : ℂ) • x

-- This abbreviation shares the induced category and all its morphism lemmas at square -1.
/-- A complex vector space with a quaternionic structure. -/
abbrev QuaternionicSpace := ConjLinearSpace (-1)

namespace ConjLinearSpace

attribute [simp] j_sq

variable {c : ℝ} {X Y Z : ConjLinearSpace.{u} c}

/-- View the operator as a structure map into the conjugation twist. -/
def toCoalgebra (X : ConjLinearSpace.{u} c) :
    Endofunctor.Coalgebra (ModuleCat.restrictScalars (starRingEnd ℂ)) :=
  ⟨X.space, ModuleCat.semilinearMapAddEquiv _ _ _ X.j⟩

/-- Morphisms are coalgebra maps for the conjugation twist. -/
instance : Category.{u} (ConjLinearSpace.{u} c) :=
  inferInstanceAs (Category (InducedCategory _ (toCoalgebra (c := c))))

/-- The underlying complex-linear map of a morphism. -/
def hom (f : X ⟶ Y) : X.space ⟶ Y.space := f.hom.f

/-- A morphism intertwines the operators. -/
theorem comm (f : X ⟶ Y) (x : X.space) : hom f (X.j x) = Y.j (hom f x) :=
  ConcreteCategory.congr_hom f.hom.h x

/-- Lift a complex-linear map that intertwines the operators. -/
def homMk (f : X.space ⟶ Y.space) (h : ∀ x, f (X.j x) = Y.j (f x)) : X ⟶ Y :=
  InducedCategory.homMk (F := toCoalgebra (c := c))
    ⟨f, ModuleCat.hom_ext (LinearMap.ext h)⟩

/-- Morphisms are determined by their underlying maps. -/
@[ext] theorem hom_ext {f g : X ⟶ Y} (h : hom f = hom g) : f = g :=
  InducedCategory.hom_ext (Endofunctor.Coalgebra.ext h)

/-- The lift has the supplied underlying map. -/
@[simp] theorem hom_homMk (f : X.space ⟶ Y.space) (h : ∀ x, f (X.j x) = Y.j (f x)) :
    hom (homMk (X := X) (Y := Y) f h) = f := (rfl)

/-- Forgetting the operator preserves identities. -/
@[simp] theorem hom_id (X : ConjLinearSpace c) : hom (𝟙 X) = 𝟙 X.space := (rfl)

/-- Forgetting the operator preserves composition. -/
@[simp] theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : hom (f ≫ g) = hom f ≫ hom g := (rfl)

/-- Lift an isomorphism by checking the forward intertwining equation. -/
def isoMk (e : X.space ≅ Y.space) (h : ∀ x, e.hom (X.j x) = Y.j (e.hom x)) : X ≅ Y :=
  InducedCategory.isoMk (F := toCoalgebra (c := c))
    (Endofunctor.Coalgebra.isoMk e (ModuleCat.hom_ext (LinearMap.ext h)))

/-- The lifted isomorphism has the original forward map. -/
@[simp] theorem hom_isoMk_hom (e : X.space ≅ Y.space) (h : ∀ x, e.hom (X.j x) = Y.j (e.hom x)) :
    hom (isoMk (X := X) (Y := Y) e h).hom = e.hom := (rfl)

end ConjLinearSpace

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
  letI : IsScalarTower ℝ ℂ M := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    -- The restricted scalar actions hide both algebra maps from the commutes rewrite.
    change ofComplex (algebraMap ℝ ℂ r) • x = (algebraMap ℝ ℍ r) • x
    rw [ofComplex.commutes]
  let ρ : ℍ →ₐ[ℝ] Module.End ℝ M := Algebra.lsmul ℝ ℝ M
  have h : ρ.comp ofComplex = Algebra.lsmul ℝ ℝ M := by
    refine AlgHom.ext fun z ↦ LinearMap.ext fun x ↦ ?_
    rw [AlgHom.comp_apply, Algebra.lsmul_apply]
    exact complex_smul M z x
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

/-- Restriction to complex scalars with the second generator as operator. -/
def restrictHamilton : ModuleCat.{u} ℍ ⥤ QuaternionicSpace.{u} where
  obj := restrictHamiltonObj
  map := fun {M N} f ↦ ConjLinearSpace.homMk
    (X := M.restrictHamiltonObj) (Y := N.restrictHamiltonObj)
    ((ModuleCat.restrictScalars ofComplex.toRingHom).map f) fun x ↦ by
      -- This annotation selects the source module before rewriting the generator action.
      have h := map_smul f.hom 𝐣 (show M from x)
      exact (congrArg ((ModuleCat.restrictScalars ofComplex.toRingHom).map f)
        (M.restrictHamiltonObj_j x)).trans
        (h.trans (N.restrictHamiltonObj_j (f x)).symm)
  -- Projecting the lifted maps gives the original restriction maps. Rewriting hom_homMk
  -- cannot match the restricted carriers at implicit transparency.
  map_id M := ConjLinearSpace.hom_ext (by
    exact (restrictScalars ofComplex.toRingHom).map_id M)
  map_comp f g := ConjLinearSpace.hom_ext (by
    exact (restrictScalars ofComplex.toRingHom).map_comp f g)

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
  exact restrictScalars.map_apply ofComplex.toRingHom f x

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
      linearMapEquivCommuteJ_symm_apply (complex_smul M) (complex_smul N)
        (lift (restrictHamilton.map f)) x)
    right_inv := fun f ↦ ConjLinearSpace.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦
      linearMapEquivCommuteJ_symm_apply (complex_smul M) (complex_smul N) (lift f) x)) }

/-- The recovered Hamilton-linear map has the input morphism's values. -/
@[simp] theorem Hom.restrictHamiltonHomEquiv_symm_apply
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

/-- Restricting the extension returns the given space by the identity on vectors. -/
def restrictHamiltonIso : restrictHamilton.obj X.toHamiltonModule ≅ X := by
  let := Module.restrictScalars ℝ ℂ X.space
  let := IsScalarTower.restrictScalars ℝ ℂ X.space
  have hc (z : ℂ) (x : X.space) :
      (z : ℍ) • X.toHamilton x = X.toHamilton (z • x) :=
    actionOfConjLinear_coeComplex X.j (square X) z x
  have hj (x : X.space) : 𝐣 • X.toHamilton x = X.toHamilton (X.j x) :=
    actionOfConjLinear_j X.j (square X) x
  let f : (restrictHamilton.obj X.toHamiltonModule).space →ₗ[ℂ] X.space :=
    { toFun := X.toHamilton.symm
      map_add' := map_add _
      map_smul' := fun z x ↦ (complex_smul X.toHamiltonModule z x).symm.trans (hc z x) }
  let e := LinearEquiv.ofBijective f X.toHamilton.symm.bijective
  refine ConjLinearSpace.isoMk e.toModuleIso fun x ↦ ?_
  exact (congrArg X.toHamilton.symm (X.toHamiltonModule.restrictHamiltonObj_j x)).trans
    (hj x)

/-- The comparison returns each original vector. -/
@[simp] theorem restrictHamiltonIso_hom_apply (x : X.space) :
    ConjLinearSpace.hom X.restrictHamiltonIso.hom
      (eqToHom X.toHamiltonModule.restrictHamilton_space.symm (X.toHamilton x)) = x :=
  X.toHamilton.symm_apply_apply x

end TauCeti.QuaternionicSpace

namespace ModuleCat

/-- Restriction is an equivalence, packaged by `restrictHamilton.asEquivalence`. -/
instance : restrictHamilton.{u}.IsEquivalence where
  faithful := ⟨fun {M N} ↦ (M.restrictHamiltonHomEquiv N).injective⟩
  full := ⟨fun {M N} ↦ (M.restrictHamiltonHomEquiv N).surjective⟩
  essSurj := ⟨fun X ↦ ⟨X.toHamiltonModule, ⟨X.restrictHamiltonIso⟩⟩⟩

end ModuleCat

namespace TauCeti.QuaternionicSpace

/-- Restriction is an equivalence from Hamilton modules to quaternionic spaces. -/
def moduleEquivalence : ModuleCat.{u} ℍ ≌ QuaternionicSpace.{u} :=
  ModuleCat.restrictHamilton.asEquivalence

/-- The forward functor is scalar restriction with the second generator. -/
@[simp] theorem moduleEquivalence_functor :
    moduleEquivalence.{u}.functor = ModuleCat.restrictHamilton := (rfl)

/-- The explicit extension agrees up to isomorphism with the inverse equivalence. -/
def inverseIso (X : QuaternionicSpace.{u}) :
    X.toHamiltonModule ≅ moduleEquivalence.inverse.obj X :=
  ModuleCat.restrictHamilton.preimageIso
    (X.restrictHamiltonIso ≪≫ (moduleEquivalence.counitIso.app X).symm)

end TauCeti.QuaternionicSpace
