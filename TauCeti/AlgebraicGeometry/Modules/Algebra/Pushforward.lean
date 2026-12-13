/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Sections of pushed-forward commutative algebras

The lax symmetric monoidal pushforward of module sheaves carries commutative algebras to
commutative algebras. On each open, its sections are the sections of the original algebra on
the inverse image, with the same ring operations and compatible restrictions. The tensor-unit
algebra has the structure presheaf as its presheaf of sections.

The comparisons use Mathlib's `Functor.mapCommMon`, `CommMon.trivial`, `RingEquiv.ofBijective`
and `NatIso.ofComponents`, together with the canonical lax monoidal pushforward of module sheaves.
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (A : CommMon X.Modules)

/-- Sections of a pushed-forward commutative algebra have exactly the ring structure of the
sections of the original algebra on the inverse image. -/
def Hom.pushforwardSectionsRingEquiv (U : Y.Opens) :
    Γ(((Scheme.Modules.pushforward f).mapCommMon.obj A).X, U) ≃+*
      Γ(A.X, f ⁻¹ᵁ U) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    have h := SheafOfModules.pushforward_μ_app_tmul.{u}
      f.toRingCatSheafHom A.X A.X (op U) x y
    rw [CommMon.sections_mul_def ((Scheme.Modules.pushforward f).mapCommMon.obj A) U]
    exact congrArg ((MonObj.mul (X := A.X)).app (f ⁻¹ᵁ U)) h

@[simp]
lemma Hom.pushforwardSectionsRingEquiv_apply
    (U : Y.Opens) (x : Γ(((Scheme.Modules.pushforward f).mapCommMon.obj A).X, U)) :
    f.pushforwardSectionsRingEquiv A U x = x :=
  (rfl)

@[simp]
lemma Hom.pushforwardSectionsRingEquiv_symm_apply
    (U : Y.Opens) (x : Γ(A.X, f ⁻¹ᵁ U)) :
    (f.pushforwardSectionsRingEquiv A U).symm x = x :=
  (rfl)

/-- The section-ring comparison for pushforward commutes with restriction to smaller opens. -/
-- Not a simp lemma: `pushforwardSectionsRingEquiv_apply` and `restrictSections_apply`
-- already simplify its left-hand side, so adding `[simp]` would violate `simpNF`.
lemma Hom.pushforwardSectionsRingEquiv_restrictSections
    {U V : Y.Opens} (i : V ⟶ U)
    (x : Γ(((Scheme.Modules.pushforward f).mapCommMon.obj A).X, U)) :
    f.pushforwardSectionsRingEquiv A V
        (((Scheme.Modules.pushforward f).mapCommMon.obj A).restrictSections i x) =
      A.restrictSections ((TopologicalSpace.Opens.map f.base).map i)
        (f.pushforwardSectionsRingEquiv A U x) := by
  -- Apply the component equations as terms: the two section rings have the same carrier
  -- but different algebra instances, which prevents rewriting both restrictions together.
  exact (f.pushforwardSectionsRingEquiv_apply A V _).trans
    ((CommMon.restrictSections_apply _ i x).trans
      ((congrArg (fun p ↦ p x)
        (Scheme.Modules.pushforward_obj_presheaf_map (M := A.X) f i)).trans
          ((CommMon.restrictSections_apply A _ x).symm.trans
            (congrArg (A.restrictSections _)
              (f.pushforwardSectionsRingEquiv_apply A U x).symm))))

/-- The presheaf of sections of a pushed-forward commutative algebra is naturally the direct
image of its presheaf of sections. -/
def Hom.pushforwardSectionsPresheafIso :
    ((Scheme.Modules.pushforward f).mapCommMon.obj A).sectionsPresheaf ≅
      (TopologicalSpace.Opens.map f.base).op ⋙ A.sectionsPresheaf :=
  NatIso.ofComponents
    (fun U ↦ (f.pushforwardSectionsRingEquiv A U.unop).toCommRingCatIso)
    (fun {U V} i ↦ by
      ext x
      -- Evaluate the bundled maps to use the restriction equation on sections.
      change f.pushforwardSectionsRingEquiv A V.unop
          (((Scheme.Modules.pushforward f).mapCommMon.obj A).restrictSections i.unop x) =
        A.restrictSections ((TopologicalSpace.Opens.map f.base).map i.unop)
          (f.pushforwardSectionsRingEquiv A U.unop x)
      exact f.pushforwardSectionsRingEquiv_restrictSections A i.unop x)

@[simp]
lemma Hom.pushforwardSectionsPresheafIso_hom_app
    (U : Y.Opensᵒᵖ) :
    (f.pushforwardSectionsPresheafIso A).hom.app U =
      (f.pushforwardSectionsRingEquiv A U.unop).toCommRingCatIso.hom :=
  (rfl)

@[simp]
lemma Hom.pushforwardSectionsPresheafIso_inv_app
    (U : Y.Opensᵒᵖ) :
    (f.pushforwardSectionsPresheafIso A).inv.app U =
      (f.pushforwardSectionsRingEquiv A U.unop).toCommRingCatIso.inv :=
  (rfl)

variable (X) in
/-- The structure map of the tensor-unit algebra acts identically on regular functions. -/
@[simp]
lemma structureAlgebraSections_algebraMap
    (U : X.Opens) (r : Γ(X, U)) :
    algebraMap Γ(X, U) Γ((CommMon.trivial X.Modules).X, U) r = r := by
  rw [CommMon.sections_algebraMap_def, Scheme.Modules.sectionsFunctor_ε]
  rfl

variable (X) in
/-- The tensor-unit algebra has the ordinary ring of regular functions as its sections. -/
def structureAlgebraSectionsRingEquiv (U : X.Opens) :
    Γ((CommMon.trivial X.Modules).X, U) ≃+* Γ(X, U) :=
  (RingEquiv.ofBijective (algebraMap Γ(X, U) Γ((CommMon.trivial X.Modules).X, U))
    ⟨fun a b h ↦ (X.structureAlgebraSections_algebraMap U a).symm.trans
      (h.trans (X.structureAlgebraSections_algebraMap U b)),
      fun a ↦ ⟨a, X.structureAlgebraSections_algebraMap U a⟩⟩).symm

@[simp]
lemma structureAlgebraSectionsRingEquiv_apply
    (X : Scheme.{u}) (U : X.Opens) (x : Γ((CommMon.trivial X.Modules).X, U)) :
    X.structureAlgebraSectionsRingEquiv U x = x := by
  unfold Scheme.structureAlgebraSectionsRingEquiv
  exact (RingEquiv.symm_apply_eq _).mpr (X.structureAlgebraSections_algebraMap U x).symm

@[simp]
lemma structureAlgebraSectionsRingEquiv_symm_apply
    (X : Scheme.{u}) (U : X.Opens) (x : Γ(X, U)) :
    (X.structureAlgebraSectionsRingEquiv U).symm x = x :=
  X.structureAlgebraSections_algebraMap U x

/-- The multiplication `𝒪_X ⊗ 𝒪_X ⟶ 𝒪_X` of the tensor-unit algebra multiplies regular functions:
on sections over `U`, it sends the image of `a ⊗ b` in the sections of `𝒪_X ⊗ 𝒪_X` to `a * b`. -/
lemma leftUnitor_hom_app_μ_tmul (U : X.Opens) (a b : Γ(X, U)) :
    (λ_ (𝟙_ X.Modules)).hom.app U
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (𝟙_ X.Modules) (𝟙_ X.Modules)
        (a ⊗ₜ b)) = a * b := by
  have h := map_mul (X.structureAlgebraSectionsRingEquiv U).symm a b
  rw [Scheme.structureAlgebraSectionsRingEquiv_symm_apply,
    Scheme.structureAlgebraSectionsRingEquiv_symm_apply,
    Scheme.structureAlgebraSectionsRingEquiv_symm_apply] at h
  exact (CommMon.sections_mul_def (CommMon.trivial X.Modules) U a b).symm.trans h.symm

/-- A multiplication `M ⊗ N ⟶ P` compatible with maps of `M`, `N` and `P` to the structure sheaf
sends the image of `s ⊗ t` in the sections of `M ⊗ N` to the product of the underlying regular
functions of `s` and `t`. -/
lemma app_μ_tmul_eq_mul_of_comp_eq {M N P : X.Modules} {μ : M ⊗ N ⟶ P}
    {f : M ⟶ 𝟙_ X.Modules} {g : N ⟶ 𝟙_ X.Modules} {k : P ⟶ 𝟙_ X.Modules}
    (h : μ ≫ k = (f ⊗ₘ g) ≫ (λ_ (𝟙_ X.Modules)).hom) (U : X.Opens)
    (s : Γ(M, U)) (t : Γ(N, U)) :
    k.app U (μ.app U (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N (s ⊗ₜ t))) =
      -- Sections of `𝟙_ X.Modules` over `U` are by definition the regular functions `Γ(X, U)`
      -- (the identification `leftUnitor_hom_app_μ_tmul` also uses), but carry no `Mul` instance
      -- of their own, so the product is ascribed the multiplication of `Γ(X, U)`.
      (· * · : Γ(X, U) → Γ(X, U) → Γ(X, U)) (f.app U s) (g.app U t) := by
  have hcomp := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · U) h)
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N (s ⊗ₜ t))
  have hμ := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor U) f g) (s ⊗ₜ t)
  exact hcomp.trans ((congrArg ((λ_ (𝟙_ X.Modules)).hom.app U) hμ.symm).trans
    (leftUnitor_hom_app_μ_tmul U _ _))

variable (X) in
/-- The presheaf of sections of the tensor-unit algebra is the structure presheaf. -/
def structureAlgebraSectionsPresheafIso :
    (CommMon.trivial X.Modules).sectionsPresheaf ≅ X.presheaf :=
  NatIso.ofComponents
    (fun U ↦ (X.structureAlgebraSectionsRingEquiv U.unop).toCommRingCatIso)
    (fun {U V} i ↦ by
      ext x
      -- Evaluate the bundled maps to compare restriction of regular functions.
      change X.structureAlgebraSectionsRingEquiv V.unop
          ((CommMon.trivial X.Modules).restrictSections i.unop x) =
        X.presheaf.map i (X.structureAlgebraSectionsRingEquiv U.unop x)
      exact (X.structureAlgebraSectionsRingEquiv_apply V.unop _).trans
        ((CommMon.restrictSections_apply _ i.unop x).trans
          (congrArg (X.presheaf.map i)
            (X.structureAlgebraSectionsRingEquiv_apply U.unop x).symm)))

@[simp]
lemma structureAlgebraSectionsPresheafIso_hom_app
    (X : Scheme.{u}) (U : X.Opensᵒᵖ) :
    X.structureAlgebraSectionsPresheafIso.hom.app U =
      (X.structureAlgebraSectionsRingEquiv U.unop).toCommRingCatIso.hom :=
  (rfl)

@[simp]
lemma structureAlgebraSectionsPresheafIso_inv_app
    (X : Scheme.{u}) (U : X.Opensᵒᵖ) :
    X.structureAlgebraSectionsPresheafIso.inv.app U =
      (X.structureAlgebraSectionsRingEquiv U.unop).toCommRingCatIso.inv :=
  (rfl)

end

end AlgebraicGeometry.Scheme
