/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-!
# Restriction of vector fields

An open immersion over a commutative ring restricts global vector fields to vector fields
on its source. On each open this is conjugation by the isomorphism of rings of sections.
Restriction preserves the Lie bracket and, in prime characteristic, the restricted
power. In particular additive and multiplicative vector fields retain their type on
open subschemes. No nonemptiness hypothesis on the opens is required.

The construction uses `TauCeti.AlgebraicGeometry.restrictDerivation` and the canonical
identification of the restricted structure sheaf with the structure sheaf of the source.

## References

* A. N. Rudakov and I. R. Šafarevič, *Inseparable morphisms of algebraic surfaces*,
  Math. USSR Izv. **10** (1976), 1205--1237, §1.
-/

public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.VectorField

universe u

noncomputable section

attribute [local instance] Scheme.algebraOfOver

variable {k : Type u} [CommRing k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  (f : X ⟶ Y) [IsOpenImmersion f] [f.IsOver (Spec (.of k))]

/-- Restriction of a vector field along an open immersion over the base ring. -/
def restrict (D : Y.VectorField k) : X.VectorField k :=
  (TauCeti.AlgebraicGeometry.restrictDerivation k f D).postcomp
    (Scheme.Modules.restrictUnitIso f).hom.val

/-- On an open of the source, restriction conjugates the derivation by the canonical
isomorphism of rings of sections. -/
@[simp]
theorem restrict_app_apply (D : Y.VectorField k) (U : X.Opens) (a : Γ(X, U)) :
    (D.restrict f).app U a =
      (f.appIso U).hom (D.app (f ''ᵁ U) ((f.appIso U).inv a)) := by
  simp only [app_apply, restrict, PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
  -- The goal applies the presheaf-level component `(restrictUnitIso f).hom.val.app (op U)`, and
  -- `Scheme.Modules.Hom.app` is by definition its underlying additive map.
  exact (Scheme.Modules.restrictUnitIso_hom_app f U _).trans <|
    congrArg (f.appIso U).hom <| (Scheme.Modules.restrictAppIso_hom_apply f _ U _).trans
      (TauCeti.AlgebraicGeometry.restrictDerivation_d k f D U a)

/-- Restriction preserves the zero vector field. -/
@[simp]
theorem restrict_zero : (0 : Y.VectorField k).restrict f = 0 := by
  ext U : 1
  ext a
  simp [restrict_app_apply]

/-- Restriction is additive. -/
@[simp]
theorem restrict_add (D E : Y.VectorField k) :
    (D + E).restrict f = D.restrict f + E.restrict f := by
  ext U : 1
  ext a
  simp [restrict_app_apply]

/-- Restriction commutes with scalars from the base ring. -/
@[simp]
theorem restrict_smul (c : k) (D : Y.VectorField k) :
    (c • D).restrict f = c • D.restrict f := by
  ext U : 1
  ext a
  simp [restrict_app_apply, Algebra.smul_def]

/-- Restriction is semilinear over global functions: it carries multiplication by `g` to
multiplication by the pullback of `g`. -/
@[simp]
theorem restrict_smul_globalSection (g : Γ(Y, ⊤)) (D : Y.VectorField k) :
    (g • D).restrict f = f.appTop g • D.restrict f := by
  ext U : 1
  ext a
  have h : (f.appIso U).hom (Y.presheaf.map (homOfLE le_top : f ''ᵁ U ⟶ ⊤).op g) =
      X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (f.appTop g) := by
    -- `f.appTop` is `f.app ⊤`, with `f ⁻¹ᵁ ⊤` identified with `⊤` as in `Hom.preimage_top`.
    have htop : f.appTop = f.appLE ⊤ ⊤ f.preimage_top.ge := f.app_eq_appLE
    rw [Hom.appIso_hom', ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      Hom.map_appLE, htop, Hom.appLE_map]
  simp only [restrict_app_apply, app_smul_globalSection, _root_.smul_apply, smul_eq_mul,
    map_mul, h]

/-- Restriction preserves the commutator bracket of vector fields. -/
@[simp]
theorem restrict_lie (D E : Y.VectorField k) :
    ⁅D, E⁆.restrict f = ⁅D.restrict f, E.restrict f⁆ := by
  ext U : 1
  ext a
  simp [restrict_app_apply, Derivation.commutator_apply]

/-- Restriction along the identity leaves a vector field unchanged. -/
@[simp]
theorem restrict_id (D : X.VectorField k) : D.restrict (𝟙 X) = D := by
  ext U : 1
  ext a
  simp [Scheme.Hom.id_appIso, -eqToHom_op, -Functor.map_comp, app_map,
    ← Functor.map_comp_apply, ← op_comp]

/-- Restricting along two open immersions is restricting along their composite. -/
@[simp]
theorem restrict_comp {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    (g : Y ⟶ Z) [IsOpenImmersion g] [g.IsOver (Spec (.of k))] (D : Z.VectorField k) :
    D.restrict (f ≫ g) = (D.restrict g).restrict f := by
  ext U : 1
  ext a
  simp [Scheme.Hom.comp_appIso, -eqToHom_op, -Functor.map_comp, app_map,
    ← Functor.map_comp_apply, ← op_comp]

/-- Restriction of vector fields as a morphism of Lie algebras. -/
def restrictLieHom : Y.VectorField k →ₗ⁅k⁆ X.VectorField k where
  toFun := restrict f
  map_add' := restrict_add f
  map_smul' := restrict_smul f
  map_lie' := fun {D E} ↦ restrict_lie f D E

@[simp]
theorem restrictLieHom_apply (D : Y.VectorField k) : restrictLieHom f D = D.restrict f :=
  (rfl)

/-- Restriction commutes with negation. -/
@[simp]
theorem restrict_neg (D : Y.VectorField k) : (-D).restrict f = -D.restrict f :=
  map_neg (restrictLieHom f) D

/-- Restriction commutes with subtraction. -/
@[simp]
theorem restrict_sub (D E : Y.VectorField k) :
    (D - E).restrict f = D.restrict f - E.restrict f :=
  map_sub (restrictLieHom f) D E

/-- An isomorphism over the base ring induces a Lie algebra equivalence on vector fields,
with inverse restriction along its inverse. -/
def restrictLieEquiv (e : X ≅ Y) [e.hom.IsOver (Spec (.of k))] :
    Y.VectorField k ≃ₗ⁅k⁆ X.VectorField k where
  __ := restrictLieHom e.hom
  invFun := restrict e.inv
  left_inv D := (restrict_comp e.inv e.hom D).symm.trans (by simp)
  right_inv D := (restrict_comp e.hom e.inv D).symm.trans (by simp)

@[simp]
theorem restrictLieEquiv_apply (e : X ≅ Y) [e.hom.IsOver (Spec (.of k))]
    (D : Y.VectorField k) :
    restrictLieEquiv e D = D.restrict e.hom :=
  (rfl)

@[simp]
theorem restrictLieEquiv_symm_apply (e : X ≅ Y) [e.hom.IsOver (Spec (.of k))]
    (D : X.VectorField k) :
    (restrictLieEquiv e).symm D = D.restrict e.inv :=
  (rfl)

section PrimeCharacteristic

variable (p : ℕ) [Fact p.Prime]
  [TauCeti.AlgebraicGeometry.SchemeCharP X p] [TauCeti.AlgebraicGeometry.SchemeCharP Y p]

/-- Restriction commutes with the restricted power, including over empty opens. -/
@[simp]
theorem restrict_pPow (D : Y.VectorField k) :
    (D.pPow p).restrict f = (D.restrict f).pPow p := by
  ext U : 1
  ext a
  have h : Function.Semiconj (f.appIso U).hom (D.app (f ''ᵁ U)) ((D.restrict f).app U) :=
    fun b ↦ by simp
  rw [restrict_app_apply, pPow_app_apply, pPow_app_apply]
  simpa using h.iterate_right p ((f.appIso U).inv a)

/-- Restriction of vector fields as a morphism of restricted Lie algebras. -/
def restrictRestrictedLieHom :
    TauCeti.RestrictedLieHom k (Y.VectorField k) (X.VectorField k) p where
  __ := restrictLieHom f
  map_pMap' := restrict_pPow f p

@[simp]
theorem restrictRestrictedLieHom_apply (D : Y.VectorField k) :
    restrictRestrictedLieHom f p D = D.restrict f :=
  (rfl)

end PrimeCharacteristic

end

end AlgebraicGeometry.Scheme.VectorField
