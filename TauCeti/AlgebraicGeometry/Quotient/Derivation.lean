/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField
public import TauCeti.RingTheory.Derivation.Constants
import TauCeti.RingTheory.RingHom.Power

/-!
# Affine quotients by derivations in positive characteristic

The quotient of an affine scheme by a derivation is the spectrum of its algebra of constants.
In prime characteristic the quotient projection is a universal homeomorphism, and Frobenius
factors through it. The projection is finite for finite-type algebras.
For a vector field on a scheme, the coordinate rings of these quotients restrict by localization
on basic opens cut out by invariant functions. In characteristic `p` every basic open has such
an equation, since taking the `p`-th power preserves the basic open and makes its equation constant.

The construction takes a single derivation, so it applies in particular to the additive and
multiplicative vector fields used in the construction of inseparable morphisms of surfaces.

## References

* A. N. Rudakov and I. R. Šafarevič, *Inseparable morphisms of algebraic surfaces*,
  Math. USSR Izv. 10 (1976), §1, [DOI 10.1070/IM1976v010n06ABEH001833].
-/

public section

open AlgebraicGeometry CategoryTheory

universe u v

namespace Derivation

variable {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (D : Derivation R A A)

/-- The affine quotient by a derivation, the spectrum of its algebra of constants. -/
noncomputable abbrev constantsQuotient : Scheme.{u} := Spec (.of D.constants)

/-- The projection to the affine quotient, induced by the inclusion of the constants. -/
noncomputable def toConstantsQuotient : Spec (.of A) ⟶ D.constantsQuotient :=
  Spec.algebraMap D.constants A

/-- The quotient projection is the spectrum map of the algebra inclusion. -/
theorem toConstantsQuotient_def : D.toConstantsQuotient = Spec.algebraMap D.constants A := (rfl)

/-- The pullback on coordinate rings of the quotient projection is the inclusion. -/
@[simp] theorem preimage_toConstantsQuotient :
    Spec.preimage D.toConstantsQuotient = CommRingCat.ofHom (algebraMap D.constants A) := by
  rw [toConstantsQuotient_def, Spec.algebraMap, Spec.preimage_map]

/-- The projection to the constants lies over the original base ring. -/
@[reassoc (attr := simp)]
theorem toConstantsQuotient_comp_algebraMap {R : Type u} [CommRing R] [Algebra R A]
    (D : Derivation R A A) : D.toConstantsQuotient ≫ Spec.algebraMap R D.constants =
    Spec.algebraMap R A := by
  rw [toConstantsQuotient_def, Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- A morphism between affine spectra factors uniquely through the quotient if and only if
the derivation kills the image of its coordinate ring. -/
theorem existsUnique_toConstantsQuotient_comp_iff {B : CommRingCat.{u}}
    (f : Spec (.of A) ⟶ Spec B) :
    (∃! g : D.constantsQuotient ⟶ Spec B, D.toConstantsQuotient ≫ g = f) ↔
      ∀ b : B, D ((Spec.preimage f).hom b) = 0 := by
  constructor
  · rintro ⟨g, rfl, _⟩ b
    rw [Spec.preimage_comp, preimage_toConstantsQuotient, CommRingCat.comp_apply]
    exact (D.mem_constants).mp ((Spec.preimage g).hom b).property
  · intro hf
    let g : B ⟶ CommRingCat.of D.constants :=
      CommRingCat.ofHom ((Spec.preimage f).hom.codRestrict D.constants.toSubring
        fun b ↦ (D.mem_constants).mpr (hf b))
    have hg : D.toConstantsQuotient ≫ Spec.map g = f := by
      rw [toConstantsQuotient_def, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_preimage f]
      congr 1
    refine ⟨Spec.map g, hg, fun g' hg' ↦ ?_⟩
    rw [toConstantsQuotient_def, Spec.algebraMap] at hg hg'
    exact eq_of_SpecMap_comp_eq_of_isAffineOpen _ Subtype.val_injective ⊤
      (isAffineOpen_top (Spec B)) (by simp) (by simp) (hg'.trans hg.symm)

variable (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0)

/-- The map from the quotient induced by the `p`-th power map into the constants. -/
noncomputable def fromConstantsQuotient : D.constantsQuotient ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (D.powToConstants p hp))

/-- On coordinate rings the map from the quotient takes `p`-th powers. -/
@[simp] theorem preimage_fromConstantsQuotient :
    Spec.preimage (D.fromConstantsQuotient p hp) = CommRingCat.ofHom (D.powToConstants p hp) := by
  rw [fromConstantsQuotient, Spec.preimage_map]

/-- The composite with the quotient projection is the absolute Frobenius of the source. -/
theorem toConstantsQuotient_comp_fromConstantsQuotient :
    D.toConstantsQuotient ≫ D.fromConstantsQuotient p hp =
      (Spec (CommRingCat.of A)).frobenius p (by
        simpa using congr((Scheme.ΓSpecIso (CommRingCat.of A)).inv $hp)) := by
  rw [toConstantsQuotient_def, fromConstantsQuotient, Spec.algebraMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← Scheme.Spec_map_powRingHom _ hp]
  congr 2
  ext a
  simpa only [RingHom.comp_apply, TauCeti.powRingHom_apply, Subalgebra.algebraMap_apply]
    using D.coe_powToConstants p hp a

/-- In the reverse order the composite is the absolute Frobenius of the quotient. -/
theorem fromConstantsQuotient_comp_toConstantsQuotient :
    D.fromConstantsQuotient p hp ≫ D.toConstantsQuotient = D.constantsQuotient.frobenius p (by
      have h : (p : D.constants) = 0 := Subtype.ext (by simpa using hp)
      simpa using congr((Scheme.ΓSpecIso (CommRingCat.of D.constants)).inv $h)) := by
  have h : (p : D.constants) = 0 := Subtype.ext (by simpa using hp)
  rw [toConstantsQuotient_def, fromConstantsQuotient, Spec.algebraMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← Scheme.Spec_map_powRingHom _ h]
  congr 2
  ext a
  simpa only [RingHom.comp_apply, TauCeti.powRingHom_apply, Subalgebra.algebraMap_apply,
    Subalgebra.coe_pow]
    using D.coe_powToConstants p hp (a : A)

/-- The affine quotient projection in prime characteristic is a universal homeomorphism. -/
theorem isUniversalHomeomorphism_toConstantsQuotient (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0) :
    TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism D.toConstantsQuotient := by
  have h : (p : D.constants) = 0 := Subtype.ext (by simpa using hp)
  have hΓ : (p : Γ(D.constantsQuotient, ⊤)) = 0 := by
    simpa using congr((Scheme.ΓSpecIso (CommRingCat.of D.constants)).inv $h)
  refine Scheme.isUniversalHomeomorphism_of_comp_eq_iterateFrobenius
    (D.fromConstantsQuotient p hp) hΓ 1 ?_ ?_
  · simpa only [Scheme.iterateFrobenius_one] using
      D.toConstantsQuotient_comp_fromConstantsQuotient p hp
  · simpa only [Scheme.iterateFrobenius_one] using
      D.fromConstantsQuotient_comp_toConstantsQuotient p hp

/-- If a positive integer vanishes in a finite-type algebra, its affine quotient projection
by a derivation is finite. -/
theorem isFinite_toConstantsQuotient [Algebra.FiniteType R A]
    {n : ℕ} (hn : 0 < n) (hA : (n : A) = 0) : IsFinite D.toConstantsQuotient := by
  rw [toConstantsQuotient_def, Spec.algebraMap, IsFinite.SpecMap_iff]
  exact D.constants.val.finite_of_comp_eq_pow
    (g := fun a ↦ ⟨a ^ n, D.pow_mem_constants hA a⟩) hn fun _ ↦ rfl

end Derivation

namespace AlgebraicGeometry.Scheme.VectorField

attribute [local instance] Scheme.algebraOfOver

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The invariants of a vector field on a basic open cut out by an invariant section of an affine
open are obtained by localizing the invariants of that affine open. The algebra map is induced
by restriction of sections. -/
theorem isLocalizationAway_constants_app_basicOpen (D : X.VectorField k)
    {U : X.Opens} (hU : IsAffineOpen U) (s : (D.app U).constants) :
    let i : X.basicOpen (s : Γ(X, U)) ⟶ U := homOfLE (X.basicOpen_le _)
    letI := ((D.app U).constantsMap (D.app (X.basicOpen (s : Γ(X, U))))
      (X.presheaf.map i.op).hom (D.app_map i)).toAlgebra
    IsLocalization.Away s (D.app (X.basicOpen (s : Γ(X, U)))).constants := by
  let := hU.isLocalization_basicOpen (s : Γ(X, U))
  exact (D.app U).isLocalizationAway_constants _ s (D.app_map (homOfLE (X.basicOpen_le _)))

end AlgebraicGeometry.Scheme.VectorField
