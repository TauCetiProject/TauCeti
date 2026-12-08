/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Sections
import TauCeti.Algebra.Lie.Restricted.ClosedElement
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.InternalHom.Coherent

/-!
# Additive and multiplicative vector fields on proper schemes

On a proper scheme over an algebraically closed field of characteristic `p`, a
nonzero global vector field implies the existence of one whose `p`-th power is zero or
equal to itself. The space of global vector fields is finite-dimensional by coherent
cohomology finiteness for the dual of the sheaf of relative differentials. The existence
theorem is the application of the restricted Lie algebra result of Rudakov–Šafarevič
to this space.

## References

* A. N. Rudakov and I. R. Šafarevič, *Inseparable morphisms of algebraic surfaces*,
  [§1, Corollary to Lemma 1](https://doi.org/10.1070/IM1976v010n06ABEH001833).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.VectorField

open Scheme.Modules

universe u

variable (k : Type u) [CommRing k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

attribute [local instance] Scheme.algebraOfOver

/-- Global sections of the sheaf of homomorphisms from the relative differentials to the
structure sheaf are the global vector fields, linearly over the base ring. -/
noncomputable def sectionsLinearEquiv :
    Γ((ihom (X.relativeDifferentials k)).obj (𝟙_ X.Modules), ⊤) ≃ₗ[k] X.VectorField k := by
  let M : X.Modules := X.relativeDifferentials k
  let O : X.Modules := 𝟙_ X.Modules
  let e := ihomSectionsAddEquiv M O
  let d := X.relativeDifferentialsHomEquiv k O
  refine { __ := e.toEquiv.trans d, map_add' := ?_, map_smul' := ?_ }
  · intro s t
    ext U : 1
    rw [app_add]
    ext a
    -- Evaluate the two vector fields on a local function before using the universal derivation.
    change app (d (e (s + t))) U a = app (d (e s)) U a + app (d (e t)) U a
    simp only [e, map_add, d, app_apply, Scheme.relativeDifferentialsHomEquiv_apply,
      PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
    rfl
  · intro c s
    ext U : 1
    rw [RingHom.id_apply, app_smul]
    ext a
    -- The scalar on the right acts on the component over `U`.
    change app (d (e (c • s))) U a = c • app (d (e s)) U a
    simp only [base_smul_globalSections, e, ihomSectionsAddEquiv_smul, d, app_apply,
      Scheme.relativeDifferentialsHomEquiv_apply,
      PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
    have hc : baseRingToGlobalSections k X c = algebraMap k Γ(X, ⊤) c := by
      rw [Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
        Scheme.baseRingToStructurePresheaf_app_top]
      rfl
    -- The component of multiplication by a global function on the unit sheaf multiplies
    -- by its restriction in the ring of sections on `U`.
    let b : Γ(X, U) := (e s).val.app (op U) ((X.universalDerivation k).d a)
    have hmul : (globalSectionsSmul O (baseRingToGlobalSections k X c)).app U b = c • b := by
      refine (ConcreteCategory.congr_hom (globalSectionsSmul_app O _ U) b).trans ?_
      change X.presheaf.map U.leTop.op (baseRingToGlobalSections k X c) * b = c • b
      rw [Algebra.smul_def, hc, Scheme.presheaf_map_algebraMap]
    exact hmul

/-- The vector field associated to a section applies the corresponding functional to the
universal relative differential. -/
theorem sectionsLinearEquiv_apply
    (s : Γ((ihom (X.relativeDifferentials k)).obj (𝟙_ X.Modules), ⊤)) :
    sectionsLinearEquiv k X s = X.relativeDifferentialsHomEquiv k (𝟙_ X.Modules)
      (ihomSectionsAddEquiv (X.relativeDifferentials k) (𝟙_ X.Modules) s) := (rfl)

/-- The global vector fields of a proper scheme over a Noetherian ring form a finite module. -/
theorem finite_of_isProper [IsNoetherianRing k] [IsProper (X ↘ Spec (.of k))] :
    Module.Finite k (X.VectorField k) := by
  let T : X.Modules := (ihom (X.relativeDifferentials k)).obj (𝟙_ X.Modules)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := finite_cohomology_of_isProper k T 0
  exact Module.Finite.equiv ((cohomologyZeroBaseLinearEquiv k X T).trans (sectionsLinearEquiv k X))

end AlgebraicGeometry.Scheme.VectorField

namespace AlgebraicGeometry.Scheme.VectorField

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- On a proper scheme over an algebraically closed field of positive characteristic with
a nonzero global vector field, there is a nonzero global vector field of additive or
multiplicative type. -/
theorem exists_ne_zero_pPow_eq_zero_or_eq_self (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    [IsProper (X ↘ Spec (.of k))] [Nontrivial (X.VectorField k)] :
    letI : SchemeCharP X p :=
      ((SchemeCharP.spec_iff (.of k)).2 ‹CharP k p›).of_hom (X ↘ Spec (.of k))
    ∃ D : X.VectorField k, D ≠ 0 ∧ (D.pPow p = 0 ∨ D.pPow p = D) := by
  let : SchemeCharP X p := ((SchemeCharP.spec_iff (.of k)).2 ‹CharP k p›).of_hom (X ↘ Spec (.of k))
  have := finite_of_isProper k X
  simpa only [pMap_eq_pPow] using
    (TauCeti.RestrictedLieAlgebra.exists_ne_zero_pMap_eq_zero_or_eq_self (k := k)
      (L := X.VectorField k) (p := p))

end AlgebraicGeometry.Scheme.VectorField
