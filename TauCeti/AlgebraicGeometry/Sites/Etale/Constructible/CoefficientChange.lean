/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.CoefficientChange
public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible

/-!
# Change of coefficients for constructible étale sheaves

Extension of scalars and restriction along a finite ring map preserve constructibility.
The same stratification works before and after the change of coefficients, since
`Functor.composeAndSheafifyCompSheafPullbackIso` compares the two operations on each stratum.
Applying this on affine opens avoids any finiteness assumption on the scheme.

See also `CategoryTheory.Sheaf.IsFiniteLisse.extendScalars` and
`CategoryTheory.Sheaf.IsFiniteLisse.restrictScalars` for the locally constant case.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, §2.
* The Stacks Project, Section 59.71, Constructible sheaves.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Scheme

variable {X : Scheme.{u}} {Λ Λ' : Type u}

namespace CategoryTheory.Sheaf

variable {U : X.Opens}

/-- Sheafified extension of scalars preserves constructibility on an open. -/
theorem IsConstructibleOn.extendScalars [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ')
    {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)} (hF : F.IsConstructibleOn U) :
    ((Sheaf.composeAndSheafify _ (ModuleCat.extendScalars.{u, u, u} φ)).obj
      F).IsConstructibleOn U := by
  obtain ⟨S, hS⟩ := isConstructibleOn_iff.mp hF
  refine isConstructibleOn_iff.mpr ⟨S, fun i ↦ ?_⟩
  exact ((hS i).extendScalars φ).of_iso
    (((S.f i).smallEtaleBaseChange.composeAndSheafifyCompSheafPullbackIso
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ)).app F).symm

/-- Restriction of scalars along a finite ring map preserves constructibility on an open.
For commutative rings the sheaf composition instance is automatic. -/
theorem IsConstructibleOn.restrictScalars [Ring Λ] [Ring Λ'] {φ : Λ →+* Λ'}
    [(smallEtaleTopology X).HasSheafCompose (ModuleCat.restrictScalars.{u, u, u} φ)]
    (hφ : letI := φ.toModule; Module.Finite Λ Λ')
    {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ')} (hF : F.IsConstructibleOn U) :
    ((sheafCompose (smallEtaleTopology X) (ModuleCat.restrictScalars.{u, u, u} φ)).obj
      F).IsConstructibleOn U := by
  -- Compare with the sheafified composite on X, so no sheaf composition instance
  -- for restriction of scalars is needed on the individual strata.
  refine IsConstructibleOn.of_iso
    ((composeAndSheafifyIsoSheafCompose (smallEtaleTopology X)
      (ModuleCat.restrictScalars.{u, u, u} φ)).app F) ?_
  obtain ⟨S, hS⟩ := isConstructibleOn_iff.mp hF
  refine isConstructibleOn_iff.mpr ⟨S, fun i ↦ ?_⟩
  let adj := ModuleCat.restrictCoextendScalarsAdj.{u, u, u} φ
  refine IsFiniteLisse.of_iso
    (((S.f i).smallEtaleBaseChange.composeAndSheafifyCompSheafPullbackIso adj).app F).symm ?_
  exact (hS i).composeAndSheafify adj fun M hM ↦
    (φ.finite_restrictScalars_iff_of_finite hφ M).mpr hM

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

/-- Extension of scalars along any homomorphism of commutative rings preserves
constructible étale sheaves. -/
theorem constructibleSheaf_extendScalars [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ')
    {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)} (hF : X.constructibleSheaf Λ F) :
    X.constructibleSheaf Λ'
      ((Sheaf.composeAndSheafify _ (ModuleCat.extendScalars.{u, u, u} φ)).obj F) :=
  constructibleSheaf_iff.mpr fun U hU ↦
    (constructibleSheaf_iff.mp hF U hU).extendScalars φ

/-- Restriction of scalars preserves constructible étale sheaves when the target ring
is finitely generated as a module over the source. -/
theorem constructibleSheaf_restrictScalars [Ring Λ] [Ring Λ'] {φ : Λ →+* Λ'}
    [(smallEtaleTopology X).HasSheafCompose (ModuleCat.restrictScalars.{u, u, u} φ)]
    (hφ : letI := φ.toModule; Module.Finite Λ Λ')
    {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ')} (hF : X.constructibleSheaf Λ' F) :
    X.constructibleSheaf Λ
      ((sheafCompose (smallEtaleTopology X) (ModuleCat.restrictScalars.{u, u, u} φ)).obj F) :=
  constructibleSheaf_iff.mpr fun U hU ↦
    (constructibleSheaf_iff.mp hF U hU).restrictScalars hφ

end AlgebraicGeometry.Scheme
