/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens
public import TauCeti.CategoryTheory.Sites.SheafCohomology.CohomologyPresheafSequence.Basic
import TauCeti.AlgebraicGeometry.Modules.Linear

/-!
# The long exact cohomology sequence over an open subset

Let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a short exact sequence of sheaves of modules on a scheme `X`. For
every open `U` of `X` there is a connecting map `Hⁿ(U, M₃) ⟶ Hⁿ⁺¹(U, M₁)`
(`CategoryTheory.ShortComplex.ShortExact.cohomologyOnδ`). It is natural in the sequence, linear over
global functions, commutes with restriction, and makes the long sequence over `U` exact. Over
`U = ⊤` it is the connecting map `TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδ` of the
scheme.

This extends the global sequence of the Tau Ceti contributors, Axel Delaval, Jie Xu and Shitan Xu
in `TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence` to open subsets.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace CategoryTheory.ShortComplex.ShortExact

variable {X : Scheme.{u}} {S T : ShortComplex X.Modules} (hS : S.ShortExact) (hT : T.ShortExact)

/-- The connecting map `Hⁿ(U, M₃) ⟶ Hⁿ⁺¹(U, M₁)` over an open `U` of a short exact sequence of
sheaves of modules. -/
def cohomologyOnδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (U : X.Opens) :
    cohomologyOn S.X₃ n₀ U ⟶ cohomologyOn S.X₁ n₁ U :=
  ((shortExact_map_toSheaf hS).cohomologyPresheafδ n₀ n₁ h).app (Opposite.op U)

/-- The connecting map over an open is the connecting map of the underlying short exact sequence of
abelian sheaves. -/
lemma cohomologyOnδ_def (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (U : X.Opens) :
    hS.cohomologyOnδ n₀ n₁ h U =
      ((shortExact_map_toSheaf hS).cohomologyPresheafδ n₀ n₁ h).app (Opposite.op U) :=
  (rfl)

/-- The connecting maps commute with restriction to a smaller open. -/
lemma cohomologyOnRes_cohomologyOnδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) {U V : X.Opens} (hUV : U ≤ V)
    (x : cohomologyOn S.X₃ n₀ V) :
    cohomologyOnRes S.X₁ n₁ hUV (hS.cohomologyOnδ n₀ n₁ h V x) =
      hS.cohomologyOnδ n₀ n₁ h U (cohomologyOnRes S.X₃ n₀ hUV x) :=
  (ConcreteCategory.congr_hom
    (((shortExact_map_toSheaf hS).cohomologyPresheafδ n₀ n₁ h).naturality (homOfLE hUV).op) x).symm

/-- The connecting maps are natural in the short exact sequence. -/
lemma cohomologyOnMap_cohomologyOnδ (φ : S ⟶ T) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (U : X.Opens)
    (x : cohomologyOn S.X₃ n₀ U) :
    cohomologyOnMap φ.τ₁ n₁ U (hS.cohomologyOnδ n₀ n₁ h U x) =
      hT.cohomologyOnδ n₀ n₁ h U (cohomologyOnMap φ.τ₃ n₀ U x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((shortExact_map_toSheaf hS).cohomologyPresheafδ_naturality (shortExact_map_toSheaf hT)
      ((toSheaf X).mapShortComplex.map φ) n₀ n₁ h) (Opposite.op U)) x).symm

/-- The connecting map over an open is linear over the ring of global functions. -/
@[simp]
lemma cohomologyOnδ_smul (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (U : X.Opens) (r : Γ(X, ⊤))
    (x : cohomologyOn S.X₃ n₀ U) :
    hS.cohomologyOnδ n₀ n₁ h U (r • x) = r • hS.cohomologyOnδ n₀ n₁ h U x := by
  rw [cohomologyOn_smul_def, cohomologyOn_smul_def]
  -- Multiplication by `r` on all three terms is an endomorphism of the short complex.
  simpa using (hS.cohomologyOnMap_cohomologyOnδ hS
    (S.mapNatTrans (globalSectionsToCatCenter X r).asHom) n₀ n₁ h U x).symm

include hS in
/-- The long exact cohomology sequence over an open is exact at `Hⁿ(U, M₂)`. -/
theorem exact_cohomologyOnMap_cohomologyOnMap (n : ℕ) (U : X.Opens) :
    Function.Exact (cohomologyOnMap S.f n U) (cohomologyOnMap S.g n U) :=
  (ShortComplex.exact_iff_forall_function_exact _).mp
    ((shortExact_map_toSheaf hS).exact_map_cohomologyPresheafFunctor n) (Opposite.op U)

/-- The long exact cohomology sequence over an open is exact at `Hⁿ(U, M₃)`. -/
theorem exact_cohomologyOnMap_cohomologyOnδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (U : X.Opens) :
    Function.Exact (cohomologyOnMap S.g n₀ U) (hS.cohomologyOnδ n₀ n₁ h U) :=
  (ShortComplex.exact_iff_forall_function_exact _).mp
    ((shortExact_map_toSheaf hS).exact_map_g_cohomologyPresheafδ n₀ n₁ h) (Opposite.op U)

/-- The long exact cohomology sequence over an open is exact at `Hⁿ⁺¹(U, M₁)`. -/
theorem exact_cohomologyOnδ_cohomologyOnMap (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (U : X.Opens) :
    Function.Exact (hS.cohomologyOnδ n₀ n₁ h U) (cohomologyOnMap S.f n₁ U) :=
  (ShortComplex.exact_iff_forall_function_exact _).mp
    ((shortExact_map_toSheaf hS).exact_cohomologyPresheafδ_map_f n₀ n₁ h) (Opposite.op U)

/-- Over the whole scheme, the connecting map is `cohomologyδ`. -/
lemma cohomologyOnTopIso_hom_cohomologyOnδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : cohomologyOn S.X₃ n₀ ⊤) :
    (cohomologyOnTopIso S.X₁ n₁).hom (hS.cohomologyOnδ n₀ n₁ h ⊤ x) =
      cohomologyδ hS n₀ n₁ h ((cohomologyOnTopIso S.X₃ n₀).hom x) := by
  rw [cohomologyδ_eq]
  exact (shortExact_map_toSheaf hS).cohomologyPresheafObjIsoH_hom_cohomologyPresheafδ n₀ n₁ h
    isTerminalTop x

end CategoryTheory.ShortComplex.ShortExact
