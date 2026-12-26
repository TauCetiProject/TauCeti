/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Two-term cohomology models for line bundles on curve families

For a proper flat family over a Noetherian affine base with a cover by two affine
opens, the ordered Čech complex of a line bundle has flat terms. A quasi-isomorphic
complex of finitely generated projective modules in degrees zero and one computes
its cohomology after any affine base change.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

/-- A proper flat scheme with a cover by two affine opens has a cohomology model for a
line bundle by finitely generated projective modules in degrees zero and one, computing
cohomology after arbitrary affine base change. -/
theorem exists_twoTerm_model {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    [Flat (X ↘ Spec (.of R))] {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : U ⊔ V = ⊤)
    (L : InvertibleSheaf X) :
    ∃ K : CochainComplex (ModuleCat.{u} R) ℤ,
      K.IsStrictlyGE 0 ∧ K.IsStrictlyLE 1 ∧
        (∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i)) ∧
        ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
          (g' : Y ⟶ X), IsPullback g' (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
            (Spec.algebraMap R R') → ∀ n : ℕ,
          Nonempty ((((ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex
            (.up ℤ)).obj K).homology n ≃ₗ[R']
              Cohomology ((Scheme.Modules.pullback g').obj L.obj) n) := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  let W : ULift.{u} (Fin 2) → X.Opens := fun i ↦ Fin.cases U (fun _ ↦ V) i.down
  have hW (i : ULift.{u} (Fin 2)) : IsAffineOpen (W i) := by
    rcases i with ⟨i⟩
    fin_cases i
    · exact hU
    · exact hV
  have hcover : ⨆ i, W i = ⊤ := by
    apply top_unique
    rw [← hUV]
    exact sup_le (le_iSup W ⟨0⟩) (le_iSup W ⟨1⟩)
  obtain ⟨K, _, hK₀, hK₁, hK, _, _, hmodel⟩ :=
    exists_finite_projective_complex_cohomology_pullback W L.obj
      (fun s hs ↦ IsAffineOpen.finset_inf s hs (fun i _ ↦ hW i)) hcover
      (fun x ↦ L.obj.flat_stalk_over_base R x) (finite_cohomology_of_isProper R L.obj)
  exact ⟨K, hK₀, by simpa using hK₁, hK, hmodel⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
