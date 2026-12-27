/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Real Picard classes

`Scheme.formalToRealPicard` presents real Picard classes by finite combinations of line bundles.
Formal combinations let us extend functions on line bundles by linearity before checking
the Picard group relations. Surjectivity gives a representative for every real Picard class,
and the presentation commutes with pullback.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X Y : Scheme.{u}}

/-- Send a formal combination to its class in the real Picard group. -/
def _root_.AlgebraicGeometry.Scheme.formalToRealPicard (X : Scheme.{u}) :
    (LineBundleClass X →₀ ℝ) →ₗ[ℝ] ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
  Finsupp.linearCombination ℝ fun a ↦ (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul a

@[simp]
theorem formalToRealPicard_single (a : LineBundleClass X) (t : ℝ) :
    X.formalToRealPicard (Finsupp.single a t) = t ⊗ₜ[ℤ] Additive.ofMul a := by
  rw [Scheme.formalToRealPicard, Finsupp.linearCombination_single, ← tmul_eq_smul_one_tmul]

/-- Every real Picard class admits a finite presentation by line bundles. -/
theorem _root_.AlgebraicGeometry.Scheme.formalToRealPicard_surjective (X : Scheme.{u}) :
    Function.Surjective X.formalToRealPicard :=
  LinearMap.surjective_of_one_tmul_mem_range _ fun a ↦ ⟨_, formalToRealPicard_single a.toMul 1⟩

/-- Formal pullback represents the scalar extension of Picard pullback. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.formalToRealPicard_mapDomain_pullback
    (f : Y ⟶ X) (ω : LineBundleClass X →₀ ℝ) :
    Y.formalToRealPicard (ω.mapDomain (pullback f)) =
      f.picardPullbackLinearMap.baseChange ℝ (X.formalToRealPicard ω) := by
  simp [Scheme.formalToRealPicard, Finsupp.linearCombination_mapDomain,
    Finsupp.apply_linearCombination, Function.comp_def]

end TauCeti.AlgebraicGeometry.LineBundleClass
