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

/-- Pullback of formal combinations of line bundles is functorial. -/
theorem mapDomain_pullback_comp {G' G Z : Scheme.{u}} (e : G' ⟶ G) (g : G ⟶ Z)
    (ω : LineBundleClass Z →₀ ℝ) :
    ω.mapDomain (pullback (e ≫ g)) = (ω.mapDomain (pullback g)).mapDomain (pullback e) := by
  rw [← Finsupp.mapDomain_comp]
  exact congrArg (fun φ ↦ Finsupp.mapDomain φ ω) (funext fun a ↦ (pullback_comp e g a).symm)

/-- Pullback along the identity does not change a formal combination of line bundles. -/
theorem mapDomain_pullback_id {Z : Scheme.{u}} (ω : LineBundleClass Z →₀ ℝ) :
    ω.mapDomain (pullback (𝟙 Z)) = ω := by
  rw [show pullback (𝟙 Z) = id from funext pullback_id, Finsupp.mapDomain_id]

/-- If `f^* b = a ^ n` for line-bundle classes `a` and `b` and an integer `n`, the pullback along
`f` of the real class of `b` is `n` times the real class of `a`. -/
theorem baseChange_picardPullbackLinearMap_formalToRealPicard_single_of_pullback_eq_zpow
    {f : Y ⟶ X} {b : LineBundleClass X} {a : LineBundleClass Y} {n : ℤ} (h : pullback f b = a ^ n) :
    f.picardPullbackLinearMap.baseChange ℝ (X.formalToRealPicard (.single b 1)) =
      (n : ℝ) • Y.formalToRealPicard (.single a 1) := by
  rw [formalToRealPicard_single, formalToRealPicard_single, LinearMap.baseChange_tmul,
    Scheme.Hom.picardPullbackLinearMap_ofMul, h, ofMul_zpow, Int.cast_smul_eq_zsmul]
  exact map_zsmul (TensorProduct.mk ℤ ℝ (Additive (LineBundleClass Y)) 1) n (Additive.ofMul a)

/-- If a self-morphism `g` of `X` multiplies a real Picard class `x` by `t`, its `n`-th power
multiplies `x` by `t ^ n`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.baseChange_picardPullbackLinearMap_pow_eq_smul
    {g : X ⟶ X} {x : ℝ ⊗[ℤ] Additive (LineBundleClass X)} {t : ℝ}
    (h : g.picardPullbackLinearMap.baseChange ℝ x = t • x) (n : ℕ) :
    (End.of g ^ n).asHom.picardPullbackLinearMap.baseChange ℝ x = t ^ n • x := by
  induction n with
  | zero =>
    rw [pow_zero, End.one_asHom, Scheme.Hom.picardPullbackLinearMap_id, LinearMap.baseChange_id,
      LinearMap.id_apply, pow_zero, one_smul]
  | succ n ih =>
    have hg : (End.of g ^ (n + 1)).asHom = g ≫ (End.of g ^ n).asHom := by
      rw [pow_succ, End.mul_asHom]
    rw [hg, Scheme.Hom.picardPullbackLinearMap_comp, LinearMap.baseChange_comp,
      LinearMap.comp_apply, ih, map_smul, h, smul_smul, pow_succ]

end TauCeti.AlgebraicGeometry.LineBundleClass
