/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.Smoothing.Basic
import TauCeti.Algebra.Lie.BaseChange.Hom

/-!
# Uniform moderate growth of smoothed functions

Let `R(Φ) φ` be the smoothing of a measurable function `φ` of moderate growth on `G × Gf` by an
adelic Schwartz function `Φ`. The complexified Lie algebra of `G` acts on adelic Schwartz functions
through the derivative of left translation, under which a real tangent vector `X` acts by `-L_X`.
The universal enveloping algebra therefore acts as well, and `u · R(Φ) φ = R(u · Φ) φ` for every
element `u`, where on the left `u` acts by right differentiation.

Hence every derivative of `R(Φ) φ` is again a smoothing of `φ`, and all of them satisfy the growth
estimate of `φ` with the same exponent: if `φ = O(K ^ N)`, then `u · R(Φ) φ = O(K ^ N)` for all
`u`. So smoothing turns moderate growth into uniform moderate growth without raising the exponent.

## Main definitions

* `TauCeti.AdelicSchwartzFunction.leftDerivedAction`: the action of the complexified Lie algebra on
  adelic Schwartz functions with `1 ⊗ X ↦ -L_X`.

## Main results

* `TauCeti.AdelicSchwartzFunction.representation_smoothing`: `u · R(Φ) φ = R(u · Φ) φ`.
* `TauCeti.AdelicSchwartzFunction.exists_forall_norm_representation_smoothing_le`,
  `TauCeti.AdelicSchwartzFunction.isBigO_representation_smoothing`: the common growth exponent.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.
-/

public section

noncomputable section

open Asymptotics MeasureTheory
open scoped ContDiff Manifold TensorProduct
open TauCeti.UniversalEnvelopingAlgebra (representation)

namespace TauCeti.AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

section Action

variable [CompleteSpace E] (H : GroupHeight G)

variable (I Gf) in
/-- **The derivative of left translation** on adelic Schwartz functions: the action of the
complexified Lie algebra in which a real tangent vector `X` acts by `-L_X`. -/
def leftDerivedAction : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆
    Module.End ℂ (AdelicSchwartzFunction I H Gf) :=
  LieHom.liftBaseChange ℂ
    { toFun X := -(leftDeriv X : AdelicSchwartzFunction I H Gf →L[ℂ] _).toLinearMap
      map_add' X Y := by
        ext1 Φ
        simp [leftDeriv_add, add_comm]
      map_smul' c X := by
        ext1 Φ
        simp [leftDeriv_smul]
      map_lie' {X Y} := by
        ext1 Φ
        simp [leftDeriv_lie, LieRing.of_associative_ring_bracket] }

variable {H}

@[simp]
theorem leftDerivedAction_tmul (c : ℂ) (X : GroupLieAlgebra I G)
    (Φ : AdelicSchwartzFunction I H Gf) :
    leftDerivedAction I Gf H (c ⊗ₜ[ℝ] X) Φ = -(c • leftDeriv X Φ) := by
  simp [leftDerivedAction]

end Action

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompleteSpace E] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]
  [IsTopologicalGroup Gf] [MeasurableSpace Gf] [BorelSpace Gf]
  {m : Measure Gf} [SFinite m] [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant]
  {K : GroupHeight (G × Gf)} (hK : K.restrictFst.HasIntegrableInvPow μ)
  (Φ : AdelicSchwartzFunction I K.restrictFst Gf)

/-- The derivative of `R(Φ) φ` along an element of the complexified Lie algebra. -/
theorem derivedAction_smoothing (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (φ : K.measurableModerateGrowth (μ.prod m)) :
    adelicSmoothFunctions.derivedAction I G Gf X (smoothing hK Φ φ) =
      smoothing hK (leftDerivedAction I Gf _ X Φ) φ := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul c X =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, LinearMap.smul_apply,
      derivedAction_one_tmul_smoothing]
    simp

/-- **Every derivative of a smoothed function is a smoothed function.** For `u` in the enveloping
algebra of the complexified Lie algebra, `u · R(Φ) φ = R(u · Φ) φ`, where `u` acts on `R(Φ) φ` by
right differentiation and on `Φ` by the derivative of left translation. -/
theorem representation_smoothing (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (φ : K.measurableModerateGrowth (μ.prod m)) :
    representation ℂ _ (adelicSmoothFunctions I G Gf) u (smoothing hK Φ φ) =
      smoothing hK (UniversalEnvelopingAlgebra.lift ℂ (leftDerivedAction I Gf _) u Φ) φ := by
  induction u using UniversalEnvelopingAlgebra.induction_ι generalizing Φ with
  | ι X =>
    rw [UniversalEnvelopingAlgebra.representation_ι_apply,
      adelicSmoothFunctions.lie_eq_derivedAction, derivedAction_smoothing,
      UniversalEnvelopingAlgebra.lift_ι_apply]
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | mul u v hu hv => simp only [map_mul, mul_apply_eq_comp, hu, hv]

/-- **Uniform moderate growth with uniform constants.** For every real exponent `N` and every `u` in
the enveloping algebra there is a constant `C`, depending on `Φ` but not on `φ`, such that
`‖φ‖ ≤ A * K ^ N` implies `‖u · R(Φ) φ‖ ≤ C * A * K ^ N`. The exponent `N` is that of `φ` for all
`u`. -/
theorem exists_forall_norm_representation_smoothing_le (N : ℝ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : K.measurableModerateGrowth (μ.prod m)) (A : ℝ),
      (∀ p, ‖φ.val p‖ ≤ A * K p ^ N) → ∀ x,
        ‖(representation ℂ _ (adelicSmoothFunctions I G Gf) u (smoothing hK Φ φ)).val x‖ ≤
          C * A * K x ^ N := by
  simpa only [representation_smoothing] using exists_forall_norm_smoothing_le hK _ N

/-- **Uniform moderate growth.** If `φ = O(K ^ N)`, then `u · R(Φ) φ = O(K ^ N)` for every `u` in
the enveloping algebra, with the exponent `N` of `φ`. -/
theorem isBigO_representation_smoothing (φ : K.measurableModerateGrowth (μ.prod m)) {N : ℝ}
    (hφ : φ.val =O[⊤] fun p ↦ K p ^ N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    (representation ℂ _ (adelicSmoothFunctions I G Gf) u (smoothing hK Φ φ)).val =O[⊤]
      fun p ↦ K p ^ N := by
  rw [representation_smoothing]
  exact isBigO_smoothing hK _ φ hφ

end TauCeti.AdelicSchwartzFunction
