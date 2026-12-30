/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.DerivedAction
public import TauCeti.RepresentationTheory.Automorphic.Smoothing.Basic

/-!
# Uniform moderate growth of smoothed functions

Let `R(Φ) φ` be the smoothing of a measurable function `φ` of moderate growth on `G × Gf` by an
adelic Schwartz function `Φ`. The complexified Lie algebra of `G` acts on adelic Schwartz functions
through the derivative of left translation (`TauCeti.AdelicSchwartzFunction.leftDerivedAction`),
under which a real tangent vector `X` acts by `-L_X`. The universal enveloping algebra therefore
acts as well, and `u · R(Φ) φ = R(u · Φ) φ` for every element `u`, where on the left `u` acts by
right differentiation.

Hence every derivative of `R(Φ) φ` is again a smoothing of `φ`, and all of them satisfy the growth
estimate of `φ` with the same exponent: if `φ = O(K ^ N)`, then `u · R(Φ) φ = O(K ^ N)` for all
`u`. So smoothing turns moderate growth into uniform moderate growth without raising the exponent.

## Main results

* `TauCeti.AdelicSchwartzFunction.representation_smoothing`: `u · R(Φ) φ = R(u · Φ) φ`.
* `TauCeti.AdelicSchwartzFunction.exists_forall_norm_representation_smoothing_le`,
  `TauCeti.AdelicSchwartzFunction.isBigO_representation_smoothing`: the common growth exponent.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.8, eq. (2.5.8.6), p. 18.
-/

public section

noncomputable section

open Asymptotics MeasureTheory
open scoped ContDiff Manifold TensorProduct
open TauCeti.UniversalEnvelopingAlgebra (map_id representation representation_def)

namespace TauCeti.AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]
  [IsTopologicalGroup Gf] [MeasurableSpace Gf] [BorelSpace Gf]
  {m : Measure Gf} [SFinite m] [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant]
  {K : GroupHeight (G × Gf)} (hK : K.restrictFst.HasIntegrableInvPow μ)
  (Φ : AdelicSchwartzFunction I K.restrictFst Gf)

/-- The derivative of `R(Φ) φ` along an element of the complexified Lie algebra. -/
theorem derivedAction_smoothing (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) :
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
    (φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) :
    representation ℂ _ (adelicSmoothFunctions I G Gf) u (smoothing hK Φ φ) =
      smoothing hK (UniversalEnvelopingAlgebra.lift ℂ (leftDerivedAction I Gf _) u Φ) φ := by
  -- `X` acts on adelic Schwartz functions by `leftDerivedAction X`.
  let := LieRingModule.compLieHom (AdelicSchwartzFunction I K.restrictFst Gf)
    (leftDerivedAction I Gf K.restrictFst)
  have := LieModule.compLieHom (AdelicSchwartzFunction I K.restrictFst Gf)
    (leftDerivedAction I Gf K.restrictFst)
  have hX : LieModule.toEnd ℂ _ (AdelicSchwartzFunction I K.restrictFst Gf) =
      leftDerivedAction I Gf K.restrictFst :=
    LieHom.ext fun X ↦ LinearMap.ext fun Ψ ↦ by
      rw [LieModule.toEnd_apply_apply, LieRingModule.compLieHom_apply, Module.End.lie_apply]
  have h := UniversalEnvelopingAlgebra.map_representation_of_map_lie LieHom.id
    ((smoothing (I := I) hK).flip φ) (fun X Ψ ↦ by
      rw [LinearMap.flip_apply, LinearMap.flip_apply, LieHom.id_apply,
        adelicSmoothFunctions.lie_eq_derivedAction, derivedAction_smoothing,
        ← LieModule.toEnd_apply_apply ℂ, hX]) u Φ
  simpa only [map_id, representation_def _ _ (AdelicSchwartzFunction I K.restrictFst Gf), hX,
    AlgHom.id_apply, LinearMap.flip_apply] using h.symm

/-- **Uniform moderate growth with uniform constants.** For every real exponent `N` and every `u` in
the enveloping algebra there is a constant `C`, depending on `Φ` but not on `φ`, such that
`‖φ‖ ≤ A * K ^ N` implies `‖u · R(Φ) φ‖ ≤ C * A * K ^ N`. The exponent `N` is that of `φ` for all
`u`. -/
theorem exists_forall_norm_representation_smoothing_le (N : ℝ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) (A : ℝ),
      (∀ p, ‖φ.val p‖ ≤ A * K p ^ N) → ∀ x,
        ‖(representation ℂ _ (adelicSmoothFunctions I G Gf) u (smoothing hK Φ φ)).val x‖ ≤
          C * A * K x ^ N := by
  simpa only [representation_smoothing] using exists_forall_norm_smoothing_le hK _ N

/-- **Uniform moderate growth.** If `φ = O(K ^ N)`, then `u · R(Φ) φ = O(K ^ N)` for every `u` in
the enveloping algebra, with the exponent `N` of `φ`. -/
theorem isBigO_representation_smoothing (φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) {N : ℝ}
    (hφ : φ.val =O[⊤] fun p ↦ K p ^ N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    (representation ℂ _ (adelicSmoothFunctions I G Gf) u (smoothing hK Φ φ)).val =O[⊤]
      fun p ↦ K p ^ N := by
  rw [representation_smoothing]
  exact isBigO_smoothing hK _ φ hφ

end TauCeti.AdelicSchwartzFunction
