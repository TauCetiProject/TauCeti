/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.Translation
public import TauCeti.RepresentationTheory.Continuous.GFinite.DerivedAction

/-!
# The Lie algebra of a compact Lie group acts on its Hecke algebra

Let `K` be a compact Lie group with Lie algebra `𝔨` and let `R(K)` be its Hecke algebra of matrix
coefficients under convolution (`TauCeti.CompactHeckeAlgebra`), over `𝕜 = ℝ` or `ℂ`.
Differentiating left translation makes `R(K)` a module over the Lie algebra `𝕜 ⊗ 𝔨`, hence over its
enveloping algebra `U(𝔨)`. This action commutes with right multiplication, and on a continuous
locally finite representation it satisfies `(X · a) · v = X · (a · v)`. The action itself is defined
on the matrix coefficients of any Lie group; the statements about products need `K` compact.

## Main definitions

* `TauCeti.CompactHeckeAlgebra.instLieRingModule`: the action of `𝕜 ⊗ 𝔨` on `R(K)`.
* `TauCeti.CompactHeckeAlgebra.instModuleEnveloping`: the action of `U(𝔨)` on `R(K)`.
* `TauCeti.CompactHeckeAlgebra.mulRightEnveloping`: right multiplication, as a `U(𝔨)`-linear map.

## Main statements

* `TauCeti.CompactHeckeAlgebra.tmul_lie_apply`: `(X · a) x` is the derivative of
  `k ↦ a (k⁻¹ * x)` at `1` in the direction `X`.
* `TauCeti.CompactHeckeAlgebra.lie_mul`: `X · (a * b) = (X · a) * b`.
* `Representation.IsContinuousGFinite.heckeAction_lie`: `(X · a) · v = X · (a · v)`.

## References

* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold TensorProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K]
  [IsTopologicalGroup K]

namespace TauCeti

namespace CompactHeckeAlgebra

/-- `𝕜 ⊗ Lie K` acts on the Hecke algebra of `K` by differentiating left translation. -/
instance instLieRingModule :
    LieRingModule (𝕜 ⊗[ℝ] GroupLieAlgebra I K) (CompactHeckeAlgebra 𝕜 K) :=
  LieRingModule.compLieHom _ (isContinuousGFinite_leftTranslation.derivedAction I)

/-- The bracket of `𝕜 ⊗ Lie K` with the Hecke algebra is the derived action of left translation. -/
theorem lie_def (y : 𝕜 ⊗[ℝ] GroupLieAlgebra I K) (a : CompactHeckeAlgebra 𝕜 K) :
    ⁅y, a⁆ = isContinuousGFinite_leftTranslation.derivedAction I y a :=
  (rfl)

instance instLieModule :
    LieModule 𝕜 (𝕜 ⊗[ℝ] GroupLieAlgebra I K) (CompactHeckeAlgebra 𝕜 K) :=
  LieModule.compLieHom _ (isContinuousGFinite_leftTranslation.derivedAction I)

/-- **The action of `Lie K` on the Hecke algebra is differentiation of left translation**:
`(X · a) x` is the derivative of `k ↦ a (k⁻¹ * x)` at `1` in the direction `X`. -/
theorem tmul_lie_apply (c : 𝕜) (X : GroupLieAlgebra I K) (a : CompactHeckeAlgebra 𝕜 K) (x : K) :
    (⁅c ⊗ₜ[ℝ] X, a⁆ : CompactHeckeAlgebra 𝕜 K) x =
      c * mvfderiv I (fun k ↦ a (k⁻¹ * x)) 1 X := by
  simpa only [FunLike.evalLinearMap_apply, leftTranslation_apply_apply, ← lie_def] using
    isContinuousGFinite_leftTranslation.dual_derivedAction_tmul_apply c X a
      (FunLike.evalLinearMap 𝕜 (CompactHeckeAlgebra 𝕜 K) x)

/-- The enveloping algebra of `𝕜 ⊗ Lie K` acts on the Hecke algebra of `K` through the action of
the Lie algebra. -/
instance instModuleEnveloping :
    Module (UniversalEnvelopingAlgebra 𝕜 (𝕜 ⊗[ℝ] GroupLieAlgebra I K)) (CompactHeckeAlgebra 𝕜 K) :=
  UniversalEnvelopingAlgebra.asModule 𝕜 _ _

instance instIsScalarTowerEnveloping :
    IsScalarTower 𝕜 (UniversalEnvelopingAlgebra 𝕜 (𝕜 ⊗[ℝ] GroupLieAlgebra I K))
      (CompactHeckeAlgebra 𝕜 K) :=
  UniversalEnvelopingAlgebra.isScalarTower_asModule 𝕜 _ _

/-- The generators of the enveloping algebra act on the Hecke algebra by the bracket. -/
theorem ι_smul (y : 𝕜 ⊗[ℝ] GroupLieAlgebra I K) (a : CompactHeckeAlgebra 𝕜 K) :
    _root_.UniversalEnvelopingAlgebra.ι 𝕜 y • a = ⁅y, a⁆ :=
  UniversalEnvelopingAlgebra.asModule_ι_smul 𝕜 _ _ y a

/-- An element of the enveloping algebra acts on the Hecke algebra by the representation extending
the bracket. -/
theorem enveloping_smul_def (u : UniversalEnvelopingAlgebra 𝕜 (𝕜 ⊗[ℝ] GroupLieAlgebra I K))
    (a : CompactHeckeAlgebra 𝕜 K) :
    u • a = UniversalEnvelopingAlgebra.representation 𝕜 _ _ u a :=
  UniversalEnvelopingAlgebra.asModule_smul_def 𝕜 _ _ u a

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Right multiplication commutes with the action of `𝕜 ⊗ Lie K`. -/
@[simp]
theorem lie_mul (y : 𝕜 ⊗[ℝ] GroupLieAlgebra I K) (a b : CompactHeckeAlgebra 𝕜 K) :
    ⁅y, a * b⁆ = ⁅y, a⁆ * b := by
  let T := (LinearMap.mulRight 𝕜 b).intertwiningMap_of_isIntertwiningMap
    (leftTranslation 𝕜 K) (leftTranslation 𝕜 K) fun g a ↦ (leftTranslation_mul g a b).symm
  have hT (c : CompactHeckeAlgebra 𝕜 K) : T c = c * b :=
    (LinearMap.toIntertwiningMap ..).trans (LinearMap.mulRight_apply 𝕜 b c)
  simpa only [lie_def, hT] using (isContinuousGFinite_leftTranslation.map_derivedAction
    isContinuousGFinite_leftTranslation T y a).symm

variable (I) in
/-- **Right multiplication** by an element of the Hecke algebra of `K`, as an endomorphism of the
left `U(𝔨)`-module `R(K)`. -/
def mulRightEnveloping (b : CompactHeckeAlgebra 𝕜 K) :
    CompactHeckeAlgebra 𝕜 K →ₗ[UniversalEnvelopingAlgebra 𝕜 (𝕜 ⊗[ℝ] GroupLieAlgebra I K)]
      CompactHeckeAlgebra 𝕜 K :=
  UniversalEnvelopingAlgebra.lieModuleHomEquiv ι_smul ι_smul
    { LinearMap.mulRight 𝕜 b with map_lie' := (lie_mul _ _ b).symm }

@[simp]
theorem mulRightEnveloping_apply (a b : CompactHeckeAlgebra 𝕜 K) :
    mulRightEnveloping I b a = a * b := by
  rw [mulRightEnveloping, UniversalEnvelopingAlgebra.coe_lieModuleHomEquiv]
  -- The linear map underlying the morphism of Lie modules is `LinearMap.mulRight 𝕜 b`, by
  -- definition.
  exact LinearMap.mulRight_apply 𝕜 b a

end CompactHeckeAlgebra

end TauCeti

namespace Representation.IsContinuousGFinite

open TauCeti

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {V : Type*} [AddCommGroup V] [Module 𝕜 V] {ρ : Representation 𝕜 K V}

/-- **The Hecke algebra action is equivariant for the Lie algebra**: `(X · a) · v = X · (a · v)`,
where `X` acts on the representation by the derived action. -/
@[simp]
theorem heckeAction_lie (hρ : ρ.IsContinuousGFinite) (y : 𝕜 ⊗[ℝ] GroupLieAlgebra I K)
    (a : CompactHeckeAlgebra 𝕜 K) (v : V) :
    hρ.heckeAction ⁅y, a⁆ v = hρ.derivedAction I y (hρ.heckeAction a v) := by
  simpa [CompactHeckeAlgebra.lie_def] using
    CompactHeckeAlgebra.isContinuousGFinite_leftTranslation.map_derivedAction hρ
      (hρ.heckeOrbitMap v) y a

end Representation.IsContinuousGFinite
