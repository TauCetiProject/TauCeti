/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.LeadingTerm
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Distribution.Basic
public import TauCeti.Geometry.Lie.InvariantVectorField.Smooth
import TauCeti.Algebra.Lie.UniversalEnveloping.Range
import TauCeti.Geometry.Lie.InvariantVectorField.RightTranslationDeriv
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential

/-!
# The enveloping algebra as distributions supported at the identity

Let `G` be a real Lie group with Lie algebra `𝔤`. Differentiation at the identity in the direction
of `X` in `𝔤` is a distribution on `G` supported at the identity. For the convolution product the
commutator of the distributions of `X` and `Y` is that of `⁅X, Y⁆`, so they extend to a homomorphism
of algebras from the complex enveloping algebra `U(𝔤_ℂ)` to the compactly supported distributions,
with values supported at the identity.

The distribution of `X` acts on smooth functions, by
`TauCeti.CompactlySupportedDistribution.convolutionOperator`, as differentiation along the
left-invariant vector field of `X`, and conjugation by the point mass at `g` is the adjoint action:
`δ_g * X = Ad(g) X * δ_g`.

## Main definitions

* `TauCeti.CompactlySupportedDistribution.ofLieAlgebra`: the derivatives at the identity, as a
  homomorphism of real Lie algebras.
* `TauCeti.CompactlySupportedDistribution.ofEnvelopingAlgebra`: the algebra homomorphism on
  `U(ℂ ⊗ 𝔤)`.

## Main results

* `TauCeti.CompactlySupportedDistribution.convolutionOperator_ofLieAlgebra`: `X` acts on smooth
  functions by right differentiation.
* `TauCeti.CompactlySupportedDistribution.convolutionOperator_ofEnvelopingAlgebra_pbwMonomial`:
  monomials of the enveloping algebra act by iterated derivatives along left-invariant vector
  fields.
* `TauCeti.CompactlySupportedDistribution.delta_mul_ofLieAlgebra`: `δ_g * X = Ad(g) X * δ_g`.
* `TauCeti.CompactlySupportedDistribution.delta_mul_ofEnvelopingAlgebra`: the same for elements of
  the enveloping algebra.
* `TauCeti.CompactlySupportedDistribution.ofEnvelopingAlgebra_mem_supportedOn`: the image of the
  enveloping algebra is supported at the identity.

## References

* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Appendix B.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff LieGroup Manifold TensorProduct Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti.CompactlySupportedDistribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Differentiation at the identity in the direction `X`. -/
private def derivOne (X : GroupLieAlgebra I G) : CompactlySupportedDistribution I G :=
  .toConv
    { toFun := fun f ↦ smoothRightDeriv X f 1
      map_add' := fun f g ↦ by simp only [map_add, ContMDiffMap.coe_add, Pi.add_apply]
      map_smul' := fun c f ↦ by
        rw [map_smul, ContMDiffMap.complex_smul_apply, RingHom.id_apply, smul_eq_mul]
      cont := by
        simp only [smoothRightDeriv_apply_one, ← ContMDiffMap.mvfderivCLM_apply (n := ∞) (by simp)]
        exact (continuous_eval_const (F := TangentSpace I (1 : G) →L[ℝ] ℂ) X).comp
          (ContMDiffMap.mvfderivCLM (𝕜 := ℝ) (n := ∞) (by simp) (1 : G)).continuous }

private theorem derivOne_apply (X : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    derivOne X f = smoothRightDeriv X f 1 :=
  rfl

variable [FiniteDimensional ℝ E] [SigmaCompactSpace G]

private theorem convolutionOperator_derivOne (X : GroupLieAlgebra I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) : convolutionOperator (derivOne X) f = smoothRightDeriv X f := by
  have hL (a : G) : MDifferentiable I I (a * ·) :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := a)).mdifferentiable (by simp)
  ext x
  rw [convolutionOperator_apply_apply, derivOne_apply, coe_smoothRightDeriv, coe_smoothRightDeriv,
    ← rightTranslationDeriv_eq_frameDeriv hL, ← rightTranslationDeriv_eq_frameDeriv hL]
  have hcomp : ⇑(f.comp (𝑳 I x)) = fun y ↦ f (x * y) := by ext y; simp
  simp only [hcomp, rightTranslationDeriv_comp_mul_left, mul_one]

section LieAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The **derivatives at the identity**: `ofLieAlgebra X` sends a smooth function to its derivative
at `1` in the direction `X`. For the convolution product this is a homomorphism of real Lie
algebras. -/
def ofLieAlgebra : GroupLieAlgebra I G →ₗ⁅ℝ⁆ CompactlySupportedDistribution I G where
  toFun := derivOne
  map_add' X Y := by
    ext f
    simp [derivOne_apply, smoothRightDeriv_add]
  map_smul' c X := by
    ext f
    rw [RingHom.id_apply, ← Complex.coe_smul, WithConv.ofConv_smul, smul_apply]
    simp [derivOne_apply, smoothRightDeriv_smul]
  map_lie' {X Y} := by
    ext f
    rw [LieRing.of_associative_ring_bracket, WithConv.ofConv_sub, sub_apply, mul_apply, mul_apply,
      convolutionOperator_derivOne, convolutionOperator_derivOne]
    simp [derivOne_apply, smoothRightDeriv_lie]

/-- `ofLieAlgebra X` is the derivative at the identity in the direction `X`. -/
@[simp]
theorem ofLieAlgebra_apply (X : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ofLieAlgebra X f = mvfderiv I f 1 X :=
  smoothRightDeriv_apply_one X f

/-- The distribution of `X` acts on smooth functions by right differentiation. -/
@[simp]
theorem convolutionOperator_ofLieAlgebra (X : GroupLieAlgebra I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    convolutionOperator (ofLieAlgebra X) f = smoothRightDeriv X f :=
  convolutionOperator_derivOne X f

/-- **Adjoint covariance**: `δ_g * X = Ad(g) X * δ_g`. -/
theorem delta_mul_ofLieAlgebra (g : G) (X : GroupLieAlgebra I G) :
    (delta g * ofLieAlgebra X : CompactlySupportedDistribution I G) =
      ofLieAlgebra (Lie.adjointContinuousLinearMap (I := I) g X) * delta g := by
  ext f
  have hconj : f.comp (𝑳 I g) =
      f.comp (𝑹 I g) ∘ Lie.conjDiffeomorph (I := I) (n := 1) g := by
    ext x
    simp
  rw [delta_mul_apply, mul_delta_apply, ofLieAlgebra_apply, ofLieAlgebra_apply, hconj,
    Lie.adjointContinuousLinearMap_apply]
  exact mvfderiv_comp_apply_of_eq 1 ((f.comp (𝑹 I g)).contMDiff.mdifferentiableAt (by simp))
    ((Lie.conjDiffeomorph (I := I) (n := 1) g).mdifferentiable (by simp) 1) (by simp) X

/-- The derivatives at the identity are supported at the identity. -/
theorem ofLieAlgebra_mem_supportedOn (X : GroupLieAlgebra I G) :
    (ofLieAlgebra X : CompactlySupportedDistribution I G) ∈ supportedOn {1} := by
  refine mem_supportedOn_iff.2 fun f hf ↦ ?_
  have h : f =ᶠ[𝓝 1] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hf h rfl
  rw [ofLieAlgebra_apply, h.mvfderiv_eq, mvfderiv_const, zero_apply]

/-- The **enveloping algebra as distributions**: the homomorphism of complex algebras from
`U(ℂ ⊗ 𝔤)` to the compactly supported distributions which extends the derivatives at the
identity. -/
def ofEnvelopingAlgebra :
    UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
      CompactlySupportedDistribution I G :=
  UniversalEnvelopingAlgebra.lift ℂ (ofLieAlgebra.liftBaseChange ℂ)

/-- The homomorphism `ofEnvelopingAlgebra` extends the derivatives at the identity. The `simp` form
is `TauCeti.CompactlySupportedDistribution.ofEnvelopingAlgebra_ι_tmul'`. -/
theorem ofEnvelopingAlgebra_ι_tmul (c : ℂ) (X : GroupLieAlgebra I G) :
    (ofEnvelopingAlgebra (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) :
      CompactlySupportedDistribution I G) = c • ofLieAlgebra X := by
  rw [ofEnvelopingAlgebra, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.liftBaseChange_tmul]

/-- The form of `TauCeti.CompactlySupportedDistribution.ofEnvelopingAlgebra_ι_tmul` in which `simp`
has unfolded `UniversalEnvelopingAlgebra.ι`, as in Mathlib's
`UniversalEnvelopingAlgebra.lift_ι_apply'`. -/
@[simp]
theorem ofEnvelopingAlgebra_ι_tmul' (c : ℂ) (X : GroupLieAlgebra I G) :
    (ofEnvelopingAlgebra (UniversalEnvelopingAlgebra.mkAlgHom ℂ _
      (TensorAlgebra.ι ℂ (c ⊗ₜ[ℝ] X))) : CompactlySupportedDistribution I G) =
      c • ofLieAlgebra X := by
  simpa using ofEnvelopingAlgebra_ι_tmul c X

/-- A monomial `X₁ ⋯ Xₙ` of the enveloping algebra acts on smooth functions by the iterated
derivative along the left-invariant vector fields of `X₁, …, Xₙ`. -/
theorem convolutionOperator_ofEnvelopingAlgebra_pbwMonomial {ι : Type*}
    (X : ι → GroupLieAlgebra I G) (w : List ι) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(convolutionOperator (ofEnvelopingAlgebra (UniversalEnvelopingAlgebra.pbwMonomial ℂ _
      (fun j ↦ 1 ⊗ₜ X j) w)) f) = frameDerivWord I (fun j ↦ mulInvariantVectorField (X j)) w f := by
  induction w with
  | nil => simp
  | cons j w ih =>
    ext g
    simp [ih, frameDerivWord_cons, frameDeriv_apply, coe_smoothRightDeriv]

/-- **Adjoint covariance** on the enveloping algebra: `δ_g * u = Ad(g) u * δ_g`, where `Ad(g)` acts
on `U(ℂ ⊗ 𝔤)` by functoriality. -/
theorem delta_mul_ofEnvelopingAlgebra (g : G)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    (delta g * ofEnvelopingAlgebra u : CompactlySupportedDistribution I G) =
      ofEnvelopingAlgebra (TauCeti.UniversalEnvelopingAlgebra.map ℂ
        ((Lie.tangentAd (I := I) g).toLieHom.baseChange ℂ) u) * delta g := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | algebraMap c => simp only [AlgHom.commutes, Algebra.commutes]
  | ι x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
    induction x with
    | tmul c X =>
      simp only [LieHom.baseChange_tmul, ofEnvelopingAlgebra_ι_tmul, mul_smul_comm, smul_mul_assoc,
        delta_mul_ofLieAlgebra, LieEquiv.coe_toLieHom, Lie.tangentAd_apply]
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
  | mul u v hu hv =>
    simp only [map_mul, ← mul_assoc, hu]
    simp only [mul_assoc, hv]

/-- A subalgebra of distributions which contains the derivatives at the identity contains the image
of the enveloping algebra. -/
theorem ofEnvelopingAlgebra_mem {A : Subalgebra ℂ (CompactlySupportedDistribution I G)}
    (hA : ∀ X : GroupLieAlgebra I G, ofLieAlgebra X ∈ A)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    ofEnvelopingAlgebra u ∈ A := by
  refine TauCeti.UniversalEnvelopingAlgebra.range_lift_le_iff.2 (fun x ↦ ?_)
    (AlgHom.mem_range_self _ u)
  induction x with
  | tmul c X => rw [LieHom.liftBaseChange_tmul]; exact A.smul_mem (hA X) c
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The image of the enveloping algebra is supported at the identity. -/
theorem ofEnvelopingAlgebra_mem_supportedOn
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    (ofEnvelopingAlgebra u : CompactlySupportedDistribution I G) ∈ supportedOn {1} := by
  -- The distributions supported at the identity form a subalgebra.
  let A : Subalgebra ℂ (CompactlySupportedDistribution I G) :=
    (supportedOn {1}).toSubalgebra (by simpa using delta_mem_supportedOn (mem_singleton (1 : G)))
      fun S T hS hT ↦ by
        simpa using mul_mem_supportedOn isCompact_singleton hS hT
  exact ofEnvelopingAlgebra_mem (A := A) ofLieAlgebra_mem_supportedOn u

end LieAlgebra

end TauCeti.CompactlySupportedDistribution
