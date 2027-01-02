/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Distribution.DixmierMalliavin.Flow
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.RepresentationTheory.Continuous.SmoothOrbit
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Complete
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Slope
import TauCeti.RepresentationTheory.Continuous.OneParameter.StrongContinuity

/-!
# Factorization of smooth vectors along a one-parameter subgroup

Let `π` be a strongly continuous representation of a Lie group `G` on a Banach space and `X` an
element of the Lie algebra. For every `ε > 0`, each smooth vector `v` can be written as
`π_X(g) η - π_X(h) v`, where `π_X(g) = ∫ g(t) π(exp (t X)) dt`, the functions `g` and `h` are smooth
with support in `[0, ε]`, and `η` is again a smooth vector for the whole group.

This is the special case of the space of smooth vectors in the factorization for a representation on
a Fréchet space, which holds for every vector `v` if all vectors are differentiable along `X`. There
the identity is stated after applying continuous linear maps to Banach spaces.

The vector `η` is the limit of the products `∏_{j < n} (1 - b j X) X² v`, taken in the Fréchet
space, for coefficients `b j` small enough for both this convergence and the construction of `g` and
`h` (`WithSeminorms.exists_forall_eq_integral_sub_integral`).

## Main results

* `ContRepresentation.exists_forall_apply_eq_integral_mulInvariantExp_smul_sub`: the factorization
  in a Fréchet space.
* `ContRepresentation.exists_eq_integral_lieExp_smul_sub`: the factorization of a smooth vector in a
  Banach space.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, Theorem 3.3.
* [English translation, *Factorizations of infinitely differentiable functions and smooth
  vectors*](https://faculty.gvsu.edu/alayontf/notes/dixmier_malliavin.pdf).
-/

public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace ContRepresentation

section Frechet

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [Module ℝ V] [Module R V]
  [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
  [FirstCountableTopology V] [CompleteSpace V] [T2Space V] {π : ContRepresentation R G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-- **Factorization along a one-parameter subgroup in a Fréchet space.** Let `π` be a representation
of a Lie group by continuous linear operators on a Fréchet space `V` and `X` an element of the Lie
algebra such that the difference quotients `t⁻¹ (π(exp (t X)) v - v)` converge for every `v`. For
`v : V` and `ε > 0` there are smooth functions `g`, `h` supported in `[0, ε]` and a vector `η` such
that `v = ∫ g(t) π(exp (t X)) η dt - ∫ h(t) π(exp (t X)) v dt`. The identity is stated after
applying a continuous linear map `T` to a Banach space; `g`, `h` and `η` do not depend on `T`. -/
theorem exists_forall_apply_eq_integral_mulInvariantExp_smul_sub
    {X : GroupLieAlgebra I G}
    (hX : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      ∀ v, ∃ w, Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X)) v - v))
        (𝓝[≠] 0) (𝓝 w)) (v : V) {ε : ℝ} (hε : 0 < ε) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ∃ (g h : ℝ → ℝ) (η : V), ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧
      tsupport g ⊆ Icc 0 ε ∧ tsupport h ⊆ Icc 0 ε ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : V →L[ℝ] F),
        T v = (∫ t, g t • T (π (mulInvariantExp (I := I) (t • X)) η)) -
          ∫ t, h t • T (π (mulInvariantExp (I := I) (t • X)) v) := by
  intro _
  have : BaireSpace V := baireSpace_of_complete_isUniformAddGroup
  obtain ⟨p, hp⟩ := PolynormableSpace.exists_withSeminorms_nat ℝ V
  -- The operators `π(exp (t X))` are real linear, and the limits define a linear map `A`.
  let U (t : ℝ) : V →L[ℝ] V := (π (mulInvariantExp (I := I) (t • X)) : V →+ V).toRealLinearMap
    (π _).continuous
  have hU (t : ℝ) (w : V) : U t w = π (mulInvariantExp (I := I) (t • X)) w := by simp [U]
  have hUc : Continuous fun q : ℝ × V ↦ U q.1 q.2 := by
    simpa only [hU] using continuous_uncurry_mulInvariantExp_smul fun w ↦
      continuous_apply_mulInvariantExp_smul (hX w).choose_spec
  choose A₀ hA₀ using hX
  let A : V →ₗ[ℝ] V := linearMapOfTendsto A₀
    (fun t : ℝ ↦ t⁻¹ • ((U t).toLinearMap - LinearMap.id))
    (tendsto_pi_nhds.2 fun w ↦ (hA₀ w).congr fun t ↦ by simp [hU])
  have hA (w : V) : A w = A₀ w := by simp [A]
  obtain ⟨g, h, η, hg, hh, hgs, hhs, key⟩ :=
    hp.exists_forall_eq_integral_sub_integral.{u} A v hε
  refine ⟨g, h, η, hg, hh, hgs, hhs, fun {F} _ _ _ T ↦ ?_⟩
  have := key (fun t ↦ (T ∘L U t).toLinearMap) (T.continuous.comp hUc) fun w t ↦ ?_
  · simpa [hU, mulInvariantExp_zero] using this
  · have h0 := hasDerivAt_comp_orbit (hA w ▸ hA₀ w) T (mulInvariantExp (I := I) (t • X))
    rw [← sub_self t] at h0
    refine (h0.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    simp [hU, ← mulInvariantExp_add_smul]

end Frechet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V] {π : ContRepresentation 𝕜 G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Factorization of a smooth vector along a one-parameter subgroup.** Let `π` be a strongly
continuous representation of a Lie group on a Banach space, `v` a smooth vector, `X` an element of
the Lie algebra and `ε > 0`. There are smooth functions `g`, `h` supported in `[0, ε]` and a smooth
vector `η` such that `v = ∫ g(t) π(exp (t X)) η dt - ∫ h(t) π(exp (t X)) v dt`. -/
theorem exists_eq_integral_lieExp_smul_sub [CompleteSpace V] (hπ : ∀ v, Continuous fun g ↦ π g v)
    (X : LeftInvariantDerivation I G) (v : lieSmoothVectors I π) {ε : ℝ} (hε : 0 < ε) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ∃ (g h : ℝ → ℝ) (η : lieSmoothVectors I π), ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧
      tsupport g ⊆ Icc 0 ε ∧ tsupport h ⊆ Icc 0 ε ∧
      (v : V) = (∫ t, g t • π (lieExp (t • X)) (η : V)) -
        ∫ t, h t • π (lieExp (t • X)) (v : V) := by
  intro _
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation (BoundarylessManifold.isInteriorPoint (I := I))
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  have : CompleteSpace (LieSmoothSpace I π b) := LieSmoothSpace.completeSpace_basis hπ b
  -- Apply the theorem for Fréchet spaces to the space of smooth vectors.
  have hX := LieSmoothSpace.tendsto_slope_contRepresentation (π := π) b.span_eq X
  simp only [lieExp_smul_eq_mulInvariantExp] at hX ⊢
  obtain ⟨g, h, η, hg, hh, hgs, hhs, key⟩ :=
    exists_forall_apply_eq_integral_mulInvariantExp_smul_sub (fun w ↦ ⟨_, hX w⟩) (.ofSmooth v) hε
  refine ⟨g, h, η.toSmooth, hg, hh, hgs, hhs, ?_⟩
  simpa using key ((LieSmoothSpace.inclusion I π b).restrictScalars ℝ)

end ContRepresentation
