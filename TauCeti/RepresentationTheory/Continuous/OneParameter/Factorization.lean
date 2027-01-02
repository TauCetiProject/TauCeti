/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import TauCeti.RepresentationTheory.Continuous.OneParameter.Restriction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Distribution.DixmierMalliavin.Flow
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.RepresentationTheory.Continuous.SmoothOrbit
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Complete
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.JointContinuity
import TauCeti.RepresentationTheory.Continuous.OneParameter.StrongContinuity

/-!
# Factorization of smooth vectors along a one-parameter subgroup

Let `π` be a strongly continuous representation of a Lie group `G` on a Banach space and `X` an
element of the Lie algebra. For every `ε > 0`, each smooth vector `v` can be written as
`π_X(g) η - π_X(h) v`, where `π_X(g) = ∫ g(t) π(exp (t X)) dt`, the functions `g` and `h` are smooth
with support in `[0, ε]`, and `η` is again a smooth vector for the whole group.

The same holds for a representation on a Fréchet space and every vector `v`, if all vectors
are differentiable along `X`. In that case `η` need not be smooth for the whole group, and the
identity is stated after applying continuous linear maps to Banach spaces.

The vector `η` is the limit of the products `∏_{j < n} (1 - b j X) X² v`, taken in the Fréchet space
or in the complete space of smooth vectors, for coefficients `b j` small enough for both this
convergence and the construction of `g` and `h`
(`TauCeti.DixmierMalliavin.exists_forall_eq_integral_sub_integral`).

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

open Filter MeasureTheory Set TauCeti TauCeti.DixmierMalliavin Topology
open scoped ContDiff Manifold

namespace ContRepresentation

section Frechet

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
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
    (hX : ∀ v, ∃ w, Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X)) v - v))
      (𝓝[≠] 0) (𝓝 w)) (v : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g h : ℝ → ℝ) (η : V), ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧
      tsupport g ⊆ Icc 0 ε ∧ tsupport h ⊆ Icc 0 ε ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : V →L[ℝ] F),
        T v = (∫ t, g t • T (π (mulInvariantExp (I := I) (t • X)) η)) -
          ∫ t, h t • T (π (mulInvariantExp (I := I) (t • X)) v) := by
  have : BaireSpace V := baireSpace_of_complete_isUniformAddGroup
  obtain ⟨p, hp⟩ := PolynormableSpace.exists_withSeminorms_nat ℝ V
  -- The operators `π(exp (t X))` are real linear, and the limits define a linear map `A`.
  let U (t : ℝ) : V →L[ℝ] V := (π (mulInvariantExp (I := I) (t • X)) : V →+ V).toRealLinearMap
    (π _).continuous
  have hU (t : ℝ) (w : V) : U t w = π (mulInvariantExp (I := I) (t • X)) w := rfl
  have hUc : Continuous fun q : ℝ × V ↦ U q.1 q.2 :=
    ContinuousLinearMap.continuous_uncurry_of_barrelledSpace
      fun w ↦ continuous_apply_mulInvariantExp_smul (hX w).choose_spec
  choose A₀ hA₀ using hX
  let A : V →ₗ[ℝ] V :=
    { toFun := A₀
      map_add' v w := tendsto_nhds_unique (hA₀ (v + w)) <| ((hA₀ v).add (hA₀ w)).congr fun t ↦ by
        simp only [← hU, map_add]; module
      map_smul' c v := tendsto_nhds_unique (hA₀ (c • v)) <| ((hA₀ v).const_smul c).congr fun t ↦ by
        simp only [← hU, map_smul]; module }
  obtain ⟨g, h, η, hg, hh, hgs, hhs, key⟩ :=
    exists_forall_eq_integral_sub_integral.{u} hp A v hε
  refine ⟨g, h, η, hg, hh, hgs, hhs, fun {F} _ _ _ T ↦ ?_⟩
  have := key (fun t ↦ (T ∘L U t).toLinearMap) (T.continuous.comp hUc) fun w t ↦ ?_
  · simpa [hU, mulInvariantExp_zero] using this
  · have h0 := hasDerivAt_comp_orbit (hA₀ w) T (mulInvariantExp (I := I) (t • X))
    rw [← sub_self t] at h0
    refine (h0.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    simp [hU, ← mulInvariantExp_add_smul]

end Frechet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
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
    ∃ (g h : ℝ → ℝ) (η : lieSmoothVectors I π), ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧
      tsupport g ⊆ Icc 0 ε ∧ tsupport h ⊆ Icc 0 ε ∧
      (v : V) = (∫ t, g t • π (lieExp (t • X)) (η : V)) -
        ∫ t, h t • π (lieExp (t • X)) (v : V) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation (BoundarylessManifold.isInteriorPoint (I := I))
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  have : CompleteSpace (LieSmoothSpace I π b) := LieSmoothSpace.completeSpace_basis hπ b
  let A := LieSmoothSpace.derivative I π b X (b.mem_span X)
  -- The orbit map is jointly continuous on the space of smooth vectors.
  have hcont : Continuous fun p : ℝ × LieSmoothSpace I π b ↦
      π (lieExp (p.1 • X)) (p.2.toSmooth : V) := by
    have := (LieSmoothSpace.inclusion I π b).continuous.comp
      ((LieSmoothSpace.continuous_contRepresentation hπ b.span_eq).comp
        ((continuous_lieExp_smul X).prodMap continuous_id))
    simpa only [Function.comp_def, LieSmoothSpace.inclusion_apply,
      LieSmoothSpace.toSmooth_contRepresentation_apply, coe_lieSmoothVectorsAction_apply,
      Prod.map_fst, Prod.map_snd, id_eq] using this
  obtain ⟨g, h, η, hg, hh, hgs, hhs, key⟩ := exists_forall_eq_integral_sub_integral
    ((LieSmoothSpace.withSeminorms I π b).restrictScalars ℝ) (A.toLinearMap.restrictScalars ℝ)
    (.ofSmooth v) hε
  refine ⟨g, h, η.toSmooth, hg, hh, hgs, hhs, ?_⟩
  simpa using key (fun t ↦ ((π (lieExp (t • X)) : V →L[𝕜] V).toLinearMap ∘ₗ
    (LieSmoothSpace.inclusion I π b).toLinearMap).restrictScalars ℝ) (by simpa using hcont)
    fun w t ↦ by
      simpa [A] using
        ((mem_lieSmoothVectors I π).1 w.toSmooth.property).hasDerivAt_lieExp_smul_orbit X t

end ContRepresentation
