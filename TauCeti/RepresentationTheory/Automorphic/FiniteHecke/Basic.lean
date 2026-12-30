/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RCLike
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.Convolution
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
public import TauCeti.RepresentationTheory.Smooth.Hecke.Module

/-!
# Finite Hecke operators on smooth functions of finite level

Let `G` be a real Lie group, `D` a topological group, for instance the archimedean and the finite
adelic points of a reductive group, and `ν` a complex-valued
Haar measure on `D`. A locally constant function `a` with compact support on `D` acts on the smooth
functions of finite level on `G × D` by

`R(a) f (x, t) = ∫ a(s) f (x, t s) dν(s)`.

This is the integrated action `TauCeti.HaarMeasureWithValues.integratedAction` of the smooth
representation `finiteRightTranslate I G D`, right translation in the finite variable, so
`R(a * b) = R(a) R(b)` is the general theorem
`TauCeti.HaarMeasureWithValues.integratedAction_convolution`. This file proves that the operators
`R(a)` respect the structures on smooth functions of finite level which enter the definition of
automorphic forms.

* `R(a)` commutes with the enveloping algebra and with right translation by `G`.
* `R(a)` preserves left invariance under a subgroup `Γ` of `G × D`, for instance the group of
  rational points, and it preserves uniform moderate growth with the same exponent.
* If `a` is left invariant under a subgroup `J`, then `R(a) f` has level `J`. The normalized
  indicator `e_J` of a compact open subgroup projects onto the functions of level `J`.
* If the double coset `J g J` is the disjoint union of the cosets `t i J`, then
  `R(1_{J g J}) f (x, t) = ν(J) * ∑ i, f (x, t * t i)` for `f` of level `J`. The cosets are left
  cosets of `J`, as `f` is translated on the right.

## Main definitions

* `TauCeti.adelicSmoothFunctions.finiteUniformModerateGrowth I Γ K`: the functions of uniform
  moderate growth for a height `K` which are left invariant under `Γ`, as a smooth representation
  of `D`.
* `TauCeti.adelicSmoothFunctions.finiteHeckeAction I Γ ν K`: the action of the Hecke algebra of `D`
  on this space, a homomorphism of non-unital algebras.

## Main results

* `TauCeti.adelicSmoothFunctions.integratedAction_normalizedIndicator_eq_self_iff_mem_level`: `e_J`
  fixes exactly the functions of level `J`.
* `TauCeti.adelicSmoothFunctions.integratedAction_ofMeasureRCLike_apply`: the values of `R(a) f`
  as Bochner integrals.
* `TauCeti.adelicSmoothFunctions.integratedAction_representation`,
  `TauCeti.adelicSmoothFunctions.integratedAction_rightTranslate`: `R(a)` commutes with the
  enveloping algebra and with `G`.
* `TauCeti.adelicSmoothFunctions.integratedAction_mem_uniformGrowth`,
  `TauCeti.adelicSmoothFunctions.integratedAction_mem_uniformModerateGrowth`: `R(a)` preserves
  uniform growth.
* `TauCeti.adelicSmoothFunctions.integratedAction_indicatorDoubleCoset_apply`: the operator of a
  double coset as a sum over cosets.

## References

* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §3.4, p. 18.
* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.8, p. 18.
-/

public section

noncomputable section

open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.adelicSmoothFunctions

open Asymptotics LocallyConstant HaarMeasureWithValues MeasureTheory Representation
  TauCeti.UniversalEnvelopingAlgebra

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G]
  {D : Type*} [Group D] [TopologicalSpace D]

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul D] (ν : HaarMeasureWithValues ℂ D)
  (a : compactlySupported ℂ D ℂ)

/-- The finite Hecke operators commute with every operator which acts on the archimedean slices. -/
theorem integratedAction_onSlices (T : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : adelicSmoothFunctions I G D) :
    integratedAction ν (finiteRightTranslate I G D) a (onSlices I G D T f) =
      onSlices I G D T (integratedAction ν (finiteRightTranslate I G D) a f) :=
  (map_integratedAction ν (finiteRightTranslate I G D)
    ((onSlices I G D T).intertwiningMap_of_isIntertwiningMap _ _
      fun t f ↦ (finiteRightTranslate_onSlices t T f).symm) a f).symm

/-- A test function `a` acts on constants by its integral: `R(a) c = (∫ a dν) c`. -/
@[simp]
theorem integratedAction_algebraMap (c : ℂ) :
    integratedAction ν (finiteRightTranslate I G D) a
        (algebraMap ℂ (adelicSmoothFunctions I G D) c) =
      algebraMap ℂ (adelicSmoothFunctions I G D) (ν.integral a * c) := by
  have h := map_integratedAction ν (trivial ℂ D ℂ) (σ := finiteRightTranslate I G D)
    ((Algebra.linearMap ℂ (adelicSmoothFunctions I G D)).intertwiningMap_of_isIntertwiningMap _ _
      fun t c ↦ Subtype.ext (funext fun p ↦ by simp)) a c
  rw [integratedAction_trivial] at h
  exact h.symm

/-- If `J` fixes the test function `a` under left translation, then `R(a) f` has level `J`. -/
theorem integratedAction_mem_level [T2Space D] {J : Subgroup D}
    (ha : J ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a) (f : adelicSmoothFunctions I G D) :
    (integratedAction ν (finiteRightTranslate I G D) a f).val ∈ level I G J :=
  mem_level_iff_le_stabilizer.2 <|
    le_stabilizer_integratedAction ν _ (fun _ hu ↦ mem_stabilizer.1 (ha hu)) f

/-- The finite Hecke operators commute with right translation by the archimedean group. -/
theorem integratedAction_rightTranslate [Monoid G] [ContMDiffMul I ∞ G] (g : G)
    (f : adelicSmoothFunctions I G D) :
    integratedAction ν (finiteRightTranslate I G D) a (rightTranslate I G D (g, 1) f) =
      rightTranslate I G D (g, 1) (integratedAction ν (finiteRightTranslate I G D) a f) :=
  (map_integratedAction ν (finiteRightTranslate I G D)
    ((rightTranslate I G D (g, 1)).intertwiningMap_of_isIntertwiningMap _ _ fun t f ↦ by
      simp only [← rightTranslate_one_mk, ← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul,
        mul_one]) a f).symm

/-- The finite Hecke operators preserve left invariance under a subgroup `Γ` of `G × D`. -/
theorem integratedAction_mem_leftInvariant [Group G] [ContMDiffMul I ∞ G]
    {Γ : Subgroup (G × D)} {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariant I Γ) :
    integratedAction ν (finiteRightTranslate I G D) a f ∈ leftInvariant I Γ :=
  integratedAction_mem ν _ (fun t f hf ↦ by
    simpa using rightTranslate_mem_leftInvariant hf (1, t)) a hf

end SeparatelyContinuousMul

section TopologicalGroup

variable [IsTopologicalGroup D]

section Measure

variable [T2Space D] (a : compactlySupported ℂ D ℂ) [MeasurableSpace D] [BorelSpace D]
  (m : Measure D) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m]

/-- **The values of a finite Hecke operator.** For the Haar measure defined by a left-invariant
measure `m`, `R(a) f (x, t) = ∫ a(s) f (x, t s) dm(s)`. -/
theorem integratedAction_ofMeasureRCLike_apply (f : adelicSmoothFunctions I G D) (p : G × D) :
    (integratedAction (ofMeasureRCLike ℂ m) (finiteRightTranslate I G D) a f).val p =
      ∫ t, a.val t * f.val (p.1, p.2 * t) ∂m := by
  let ev : adelicSmoothFunctions I G D →ₗ[ℂ] ℂ :=
    LinearMap.proj p ∘ₗ (adelicSmoothFunctions I G D).val.toLinearMap
  have h := (ofMeasureRCLike ℂ m).integral_comp_comm ev
    ((finiteRightTranslate I G D).orbitIntegrand a f)
  rw [integral_ofMeasureRCLike, ← integratedAction_apply] at h
  simpa [ev] using h.symm

end Measure

variable (ν : HaarMeasureWithValues ℂ D) {J : OpenSubgroup D} (hJ : IsCompact (J : Set D))

/-- The normalized indicator `e_J` of a compact open subgroup `J` fixes exactly the functions of
level `J`. With `integratedAction_mem_level` it is a projection onto them. -/
theorem integratedAction_normalizedIndicator_eq_self_iff_mem_level [T2Space D]
    (h : IsUnit (ν (J.toCompactOpens hJ))) {f : adelicSmoothFunctions I G D} :
    integratedAction ν (finiteRightTranslate I G D)
        (HeckeAlgebra.normalizedIndicator ν J hJ h).toCompactlySupported f = f ↔
      f.val ∈ level I G J.toSubgroup := by
  rw [integratedAction_normalizedIndicator_eq_self_iff,
    mem_level_iff_le_stabilizer]
  exact forall₂_congr fun _ _ ↦ mem_stabilizer.symm

/-- **The Hecke operator of a double coset.** Let `J g J` be the disjoint union of the cosets
`t i J`. On a function `f` of level `J` the indicator of `J g J` acts by
`R(1_{J g J}) f (x, t) = ν(J) * ∑ i, f (x, t * t i)`. -/
theorem integratedAction_indicatorDoubleCoset_apply {g : D}
    [(ConjAct.toConjAct g • J.toSubgroup).IsFiniteRelIndex J.toSubgroup]
    {ι : Type*} [Fintype ι] {t : ι → D}
    (ht : J.toSubgroup.IsCosetSystem J.toSubgroup g t) {f : adelicSmoothFunctions I G D}
    (hf : f.val ∈ level I G J.toSubgroup) (p : G × D) :
    (integratedAction ν (finiteRightTranslate I G D)
      (Subgroup.HeckeFunctionAlgebra.toCompactlySupported J hJ
        (.indicatorDoubleCoset J.toSubgroup ℂ g)) f).val p =
      ν (J.toCompactOpens hJ) * ∑ i, f.val (p.1, p.2 * t i) := by
  have hf' (u : D) (hu : u ∈ J) : finiteRightTranslate I G D u f = f :=
    mem_stabilizer.1 (mem_level_iff_le_stabilizer.1 hf hu)
  rw [Subgroup.HeckeFunctionAlgebra.integratedAction_toCompactlySupported J hJ ν _ _ hf',
    heckeOp_indicatorDoubleCoset, doubleCosetOperator_apply_eq_finsum_of_isCosetSystem ht
      (mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun u hu ↦ hf' u hu),
    finsum_eq_sum_of_fintype]
  simp

end TopologicalGroup

end Manifold

/-! ### Uniform growth -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H : G × D → ℝ} {N : ℝ} {Γ : Subgroup (G × D)} {J : Subgroup D}
  {f : adelicSmoothFunctions I G D}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul D] (ν : HaarMeasureWithValues ℂ D)
  (a : compactlySupported ℂ D ℂ)

/-- The finite Hecke operators commute with the enveloping algebra. -/
theorem integratedAction_representation
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : adelicSmoothFunctions I G D) :
    integratedAction ν (finiteRightTranslate I G D) a
        (representation ℂ _ (adelicSmoothFunctions I G D) u f) =
      representation ℂ _ (adelicSmoothFunctions I G D) u
        (integratedAction ν (finiteRightTranslate I G D) a f) := by
  simp only [representation_eq_onSlices, AlgHom.comp_apply, integratedAction_onSlices]

/-- **The finite Hecke operators preserve the growth exponent**, if the translates of `H ^ N` by
`D` are `O(H ^ N)`. This holds for every height, by `GroupHeight.isBigO_rpow_comp_mul_right`. -/
theorem integratedAction_mem_uniformGrowth
    (hH : ∀ t : D, (fun x ↦ H (x * (1, t)) ^ N) =O[⊤] fun x ↦ H x ^ N)
    (hf : f ∈ uniformGrowth I H N) :
    integratedAction ν (finiteRightTranslate I G D) a f ∈ uniformGrowth I H N :=
  integratedAction_mem ν _ (fun t f hf ↦ by
    simpa using rightTranslate_mem_uniformGrowth (1, t) (hH t) hf) a hf

/-- If `J` fixes the test function `a` under left translation, then `R(a)` maps the left
`Γ`-invariant functions of uniform growth `H ^ N`, of any level, to those of level `J`. -/
theorem integratedAction_mem_uniformGrowthStage [T2Space D]
    (ha : J ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a)
    (hH : ∀ t : D, (fun x ↦ H (x * (1, t)) ^ N) =O[⊤] fun x ↦ H x ^ N)
    (hfΓ : f ∈ leftInvariant I Γ) (hf : f ∈ uniformGrowth I H N) :
    integratedAction ν (finiteRightTranslate I G D) a f ∈ uniformGrowthStage I H Γ J N :=
  mem_uniformGrowthStage.2 ⟨integratedAction_mem_level ν a ha f,
    integratedAction_mem_leftInvariant ν a hfΓ, integratedAction_mem_uniformGrowth ν a hH hf⟩

/-- **The finite Hecke operators preserve uniform moderate growth**, if `1 ≤ H` and the translates
of `H` by `D` are polynomially bounded by `H`. -/
theorem integratedAction_mem_uniformModerateGrowth (hH : ∀ x, 1 ≤ H x)
    (hH' : ∀ t : D, HasModerateGrowth H fun x ↦ H (x * (1, t)))
    (hf : f ∈ uniformModerateGrowth I H Γ) :
    integratedAction ν (finiteRightTranslate I G D) a f ∈ uniformModerateGrowth I H Γ :=
  integratedAction_mem ν _ (fun t f hf ↦ by
    simpa using rightTranslate_mem_uniformModerateGrowth hH (1, t) (hH' t) hf) a hf

variable (I Γ) in
/-- The functions of uniform moderate growth for a height `K` which are left invariant under `Γ`, as
a subrepresentation of the right translations by `D`. -/
def finiteUniformModerateGrowth (K : GroupHeight (G × D)) :
    Subrepresentation (finiteRightTranslate I G D) where
  toSubmodule := uniformModerateGrowth I K Γ
  apply_mem_toSubmodule t f hf := by
    simpa using rightTranslate_mem_uniformModerateGrowth K.one_le (1, t)
      ((HasModerateGrowth.iff_isBigO K.nonneg).2
        ⟨1, zero_le_one, by simpa using K.isBigO_rpow_comp_mul_right 1 (1, t)⟩) hf

@[simp]
theorem finiteUniformModerateGrowth_toSubmodule (K : GroupHeight (G × D)) :
    (finiteUniformModerateGrowth I Γ K).toSubmodule = uniformModerateGrowth I K Γ :=
  (rfl)

@[simp]
theorem mem_finiteUniformModerateGrowth {K : GroupHeight (G × D)} :
    f ∈ finiteUniformModerateGrowth I Γ K ↔ f ∈ uniformModerateGrowth I K Γ :=
  Iff.rfl

end SeparatelyContinuousMul

section TopologicalGroup

variable [IsTopologicalGroup D] [T2Space D] (ν : HaarMeasureWithValues ℂ D)

variable (I Γ) in
/-- **The finite Hecke action on the functions of uniform moderate growth** which are left invariant
under `Γ`: the Hecke algebra of `D` acts by `R(a) f (x, t) = ∫ a(s) f (x, t s) dν(s)`, and
convolution acts by composition. -/
def finiteHeckeAction (K : GroupHeight (G × D)) :
    HeckeAlgebra ν →ₙₐ[ℂ] Module.End ℂ (finiteUniformModerateGrowth I Γ K).toSubmodule :=
  integratedActionHom ν (finiteUniformModerateGrowth I Γ K).toRepresentation

@[simp]
theorem coe_finiteHeckeAction_apply (K : GroupHeight (G × D)) (b : HeckeAlgebra ν)
    (f : (finiteUniformModerateGrowth I Γ K).toSubmodule) :
    (finiteHeckeAction I Γ ν K b f : adelicSmoothFunctions I G D) =
      integratedAction ν (finiteRightTranslate I G D) b.toCompactlySupported f := by
  rw [finiteHeckeAction, integratedActionHom_apply, coe_integratedAction_toRepresentation]

end TopologicalGroup

end TauCeti.adelicSmoothFunctions
