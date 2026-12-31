/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.FiniteHecke
public import TauCeti.RepresentationTheory.Automorphic.FiniteHecke.Stage

/-!
# Constant terms of functions of uniform moderate growth

Let `G` be the archimedean group, `D` the group of finite adelic points, `H` a height on `G × D`,
and let `Γ` and `N` be subgroups of `G × D` such that `Γ ∩ N` is discrete and cocompact in `N`. The
constant term along `N` of a left `Γ`-invariant function `f` is

`f_N(g) = ∫ f(n g) dn` over `(Γ ∩ N) \ N`, for the measure of total mass one.

It is an average of `f(n g)` over `n` in a fixed compact subset of `N`, and multiplication by a
compact set changes a height by a bounded factor. Since the constant term commutes with the
enveloping algebra, it preserves uniform moderate growth, with the same exponent `r`: there is one
constant `C` such that `p_u(f_N) ≤ C * p_u(f)` for the seminorms
`p_u(f) = sup_x ‖R(u) f x‖ / H x ^ r` of all `u` in the enveloping algebra. So the constant term is
a continuous linear map from the space `UniformGrowthStage I H Γ J r` of functions of level `J` and
exponent `r` to the space of the same level and exponent for the group `N (Γ ∩ N_{G × D}(N))`,
under which `f_N` is left invariant. If `Γ` is the group of rational points of a reductive group and
`N` the group of adelic points of the unipotent radical of a parabolic subgroup `P`, this group
contains `N` and the rational points of `P`.

Beuzart-Plessis, Chaudouard and Zydor measure the growth of `f_N` by the infimum of the height over
the orbits of `N(𝔸) P(F)`. For `0 ≤ r` this is the same condition on a left invariant function, by
`TauCeti.UniformGrowthStage.norm_representation_le_of_mem`.

## Main definitions

* `TauCeti.UniformGrowthStage.constantTerm`: the constant term as a continuous linear map between
  the spaces of fixed level and exponent.
* `TauCeti.adelicSmoothFunctions.uniformModerateGrowthConstantTerm`: the constant term on the space
  of all functions of uniform moderate growth, as an intertwining map for right translation by
  `G × D`.

## Main results

* `TauCeti.adelicSmoothFunctions.constantTerm_mem_uniformGrowth`,
  `TauCeti.adelicSmoothFunctions.constantTerm_mem_uniformModerateGrowth`: preservation of growth.
* `TauCeti.UniformGrowthStage.exists_forall_seminorm_constantTerm_le`: the bound by one constant for
  all seminorms and all levels.
* `TauCeti.UniformGrowthStage.constantTerm_representation`,
  `TauCeti.UniformGrowthStage.constantTerm_rightTranslate`,
  `TauCeti.UniformGrowthStage.constantTerm_inclusion`: the constant term commutes with the
  enveloping algebra, with right translation and with the inclusions of the spaces.
* `TauCeti.UniformGrowthStage.constantTerm_finiteHecke`,
  `TauCeti.UniformGrowthStage.constantTerm_heckeAction`: it commutes with the finite Hecke
  operators.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.10, p. 19.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), Definition 6.13, p. 31.
-/

public section

noncomputable section

open Asymptotics LocallyConstant Representation
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {H H' : GroupHeight (G × D)} {Γ N : Subgroup (G × D)} {J J' : Subgroup D} {r r' : ℝ}
  [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace adelicSmoothFunctions

variable (H Γ N r) in
/-- **The derivatives of the constant term have the growth of those of the function**, with one
constant for all functions and all elements of the enveloping algebra: if `R(u) f` is bounded by
`A * H ^ r`, then `R(u) f_N` is bounded by `C * A * H ^ r`. -/
theorem exists_forall_norm_representation_constantTerm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : leftInvariant I Γ)
      (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (A : ℝ),
      (∀ x, ‖(representation ℂ _ (adelicSmoothFunctions I G D) u f).val x‖ ≤ A * H x ^ r) →
        ∀ x, ‖(representation ℂ _ (adelicSmoothFunctions I G D) u (constantTerm I Γ N f)).val x‖ ≤
          C * A * H x ^ r := by
  obtain ⟨C, hC, h⟩ := H.exists_forall_norm_constantTerm_le Γ N r
  refine ⟨C, hC, fun f u A hA ↦ ?_⟩
  rw [representation_constantTerm, coe_constantTerm]
  exact h (fun γ hγ ↦
    mem_leftInvariant_iff.1 (representation_mem_leftInvariant f.property u) γ hγ.1) hA

/-- **The constant term preserves uniform growth with the same exponent.** -/
theorem constantTerm_mem_uniformGrowth {f : leftInvariant I Γ}
    (hf : f.val ∈ uniformGrowth I H r) : constantTerm I Γ N f ∈ uniformGrowth I H r := by
  obtain ⟨C, -, h⟩ := exists_forall_norm_representation_constantTerm_le (I := I) H Γ N r
  rw [mem_uniformGrowth_iff_exists_norm_le H.nonneg] at hf ⊢
  intro u
  obtain ⟨A, hA⟩ := hf u
  exact ⟨C * A, h f u A hA⟩

/-- The constant term maps the functions of level `J` and exponent `r` to those of the same level
and exponent which are left invariant under `N` and under the elements of `Γ` normalising `N`. -/
theorem constantTerm_mem_uniformGrowthStage {f : leftInvariant I Γ}
    (hf : f.val ∈ uniformGrowthStage I H Γ J r) :
    constantTerm I Γ N f ∈
      uniformGrowthStage I H (N ⊔ Γ ⊓ Subgroup.normalizer (N : Set (G × D))) J r := by
  obtain ⟨hJ, -, hr⟩ := mem_uniformGrowthStage.1 hf
  refine mem_uniformGrowthStage.2 ⟨?_, constantTerm_mem_leftInvariant f,
    constantTerm_mem_uniformGrowth hr⟩
  rw [coe_constantTerm]
  exact constantTerm_mem_level (mem_leftInvariant_iff.2 fun γ hγ ↦
    mem_leftInvariant_iff.1 f.property γ hγ.1) hJ

/-- **The constant term preserves uniform moderate growth.** -/
theorem constantTerm_mem_uniformModerateGrowth {f : leftInvariant I Γ}
    (hf : f.val ∈ uniformModerateGrowth I H Γ) :
    constantTerm I Γ N f ∈
      uniformModerateGrowth I H (N ⊔ Γ ⊓ Subgroup.normalizer (N : Set (G × D))) := by
  obtain ⟨-, r, hr⟩ := (mem_uniformModerateGrowth H.one_le).1 hf
  exact (mem_uniformModerateGrowth H.one_le).2
    ⟨constantTerm_mem_leftInvariant f, r, constantTerm_mem_uniformGrowth hr⟩

variable (I H Γ N) in
/-- **The constant term on functions of uniform moderate growth**, as an intertwining map for right
translation by `G × D`. The constant terms are left invariant under `N` and under the elements of
`Γ` normalising `N`. -/
def uniformModerateGrowthConstantTerm :
    Representation.IntertwiningMap
      (uniformModerateGrowthSubrepresentation I Γ H).toRepresentation
      (uniformModerateGrowthSubrepresentation I
        (N ⊔ Γ ⊓ Subgroup.normalizer (N : Set (G × D))) H).toRepresentation where
  toLinearMap := ((constantTerm I Γ N).comp (Submodule.inclusion
    ((uniformModerateGrowthSubrepresentation_toSubmodule H).trans_le
      uniformModerateGrowth_le_leftInvariant))).codRestrict _ fun f ↦
    mem_uniformModerateGrowthSubrepresentation.2 <| constantTerm_mem_uniformModerateGrowth <|
      mem_uniformModerateGrowthSubrepresentation.1 f.property
  isIntertwining' y := LinearMap.ext fun f ↦ Subtype.ext <| by
    refine Eq.trans (congrArg (constantTerm I Γ N) (Subtype.ext ?_)) (rightTranslate_constantTerm y
      ⟨f.val, uniformModerateGrowth_le_leftInvariant
        (mem_uniformModerateGrowthSubrepresentation.1 f.property)⟩).symm
    simp

@[simp]
theorem coe_uniformModerateGrowthConstantTerm_apply
    (f : (uniformModerateGrowthSubrepresentation I Γ H).toSubmodule) :
    (uniformModerateGrowthConstantTerm I H Γ N f : adelicSmoothFunctions I G D) =
      constantTerm I Γ N ⟨f, uniformModerateGrowth_le_leftInvariant
        (mem_uniformModerateGrowthSubrepresentation.1 f.property)⟩ := by
  rfl

end adelicSmoothFunctions

namespace UniformGrowthStage

/-- The constant term as a linear map between stages, from which `constantTerm` is defined. -/
private def constantTermLinear : UniformGrowthStage I H Γ J r →ₗ[ℂ]
    UniformGrowthStage I H (N ⊔ Γ ⊓ Subgroup.normalizer (N : Set (G × D))) J r :=
  codRestrict (adelicSmoothFunctions.constantTerm I Γ N ∘ₗ toLeftInvariant I H Γ J r) fun f ↦
    constantTerm_mem_uniformGrowthStage (by simpa using toSmooth_mem f)

variable (I H Γ N r) in
private theorem exists_forall_seminorm_constantTermLinear_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Subgroup D)
      (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
      (f : UniformGrowthStage I H Γ J r),
      seminorm u (constantTermLinear (N := N) f) ≤ C * seminorm u f := by
  obtain ⟨C, hC, h⟩ := exists_forall_norm_representation_constantTerm_le (I := I) H Γ N r
  refine ⟨C, hC, fun J u f ↦ (seminorm_le_iff _ _).2 fun x ↦ ?_⟩
  rw [constantTermLinear, toSmooth_codRestrict, LinearMap.comp_apply]
  exact h _ u _ (by simpa using norm_representation_le u f) x

variable (I H Γ N J r) in
/-- **The constant term along `N` is continuous** on the functions of uniform moderate growth of
level `J` and exponent `r`. It preserves the level and the exponent, and its values are left
invariant under `N` and under the elements of `Γ` normalising `N`. -/
def constantTerm : UniformGrowthStage I H Γ J r →L[ℂ]
    UniformGrowthStage I H (N ⊔ Γ ⊓ Subgroup.normalizer (N : Set (G × D))) J r where
  toLinearMap := constantTermLinear
  cont := continuous_of_forall_exists_seminorm_le _ fun u ↦ by
    obtain ⟨C, -, hC⟩ := exists_forall_seminorm_constantTermLinear_le I H Γ N r
    exact ⟨u, C, hC J u⟩

@[simp]
theorem toSmooth_constantTerm (f : UniformGrowthStage I H Γ J r) :
    toSmooth I H _ J r (constantTerm I H Γ N J r f) =
      adelicSmoothFunctions.constantTerm I Γ N (toLeftInvariant I H Γ J r f) :=
  toSmooth_codRestrict _ _ f

variable (I H Γ N r) in
/-- **The constant term is bounded**, by one constant for the seminorms of all elements of the
enveloping algebra and for all levels. -/
theorem exists_forall_seminorm_constantTerm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Subgroup D)
      (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
      (f : UniformGrowthStage I H Γ J r),
      seminorm u (constantTerm I H Γ N J r f) ≤ C * seminorm u f :=
  exists_forall_seminorm_constantTermLinear_le I H Γ N r

/-- The constant term commutes with the enveloping algebra. -/
theorem constantTerm_representation
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J r) :
    constantTerm I H Γ N J r (UniformGrowthStage.representation I H Γ J r u f) =
      UniformGrowthStage.representation I H _ J r u (constantTerm I H Γ N J r f) :=
  ext <| by
    rw [toSmooth_constantTerm, toSmooth_representation, toSmooth_constantTerm,
      representation_constantTerm]
    exact congrArg _ (Subtype.ext (by simp))

/-- The constant term commutes with right translation, which conjugates the level. -/
theorem constantTerm_rightTranslate (y : G × D) (f : UniformGrowthStage I H Γ J r) :
    constantTerm I H Γ N _ r (UniformGrowthStage.rightTranslate y f) =
      UniformGrowthStage.rightTranslate y (constantTerm I H Γ N J r f) :=
  ext <| by
    rw [toSmooth_constantTerm, toSmooth_rightTranslate, toSmooth_constantTerm,
      rightTranslate_constantTerm]
    exact congrArg _ (Subtype.ext (by simp))

/-- The constant term commutes with the inclusions which shrink the level and enlarge the growth
condition. -/
theorem constantTerm_inclusion (hJ : J' ≤ J) (h : (fun x ↦ H x ^ r) =O[⊤] fun x ↦ H' x ^ r')
    (f : UniformGrowthStage I H Γ J r) :
    constantTerm I H' Γ N J' r' (inclusion le_rfl hJ h f) =
      inclusion le_rfl hJ h (constantTerm I H Γ N J r f) :=
  ext <| by
    rw [toSmooth_constantTerm, toSmooth_inclusion, toSmooth_constantTerm]
    exact congrArg _ (Subtype.ext (by simp))

/-- **The constant term commutes with the finite Hecke operators** `R(a)`. -/
theorem constantTerm_finiteHecke [T2Space D] (ν : HaarMeasureWithValues ℂ D) {J : OpenSubgroup D}
    {a : compactlySupported ℂ D ℂ}
    (ha : J' ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a)
    (f : UniformGrowthStage I H Γ J.toSubgroup r) :
    constantTerm I H Γ N J' r (finiteHecke ν ha f) =
      finiteHecke ν ha (constantTerm I H Γ N J.toSubgroup r f) :=
  ext <| by
    rw [toSmooth_constantTerm, toSmooth_finiteHecke, toSmooth_constantTerm,
      integratedAction_constantTerm]
    exact congrArg _ (Subtype.ext (by simp))

/-- **The constant term commutes with the action of the Hecke algebra** of the pair `(D, J)`. -/
theorem constantTerm_heckeAction (b : J.HeckeFunctionAlgebra ℂ)
    (f : UniformGrowthStage I H Γ J r) :
    constantTerm I H Γ N J r (heckeAction I H Γ J r b f) =
      heckeAction I H _ J r b (constantTerm I H Γ N J r f) :=
  ext <| by
    have hb := b.isHeckeFunction.finite_support
    rw [toSmooth_constantTerm, toSmooth_heckeAction, toSmooth_constantTerm,
      ← heckeOperator_apply_eq_heckeOp _ hb, heckeOperator_constantTerm]
    exact congrArg _ (Subtype.ext (by simp [heckeOperator_apply_eq_heckeOp _ hb]))

end UniformGrowthStage

end TauCeti
