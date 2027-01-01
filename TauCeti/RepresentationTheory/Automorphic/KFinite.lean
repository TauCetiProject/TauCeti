/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
public import TauCeti.RepresentationTheory.GKModule.CommutingAction

/-!
# The joint module of compact-finite smooth functions of finite level

Let `G` be the archimedean group, `D` the group of finite adelic points and `κ : K → G` a
homomorphism, such as the inclusion of a maximal compact subgroup. The smooth functions of finite
level on `G × D` whose right translates by `K` span a finite-dimensional space are stable under
right differentiation, right translation by `K` and right translation by `D`. They form a
`(𝔤, K)`-module with a commuting smooth action of `D`, for the complexified Lie algebra `𝔤` of `G`.

This is the ambient joint module for the spaces of functions in the theory of automorphic forms:
automorphic forms, cusp forms and the functions induced from a parabolic subgroup are jointly stable
submodules of it. No invariance, growth or finiteness under the centre is imposed here.

## Main definitions

* `TauCeti.adelicSmoothFunctions.kFiniteFunctions κ`: the space of functions, with its action of
  the complexified Lie algebra.
* `TauCeti.adelicSmoothFunctions.kFiniteModule κ`: the `(𝔤, K)`-module.
* `TauCeti.adelicSmoothFunctions.kFiniteAction κ`: the commuting action of `D`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.2 and 4.6.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct
open Manifold

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {K : Type*} [Monoid K]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [CompleteSpace E] [FiniteDimensional ℝ E]

variable (I D) in
/-- The smooth functions of finite level whose right translates by `K` span a finite-dimensional
space, as a module for the complexified Lie algebra. -/
def kFiniteFunctions (κ : K →* G) :
    LieSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) where
  toSubmodule := (Representation.gFiniteSubrepresentation
    ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp κ))).toSubmodule
  lie_mem {X f} hf := by
    refine (Representation.mem_gFiniteSubrepresentation _).2 (Representation.IsGFinite.lie
      (Ad := (Lie.complexAd I G).comp κ) (fun k X f ↦ ?_)
      ((Representation.mem_gFiniteSubrepresentation _).1 hf) X)
    simpa using rightTranslate_lie (κ k, 1) X f

variable {κ : K →* G} {f : adelicSmoothFunctions I G D}

/-! These instances are shortcuts for the general ones on Lie submodules. Without them the search
first explores the ring structure of `adelicSmoothFunctions I G D`, and it can time out. -/

instance instAddCommGroupKFiniteFunctions : AddCommGroup (kFiniteFunctions I D κ) :=
  AddSubgroupClass.toAddCommGroup _

instance instAddCommMonoidKFiniteFunctions : AddCommMonoid (kFiniteFunctions I D κ) :=
  AddCommGroup.toAddCommMonoid

instance instModuleKFiniteFunctions : Module ℂ (kFiniteFunctions I D κ) :=
  SubmoduleClass.module _

@[simp]
theorem mem_kFiniteFunctions : f ∈ kFiniteFunctions I D κ ↔
    Representation.IsGFinite ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp κ)) f :=
  Representation.mem_gFiniteSubrepresentation _

/-- Compact-finiteness means that the right translates by `K` span a finite-dimensional space. -/
theorem mem_kFiniteFunctions_iff_finiteDimensional_span : f ∈ kFiniteFunctions I D κ ↔
    FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k ↦ rightTranslate I G D (κ k, 1) f)) :=
  mem_kFiniteFunctions.trans (Representation.isGFinite_iff _ f)

/-- Right translation by `K` and by the finite adelic points preserves compact-finiteness. -/
theorem rightTranslate_mem_kFiniteFunctions (hf : f ∈ kFiniteFunctions I D κ) (k : K) (t : D) :
    rightTranslate I G D (κ k, t) f ∈ kFiniteFunctions I D κ := by
  have h : rightTranslate I G D (κ k, t) f =
      rightTranslate I G D (κ k, 1) (rightTranslate I G D (1, t) f) := by
    rw [rightTranslate_rightTranslate, Prod.mk_mul_mk, mul_one, one_mul]
  rw [mem_kFiniteFunctions] at hf ⊢
  rw [h]
  refine Representation.IsGFinite.apply (ρ := (rightTranslate I G D).comp
    ((MonoidHom.inl G D).comp κ)) (hf.map ⟨rightTranslate I G D (1, t), fun a ↦ ?_⟩) k
  exact (((MonoidHom.commute_inl_inr (κ a) t).symm).map (rightTranslate I G D)).eq

variable (I D) in
/-- The compact-finite smooth functions of finite level as a `(𝔤, K)`-module: `𝔤` acts by right
differentiation and `K` by right translation. -/
def kFiniteModule (κ : K →* G) :
    GKModule ((Lie.complexAd I G).comp κ) (kFiniteFunctions I D κ) where
  ρ := (Representation.gFiniteSubrepresentation
    ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp κ))).toRepresentation
  map_lie k X f := Subtype.ext (rightTranslate_lie (κ k, 1) X f.val)
  isGFinite := Representation.isGFinite_gFiniteSubrepresentation _

/-! As for `kFiniteFunctions`, the next instances are shortcuts for the general ones. -/

section Submodule

variable (U : GKSubmodule (kFiniteModule I D κ))

instance instAddCommGroupGKSubmodule : AddCommGroup U.toLieSubmodule :=
  AddSubgroupClass.toAddCommGroup _

instance instAddCommMonoidGKSubmodule : AddCommMonoid U.toLieSubmodule :=
  AddCommGroup.toAddCommMonoid

instance instModuleGKSubmodule : Module ℂ U.toLieSubmodule :=
  SubmoduleClass.module _

end Submodule

@[simp]
theorem coe_kFiniteModule_ρ_apply (k : K) (f : kFiniteFunctions I D κ) :
    ((kFiniteModule I D κ).ρ k f).val = rightTranslate I G D (κ k, 1) f.val :=
  (rfl)

variable (I D) in
/-- The finite adelic points act on the compact-finite functions by right translation, commuting
with the `(𝔤, K)`-module structure. -/
def kFiniteAction (κ : K →* G) : (kFiniteModule I D κ).CommutingAction D where
  ρ := (finiteRightTranslate I G D).subrepresentation (kFiniteFunctions I D κ).toSubmodule
    fun t f hf ↦ by
      simpa using rightTranslate_mem_kFiniteFunctions hf 1 t
  map_lie t X f := Subtype.ext (finiteRightTranslate_lie t X f.val)
  map_ρ t k f := Subtype.ext (finiteRightTranslate_rightTranslate t (κ k) f.val)

@[simp]
theorem coe_kFiniteAction_ρ_apply (t : D) (f : kFiniteFunctions I D κ) :
    ((kFiniteAction I D κ).ρ t f).val = finiteRightTranslate I G D t f.val :=
  (rfl)

/-- Every function has an open level, so the action of the finite adelic points is smooth. -/
instance [SeparatelyContinuousMul D] : (kFiniteAction I D κ).ρ.IsSmooth :=
  Representation.IsSmooth.of_injective (σ := finiteRightTranslate I G D)
    ⟨(kFiniteFunctions I D κ).toSubmodule.subtype, fun _ ↦ rfl⟩
    (kFiniteFunctions I D κ).toSubmodule.injective_subtype

end TauCeti.adelicSmoothFunctions
