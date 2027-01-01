/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
public import TauCeti.RepresentationTheory.GKModule.CommutingAction
import TauCeti.RepresentationTheory.Compact.Semisimple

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
* `TauCeti.adelicSmoothFunctions.realization U`: a `(𝔤, K)`-submodule `U` as a space of functions.
* `TauCeti.adelicSmoothFunctions.kFiniteGKSubmodule S`: the `(𝔤, K)`-submodule of the
  compact-finite members of a stable space `S` of functions.

## Main results

* `TauCeti.adelicSmoothFunctions.isSemisimpleRepresentation_kFiniteModule`: `K` acts semisimply if
  its image in `G` is compact.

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

variable [FiniteDimensional ℝ E]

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

/-! The next instances are shortcuts for the general ones on Lie submodules. Without them the search
first explores the ring and norm structures of `adelicSmoothFunctions I G D`, and it can time
out. -/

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

@[simp]
theorem coe_kFiniteModule_ρ_apply (k : K) (f : kFiniteFunctions I D κ) :
    ((kFiniteModule I D κ).ρ k f).val = rightTranslate I G D (κ k, 1) f.val :=
  (rfl)

/-- **Complete reducibility for the compact-finite functions**: `K` acts semisimply on them if its
image in `G` is compact. -/
theorem isSemisimpleRepresentation_kFiniteModule {K : Type*} [Group K] {κ : K →* G}
    (hκ : IsCompact (κ.range : Set G)) :
    (kFiniteModule I D κ).ρ.IsSemisimpleRepresentation := by
  have := topologicalGroup_of_lieGroup I (G := G) ∞
  -- For the topology induced from `G`, the group `K` is compact and `κ` is continuous.
  let : TopologicalSpace K := .induced κ inferInstance
  have hind : Topology.IsInducing κ := ⟨rfl⟩
  have : IsTopologicalGroup K := isTopologicalGroup_induced κ
  have : CompactSpace K := by
    rwa [← isCompact_univ_iff, hind.isCompact_iff, Set.image_univ, ← MonoidHom.coe_range]
  -- Evaluation at the points of `G × D` separates the functions.
  let ev (x : G × D) : Module.Dual ℂ (kFiniteFunctions I D κ) :=
    LinearMap.proj x ∘ₗ (adelicSmoothFunctions I G D).val.toLinearMap ∘ₗ
      (kFiniteFunctions I D κ).incl.toLinearMap
  have hev (x) (f : kFiniteFunctions I D κ) : ev x f = f.val.val x := by
    simp only [ev, LinearMap.comp_apply, LieModuleHom.coe_toLinearMap, LieSubmodule.incl_apply,
      AlgHom.toLinearMap_apply, Subalgebra.val_apply, LinearMap.proj_apply]
  refine (Representation.IsContinuousGFinite.of_separating (kFiniteModule I D κ).isGFinite
    (S := Set.range ev) (fun f hf ↦ ?_) ?_).isSemisimpleRepresentation
  · by_contra! h
    exact hf (Subtype.ext (Subtype.ext (funext fun x ↦ (hev x f).symm.trans (h _ ⟨x, rfl⟩))))
  · rintro _ ⟨x, rfl⟩ f
    simp only [hev, coe_kFiniteModule_ρ_apply, rightTranslate_apply, mul_one]
    exact (contMDiff_slice f.val x.2).continuous.comp (continuous_const.mul hind.continuous)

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

/-! ### Joint modules of functions -/

section Realization

variable (U : GKSubmodule (kFiniteModule I D κ))

/-! As for `kFiniteFunctions`, these instances are shortcuts for the general ones. -/

instance instAddCommGroupGKSubmodule : AddCommGroup U.toLieSubmodule :=
  AddSubgroupClass.toAddCommGroup _

instance instAddCommMonoidGKSubmodule : AddCommMonoid U.toLieSubmodule :=
  AddCommGroup.toAddCommMonoid

instance instModuleGKSubmodule : Module ℂ U.toLieSubmodule :=
  SubmoduleClass.module _

/-- The members of a `(𝔤, K)`-submodule of the compact-finite functions, as smooth functions of
finite level. This homomorphism of modules for the complexified Lie algebra presents the submodule
as a space of functions. -/
def realization : U.toLieSubmodule →ₗ⁅ℂ, ℂ ⊗[ℝ] GroupLieAlgebra I G⁆ adelicSmoothFunctions I G D :=
  (kFiniteFunctions I D κ).incl.comp U.toLieSubmodule.incl

@[simp]
theorem realization_apply (f : U.toLieSubmodule) : realization U f = f.val.val :=
  (rfl)

theorem realization_injective : Function.Injective (realization U) := fun f g h ↦
  Subtype.ext (Subtype.ext (by simpa using h))

/-- A function belongs to the range of `realization U` when it is compact-finite and lies in `U`. -/
theorem mem_range_realization :
    f ∈ (realization U).range ↔ ∃ hf : f ∈ kFiniteFunctions I D κ, ⟨f, hf⟩ ∈ U := by
  simp only [LieModuleHom.mem_range, realization_apply]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ ⟨g.val.property, g.property⟩, fun ⟨hf, hU⟩ ↦ ⟨⟨⟨f, hf⟩, hU⟩, rfl⟩⟩

/-- The action of `K` on a space of functions is right translation. -/
theorem realization_submodule_ρ (k : K) (f : U.toLieSubmodule) :
    realization U (((kFiniteModule I D κ).submodule U).ρ k f) =
      rightTranslate I G D (κ k, 1) (realization U f) := by
  rw [realization_apply, GKModule.submodule_ρ_apply_coe, coe_kFiniteModule_ρ_apply,
    realization_apply]

/-- The action of the finite adelic points on a space of functions is right translation. -/
theorem realization_submodule_kFiniteAction_ρ (hU : (kFiniteAction I D κ).IsStable U) (t : D)
    (f : U.toLieSubmodule) :
    realization U (((kFiniteAction I D κ).submodule U hU).ρ t f) =
      finiteRightTranslate I G D t (realization U f) := by
  rw [realization_apply, GKModule.CommutingAction.submodule_ρ_apply_coe,
    coe_kFiniteAction_ρ_apply, realization_apply]

end Realization

section StableSpace

variable {S : Submodule ℂ (adelicSmoothFunctions I G D)}
  {hlie : ∀ X : ℂ ⊗[ℝ] GroupLieAlgebra I G, ∀ f ∈ S, ⁅X, f⁆ ∈ S}
  {hρ : ∀ k, ∀ f ∈ S, rightTranslate I G D (κ k, 1) f ∈ S}

variable (S hlie hρ) in
/-- **The `(𝔤, K)`-module of a stable space of functions**: the compact-finite members of a space
`S` that is stable under right differentiation and under right translation by `K`. -/
def kFiniteGKSubmodule : GKSubmodule (kFiniteModule I D κ) where
  toLieSubmodule := LieSubmodule.comap (kFiniteFunctions I D κ).incl
    { toSubmodule := S
      lie_mem := hlie _ _ }
  apply_mem k f hf := by
    rw [LieSubmodule.mem_comap, LieSubmodule.incl_apply, LieSubmodule.mem_mk_iff'] at hf ⊢
    rw [coe_kFiniteModule_ρ_apply]
    exact hρ k _ hf

@[simp]
theorem mem_kFiniteGKSubmodule {f : kFiniteFunctions I D κ} :
    f ∈ kFiniteGKSubmodule S hlie hρ ↔ f.val ∈ S := by
  rw [← GKSubmodule.mem_toLieSubmodule, kFiniteGKSubmodule, LieSubmodule.mem_comap,
    LieSubmodule.incl_apply, LieSubmodule.mem_mk_iff']

/-- The functions in the module of `S` are the compact-finite members of `S`. -/
theorem mem_range_realization_kFiniteGKSubmodule :
    f ∈ (realization (kFiniteGKSubmodule S hlie hρ)).range ↔
      f ∈ kFiniteFunctions I D κ ∧ f ∈ S := by
  simp only [mem_range_realization, mem_kFiniteGKSubmodule, exists_prop]

/-- If the finite adelic points preserve `S`, they preserve its module. -/
theorem isStable_kFiniteGKSubmodule (hD : ∀ t, ∀ f ∈ S, finiteRightTranslate I G D t f ∈ S) :
    (kFiniteAction I D κ).IsStable (kFiniteGKSubmodule S hlie hρ) :=
  (GKModule.CommutingAction.isStable_iff _).2 fun t f hf ↦ by
    rw [mem_kFiniteGKSubmodule] at hf ⊢
    rw [coe_kFiniteAction_ρ_apply]
    exact hD t _ hf

end StableSpace

end TauCeti.adelicSmoothFunctions
