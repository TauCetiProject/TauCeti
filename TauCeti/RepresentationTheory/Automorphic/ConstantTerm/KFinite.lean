/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Smooth
public import TauCeti.RepresentationTheory.Automorphic.KFinite

/-!
# The constant term as a morphism of joint modules

Let `G` be a real Lie group, `D` a topological group and `κ : K → G` a homomorphism, such as the
inclusion of a maximal compact subgroup. The `K`-finite smooth functions of finite level on `G × D`
form a `(𝔤, K)`-module with a commuting action of `D`. Let `Γ` and `N` be subgroups of `G × D` with
`Γ ∩ N` discrete and cocompact in `N`, and let `V` be a submodule consisting of left `Γ`-invariant
functions. The constant term along `N` is a morphism of `(𝔤, K)`-modules from `V` to the
`K`-finite functions, and it commutes with `D` if `V` is stable under `D`.

The submodule `V` is arbitrary. In the application it consists of automorphic forms. No growth
condition is used here, so nothing has to be known about the growth of derivatives.

## Main definitions

* `TauCeti.adelicSmoothFunctions.constantTermHom`: the constant term as a morphism of
  `(𝔤, K)`-modules.

## Main results

* `TauCeti.adelicSmoothFunctions.constantTermHom_apply_eq_zero_iff`: its zeros are the functions
  whose constant term vanishes.
* `TauCeti.adelicSmoothFunctions.isIntertwiningMap_constantTermHom`: it commutes with `D`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.4 and 4.6.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {K : Type*} [Monoid K] {κ : K →* G} {Γ : Subgroup (G × D)}
  (N : Subgroup (G × D)) [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]
  {V : GKSubmodule (kFiniteModule I D κ)}

/-- **The constant term along `N` as a morphism of `(𝔤, K)`-modules**, from a module `V` of
`K`-finite left `Γ`-invariant functions to the module of all `K`-finite functions. -/
def constantTermHom (hV : ∀ f ∈ V, f.val ∈ leftInvariant I Γ) :
    ((kFiniteModule I D κ).submodule V).Hom (kFiniteModule I D κ) where
  toFun f := ⟨constantTerm I Γ N ⟨f.val.val, hV f.val f.property⟩, mem_kFiniteFunctions.2 <|
    isGFinite_constantTerm _ (mem_kFiniteFunctions.1 f.val.property)⟩
  map_add' f f' := Subtype.ext <| by
    simp only [LieSubmodule.coe_add, ← map_add, AddMemClass.mk_add_mk]
  map_smul' c f := Subtype.ext <| by
    simp only [LieSubmodule.coe_smul, RingHom.id_apply, ← map_smul, SetLike.mk_smul_mk]
  map_lie' {X f} := Subtype.ext <| by
    simp only [LieSubmodule.coe_bracket, lie_eq_derivedAction, derivedAction_constantTerm]
  map_ρ k f := Subtype.ext <| by
    rw [coe_kFiniteModule_ρ_apply]
    refine (congrArg (constantTerm I Γ N) (Subtype.ext ?_)).trans
      (rightTranslate_constantTerm (κ k, 1) ⟨f.val.val, hV f.val f.property⟩).symm
    exact (congrArg Subtype.val (GKModule.submodule_ρ_apply_coe _ V k f)).trans
      (coe_kFiniteModule_ρ_apply k f.val)

/-- The morphism is the constant term on the underlying smooth functions. -/
@[simp]
theorem coe_constantTermHom_apply (hV : ∀ f ∈ V, f.val ∈ leftInvariant I Γ)
    (f : V.toLieSubmodule) :
    (constantTermHom N hV f).val = constantTerm I Γ N ⟨f.val.val, hV f.val f.property⟩ :=
  (rfl)

/-- The morphism vanishes at `f` exactly when the constant term of the function `f` vanishes. -/
theorem constantTermHom_apply_eq_zero_iff (hV : ∀ f ∈ V, f.val ∈ leftInvariant I Γ)
    {f : V.toLieSubmodule} :
    constantTermHom N hV f = 0 ↔ Γ.constantTerm N f.val.val.val = 0 := by
  rw [Subtype.ext_iff, coe_constantTermHom_apply, Subtype.ext_iff, coe_constantTerm,
    ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]

/-- The constant term commutes with right translation by `D`. -/
theorem isIntertwiningMap_constantTermHom (hV : ∀ f ∈ V, f.val ∈ leftInvariant I Γ)
    (hVD : (kFiniteAction I D κ).IsStable V) :
    ((kFiniteAction I D κ).submodule V hVD).ρ.IsIntertwiningMap (kFiniteAction I D κ).ρ
      (constantTermHom N hV).toLieModuleHom.toLinearMap :=
  ⟨fun t f ↦ Subtype.ext <| by
    rw [LieModuleHom.coe_toLinearMap, GKModule.Hom.coe_toLieModuleHom, coe_constantTermHom_apply,
      coe_kFiniteAction_ρ_apply, coe_constantTermHom_apply, finiteRightTranslate_constantTerm]
    refine congrArg (constantTerm I Γ N) (Subtype.ext ?_)
    exact (congrArg Subtype.val
      ((kFiniteAction I D κ).submodule_ρ_apply_coe V hVD t f)).trans
      (coe_kFiniteAction_ρ_apply t f.val)⟩

end TauCeti.adelicSmoothFunctions
