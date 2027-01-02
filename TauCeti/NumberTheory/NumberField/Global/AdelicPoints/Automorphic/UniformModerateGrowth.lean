/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Operations
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Data
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Adelic
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.FinalTopology.ConstantTerm

/-!
# Functions of uniform moderate growth and Schwartz functions on adelic points

Let `G` be a smooth affine algebraic group over a number field `K`. This file defines the space
`𝒯([G])` of functions of uniform moderate growth on `[G] = G(K) \ G(𝔸_K)`, its subspace of cuspidal
functions, and the space of Schwartz functions on `G(𝔸_K)`. The Schwartz functions act on `𝒯([G])`
by smoothing; see `TauCeti.AdelicPoints.AutomorphicData.smoothing`.

The height comes from an `AutomorphicData`, through its matrix embedding. Other data define the same
topological vector spaces. Smooth functions live on `∏_w G(K_w) × G(𝔸_{K,f})`, where the infinite
variable can be differentiated. The constant terms are stated for the corresponding functions on
`G(𝔸_K)`.

Reductivity of `G` is not used, except for testing cuspidality on maximal parabolic subgroups.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.UniformModerateGrowth`: the space `𝒯([G])`.
* `TauCeti.AdelicPoints.AutomorphicData.SchwartzFunction`: the Schwartz functions on `G(𝔸_K)`.
* `TauCeti.AdelicPoints.AutomorphicData.cuspidal`: the cuspidal functions in `𝒯([G])`.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.uniformModerateGrowthCongr`,
  `TauCeti.AdelicPoints.AutomorphicData.schwartzFunctionCongr`: independence of the data defining
  the height.
* `TauCeti.AdelicPoints.AutomorphicData.contRepresentation_mem_cuspidal`,
  `TauCeti.AdelicPoints.AutomorphicData.representation_mem_cuspidal`,
  `TauCeti.AdelicPoints.AutomorphicData.finiteHecke_mem_cuspidal`: stability of the cuspidal
  functions under the operators.
* `AutomorphicData.mem_cuspidal_iff_forall_isParabolic_constantTerm_eq_zero`,
  `AutomorphicData.mem_cuspidal_iff_forall_isMaximalParabolic_constantTerm_eq_zero`: cuspidality in
  terms of constant terms on `G(𝔸_K)`.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.7, 2.5.8 and 2.5.10,
  pp. 18–19.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat
open scoped ContDiff Manifold NumberField.InfinitePlace.Completion TensorProduct

universe u

namespace TauCeti.AdelicPoints.AutomorphicData

open TauCeti.UniformModerateGrowth (toSmooth)

section Group

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H] (d d' : AutomorphicData K H)

local notation "I" => infinitePointsModel K H
local notation "Γ" => rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H

/-- **The space `𝒯([G])` of functions of uniform moderate growth** on `[G] = G(K) \ G(𝔸_K)`, with
its locally convex topology, for the height of the data `d`. -/
abbrev UniformModerateGrowth : Type _ :=
  TauCeti.UniformModerateGrowth I d.groupHeight Γ

/-- **The space of Schwartz functions on `G(𝔸_K)`**, for the height of the data `d` on the
archimedean points. Such a function is locally constant with compact support in the finite
variable. -/
abbrev SchwartzFunction : Type _ :=
  AdelicSchwartzFunction I d.groupHeight.restrictFst (FiniteAdelicPoints (𝓞 K) K H)

/-- **Independence of the choices**: the topological vector space `𝒯([G])` does not depend on the
data defining the height. -/
def uniformModerateGrowthCongr : d.UniformModerateGrowth ≃L[ℂ] d'.UniformModerateGrowth :=
  TauCeti.UniformModerateGrowth.congrHeight I Γ (hasModerateGrowth_groupHeight d' d)
    (hasModerateGrowth_groupHeight d d')

@[simp]
theorem toSmooth_uniformModerateGrowthCongr (f : d.UniformModerateGrowth) :
    toSmooth I d'.groupHeight Γ (uniformModerateGrowthCongr d d' f) =
      toSmooth I d.groupHeight Γ f :=
  TauCeti.UniformModerateGrowth.toSmooth_congrHeight _ _ f

@[simp]
theorem uniformModerateGrowthCongr_symm :
    (uniformModerateGrowthCongr d d').symm = uniformModerateGrowthCongr d' d :=
  TauCeti.UniformModerateGrowth.congrHeight_symm _ _

/-- **Independence of the choices**: the topological vector space of Schwartz functions on `G(𝔸_K)`
does not depend on the data defining the height. -/
def schwartzFunctionCongr : d.SchwartzFunction ≃L[ℂ] d'.SchwartzFunction :=
  AdelicSchwartzFunction.congrHeight
    (GroupHeight.hasModerateGrowth_restrictFst (hasModerateGrowth_groupHeight d d'))
    (GroupHeight.hasModerateGrowth_restrictFst (hasModerateGrowth_groupHeight d' d))

@[simp]
theorem schwartzFunctionCongr_apply (Φ : d.SchwartzFunction)
    (p : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H) :
    schwartzFunctionCongr d d' Φ p = Φ p :=
  AdelicSchwartzFunction.congrHeight_apply _ _ Φ p

@[simp]
theorem schwartzFunctionCongr_symm :
    (schwartzFunctionCongr d d').symm = schwartzFunctionCongr d' d :=
  AdelicSchwartzFunction.congrHeight_symm _ _

end Group

/-! ### Cuspidal functions -/

section Cuspidal

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  [Algebra.Smooth K G] (d d' : AutomorphicData K G)

local notation "I" => infinitePointsModel K G
local notation "Γ" => rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G
local notation "κ" => infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G

/-- The functions in `𝒯([G])` that are **cuspidal**: those whose constant term along every proper
parabolic subgroup of `G` over `K` vanishes. The zero Hopf ideal `⊥` defines the whole group.

This is the usual notion when `G` is connected and reductive. For disconnected `G` the identity
component counts as a proper parabolic subgroup, and if it is reductive only zero is cuspidal. -/
def cuspidal : Submodule ℂ d.UniformModerateGrowth :=
  TauCeti.UniformModerateGrowth.cuspidal I d.groupHeight Γ
    fun P : {P : HopfIdeal K G // HopfIdeal.IsParabolic K G.obj P ∧ P ≠ ⊥} ↦
      unipotentRadicalPointsOfInfinitePlacesFinite P.val

theorem cuspidal_def :
    d.cuspidal = TauCeti.UniformModerateGrowth.cuspidal I d.groupHeight Γ
      fun P : {P : HopfIdeal K G // HopfIdeal.IsParabolic K G.obj P ∧ P ≠ ⊥} ↦
        unipotentRadicalPointsOfInfinitePlacesFinite P.val :=
  (rfl)

/-- The cuspidal functions form a closed subspace of `𝒯([G])`. -/
theorem isClosed_cuspidal : IsClosed (d.cuspidal : Set d.UniformModerateGrowth) :=
  TauCeti.UniformModerateGrowth.isClosed_cuspidal _ _ _ _

variable {d} {f : d.UniformModerateGrowth}

/-- The cuspidal functions in `𝒯([G])` are stable under right translation by `G(𝔸_K)`. -/
theorem contRepresentation_mem_cuspidal (hf : f ∈ d.cuspidal)
    (y : (∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G) :
    TauCeti.UniformModerateGrowth.contRepresentation I d.groupHeight Γ y f ∈ d.cuspidal := by
  rw [cuspidal_def] at hf ⊢
  exact TauCeti.UniformModerateGrowth.contRepresentation_mem_cuspidal hf y

/-- The cuspidal functions in `𝒯([G])` are stable under the enveloping algebra. -/
theorem representation_mem_cuspidal (hf : f ∈ d.cuspidal)
    (u : UniversalEnvelopingAlgebra ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ w, InfiniteLocalPoints K G w))) :
    TauCeti.UniformModerateGrowth.representation I d.groupHeight Γ u f ∈ d.cuspidal := by
  rw [cuspidal_def] at hf ⊢
  exact TauCeti.UniformModerateGrowth.representation_mem_cuspidal hf u

/-- The cuspidal functions in `𝒯([G])` are stable under the finite Hecke operators. -/
theorem finiteHecke_mem_cuspidal (hf : f ∈ d.cuspidal)
    (ν : HaarMeasureWithValues ℂ (FiniteAdelicPoints (𝓞 K) K G))
    (a : LocallyConstant.compactlySupported ℂ (FiniteAdelicPoints (𝓞 K) K G) ℂ) :
    TauCeti.UniformModerateGrowth.finiteHecke ν a f ∈ d.cuspidal := by
  rw [cuspidal_def] at hf ⊢
  exact TauCeti.UniformModerateGrowth.finiteHecke_mem_cuspidal hf ν a

/-- **Cuspidality in terms of constant terms on `G(𝔸_K)`**: a function `f` in `𝒯([G])` is cuspidal
exactly when `f_P = 0` for every proper parabolic subgroup `P` of `G` over `K`. -/
theorem mem_cuspidal_iff_forall_isParabolic_constantTerm_eq_zero :
    f ∈ d.cuspidal ↔ ∀ P : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj P → P ≠ ⊥ →
      constantTerm (V := ℂ) P (fun x ↦ (toSmooth I d.groupHeight Γ f).val (κ x)) = 0 := by
  rw [cuspidal_def, ← TauCeti.UniformModerateGrowth.toLeftInvariant_mem_cuspidalFunctions_iff,
    mem_cuspidalFunctions_iff_forall_isParabolic_constantTerm_eq_zero,
    TauCeti.UniformModerateGrowth.coe_toLeftInvariant]

/-- **Cuspidality is tested on maximal parabolic subgroups**, if `G` is reductive. -/
theorem mem_cuspidal_iff_forall_isMaximalParabolic_constantTerm_eq_zero
    (hG : reductiveCommHopfAlgProperty K G) :
    f ∈ d.cuspidal ↔ ∀ P : HopfIdeal K G, HopfIdeal.IsMaximalParabolic K G.obj P →
      constantTerm (V := ℂ) P (fun x ↦ (toSmooth I d.groupHeight Γ f).val (κ x)) = 0 := by
  rw [cuspidal_def, ← TauCeti.UniformModerateGrowth.toLeftInvariant_mem_cuspidalFunctions_iff,
    mem_cuspidalFunctions_iff_forall_isMaximalParabolic_constantTerm_eq_zero hG,
    TauCeti.UniformModerateGrowth.coe_toLeftInvariant]

/-- Cuspidality does not depend on the data defining the height. -/
@[simp]
theorem uniformModerateGrowthCongr_mem_cuspidal_iff :
    uniformModerateGrowthCongr d d' f ∈ d'.cuspidal ↔ f ∈ d.cuspidal := by
  simp only [mem_cuspidal_iff_forall_isParabolic_constantTerm_eq_zero,
    toSmooth_uniformModerateGrowthCongr]

end Cuspidal

end TauCeti.AdelicPoints.AutomorphicData
