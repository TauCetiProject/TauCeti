/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Countable
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.LieGroup
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.VolumeGrowth
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Adelic
public import TauCeti.RepresentationTheory.Automorphic.Smoothing.ConstantTerm
public import TauCeti.RingTheory.DedekindDomain.Countable
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.MeasureTheory.Group.Prod

/-!
# Smoothing by Schwartz functions on the adelic points of an algebraic group

Let `G` be a smooth affine algebraic group over a number field `K`. A Schwartz function `Φ` on
`G(𝔸_K)` acts on a function `ψ` of moderate growth on `G(𝔸_K)` by right convolution,

`(R(Φ) ψ) x = ∫ y, Φ y * ψ (x * y)`,

the integral being over `G(𝔸_K)` with a Haar measure. If `ψ` is left invariant under `G(K)`, then
`R(Φ) ψ` is a function of *uniform* moderate growth on `[G] = G(K) \ G(𝔸_K)`. On the space `𝒯([G])`
of such functions the operators `R(Φ)` are continuous. They commute with the constant terms along
the parabolic subgroups of `G` over `K`, and so they preserve the subspace of cuspidal functions.

The height comes from an `AutomorphicData`, through its matrix embedding. Other data define the same
topological vector spaces and the same operators. Smooth functions live on
`∏_w G(K_w) × G(𝔸_{K,f})`, where the infinite variable can be differentiated. The integrals and the
constant terms are stated for the corresponding functions on `G(𝔸_K)`.

Reductivity of `G` is not used, except for testing cuspidality on maximal parabolic subgroups.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.UniformModerateGrowth`: the space `𝒯([G])`.
* `TauCeti.AdelicPoints.AutomorphicData.SchwartzFunction`: the Schwartz functions on `G(𝔸_K)`.
* `TauCeti.AdelicPoints.AutomorphicData.smoothing`: the operators `R(Φ)` on `𝒯([G])`.
* `TauCeti.AdelicPoints.AutomorphicData.cuspidal`: the cuspidal functions in `𝒯([G])`.

## Main results

* `TauCeti.AdelicPoints.exists_measurePreserving_prod`: a Haar measure on `G(𝔸_K)` is the product of
  Haar measures on the archimedean and the finite adelic points.
* `TauCeti.AdelicPoints.AutomorphicData.toSmooth_smoothing_apply_eq_integral`: `R(Φ)` as an
  integral over `G(𝔸_K)`.
* `TauCeti.AdelicPoints.AutomorphicData.exists_toSmooth_eq_integral`: `R(Φ) ψ` has uniform moderate
  growth, for every measurable left `G(K)`-invariant function `ψ` of moderate growth.
* `TauCeti.AdelicPoints.AutomorphicData.constantTerm_integral_mul`: the constant term of `R(Φ) ψ`
  along `P` is `R(Φ) ψ_P`.
* `AutomorphicData.mem_cuspidal_iff_forall_isParabolic_constantTerm_eq_zero`,
  `AutomorphicData.mem_cuspidal_iff_forall_isMaximalParabolic_constantTerm_eq_zero`: cuspidality in
  terms of constant terms on `G(𝔸_K)`.
* `TauCeti.AdelicPoints.AutomorphicData.smoothing_mem_cuspidal`: smoothing preserves cuspidality.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.7, 2.5.8 and 2.5.10,
  pp. 18–19.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open IsDedekindDomain MeasureTheory NumberField TauCeti.CommHopfAlgCat
open scoped ContDiff Manifold NumberField.InfinitePlace.Completion

universe u

namespace TauCeti.AdelicPoints

/-- **Every Haar measure on `G(𝔸_K)` is the product of Haar measures** on the archimedean and the
finite adelic points, the second of which can be prescribed. -/
theorem exists_measurePreserving_prod {K H : Type*} [Field K] [NumberField K] [CommRing H]
    [HopfAlgebra K H] [Algebra.Smooth K H] [MeasurableSpace (AdelicPoints (𝓞 K) K H)]
    [BorelSpace (AdelicPoints (𝓞 K) K H)] [MeasurableSpace (∀ w, InfiniteLocalPoints K H w)]
    [BorelSpace (∀ w, InfiniteLocalPoints K H w)] [MeasurableSpace (FiniteAdelicPoints (𝓞 K) K H)]
    [BorelSpace (FiniteAdelicPoints (𝓞 K) K H)]
    (ν : Measure (FiniteAdelicPoints (𝓞 K) K H)) [ν.IsHaarMeasure]
    (ρ : Measure (AdelicPoints (𝓞 K) K H)) [ρ.IsHaarMeasure] :
    ∃ μ : Measure (∀ w, InfiniteLocalPoints K H w), μ.IsHaarMeasure ∧
      MeasurePreserving (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H) ρ (μ.prod ν) := by
  let e := infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H
  have : (ρ.map e).IsHaarMeasure := e.isHaarMeasure_map ρ
  obtain ⟨μ, hμ, h⟩ := Measure.exists_isHaarMeasure_eq_prod ν (ρ.map e)
  exact ⟨μ, hμ, e.continuous.measurable, h⟩

namespace AutomorphicData

open TauCeti.UniformModerateGrowth (toSmooth toSmooth_mem)
open adelicSmoothFunctions (uniformGrowthStage_le_uniformModerateGrowth
  uniformModerateGrowth_le_leftInvariant)

section Group

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  (d d' : AutomorphicData K H)

private theorem hasModerateGrowth_groupHeight : HasModerateGrowth d.groupHeight d'.groupHeight := by
  simpa only [coe_groupHeight] using d.hasModerateGrowth_height d'

variable [Algebra.Smooth K H]

local notation "I" => infinitePointsModel K H
local notation "Γ" => rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H
local notation "κ" => infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H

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

/-! ### The operators -/

section Smoothing

variable [MeasurableSpace (∀ w, InfiniteLocalPoints K H w)]
  [BorelSpace (∀ w, InfiniteLocalPoints K H w)] [MeasurableSpace (FiniteAdelicPoints (𝓞 K) K H)]
  [BorelSpace (FiniteAdelicPoints (𝓞 K) K H)]
  (μ : Measure (∀ w, InfiniteLocalPoints K H w)) [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
  (ν : Measure (FiniteAdelicPoints (𝓞 K) K H)) [ν.IsMulLeftInvariant] [IsLocallyFiniteMeasure ν]

/-- **Smoothing by Schwartz functions on `G(𝔸_K)`**: the continuous operators
`(R(Φ) f) x = ∫ y, Φ y * f (x * y)` on `𝒯([G])`, for left invariant measures `μ` on the archimedean
points and `ν` on the finite adelic points which are finite on compact sets. The integral converges
because a negative power of the height is integrable on the archimedean points. -/
abbrev smoothing :
    d.SchwartzFunction →ₗ[ℂ] d.UniformModerateGrowth →L[ℂ] d.UniformModerateGrowth :=
  TauCeti.UniformModerateGrowth.smoothing ν (d.hasIntegrableInvPow_restrictFst_groupHeight (μ := μ))

/-- The operators `R(Φ)` do not depend on the data defining the height. -/
theorem smoothing_schwartzFunctionCongr (Φ : d.SchwartzFunction) (f : d.UniformModerateGrowth) :
    smoothing d' μ ν (schwartzFunctionCongr d d' Φ) (uniformModerateGrowthCongr d d' f) =
      uniformModerateGrowthCongr d d' (smoothing d μ ν Φ f) :=
  TauCeti.UniformModerateGrowth.ext <| Subtype.ext <| funext fun x ↦ by simp

/-- **The operator `R(Φ)` is an integral over `G(𝔸_K)`**, for the measure `ρ` on `G(𝔸_K)` which
corresponds to the product of `μ` and `ν`. -/
theorem toSmooth_smoothing_apply_eq_integral [MeasurableSpace (AdelicPoints (𝓞 K) K H)]
    [BorelSpace (AdelicPoints (𝓞 K) K H)] {ρ : Measure (AdelicPoints (𝓞 K) K H)}
    (hρ : MeasurePreserving κ ρ (μ.prod ν)) (Φ : d.SchwartzFunction) (f : d.UniformModerateGrowth)
    (x : AdelicPoints (𝓞 K) K H) :
    (toSmooth I d.groupHeight Γ (d.smoothing μ ν Φ f)).val (κ x) =
      ∫ y, Φ (κ y) * (toSmooth I d.groupHeight Γ f).val (κ (x * y)) ∂ρ := by
  simpa using (hρ.integral_comp (κ).toHomeomorph.measurableEmbedding
    fun p ↦ Φ p * (toSmooth I d.groupHeight Γ f).val (κ x * p)).symm

end Smoothing

/-! ### Functions of moderate growth on the adelic points -/

section Haar

variable [MeasurableSpace (AdelicPoints (𝓞 K) K H)] [BorelSpace (AdelicPoints (𝓞 K) K H)]

variable (ρ : Measure (AdelicPoints (𝓞 K) K H)) [ρ.IsHaarMeasure] (Φ : d.SchwartzFunction)
  {ψ : AdelicPoints (𝓞 K) K H → ℂ}

/-- A measurable function of moderate growth on `G(𝔸_K)`, in product coordinates. -/
private theorem comp_symm_mem_moderateGrowthSubmodule
    [MeasurableSpace (∀ w, InfiniteLocalPoints K H w)] [BorelSpace (∀ w, InfiniteLocalPoints K H w)]
    [MeasurableSpace (FiniteAdelicPoints (𝓞 K) K H)] [BorelSpace (FiniteAdelicPoints (𝓞 K) K H)]
    {ρ : Measure (AdelicPoints (𝓞 K) K H)}
    {m : Measure ((∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H)}
    (hρ : MeasurePreserving κ ρ m)
    {ψ : AdelicPoints (𝓞 K) K H → ℂ} (hψ : AEStronglyMeasurable ψ ρ)
    (hgrowth : HasModerateGrowth (AdelicPoints.height d.embedding.coord) ψ) :
    ψ ∘ (κ).symm ∈ d.groupHeight.moderateGrowthSubmodule ℂ ℂ m := by
  refine GroupHeight.mem_moderateGrowthSubmodule.2 ⟨?_, ?_⟩
  · refine (hρ.aestronglyMeasurable_comp_iff (κ).toHomeomorph.measurableEmbedding).1 ?_
    simpa [Function.comp_def] using hψ
  · rw [coe_groupHeight, ← hasModerateGrowth_comp_infinitePlacesFiniteContinuousMulEquiv_iff]
    simpa using hgrowth

/-- **Smoothing turns moderate growth into uniform moderate growth.** For a Schwartz function `Φ`
on `G(𝔸_K)` and a measurable left `G(K)`-invariant function `ψ` of moderate growth, the function
`x ↦ ∫ y, Φ y * ψ (x * y)` lies in `𝒯([G])`. -/
theorem exists_toSmooth_eq_integral (hψ : AEStronglyMeasurable ψ ρ)
    (hinv : ∀ γ x, ψ (diagonal (𝓞 K) K H γ * x) = ψ x)
    (hgrowth : HasModerateGrowth (AdelicPoints.height d.embedding.coord) ψ) :
    ∃ f : d.UniformModerateGrowth, ∀ x,
      (toSmooth I d.groupHeight Γ f).val (κ x) = ∫ y, Φ (κ y) * ψ (x * y) ∂ρ := by
  borelize (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H)
  obtain ⟨μ, _, hρ⟩ :=
    exists_measurePreserving_prod (Measure.haar : Measure (FiniteAdelicPoints (𝓞 K) K H)) ρ
  have hK := d.hasIntegrableInvPow_restrictFst_groupHeight (μ := μ)
  have hmem := d.comp_symm_mem_moderateGrowthSubmodule hρ hψ hgrowth
  have hΓ : ∀ γ ∈ Γ, ∀ x, (ψ ∘ (κ).symm) (γ * x) = (ψ ∘ (κ).symm) x :=
    (forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff _).2 fun γ x ↦ by
      simp only [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply, hinv]
  obtain ⟨N, -, hN⟩ := (GroupHeight.mem_moderateGrowthSubmodule.1 hmem).2.isBigO
  obtain ⟨J, hJ⟩ := Φ.exists_openSubgroup_forall_eq
  have h := AdelicSchwartzFunction.smoothing_mem_uniformGrowthStage hK Φ (φ := ⟨_, hmem⟩)
    (fun u hu g h ↦ (hJ u hu g h).1) hΓ hN
  refine ⟨.mk _ (uniformGrowthStage_le_uniformModerateGrowth h), fun x ↦ ?_⟩
  simpa using (hρ.integral_comp (κ).toHomeomorph.measurableEmbedding
    fun p ↦ Φ p * ψ ((κ).symm (κ x * p))).symm

end Haar

end Group

/-! ### Constant terms and cuspidal functions -/

section ConstantTerm

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  [Algebra.Smooth K G] (d d' : AutomorphicData K G)

local notation "I" => infinitePointsModel K G
local notation "Γ" => rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G
local notation "κ" => infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G

/-- **Smoothing commutes with constant terms.** For a Schwartz function `Φ` on `G(𝔸_K)` and a Borel
measurable function `ψ` of moderate growth which is left invariant under the rational points of the
unipotent radical of `P`, the constant term along `P` of `x ↦ ∫ y, Φ y * ψ (x * y)` is
`x ↦ ∫ y, Φ y * ψ_P (x * y)`. -/
theorem constantTerm_integral_mul [MeasurableSpace (AdelicPoints (𝓞 K) K G)]
    [BorelSpace (AdelicPoints (𝓞 K) K G)] (ρ : Measure (AdelicPoints (𝓞 K) K G)) [ρ.IsHaarMeasure]
    (Φ : d.SchwartzFunction) {ψ : AdelicPoints (𝓞 K) K G → ℂ} (hψ : Measurable ψ)
    (hgrowth : HasModerateGrowth (AdelicPoints.height d.embedding.coord) ψ) (P : HopfIdeal K G)
    (hinv : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, ψ (diagonal (𝓞 K) K G γ * x) = ψ x) (x : AdelicPoints (𝓞 K) K G) :
    constantTerm P (fun x ↦ ∫ y, Φ (κ y) * ψ (x * y) ∂ρ) x =
      ∫ y, Φ (κ y) * constantTerm P ψ (x * y) ∂ρ := by
  borelize (∀ w, InfiniteLocalPoints K G w) (FiniteAdelicPoints (𝓞 K) K G)
  obtain ⟨μ, _, hρ⟩ :=
    exists_measurePreserving_prod (Measure.haar : Measure (FiniteAdelicPoints (𝓞 K) K G)) ρ
  have hK := d.hasIntegrableInvPow_restrictFst_groupHeight (μ := μ)
  have hmem := d.comp_symm_mem_moderateGrowthSubmodule hρ hψ.aestronglyMeasurable hgrowth
  have hmeas : Measurable (ψ ∘ (κ).symm) := hψ.comp (κ).symm.continuous.measurable
  have hinv' : ∀ γ ∈ Γ ⊓ unipotentRadicalPointsOfInfinitePlacesFinite P, ∀ x,
      (ψ ∘ (κ).symm) (γ * x) = (ψ ∘ (κ).symm) x := by
    intro γ hγ x
    obtain ⟨hγ, hγP⟩ := Subgroup.mem_inf.1 hγ
    rw [← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite] at hγ
    obtain ⟨_, ⟨δ, rfl⟩, rfl⟩ := hγ
    rw [mem_unipotentRadicalPointsOfInfinitePlacesFinite_iff,
      ContinuousMulEquiv.symm_apply_apply, diagonal_mem_unipotentRadicalPoints_iff] at hγP
    simp only [Function.comp_apply, map_mul, ContinuousMulEquiv.symm_apply_apply, hinv δ hγP]
  have hval (x) : (AdelicSchwartzFunction.smoothing hK Φ ⟨_, hmem⟩).val (κ x) =
      ∫ y, Φ (κ y) * ψ (x * y) ∂ρ := by
    simpa using (hρ.integral_comp (κ).toHomeomorph.measurableEmbedding
      fun p ↦ Φ p * ψ ((κ).symm (κ x * p))).symm
  have h := AdelicSchwartzFunction.constantTerm_smoothing_apply hK Φ ⟨_, hmem⟩ hmeas hinv' (κ x)
  rw [constantTerm_unipotentRadicalPointsOfInfinitePlacesFinite P
    (adelicSmoothFunctions.continuous _).borel_measurable fun γ hγ x ↦ by
      simp only [AdelicSchwartzFunction.smoothing_apply, mul_assoc, hinv' γ hγ]] at h
  simp only [hval] at h
  have hψ' : Measurable[borel _, borel ℂ] (ψ ∘ (κ).symm) := by
    rwa [← BorelSpace.measurable_eq, ← BorelSpace.measurable_eq]
  rw [h, ← hρ.integral_comp (κ).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [← map_mul,
    constantTerm_unipotentRadicalPointsOfInfinitePlacesFinite P hψ' hinv', Function.comp_apply,
    ContinuousMulEquiv.symm_apply_apply]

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

/-- **Cuspidality in terms of constant terms on `G(𝔸_K)`**: a function `f` in `𝒯([G])` is cuspidal
exactly when `f_P = 0` for every proper parabolic subgroup `P` of `G` over `K`. -/
theorem mem_cuspidal_iff_forall_isParabolic_constantTerm_eq_zero :
    f ∈ d.cuspidal ↔ ∀ P : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj P → P ≠ ⊥ →
      constantTerm (V := ℂ) P (fun x ↦ (toSmooth I d.groupHeight Γ f).val (κ x)) = 0 := by
  have h (P : HopfIdeal K G) (x) := constantTerm_unipotentRadicalPointsOfInfinitePlacesFinite P
    (adelicSmoothFunctions.continuous (toSmooth I d.groupHeight Γ f)).borel_measurable
    (fun γ hγ ↦ adelicSmoothFunctions.mem_leftInvariant_iff.mp
      (uniformModerateGrowth_le_leftInvariant (toSmooth_mem f)) γ hγ.1) x
  simp only [cuspidal_def, TauCeti.UniformModerateGrowth.mem_cuspidal_iff, Subtype.forall, and_imp,
    TauCeti.UniformModerateGrowth.ext_iff, TauCeti.UniformModerateGrowth.toSmooth_constantTerm,
    Subtype.ext_iff, funext_iff, (EquivLike.surjective κ).forall,
    adelicSmoothFunctions.coe_constantTerm, TauCeti.UniformModerateGrowth.coe_toLeftInvariant, h,
    map_zero, ZeroMemClass.coe_zero, Pi.zero_apply]

/-- **Cuspidality is tested on maximal parabolic subgroups**, if `G` is reductive. -/
theorem mem_cuspidal_iff_forall_isMaximalParabolic_constantTerm_eq_zero
    (hG : reductiveCommHopfAlgProperty K G) :
    f ∈ d.cuspidal ↔ ∀ P : HopfIdeal K G, HopfIdeal.IsMaximalParabolic K G.obj P →
      constantTerm (V := ℂ) P (fun x ↦ (toSmooth I d.groupHeight Γ f).val (κ x)) = 0 := by
  rw [mem_cuspidal_iff_forall_isParabolic_constantTerm_eq_zero]
  refine forall_isParabolic_constantTerm_eq_zero_iff hG
    ((adelicSmoothFunctions.continuous _).comp (map_continuous κ)).borel_measurable ?_
  exact (forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff _).mp
    (adelicSmoothFunctions.mem_leftInvariant_iff.mp
      (uniformModerateGrowth_le_leftInvariant (toSmooth_mem f)))

/-- Cuspidality does not depend on the data defining the height. -/
@[simp]
theorem uniformModerateGrowthCongr_mem_cuspidal_iff :
    uniformModerateGrowthCongr d d' f ∈ d'.cuspidal ↔ f ∈ d.cuspidal := by
  simp only [mem_cuspidal_iff_forall_isParabolic_constantTerm_eq_zero,
    toSmooth_uniformModerateGrowthCongr]

/-- **Smoothing by Schwartz functions preserves the cuspidal functions** in `𝒯([G])`. -/
theorem smoothing_mem_cuspidal [MeasurableSpace (∀ w, InfiniteLocalPoints K G w)]
    [BorelSpace (∀ w, InfiniteLocalPoints K G w)] [MeasurableSpace (FiniteAdelicPoints (𝓞 K) K G)]
    [BorelSpace (FiniteAdelicPoints (𝓞 K) K G)] (μ : Measure (∀ w, InfiniteLocalPoints K G w))
    [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] (ν : Measure (FiniteAdelicPoints (𝓞 K) K G))
    [ν.IsMulLeftInvariant] [IsLocallyFiniteMeasure ν] (Φ : d.SchwartzFunction)
    (hf : f ∈ d.cuspidal) : d.smoothing μ ν Φ f ∈ d.cuspidal :=
  TauCeti.UniformModerateGrowth.smoothing_mem_cuspidal _ ν Φ hf

end ConstantTerm

end AutomorphicData

end TauCeti.AdelicPoints
