/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CoulombSlice
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.WeakWhitney
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Regularity
import TauCeti.Topology.FiberBundle.Associated.Section

/-!
# Sobolev gauge transformations between smooth connections are smooth

Let `P → M` be a principal `G`-bundle over a compact manifold, `Θ` a smooth connection form on `P`,
and `dim M < 2 s`. The connections of class `H^s` on `P` are the `Θ + a` for
`a ∈ H^s(T*M ⊗ ad P)`, and a section `ξ` of `ad P` of class `H^(s + 1)` transforms them by
`Θ + a ↦ Θ + exp(ξ) · a` (`CovariantDerivative.sobolevGaugeExp`). This action is defined by a flow
on `H^s(T*M ⊗ ad P)`. By the Sobolev embedding `ξ` is continuous, so it also has a continuous gauge
function `exp ξ : P → G` (`TauCeti.AssociatedBundle.sobolevGaugeFunction`).

This file proves that a Sobolev gauge transformation between smooth connections is smooth. If
`exp(ξₘ) ⋯ exp(ξ₁) · η = ζ` for smooth `η` and `ζ` and `ξᵢ` of class `H^(s + 1)`, then the gauge
function `u = exp ξ₁ ⋯ exp ξₘ` is smooth and `Θ + ζ = Φ_u^* (Θ + η)`, where `Φ_u(y) = y · u(y)`.
In particular `Θ + η` and `Θ + ζ` are in the same orbit of the group of smooth gauge
transformations, and flat connections which are related in this way define the same point of
`TauCeti.PrincipalBundle.flatModuli`.

The sections `ξᵢ` need not be smooth, and neither do the connections between `Θ + η` and `Θ + ζ`.
Already for `m = 1` only `exp ξ` is smooth: for `G = SU(2)`, `P` trivial and a map `ν : M → 𝔰𝔲(2)`
of class `H^(s + 1)` with values in the sphere of the `X` with `X² = -1`, the section `ξ = 2 π ν`
has gauge function `1`, whether or not `ν` is smooth. Smooth gauge transformations applied before or
after the whole composite are covered as well, since these take smooth connections to smooth
connections.

For the proof, approximate the `ξᵢ` in `H^(s + 1)` by smooth sections. The composites `uₖ` of their
exponentials are smooth and converge locally uniformly to `u`. By continuity of the action, the
transforms `Θ + ηₖ = Φ_{uₖ}^* (Θ + η)` converge in `H^s`, hence locally uniformly, to `Θ + ζ`. The
first-order equation `θ (duₖ v) = (Θ + ηₖ)(v) - Ad(uₖ⁻¹) ((Θ + η)(v))`, with `θ` the left
Maurer–Cartan form of `G`, expresses the differentials of the `uₖ` through these data. So it holds
for `u`, and `u` gains a derivative over itself
(`TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeGroup_and_mpullback_gaugeMap_eq_of_tendsto`).

## Main definitions

* `TauCeti.AssociatedBundle.sobolevGaugeFunction`: the gauge function `exp ξ` of a section `ξ` of
  the adjoint bundle of class `H^r`, `dim M < 2 r`.

## Main results

* `TauCeti.AssociatedBundle.sobolevGaugeFunction_zero`,
  `TauCeti.AssociatedBundle.sobolevGaugeFunction_neg`: `exp 0 = 1` and `exp (-ξ) = (exp ξ)⁻¹`.
* `TauCeti.AssociatedBundle.continuous_uncurry_sobolevGaugeFunction`: `(ξ, y) ↦ (exp ξ)(y)`
  is continuous.
* `TauCeti.AssociatedBundle.continuous_uncurry_sectionFunction_continuousSection`: the vector
  representing `ξ` in the frame `y` is a continuous function of `(ξ, y)`.
* `TauCeti.AssociatedBundle.tendsto_apply_of_tendsto_ofContMDiffSection`,
  `TauCeti.AssociatedBundle.tendsto_add_apply_of_tendsto_ofContMDiffSection`: convergence in `H^s`
  of smooth tensorial one-forms, and of the connections they define, is locally uniform.
* `TauCeti.AssociatedBundle.exists_seq_tendsto_sobolevGaugeExp`: approximation of a Sobolev gauge
  transformation `exp ξ` by exponentials of smooth sections.
* `TauCeti.AssociatedBundle.mem_gaugeGroup_and_mpullback_gaugeMap_eq_of_tendsto_ofContMDiffSection`:
  a locally uniform limit of gauge transformations, whose transforms of a smooth connection converge
  in `H^s` to a smooth connection, is a gauge transformation.
* `TauCeti.AssociatedBundle.eq_ofContMDiffSection_of_tendsto_of_mpullback_gaugeMap_eq`: if gauge
  transformations converge locally uniformly to a smooth gauge transformation `w`, and their
  transforms of a smooth connection converge in `H^s`, then the limit is the transform by `w`.
* `TauCeti.AssociatedBundle.mem_gaugeGroup_and_mpullback_gaugeMap_eq_of_sobolevGaugeExp_eq`,
  `mem_gaugeGroup_and_mpullback_gaugeMap_list_prod_eq_of_foldl_sobolevGaugeExp_eq`:
  Sobolev gauge transformations between smooth connections, and composites of them, are smooth.
* `TauCeti.AssociatedBundle.mem_orbit_gaugeGroup_of_foldl_sobolevGaugeExp_eq`,
  `TauCeti.AssociatedBundle.flatModuli_mk_eq_mk_of_foldl_sobolevGaugeExp_eq`: Sobolev gauge
  equivalence of smooth connections, and of smooth flat connections, is smooth gauge equivalence.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.3 (the first-order equation of a gauge transformation relating two connections and the
  resulting bootstrapping) and §4.2.1 (Sobolev gauge transformations).
-/

public section

noncomputable section

open Bundle Filter FiberBundle Module MulOpposite TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, E)]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)) {r s : ℝ}
  {Θ : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1}

local notation "I₀" => 𝓘(ℝ, E)

/-! ### The gauge function of a Sobolev section -/

/-- **The gauge function `exp ξ`** of a section `ξ` of the adjoint bundle of class `H^r`,
`dim M < 2 r`: at a point `y` of the total space of `P` it is the exponential of the vector
representing the continuous section `ξ` in the frame `y`. -/
def sobolevGaugeFunction (hr : finrank ℝ E < 2 * r) (ξ : A.sobolevSpace r)
    (y : ManifoldTotalSpace G P) : G :=
  haveI : T2Space G := IG.t2Space_of_lieGroup ∞
  mulInvariantExp (I := IG) (G := G) ((AdjointModule.of (I := IG) (G := G)).symm
    (sectionFunction (A.continuousSection hr ξ) ((ManifoldTotalSpace.homeomorph G P).symm y)))

omit [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG] in
/-- The gauge function `exp ξ` at an arbitrary point `y` of the total space of `P`: the exponential
of the vector representing `ξ` in the frame `y`. -/
theorem sobolevGaugeFunction_apply (hr : finrank ℝ E < 2 * r) (ξ : A.sobolevSpace r)
    (y : ManifoldTotalSpace G P) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    sobolevGaugeFunction A hr ξ y =
      mulInvariantExp (I := IG) (G := G) ((AdjointModule.of (I := IG) (G := G)).symm
        (sectionFunction (A.continuousSection hr ξ)
          ((ManifoldTotalSpace.homeomorph G P).symm y))) := by
  rw [sobolevGaugeFunction]

omit [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG] in
/-- The gauge function `exp ξ` at the point `p` of the fibre over `x`. -/
theorem sobolevGaugeFunction_homeomorph (hr : finrank ℝ E < 2 * r)
    (ξ : A.sobolevSpace r) {x : M} (p : P x) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    sobolevGaugeFunction A hr ξ (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) =
      mulInvariantExp (I := IG) (G := G) ((AdjointModule.of (I := IG) (G := G)).symm
        (sectionFunction (A.continuousSection hr ξ) ⟨x, p⟩)) := by
  rw [sobolevGaugeFunction_apply, Homeomorph.symm_apply_apply]

/-- For a smooth section `ξ`, given by its equivariant function on the total space of `P`, the gauge
function is the pointwise exponential of this function. -/
@[simp]
theorem sobolevGaugeFunction_ofContMDiffSection (hr : finrank ℝ E < 2 * r)
    (ξ : adTensorialForms G P I₀ IG 0) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    sobolevGaugeFunction A hr (A.ofContMDiffSection r (adTensorialZeroFormsEquivSection ξ)) =
      fun y ↦ mulInvariantExp (I := IG) (G := G) (ξ.val.val y 0 : GroupLieAlgebra IG G) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  funext y
  obtain ⟨⟨x, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective y
  have h : sectionFunction (adTensorialZeroFormsEquivSection ξ) ⟨x, p⟩ =
      AdjointModule.of (I := IG) (G := G)
        (ξ.val.val (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) 0) :=
    (sectionFunction_eq_iff _ p _).2 (adTensorialZeroFormsEquivSection_apply_eq_mk ξ p).symm
  rw [sobolevGaugeFunction_homeomorph, A.continuousSection_ofContMDiffSection, h]
  -- The value of `ξ` lies in the model space `EG`, which is the Lie algebra by definition.
  exact congrArg (mulInvariantExp (I := IG) (G := G))
    (ContinuousLinearEquiv.symm_apply_apply (AdjointModule.of (I := IG) (G := G)) _)

omit [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG] [IG.Boundaryless] in
/-- The vector representing a section `ξ` of the adjoint bundle of class `H^r`, `dim M < 2 r`, in
the frame `y` depends jointly continuously on `ξ ∈ H^r` and `y`. -/
theorem continuous_uncurry_sectionFunction_continuousSection (hr : finrank ℝ E < 2 * r) :
    Continuous fun p : A.sobolevSpace r × ManifoldTotalSpace G P ↦
      sectionFunction (A.continuousSection hr p.1) ((ManifoldTotalSpace.homeomorph G P).symm p.2) :=
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have hp : Continuous fun q : A.sobolevSpace r × ManifoldTotalSpace G P ↦
      (ManifoldTotalSpace.homeomorph G P).symm q.2 :=
    (ManifoldTotalSpace.homeomorph G P).symm.continuous.comp continuous_snd
  continuous_of_mk_eq hp ((A.continuous_totalSpace_continuousSection hr).comp
    (continuous_fst.prodMk ((FiberBundle.continuous_proj G P).comp hp)))
      fun _ ↦ mk_sectionFunction _ _

omit [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG] in
/-- **The gauge function `exp ξ` depends jointly continuously on `ξ ∈ H^r` and the point.** -/
theorem continuous_uncurry_sobolevGaugeFunction (hr : finrank ℝ E < 2 * r) :
    Continuous fun p : A.sobolevSpace r × ManifoldTotalSpace G P ↦
      sobolevGaugeFunction A hr p.1 p.2 := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  exact (contMDiff_mulInvariantExp (I := IG) (G := G)).continuous.comp <|
    (AdjointModule.of (I := IG) (G := G)).symm.continuous.comp <|
      continuous_uncurry_sectionFunction_continuousSection A hr

omit [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG] in
/-- The gauge function of the zero section is constant: `exp 0 = 1`. -/
@[simp]
theorem sobolevGaugeFunction_zero (hr : finrank ℝ E < 2 * r) :
    sobolevGaugeFunction (P := P) A hr 0 = 1 := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  funext y
  obtain ⟨⟨x, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective y
  have h : sectionFunction (A.continuousSection hr 0) ⟨x, p⟩ = 0 :=
    (sectionFunction_eq_iff _ p _).2 (by rw [map_zero, Pi.zero_apply, mk_zero])
  rw [sobolevGaugeFunction_homeomorph, h, map_zero, mulInvariantExp_zero, Pi.one_apply]

omit [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG] in
/-- The gauge function of `-ξ` is the inverse of that of `ξ`: `exp (-ξ) = (exp ξ)⁻¹`. -/
@[simp]
theorem sobolevGaugeFunction_neg (hr : finrank ℝ E < 2 * r) (ξ : A.sobolevSpace r) :
    sobolevGaugeFunction (P := P) A hr (-ξ) = (sobolevGaugeFunction A hr ξ)⁻¹ := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  funext y
  obtain ⟨⟨x, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective y
  have h : sectionFunction (A.continuousSection hr (-ξ)) ⟨x, p⟩ =
      -sectionFunction (A.continuousSection hr ξ) ⟨x, p⟩ :=
    (sectionFunction_eq_iff _ p _).2 (by rw [mk_neg, mk_sectionFunction, map_neg, Pi.neg_apply])
  rw [Pi.inv_apply, sobolevGaugeFunction_homeomorph, sobolevGaugeFunction_homeomorph, h, map_neg,
    mulInvariantExp_neg]

omit [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG] in
/-- The gauge function of a Sobolev section is equivariant for conjugation:
`(exp ξ)(y · g) = g⁻¹ (exp ξ)(y) g`. -/
theorem sobolevGaugeFunction_op_smul (hr : finrank ℝ E < 2 * r)
    (ξ : A.sobolevSpace r) (g : G) (y : ManifoldTotalSpace G P) :
    sobolevGaugeFunction A hr ξ (op g • y) = g⁻¹ * sobolevGaugeFunction A hr ξ y * g := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  obtain ⟨⟨x, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective y
  have h := Lie.conj_mulInvariantExp_eq_adjointContinuousLinearEquiv (I := IG) g⁻¹
    ((AdjointModule.of (I := IG) (G := G)).symm
      (sectionFunction (A.continuousSection hr ξ) ⟨x, p⟩))
  rw [inv_inv] at h
  rw [ManifoldTotalSpace.smul_homeomorph, sobolevGaugeFunction_homeomorph,
    sobolevGaugeFunction_homeomorph, sectionFunction_smul, AdjointModule.of_symm_smul, h,
    Lie.adjointContinuousLinearMap_eq_coe, ContinuousLinearEquiv.coe_coe]

/-! ### Convergence of one-forms -/

omit [IG.Boundaryless] in
/-- The evaluation of tensorial one-forms at tangent vectors of the total space of `P` extends to a
jointly continuous function `X` on `H^s` times the tangent bundle: `X (w, v)` represents the value
of the continuous section `w` at the projection of `v` to the base. -/
private theorem exists_continuous_eval_oneForm (hs : finrank ℝ E < 2 * s) :
    ∃ X : B.sobolevSpace s × TangentBundle (𝓘(ℝ, E).prod IG)
        (ManifoldTotalSpace G P) → AdjointModule IG G, Continuous X ∧
      (∀ w v, mk G ((ManifoldTotalSpace.homeomorph G P).symm v.proj).snd (X (w, v)) =
        B.continuousSection hs w (ManifoldTotalSpace.proj G P v.proj)
          (mfderiv (𝓘(ℝ, E).prod IG) I₀ (ManifoldTotalSpace.proj G P) v.proj v.snd)) ∧
      ∀ (η : adTensorialForms G P I₀ IG 1) (v : TangentBundle (𝓘(ℝ, E).prod IG)
        (ManifoldTotalSpace G P)),
        X (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η), v) =
          AdjointModule.of (I := IG) (G := G) (η.val.val v.proj ![v.snd]) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let T := TangentBundle (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P)
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P I₀ IG
  have hv : Continuous fun q : B.sobolevSpace s × T ↦ q.2.proj :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  -- The vector representing `w(dπ v)`, for `w ∈ H^s`, in the frame which is the base point of `v`.
  choose X hX using fun q : B.sobolevSpace s × T ↦
    (mk_bijective (G := G) (F := AdjointModule IG G)
      ((ManifoldTotalSpace.homeomorph G P).symm q.2.proj).snd).2
        (B.continuousSection hs q.1 (ManifoldTotalSpace.proj G P q.2.proj)
          (mfderiv (𝓘(ℝ, E).prod IG) I₀ (ManifoldTotalSpace.proj G P) q.2.proj
            q.2.snd))
  refine ⟨X, continuous_of_mk_eq ((ManifoldTotalSpace.homeomorph G P).symm.continuous.comp hv)
    (Continuous.clm_bundle_apply (𝕜 := ℝ) ((B.continuous_totalSpace_continuousSection hs).comp
      (continuous_fst.prodMk (hπ.continuous.comp hv)))
        ((hπ.continuous_tangentMap (by simp)).comp continuous_snd)) hX, fun w v ↦ hX (w, v),
    fun η v ↦ ?_⟩
  refine (mk_bijective (G := G) (F := AdjointModule IG G) _).1 ((hX _).trans ?_)
  rw [B.continuousSection_ofContMDiffSection]
  exact adTensorialOneFormsEquivSection_proj_apply_mfderiv η v.proj v.snd

omit [IG.Boundaryless] in
/-- **Convergence in `H^s` of tensorial one-forms is locally uniform**, `dim M < 2 s`: the values at
tangent vectors of the total space of `P` converge jointly in the index and the tangent vector. -/
theorem tendsto_apply_of_tendsto_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    {α : Type*} {l : Filter α} {η : α → adTensorialForms G P I₀ IG 1}
    {ζ : adTensorialForms G P I₀ IG 1}
    (h : Tendsto (fun i ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection (η i))) l
      (𝓝 (B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ))))
    (v : TangentBundle (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P)) :
    Tendsto (fun p : α × TangentBundle (𝓘(ℝ, E).prod IG)
        (ManifoldTotalSpace G P) ↦ (η p.1).val.val p.2.proj ![p.2.snd])
      (l ×ˢ 𝓝 v) (𝓝 (ζ.val.val v.proj ![v.snd])) := by
  obtain ⟨X, hX, -, hval⟩ := exists_continuous_eval_oneForm B hs
  have hval' (η : adTensorialForms G P I₀ IG 1) (v : TangentBundle
      (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P)) :
      (AdjointModule.of (I := IG) (G := G)).symm
        (X (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η), v)) =
          η.val.val v.proj ![v.snd] :=
    (congrArg _ (hval η v)).trans
      (ContinuousLinearEquiv.symm_apply_apply (AdjointModule.of (I := IG) (G := G)) _)
  have hlim := (((AdjointModule.of (I := IG) (G := G)).symm.continuous.comp hX).tendsto
    (B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ), v)).comp
      ((h.prodMap tendsto_id).mono_right nhds_prod_eq.ge)
  rw [Function.comp_apply, hval'] at hlim
  exact hlim.congr fun p ↦ hval' (η p.1) p.2

omit [IG.Boundaryless] in
/-- **Convergence in `H^s` of connections is locally uniform**, `dim M < 2 s`: if the tensorial
one-forms `η i` converge to `ζ` in `H^s`, then the values of the connection forms `Θ + η i` at
tangent vectors of the total space of `P` converge to those of `Θ + ζ`, jointly in the index and
the tangent vector. -/
theorem tendsto_add_apply_of_tendsto_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    {α : Type*} {l : Filter α} {η : α → adTensorialForms G P I₀ IG 1}
    {ζ : adTensorialForms G P I₀ IG 1}
    (h : Tendsto (fun i ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection (η i))) l
      (𝓝 (B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ))))
    (v : TangentBundle (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P)) :
    Tendsto (fun p : α × TangentBundle (𝓘(ℝ, E).prod IG)
        (ManifoldTotalSpace G P) ↦ (Θ + (η p.1).val).val p.2.proj ![p.2.snd])
      (l ×ˢ 𝓝 v) (𝓝 ((Θ + ζ.val).val v.proj ![v.snd])) := by
  have hadd (η : adTensorialForms G P I₀ IG 1)
      (v : TangentBundle (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P)) :
      (Θ + η.val).val v.proj ![v.snd] =
        Θ.tangentBundleMap v + η.val.val v.proj ![v.snd] := by
    rw [Submodule.coe_add, Pi.add_apply, add_apply, SmoothForm.tangentBundleMap_apply]
  rw [hadd]
  exact (((Θ.tangentBundleMap.contMDiff.continuous.tendsto v).comp tendsto_snd).add
    (tendsto_apply_of_tendsto_ofContMDiffSection B hs h v)).congr fun p ↦ (hadd (η p.1) p.2).symm

/-! ### Regularity of Sobolev gauge transformations -/

/-- **Smooth approximation of a Sobolev gauge transformation `exp ξ`**, `dim M < 2 s`: there are
smooth sections `X k` of the adjoint bundle, given by their equivariant functions on the total space
of `P`, such that the gauge functions `exp (X k)` converge locally uniformly to `exp ξ`, and
`exp (X k) · a k` converges to `exp ξ · a` in `H^s` whenever `a k` converges to `a`. -/
theorem exists_seq_tendsto_sobolevGaugeExp (hΘ : IsConnectionForm Θ) (hs : finrank ℝ E < 2 * s)
    (ξ : A.sobolevSpace (s + 1)) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    ∃ X : ℕ → adTensorialForms G P I₀ IG 0,
      (∀ y, Tendsto (fun p : ℕ × ManifoldTotalSpace G P ↦
        mulInvariantExp (I := IG) (G := G) ((X p.1).val.val p.2 0 : GroupLieAlgebra IG G))
          (atTop ×ˢ 𝓝 y) (𝓝 (sobolevGaugeFunction A (hs.trans (by linarith)) ξ y))) ∧
      ∀ {a : ℕ → B.sobolevSpace s} {a₀ : B.sobolevSpace s}, Tendsto a atTop (𝓝 a₀) →
        Tendsto (fun k ↦ (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs
            (A.ofContMDiffSection (s + 1) (adTensorialZeroFormsEquivSection (X k))) (a k)) atTop
          (𝓝 ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
            (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a₀)) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have hs' : finrank ℝ E < 2 * (s + 1) := hs.trans (by linarith)
  obtain ⟨σ, hσ, hσlim⟩ := mem_closure_iff_seq_limit.1 (A.denseRange_ofContMDiffSection (s + 1) ξ)
  choose ξ' hξ' using fun k ↦ (hσ k)
  obtain ⟨X, rfl⟩ : ∃ X : ℕ → adTensorialForms G P I₀ IG 0,
      ξ' = fun k ↦ adTensorialZeroFormsEquivSection (X k) :=
    ⟨fun k ↦ adTensorialZeroFormsEquivSection.symm (ξ' k), by simp⟩
  obtain rfl := funext hξ'
  refine ⟨X, fun y ↦ ?_, fun ha ↦ ?_⟩
  · exact (((continuous_uncurry_sobolevGaugeFunction A hs').tendsto (ξ, y)).comp
      ((hσlim.prodMap tendsto_id).mono_right nhds_prod_eq.ge)).congr fun p ↦
        congrFun (sobolevGaugeFunction_ofContMDiffSection A hs' (X p.1)) p.2
  · exact (((covariantDerivative (F := AdjointModule IG G) Θ).contDiff_sobolevGaugeExp A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs (n := 0)).continuous.tendsto _).comp
        (hσlim.prodMk_nhds ha)

/-- **Limits of gauge transformations between smooth connections are smooth.** Let `u i` be gauge
transformations converging locally uniformly to a function `w` on the total space of `P`,
`dim M < 2 s`, such that the transforms `Θ + η' i = Φ_{u i}^* (Θ + η)` of a smooth connection
`Θ + η` converge in `H^s` to a smooth connection `Θ + ζ`. Then `w` belongs to the gauge group and
`Θ + ζ` is the pullback of `Θ + η` along it. -/
theorem mem_gaugeGroup_and_mpullback_gaugeMap_eq_of_tendsto_ofContMDiffSection
    (hΘ : IsConnectionForm Θ) (hs : finrank ℝ E < 2 * s) {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → ManifoldTotalSpace G P → G} {w : ManifoldTotalSpace G P → G}
    (hu : ∀ i, u i ∈ gaugeGroup G P I₀ IG)
    (hw : ∀ y, Tendsto (fun p : α × ManifoldTotalSpace G P ↦ u p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (w y)))
    {η ζ : adTensorialForms G P I₀ IG 1} {η' : α → adTensorialForms G P I₀ IG 1}
    (heq : ∀ i, Θ + (η' i).val = SmoothForm.mpullback (gaugeMap (u i))
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup (hu i))) (Θ + η.val))
    (h : Tendsto (fun i ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection (η' i))) l
      (𝓝 (B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ)))) :
    w ∈ gaugeGroup G P I₀ IG ∧
      TauCeti.mpullback (F := EG) (𝓘(ℝ, E).prod IG) (𝓘(ℝ, E).prod IG) (gaugeMap w)
        (Θ + η.val).val = (Θ + ζ.val).val :=
  (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
    ).mem_gaugeGroup_and_mpullback_gaugeMap_eq_of_tendsto (.of_forall hu) hw fun v ↦
      (tendsto_add_apply_of_tendsto_ofContMDiffSection B hs h v).congr fun p ↦ by
        rw [heq, SmoothForm.coe_mpullback]

omit [IG.Boundaryless] in
/-- A limit `b` in `H^s` of smooth tensorial one-forms `η i` is a rough one-form `φ` on the total
space of `P`, to which the `η i` converge locally uniformly, and which determines `b`. -/
private theorem exists_roughForm_tendsto (hs : finrank ℝ E < 2 * s) {α : Type*} {l : Filter α}
    {η : α → adTensorialForms G P I₀ IG 1} {b : B.sobolevSpace s}
    (h : Tendsto (fun i ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection (η i))) l (𝓝 b)) :
    ∃ φ : RoughForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1,
      (∀ v : TangentBundle (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P),
        Tendsto (fun p : α × TangentBundle (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) ↦
          (η p.1).val.val p.2.proj ![p.2.snd]) (l ×ˢ 𝓝 v) (𝓝 (φ v.proj ![v.snd]))) ∧
      ∀ ζ : adTensorialForms G P I₀ IG 1, φ = ζ.val.val →
        b = B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) := by
  obtain ⟨X, hX, hmk, hval⟩ := exists_continuous_eval_oneForm B hs
  let of := AdjointModule.of (I := IG) (G := G)
  -- The form `b(dπ ·)`, read in the frame given by the base point.
  let e (y : ManifoldTotalSpace G P) := mkContinuousLinearEquiv (F := AdjointModule IG G) ℝ G
    ((ManifoldTotalSpace.homeomorph G P).symm y).snd
  let φ : RoughForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1 := fun y ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓘(ℝ, E).prod IG) y) EG (0 : Fin 1)
      (of.symm.toContinuousLinearMap ∘L (e y).symm.toContinuousLinearMap ∘L
        B.continuousSection hs b (ManifoldTotalSpace.proj G P y) ∘L
          mfderiv (𝓘(ℝ, E).prod IG) I₀ (ManifoldTotalSpace.proj G P) y)
  have hφ (v : TangentBundle (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P)) :
      φ v.proj ![v.snd] = of.symm (X (b, v)) :=
    congrArg of.symm ((ContinuousLinearEquiv.symm_apply_eq _).2
      ((hmk b v).symm.trans (mkContinuousLinearEquiv_apply _ _).symm))
  have hval' (η : adTensorialForms G P I₀ IG 1) (v : TangentBundle
      (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P)) :
      of.symm (X (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η), v)) =
        η.val.val v.proj ![v.snd] :=
    (congrArg _ (hval η v)).trans (of.symm_apply_apply _)
  refine ⟨φ, fun v ↦ ?_, fun ζ hζ ↦ B.continuousSection_injective hs ?_⟩
  · rw [hφ]
    exact (((of.symm.continuous.comp hX).tendsto (b, v)).comp
      ((h.prodMap tendsto_id).mono_right nhds_prod_eq.ge)).congr fun p ↦ hval' (η p.1) p.2
  · refine funext fun x ↦ ContinuousLinearMap.ext fun z ↦ ?_
    obtain ⟨y, rfl⟩ := ManifoldTotalSpace.proj_surjective (F := G) (E := P) x
    obtain ⟨v, rfl⟩ : ∃ v, mfderiv (𝓘(ℝ, E).prod IG) I₀ (ManifoldTotalSpace.proj G P) y v = z :=
      (ManifoldTotalSpace.isSubmersion_proj ∞ G P I₀ IG).surjective_mfderiv (by simp) y z
    have h := (hφ ⟨y, v⟩).symm.trans ((congrArg (fun φ ↦ φ y ![v]) hζ).trans (hval' ζ ⟨y, v⟩).symm)
    exact (hmk b ⟨y, v⟩).symm.trans ((congrArg _ (of.symm.injective h)).trans (hmk _ ⟨y, v⟩))

/-- **The limit of the transforms is determined by the limit of the gauge functions.** Let `u i` be
gauge transformations converging locally uniformly to an element `w` of the gauge group,
`dim M < 2 s`, such that the transforms `Θ + η' i = Φ_{u i}^* (Θ + η)` of a smooth connection
`Θ + η` converge in `H^s` to some `b`. Then `b` is the class of the smooth one-form `ζ` for which
`Θ + ζ` is the pullback of `Θ + η` along `w`. -/
theorem eq_ofContMDiffSection_of_tendsto_of_mpullback_gaugeMap_eq
    (hΘ : IsConnectionForm Θ) (hs : finrank ℝ E < 2 * s) {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → ManifoldTotalSpace G P → G} {w : ManifoldTotalSpace G P → G}
    (hu : ∀ i, u i ∈ gaugeGroup G P I₀ IG)
    (hw : ∀ y, Tendsto (fun p : α × ManifoldTotalSpace G P ↦ u p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (w y)))
    {η ζ : adTensorialForms G P I₀ IG 1} {η' : α → adTensorialForms G P I₀ IG 1}
    (heq : ∀ i, Θ + (η' i).val = SmoothForm.mpullback (gaugeMap (u i))
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup (hu i))) (Θ + η.val))
    {b : B.sobolevSpace s}
    (h : Tendsto (fun i ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection (η' i))) l (𝓝 b))
    (hζ : TauCeti.mpullback (F := EG) (𝓘(ℝ, E).prod IG) (𝓘(ℝ, E).prod IG) (gaugeMap w)
      (Θ + η.val).val = (Θ + ζ.val).val) :
    b = B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) := by
  obtain ⟨φ, hφ, hb⟩ := exists_roughForm_tendsto B hs h
  refine hb ζ (add_right_injective Θ.val ?_)
  refine ((hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
    ).mdifferentiable_and_mpullback_gaugeMap_eq_of_tendsto (A' := Θ.val + φ) (.of_forall fun i ↦
      (contMDiff_of_mem_gaugeGroup (hu i)).mdifferentiable (by simp)) hw fun v ↦ ?_).2.symm.trans hζ
  rw [Pi.add_apply, add_apply, ← SmoothForm.tangentBundleMap_apply]
  refine (((Θ.tangentBundleMap.contMDiff.continuous.tendsto v).comp tendsto_snd).add
    (hφ v)).congr fun p ↦ ?_
  rw [← SmoothForm.coe_mpullback (hf := contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup (hu p.1))),
    ← heq, Submodule.coe_add, Pi.add_apply, add_apply, Function.comp_apply,
    SmoothForm.tangentBundleMap_apply]

/-- Smooth approximation of a composite of Sobolev gauge transformations `exp ξ₁, …, exp ξₘ`,
applied to a smooth connection `Θ + η`: gauge transforms `Θ + η'ₖ` of `Θ + η` by elements `uₖ` of
the gauge group, where `uₖ` converges locally uniformly to `exp ξ₁ ⋯ exp ξₘ` and `η'ₖ` converges in
`H^s` to the transform of `η`. -/
private theorem exists_seq_smooth (hΘ : IsConnectionForm Θ)
    (hs : finrank ℝ E < 2 * s)
    (η : adTensorialForms G P I₀ IG 1) (L : List (A.sobolevSpace (s + 1))) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ (u : ℕ → ManifoldTotalSpace G P → G) (hu : ∀ k, u k ∈ gaugeGroup G P I₀ IG)
      (η' : ℕ → adTensorialForms G P I₀ IG 1),
      (∀ k, Θ + (η' k).val = SmoothForm.mpullback (gaugeMap (u k))
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup (hu k))) (Θ + η.val)) ∧
      (∀ y, Tendsto (fun p : ℕ × ManifoldTotalSpace G P ↦ u p.1 p.2) (atTop ×ˢ 𝓝 y)
        (𝓝 ((L.map (sobolevGaugeFunction A (hs.trans (by linarith)))).prod y))) ∧
      Tendsto (fun k ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection (η' k))) atTop
        (𝓝 (L.foldl (fun a ξ ↦ (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a)
            (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)))) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ ↦ 1, fun _ ↦ one_mem _, fun _ ↦ η, fun k ↦ ?_, fun y ↦ tendsto_const_nhds,
      tendsto_const_nhds⟩
    exact (inv_smul_eq_mpullback (1 : gaugeGroup G P I₀ IG) (Θ + η.val)).symm.trans
      (by rw [inv_one, one_smul]) |>.symm
  | append_singleton L ξ ih =>
    obtain ⟨u, hu, η', heq, hulim, hη'⟩ := ih
    obtain ⟨X, hXlim, hX⟩ := exists_seq_tendsto_sobolevGaugeExp A B hΘ hs ξ
    have hexp (k : ℕ) := mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 (X k).property)
    refine ⟨fun k ↦ u k * fun y ↦ mulInvariantExp (I := IG) (G := G)
        ((X k).val.val y 0 : GroupLieAlgebra IG G), fun k ↦ mul_mem (hu k) (hexp k),
      fun k ↦ expGaugeTransform hΘ (X k) (η' k), fun k ↦ ?_, fun y ↦ ?_, ?_⟩
    · rw [add_coe_expGaugeTransform, heq k,
        mpullback_gaugeMap_mul (hu k) (contMDiff_of_mem_gaugeGroup (hexp k))]
    · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      exact (hulim y).mul (hXlim y)
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [← sobolevGaugeExp_ofContMDiffSection_eq_expGaugeTransform A B hΘ hs]
      exact hX hη'

/-- **Composites of Sobolev gauge transformations between smooth connections are smooth.** Let
`ξ₁, …, ξₘ` be sections of the adjoint bundle of class `H^(s + 1)`, `dim M < 2 s`, and apply
`exp(ξ₁), …, exp(ξₘ)` successively to a smooth connection `Θ + η`. If the result is a smooth
connection `Θ + ζ`, then the gauge function `exp ξ₁ ⋯ exp ξₘ` belongs to the gauge group and
`Θ + ζ` is the pullback of `Θ + η` along it. The intermediate connections need only be of class
`H^s`. -/
theorem mem_gaugeGroup_and_mpullback_gaugeMap_list_prod_eq_of_foldl_sobolevGaugeExp_eq
    (hΘ : IsConnectionForm Θ) (hs : finrank ℝ E < 2 * s)
    {η ζ : adTensorialForms G P I₀ IG 1} {L : List (A.sobolevSpace (s + 1))} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    L.foldl (fun a ξ ↦ (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
        (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a)
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) →
      (L.map (sobolevGaugeFunction A (hs.trans (by linarith)))).prod ∈ gaugeGroup G P I₀ IG ∧
        TauCeti.mpullback (F := EG) (𝓘(ℝ, E).prod IG)
          (𝓘(ℝ, E).prod IG)
          (gaugeMap (L.map (sobolevGaugeFunction A (hs.trans (by linarith)))).prod)
            (Θ + η.val).val = (Θ + ζ.val).val := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  intro h
  obtain ⟨u, hu, η', heq, hulim, hη'⟩ := exists_seq_smooth A B hΘ hs η L
  rw [h] at hη'
  exact mem_gaugeGroup_and_mpullback_gaugeMap_eq_of_tendsto_ofContMDiffSection B hΘ hs hu hulim heq
    hη'

/-- **A Sobolev gauge transformation between smooth connections is smooth.** Let `ξ` be a section of
the adjoint bundle of class `H^(s + 1)`, `dim M < 2 s`, such that `exp(ξ)` transforms the smooth
connection `Θ + η` to a smooth connection `Θ + ζ`. Then the gauge function `exp ξ` is smooth, hence
an element of the gauge group, and `Θ + ζ = Φ_{exp ξ}^* (Θ + η)`. The section `ξ` itself need not be
smooth. -/
theorem mem_gaugeGroup_and_mpullback_gaugeMap_eq_of_sobolevGaugeExp_eq (hΘ : IsConnectionForm Θ)
    (hs : finrank ℝ E < 2 * s) {η ζ : adTensorialForms G P I₀ IG 1}
    {ξ : A.sobolevSpace (s + 1)} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
        (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) →
      sobolevGaugeFunction A (hs.trans (by linarith)) ξ ∈ gaugeGroup G P I₀ IG ∧
        TauCeti.mpullback (F := EG) (𝓘(ℝ, E).prod IG)
          (𝓘(ℝ, E).prod IG)
          (gaugeMap (sobolevGaugeFunction A (hs.trans (by linarith)) ξ)) (Θ + η.val).val =
            (Θ + ζ.val).val := by
  intro h
  simpa only [List.map_singleton, List.prod_singleton] using
    mem_gaugeGroup_and_mpullback_gaugeMap_list_prod_eq_of_foldl_sobolevGaugeExp_eq A B hΘ hs
      (L := [ξ]) h

/-- **Smooth connections which are gauge equivalent by Sobolev gauge transformations are smoothly
gauge equivalent.** If a composite of transformations `exp ξ₁, …, exp ξₘ`, `ξᵢ` of class `H^(s +
1)`, takes the smooth connection `Θ + η` to the smooth connection `Θ + ζ`, then these are in the
same orbit of the group of smooth gauge transformations. The intermediate connections need only be
of class `H^s`. -/
theorem mem_orbit_gaugeGroup_of_foldl_sobolevGaugeExp_eq (hΘ : IsConnectionForm Θ)
    (hs : finrank ℝ E < 2 * s) {η ζ : adTensorialForms G P I₀ IG 1}
    {L : List (A.sobolevSpace (s + 1))} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    L.foldl (fun a ξ ↦ (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
        (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a)
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) →
      Θ + ζ.val ∈ MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + η.val) := by
  intro h
  obtain ⟨hu, heq⟩ :=
    mem_gaugeGroup_and_mpullback_gaugeMap_list_prod_eq_of_foldl_sobolevGaugeExp_eq A B hΘ hs h
  exact (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
    ).mem_orbit_of_mpullback_gaugeMap_eq
      ((contMDiff_of_mem_gaugeGroup hu).mdifferentiable (by simp)) (mem_gaugeGroup_iff.1 hu).2 heq

/-- **Flat connections which are gauge equivalent by Sobolev gauge transformations define the same
point of the moduli space.** If a composite of transformations `exp ξ₁, …, exp ξₘ`, `ξᵢ` of class
`H^(s + 1)`, takes the smooth flat connection `Θ + η` to the smooth flat connection `Θ + ζ`, then
these have the same class in `TauCeti.PrincipalBundle.flatModuli`, the quotient by the group of
smooth gauge transformations. -/
theorem flatModuli_mk_eq_mk_of_foldl_sobolevGaugeExp_eq (hΘ : IsConnectionForm Θ)
    (hs : finrank ℝ E < 2 * s) {β : EG →L[ℝ] EG →L[ℝ] EG}
    {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆} {η ζ : adTensorialForms G P I₀ IG 1}
    (hη : Θ + η.val ∈ flatConnectionForms G P I₀ IG hβ)
    (hζ : Θ + ζ.val ∈ flatConnectionForms G P I₀ IG hβ) {L : List (A.sobolevSpace (s + 1))} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    L.foldl (fun a ξ ↦ (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
        (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a)
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) →
      (Quotient.mk'' ⟨_, hη⟩ : flatModuli G P I₀ IG hβ) = Quotient.mk'' ⟨_, hζ⟩ := by
  intro h
  obtain ⟨hu, heq⟩ :=
    mem_gaugeGroup_and_mpullback_gaugeMap_list_prod_eq_of_foldl_sobolevGaugeExp_eq A B hΘ hs h
  exact flatModuli_mk_eq_mk_of_mpullback_gaugeMap_eq
    ((contMDiff_of_mem_gaugeGroup hu).mdifferentiable (by simp)) (mem_gaugeGroup_iff.1 hu).2 heq

end TauCeti.AssociatedBundle
