/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.Slice.Linear
public import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology
public import TauCeti.Geometry.Symplectic.AtiyahBott.Kuranishi
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding.OneForm
import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology.Duality
import TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology.Duality

/-!
# The descended symplectic forms on the zero-level quotient and on the gauge quotient

Let `P` be a principal `G`-bundle over a closed oriented surface `Σ` with a Riemannian metric, `G`
compact, `κ` a symmetric nondegenerate `Ad`-invariant bilinear form on the Lie algebra, and `Θ` a
connection form on `P` with central curvature, for instance a flat one. Near `Θ`, Kuranishi's
thickening is a finite-dimensional manifold of one-forms with an action of the stabilizer `Z_Θ` of
`Θ` in the gauge group and a moment map `m`, `TauCeti.PrincipalBundle.stabilizerMoment`, and
`η ↦ [Θ + η]` maps the quotient by `Z_Θ` of the zero level of `m` to the space of gauge equivalence
classes of connections with the curvature `F_Θ`. This file compares the symplectic data of the two
sides at a point `η` of the zero level. Write `A = Θ + η`.

* **The Zariski tangent space of the zero level.** The equations of the thickening and `m = 0`,
  linearized at `η`, have as solutions the one-forms `a` with `d_Θ^* a = 0` and `d_A a = 0`, the
  linearized slice `W_η` (`TauCeti.AssociatedBundle.linearizedSlice`).
* **The Zariski tangent space of the gauge quotient.** The first-order deformations of `A` with the
  same curvature, modulo infinitesimal gauge transformations, form the first cohomology
  `H¹_A(Σ; ad P)`, which has the form `([a], [b]) ↦ ∫_Σ κ(a ∧ b)`. Under the map `a ↦ [a]` from
  `W_η` to `H¹_A` this form pulls back to the restriction of the Atiyah–Bott form `Ω`.
* **Comparison.** For `η` near `0`, the map `W_η → H¹_A` is surjective and its kernel is the tangent
  space of the orbit of `Z_Θ` through `η`, which is also the radical of `Ω` on `W_η`. So the form
  which `Ω` induces on `W_η` modulo the orbit directions is the symplectic form of `H¹_A`.
* **Orbit types.** The stabilizer `Z_A` of `A` in the gauge group is the stabilizer of `η` in `Z_Θ`.
  It acts on `W_η` and on `H¹_A`, and its fixed vectors are the directions, modulo the orbits, in
  which the orbit type does not change. The map sends the fixed vectors of `W_η` onto those of
  `H¹_A`. So the forms induced by `Ω` on the directions along the orbit-type stratum agree on the
  two sides.

The comparison is one of tangent spaces: no smooth structure on the strata of the gauge quotient is
constructed here.

## Main results

In the namespace `TauCeti.AssociatedBundle`:

* `mem_linearizedSlice_iff_deriv_stabilizerMoment`: `W_η` is the space of solutions of the
  linearized equations of the zero level.
* `atiyahBottForm_linearizedSliceToCohomology`: `W_η → H¹_A` preserves the forms.
* `exists_mem_nhds_atiyahBottForm_linearizedSliceToCohomology_eq_and_surjective`: the comparison.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. 134 (1991),
  375–422, §§1–2 (the forms on the orbit-type strata of a symplectic quotient).
-/

public section

noncomputable section

open Bundle Filter Function Module TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

section SliceForm

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M] [T2Space M]
  [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The linearized slice carries the form of the first cohomology**: for `a` and `b` in the
linearized slice at `η`, the descended form of the classes `[a]` and `[b]` in `H¹_{Θ + η}` is
`Ω(a, b)`. -/
theorem atiyahBottForm_linearizedSliceToCohomology
    (covT : _root_.CovariantDerivative IB EB (TangentSpace IB : M → Type _))
    [covT.ContMDiffCovariantDerivative ∞] (η : adTensorialForms G P IB IG 1)
    (a b : linearizedSlice hβ hΘ covT η) :
    adCohomologyOne.atiyahBottForm hκ o hβ hκs
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property))
        (linearizedSliceToCohomology hβ hΘ covT η a) (linearizedSliceToCohomology hβ hΘ covT η b) =
      atiyahBottForm hκ o a.val b.val := by
  rw [linearizedSliceToCohomology_apply, linearizedSliceToCohomology_apply,
    adCohomologyOne.atiyahBottForm_mk_mk]

end SliceForm

section Linearization

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M] [T2Space M]
  [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IsIsometricSMul G (AdjointModule IG G)]

/-- **The linearized equations of the zero level of the moment map.** Let `Θ` be a connection form
with central curvature on a principal bundle over a closed oriented surface, and `η` a one-form. A
one-form `a` is in the linearized slice at `η`, that is `d_Θ^* a = 0` and `d_{Θ + η} a = 0`, if and
only if it solves the linearizations at `η` of the equations `d_Θ^* η = 0`,
`d_Θ^* (F_{Θ + η} - F_Θ) = 0` and `m(η) = 0` which define the zero level of the moment map `m` of
the stabilizer of `Θ` in Kuranishi's thickening. The linearization of the curvature `F_{Θ + η}` at
`η` in the direction `a` is `d_{Θ + η} a`. -/
theorem mem_linearizedSlice_iff_deriv_stabilizerMoment
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) {η a : adTensorialForms G P IB IG 1} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    a ∈ linearizedSlice hβ hΘ (leviCivitaConnection IB M) η ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection IB M) (adTensorialOneFormsEquivSection a) = 0 ∧
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothExteriorCodifferential
          (leviCivitaConnection IB M) (adTensorialFormsEquivAdjointBundleForms G P IB IG 2
            (adCovariantExtDeriv hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property))
              a)).toContMDiffSection = 0 ∧
        ∀ ξ, deriv (fun t : ℝ ↦ stabilizerMoment hβ hΘ hκ o hκs (η + t • a) ξ) 0 = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have hA := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
  -- The derivative of `⟨m, ξ⟩` is the pairing of `d_A a` with `ξ`.
  have hm (ξ : LinearMap.ker (adCovariantDeriv hβ hΘ)) :
      deriv (fun t : ℝ ↦ stabilizerMoment hβ hΘ hκ o hκs (η + t • a) ξ) 0 =
        adCohomologyTwo.poincarePairing hκ o hβ hκs hΘ
          (adCohomologyTwo.mk hβ hΘ (adCovariantExtDeriv hβ hA a)) ξ := by
    rw [(hasDerivAt_stabilizerMoment_add_smul hβ hΘ hκ o hκs η a ξ).deriv,
      adCohomologyTwo.poincarePairing_mk_apply, ← SmoothForm.integralTopFormₗ_apply,
      integralTopFormₗ_adPairing_adCovariantExtDeriv hκ o hβ hκs hA, map_neg, LinearMap.neg_apply]
  simp only [hm]
  rw [mem_linearizedSlice_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨?_, fun ξ ↦ ?_⟩, fun ⟨hd, h⟩ ↦ ?_⟩
  · rw [h, LinearEquiv.map_zero, zero_toContMDiffSection]
    exact LinearMap.map_zero _
  · rw [h, map_zero, map_zero, LinearMap.zero_apply]
  · -- By duality `d_A a` is `d_Θ b` for some `b`, and it is killed by `d_Θ^*`.
    obtain ⟨b, hb⟩ := (adCohomologyTwo.mk_eq_zero_iff hβ hΘ _).1
      (adCohomologyTwo.poincarePairing_injective hκ o hβ hκs hκ' hΘ hF
        ((LinearMap.ext h).trans (map_zero _).symm))
    have h0 := Submodule.disjoint_def.1 (isMetricCompatible_covariantDerivative
      hΘ).disjoint_range_smoothExteriorCovDeriv_ker_smoothExteriorCodifferential _
        ⟨adTensorialOneFormsEquivSection b, by
          rw [smoothExteriorCovDeriv_adTensorialOneFormsEquivSection hβ hΘ, hb]⟩ hd
    exact (LinearEquiv.map_eq_zero_iff _).1
      (toContMDiffSection_injective (h0.trans zero_toContMDiffSection.symm))

end Linearization

section Comparison

variable {ν : Type*} [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The descended forms on the zero-level quotient and on the gauge quotient agree.** Let `Θ` be a
connection form with central curvature on a principal bundle with compact structure group over a
closed oriented surface. There is a neighbourhood `U` of `0` in `H^s`, `dim M < 2 s`, with the
following properties for every smooth `η` in `U` which lies in Kuranishi's thickening and at which
the moment map of the stabilizer of `Θ` vanishes. Let `W` be the linearized slice at `η`, the space
of solutions of the linearized equations of the zero level
(`TauCeti.AssociatedBundle.mem_linearizedSlice_iff_deriv_stabilizerMoment`), and `a ↦ [a]` the map
from `W` to `H¹_{Θ + η}`.

* For `a`, `b` in `W`, the descended form of `[a]` and `[b]` is `Ω(a, b)`.
* The map `W → H¹_{Θ + η}` is surjective.
* For `a` in `W`, the following are equivalent: `[a] = 0`; `a = d_{Θ + η} ρ` for a section `ρ` with
  `d_Θ ρ = 0`, that is, `a` is tangent to the orbit of the stabilizer of `Θ` through `η`; and
  `Ω(a, b) = 0` for all `b` in `W`.
* A class in `H¹_{Θ + η}` is fixed by the stabilizer of `Θ + η` in the gauge group if and only if it
  is the class of an element of `W` fixed by this stabilizer.

So `Ω` induces a symplectic form on `W` modulo the orbit directions, and this space is isomorphic to
`H¹_{Θ + η}` with its symplectic form, compatibly with the directions fixed by the stabilizer. -/
theorem exists_mem_nhds_atiyahBottForm_linearizedSliceToCohomology_eq_and_surjective
    [CompactSpace G] (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (B : SquareChartPartition ν I₀ ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x) →L[ℝ] DensityBundle I₀ M x))
    {s : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U ∈ 𝓝 (0 : B.sobolevSpace s), ∀ η : adTensorialForms G P I₀ IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ U →
      adTensorialOneFormsEquivSection η ∈
        (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening
          (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀))
            (leviCivitaConnection I₀ M) →
      stabilizerMoment hβ hΘ hκ o hκs η = 0 →
      let hA := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
      let W := linearizedSlice hβ hΘ (leviCivitaConnection I₀ M) η
      let q : W →ₗ[ℝ] adCohomologyOne hβ hA :=
        linearizedSliceToCohomology hβ hΘ (leviCivitaConnection I₀ M) η
      (∀ a b, adCohomologyOne.atiyahBottForm hκ o hβ hκs hA (q a) (q b) =
        atiyahBottForm hκ o a.val b.val) ∧
      Surjective q ∧
      (∀ a, [q a = 0,
        ∃ ρ, adCovariantDeriv hβ hΘ ρ = 0 ∧ adCovariantDeriv hβ hA ρ = a,
        ∀ b : W, atiyahBottForm hκ o a.val b.val = 0].TFAE) ∧
      ∀ c, c ∈ (adCohomologyOne.stabilizerRep hβ hA).invariants ↔
        ∃ a : W, (∀ u ∈ gaugeStabilizer (Θ + η.val), gaugePullback u a.val = a) ∧ q a = c := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨δ, hδ, h⟩ := exists_forall_linearizedSliceToCohomology_eq_zero_iff_and_surjective
    (P := P) hβ hΘ
  refine ⟨_, B.eventually_forall_ofContMDiffSection_eq_norm_apply_le hs hδ,
    fun η hηU hη hm ↦ ?_⟩
  intro hA W q
  obtain ⟨hcη, hFη⟩ := (smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff_stabilizerMoment
    (P := P) hβ hΘ hκ o hκs hκ' hF η).2 ⟨hη, hm⟩
  have hF' : ∀ p v z, β ((gaugeCurvature β (Θ + η.val)).val p v) z = 0 := by rwa [hFη]
  obtain ⟨hker, hsurj, hfix⟩ := h η (hηU _ rfl) hcη hF'
  have hform (a b : W) : adCohomologyOne.atiyahBottForm hκ o hβ hκs hA (q a) (q b) =
      atiyahBottForm hκ o a.val b.val :=
    atiyahBottForm_linearizedSliceToCohomology hβ hΘ hκ o hκs _ η a b
  refine ⟨hform, hsurj, fun a ↦ ?_, hfix⟩
  tfae_have 1 ↔ 2 := hker a
  tfae_have 1 → 3 := fun ha b ↦ by rw [← hform, ha, map_zero, LinearMap.zero_apply]
  tfae_have 3 → 1 := fun ha ↦
    (adCohomologyOne.atiyahBottForm_nondegenerate hκ o hβ hκs hκ' hA hF').1 _ fun c ↦ by
      obtain ⟨b, rfl⟩ := hsurj c
      exact (hform a b).trans (ha b)
  tfae_finish

end Comparison

end TauCeti.AssociatedBundle
