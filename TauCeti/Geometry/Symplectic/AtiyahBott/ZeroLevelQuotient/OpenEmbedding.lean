/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CurvatureLevel
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SliceQuotient.CurvatureModuli
public import TauCeti.Geometry.Symplectic.AtiyahBott.Kuranishi

/-!
# The zero-level stabilizer quotient is open in the gauge quotient

Let `P` be a principal `G`-bundle over a closed oriented surface `Σ` with a Riemannian metric, `G`
compact, `κ` a symmetric nondegenerate `Ad`-invariant bilinear form on the Lie algebra, and `Θ` a
connection form on `P` with central curvature, for instance a flat one. Near `Θ`, Kuranishi's
thickening is a finite-dimensional manifold with an action of the stabilizer `Z_Θ` of `Θ` in the
gauge group and with a moment map, `TauCeti.PrincipalBundle.stabilizerMoment`. Let `Z` be the part
of the zero level of the moment map in a suitable neighbourhood of `0` in `H^s`, `s > 1`.

The file `ZeroLevelQuotient` compares the points of `Z / Z_Θ` with gauge equivalence classes. This
file compares the topologies: `η ↦ [Θ + η]` induces an open embedding of `Z / Z_Θ` into the quotient
of the connections of class `H^s` with the curvature of `Θ` by Sobolev gauge transformations, and
also into the moduli space of smooth connections with the curvature of `Θ` modulo smooth gauge
transformations, with the `C^∞` topology. So near the class of `Θ`, also if `Θ` is reducible, the
moduli space is homeomorphic to the finite-dimensional singular symplectic quotient `Z / Z_Θ`. For
flat `Θ` this is the moduli space of flat connections.

The curvature form of `Θ` has to be fixed by all gauge transformations, so that the curvature
equation is gauge invariant. For connected `G` this means that its values are central in the Lie
algebra
(`TauCeti.PrincipalBundle.forall_gaugePullback_eq_self_iff_forall_apply_mem_center`). For every
compact `G`, connected or not, it holds if the curvature is the harmonic representative of the
central curvature class of `P`
(`TauCeti.PrincipalBundle.gaugePullback_eq_self_of_baseFormSMul_mem_adCenterCurvatureLevel`).

## Main results

* `exists_isSliceIn_sobolevCurvatureLevel_stabilizerMoment_eq_zero`, in the namespace
  `TauCeti.AssociatedBundle`: the comparison for connections of class `H^s` with gauge-invariant
  curvature.
* `exists_isOpenEmbedding_curvatureModuli_stabilizerMoment_eq_zero`, in the namespace
  `TauCeti.AssociatedBundle`: the comparison with the moduli space of smooth connections with the
  same gauge-invariant curvature.
* `exists_isOpenEmbedding_flatModuli_stabilizerMoment_eq_zero`, in the namespace
  `TauCeti.AssociatedBundle`: the comparison with the moduli space of flat connections.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Module Set TauCeti Topology
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {ι μ ν : Type*} [Fintype ι] [Fintype μ] [Fintype ν]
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

/-- **The zero-level stabilizer quotient is open in the gauge quotient.** Let `Θ` be a connection
form whose curvature is fixed by all gauge transformations, on a principal bundle with compact
structure group over a closed oriented surface. There is an open neighbourhood `U` of `0` in `H^s`,
`dim M < 2 s`, such that the smooth `η` in `U` which lie in Kuranishi's thickening and at which the
moment map of the stabilizer of `Θ` vanishes form a slice, for the stabilizer of `Θ`, in the space
of connections of class `H^s` with the curvature of `Θ`. In particular `η ↦ [Θ + η]` induces an open
embedding of the quotient of this set by the stabilizer of `Θ` into the space of connections of
class `H^s` with the curvature of `Θ` modulo Sobolev gauge transformations. -/
theorem exists_isSliceIn_sobolevCurvatureLevel_stabilizerMoment_eq_zero [CompactSpace G]
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (A : SquareChartPartition ι I₀ (AdjointModule IG G →L[ℝ] ℝ)
      (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle I₀ M x))
    (B : SquareChartPartition μ I₀ ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x) →L[ℝ] DensityBundle I₀ M x))
    (C : SquareChartPartition ν I₀
      ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle I₀ M x))
    {s t : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    (hF : ∀ u : gaugeGroup G P I₀ IG, gaugePullback u (adCurvature hβ hΘ) = adCurvature hβ hΘ) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U : Set (B.sobolevSpace s), IsOpen U ∧ 0 ∈ U ∧
      ∃ Z : SubMulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
          (0 : B.sobolevSpace s)) (B.sobolevSpace s),
        (Z : Set (B.sobolevSpace s)) = U ∩ (fun η : adTensorialForms G P I₀ IG 1 ↦
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
            {η | adTensorialOneFormsEquivSection η ∈
                (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening
                  (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀))
                    (leviCivitaConnection I₀ M) ∧
              stabilizerMoment hβ hΘ hκ o hκs η = 0} ∧
        Z.IsSliceIn (sobolevCurvatureLevel hβ hΘ A B C hs ht hF) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  simp_rw [← smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff_stabilizerMoment
    (P := P) hβ hΘ hκ o hκs hκ' fun p v z ↦ by
      rw [← coe_adCurvature hβ hΘ]
      exact (Lie.mem_center_iff_of_eq_lie hβ).1
        (apply_mem_center_of_forall_gaugePullback_eq_self hF p v) z]
  exact exists_isSliceIn_smoothFormalAdjoint_eq_zero_and_gaugeCurvature_eq hβ hΘ A B C hs ht fun a ↦
    mem_sobolevCurvatureLevel_iff hβ hΘ A B C hs ht hF

open TauCeti.ManifoldWeakWhitney in
/-- **The moduli space of connections with fixed central curvature on a surface is locally a
finite-dimensional singular symplectic quotient.** Let `ζ` be a two-form fixed by all gauge
transformations and `Θ` a connection form with curvature `ζ` on a principal bundle with compact
structure group over a closed oriented surface. There is an open neighbourhood `U` of `0` in `H^s`,
`dim M < 2 s`, such that the set `Z` of the smooth `η` in `U` which lie in Kuranishi's thickening
and at which the moment map of the stabilizer of `Θ` vanishes is invariant under this stabilizer,
only elements of this stabilizer carry points of `Z` into `Z`, and `η ↦ [Θ + η]` induces an open
embedding of its quotient, with the topology of `H^s`, into the moduli space of smooth connections
with curvature `ζ`, with the `C^∞` topology. Since `0 ∈ Z`, the image is an open neighbourhood of
the class of `Θ`. -/
theorem exists_isOpenEmbedding_curvatureModuli_stabilizerMoment_eq_zero [CompactSpace G]
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    {ζ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 2}
    (hζ : ∀ u : gaugeGroup G P I₀ IG, u • ζ = ζ) (hF : gaugeCurvature β Θ = ζ)
    (A : SquareChartPartition ι I₀ (AdjointModule IG G →L[ℝ] ℝ)
      (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle I₀ M x))
    (B : SquareChartPartition μ I₀ ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x) →L[ℝ] DensityBundle I₀ M x))
    {s : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U : Set (B.sobolevSpace s), IsOpen U ∧ 0 ∈ U ∧
      ∃ Z : SubMulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
          (0 : B.sobolevSpace s)) (B.sobolevSpace s),
        (Z : Set (B.sobolevSpace s)) = U ∩ (fun η : adTensorialForms G P I₀ IG 1 ↦
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
            {η | adTensorialOneFormsEquivSection η ∈
                (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening
                  (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀))
                    (leviCivitaConnection I₀ M) ∧
              stabilizerMoment hβ hΘ hκ o hκs η = 0} ∧
        (∀ g : sobolevGaugeTransformationGroup hΘ A B hs, ∀ y ∈ Z, g • y ∈ Z →
          g ∈ MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
            (0 : B.sobolevSpace s)) ∧
        ∃ φ : MulAction.orbitRel.Quotient (MulAction.stabilizer
            (sobolevGaugeTransformationGroup hΘ A B hs) (0 : B.sobolevSpace s)) Z →
              curvatureModuli G P I₀ IG β hζ,
          IsOpenEmbedding φ ∧ ∀ (a : Z) (α : curvatureLevel G P I₀ IG β hζ)
            (η : adTensorialForms G P I₀ IG 1), α.val = Θ + η.val →
            B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a →
            φ (Quotient.mk'' a) = Quotient.mk'' α := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have hc (p v z) : β ((gaugeCurvature β Θ).val p v) z = 0 := by
    rw [← coe_adCurvature hβ hΘ]
    exact (Lie.mem_center_iff_of_eq_lie hβ).1 (apply_mem_center_of_forall_gaugePullback_eq_self
      (forall_smul_eq_self_iff_forall_gaugePullback_eq_self.1 (by rwa [coe_adCurvature, hF])) p v) z
  have h (η : adTensorialForms G P I₀ IG 1) :=
    smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff_stabilizerMoment
      (P := P) hβ hΘ hκ o hκs hκ' hc η
  rw [hF] at h
  simp_rw [← h]
  exact exists_isOpenEmbedding_curvatureModuli_smoothFormalAdjoint_eq_zero hβ hΘ A B hs hζ hF

open TauCeti.ManifoldWeakWhitney in
/-- **The moduli space of flat connections on a surface is locally a finite-dimensional singular
symplectic quotient.** Let `Θ` be a flat connection form on a principal bundle with compact
structure group over a closed oriented surface. There is an open neighbourhood `U` of `0`
in `H^s`, `dim M < 2 s`, such that the set `Z` of the smooth `η` in `U` which lie in Kuranishi's
thickening and at which the moment map of the stabilizer of `Θ` vanishes is invariant under this
stabilizer, only elements of this stabilizer carry points of `Z` into `Z`, and `η ↦ [Θ + η]` induces
an open embedding of its quotient, with the topology of `H^s`, into the moduli space of smooth flat
connections with the `C^∞` topology. Since `0 ∈ Z`, the image is an open neighbourhood of the class
of `Θ`. -/
theorem exists_isOpenEmbedding_flatModuli_stabilizerMoment_eq_zero [CompactSpace G]
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hF : gaugeCurvature β Θ = 0)
    (A : SquareChartPartition ι I₀ (AdjointModule IG G →L[ℝ] ℝ)
      (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle I₀ M x))
    (B : SquareChartPartition μ I₀ ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x) →L[ℝ] DensityBundle I₀ M x))
    {s : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U : Set (B.sobolevSpace s), IsOpen U ∧ 0 ∈ U ∧
      ∃ Z : SubMulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
          (0 : B.sobolevSpace s)) (B.sobolevSpace s),
        (Z : Set (B.sobolevSpace s)) = U ∩ (fun η : adTensorialForms G P I₀ IG 1 ↦
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
            {η | adTensorialOneFormsEquivSection η ∈
                (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening
                  (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀))
                    (leviCivitaConnection I₀ M) ∧
              stabilizerMoment hβ hΘ hκ o hκs η = 0} ∧
        (∀ g : sobolevGaugeTransformationGroup hΘ A B hs, ∀ y ∈ Z, g • y ∈ Z →
          g ∈ MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
            (0 : B.sobolevSpace s)) ∧
        ∃ φ : MulAction.orbitRel.Quotient (MulAction.stabilizer
            (sobolevGaugeTransformationGroup hΘ A B hs) (0 : B.sobolevSpace s)) Z →
              flatModuli G P I₀ IG hβ,
          IsOpenEmbedding φ ∧ ∀ (a : Z) (α : flatConnectionForms G P I₀ IG hβ)
            (η : adTensorialForms G P I₀ IG 1), α.val = Θ + η.val →
            B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a →
            φ (Quotient.mk'' a) = Quotient.mk'' α := by
  have h := curvatureLevel_eq_flatConnectionForms (P := P) (IB := I₀) (IG := IG) hβ
    (fun _ ↦ smul_zero _) rfl
  unfold flatModuli
  rw [← h]
  exact exists_isOpenEmbedding_curvatureModuli_stabilizerMoment_eq_zero hβ hΘ hκ o hκs hκ' _ hF A B
    hs

end TauCeti.AssociatedBundle
