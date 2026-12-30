/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.FlatModuli.Homeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SliceQuotient.OpenEmbedding

/-!
# The Coulomb slice as a local model of the moduli space of flat connections

Let `P → M` be a principal bundle with compact structure group over a compact connected Riemannian
manifold, with an `Ad`-invariant inner product on the Lie algebra, and let `Θ` be a smooth flat
connection form on `P`. The smooth one-forms `η` with `d_Θ^* η = 0` for which `Θ + η` is flat and
`η` is small in `H^s`, `dim M < 2 s`, form a set `Z` with an action of the stabilizer of `Θ`. This
file shows that its quotient, with the topology of `H^s`, is homeomorphic to an open neighbourhood
of the class of `Θ` in the moduli space of smooth flat connections modulo smooth gauge
transformations, with the `C^∞` topology. The connection `Θ` can be reducible, and the moduli space
need not be a manifold near its class.

## Main results

* `exists_isOpenEmbedding_flatModuli_smoothFormalAdjoint_eq_zero`, in the namespace
  `TauCeti.AssociatedBundle`: the local model.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 and §4.2.2 (slices for the action of the gauge group and local models of moduli
  spaces).
-/

public section

noncomputable section

open Bundle Module Set TauCeti Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

/-- The open embedding of the orbit space of a slice, composed with a homeomorphism. Stated for
abstract actions, since unification is slow for Sobolev spaces. -/
private theorem exists_isOpenEmbedding_of_isSliceIn {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {H : Subgroup G} {S : SubMulAction H X}
    {T : SubMulAction G X} (h : S.IsSliceIn T) (e : MulAction.orbitRel.Quotient G T ≃ₜ Y) :
    ∃ φ : MulAction.orbitRel.Quotient H S → Y, IsOpenEmbedding φ ∧
      ∀ (a : S) (b : T), (b : X) = a → φ (Quotient.mk'' a) = e (Quotient.mk'' b) := by
  refine ⟨e ∘ (S.inclusionOfSubset h.subset).orbitRelQuotientMap,
    e.isOpenEmbedding.comp h.isOpenEmbedding_orbitRelQuotientMap, fun a b hab ↦ congrArg e ?_⟩
  refine ((S.inclusionOfSubset h.subset).orbitRelQuotientMap_mk a).trans (congrArg _ ?_)
  exact Subtype.ext ((S.coe_inclusionOfSubset_apply h.subset a).trans hab.symm)

open PrincipalBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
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
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
      →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s t : ℝ}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable [PathConnectedSpace M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- A slice in the weakly flat connections is a local model of the moduli space of smooth flat
connections. -/
private theorem exists_isOpenEmbedding_flatModuli_of_isSliceIn
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    {Z : SubMulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
      (0 : B.sobolevSpace s)) (B.sobolevSpace s)}
    (hZ : Z.IsSliceIn (weaklyFlatConnections hβ hΘ A B C hs ht)) :
    ∃ φ : MulAction.orbitRel.Quotient (MulAction.stabilizer
        (sobolevGaugeTransformationGroup hΘ A B hs) (0 : B.sobolevSpace s)) Z →
          flatModuli G P I₀ IG hβ,
      IsOpenEmbedding φ ∧ ∀ (a : Z) (α : flatConnectionForms G P I₀ IG hβ)
        (η : adTensorialForms G P I₀ IG 1), α.val = Θ + η.val →
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a →
        φ (Quotient.mk'' a) = Quotient.mk'' α := by
  obtain ⟨φ, hφ, h⟩ := exists_isOpenEmbedding_of_isSliceIn hZ
    (flatModuliHomeomorphSobolevFlatModuli hβ hΘ A B C hs ht).symm
  refine ⟨φ, hφ, fun a α η hα ha ↦
    (h a (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α) ?_).trans
      (flatModuliHomeomorphSobolevFlatModuli_symm_mk hβ hΘ A B C hs ht α)⟩
  rw [coe_weaklyFlatConnectionsOfSmooth, ← ha]
  exact congrArg (fun η ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
    (Subtype.ext (sub_eq_of_eq_add' hα))

/-- **The Coulomb slice is a local model of the moduli space of flat connections.** Let `Θ` be a
flat connection form on a principal bundle with compact structure group over a compact connected
Riemannian manifold `M`, and `dim M < 2 s`. There is an open neighbourhood `U` of `0` in `H^s` such
that the set `Z` of the smooth `η` in `U` with `d_Θ^* η = 0` and `Θ + η` flat is invariant under the
stabilizer of `Θ`, and `η ↦ [Θ + η]` induces an open embedding of its quotient, with the topology of
`H^s`, into the moduli space of smooth flat connections with the `C^∞` topology. Since `0 ∈ Z`, the
image is an open neighbourhood of the class of `Θ`. -/
theorem exists_isOpenEmbedding_flatModuli_smoothFormalAdjoint_eq_zero [CompactSpace G]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hF : gaugeCurvature β Θ = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U : Set (B.sobolevSpace s), IsOpen U ∧ 0 ∈ U ∧
      ∃ Z : SubMulAction (MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
          (0 : B.sobolevSpace s)) (B.sobolevSpace s),
        (Z : Set (B.sobolevSpace s)) = U ∩ (fun η : adTensorialForms G P I₀ IG 1 ↦
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
            {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
                (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
              gaugeCurvature β (Θ + η.val) = 0} ∧
        ∃ φ : MulAction.orbitRel.Quotient (MulAction.stabilizer
            (sobolevGaugeTransformationGroup hΘ A B hs) (0 : B.sobolevSpace s)) Z →
              flatModuli G P I₀ IG hβ,
          IsOpenEmbedding φ ∧ ∀ (a : Z) (α : flatConnectionForms G P I₀ IG hβ)
            (η : adTensorialForms G P I₀ IG 1), α.val = Θ + η.val →
            B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a →
            φ (Quotient.mk'' a) = Quotient.mk'' α := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨_, ⟨C⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (V := fun x : M ↦ (TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle I₀ M x)
  have ht : s - 1 + 1 ≤ s := (sub_add_cancel s 1).le
  have h0 : adCurvature hβ hΘ = 0 := Subtype.ext ((coe_adCurvature hβ hΘ).trans hF)
  have hT (a : B.sobolevSpace s) : a ∈ weaklyFlatConnections hβ hΘ A B C hs ht ↔
      sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection (s - 1)
        (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2
          (adCurvature hβ hΘ)).toContMDiffSection := by
    rw [mem_weaklyFlatConnections_iff, h0, LinearEquiv.map_zero, zero_toContMDiffSection,
      LinearMap.map_zero]
  obtain ⟨U, hU, h0U, Z, hZ, hslice⟩ :=
    exists_isSliceIn_smoothFormalAdjoint_eq_zero_and_gaugeCurvature_eq hβ hΘ A B C hs ht hT
  rw [hF] at hZ
  exact ⟨U, hU, h0U, Z, hZ,
    exists_isOpenEmbedding_flatModuli_of_isSliceIn hβ hΘ A B C hs ht hslice⟩

end TauCeti.AssociatedBundle
