/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.StabilizerType
public import TauCeti.Geometry.Symplectic.AtiyahBott.Kuranishi.Stratum
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SliceQuotient.FlatModuli
import TauCeti.Geometry.Symplectic.Manifold.SubspaceChart.Restrict
import TauCeti.Topology.Algebra.GroupAction.Quotient.FixedPoints

/-!
# Symplectic charts of the orbit-type strata of the moduli space of flat connections

Let `P` be a principal `G`-bundle with compact `G` over a closed connected oriented surface `Σ`, `κ`
a symmetric nondegenerate `Ad`-invariant bilinear form on the Lie algebra, and `Θ` a flat connection
form on `P`. The orbit type of `Θ` under the gauge group is the conjugacy class in `G` of its
stabilizer `Z_Θ`, embedded by evaluation at a point of `P`
(`TauCeti.PrincipalBundle.flatModuliStabilizerType`). The flat connections of this type form the
stratum of the moduli space through the class of `Θ`.

In the local model of the moduli space at `Θ`, the quotient of a slice by `Z_Θ`, the stratum
consists of the fixed points of `Z_Θ`: the stabilizer of a connection `Θ + η` in the slice is a
subgroup of `Z_Θ`, and a proper closed subgroup of a compact Lie group is not conjugate to the whole
group. At the fixed points the moment map of `Z_Θ` vanishes, so they are all the fixed points of
`Z_Θ` in Kuranishi's thickening, which form a symplectic submanifold of `H^s(T^*Σ ⊗ ad P)` near `0`
with tangent space `H¹_Θ(Σ; ad P)^{Z_Θ}`
(`TauCeti.AssociatedBundle.nonempty_kuranishiStratumChart`).

It follows that the stratum, with the topology of the moduli space of smooth flat connections, is
locally homeomorphic to this symplectic manifold. Since every point of a stratum is the class of a
flat connection of its type, this gives charts at all points of each stratum.

## Main results

* `flatModuliStabilizerType_mk_eq_mk_iff_mem_sobolevStabilizerInvariants`, in the namespace
  `TauCeti.AssociatedBundle`: a flat connection `Θ + η` with `Z_{Θ + η} ⊆ Z_Θ` has the type of `Θ`
  if and only if `Z_Θ` fixes `η`.
* `TauCeti.AssociatedBundle.exists_isOpenEmbedding_flatModuli_stratum`: the symplectic charts of
  the strata.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. 134 (1991),
  375–422, §2.
-/

public section

noncomputable section

open Bundle Function Module Set TauCeti Topology
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

/-- The topological part of the main theorem. Let `Z = U ∩ S` be a slice for the subgroup `K` in `X`
and `φ` an open embedding of `Z / K` into `M`, such that the points of `Z` over a subset `T` of `M`
are the fixed points `F`, and let `f` be an embedding with range `V ∩ (W ∩ F)`, where `V` is an open
subset of `U` and `W` has the same fixed points as `S`. Then `f` induces an open embedding into `T`.
The relation `R` records the points of `M` which the points of `Z` represent. -/
private theorem exists_isOpenEmbedding_of_range_eq_inter {H X M Y : Type*} [Group H] [MulAction H X]
    [TopologicalSpace X] [ContinuousConstSMul H X] [TopologicalSpace M] [TopologicalSpace Y]
    {K : Subgroup H} {Z : SubMulAction K X} {φ : MulAction.orbitRel.Quotient K Z → M}
    (hφ : IsOpenEmbedding φ)
    {U V S W F : Set X} {T : M → Prop} {R : X → M → Prop} (hZ : (Z : Set X) = U ∩ S)
    (hF : ∀ a, a ∈ F ↔ a ∈ MulAction.fixedPoints K X) (hW : ∀ a, a ∈ F → (a ∈ W ↔ a ∈ S))
    (hK : ∀ g : H, ∀ y ∈ Z, g • y ∈ Z → g ∈ K) (hR : ∀ z : Z, MulAction.stabilizer H (z : X) ≤ K →
      R z (φ (Quotient.mk'' z)) ∧ (T (φ (Quotient.mk'' z)) ↔ (z : X) ∈ F)) {f : Y → X}
    (hf : IsEmbedding f) (hVU : V ⊆ U) (hV : IsOpen V) (hfV : range f = V ∩ (W ∩ F)) :
    ∃ ψ : Y → {c // T c}, IsOpenEmbedding ψ ∧ ∀ y, R (f y) (ψ y) := by
  have : ContinuousConstSMul K X := ⟨fun k ↦ continuous_const_smul (k : H)⟩
  have hR z := hR z fun g hg ↦
    hK g z z.property ((MulAction.mem_stabilizer_iff.1 hg).symm ▸ z.property)
  obtain rfl : F = MulAction.fixedPoints K X := Set.ext hF
  have hr : range f = V ∩ (Z ∩ MulAction.fixedPoints K X) := by
    rw [hfV, hZ]
    exact Set.ext fun a ↦ and_congr_right fun ha ↦ and_congr_left fun h ↦
      (hW a h).trans (and_iff_right (hVU ha)).symm
  obtain ⟨ψ, hψ, h⟩ :=
    SubMulAction.exists_isOpenEmbedding_of_range_eq (T := {c | T c}) hφ (fun z ↦ (hR z).2) hf hV hr
  refine ⟨ψ, hψ, fun y ↦ ?_⟩
  have hy : f y ∈ Z := (hr.le ⟨y, rfl⟩).2.1
  rw [h y ⟨f y, hy⟩ rfl]
  exact (hR ⟨f y, hy⟩).1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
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
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  {ι μ : Type*} [Fintype ι] [Fintype μ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition μ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- Let `Θ` and `Θ + η` be flat, and let the stabilizer of `Θ + η` be contained in that of `Θ`, as
for the points of a slice at `Θ`. Then `Θ + η` has the stabilizer type of `Θ` if and only if the
stabilizer of `Θ` fixes `η`. -/
theorem flatModuliStabilizerType_mk_eq_mk_iff_mem_sobolevStabilizerInvariants [CompactSpace G]
    [PreconnectedSpace M] (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (y₀ : ManifoldTotalSpace G P) {α₀ α : flatConnectionForms G P I₀ IG hβ}
    {η : adTensorialForms G P I₀ IG 1} (hα₀ : α₀.val = Θ) (hα : α.val = Θ + η.val)
    (h : MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs)
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ≤
      MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) (0 : B.sobolevSpace s)) :
    flatModuliStabilizerType hβ y₀ (Quotient.mk'' α) =
        flatModuliStabilizerType hβ y₀ (Quotient.mk'' α₀) ↔
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
        sobolevStabilizerInvariants hΘ B s := by
  have h0 : B.ofContMDiffSection s (adTensorialOneFormsEquivSection
      (0 : adTensorialForms G P I₀ IG 1)) = 0 := by
    rw [LinearEquiv.map_zero, LinearMap.map_zero]
  have hle : gaugeStabilizer α.val ≤ gaugeStabilizer α₀.val := by
    rw [← h0, stabilizer_ofContMDiffSection_le_stabilizer_iff, ZeroMemClass.coe_zero,
      add_zero] at h
    rwa [hα, hα₀]
  rw [flatModuliStabilizerType_mk_eq_mk_iff_of_gaugeStabilizer_le hβ hle,
    ofContMDiffSection_mem_sobolevStabilizerInvariants_iff_le, ← hα, ← hα₀]
  exact ⟨fun h ↦ h.ge, hle.antisymm⟩

variable {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

variable [IsIsometricSMul G (AdjointModule IG G)]

include hβ o hκ hκs in
/-- A point of `H^s` fixed by the stabilizer of the flat connection `Θ` is in Kuranishi's thickening
if and only if it is a smooth one-form `η` in the Coulomb gauge with `Θ + η` flat. -/
private theorem mem_sobolevKuranishiThickening_iff_of_mem_sobolevStabilizerInvariants
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hF : gaugeCurvature β Θ = 0) {a : B.sobolevSpace s}
    (ha : a ∈ sobolevStabilizerInvariants hΘ B s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    a ∈ sobolevKuranishiThickening hΘ B s ↔ a ∈ (fun η : adTensorialForms G P I₀ IG 1 ↦
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
        {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
            (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
          gaugeCurvature β (Θ + η.val) = 0} := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have h (η : adTensorialForms G P I₀ IG 1) :=
    smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff_stabilizerMoment
      (P := P) hβ hΘ hκ o hκs hκ' (fun p v z ↦ by simp [hF]) η
  rw [hF] at h
  constructor
  · intro ha'
    obtain ⟨τ, hτ, rfl⟩ := (mem_sobolevKuranishiThickening hΘ B).1 ha'
    obtain ⟨η, rfl⟩ := adTensorialOneFormsEquivSection.surjective τ
    -- The moment map of the stabilizer vanishes at its fixed points.
    exact ⟨η, (h η).2 ⟨hτ, stabilizerMoment_eq_zero_of_gaugeStabilizer_le hβ hΘ hκ o hκs
      ((ofContMDiffSection_mem_sobolevStabilizerInvariants_iff_le hΘ B).1 ha)⟩, rfl⟩
  · rintro ⟨η, hη, rfl⟩
    exact (ofContMDiffSection_mem_sobolevKuranishiThickening_iff hΘ B).2 ((h η).1 hη).1

omit [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  [IsIsometricSMul G (AdjointModule IG G)] in
include hΘ in
/-- A solution `η` of the flatness equation gives the flat connection form `Θ + η`. -/
private theorem exists_flatConnectionForms_val_eq_add {η : adTensorialForms G P I₀ IG 1}
    (h : gaugeCurvature β (Θ + η.val) = 0) :
    ∃ α : flatConnectionForms G P I₀ IG hβ, α.val = Θ + η.val :=
  ⟨⟨Θ + η.val, (mem_flatConnectionForms_iff hβ).2
    ⟨hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property), h⟩⟩, rfl⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsIsometricSMul G (AdjointModule IG G)] in
/-- Let `c` be the class of a flat connection `Θ + η` whose stabilizer is contained in that of `Θ`.
Then `c` is in the stratum of `Θ` if and only if the stabilizer of `Θ` fixes `η`. -/
private theorem exists_flatConnectionForms_and_stabilizerType_eq_iff [CompactSpace G]
    [PreconnectedSpace M] (hF : gaugeCurvature β Θ = 0)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (y₀ : ManifoldTotalSpace G P)
    {a : B.sobolevSpace s} (ha : ∃ η : adTensorialForms G P I₀ IG 1,
      gaugeCurvature β (Θ + η.val) = 0 ∧
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a)
    (hst : MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) a ≤
      MulAction.stabilizer (sobolevGaugeTransformationGroup hΘ A B hs) (0 : B.sobolevSpace s))
    {c : flatModuli G P I₀ IG hβ} (hc : ∀ (α : flatConnectionForms G P I₀ IG hβ)
      (η : adTensorialForms G P I₀ IG 1), α.val = Θ + η.val →
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a → c = Quotient.mk'' α) :
    (∃ (α : flatConnectionForms G P I₀ IG hβ) (η : adTensorialForms G P I₀ IG 1),
      α.val = Θ + η.val ∧ B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a ∧
        c = Quotient.mk'' α) ∧
      (flatModuliStabilizerType hβ y₀ c = flatModuliStabilizerType hβ y₀
          (Quotient.mk'' ⟨Θ, (mem_flatConnectionForms_iff hβ).2 ⟨hΘ, hF⟩⟩) ↔
        a ∈ sobolevStabilizerInvariants hΘ B s) := by
  obtain ⟨η, hη, rfl⟩ := ha
  obtain ⟨α, hα⟩ := exists_flatConnectionForms_val_eq_add hβ hΘ hη
  obtain rfl := hc α η hα rfl
  exact ⟨⟨α, η, hα, rfl, rfl⟩,
    flatModuliStabilizerType_mk_eq_mk_iff_mem_sobolevStabilizerInvariants hβ hΘ A B hs y₀ rfl hα
      hst⟩

open TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology in
include A hκ hκs o in
/-- An embedded space whose range is the set of fixed points of the stabilizer of `Θ` in a small
open part of Kuranishi's thickening is open in the stratum of `Θ`. -/
private theorem exists_forall_isOpenEmbedding_flatModuli_stratum [CompactSpace G]
    [PathConnectedSpace M] (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hF : gaugeCurvature β Θ = 0)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (y₀ : ManifoldTotalSpace G P) :
    ∃ U : Set (B.sobolevSpace s), IsOpen U ∧ 0 ∈ U ∧
      ∀ (Y : Type _) [TopologicalSpace Y] (f : Y → B.sobolevSpace s), IsEmbedding f →
        ∀ V ⊆ U, IsOpen V →
          range f = V ∩ (sobolevKuranishiThickening hΘ B s ∩ sobolevStabilizerInvariants hΘ B s) →
          ∃ ψ : Y → {c : flatModuli G P I₀ IG hβ // flatModuliStabilizerType hβ y₀ c =
              flatModuliStabilizerType hβ y₀
                (Quotient.mk'' ⟨Θ, (mem_flatConnectionForms_iff hβ).2 ⟨hΘ, hF⟩⟩)},
            IsOpenEmbedding ψ ∧ ∀ y, ∃ (α : flatConnectionForms G P I₀ IG hβ)
              (η : adTensorialForms G P I₀ IG 1), α.val = Θ + η.val ∧
                B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = f y ∧
                  (ψ y).val = Quotient.mk'' α := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨U, hU, h0U, Z, hZ, hstab, φ, hφ, hφZ⟩ :=
    exists_isOpenEmbedding_flatModuli_smoothFormalAdjoint_eq_zero hβ hΘ A B hs hF
  refine ⟨U, hU, h0U, fun Y _ f hf V hVU hV hfV ↦ ?_⟩
  refine exists_isOpenEmbedding_of_range_eq_inter (R := fun a c ↦ ∃ (α : flatConnectionForms G P I₀
      IG hβ) (η : adTensorialForms G P I₀ IG 1), α.val = Θ + η.val ∧
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a ∧ c = Quotient.mk'' α) hφ hZ
    (fun _ ↦ mem_sobolevStabilizerInvariants_iff_mem_fixedPoints hΘ A B hs)
    (fun _ ↦ mem_sobolevKuranishiThickening_iff_of_mem_sobolevStabilizerInvariants hβ hΘ B hκ o hκs
      hκ' hF) hstab (fun z hz ↦ ?_) hf hVU hV hfV
  exact exists_flatConnectionForms_and_stabilizerType_eq_iff hβ hΘ A B hF hs y₀
    ((hZ.le z.property).2.imp fun η h ↦ ⟨h.1.2, h.2⟩) hz (hφZ z)

include hκs in
open TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology in
/-- **The strata of the moduli space of flat connections have symplectic charts.** Let `Θ` be a flat
connection form on a principal bundle with compact structure group over a closed connected oriented
surface, `κ` a symmetric nondegenerate `Ad`-invariant bilinear form on the Lie algebra, and let the
inner product of the Lie algebra be `Ad`-invariant. Then there is a chart `D` of the fixed points of
the stabilizer of `Θ` in Kuranishi's thickening, by an open neighbourhood of `0` in the invariant
harmonic one-forms and with the restriction of the Atiyah–Bott form as symplectic form, such that
`y ↦ [Θ + D y]` is an open embedding into the stratum of `Θ`: the classes of flat connections with
the stabilizer type of `Θ`, with the topology of the moduli space. Since `D 0 = 0`, the image is an
open neighbourhood of the class of `Θ` in the stratum. -/
theorem exists_isOpenEmbedding_flatModuli_stratum [CompactSpace G] [PathConnectedSpace M]
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hF : gaugeCurvature β Θ = 0)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (y₀ : ManifoldTotalSpace G P) :
    ∃ (D : KuranishiStratumChart hΘ B hκ o hs)
      (ψ : D.source → {c : flatModuli G P I₀ IG hβ // flatModuliStabilizerType hβ y₀ c =
        flatModuliStabilizerType hβ y₀
          (Quotient.mk'' ⟨Θ, (mem_flatConnectionForms_iff hβ).2 ⟨hΘ, hF⟩⟩)}),
      IsOpenEmbedding ψ ∧ ∀ y, ∃ (α : flatConnectionForms G P I₀ IG hβ)
        (η : adTensorialForms G P I₀ IG 1), α.val = Θ + η.val ∧
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = D y ∧
            (ψ y).val = Quotient.mk'' α := by
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := I₀) (F := AdjointModule IG G →L[ℝ] ℝ)
    (V := fun x : M ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle I₀ M x)
  obtain ⟨U, hU, h0U, h⟩ :=
    exists_forall_isOpenEmbedding_flatModuli_stratum hβ hΘ A B hκ o hκs hκ' hF hs y₀
  obtain ⟨D₀⟩ := nonempty_kuranishiStratumChart hΘ B hβ hκ o hκs hs hκ' fun p v z ↦ by simp [hF]
  obtain ⟨V, hVU, hV, -, D, hD⟩ := D₀.exists_range_eq_inter_of_mem_nhds (hU.mem_nhds h0U)
  exact ⟨D, h _ D D.isEmbedding_toFun V hVU hV hD⟩

end TauCeti.AssociatedBundle
