/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RepresentationSpace.Orbifold
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.RegularLocus
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Lift
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Germ
import TauCeti.Geometry.Manifold.Topology

/-!
# Orbifold charts of the moduli space of flat connections over a surface

Let `P → B` be a smooth principal `G`-bundle over a closed surface of genus `g`, where `G` is a
compact connected Lie group with Lie algebra `𝔤`, whose centre is `𝔷`. Let `A` be a flat connection
on `P` in the regular semisimple locus (`TauCeti.PrincipalBundle.flatRegularLocus`):
`H⁰_A([𝔤, 𝔤]) = 0`, that is, the zero section is the only parallel section of the adjoint bundle
with values in the derived algebra. The stabilizer `Stab(A)` of `A` in the gauge group contains the
group `I_P` of the gauge transformations acting trivially on all connections, and the residual group
`Stab(A) / I_P` is finite
(`TauCeti.PrincipalBundle.IsConnectionForm.finite_quotient_gaugeIneffectiveKernel_iff`).

This file proves that near the class of `A` the moduli space `𝓜` of flat connections on `P` modulo
the full gauge group (`TauCeti.PrincipalBundle.flatModuli`) is the quotient of an open
neighbourhood of `0` in a linear representation `V` of `Stab(A) / I_P`
(`TauCeti.PrincipalBundle.exists_orbifoldChart_flatModuli`). For `g ≠ 0`

`dim V = (2g - 2) dim 𝔤 + 2 dim 𝔷`.

The whole residual group is kept in the chart, whether or not it acts faithfully on `V`. If it is
trivial, the chart is a chart of a topological manifold.

The charts have smooth lifts. For a point `y₀` of `P` over `b₀`, the moduli space `𝓜` is the
quotient of the framed moduli space `ℱ` at `y₀` by the gauge group modulo the based gauge group, and
the regular locus of `ℱ` is a smooth manifold
(`TauCeti.PrincipalBundle.framedFlatRegularLocusChartedSpace`). The chart is induced by a smooth
slice `σ : U → ℱ`, immersive, transverse to the orbits and equivariant for the residual group, and
all identifications in `𝓜` between points of `σ(U)` come from the residual group
(`TauCeti.PrincipalBundle.exists_slice_framedFlatRegularLocus`).

**Proof.** The holonomy at `y₀` identifies `𝓜` with an open subset of `Hom(π₁(B, b₀), G) / G`
(`TauCeti.PrincipalBundle.isOpenEmbedding_flatModuliHolonomy`), and evaluation at `y₀` identifies
`Stab(A) / I_P` with `C(ρ) / Z(G)`, where `C(ρ)` is the centralizer of the image of the holonomy `ρ`
of `A` (`TauCeti.PrincipalBundle.residualGaugeStabilizerEquivCentralizerRangeFlatHolonomy`, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge`). The charts are the
restrictions of those of the space of representations
(`TauCeti.Lie.exists_orbifoldChart_homRegularLocus`).

## Main results

* `TauCeti.PrincipalBundle.exists_slice_framedFlatRegularLocus`: slices in the framed moduli space.
* `TauCeti.PrincipalBundle.exists_orbifoldChart_flatModuli`: orbifold charts of the moduli space.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6.
* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Function LieAlgebra Manifold Module Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {b₀ : B} [FiniteDimensional ℝ EB]
  [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀)

/-! ### The residual stabilizer -/

section Residual

variable [PreconnectedSpace B] (A : flatConnectionForms G P IB IG hβ)

variable [Nontrivial EB] [PreconnectedSpace G] [T2Space B] [SigmaCompactSpace B]

/-- A representation `r` of `C(ρ) / Z(G)`, restricted along the isomorphism of the residual
stabilizer with `C(ρ) / Z(G)`, takes at the class of `u` the value of `r` at the class of
`u(y₀)`. -/
private theorem restrict_residualGaugeStabilizerEquivCentralizerRangeFlatHolonomy_mk_apply
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ContRepresentation ℝ (Subgroup.centralizer (range (flatHolonomy hβ y₀ hy₀ A)) ⧸
      (Subgroup.center G).subgroupOf (Subgroup.centralizer (range (flatHolonomy hβ y₀ hy₀ A)))) V)
    (u : gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)) (v : V) :
    r.restrict (residualGaugeStabilizerEquivCentralizerRangeFlatHolonomy hβ hy₀ A).toMonoidHom
        (QuotientGroup.mk u) v =
      r (gaugeStabilizerEquivCentralizerRangeFlatHolonomy hβ hy₀ A u) v := by
  rw [ContRepresentation.restrict_apply_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, residualGaugeStabilizerEquivCentralizerRangeFlatHolonomy_mk]

end Residual

/-! ### Orbifold charts -/

/-- If the residual class `q` carries the framed class `c` to `c'`, then conjugation by the value
`k` of `q` at `y₀` carries the holonomy of `c` to that of `c'`, and if `k` commutes with the
holonomy of `A`, then `q` is the class of an element of the stabilizer of `A`. -/
private theorem exists_conjAct_smul_eq_of_smul_eq [PathConnectedSpace B]
    (A : flatConnectionForms G P IB IG hβ) {q : gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG y₀}
    {c c' : framedFlatRegularLocus IB IG hβ y₀ hy₀} (h : q • c.val = c'.val) :
    ∃ k : G, ConjAct.toConjAct k • (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀ c).val =
        (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀ c').val ∧
      ∀ hk : k ∈ Subgroup.centralizer (range (flatHolonomy hβ y₀ hy₀ A)),
        ∃ u : gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1),
          QuotientGroup.mk (u : gaugeGroup G P IB IG) = q ∧
            gaugeStabilizerEquivCentralizerRangeFlatHolonomy hβ hy₀ A u = ⟨k, hk⟩ := by
  refine ⟨quotientBasedGaugeGroupEquivRange IB IG y₀ q, ?_, fun hk ↦
    ⟨(gaugeStabilizerEquivCentralizerRangeFlatHolonomy hβ hy₀ A).symm ⟨_, hk⟩,
      (quotientBasedGaugeGroupEquivRange IB IG y₀).injective (Subtype.ext ?_),
      MulEquiv.apply_symm_apply _ _⟩⟩
  · rw [coe_framedFlatRegularLocusHolonomy, coe_framedFlatRegularLocusHolonomy, ← h,
      framedFlatModuliHolonomy_smul]
  · rw [quotientBasedGaugeGroupEquivRange_mk,
      gaugeStabilizerEquivCentralizerRangeFlatHolonomy_symm_apply_apply]

variable [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [PathConnectedSpace B]
  [T2Space B] [CompactSpace B]

/-- Let `τ` lift `σ` through the holonomy map of the regular locus at every point where `σ` takes a
value in its range. If `v` is such a point, and `σ w` is the conjugate of `σ v` by the value at `y₀`
of a gauge transformation `u`, then `w` is such a point, and `τ w` is `u • τ v`. -/
private theorem mem_range_and_lift_eq_smul {V : Type*}
    {σ : V → Lie.homRegularLocus IG G (FundamentalGroup B b₀)}
    {τ : V → framedFlatRegularLocus IB IG hβ y₀ hy₀}
    (hτ : ∀ v, σ v ∈ range (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀) →
      framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀ (τ v) = σ v)
    (u : gaugeGroup G P IB IG) {v w : V}
    (hv : σ v ∈ range (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀))
    (h : (σ w).val = ConjAct.toConjAct ((u : ManifoldTotalSpace G P → G) y₀) • (σ v).val) :
    σ w ∈ range (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀) ∧
      (τ w).val =
        (QuotientGroup.mk u : gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG y₀) • (τ v).val := by
  let c : framedFlatRegularLocus IB IG hβ y₀ hy₀ :=
    ⟨_, (smul_mem_framedFlatRegularLocus_iff hβ hy₀ (QuotientGroup.mk u)).2 (τ v).property⟩
  have hc : framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀ c = σ w := Subtype.ext <| by
    rw [coe_framedFlatRegularLocusHolonomy, framedFlatModuliHolonomy_smul,
      quotientBasedGaugeGroupEquivRange_mk, h, ← hτ v hv, coe_framedFlatRegularLocusHolonomy]
  exact ⟨⟨c, hc⟩, congrArg Subtype.val <|
    (isOpenEmbedding_framedFlatRegularLocusHolonomy hβ hy₀).injective <|
      (hτ w ⟨c, hc⟩).trans hc.symm⟩

/-- A family of framed classes in the regular locus is an open map to the moduli space if the
conjugacy classes of the holonomies form an open map. -/
private theorem isOpenMap_framedFlatModuliQuotientEquiv_mk {X : Type*} [TopologicalSpace X]
    {τ : X → framedFlatRegularLocus IB IG hβ y₀ hy₀}
    (h : IsOpenMap fun x ↦
      (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀ (τ x)).val.conjugacyClass) :
    IsOpenMap fun x ↦ framedFlatModuliQuotientEquiv IB IG hβ y₀ (Quotient.mk'' (τ x).val) := by
  refine (isOpenEmbedding_flatModuliHolonomy hβ hy₀).isOpenMap_iff.2 ?_
  simpa only [comp_def, flatModuliHolonomy_framedFlatModuliQuotientEquiv,
    coe_framedFlatRegularLocusHolonomy] using h

variable [PreconnectedSpace G] {g : ℕ} {Φ : LinearMap.BilinForm ℝ (GroupLieAlgebra IG G)}
  (hΦ : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ IG G) Φ)
  (hΦ' : Φ.Nondegenerate) (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)

/-- The model with corners of the regular locus of the framed moduli space. -/
local notation "𝓚" => 𝓘(ℝ, Fin (Lie.homRegularLocusDim IG G g) → ℝ)

omit [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] in
/-- **Slices for the residual action on the framed moduli space of flat connections.** Let `A` be a
flat connection on a principal bundle over a closed surface with compact connected structure group,
with `H⁰_A([𝔤, 𝔤]) = 0`. There are a linear representation `r` of the finite group `Stab(A) / I_P`
on a space `V`, an open invariant neighbourhood `U` of `0` in `V`, and a smooth map `σ` from `U` to
the regular locus of the framed moduli space at `y₀`, with `σ 0` the class of `A`, such that:

* `σ` is immersive, and transverse to the orbits: read through the holonomy map, a local
  diffeomorphism to the regular locus of the representations, the image of its derivative is a
  complement of the tangent space of the orbit under conjugation by `G`;
* `σ` is equivariant for `Stab(A)`, which acts on the framed moduli space through the quotient of
  the gauge group by the based gauge group;
* an element `q` of that quotient carries `σ v` to `σ w`, for `v` and `w` in `U`, exactly when it is
  the class of some `u ∈ Stab(A)` with `r u v = w`;
* `v ↦ [σ v]` is an open map from `U` to the moduli space of flat connections.

The dimension of `V` is `d - dim 𝔤 + dim 𝔷`, where `d` is the dimension of the regular locus of the
framed moduli space. For `g ≠ 0`, `d = (2g - 1) dim 𝔤 + dim 𝔷` by
`TauCeti.Lie.homRegularLocusDim_add_finrank`, so `dim V = (2g - 2) dim 𝔤 + 2 dim 𝔷`. -/
theorem exists_slice_framedFlatRegularLocus [CompactSpace G] [Nontrivial EB]
    (A : flatConnectionForms G P IB IG hβ)
    (hA : adDerivedCohomologyZero hβ ((mem_flatConnectionForms_iff hβ).1 A.property).1 = ⊥) :
    haveI := IB.locallyPathConnectedSpace_of_chartedSpace B
    haveI := IB.semilocallySimplyConnectedSpace B
    letI := Lie.homRegularLocusChartedSpace hΦ hΦ' e
    haveI := Lie.isManifold_homRegularLocus hΦ hΦ' e
    haveI := Lie.contMDiffSMul_conjAct_homRegularLocus hΦ hΦ' e
    letI := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
    ∃ (V : Submodule ℝ (Fin (Lie.homRegularLocusDim IG G g) → ℝ))
      (r : ContRepresentation ℝ
        (gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) ⧸
          (gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer _)) V)
      (σ : V → framedFlatRegularLocus IB IG hβ y₀ hy₀) (U : Set V),
      finrank ℝ V + finrank ℝ EG = Lie.homRegularLocusDim IG G g +
        finrank ℝ (LieSubmodule.toSubmodule (center ℝ (GroupLieAlgebra IG G))) ∧
      IsOpen U ∧ 0 ∈ U ∧ (σ 0 : framedFlatModuli IB IG hβ y₀) = Quotient.mk'' A ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓚 ∞ σ U ∧
      (∀ v ∈ U, Injective (mfderiv 𝓘(ℝ, V) 𝓚 σ v) ∧
        IsCompl ((InfinitesimalAction.fundamental IG (ConjAct G) 𝓚
            (Lie.homRegularLocus IG G (FundamentalGroup B b₀))).orbitTangent
              (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀ (σ v)))
          (LinearMap.range (mfderiv 𝓘(ℝ, V) 𝓚
            (framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀ ∘ σ) v).toLinearMap)) ∧
      (∀ u : gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1),
        ∀ v ∈ U, r u v ∈ U ∧ (σ (r u v) : framedFlatModuli IB IG hβ y₀) =
          (QuotientGroup.mk (u : gaugeGroup G P IB IG) :
            gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG y₀) • (σ v).val) ∧
      (∀ q : gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG y₀, ∀ v ∈ U, ∀ w ∈ U,
        q • (σ v).val = (σ w).val ↔
          ∃ u : gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1),
            QuotientGroup.mk (u : gaugeGroup G P IB IG) = q ∧ r u v = w) ∧
      IsOpenMap (fun v : U ↦
        framedFlatModuliQuotientEquiv IB IG hβ y₀ (Quotient.mk'' (σ v).val)) := by
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  let := Lie.homRegularLocusChartedSpace hΦ hΦ' e
  have := Lie.isManifold_homRegularLocus hΦ hΦ' e
  have := Lie.contMDiffSMul_conjAct_homRegularLocus hΦ hΦ' e
  let := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  set j := framedFlatRegularLocusHolonomy IB IG hβ y₀ hy₀
  set φ := gaugeStabilizerEquivCentralizerRangeFlatHolonomy hβ hy₀ A
  have hj : IsOpenEmbedding j := isOpenEmbedding_framedFlatRegularLocusHolonomy hβ hy₀
  let a : framedFlatRegularLocus IB IG hβ y₀ hy₀ :=
    ⟨Quotient.mk'' A, (mk_mem_framedFlatRegularLocus_iff hβ hy₀ A).2 hA⟩
  have : Nonempty (framedFlatRegularLocus IB IG hβ y₀ hy₀) := ⟨a⟩
  have hρ : (j a).val = flatHolonomy hβ y₀ hy₀ A :=
    (coe_framedFlatRegularLocusHolonomy hβ hy₀ a).trans (framedFlatModuliHolonomy_mk hβ hy₀ A)
  -- Take the slice at the holonomy of `A`, and restrict it to the holonomies of connections on `P`.
  obtain ⟨V, r, σ, U, hdim, hU, h0, hσ0, hσ, htr, hinv, hopen, hiff⟩ :=
    Lie.exists_orbifoldChart_homRegularLocus hΦ hΦ' e
      ⟨flatHolonomy hβ y₀ hy₀ A, hρ ▸ (j a).property⟩
  have hjd := isLocalDiffeomorph_framedFlatRegularLocusHolonomy (IB := IB) hβ hy₀ hΦ hΦ' e
  obtain ⟨τ, hτ, hτs⟩ := hjd.exists_contMDiffOn_lift hj.injective hσ
  have ha : j a = σ 0 := (Subtype.ext hρ).trans hσ0.symm
  have hU' : IsOpen (U ∩ σ ⁻¹' range j) :=
    hσ.continuousOn.isOpen_inter_preimage hU hj.isOpen_range
  have hstab (u : gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1))
      (v) (hv : v ∈ U ∩ σ ⁻¹' range j) : r (φ u) v ∈ U ∩ σ ⁻¹' range j ∧
        (τ (r (φ u) v)).val = (QuotientGroup.mk (u : gaugeGroup G P IB IG) :
          gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG y₀) • (τ v).val := by
    obtain ⟨h₁, h₂⟩ := hinv (φ u) v hv.1
    rw [coe_gaugeStabilizerEquivCentralizerRangeFlatHolonomy_apply] at h₂
    exact (mem_range_and_lift_eq_smul hβ hy₀ hτ _ hv.2 h₂).imp_left (.intro h₁)
  have hr := restrict_residualGaugeStabilizerEquivCentralizerRangeFlatHolonomy_mk_apply hβ hy₀ A r
  refine ⟨V,
    r.restrict (residualGaugeStabilizerEquivCentralizerRangeFlatHolonomy hβ hy₀ A).toMonoidHom,
    τ, _, hdim, hU', ⟨h0, a, ha⟩, congrArg _ (hj.injective ((hτ 0 ⟨a, ha⟩).trans ha.symm)), hτs,
    fun v hv ↦ ?_,
    fun u v hv ↦ by simpa only [hr] using hstab u v hv,
    fun q v hv w hw ↦ ⟨fun h ↦ ?_, ?_⟩, ?_⟩
  · have hev : j ∘ τ =ᶠ[𝓝 v] σ := Filter.mem_of_superset (hU'.mem_nhds hv) fun w hw ↦ hτ w hw.2
    exact ⟨injective_mfderiv_of_injective_mfderiv_comp (hjd.mdifferentiable (by simp) _)
      (hτs.contMDiffAt (hU'.mem_nhds hv) |>.mdifferentiableAt (by simp))
      (hev.injective_mfderiv_iff.2 (htr v hv.1).1), hev.isCompl_range_mfderiv_iff.2 (htr v hv.1).2⟩
  · obtain ⟨k, hk, hs⟩ := exists_conjAct_smul_eq_of_smul_eq hβ hy₀ A h
    rw [hτ v hv.2, hτ w hw.2, hiff k v hv.1 w hw.1] at hk
    obtain ⟨hkC, hkv⟩ := hk
    obtain ⟨u, hu, huk⟩ := hs hkC
    exact ⟨u, hu, (hr u v).trans (huk ▸ hkv)⟩
  · rintro ⟨u, rfl, rfl⟩
    simpa only [hr] using (hstab u v hv).2.symm
  · refine isOpenMap_framedFlatModuliQuotientEquiv_mk hβ hy₀ ?_
    convert hopen.comp (hU'.isOpenMap_inclusion inter_subset_left) using 1
    exact funext fun v ↦ congrArg (fun ρ ↦ ρ.val.conjugacyClass) (hτ v v.property.2)

omit [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] in
include e in
/-- **Orbifold charts of the moduli space of flat connections over a surface.** Let `A` be a flat
connection on a principal bundle over a closed surface with compact connected structure group, with
`H⁰_A([𝔤, 𝔤]) = 0`. There are a linear representation `r` of the finite group `Stab(A) / I_P` on a
space `V`, an open invariant neighbourhood `U` of `0` in `V`, and a map `φ` from `U` to the moduli
space of flat connections, continuous and open, with `φ 0` the class of `A`, such that two points of
`U` have the same image exactly when they are in the same orbit of the group. So `φ` induces a
homeomorphism of `U / (Stab(A) / I_P)` onto an open neighbourhood of the class of `A`. The dimension
of `V` is `(2g - 2) dim 𝔤 + 2 dim 𝔷` for `g ≠ 0`, by
`TauCeti.Lie.homRegularLocusDim_add_finrank`. The statement does not record a smooth lift of `φ`.
For a chart together with a smooth lift to the framed moduli space, use
`TauCeti.PrincipalBundle.exists_slice_framedFlatRegularLocus`, whose slice `σ` induces such a map
`v ↦ [σ v]`. -/
theorem exists_orbifoldChart_flatModuli [CompactSpace G] [Nontrivial EB]
    (A : flatConnectionForms G P IB IG hβ)
    (hA : adDerivedCohomologyZero hβ ((mem_flatConnectionForms_iff hβ).1 A.property).1 = ⊥) :
    ∃ (V : Submodule ℝ (Fin (Lie.homRegularLocusDim IG G g) → ℝ))
      (r : ContRepresentation ℝ
        (gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) ⧸
          (gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer _)) V)
      (U : Set V) (φ : V → flatModuli G P IB IG hβ),
      finrank ℝ V + finrank ℝ EG = Lie.homRegularLocusDim IG G g +
        finrank ℝ (LieSubmodule.toSubmodule (center ℝ (GroupLieAlgebra IG G))) ∧
      IsOpen U ∧ 0 ∈ U ∧ (∀ q, ∀ v ∈ U, r q v ∈ U) ∧ φ 0 = Quotient.mk'' A ∧
      ContinuousOn φ U ∧ IsOpenMap (U.domRestrict φ) ∧
      ∀ v ∈ U, ∀ w ∈ U, φ v = φ w ↔ ∃ q, r q v = w := by
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  obtain ⟨y₀, hy₀⟩ := ManifoldTotalSpace.proj_surjective G P b₀
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  obtain ⟨Φ, hΦ, hsymm, -, hsep⟩ :=
    Lie.exists_bilinForm_isInvariantForm_adjointRepresentation (I := IG) (G := G)
  have hΦ' : Φ.Nondegenerate := hsymm.isRefl.nondegenerate_iff_separatingLeft.2 hsep
  let := framedFlatRegularLocusChartedSpace IB IG hβ y₀ hy₀ hΦ hΦ' e
  obtain ⟨V, r, σ, U, hdim, hU, h0, hσ0, hσ, -, hinv, hrel, hopen⟩ :=
    exists_slice_framedFlatRegularLocus hβ hy₀ hΦ hΦ' e A hA
  refine ⟨V, r, U, fun v ↦ framedFlatModuliQuotientEquiv IB IG hβ y₀ (Quotient.mk'' (σ v).val),
    hdim, hU, h0, fun q v hv ↦ ?_, ?_, ?_, hopen, fun v hv w hw ↦ ?_⟩
  · induction q using QuotientGroup.induction_on with | H u => exact (hinv u v hv).1
  · exact (congrArg _ (congrArg _ hσ0)).trans (framedFlatModuliQuotientEquiv_mk hβ y₀ A)
  · have hc : Continuous fun c : framedFlatRegularLocus IB IG hβ y₀ hy₀ ↦
        framedFlatModuliQuotientHomeomorph IB IG hβ y₀ (Quotient.mk'' c.val) :=
      (Homeomorph.continuous _).comp (continuous_quot_mk.comp continuous_subtypeVal)
    simp only [← framedFlatModuliQuotientHomeomorph_toEquiv, Homeomorph.coe_toEquiv]
    exact hc.comp_continuousOn hσ.continuousOn
  · rw [EmbeddingLike.apply_eq_iff_eq, eq_comm, Quotient.eq'', MulAction.orbitRel_apply,
      MulAction.mem_orbit_iff]
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · obtain ⟨u, -, hu⟩ := (hrel q v hv w hw).1 hq
      exact ⟨_, hu⟩
    · induction q using QuotientGroup.induction_on with | H u =>
      exact ⟨_, (hrel _ v hv w hw).2 ⟨u, rfl, hq⟩⟩

end TauCeti.PrincipalBundle
