/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Continuity
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Topology
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic
import TauCeti.Geometry.Manifold.SmoothApprox.Basic

/-!
# Continuity of the holonomy maps of the moduli spaces of flat connections

Let `P → B` be a smooth principal `G`-bundle over a finite-dimensional Hausdorff manifold without
boundary. The connection forms on `P` carry the weak Whitney topology, the topology of uniform
convergence of all derivatives on compact sets. Let `x₀` be a point of `P` over `b`.

**Holonomy on the space of connections.** The holonomy along a fixed `C³` loop is a continuous
function of the connection form (`TauCeti.PrincipalBundle.continuous_holonomy_connectionForms`),
since the values of the form at tangent vectors depend continuously on the form and the vector.

**Flat connections.** The holonomy of a flat connection along a loop depends only on the homotopy
class of the loop, and every class contains a loop with a `C³` extension to `ℝ`. So every value of
the holonomy representation `hol_{x₀} : π₁(B, b) →* G` is continuous in the flat connection, that
is, `A ↦ hol_{x₀}(A)` is continuous for the topology of pointwise convergence on `Hom(π₁(B, b), G)`
(`TauCeti.PrincipalBundle.continuous_flatHolonomy`).

**Moduli spaces.** Hence the holonomy maps

`A_flat / 𝒢_{x₀} → Hom(π₁(B, b), G)` and `A_flat / 𝒢 → Hom(π₁(B, b), G) / G`

are continuous for the quotient topologies. Over a connected base they are injective
(`TauCeti.PrincipalBundle.framedFlatModuliHolonomy_injective`,
`TauCeti.PrincipalBundle.flatModuliHolonomy_injective`). Therefore the framed moduli space is
Hausdorff, and so is the unbased moduli space when `G` is compact, because then the space of
conjugacy classes of representations is Hausdorff. Continuity of the inverse maps, from the images
of the holonomy maps to the moduli spaces, is not proved here.

## Main results

* `TauCeti.PrincipalBundle.continuous_horizontalLift_connectionForms` and
  `TauCeti.PrincipalBundle.continuous_holonomy_connectionForms`: parallel transport and holonomy
  along a fixed path are continuous on the space of connections.
* `TauCeti.PrincipalBundle.continuous_flatHolonomy`: the holonomy representation depends
  continuously on the flat connection.
* `TauCeti.PrincipalBundle.continuous_framedFlatModuliHolonomy` and
  `TauCeti.PrincipalBundle.continuous_flatModuliHolonomy`: the holonomy maps of the framed and the
  unbased moduli space are continuous.
* `TauCeti.PrincipalBundle.t2Space_framedFlatModuli` and
  `TauCeti.PrincipalBundle.t2Space_flatModuli`: the framed moduli space, and for compact `G` the
  unbased moduli space, are Hausdorff.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (flat connections modulo gauge and
  representations of the fundamental group modulo conjugation).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 (the holonomy
  maps of the framed and unbased moduli spaces of flat connections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Parallel transport and holonomy along a fixed path -/

section Path

variable [BoundarylessManifold IG G] {γ : ℝ → B} {s t : ℝ} {p : ManifoldTotalSpace G P}

/-- **Parallel transport along a `C³` path is continuous on the space of connections**, for the weak
Whitney topology. -/
theorem continuous_horizontalLift_connectionForms (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ)
    (hp : proj G P p = γ s) (t : ℝ) :
    Continuous fun A : connectionForms G P IB IG ↦
      horizontalLift (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s p t := by
  have := FiniteDimensional.proper_real (EB × EG)
  exact continuous_iff_continuousAt.2 fun _ ↦
    IsConnectionForm.continuousAt_horizontalLift_of_continuousAt
      (fun A ↦ mem_connectionForms_iff.1 A.property)
      (fun _ ↦ (SmoothForm.continuous_apply_weakWhitney.comp
        (continuous_subtypeVal.prodMap continuous_id)).continuousAt) hγ hp t

/-- **Holonomy along a `C³` loop is continuous on the space of connections**, for the weak Whitney
topology. -/
theorem continuous_holonomy_connectionForms (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ)
    (hp : proj G P p = γ s) (hts : γ t = γ s) :
    Continuous fun A : connectionForms G P IB IG ↦
      holonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t p := by
  have := FiniteDimensional.proper_real (EB × EG)
  exact continuous_iff_continuousAt.2 fun _ ↦
    IsConnectionForm.continuousAt_holonomy_of_continuousAt
      (fun A ↦ mem_connectionForms_iff.1 A.property)
      (fun _ ↦ (SmoothForm.continuous_apply_weakWhitney.comp
        (continuous_subtypeVal.prodMap continuous_id)).continuousAt) hγ hp hts

end Path

/-! ### The holonomy representation of a flat connection -/

variable [T2Space B] [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- **The holonomy representation depends continuously on the flat connection**, for the weak
Whitney topology on connections and pointwise convergence on `Hom(π₁(B, b), G)`. -/
theorem continuous_flatHolonomy (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : proj G P x₀ = b) :
    Continuous (flatHolonomy (IB := IB) hβ x₀ hx₀) := by
  refine PointwiseTopology.continuous_iff.2 fun c ↦ ?_
  -- Represent the class `c` by a loop `γ` with a `C³` extension to `ℝ`.
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : Path b b, FundamentalGroup.fromPath (.mk γ₀) = c :=
    (Path.Homotopic.Quotient.mk_surjective c.toPath).imp fun _ h ↦
      congrArg FundamentalGroup.fromPath h
  obtain ⟨γ, hγγ₀, hγ⟩ := γ₀.exists_homotopic_contMDiff_extend (J := IB) 3
  have hc : FundamentalGroup.fromPath (.mk γ) = c :=
    hγ₀ ▸ congrArg FundamentalGroup.fromPath (Quotient.sound hγγ₀.symm)
  have hle := flatConnectionForms_le_connectionForms (P := P) (IB := IB) hβ
  refine ((continuous_holonomy_connectionForms (s := 0) (t := 1) (p := x₀) hγ (by simp [hx₀])
    (by simp)).comp (continuous_inclusion hle)).congr fun A ↦ ?_
  have hA := (mem_flatConnectionForms_iff hβ).1 A.property
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA.1 hA.2
  rw [flatHolonomy_eq_holonomy hβ hx₀ A hp, ← hc]
  exact (WithHorizontalLeafTopology.holonomy_fromPath_eq_principalBundle_holonomy hA.1 hp hx₀
    (hγ.of_le (by norm_num)) fun t ↦ (γ.extend_apply t.property).symm).symm

/-! ### The holonomy maps of the moduli spaces -/

/-- **The holonomy map of the framed moduli space of flat connections is continuous**, from the
quotient of the weak Whitney topology to the topology of pointwise convergence on
`Hom(π₁(B, b), G)`. -/
theorem continuous_framedFlatModuliHolonomy
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B} {x₀ : ManifoldTotalSpace G P}
    (hx₀ : proj G P x₀ = b) :
    Continuous (framedFlatModuliHolonomy IB IG hβ x₀ hx₀) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    (continuous_flatHolonomy hβ hx₀).congr fun A ↦ (framedFlatModuliHolonomy_mk hβ hx₀ A).symm

/-- **The holonomy map of the moduli space of flat connections is continuous**, from the quotient
of the weak Whitney topology to the space `Hom(π₁(B, b), G) / G` of conjugacy classes of
representations. -/
theorem continuous_flatModuliHolonomy (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {b : B} {x₀ : ManifoldTotalSpace G P} (hx₀ : proj G P x₀ = b) :
    Continuous (flatModuliHolonomy IB IG hβ x₀ hx₀) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    (PointwiseTopology.continuous_conjugacyClass.comp (continuous_flatHolonomy hβ hx₀)).congr
      fun A ↦ (flatModuliHolonomy_mk hβ hx₀ A).symm

variable [PreconnectedSpace B]

/-- **The framed moduli space of flat connections over a connected base is Hausdorff**: the holonomy
map is a continuous injection into the Hausdorff space `Hom(π₁(B, b), G)`. -/
instance t2Space_framedFlatModuli (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (x₀ : ManifoldTotalSpace G P) : T2Space (framedFlatModuli IB IG hβ x₀) :=
  .of_injective_continuous (framedFlatModuliHolonomy_injective hβ rfl)
    (continuous_framedFlatModuliHolonomy hβ rfl)

/-- **The moduli space of flat connections with compact structure group over a connected base is
Hausdorff.** -/
instance t2Space_flatModuli [CompactSpace G] (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    T2Space (flatModuli G P IB IG hβ) := by
  rcases isEmpty_or_nonempty (ManifoldTotalSpace G P) with _ | ⟨⟨x₀⟩⟩
  · have : Subsingleton (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :=
      ⟨fun _ _ ↦ SmoothForm.tangentBundleMap_injective <|
        ContMDiffMap.ext fun v ↦ isEmptyElim v.proj⟩
    infer_instance
  · have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
    exact .of_injective_continuous (flatModuliHolonomy_injective hβ rfl)
      (continuous_flatModuliHolonomy hβ (x₀ := x₀) rfl)

end TauCeti.PrincipalBundle
