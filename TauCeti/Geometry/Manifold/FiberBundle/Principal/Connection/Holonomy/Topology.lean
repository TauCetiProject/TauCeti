/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge.Continuity
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Topology
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Continuity

/-!
# The holonomy maps of the flat moduli spaces for the weak Whitney topology

Let `P → B` be a smooth principal `G`-bundle with finite-dimensional base and group models.
The connection forms on `P` carry the weak Whitney topology, the topology of uniform
convergence of all derivatives on compact sets. Let `x₀` be a point of `P` over `b`.

The value of a form at a tangent vector is jointly continuous in the form and the vector for this
topology (`TauCeti.SmoothForm.continuous_eval_weakWhitney`), so the continuity results for general
topologies with this property, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Continuity` and
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge.Continuity`, apply. This
file records them for the weak Whitney topology.

The fixed-path results allow corners in both models. For the flat holonomy representation and
the moduli spaces we assume both models are boundaryless and the base is Hausdorff.

**Holonomy on the space of connections.** The holonomy along a fixed `C³` path is a continuous
function of the connection form (`TauCeti.PrincipalBundle.continuous_holonomy_connectionForms`).

**Flat connections.** The holonomy representation `hol_{x₀}(A) : π₁(B, b) →* G` of a flat
connection `A` is continuous in `A` for the topology of pointwise convergence on `Hom(π₁(B, b), G)`
(`TauCeti.PrincipalBundle.continuous_flatHolonomy`).

**Moduli spaces.** Hence the holonomy maps

`A_flat / 𝒢_{x₀} → Hom(π₁(B, b), G)` and `A_flat / 𝒢 → Hom(π₁(B, b), G) / G`

are continuous for the quotient topologies. Over a connected base they are injective
(`TauCeti.PrincipalBundle.framedFlatModuliHolonomy_injective`,
`TauCeti.PrincipalBundle.flatModuliHolonomy_injective`). Therefore the framed moduli space is
Hausdorff, and so is the unbased moduli space when `G` is compact, because then the space of
conjugacy classes of representations is Hausdorff. Over a compact connected Hausdorff base,
the inverse maps from the images of the holonomy maps to the moduli spaces are continuous too
(`TauCeti.PrincipalBundle.isOpenEmbedding_framedFlatModuliHolonomy`,
`TauCeti.PrincipalBundle.isOpenEmbedding_flatModuliHolonomy`).

## Main results

* `TauCeti.PrincipalBundle.continuous_horizontalLift_connectionForms` and
  `TauCeti.PrincipalBundle.continuous_holonomy_connectionForms`: parallel transport and holonomy
  along a fixed `C³` path are continuous on the space of connections.
* `TauCeti.PrincipalBundle.continuous_flatHolonomy`: the holonomy representation depends
  continuously on the flat connection.
* `TauCeti.PrincipalBundle.continuous_framedFlatModuliHolonomy_weakWhitney` and
  `TauCeti.PrincipalBundle.continuous_flatModuliHolonomy_weakWhitney`: the holonomy maps of
  the framed and the unbased moduli space are continuous.
* `TauCeti.PrincipalBundle.t2Space_framedFlatModuli_weakWhitney` and
  `TauCeti.PrincipalBundle.t2Space_flatModuli`: over a connected base the framed moduli space is
  Hausdorff, and so is the unbased moduli space for compact `G`.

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

open Bundle Manifold
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Parallel transport and holonomy along a fixed path -/

section Path

variable {γ : ℝ → B} {s t : ℝ} {p : ManifoldTotalSpace G P}

/-- **Parallel transport along a `C³` path is continuous on the space of connections**, for the weak
Whitney topology. -/
theorem continuous_horizontalLift_connectionForms (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ)
    (t : ℝ) :
    Continuous fun A : connectionForms G P IB IG ↦
      horizontalLift (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s p t := by
  have := FiniteDimensional.proper_real (EB × EG)
  have := FiniteDimensional.completeSpace ℝ EG
  exact continuous_horizontalLift_of_continuous_apply
    (fun A ↦ mem_connectionForms_iff.1 A.property)
    (SmoothForm.continuous_eval_weakWhitney.comp (continuous_subtypeVal.prodMap continuous_id))
    hγ t

/-- **Holonomy along a `C³` path is continuous on the space of connections**, for the weak Whitney
topology. -/
theorem continuous_holonomy_connectionForms (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 γ) :
    Continuous fun A : connectionForms G P IB IG ↦
      holonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t p := by
  have := FiniteDimensional.proper_real (EB × EG)
  have := FiniteDimensional.completeSpace ℝ EG
  exact continuous_holonomy_of_continuous_apply
    (fun A ↦ mem_connectionForms_iff.1 A.property)
    (SmoothForm.continuous_eval_weakWhitney.comp (continuous_subtypeVal.prodMap continuous_id))
    hγ

end Path

/-! ### The holonomy representation of a flat connection -/

variable [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- For the weak Whitney topology, the value of a flat connection form on a tangent vector is
jointly continuous in both. -/
theorem continuous_flatConnectionForms_apply_weakWhitney
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    Continuous fun q : flatConnectionForms G P IB IG hβ ×
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      (q.1 : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val q.2.proj ![q.2.snd] := by
  have := FiniteDimensional.proper_real (EB × EG)
  exact SmoothForm.continuous_eval_weakWhitney.comp (continuous_subtypeVal.prodMap continuous_id)

variable [T2Space B]

/-- **The holonomy representation depends continuously on the flat connection**, for the weak
Whitney topology on connections and pointwise convergence on `Hom(π₁(B, b), G)`. -/
theorem continuous_flatHolonomy (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : proj G P x₀ = b) :
    Continuous (flatHolonomy (IB := IB) hβ x₀ hx₀) :=
  continuous_flatHolonomy_of_continuous_apply hβ hx₀ (A := id)
    (continuous_flatConnectionForms_apply_weakWhitney hβ)

/-! ### The holonomy maps of the moduli spaces -/

/-- **The holonomy map of the framed moduli space of flat connections is continuous**, from the
quotient of the weak Whitney topology to the topology of pointwise convergence on
`Hom(π₁(B, b), G)`. -/
theorem continuous_framedFlatModuliHolonomy_weakWhitney
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B} {x₀ : ManifoldTotalSpace G P}
    (hx₀ : proj G P x₀ = b) :
    Continuous (framedFlatModuliHolonomy IB IG hβ x₀ hx₀) :=
  continuous_framedFlatModuliHolonomy hβ (continuous_flatConnectionForms_apply_weakWhitney hβ) hx₀

/-- **The holonomy map of the moduli space of flat connections is continuous**, from the quotient
of the weak Whitney topology to the space `Hom(π₁(B, b), G) / G` of conjugacy classes of
representations. -/
theorem continuous_flatModuliHolonomy_weakWhitney
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B} {x₀ : ManifoldTotalSpace G P}
    (hx₀ : proj G P x₀ = b) :
    Continuous (flatModuliHolonomy IB IG hβ x₀ hx₀) :=
  continuous_flatModuliHolonomy hβ (continuous_flatConnectionForms_apply_weakWhitney hβ) hx₀

variable [PreconnectedSpace B]

/-- **The framed moduli space of flat connections over a connected base is Hausdorff**: the holonomy
map is a continuous injection into the Hausdorff space `Hom(π₁(B, b), G)`. -/
instance t2Space_framedFlatModuli_weakWhitney
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (x₀ : ManifoldTotalSpace G P) :
    T2Space (framedFlatModuli IB IG hβ x₀) :=
  t2Space_framedFlatModuli hβ (continuous_flatConnectionForms_apply_weakWhitney hβ) x₀

/-- **The moduli space of flat connections with compact structure group over a connected base is
Hausdorff.** -/
instance t2Space_flatModuli [CompactSpace G] (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    T2Space (flatModuli G P IB IG hβ) := by
  rcases isEmpty_or_nonempty (ManifoldTotalSpace G P) with _ | ⟨⟨x₀⟩⟩
  · have : Subsingleton (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :=
      ⟨fun _ _ ↦ SmoothForm.tangentBundleMap_injective <|
        ContMDiffMap.ext fun v ↦ isEmptyElim v.proj⟩
    infer_instance
  · have : T2Space G := IG.t2Space_of_lieGroup ∞
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
    exact .of_injective_continuous (flatModuliHolonomy_injective hβ rfl)
      (continuous_flatModuliHolonomy_weakWhitney hβ (x₀ := x₀) rfl)

end TauCeti.PrincipalBundle
