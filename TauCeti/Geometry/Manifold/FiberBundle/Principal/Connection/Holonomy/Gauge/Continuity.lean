/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Continuity
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.UniversalCover
import TauCeti.Geometry.Manifold.Topology

/-!
# The holonomy maps of the moduli spaces of flat connections are continuous

Let `P → B` be a smooth principal `G`-bundle over a base without boundary, and let `x₀` be
a point of `P` over `b`. The holonomy at `x₀` descends to maps

`framedFlatModuli x₀ → Hom(π₁(B, b), G)` and `flatModuli → Hom(π₁(B, b), G) / G`

from the framed and the unbased moduli space of flat connections
(`TauCeti.PrincipalBundle.framedFlatModuliHolonomy`, `TauCeti.PrincipalBundle.flatModuliHolonomy`),
which are injective over a connected base.
This file proves that both are continuous, where `Hom(π₁(B, b), G)` has the topology of pointwise
convergence, the moduli spaces and `Hom(π₁(B, b), G) / G` have the quotient topologies, and the
space of flat connection forms has any topology for which the value `A(v)` is jointly continuous in
the connection form `A` and the tangent vector `v` of `P`
(`TauCeti.PrincipalBundle.continuous_framedFlatModuliHolonomy`,
`TauCeti.PrincipalBundle.continuous_flatModuliHolonomy`). The `C^∞` topology, of uniform convergence
of all derivatives on compact sets, given by frames whose domains cover the total space, is such a
topology (`TauCeti.PrincipalBundle.flatConnectionFormsFrameTopology`,
`TauCeti.PrincipalBundle.continuous_framedFlatModuliHolonomy_frameTopology`,
`TauCeti.PrincipalBundle.continuous_flatModuliHolonomy_frameTopology`), and so is every finer one.

By definition of the topologies this reduces to the continuity of `A ↦ hol_(x₀)(A)(c)` for each
class `c` in `π₁(B, b)`. Project a `C³` curve in the universal cover from the constant path to
its translate by `c⁻¹`. The resulting loop computes the holonomy at `c` for every connection
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_proj_eq`), so we can use
continuity of holonomy along a fixed loop
(`TauCeti.PrincipalBundle.continuous_holonomy_of_continuous_apply`).

The Lie group `G` is Hausdorff, so `Hom(π₁(B, b), G)` is Hausdorff too. The framed holonomy map
is injective over a connected base, hence the framed moduli space is Hausdorff
(`TauCeti.PrincipalBundle.t2Space_framedFlatModuli`).

## Main results

* `TauCeti.PrincipalBundle.continuous_flatHolonomy_of_continuous_apply`: the holonomy representation
  of a flat connection is continuous in the connection.
* `TauCeti.PrincipalBundle.continuous_framedFlatModuliHolonomy`,
  `TauCeti.PrincipalBundle.continuous_flatModuliHolonomy`: the holonomy maps of the framed and of
  the unbased moduli space are continuous.
* `TauCeti.PrincipalBundle.t2Space_framedFlatModuli`: the framed moduli space is Hausdorff.
* `TauCeti.PrincipalBundle.continuous_framedFlatModuliHolonomy_frameTopology`,
  `TauCeti.PrincipalBundle.continuous_flatModuliHolonomy_frameTopology`: continuity for the `C^∞`
  topology on connection forms.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (flat connections modulo gauge and
  representations of the fundamental group modulo conjugation).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 and Lemma 2.4
  (the holonomy maps of the framed and unbased moduli spaces).
-/

public section

noncomputable section

open Bundle Manifold Topology TopologicalSpace
open scoped ContDiff Manifold TauCeti.PointwiseTopology

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {b : B} {x₀ : ManifoldTotalSpace G P}

/-- **The holonomy representation depends continuously on the flat connection.** Let `A x` be flat
connection forms, indexed by a topological space, whose values on tangent vectors are jointly
continuous in `x` and the vector. Then the holonomy representation `π₁(B, b) →* G` of `A x` is
continuous in `x` for pointwise convergence of representations. -/
theorem continuous_flatHolonomy_of_continuous_apply
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) {X : Type*} [TopologicalSpace X]
    {A : X → flatConnectionForms G P IB IG hβ}
    (hc : Continuous fun q : X × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      (A q.1 : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val q.2.proj ![q.2.snd]) :
    Continuous fun x ↦ flatHolonomy hβ x₀ hx₀ (A x) := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  refine PointwiseTopology.continuous_iff.2 fun c ↦ ?_
  have := IB.locallyPathConnectedSpace_of_chartedSpace B
  have := IB.semilocallySimplyConnectedSpace B
  obtain ⟨C, hC, h₀, h₁⟩ := exists_contMDiff_curve (I := IB) (n := 3)
    (UniversalCover.basepointLift b : UniversalCover b)
    (c⁻¹ • (UniversalCover.basepointLift b : UniversalCover b))
  have hγ : ContMDiff 𝓘(ℝ, ℝ) IB 3 (UniversalCover.proj ∘ C) :=
    (UniversalCover.contMDiff_proj b).comp hC
  refine (continuous_holonomy_of_continuous_apply (s := 0) (t := 1) (p₀ := x₀)
    (fun x ↦ ((mem_flatConnectionForms_iff hβ).1 (A x).property).1) hc hγ).congr fun x ↦ ?_
  obtain ⟨hA, hF⟩ := (mem_flatConnectionForms_iff hβ).1 (A x).property
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA hF
  rw [flatHolonomy_eq_holonomy hβ hx₀ (A x) hp]
  exact WithHorizontalLeafTopology.holonomy_proj_eq hp x₀ hx₀ hA
    (hC.mdifferentiable (by simp)) (h₀ 0 le_rfl) (h₁ 1 le_rfl)

section Topology

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  [TopologicalSpace (flatConnectionForms G P IB IG hβ)]
  (hc : Continuous fun q : flatConnectionForms G P IB IG hβ ×
      TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
    (q.1 : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val q.2.proj ![q.2.snd])

include hc

/-- **The holonomy map of the framed moduli space is continuous**, for every topology on the flat
connection forms for which their values on tangent vectors are jointly continuous, the quotient
topology on the framed moduli space, and pointwise convergence of representations. -/
theorem continuous_framedFlatModuliHolonomy (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    Continuous (framedFlatModuliHolonomy IB IG hβ x₀ hx₀) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    (continuous_flatHolonomy_of_continuous_apply hβ hx₀ (A := id) hc).congr fun A ↦
      (framedFlatModuliHolonomy_mk hβ hx₀ A).symm

/-- **The holonomy map of the moduli space is continuous**, for every topology on the flat
connection forms for which their values on tangent vectors are jointly continuous, the quotient
topology on the moduli space, and the quotient by conjugation of the topology of pointwise
convergence of representations. -/
theorem continuous_flatModuliHolonomy (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    Continuous (flatModuliHolonomy IB IG hβ x₀ hx₀) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <| (continuous_quotient_mk'.comp
    (continuous_flatHolonomy_of_continuous_apply hβ hx₀ (A := id) hc)).congr fun A ↦
      (MonoidHom.quotient_mk_eq_conjugacyClass _).trans (flatModuliHolonomy_mk hβ hx₀ A).symm

/-- **The framed moduli space of flat connections is Hausdorff** over a connected base, for every
topology on the flat connection forms for which their values on tangent vectors are jointly
continuous: the holonomy at `x₀` is a continuous injection into the Hausdorff space of
representations of `π₁(B, b)`. -/
theorem t2Space_framedFlatModuli [PreconnectedSpace B] (x₀ : ManifoldTotalSpace G P) :
    T2Space (framedFlatModuli IB IG hβ x₀) :=
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  .of_injective_continuous (framedFlatModuliHolonomy_injective hβ rfl)
    (continuous_framedFlatModuliHolonomy hβ hc rfl)

end Topology

section FrameTopology

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {ι : Type*}
  (e : ι → Trivialization ((EB × EG) [⋀^Fin 1]→L[ℝ] EG)
    (π ((EB × EG) [⋀^Fin 1]→L[ℝ] EG) fun x : ManifoldTotalSpace G P ↦
      TangentSpace (IB.prod IG) x [⋀^Fin 1]→L[ℝ] Trivial (ManifoldTotalSpace G P) EG x))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens (ManifoldTotalSpace G P)) (hU : ∀ i, (U i : Set _) ⊆ (e i).baseSet)

/-- **The holonomy map of the framed moduli space is continuous for the `C^∞` topology** on the flat
connection forms, given by frames `e i` over open sets `U i` covering the total space. -/
theorem continuous_framedFlatModuliHolonomy_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    let _ := flatConnectionFormsFrameTopology hβ e U hU
    Continuous (framedFlatModuliHolonomy IB IG hβ x₀ hx₀) :=
  letI := flatConnectionFormsFrameTopology hβ e U hU
  continuous_framedFlatModuliHolonomy hβ
    (continuous_flatConnectionForms_apply_frameTopology hβ e U hU hcover) hx₀

/-- **The holonomy map of the moduli space is continuous for the `C^∞` topology** on the flat
connection forms, given by frames `e i` over open sets `U i` covering the total space. -/
theorem continuous_flatModuliHolonomy_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    let _ := flatConnectionFormsFrameTopology hβ e U hU
    Continuous (flatModuliHolonomy IB IG hβ x₀ hx₀) :=
  letI := flatConnectionFormsFrameTopology hβ e U hU
  continuous_flatModuliHolonomy hβ
    (continuous_flatConnectionForms_apply_frameTopology hβ e U hU hcover) hx₀

end FrameTopology

end TauCeti.PrincipalBundle
