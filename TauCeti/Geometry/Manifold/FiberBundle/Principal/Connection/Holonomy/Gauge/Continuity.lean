/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.FrameTopology
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Continuity
import TauCeti.Geometry.Manifold.SmoothApprox.Path

/-!
# The holonomy maps of the moduli spaces of flat connections are continuous

Let `P → B` be a smooth principal `G`-bundle over a Hausdorff base without boundary, and let `x₀` be
a point of `P` over `b`. The holonomy at `x₀` descends to injective maps

`framedFlatModuli x₀ → Hom(π₁(B, b), G)` and `flatModuli → Hom(π₁(B, b), G) / G`

from the framed and the unbased moduli space of flat connections
(`TauCeti.PrincipalBundle.framedFlatModuliHolonomy`, `TauCeti.PrincipalBundle.flatModuliHolonomy`).
This file proves that both are continuous, where `Hom(π₁(B, b), G)` has the topology of pointwise
convergence, the moduli spaces and `Hom(π₁(B, b), G) / G` have the quotient topologies, and the
space of flat connection forms has any topology for which the value `A(v)` is jointly continuous in
the connection form `A` and the tangent vector `v` of `P`
(`TauCeti.PrincipalBundle.continuous_framedFlatModuliHolonomy`,
`TauCeti.PrincipalBundle.continuous_flatModuliHolonomy`). The `C^∞` topology, of uniform convergence
of all derivatives on compact sets, is such a topology
(`TauCeti.PrincipalBundle.flatConnectionFormsFrameTopology`,
`TauCeti.PrincipalBundle.continuous_framedFlatModuliHolonomy_frameTopology`,
`TauCeti.PrincipalBundle.continuous_flatModuliHolonomy_frameTopology`), and so is every finer one,
such as a Sobolev topology in the range where it controls uniform convergence.

By definition of the topologies this reduces to the continuity of `A ↦ hol_(x₀)(A)(c)` for each
class `c` in `π₁(B, b)`. The class `c` contains a smooth loop
(`TauCeti.FundamentalGroup.exists_contMDiff_ofCurve_eq`), along which the holonomy is given by
parallel transport and is continuous in the connection
(`TauCeti.PrincipalBundle.continuous_holonomy_of_continuous_apply`).

When `G` is Hausdorff, so is `Hom(π₁(B, b), G)`. Since the framed holonomy map is injective over a
connected base, the framed moduli space is Hausdorff
(`TauCeti.PrincipalBundle.t2Space_framedFlatModuli`).

## Main definitions

* `TauCeti.PrincipalBundle.flatConnectionFormsFrameTopology`: the `C^∞` topology on the flat
  connection forms.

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

section Holonomy

variable [T2Space B] [T2Space G]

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
  obtain ⟨γ, hγ, h₀, h₁, rfl⟩ := FundamentalGroup.exists_contMDiff_ofCurve_eq IB 3 c
  have hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_num)
  simp only [flatHolonomy_ofCurve hβ hx₀ _ hγ₂ h₀ h₁]
  exact continuous_holonomy_of_continuous_apply
    (fun x ↦ ((mem_flatConnectionForms_iff hβ).1 (A x).property).1) hc hγ (hx₀.trans h₀.symm)
    (h₁.trans h₀.symm)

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
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  .of_injective_continuous (framedFlatModuliHolonomy_injective hβ rfl)
    (continuous_framedFlatModuliHolonomy hβ hc rfl)

end Topology

end Holonomy

section FrameTopology

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {ι : Type*}
  (e : ι → Trivialization ((EB × EG) [⋀^Fin 1]→L[ℝ] EG)
    (π ((EB × EG) [⋀^Fin 1]→L[ℝ] EG) fun x : ManifoldTotalSpace G P ↦
      TangentSpace (IB.prod IG) x [⋀^Fin 1]→L[ℝ] Trivial (ManifoldTotalSpace G P) EG x))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens (ManifoldTotalSpace G P)) (hU : ∀ i, (U i : Set _) ⊆ (e i).baseSet)

/-- The **`C^∞` topology on the flat connection forms**: the topology induced from the compact
derivative topology `ContMDiffSection.frameTopology` on the smooth `𝔤`-valued one-forms on the total
space, for frames `e i` of the bundle of one-forms over open sets `U i`. -/
@[instance_reducible]
def flatConnectionFormsFrameTopology : TopologicalSpace (flatConnectionForms G P IB IG hβ) :=
  .induced (fun A ↦ (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).toContMDiffSection)
    (ContMDiffSection.frameTopology e U hU)

omit [FiniteDimensional ℝ EB] in
/-- The `C^∞` topology on the flat connection forms is induced from the compact derivative topology
on smooth sections. -/
theorem flatConnectionFormsFrameTopology_eq_induced :
    flatConnectionFormsFrameTopology hβ e U hU =
      .induced (fun A : flatConnectionForms G P IB IG hβ ↦
        (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).toContMDiffSection)
        (ContMDiffSection.frameTopology e U hU) :=
  (rfl)

/-- For the `C^∞` topology given by frames covering the total space, the value of a flat connection
form on a tangent vector is jointly continuous in both. -/
theorem continuous_flatConnectionForms_apply_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := flatConnectionFormsFrameTopology hβ e U hU
    Continuous fun q : flatConnectionForms G P IB IG hβ ×
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      (q.1 : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val q.2.proj ![q.2.snd] := by
  let _ := ContMDiffSection.frameTopology (I := IB.prod IG) (n := ∞) e U hU
  let _ := flatConnectionFormsFrameTopology hβ e U hU
  have : LocallyCompactSpace (EB × EG) := by
    have := FiniteDimensional.proper_real (EB × EG)
    infer_instance
  refine SmoothForm.continuous_apply_of_continuous_frameTopology e U hU hcover
    (φ := fun q : flatConnectionForms G P IB IG hβ ×
      TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ q.1)
    ((continuous_induced_dom (f := fun A : flatConnectionForms G P IB IG hβ ↦
      (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).toContMDiffSection)).comp
        continuous_fst)
    ((FiberBundle.continuous_proj (EB × EG) (TangentSpace (IB.prod IG))).comp continuous_snd)
    fun j ↦ ?_
  simpa [Subsingleton.elim j 0] using continuous_snd

variable [T2Space B] [T2Space G]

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
