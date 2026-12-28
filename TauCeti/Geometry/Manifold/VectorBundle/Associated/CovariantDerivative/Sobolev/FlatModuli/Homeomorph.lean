/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.WeakWhitney
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Homeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.FlatModuli.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.SectionTopology
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.GaugeRegularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.FrameTopology

/-!
# The moduli spaces of smooth and of Sobolev flat connections are homeomorphic

Let `P` be a principal `G`-bundle over a compact connected manifold `M`, with an `Ad`-invariant
inner product on the Lie algebra of `G`, and let `dim M < 2 s`. The inclusion of smooth flat
connections into the weakly flat connections of class `H^s` induces a homeomorphism from the moduli
space of smooth flat connections, with the quotient of the weak Whitney topology, to the moduli
space of weakly flat connections of class `H^s` modulo gauge transformations of class `H^(s + 1)`.
So the topology of the moduli space of flat connections does not depend on the regularity used to
define it. Composing with the holonomy map gives a homeomorphism of the Sobolev moduli space with
the representation locus of `P` in the space of conjugacy classes of representations of `π₁(M)`.

No irreducibility or compactness of `G` is assumed: the homeomorphisms include the singular points
of the moduli spaces.

## Main definitions

* `TauCeti.AssociatedBundle.flatModuliHomeomorphSobolevFlatModuli`: the homeomorphism between the
  smooth and the Sobolev moduli space.
* `TauCeti.AssociatedBundle.sobolevFlatModuliHolonomyHomeomorph`: the homeomorphism between the
  Sobolev moduli space and the representation locus.

## Main results

* `TauCeti.AssociatedBundle.continuous_weaklyFlatConnectionsOfSmooth`: the inclusion of smooth flat
  connections into Sobolev connections is continuous.
* `TauCeti.AssociatedBundle.continuous_flatHolonomy_of_continuous_weaklyFlatConnectionsOfSmooth`:
  the holonomy of smooth flat connections is continuous for the `H^s` topology.

## Implementation notes

The continuity of the inverse uses the holonomy map, which is an open embedding of the smooth moduli
space into the space of conjugacy classes of representations. So it is enough that the holonomy
class is a continuous function of a weakly flat connection. This function is invariant under Sobolev
gauge transformations. On smooth flat connections it is continuous for the `H^s` topology, since
`H^s` embeds in the continuous one-forms and parallel transport depends continuously on the
connection in the uniform topology. The general case follows because every weakly flat connection
can be moved to a smooth one by an arbitrarily small gauge transformation.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Sections 6 and 14 (flat connections modulo gauge,
  Sobolev spaces of connections and gauge transformations).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006v1, §2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.
-/

public section

noncomputable section

open Bundle Filter FiberBundle Manifold Module Set TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

/-- A function `f` which is invariant under a group acting by homeomorphisms is continuous if its
restriction to a set `D` is, provided that every orbit comes arbitrarily close to each of its points
within `D`. -/
private theorem continuous_of_forall_exists_smul_mem {Γ X Z : Type*} [Group Γ] [TopologicalSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] [TopologicalSpace Z] {f : X → Z}
    (hf : ∀ (g : Γ) x, f (g • x) = f x) {D : Set X} (hD : ContinuousOn f D)
    (h : ∀ x, ∀ U ∈ 𝓝 x, ∃ g : Γ, g • x ∈ U ∩ D) : Continuous f := by
  have hcont {x : X} (hx : x ∈ D) : ContinuousAt f x := by
    refine tendsto_def.2 fun V hV ↦ ?_
    obtain ⟨O, hO, hxO, hOV⟩ := mem_nhdsWithin.1 (hD x hx hV)
    refine mem_of_superset (hO.mem_nhds hxO) fun y hy ↦ ?_
    obtain ⟨g, hg⟩ := h y O (hO.mem_nhds hy)
    simpa only [mem_preimage, hf] using hOV hg
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨g, -, hg⟩ := h x univ univ_mem
  simpa only [Function.comp_def, hf] using
    ContinuousAt.comp (f := (g • ·)) (hcont hg) (continuous_const_smul g).continuousAt

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [IsIsometricSMul G (AdjointModule IG G)] [IG.Boundaryless]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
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

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)

/-! ### Comparison of the topologies on smooth flat connections -/

/-- **Smooth flat connections map continuously to Sobolev connections**, from the weak Whitney
topology to the `H^s` topology. -/
theorem continuous_weaklyFlatConnectionsOfSmooth :
    Continuous (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht) := by
  let F := CoordinateSpace n →L[ℝ] AdjointModule IG G
  let V := fun x : M ↦ TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x
  let e (x : M) := trivializationAt F V x
  let U (x : M) : Opens M := ⟨(e x).baseSet, (e x).open_baseSet⟩
  let _ := ContMDiffSection.frameTopology (I := I₀) (n := ∞) e U fun _ ↦ subset_rfl
  have hsub : Continuous fun α : flatConnectionForms G P I₀ IG hβ ↦ α.val - Θ :=
    SmoothForm.continuous_sub_weakWhitney.comp (continuous_subtypeVal.prodMk continuous_const)
  exact Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    (((B.continuous_ofContMDiffSection e U (fun _ ↦ subset_rfl)
      (fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩) s).comp
        (continuous_adTensorialOneFormsEquivSection e U fun _ ↦ subset_rfl)).comp
          (hsub.subtype_mk _)).congr fun α ↦
            (coe_weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α).symm

/-- **The holonomy representation of smooth flat connections is continuous for the `H^s` topology**,
`dim M < 2 s`: if smooth flat connections `α x` depend continuously on `x` in `H^s`, then so do
their holonomy representations. -/
theorem continuous_flatHolonomy_of_continuous_weaklyFlatConnectionsOfSmooth {b₀ : M}
    {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀) {X : Type*}
    [TopologicalSpace X] {α : X → flatConnectionForms G P I₀ IG hβ}
    (hα : Continuous fun x ↦ weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht (α x)) :
    Continuous fun x ↦ flatHolonomy hβ y₀ hy₀ (α x) := by
  refine continuous_flatHolonomy_of_continuous_apply hβ hy₀
    (continuous_iff_continuousAt.2 fun ⟨x, v⟩ ↦ ?_)
  let η (x : X) : adTensorialForms G P I₀ IG 1 := ⟨(α x).val - Θ, mem_adTensorialForms.2
    (((mem_flatConnectionForms_iff hβ).1 (α x).property).1.isAdTensorialForm_sub hΘ)⟩
  have hη : Tendsto (fun x ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection (η x))) (𝓝 x)
      (𝓝 (B.ofContMDiffSection s (adTensorialOneFormsEquivSection (η x)))) := by
    simpa only [Function.comp_def, coe_weaklyFlatConnectionsOfSmooth] using
      (continuous_subtypeVal.comp hα).tendsto x
  have hval (x : X) (v : TangentBundle (𝓘(ℝ, CoordinateSpace n).prod IG)
      (ManifoldTotalSpace G P)) :
      Θ.tangentBundleMap v + (η x).val.val v.proj ![v.snd] = (α x).val.val v.proj ![v.snd] := by
    rw [← SmoothForm.tangentBundleMap_apply (η x).val, SmoothForm.tangentBundleMap_sub,
      ContMDiffMap.coe_sub, Pi.sub_apply, add_sub_cancel, SmoothForm.tangentBundleMap_apply]
  have h := (((Θ.tangentBundleMap.contMDiff.continuous.tendsto v).comp tendsto_snd).add
    (tendsto_apply_of_tendsto_ofContMDiffSection B hs hη v)).congr
      (f₂ := fun p : X × TangentBundle (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) ↦
        (α p.1).val.val p.2.proj ![p.2.snd]) fun p ↦ hval p.1 p.2
  rw [hval, ← nhds_prod_eq] at h
  exact h

/-! ### The homeomorphism of moduli spaces -/

/-- The holonomy class of weakly flat connections, defined through the bijection with the moduli
space of smooth flat connections, is continuous on smooth flat connections for the `H^s`
topology. -/
private theorem continuousOn_flatModuliHolonomy_symm_mk {b₀ : M}
    {y₀ : ManifoldTotalSpace G P}
    (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀) :
    ContinuousOn (fun a ↦ flatModuliHolonomy I₀ IG hβ y₀ hy₀
      ((flatModuliEquivSobolevFlatModuli hβ hΘ A B C hs ht).symm (Quotient.mk'' a)))
      (range (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  choose α hα using fun a : range (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht) ↦ a.property
  have hhol := continuous_flatHolonomy_of_continuous_weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht
    hy₀ (α := α) (continuous_subtypeVal.congr fun a ↦ (hα a).symm)
  refine (continuous_quotient_mk'.comp hhol).congr fun a ↦ ?_
  refine (MonoidHom.quotient_mk_eq_conjugacyClass _).trans
    ((flatModuliHolonomy_mk hβ hy₀ (α a)).symm.trans (congrArg _ ?_))
  exact (flatModuliEquivSobolevFlatModuli_symm_mk hβ hΘ A B C hs ht (α a)).symm.trans
    (congrArg (fun b ↦ (flatModuliEquivSobolevFlatModuli hβ hΘ A B C hs ht).symm (Quotient.mk'' b))
      (hα a))

variable [PathConnectedSpace M]

/-- The inverse of the bijection of moduli spaces is continuous. -/
private theorem continuous_flatModuliEquivSobolevFlatModuli_symm :
    Continuous (flatModuliEquivSobolevFlatModuli hβ hΘ A B C hs ht).symm := by
  have := ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace I₀ M
  have := ModelWithCorners.semilocallySimplyConnectedSpace I₀ M
  obtain ⟨b₀⟩ := PathConnectedSpace.nonempty (X := M)
  obtain ⟨y₀, hy₀⟩ := ManifoldTotalSpace.proj_surjective (F := G) (E := P) b₀
  refine (isOpenEmbedding_flatModuliHolonomy hβ hy₀).isInducing.continuous_iff.2 ?_
  refine isQuotientMap_quotient_mk'.continuous_iff.2 ?_
  refine continuous_of_forall_exists_smul_mem (Γ := sobolevGaugeGroup hΘ A B hs) (fun g a ↦ ?_)
    (continuousOn_flatModuliHolonomy_symm_mk hβ hΘ A B C hs ht hy₀) fun a U hU ↦ ?_
  · exact congrArg (fun c ↦ flatModuliHolonomy I₀ IG hβ y₀ hy₀
      ((flatModuliEquivSobolevFlatModuli hβ hΘ A B C hs ht).symm c)) (Quotient.sound' ⟨g, rfl⟩)
  · obtain ⟨g, hg, α, hα⟩ := exists_smul_eq_weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht a hU
    exact ⟨g, hg, α, hα⟩

/-- **The moduli spaces of smooth and of Sobolev flat connections are homeomorphic.** Let `P` be a
principal `G`-bundle over a compact connected manifold `M`, with an `Ad`-invariant inner product on
the Lie algebra of `G`, and `dim M < 2 s`. Then smooth flat connections modulo smooth gauge
transformations, with the quotient of the weak Whitney topology, are homeomorphic to weakly flat
connections of class `H^s` modulo gauge transformations of class `H^(s + 1)`, with the quotient of
the `H^s` topology. -/
def flatModuliHomeomorphSobolevFlatModuli :
    flatModuli G P I₀ IG hβ ≃ₜ sobolevFlatModuli hβ hΘ A B C hs ht where
  toEquiv := flatModuliEquivSobolevFlatModuli hβ hΘ A B C hs ht
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.2 <|
    (continuous_quotient_mk'.comp
      (continuous_weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht)).congr fun α ↦
        (flatModuliEquivSobolevFlatModuli_mk hβ hΘ A B C hs ht α).symm
  continuous_invFun := continuous_flatModuliEquivSobolevFlatModuli_symm hβ hΘ A B C hs ht

/-- The underlying equivalence of `flatModuliHomeomorphSobolevFlatModuli` is
`flatModuliEquivSobolevFlatModuli`. -/
@[simp]
theorem flatModuliHomeomorphSobolevFlatModuli_toEquiv :
    (flatModuliHomeomorphSobolevFlatModuli hβ hΘ A B C hs ht).toEquiv =
      flatModuliEquivSobolevFlatModuli hβ hΘ A B C hs ht :=
  (rfl)

/-- The homeomorphism sends the class of `α` to the Sobolev class of `α`. -/
@[simp]
theorem flatModuliHomeomorphSobolevFlatModuli_mk (α : flatConnectionForms G P I₀ IG hβ) :
    flatModuliHomeomorphSobolevFlatModuli hβ hΘ A B C hs ht (Quotient.mk'' α) =
      Quotient.mk'' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α) :=
  flatModuliEquivSobolevFlatModuli_mk hβ hΘ A B C hs ht α

/-- The inverse homeomorphism sends the Sobolev class of a smooth flat connection `α` to the class
of `α`. -/
@[simp]
theorem flatModuliHomeomorphSobolevFlatModuli_symm_mk (α : flatConnectionForms G P I₀ IG hβ) :
    (flatModuliHomeomorphSobolevFlatModuli hβ hΘ A B C hs ht).symm
        (Quotient.mk'' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α)) = Quotient.mk'' α :=
  flatModuliEquivSobolevFlatModuli_symm_mk hβ hΘ A B C hs ht α

/-! ### The holonomy of weakly flat connections -/

variable [ContinuousMul G] [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
  {b₀ : M} (y₀ : ManifoldTotalSpace G P) (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀)

/-- **The moduli space of weakly flat Sobolev connections is homeomorphic to the representation
locus** of `P`, the classes of representations of `π₁(M, b₀)` whose flat bundle is isomorphic to
`P`, over a compact connected manifold `M`: the class of a smooth flat connection is sent to the
conjugacy class of its holonomy representation. All weakly flat connections are included, also the
reducible ones. -/
def sobolevFlatModuliHolonomyHomeomorph :
    sobolevFlatModuli hβ hΘ A B C hs ht ≃ₜ representationLocus G P I₀ IG b₀ :=
  (flatModuliHomeomorphSobolevFlatModuli hβ hΘ A B C hs ht).symm.trans
    (flatModuliHolonomyHomeomorph I₀ IG hβ y₀ hy₀)

/-- The homeomorphism onto the representation locus sends the Sobolev class of a smooth flat
connection to the conjugacy class of its holonomy representation. -/
@[simp]
theorem coe_sobolevFlatModuliHolonomyHomeomorph_mk (α : flatConnectionForms G P I₀ IG hβ) :
    (sobolevFlatModuliHolonomyHomeomorph hβ hΘ A B C hs ht y₀ hy₀
      (Quotient.mk'' (weaklyFlatConnectionsOfSmooth hβ hΘ A B C hs ht α)) :
        MonoidHom.ConjugacyClass (FundamentalGroup M b₀) G) =
      (flatHolonomy hβ y₀ hy₀ α).conjugacyClass :=
  (coe_flatModuliHolonomyHomeomorph_apply hβ hy₀ _).trans <|
    (congrArg (flatModuliHolonomy I₀ IG hβ y₀ hy₀)
      (flatModuliHomeomorphSobolevFlatModuli_symm_mk hβ hΘ A B C hs ht α)).trans
        (flatModuliHolonomy_mk hβ hy₀ α)

end TauCeti.AssociatedBundle
