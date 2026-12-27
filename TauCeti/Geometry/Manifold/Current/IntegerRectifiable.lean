/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
public import TauCeti.Geometry.Manifold.Current.Chart.Pullback
public import TauCeti.Geometry.Manifold.Current.Euclidean
public import TauCeti.Geometry.Manifold.Current.Mass
import TauCeti.Analysis.Distribution.Rectifiable.Integer.Local
import TauCeti.Analysis.Distribution.Rectifiable.Integer.Pushforward
import TauCeti.Geometry.Manifold.Current.Chart.Change
import TauCeti.Geometry.Manifold.Current.Mass.Chart

/-!
# Integer-rectifiable currents on a manifold

A `k`-current `T` on a manifold `M` without boundary is *integer-rectifiable* if its expression
`Current.toChart x T` in the preferred chart at every point `x` is an integer-rectifiable current on
the target of the chart (`TauCeti.Current.IsIntegerRectifiable`), that is, integration of forms over
a countably `k`-rectifiable set with an integer multiplicity, locally integrable for the
`k`-dimensional Hausdorff measure, and a measurable orientation of its approximate tangent planes.

The notion does not depend on the charts. It is enough that every point has a neighbourhood on which
the expression of `T` in some preferred chart is integer-rectifiable
(`TauCeti.Current.isIntegerRectifiable_iff_forall_exists`), since pushing forward along the
transition maps preserves integer rectifiability. The inner product of the model space `E` only
serves to normalize the Hausdorff measures of the charts; no Riemannian metric is used. For any
continuous Riemannian metric an integer-rectifiable current has locally finite mass
(`TauCeti.Current.IsIntegerRectifiable.hasLocallyFiniteMass`).

On a nonempty open subset of `E` the notion agrees with `Distribution.IsIntegerRectifiable`
(`TauCeti.Current.isIntegerRectifiable_euclideanEquiv_iff`).

## Main declarations

* `TauCeti.Current.IsIntegerRectifiable`: integer-rectifiable currents on a manifold.
* `TauCeti.Current.isIntegerRectifiable_iff_forall_exists`: the local characterization in any
  charts.
* `TauCeti.Current.isIntegerRectifiable_of_dsupport_subset_source`: a current supported in the
  source of one chart is integer-rectifiable if its expression in this chart is.
* `TauCeti.Current.integerRectifiableCurrents`: the additive group they form.
* `TauCeti.Current.isIntegerRectifiable_euclideanEquiv_iff`: agreement with the Euclidean notion.
* `TauCeti.Current.IsIntegerRectifiable.hasLocallyFiniteMass`: local finiteness of the mass.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.28 (rectifiable currents) and §4.1.24 (locally
  rectifiable currents).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §3 (integer multiplicity
  currents).
-/

public section

open Bundle Filter Set TopologicalSpace
open scoped Manifold ContDiff Distributions ENNReal Topology

namespace TauCeti.Current

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

local notation "A" => (E [⋀^Fin k]→L[ℝ] ℝ)

/-- A current on a manifold without boundary is **integer-rectifiable** if its expression in the
preferred chart at every point is. By `TauCeti.Current.isIntegerRectifiable_iff_forall_exists` this
can be checked locally, in any preferred charts. -/
def IsIntegerRectifiable (T : Current I M k) : Prop :=
  ∀ x : M, Distribution.IsIntegerRectifiable (toChart x T)

/-- Unfolds `TauCeti.Current.IsIntegerRectifiable`. -/
theorem isIntegerRectifiable_iff {T : Current I M k} :
    IsIntegerRectifiable T ↔ ∀ x : M, Distribution.IsIntegerRectifiable (toChart x T) :=
  Iff.rfl

/-- The expression of an integer-rectifiable current in a preferred chart is integer-rectifiable. -/
theorem IsIntegerRectifiable.toChart {T : Current I M k} (hT : IsIntegerRectifiable T) (x : M) :
    Distribution.IsIntegerRectifiable (Current.toChart x T) :=
  hT x

section Local

variable {T : Current I M k}

/-- If the expression of a current in the chart at `x` is integer-rectifiable on an open set, then
in the chart at `y` it is so on the part of the corresponding open set seen by this chart. -/
private theorem exists_isIntegerRectifiable_comp_monoCLM {x y : M} {Ω : Opens E}
    (hΩ : Ω ≤ extChartTargetOpens I x)
    (hT : Distribution.IsIntegerRectifiable
      (Current.toChart x T ∘L (TestFunction.monoCLM ℝ : 𝓓(Ω, A) →L[ℝ] _)))
    {z : E} (hz : z ∈ extChartTargetOpens I y)
    (hzΩ : (extChartAt I y).symm z ∈ (extChartAt I x).symm '' Ω) :
    ∃ W : Opens E, z ∈ W ∧ W ≤ extChartTargetOpens I y ∧ Distribution.IsIntegerRectifiable
      (Current.toChart y T ∘L (TestFunction.monoCLM ℝ : 𝓓(W, A) →L[ℝ] _)) := by
  have hΩx : (Ω : Set E) ⊆ (extChartAt I x).target := fun w hw ↦ mem_extChartTargetOpens.1 (hΩ hw)
  -- `O` is the common part of the manifold; `U` and `W` are its images in the two charts.
  let O : Set M := (extChartAt I x).symm '' Ω ∩ (extChartAt I y).source
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ (isOpen_extChartAt_source y)
    rw [(extChartAt I x).symm_image_eq_source_inter_preimage hΩx]
    exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) Ω.isOpen
  let c (p : M) : Opens E := ⟨(extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' O,
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hO⟩
  have hc (p : M) : c p ≤ extChartTargetOpens I p := fun w hw ↦ mem_extChartTargetOpens.2 hw.1
  have himage (p : M) (hp : O ⊆ (extChartAt I p).source) : (extChartAt I p).symm '' c p = O := by
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw.2
    · intro hq
      have hq' := (extChartAt I p).left_inv (hp hq)
      exact ⟨extChartAt I p q, ⟨(extChartAt I p).map_source (hp hq), by
        rwa [mem_preimage, hq']⟩, hq'⟩
  have hOx : O ⊆ (extChartAt I x).source := by
    rintro _ ⟨⟨w, hw, rfl⟩, -⟩
    exact (extChartAt I x).map_target (hΩx hw)
  have hcΩ : c x ≤ Ω := by
    rintro w ⟨hw, ⟨u, hu, huw⟩, -⟩
    rwa [← (extChartAt I x).symm.injOn (hΩx hu) hw huw]
  refine ⟨c y, ⟨mem_extChartTargetOpens.1 hz, hzΩ,
    (extChartAt I y).map_target (mem_extChartTargetOpens.1 hz)⟩, hc y, ?_⟩
  rw [toChart_comp_monoCLM_eq_comp_pullbackCLM T (hc x) (hc y)
    ((himage x hOx).trans (himage y inter_subset_right).symm)]
  refine Distribution.IsIntegerRectifiable.comp_pullbackCLM ?_
  have heq : Current.toChart x T ∘L (TestFunction.monoCLM ℝ : 𝓓(c x, A) →L[ℝ] _) =
      (Current.toChart x T ∘L (TestFunction.monoCLM ℝ : 𝓓(Ω, A) →L[ℝ] _)) ∘L
        (TestFunction.monoCLM ℝ : 𝓓(c x, A) →L[ℝ] _) := by
    ext φ
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    ext w : 1
    simp [TestFunction.monoCLM_apply, hcΩ, hΩ, hc x]
  rw [heq]
  exact hT.comp_monoCLM hcΩ

/-- **Integer rectifiability is local and independent of the charts.** A current is
integer-rectifiable exactly when every point of the manifold corresponds, in some preferred chart,
to a point of an open set on which the expression of the current is integer-rectifiable. -/
theorem isIntegerRectifiable_iff_forall_exists :
    IsIntegerRectifiable T ↔ ∀ p : M, ∃ (x : M) (Ω : Opens E), Ω ≤ extChartTargetOpens I x ∧
      p ∈ (extChartAt I x).symm '' Ω ∧ Distribution.IsIntegerRectifiable
        (Current.toChart x T ∘L (TestFunction.monoCLM ℝ : 𝓓(Ω, A) →L[ℝ] _)) := by
  refine ⟨fun hT p ↦ ⟨p, extChartTargetOpens I p, le_rfl, ?_, (hT p).comp_monoCLM le_rfl⟩,
    fun h y ↦ .of_forall_exists_comp_monoCLM fun z hz ↦ ?_⟩
  · exact ⟨extChartAt I p p, mem_extChartTargetOpens.2 (mem_extChartAt_target p),
      extChartAt_to_inv p⟩
  · obtain ⟨x, Ω, hΩ, hp, hT⟩ := h ((extChartAt I y).symm z)
    exact exists_isIntegerRectifiable_comp_monoCLM hΩ hT hz hp

/-- A current is integer-rectifiable if its expressions in a family of preferred charts covering
the manifold are. -/
theorem isIntegerRectifiable_of_forall_exists_mem_source
    (h : ∀ p : M, ∃ x : M, p ∈ (extChartAt I x).source ∧
      Distribution.IsIntegerRectifiable (Current.toChart x T)) : IsIntegerRectifiable T := by
  refine isIntegerRectifiable_iff_forall_exists.2 fun p ↦ ?_
  obtain ⟨x, hp, hx⟩ := h p
  exact ⟨x, extChartTargetOpens I x, le_rfl, ⟨extChartAt I x p,
    mem_extChartTargetOpens.2 ((extChartAt I x).map_source hp), (extChartAt I x).left_inv hp⟩,
    hx.comp_monoCLM le_rfl⟩

/-- A current supported in the source of the preferred chart at `x` is integer-rectifiable if its
expression in this chart is. -/
theorem isIntegerRectifiable_of_dsupport_subset_source {x : M}
    (hs : BundleTest.dsupport T ⊆ (extChartAt I x).source)
    (hT : Distribution.IsIntegerRectifiable (Current.toChart x T)) : IsIntegerRectifiable T := by
  refine isIntegerRectifiable_iff_forall_exists.2 fun p ↦ ?_
  by_cases hp : p ∈ (extChartAt I x).source
  · exact ⟨x, extChartTargetOpens I x, le_rfl, ⟨extChartAt I x p,
      mem_extChartTargetOpens.2 ((extChartAt I x).map_source hp), (extChartAt I x).left_inv hp⟩,
      hT.comp_monoCLM le_rfl⟩
  · -- Near a point off the chart source the current vanishes.
    obtain ⟨U, hU, hpU, hTU⟩ := BundleTest.notMem_dsupport_iff.1 fun h ↦ hp (hs h)
    let Ω : Opens E := ⟨(extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U,
      (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hU⟩
    have hΩ : Ω ≤ extChartTargetOpens I p := fun w hw ↦ mem_extChartTargetOpens.2 hw.1
    refine ⟨p, Ω, hΩ, ⟨extChartAt I p p, ⟨mem_extChartAt_target p, ?_⟩, extChartAt_to_inv p⟩, ?_⟩
    · rwa [mem_preimage, extChartAt_to_inv]
    · rw [toChart_comp_monoCLM_eq_zero hΩ
        (hTU.mono (image_subset_iff.2 fun w hw ↦ hw.2))]
      exact Distribution.isIntegerRectifiable_zero

end Local

section Group

variable {T S : Current I M k}

/-- The zero current is integer-rectifiable. -/
@[simp]
theorem isIntegerRectifiable_zero : IsIntegerRectifiable (0 : Current I M k) := fun x ↦ by
  have h : Current.toChart x (0 : Current I M k) = 0 := by
    ext φ
    simp
  exact h ▸ Distribution.isIntegerRectifiable_zero

/-- The sum of two integer-rectifiable currents is integer-rectifiable. -/
theorem IsIntegerRectifiable.add (hT : IsIntegerRectifiable T) (hS : IsIntegerRectifiable S) :
    IsIntegerRectifiable (T + S) := fun x ↦ by
  have h : Current.toChart x (T + S) = Current.toChart x T + Current.toChart x S := by
    ext φ
    simp
  exact h ▸ (hT x).add (hS x)

/-- The opposite of an integer-rectifiable current is integer-rectifiable. -/
theorem IsIntegerRectifiable.neg (hT : IsIntegerRectifiable T) : IsIntegerRectifiable (-T) :=
  fun x ↦ by
    have h : Current.toChart x (-T) = -Current.toChart x T := by
      ext φ
      simp
    exact h ▸ (hT x).neg

variable (I M k) in
/-- The **integer-rectifiable currents** of degree `k` on `M`, an additive subgroup of the
`k`-currents (`TauCeti.Current.IsIntegerRectifiable`). -/
def integerRectifiableCurrents : AddSubgroup (Current I M k) where
  carrier := {T | IsIntegerRectifiable T}
  zero_mem' := isIntegerRectifiable_zero
  add_mem' := IsIntegerRectifiable.add
  neg_mem' := IsIntegerRectifiable.neg

/-- Membership in `TauCeti.Current.integerRectifiableCurrents`. -/
@[simp]
theorem mem_integerRectifiableCurrents :
    T ∈ integerRectifiableCurrents I M k ↔ IsIntegerRectifiable T :=
  Iff.rfl

/-- The difference of two integer-rectifiable currents is integer-rectifiable. -/
theorem IsIntegerRectifiable.sub (hT : IsIntegerRectifiable T) (hS : IsIntegerRectifiable S) :
    IsIntegerRectifiable (T - S) :=
  (integerRectifiableCurrents I M k).sub_mem hT hS

/-- An integer multiple of an integer-rectifiable current is integer-rectifiable. -/
theorem IsIntegerRectifiable.zsmul (hT : IsIntegerRectifiable T) (m : ℤ) :
    IsIntegerRectifiable (m • T) :=
  (integerRectifiableCurrents I M k).zsmul_mem hT m

/-- A finite sum of integer-rectifiable currents is integer-rectifiable. -/
theorem IsIntegerRectifiable.sum {ι : Type*} {s : Finset ι} {T : ι → Current I M k}
    (hT : ∀ i ∈ s, IsIntegerRectifiable (T i)) : IsIntegerRectifiable (∑ i ∈ s, T i) :=
  (integerRectifiableCurrents I M k).sum_mem hT

end Group

section Euclidean

variable (Ω : Opens E) [Nonempty Ω]

/-- **Agreement with the Euclidean notion.** On a nonempty open subset `Ω` of the model space, a
current is integer-rectifiable exactly when the Euclidean current on `Ω` it corresponds to is. -/
@[simp]
theorem isIntegerRectifiable_euclideanEquiv_iff (T : Current 𝓘(ℝ, E) Ω k) :
    Distribution.IsIntegerRectifiable (euclideanEquiv Ω k T) ↔ IsIntegerRectifiable T := by
  refine ⟨fun h ↦ isIntegerRectifiable_iff_forall_exists.2 fun p ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨p, Ω, (extChartTargetOpens_opens_model_space Ω p).ge, ⟨p, p.property, ?_⟩, ?_⟩
    · exact Ω.extChartAt_opens_model_space_symm_apply p p.property
    · rwa [toChart_comp_monoCLM_eq_euclideanEquiv]
  · obtain ⟨p⟩ := ‹Nonempty Ω›
    rw [← toChart_comp_monoCLM_eq_euclideanEquiv Ω T p]
    exact (h p).comp_monoCLM (extChartTargetOpens_opens_model_space Ω p).ge

end Euclidean

section Mass

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- An integer-rectifiable current on a manifold with a continuous Riemannian metric has locally
finite mass. -/
theorem IsIntegerRectifiable.hasLocallyFiniteMass {T : Current I M k}
    (hT : IsIntegerRectifiable T) : HasLocallyFiniteMass T :=
  hasLocallyFiniteMass_of_forall_toChart fun x ↦ (hT x).hasLocallyFiniteMass

end Mass

end TauCeti.Current
