/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.GroupAction.InvariantCutoff
import TauCeti.Geometry.Manifold.PartitionOfUnity.Cutoff
import TauCeti.MeasureTheory.Group.Orbit.Average
import TauCeti.Topology.Algebra.ProperAction.Orbit
import TauCeti.Topology.Maps.Proper.LocallyCompact

/-!
# Invariant extension of invariant functions for proper group actions

Let a topological group `G`, itself a smooth manifold, act smoothly and properly on a σ-compact
manifold `M` modelled on a finite-dimensional space (so `M` is Hausdorff), and let `i : S → M` be a
smooth embedding of a boundaryless manifold with closed `G`-invariant image. A vector-valued `C^k`
map `f` on `S` which is invariant in the sense that `f s' = f s` whenever `i s' = a • i s` extends
to a `G`-invariant `C^k` map on `M`
(`Manifold.IsSmoothEmbedding.exists_contMDiff_smul_invariant_comp_eq`). The group need not be
compact; a continuous action of a compact group on a Hausdorff space is proper
(`TauCeti.properSMul_of_compactSpace`).

The extension is an average of any `C^k` extension `F₀` of `f`
(`Manifold.IsSmoothEmbedding.exists_contMDiff_extension_of_isClosed_range`) along the orbits,
weighted by a *Bruhat function* of the action:

`F x = (∫ β (a • x) • F₀ (a • x) da) / ∫ β (a • x) da`,

integrated against a right Haar measure of `G`. Here `β ≥ 0` is a smooth function which is nonzero
somewhere on every orbit and whose support meets the preimage of each compact set of orbits in a
compact set (`TauCeti.exists_contMDiff_nonneg_isCompact_tsupport_inter_preimage`; the orbit space is
Hausdorff because the action is proper). Properness then makes `a ↦ β (a • x)` vanish outside a
fixed compact set of `G` for all `x` near a given point
(`ProperSMul.exists_isCompact_eventually_forall_notMem_eq_zero`), so both integrals are `C^k` by
differentiation under the integral sign (`TauCeti.contMDiff_integral_smul_smul`), and the
denominator is positive. Both are invariant by right invariance of the measure. On the image of `i`,
every translate `a • i s` is a point `i s'` at which `F₀` takes the value `f s`, so the numerator is
`f s` times the denominator.

Invariant maps also extend from invariant open sets, near compact subsets: a map which is `C^k` and
invariant on an invariant open set agrees near any compact subset with an invariant `C^k` map on
all of `M` (`ContMDiffOn.exists_contMDiff_smul_invariant_eventuallyEq`). Here `M` need not be
σ-compact. This uses the invariant smooth cutoffs of
`TauCeti.Geometry.Manifold.GroupAction.InvariantCutoff`
(`IsCompact.exists_contMDiff_one_nhds_tsupport_subset_of_properSMul`).

The extension from closed submanifolds is the step that identifies the smooth functions on a
quotient of an invariant closed submanifold, such as the reduced space of a regular level of a
momentum map, with restrictions of invariant smooth functions on the ambient manifold.

## References

* N. Bourbaki, *Integration II*, Chapter VII, §2, no. 4, for Bruhat functions of proper actions.
* R. S. Palais, *On the existence of slices for actions of non-compact Lie groups*, Ann. of Math.
  73 (1961), 295–323, §1.4 and §4.2, for averaging over proper actions of noncompact groups.
-/

public section

noncomputable section

open Set Filter MeasureTheory MulAction
open scoped Manifold ContDiff Topology Pointwise

namespace TauCeti

variable {E' EG V H' HG M G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ∞}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace H'] [TopologicalSpace HG]
  {J : ModelWithCorners ℝ E' H'} {IG : ModelWithCorners ℝ EG HG}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] [MulAction G M]
  [ContMDiffSMul IG J ∞ G M] [ProperSMul G M] [IsTopologicalGroup G]

variable (IG) in
include IG in
/-- **Invariant functions on invariant open sets extend from neighbourhoods of compact sets.** Let a
topological group, itself a smooth manifold, act smoothly and properly on a finite-dimensional
manifold `M`, let `C` be a compact subset of an invariant open set `U`, and let `f` be `C^k` and
invariant on `U`. Then some invariant `C^k` map on all of `M` agrees with `f` on a neighbourhood of
`C`. -/
theorem _root_.ContMDiffOn.exists_contMDiff_smul_invariant_eventuallyEq {C U : Set M}
    {f : M → V} (hf : ContMDiffOn J 𝓘(ℝ, V) k f U) (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) (hUG : ∀ (a : G), ∀ x ∈ U, a • x ∈ U)
    (hfG : ∀ (a : G), ∀ x ∈ U, f (a • x) = f x) :
    ∃ F : M → V, ContMDiff J 𝓘(ℝ, V) k F ∧ (∀ (a : G) x, F (a • x) = F x) ∧ F =ᶠ[𝓝ˢ C] f := by
  obtain ⟨χ, hχ, hχ1, hχU, -, hχG⟩ :=
    hC.exists_contMDiff_one_nhds_tsupport_subset_of_properSMul J IG hU hCU hUG
  refine ⟨fun x ↦ χ x • f x,
    hf.contMDiff_smul_of_tsupport_subset hU (hχ.of_le (mod_cast le_top)).contMDiffOn hχU,
    fun a x ↦ ?_, hχ1.mono fun x hx ↦ by simp [hx]⟩
  by_cases hx : x ∈ U
  · simp only [hχG, hfG a x hx]
  · have hx0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχU h)
    simp only [hχG, hx0, zero_smul]

end TauCeti

namespace Manifold.IsSmoothEmbedding

variable {E E' EG V H H' HG S M G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ∞}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace HG]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {IG : ModelWithCorners ℝ EG HG}
  [TopologicalSpace S] [ChartedSpace H S] [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] [MulAction G M]
  [ContMDiffSMul IG J ∞ G M] [ProperSMul G M]

variable [CompleteSpace V] [SigmaCompactSpace M] [IsTopologicalGroup G]

variable (IG) in
include IG in
/-- **Invariant functions on an invariant closed submanifold extend invariantly.** Let a topological
group, itself a smooth manifold, act smoothly and properly on a σ-compact finite-dimensional
manifold, and let `i` be a smooth embedding whose image is closed and invariant: every translate `a
• i s` is a point `i s'` of the image. A `C^k` map `f` on the source with `f s' = f s` whenever `i
s' = a • i s` is the restriction `F ∘ i` of a `C^k` map `F` on the ambient manifold with `F (a • x)
= F x` for every `a` and `x`. -/
theorem exists_contMDiff_smul_invariant_comp_eq {i : S → M} (hi : IsSmoothEmbedding I J k i)
    (hclosed : IsClosed (range i)) (hiG : ∀ (a : G) (s : S), a • i s ∈ range i) {f : S → V}
    (hf : ContMDiff I 𝓘(ℝ, V) k f) (hfG : ∀ (a : G) (s s' : S), i s' = a • i s → f s' = f s) :
    ∃ F : M → V, ContMDiff J 𝓘(ℝ, V) k F ∧ (∀ (a : G) x, F (a • x) = F x) ∧ F ∘ i = f := by
  obtain _ | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty M
  · exact ⟨0, contMDiff_const, by simp, funext fun s ↦ isEmptyElim (i s)⟩
  have : T1Space G := IG.t1Space G
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional J
  -- The orbit map of a point is proper, so `G` is locally compact.
  have : WeaklyLocallyCompactSpace G :=
    (ProperSMul.isProperMap_smul_const (G := G) x₀).weaklyLocallyCompactSpace
  borelize G
  obtain ⟨F₀, hF₀, hF₀i⟩ := hi.exists_contMDiff_extension_of_isClosed_range hclosed hf
  -- A Bruhat function `β` of the action: nonnegative, nonzero somewhere on every orbit, with
  -- support meeting the preimage of each compact set of orbits in a compact set.
  obtain ⟨β, hβs, hβ0, hβK, hβpos⟩ :=
    TauCeti.exists_contMDiff_nonneg_isCompact_tsupport_inter_preimage J
      (π := Quotient.mk (orbitRel G M)) isOpenQuotientMap_quotientMk
  -- Average against a right Haar measure `ν`.
  set ν : Measure G := (Measure.haar : Measure G).inv
  set D : M → ℝ := fun x ↦ ∫ a, β (a • x) ∂ν
  have hβk : ContMDiff J 𝓘(ℝ) k β := hβs.of_le (mod_cast le_top)
  have hD : ContMDiff J 𝓘(ℝ) k D := TauCeti.contMDiff_integral_smul (IG := IG) ν hβk hβK
  have hDpos (x : M) : 0 < D x := by
    obtain ⟨z, hz, hβz⟩ := hβpos x
    obtain ⟨a, rfl⟩ : z ∈ orbit G x := Quotient.exact hz
    exact TauCeti.integral_smul_pos ν hβs.continuous hβ0 hβK hβz
  refine ⟨fun x ↦ (D x)⁻¹ • ∫ a, β (a • x) • F₀ (a • x) ∂ν,
    (hD.inv₀ fun x ↦ (hDpos x).ne').smul
      (TauCeti.contMDiff_integral_smul_smul (IG := IG) ν hβk hβK hF₀),
    fun b x ↦ ?_, funext fun s ↦ ?_⟩
  · -- Right invariance of the Haar measure `ν`.
    simp only [D, TauCeti.integral_smul_smul_eq ν β b x,
      TauCeti.integral_smul_smul_eq ν (fun y ↦ β y • F₀ y) b x]
  · -- Every translate of `i s` is a point `i s'` of the image, where `F₀` takes the value `f s`.
    have hconst : ∀ a : G, F₀ (a • i s) = f s := fun a ↦ by
      obtain ⟨s', hs'⟩ := hiG a s
      rw [← hs', ← Function.comp_apply (f := F₀), hF₀i, hfG a s s' hs']
    simp only [hconst, integral_smul_const, Function.comp_apply]
    exact inv_smul_smul₀ (hDpos (i s)).ne' (f s)

end Manifold.IsSmoothEmbedding
