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
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Cutoff
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Invariant extension of invariant functions for proper group actions

Let a Hausdorff group `G`, itself a smooth manifold modelled on a finite-dimensional space, act
smoothly and properly on a σ-compact manifold `M` modelled on a finite-dimensional space (so `M`
is Hausdorff), and let `i : S → M` be a smooth embedding of a boundaryless manifold with closed
`G`-invariant image. A vector-valued `C^k` map `f` on `S` which is invariant in the sense that
`f s' = f s` whenever `i s' = a • i s` extends to a `G`-invariant `C^k` map on `M`
(`Manifold.IsSmoothEmbedding.exists_contMDiff_smul_invariant_comp_eq`). The group need not be
compact; a continuous action of a compact group on a Hausdorff space is proper
(`TauCeti.properSMul_of_compactSpace`).

The extension is an average of any `C^k` extension `F₀` of `f`
(`Manifold.IsSmoothEmbedding.exists_contMDiff_extension_of_isClosed_range`) along the orbits,
weighted by a *Bruhat function* of the action:

`F x = (∫ β (a • x) • F₀ (a • x) da) / ∫ β (a • x) da`,

integrated against a right Haar measure of `G`. Here `β ≥ 0` is a smooth function which is
nonzero somewhere on every orbit and whose support meets the preimage of each compact set of
orbits in a compact set (`TauCeti.exists_contMDiff_nonneg_isCompact_tsupport_inter_preimage`;
the orbit space is Hausdorff because the action is proper). Properness then makes
`a ↦ β (a • x)` vanish outside a fixed compact set of `G` for all `x` near a given point
(`ProperSMul.exists_isCompact_eventually_forall_notMem_eq_zero`), so both integrals are `C^k` by
differentiation under the integral sign (`TauCeti.contMDiff_integral_smul_smul`, through
`IsCompact.contMDiffAt_parametric_integral`), and the denominator is positive. Both are
invariant by right invariance of the measure. On the image of `i`, every translate `a • i s` is a
point `i s'` at which `F₀` takes the value `f s`, so the numerator is `f s` times the
denominator.

This is the step that identifies the smooth functions on a quotient of an invariant closed
submanifold, such as the reduced space of a regular level of a moment map, with restrictions of
invariant smooth functions on the ambient manifold.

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
  [ContMDiffSMul IG J ∞ G M] [ProperSMul G M]
  [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G)
  [IsFiniteMeasureOnCompacts ν]

include IG in
/-- **Bruhat-weighted orbit averages are smooth.** For a smooth proper action, an average
`x ↦ ∫ β (a • x) • φ (a • x) da` of a `C^k` map `φ` along the orbits, weighted by a smooth `β` whose
support meets the preimage of every compact set of orbits in a compact set, is `C^k`. -/
theorem contMDiff_integral_smul_smul {β : M → ℝ} (hβs : ContMDiff J 𝓘(ℝ) ∞ β)
    (hβ : ∀ ⦃L : Set (orbitRel.Quotient G M)⦄, IsCompact L →
      IsCompact (tsupport β ∩ Quotient.mk (orbitRel G M) ⁻¹' L))
    {φ : M → V} (hφ : ContMDiff J 𝓘(ℝ, V) k φ) :
    ContMDiff J 𝓘(ℝ, V) k fun x ↦ ∫ a, β (a • x) • φ (a • x) ∂ν := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional J
  have hk : (k : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  have : IsManifold J k M := .of_le hk
  have : IsManifold IG k G := .of_le hk
  have hsmul : ContMDiff (J.prod IG) J ∞ fun p : M × G ↦ p.2 • p.1 :=
    (contMDiff_smul (I := IG) (I' := J)).comp (contMDiff_snd.prodMk contMDiff_fst)
  intro x₀
  obtain ⟨K, hK, hKx⟩ := ProperSMul.exists_isCompact_eventually_forall_notMem_eq_zero hβ x₀
  refine hK.contMDiffAt_parametric_integral hK.measure_lt_top.ne
    (fun a _ ↦ (((hβs.comp hsmul).of_le hk).smul (hφ.comp (hsmul.of_le hk))).contMDiffAt) ?_
  filter_upwards [hKx] with x hx a ha
  simp [hx a ha]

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

variable [CompleteSpace V] [FiniteDimensional ℝ EG] [SigmaCompactSpace M] [IsTopologicalGroup G]
  [T2Space G]

variable (IG) in
include IG in
/-- **Invariant functions on an invariant closed submanifold extend invariantly.** Let a Hausdorff
group, itself a manifold modelled on a finite-dimensional space, act smoothly and properly on a
σ-compact manifold, and let `i` be a smooth embedding whose image is closed and invariant: every
translate `a • i s` is a point `i s'` of the image. A `C^k` map `f` on the source with
`f s' = f s` whenever `i s' = a • i s` is the restriction `F ∘ i` of a `C^k` map `F` on the
ambient manifold with `F (a • x) = F x` for every `a` and `x`. -/
theorem exists_contMDiff_smul_invariant_comp_eq {i : S → M} (hi : IsSmoothEmbedding I J k i)
    (hclosed : IsClosed (range i)) (hiG : ∀ (a : G) (s : S), a • i s ∈ range i) {f : S → V}
    (hf : ContMDiff I 𝓘(ℝ, V) k f) (hfG : ∀ (a : G) (s s' : S), i s' = a • i s → f s' = f s) :
    ∃ F : M → V, ContMDiff J 𝓘(ℝ, V) k F ∧ (∀ (a : G) x, F (a • x) = F x) ∧ F ∘ i = f := by
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional J
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional IG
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
  have hD : ContMDiff J 𝓘(ℝ) k D := by
    simpa [D] using TauCeti.contMDiff_integral_smul_smul (IG := IG) ν hβs hβK
      (contMDiff_const (c := (1 : ℝ)))
  have hDpos (x : M) : 0 < D x := by
    obtain ⟨z, hz, hβz⟩ := hβpos x
    obtain ⟨a, rfl⟩ : z ∈ orbit G x := Quotient.exact hz
    obtain ⟨K, hK, hKx⟩ := ProperSMul.exists_isCompact_eventually_forall_notMem_eq_zero hβK x
    exact (hβs.continuous.comp (continuous_id.smul continuous_const))
      |>.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (HasCompactSupport.intro hK hKx.self_of_nhds) (fun a ↦ hβ0 _) hβz
  refine ⟨fun x ↦ (D x)⁻¹ • ∫ a, β (a • x) • F₀ (a • x) ∂ν,
    (hD.inv₀ fun x ↦ (hDpos x).ne').smul
      (TauCeti.contMDiff_integral_smul_smul (IG := IG) ν hβs hβK hF₀),
    fun b x ↦ ?_, funext fun s ↦ ?_⟩
  · -- Right invariance of the Haar measure `ν`.
    have hDb : D (b • x) = D x := by
      simpa only [D, smul_smul] using integral_mul_right_eq_self (μ := ν) (fun a ↦ β (a • x)) b
    simp only [hDb, smul_smul]
    rw [integral_mul_right_eq_self (μ := ν) (fun a ↦ β (a • x) • F₀ (a • x)) b]
  · -- Every translate of `i s` is a point `i s'` of the image, where `F₀` takes the value `f s`.
    have hconst : ∀ a : G, F₀ (a • i s) = f s := fun a ↦ by
      obtain ⟨s', hs'⟩ := hiG a s
      rw [← hs', ← Function.comp_apply (f := F₀), hF₀i, hfG a s s' hs']
    simp only [hconst, integral_smul_const, Function.comp_apply]
    exact inv_smul_smul₀ (hDpos (i s)).ne' (f s)

end Manifold.IsSmoothEmbedding
