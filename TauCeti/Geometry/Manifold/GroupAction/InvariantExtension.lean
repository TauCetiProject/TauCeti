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
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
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

The same averages give invariant smooth cutoffs: a compact subset `C` of an invariant open set `W`
has an invariant smooth function `M → [0, 1]` equal to `1` near `C` with topological support in `W`
(`IsCompact.exists_contMDiff_one_nhds_tsupport_subset_of_properSMul`). So a map which is `C^k` and
invariant on an invariant open set agrees near any compact subset with an invariant `C^k` map on
all of `M` (`ContMDiffOn.exists_contMDiff_smul_invariant_eventuallyEq`). Here `M` need not be
σ-compact.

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

/-! ### Invariant cutoffs and extension from invariant open sets -/

variable [IsTopologicalGroup G]

omit [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] in
variable (J IG) in
include IG in
/-- A nonempty compact subset `C` of an invariant open set `W` has an invariant smooth function
which is positive on `C` and vanishes off `W`: an orbit average of an ordinary cutoff. -/
private theorem exists_contMDiff_smul_invariant_pos {C W : Set M} (hC : IsCompact C)
    (hC₀ : C.Nonempty) (hW : IsOpen W) (hCW : C ⊆ W) (hWG : ∀ (a : G), ∀ x ∈ W, a • x ∈ W) :
    ∃ D : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ D ∧ (∀ (a : G) x, D (a • x) = D x) ∧ (∀ x ∈ C, 0 < D x) ∧
      ∀ x, D x ≠ 0 → x ∈ W := by
  obtain ⟨x₀, -⟩ := hC₀
  have : T1Space G := IG.t1Space G
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional J
  -- The orbit map of a point is proper, so `G` is locally compact.
  have : LocallyCompactSpace G := by
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x₀
    have hx := ProperSMul.isProperMap_smul_const (G := G) x₀
    exact (hx.isCompact_preimage hK).locallyCompactSpace_of_mem_nhds_of_group
      (hx.continuous.continuousAt.preimage_mem_nhds (by simpa using hKx) : _ ∈ 𝓝 (1 : G))
  borelize G
  -- The orbit averages `D` of an ordinary cutoff `ρ`, against a right Haar measure `ν`.
  obtain ⟨ρ, hρs, hρ1, hρc, hρW, hρI⟩ := hC.exists_contMDiff_one_nhds_tsupport_subset J hW hCW
  have hρL ⦃L : Set (orbitRel.Quotient G M)⦄ (hL : IsCompact L) :
      IsCompact (tsupport ρ ∩ Quotient.mk (orbitRel G M) ⁻¹' L) :=
    hρc.isCompact.inter_right (hL.isClosed.preimage continuous_quotient_mk')
  set ν : Measure G := (Measure.haar : Measure G).inv
  set D : M → ℝ := fun x ↦ ∫ a, ρ (a • x) ∂ν
  have hD : ContMDiff J 𝓘(ℝ) ∞ D := by
    simpa [D] using contMDiff_integral_smul_smul (IG := IG) (k := ⊤) ν hρs hρL
      (contMDiff_const (c := (1 : ℝ)))
  have hDG (b : G) (x : M) : D (b • x) = D x := by
    simpa only [D, smul_smul] using integral_mul_right_eq_self (μ := ν) (fun a ↦ ρ (a • x)) b
  have hDpos : ∀ x ∈ C, 0 < D x := fun x hx ↦ by
    obtain ⟨K, hK, hKx⟩ := ProperSMul.exists_isCompact_eventually_forall_notMem_eq_zero hρL x
    refine (hρs.continuous.comp (continuous_id.smul continuous_const))
      |>.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1)
        (HasCompactSupport.intro hK hKx.self_of_nhds) (fun a ↦ (hρI _).1) ?_
    simp [hρ1.self_of_nhdsSet x hx]
  refine ⟨D, hD, hDG, hDpos, fun x hx ↦ ?_⟩
  -- Where `D` is not zero, `ρ` is not zero at some translate, which lies in `W`.
  obtain ⟨a, ha⟩ : ∃ a : G, ρ (a • x) ≠ 0 := by
    by_contra! h0
    exact hx (by simp [D, h0])
  simpa using hWG a⁻¹ _ (hρW (subset_tsupport ρ ha))

omit [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] in
variable (J IG) in
include IG in
/-- **Invariant smooth cutoffs for proper actions.** Let a topological group, itself a smooth
manifold, act smoothly and properly on a finite-dimensional manifold `M`. If `C` is a compact subset
of an invariant open set `W`, there is an invariant smooth function `χ : M → [0, 1]` equal to `1` on
a neighbourhood of `C` whose topological support lies in `W`. The support is in general not compact,
since it is invariant. -/
theorem _root_.IsCompact.exists_contMDiff_one_nhds_tsupport_subset_of_properSMul {C W : Set M}
    (hC : IsCompact C) (hW : IsOpen W) (hCW : C ⊆ W) (hWG : ∀ (a : G), ∀ x ∈ W, a • x ∈ W) :
    ∃ χ : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ χ ∧ (∀ᶠ x in 𝓝ˢ C, χ x = 1) ∧ tsupport χ ⊆ W ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ ∀ (a : G) x, χ (a • x) = χ x := by
  obtain rfl | hC₀ := C.eq_empty_or_nonempty
  · exact ⟨0, contMDiff_const, by simp, by simp, by simp, by simp⟩
  obtain ⟨D, hD, hDG, hDpos, hDW⟩ := exists_contMDiff_smul_invariant_pos J IG hC hC₀ hW hCW hWG
  -- `D` is bounded below by some `ε > 0` on `C`; cut it off between `ε / 3` and `2 ε / 3`.
  obtain ⟨ε, hε, hCε⟩ := hC.exists_forall_le' hD.continuous.continuousOn hDpos
  have hχD {x : M} (hx : Real.smoothTransition (3 / ε * D x - 1) ≠ 0) : ε / 3 ≤ D x := by
    by_contra! hlt
    refine hx (Real.smoothTransition.zero_of_nonpos ?_)
    rw [sub_nonpos, div_mul_eq_mul_div, div_le_one hε]
    linarith
  refine ⟨fun x ↦ Real.smoothTransition (3 / ε * D x - 1),
    (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp
      ((contMDiff_const.mul hD).sub contMDiff_const),
    ?_, fun x hx ↦ ?_, fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun a x ↦ by simp only [hDG]⟩
  · have hC' : ∀ᶠ x in 𝓝ˢ C, 2 * ε / 3 < D x :=
      (isOpen_lt continuous_const hD.continuous).mem_nhdsSet.2 fun x hx ↦
        lt_of_lt_of_le (by linarith) (hCε x hx)
    filter_upwards [hC'] with x hx
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith
  · have hxD : ε / 3 ≤ D x :=
      closure_minimal (fun y hy ↦ hχD hy) (isClosed_le continuous_const hD.continuous) hx
    exact hDW x (by linarith : 0 < D x).ne'

omit [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] in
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
  refine ⟨fun x ↦ χ x • f x, contMDiff_of_tsupport fun x hx ↦ ?_, fun a x ↦ ?_,
    hχ1.mono fun x hx ↦ by simp [hx]⟩
  · exact (hχ.of_le (mod_cast le_top)).contMDiffAt.smul
      (hf.contMDiffAt (hU.mem_nhds (hχU (tsupport_smul_subset_left _ _ hx))))
  · by_cases hx : x ∈ U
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
