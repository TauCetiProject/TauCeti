/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit
import TauCeti.Topology.Maps.Proper.LocallyCompact

/-!
# Invariant smooth cutoffs for proper group actions

Let a topological group `G`, itself a smooth manifold, act smoothly and properly on a manifold `M`
modelled on a finite-dimensional space. If `C` is a compact subset of an invariant open set `W`,
there is an invariant smooth function `χ : M → [0, 1]`, equal to `1` near `C`, with topological
support in `W` (`IsCompact.exists_contMDiff_one_nhds_tsupport_subset_of_properSMul`). Neither `G`
nor the support of `χ` need be compact, and `M` need not be σ-compact.

If `G` is compact and `M` is Hausdorff, the action is proper, and for an invariant compact subset
`K` of any open set `W` the cutoff can be chosen with compact support in `W`
(`IsCompact.exists_contMDiff_one_nhds_tsupport_subset_of_smul_mem`). For a linear action on a
vector space, such a cutoff around `0` keeps a linear image `χ v • A v` in a ball
(`TauCeti.exists_invariant_cutoff_smul_mem_ball`).

The cutoffs come from averages `x ↦ ∫ β (a • x) da` along the orbits, against a right-invariant
measure on `G`, of a smooth function `β` whose support meets the preimage of every compact set of
orbits in a compact set. Such averages are smooth (`TauCeti.contMDiff_integral_smul`, and
`TauCeti.contMDiff_integral_smul_smul` for averages of vector-valued maps weighted by `β`),
invariant (`TauCeti.integral_smul_smul_eq`), and, for `β ≥ 0`, positive at the points whose orbit
meets the set where `β` is nonzero (`TauCeti.integral_smul_pos`).

Invariant cutoffs localize equivariant constructions: a vector field built from invariant data
and cut off by an invariant function is again invariant, so its flow commutes with the action.
They also extend invariant maps from invariant open sets
(`ContMDiffOn.exists_contMDiff_smul_invariant_eventuallyEq`).

## References

* R. S. Palais, *On the existence of slices for actions of non-compact Lie groups*, Ann. of Math.
  73 (1961), 295–323, §1.4 and §4.2, for averaging over proper actions of noncompact groups.
-/

public section

open Set Filter MeasureTheory MulAction
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### Averages along the orbits of a proper action -/

section ProperAction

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

include IG in
/-- **Orbit averages are smooth.** For a smooth proper action, the average `x ↦ ∫ β (a • x) da`
along the orbits of a smooth function `β` whose support meets the preimage of every compact set of
orbits in a compact set is smooth. -/
theorem contMDiff_integral_smul {β : M → ℝ} (hβs : ContMDiff J 𝓘(ℝ) ∞ β)
    (hβ : ∀ ⦃L : Set (orbitRel.Quotient G M)⦄, IsCompact L →
      IsCompact (tsupport β ∩ Quotient.mk (orbitRel G M) ⁻¹' L)) :
    ContMDiff J 𝓘(ℝ) ∞ fun x ↦ ∫ a, β (a • x) ∂ν := by
  simpa using contMDiff_integral_smul_smul (IG := IG) (k := ⊤) ν hβs hβ
    (contMDiff_const (c := (1 : ℝ)))

end ProperAction

/-- **Orbit averages are invariant.** The average `x ↦ ∫ φ (a • x) da` of a map along the orbits of
a group action, against a right-invariant measure, is invariant. -/
theorem integral_smul_smul_eq {G M V : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MulAction G M] [NormedAddCommGroup V] [NormedSpace ℝ V] (ν : Measure G)
    [ν.IsMulRightInvariant] (φ : M → V) (b : G) (x : M) :
    ∫ a, φ (a • b • x) ∂ν = ∫ a, φ (a • x) ∂ν := by
  simpa only [smul_smul] using integral_mul_right_eq_self (μ := ν) (fun a ↦ φ (a • x)) b

/-- **Orbit averages are positive.** For a proper action, let `β ≥ 0` be continuous with support
meeting the preimage of every compact set of orbits in a compact set. The average `∫ β (a • x) da`
against a measure which is positive on nonempty open sets is positive if `β` is nonzero somewhere on
the orbit of `x`. -/
theorem integral_smul_pos {G M : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [TopologicalSpace M] [MulAction G M] [ProperSMul G M] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] {β : M → ℝ} (hβc : Continuous β)
    (hβ0 : ∀ x, 0 ≤ β x)
    (hβ : ∀ ⦃L : Set (orbitRel.Quotient G M)⦄, IsCompact L →
      IsCompact (tsupport β ∩ Quotient.mk (orbitRel G M) ⁻¹' L))
    {a : G} {x : M} (hx : β (a • x) ≠ 0) : 0 < ∫ a, β (a • x) ∂ν := by
  -- The orbit map of `x` is proper, so `b ↦ β (b • x)` vanishes off a compact set `K`.
  set K : Set G := (· • x) ⁻¹' (tsupport β ∩ Quotient.mk (orbitRel G M) ⁻¹' {Quotient.mk _ x})
  have hK : IsCompact K :=
    (ProperSMul.isProperMap_smul_const (G := G) x).isCompact_preimage (hβ isCompact_singleton)
  have hKx0 : ∀ b ∉ K, β (b • x) = 0 := fun b hb ↦ by
    by_contra h0
    exact hb ⟨subset_tsupport β h0, Quotient.sound ⟨b, rfl⟩⟩
  have hc : Continuous fun b : G ↦ β (b • x) := hβc.comp (continuous_id.smul continuous_const)
  -- The integrand is bounded and vanishes off `K`, so it is integrable.
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hint : Integrable (fun b : G ↦ β (b • x)) ν := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K)
      (Measure.integrableOn_of_bounded (M := max C 0) hK.measure_lt_top.ne
        hc.aestronglyMeasurable (.of_forall fun b ↦ ?_)) hKx0
    by_cases hb : b ∈ K
    · exact (hC b hb).trans (le_max_left _ _)
    · simp [hKx0 b hb]
  exact (integral_pos_iff_support_of_nonneg (fun b ↦ hβ0 _) hint).2
    (hc.isOpen_support.measure_pos ν ⟨a, hx⟩)

/-! ### Invariant cutoffs for proper actions -/

section ProperCutoff

variable {E' EG H' HG M G : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace H'] [TopologicalSpace HG]
  {J : ModelWithCorners ℝ E' H'} {IG : ModelWithCorners ℝ EG HG}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] [MulAction G M]
  [ContMDiffSMul IG J ∞ G M] [ProperSMul G M] [IsTopologicalGroup G]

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
  have : WeaklyLocallyCompactSpace G :=
    (ProperSMul.isProperMap_smul_const (G := G) x₀).weaklyLocallyCompactSpace
  borelize G
  -- Average an ordinary cutoff `ρ` along the orbits, against a right Haar measure `ν`.
  obtain ⟨ρ, hρs, hρ1, hρc, hρW, hρI⟩ := hC.exists_contMDiff_one_nhds_tsupport_subset J hW hCW
  have hρL ⦃L : Set (orbitRel.Quotient G M)⦄ (hL : IsCompact L) :
      IsCompact (tsupport ρ ∩ Quotient.mk (orbitRel G M) ⁻¹' L) :=
    hρc.isCompact.inter_right (hL.isClosed.preimage continuous_quotient_mk')
  set ν : Measure G := (Measure.haar : Measure G).inv
  refine ⟨fun x ↦ ∫ a, ρ (a • x) ∂ν, contMDiff_integral_smul (IG := IG) ν hρs hρL,
    integral_smul_smul_eq ν ρ, fun x hx ↦ integral_smul_pos ν hρs.continuous (fun x ↦ (hρI x).1)
      hρL (a := 1) (by simp [hρ1.self_of_nhdsSet x hx]), fun x hx ↦ ?_⟩
  -- Where the average is not zero, `ρ` is not zero at some translate, which lies in `W`.
  obtain ⟨a, ha⟩ : ∃ a : G, ρ (a • x) ≠ 0 := by
    by_contra! h0
    exact hx (by simp [h0])
  simpa using hWG a⁻¹ _ (hρW (subset_tsupport ρ ha))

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

end ProperCutoff

end TauCeti

/-! ### Invariant cutoffs for compact groups -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]
  [MulAction G M] [ContMDiffSMul IG I ∞ G M]

variable (I IG) in
include IG in
/-- **An invariant smooth cutoff around an invariant compact set.** If a compact group acts
smoothly on a Hausdorff manifold modelled on a finite-dimensional space, and `K` is an
invariant compact subset of an open set `W`, there is a smooth invariant function
`σ : M → [0, 1]` equal to `1` on a neighbourhood of `K` whose topological support is a compact
subset of `W`. -/
theorem IsCompact.exists_contMDiff_one_nhds_tsupport_subset_of_smul_mem {K W : Set M}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) (hKG : ∀ (a : G), ∀ x ∈ K, a • x ∈ K) :
    ∃ σ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ σ ∧ (∀ᶠ x in 𝓝ˢ K, σ x = 1) ∧ HasCompactSupport σ ∧
      tsupport σ ⊆ W ∧ (∀ x, σ x ∈ Icc 0 1) ∧ ∀ (a : G) x, σ (a • x) = σ x := by
  have := ContMDiffSMul.continuousSMul (I := IG) (I' := I) (G := G) (M := M) ∞
  have := TauCeti.properSMul_of_compactSpace G M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK hW hKW
  -- The points whose orbit lies in the interior of `L` form an invariant open set containing `K`.
  obtain ⟨σ, hσ, hσ1, hσL, hσI, hσG⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset_of_properSMul I IG
      (TauCeti.isOpen_setOf_forall_smul_mem (G := G) isOpen_interior)
      (fun x hx a ↦ hKL (hKG a x hx)) fun b x hx a ↦ by
        rw [smul_smul]
        exact hx (a * b)
  have hσL' : tsupport σ ⊆ L := fun x hx ↦ interior_subset (by simpa using hσL hx 1)
  exact ⟨σ, hσ, hσ1, hL.of_isClosed_subset (isClosed_tsupport σ) hσL', hσL'.trans hLW, hσI, hσG⟩

variable [DistribMulAction G E] [ContMDiffSMul IG 𝓘(ℝ, E) ∞ G E]

variable (IG) in
include IG in
/-- A smooth `G`-invariant cutoff `χ` on `E`, equal to `1` near `0`, which keeps `χ v • A v` in the
ball of radius `r` for a continuous linear map `A` out of `E`. -/
theorem TauCeti.exists_invariant_cutoff_smul_mem_ball {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (A : E →L[ℝ] W) {r : ℝ} (hr : 0 < r) :
    ∃ χ : E → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ ∧ (∀ᶠ v in 𝓝 0, χ v = 1) ∧
      (∀ (a : G) (v : E), χ (a • v) = χ v) ∧ ∀ v, χ v • A v ∈ Metric.ball (0 : W) r := by
  -- An invariant cutoff, equal to `1` near `0`, supported where `A v` lies in `ball 0 r`.
  obtain ⟨χ, hχ, hχ1, -, hχW, hχ01, hχG⟩ :=
    (isCompact_singleton (x := (0 : E))).exists_contMDiff_one_nhds_tsupport_subset_of_smul_mem
      𝓘(ℝ, E) IG (G := G) (W := A ⁻¹' Metric.ball 0 r)
      (A.continuous.isOpen_preimage _ Metric.isOpen_ball) (by simpa using hr) (by simp)
  refine ⟨χ, hχ, by rwa [← nhdsSet_singleton], hχG, fun v ↦ ?_⟩
  by_cases hv : χ v = 0
  · simp [hv, hr]
  have hv' : ‖A v‖ < r := mem_ball_zero_iff.1 (hχW (subset_tsupport _ hv))
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 v).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 v).2).trans_lt hv'
