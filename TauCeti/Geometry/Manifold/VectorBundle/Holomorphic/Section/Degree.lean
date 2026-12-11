/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.VectorBundle.PreferredChartReading
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.AntiCauchyRiemann
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Holomorphic

/-!
# The degree of a section with complex zeros

A local power factorization of a continuous section determines its local index for the
canonical complex orientations. On a compact Riemann surface the indices sum to the
Euler number of the line bundle. Continuous nonzero factors allow the theorem to apply to
sections expressed in smooth frames.

A holomorphic power `(z - c) ^ k` gives the index `k`
(`TauCeti.sectionIndex_eq_of_eventuallyEq_pow_mul`), and an antiholomorphic power
`conj (z - c) ^ k` the index `-k` (`TauCeti.sectionIndex_eq_neg_of_eventuallyEq_conj_pow_mul`).
So a section whose zeros are, up to continuous nonzero factors, holomorphic or antiholomorphic
powers has first Chern number the sum of the signed orders
(`TauCeti.evalFundamentalClass_firstChernClass_eq_sum_of_eventuallyEq_mul_pow_mul_conj_pow`).
The same holds for a line bundle with any one-dimensional model fibre, read on its determinant
line (`TauCeti.evalFundamentalClass_firstChernClass_eq_sum_of_eventuallyEq_smul`); this covers
the bundles reconstructed from rank-one coordinate cores, whose model fibre is `Fin 1 → ℂ`.
-/

public noncomputable section

open Bundle Module Set Filter Topology ComplexConjugate
open scoped Manifold ContDiff

namespace TauCeti

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ) 1 X]
  {L : X → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)] [∀ x, TopologicalSpace (L x)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance : VectorBundle ℝ ℂ L := VectorBundle.restrictScalars ℝ ℂ ℂ L

/-- A centered power of order `k` multiplied by a continuous nonzero factor has local
section index `k`, in the preferred complex charts of the surface and the line bundle. -/
theorem sectionIndex_eq_of_eventuallyEq_pow_mul
    {s : ∀ x, L x} (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
    (x : X) {k : ℕ} {g : ℂ → ℂ}
    (hg : ContinuousAt g (chartAt ℂ x x)) (hg₀ : g (chartAt ℂ x x) ≠ 0)
    (hfac : ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      preferredChartReading ℂ ℂ s x z = g z * (z - chartAt ℂ x x) ^ k) :
    (VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
        (VectorBundleOrientation.complex ℂ L)).sectionIndex
      Complex.finrank_real_complex (complexHomologicalOrientation X) hs x = (k : ℤ) := by
  let o := VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
    (VectorBundleOrientation.complex ℂ L)
  let φ := chartAt ℂ x
  let e := trivializationAt ℂ L x
  have hA : AnalyticAt ℂ (fun z : ℂ ↦ z - φ x) (φ x) := by fun_prop
  have hOrd : analyticOrderNatAt ((fun z : ℂ ↦ z - φ x) ^ k) (φ x) = k := by
    rw [analyticOrderNatAt_pow hA k]
    simp [analyticOrderNatAt]
  rw [o.sectionIndex_eq_analyticOrderNatAt_of_eventually_eq_mul Complex.finrank_real_complex
    (complexHomologicalOrientation X) hs e φ (mem_baseSet_trivializationAt ℂ L x)
    (mem_chart_source ℂ x) (Eventually.of_forall fun y hy ↦
      VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation _ e hy)
    (localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (n := 1) x) (mem_chart_source ℂ x))
    hg hg₀ (hA.pow k) hfac, hOrd]

/-- A centered power of order `k` of the conjugate coordinate, multiplied by a continuous nonzero
factor, has local section index `-k`, in the preferred complex charts of the surface and the line
bundle. -/
theorem sectionIndex_eq_neg_of_eventuallyEq_conj_pow_mul
    {s : ∀ x, L x} (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
    (x : X) {k : ℕ} {g : ℂ → ℂ}
    (hg : ContinuousAt g (chartAt ℂ x x)) (hg₀ : g (chartAt ℂ x x) ≠ 0)
    (hfac : ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      preferredChartReading ℂ ℂ s x z = g z * conj (z - chartAt ℂ x x) ^ k) :
    (VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
        (VectorBundleOrientation.complex ℂ L)).sectionIndex
      Complex.finrank_real_complex (complexHomologicalOrientation X) hs x = -(k : ℤ) :=
  VectorBundleOrientation.sectionIndex_eq_neg_of_eventually_eq_mul_conj_pow _
    Complex.finrank_real_complex (complexHomologicalOrientation X) hs (trivializationAt ℂ L x)
    (chartAt ℂ x) (mem_baseSet_trivializationAt ℂ L x) (mem_chart_source ℂ x)
    (Eventually.of_forall fun _ hy ↦
      VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation _ _ hy)
    (localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (n := 1) x) (mem_chart_source ℂ x))
    hg hg₀ k hfac

/-- A section whose reading is, up to a continuous nonzero factor, the centered power of order
`k.toNat` of the coordinate times the centered power of order `(-k).toNat` of its conjugate has
local section index `k`: holomorphic zeros count positively and antiholomorphic zeros negatively. -/
theorem sectionIndex_eq_of_eventuallyEq_mul_pow_mul_conj_pow
    {s : ∀ x, L x} (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
    (x : X) {k : ℤ} {g : ℂ → ℂ}
    (hg : ContinuousAt g (chartAt ℂ x x)) (hg₀ : g (chartAt ℂ x x) ≠ 0)
    (hfac : ∀ᶠ z in 𝓝 (chartAt ℂ x x), preferredChartReading ℂ ℂ s x z =
      g z * (z - chartAt ℂ x x) ^ k.toNat * conj (z - chartAt ℂ x x) ^ (-k).toNat) :
    (VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
        (VectorBundleOrientation.complex ℂ L)).sectionIndex
      Complex.finrank_real_complex (complexHomologicalOrientation X) hs x = k := by
  rcases le_or_gt 0 k with hk | hk
  · have h0 : (-k).toNat = 0 := by omega
    rw [sectionIndex_eq_of_eventuallyEq_pow_mul hs x hg hg₀
      (hfac.mono fun z hz ↦ by rw [hz, h0, pow_zero, mul_one]), Int.toNat_of_nonneg hk]
  · have h0 : k.toNat = 0 := by omega
    rw [sectionIndex_eq_neg_of_eventuallyEq_conj_pow_mul hs x hg hg₀
      (hfac.mono fun z hz ↦ by rw [hz, h0, pow_zero, mul_one]), Int.toNat_of_nonneg (by omega),
      neg_neg]

/-- The Euler number is the sum of the signed orders in local power factorizations of a
continuous line-bundle section with finitely many zeros on a compact Riemann surface, each zero
being, up to a continuous nonzero factor, a holomorphic power of positive order `k` or an
antiholomorphic power of negative order `k`. -/
theorem evalFundamentalClass_complexEulerClass_eq_sum_of_eventuallyEq_mul_pow_mul_conj_pow
    [CompactSpace X] {s : ∀ x, L x} (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hZ : {x | s x = 0}.Finite) (k : X → ℤ)
    (hfac : ∀ x, s x = 0 → ∃ g : ℂ → ℂ,
      ContinuousAt g (chartAt ℂ x x) ∧ g (chartAt ℂ x x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x), preferredChartReading ℂ ℂ s x z =
        g z * (z - chartAt ℂ x x) ^ (k x).toNat * conj (z - chartAt ℂ x x) ^ (-k x).toNat) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
      (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down =
        ∑ x ∈ hZ.toFinset, k x := by
  rw [complexEulerClass_def,
    VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex _ _
      (complexHomologicalOrientation X) hs Complex.finrank_real_complex hZ]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨g, hg, hg₀, h⟩ := hfac x (hZ.mem_toFinset.1 hx)
  exact sectionIndex_eq_of_eventuallyEq_mul_pow_mul_conj_pow hs x hg hg₀ h

/-- The Euler number is the sum of the orders in local power factorizations of a continuous
line-bundle section with finitely many zeros on a compact Riemann surface. -/
theorem evalFundamentalClass_complexEulerClass_eq_sum_of_eventuallyEq_pow_mul [CompactSpace X]
    {s : ∀ x, L x} (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hZ : {x | s x = 0}.Finite) (k : X → ℕ)
    (hfac : ∀ x, s x = 0 → ∃ g : ℂ → ℂ,
      ContinuousAt g (chartAt ℂ x x) ∧ g (chartAt ℂ x x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x),
        preferredChartReading ℂ ℂ s x z = g z * (z - chartAt ℂ x x) ^ k x) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
      (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down =
        ∑ x ∈ hZ.toFinset, (k x : ℤ) :=
  evalFundamentalClass_complexEulerClass_eq_sum_of_eventuallyEq_mul_pow_mul_conj_pow hs hZ
    (fun x ↦ k x) fun x hx ↦ (hfac x hx).imp fun _ ⟨hg, hg₀, h⟩ ↦
      ⟨hg, hg₀, h.mono fun z hz ↦ by simp [hz]⟩

/-- The first Chern class of a complex line evaluates on the fundamental class as the sum
of the signed local orders of a section with the given holomorphic or antiholomorphic power
factorizations. -/
theorem evalFundamentalClass_firstChernClass_eq_sum_of_eventuallyEq_mul_pow_mul_conj_pow
    [CompactSpace X] {s : ∀ x, L x} (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hZ : {x | s x = 0}.Finite) (k : X → ℤ)
    (hfac : ∀ x, s x = 0 → ∃ g : ℂ → ℂ,
      ContinuousAt g (chartAt ℂ x x) ∧ g (chartAt ℂ x x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x), preferredChartReading ℂ ℂ s x z =
        g z * (z - chartAt ℂ x x) ^ (k x).toNat * conj (z - chartAt ℂ x x) ^ (-k x).toNat) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X) (firstChernClass ℂ L)).down =
        ∑ x ∈ hZ.toFinset, k x := by
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def]
  exact evalFundamentalClass_complexEulerClass_eq_sum_of_eventuallyEq_mul_pow_mul_conj_pow hs hZ k
    hfac

/-- The first Chern class of a complex line evaluates on the fundamental class as the sum
of the local orders of a section with the given power factorizations. -/
theorem evalFundamentalClass_firstChernClass_eq_sum_of_eventuallyEq_pow_mul [CompactSpace X]
    {s : ∀ x, L x} (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hZ : {x | s x = 0}.Finite) (k : X → ℕ)
    (hfac : ∀ x, s x = 0 → ∃ g : ℂ → ℂ,
      ContinuousAt g (chartAt ℂ x x) ∧ g (chartAt ℂ x x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x),
        preferredChartReading ℂ ℂ s x z = g z * (z - chartAt ℂ x x) ^ k x) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X) (firstChernClass ℂ L)).down =
        ∑ x ∈ hZ.toFinset, (k x : ℤ) := by
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def]
  exact evalFundamentalClass_complexEulerClass_eq_sum_of_eventuallyEq_pow_mul hs hZ k hfac

section ModelFibre

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℂ F E]

/-- **The first Chern number of a line bundle with any model fibre, by counting zeros.** Let `E` be
a complex line bundle over a compact Riemann surface, with a model fibre `F` of dimension one, and
`s` a continuous section with finitely many zeros. Suppose that near each zero `x`, read in the
preferred chart and trivialization at `x`, the section is `h z • w x` for a nonzero vector `w x` of
`F`, where `h` is, up to a continuous nonzero factor, the centered power of order `(k x).toNat` of
the coordinate times the centered power of order `(-k x).toNat` of its conjugate. Then `c₁(E)`
evaluates on the fundamental class to `∑ k x` over the zeros. The section is read on the
determinant line `det E`, which has model fibre `ℂ` and the same first Chern class. -/
theorem evalFundamentalClass_firstChernClass_eq_sum_of_eventuallyEq_smul [CompactSpace X]
    (hF : finrank ℂ F = 1) {s : ∀ x, E x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hZ : {x | s x = 0}.Finite) (k : X → ℤ) {w : X → F} (hw : ∀ x, s x = 0 → w x ≠ 0)
    (hfac : ∀ x, s x = 0 → ∃ g : ℂ → ℂ,
      ContinuousAt g (chartAt ℂ x x) ∧ g (chartAt ℂ x x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x), preferredChartReading ℂ F s x z =
        (g z * (z - chartAt ℂ x x) ^ (k x).toNat * conj (z - chartAt ℂ x x) ^ (-k x).toNat) •
          w x) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X) (firstChernClass F E)).down =
        ∑ x ∈ hZ.toFinset, k x := by
  -- The section `t` of `det E` corresponding to `s`.
  let t : ∀ x, DetBundle ℂ F E x := fun x ↦ (DetBundle.lineEquiv hF x).symm (s x)
  have ht : Continuous fun x ↦ TotalSpace.mk' ℂ x (t x) :=
    DetBundle.continuous_lineEquiv_symm_section hF hs
  have hZt : {x | t x = 0} = {x | s x = 0} := by
    ext x
    exact (DetBundle.lineEquiv hF x).symm.map_eq_zero_iff
  -- The single vector `b` of the basis of `F` used by the chart coordinates of `det E`.
  let i₀ : Fin (finrank ℂ F) := ⟨0, by omega⟩
  let b := Module.finBasis ℂ F i₀
  have hb : b ≠ 0 := (Module.finBasis ℂ F).ne_zero i₀
  rw [← firstChernClass_detBundle,
    evalFundamentalClass_firstChernClass_eq_sum_of_eventuallyEq_mul_pow_mul_conj_pow ht
      (hZt ▸ hZ) k fun x hx ↦ ?_]
  · exact Finset.sum_congr (by ext; simp [hZt]) fun _ _ ↦ rfl
  have hx' : s x = 0 := (DetBundle.lineEquiv hF x).symm.map_eq_zero_iff.1 hx
  obtain ⟨g, hg, hg₀, h⟩ := hfac x hx'
  -- The coordinate `r` of `w x` along `b`.
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hF hb (w x)
  have hr₀ : r ≠ 0 := by
    rintro rfl
    exact hw x hx' (by rw [← hr, zero_smul])
  refine ⟨fun z ↦ g z * r, hg.mul continuousAt_const, mul_ne_zero hg₀ hr₀, ?_⟩
  -- Near the chart coordinate of `x`, the inverse chart lands in the base set of the preferred
  -- trivialization of `E` at `x`.
  have hbase : ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      (chartAt ℂ x).symm z ∈ (trivializationAt F E x).baseSet := by
    have hc := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
    rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hc
    exact hc.eventually ((trivializationAt F E x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E x))
  filter_upwards [h, hbase] with z hz hzb
  have hsnd := DetBundle.snd_apply_lineEquiv hF (trivializationAt F E x) hzb
    (t ((chartAt ℂ x).symm z)) i₀
  rw [ContinuousLinearEquiv.apply_symm_apply, ← preferredChartReading_apply, hz, ← hr,
    smul_smul] at hsnd
  rw [preferredChartReading_apply, DetBundle.trivializationAt_apply_mk hzb,
    ← smul_left_injective ℂ hb hsnd]
  ring

end ModelFibre

end TauCeti
