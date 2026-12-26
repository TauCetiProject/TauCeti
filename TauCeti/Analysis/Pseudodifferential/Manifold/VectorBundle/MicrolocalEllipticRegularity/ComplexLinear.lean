/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.MicrolocalEllipticRegularity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ComplexLinear
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexValued

/-!
# Microlocal elliptic regularity for complex-linear functionals

Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m` between smooth
complex vector bundles over a σ-compact manifold modelled on `ℝⁿ`, and let `T` be a functional on
the bundle tests of `F`. For real functionals, `WF(T)` is bounded by `WF(T ∘ P)`, the characteristic
set `Char(P)` *and its reflection* `-Char(P)`
(`TauCeti.BundleTest.waveFrontSet_subset_waveFrontSet_sectionPseudodifferentialDualCLM_union`), and
neither can be omitted, because the wave front set of a real functional is symmetric. This file
proves the one-sided statements for complex-valued functionals compatible with the complex structure
of the bundle (Hörmander III, §18.1):

* if `T` is conjugate-linear, `T (i s) = -i T s`, as is `s ↦ ∫ ⟪s, u⟫` for a Hermitian pairing with
  a section `u` of `F`, then `WF(T) ⊆ WF(T ∘ P) ∪ Char(P)`
  (`waveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear`);
* if `T` is complex-linear, `T (i s) = i T s`, then `WF(T) ⊆ WF(T ∘ P) ∪ -Char(P)`
  (`waveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_complexLinear`),

and the same with a gain of `m` derivatives on the `H^s` scale. All are in the namespace
`TauCeti.BundleTest`. The two cases are exchanged by complex conjugation, which reflects wave front
sets. A complex-valued functional which is only real-linear is the sum of a complex-linear and a
conjugate-linear one, and for it both sets are needed.

The conjugate-linear statement is the one that gives `WF(u) ⊆ WF(P u) ∪ Char(P)` for distributional
sections, in `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WaveFrontSet.ComplexLinear`.

## The argument

The real case reads the real functional `Re T`, cut off near a point, in a chart as a vector-valued
distribution `U` whose components have real parts `Re ⟪w, U⟫` the chart components of `Re T`, and
whose image under a properly supported system `Op(b)` has components with real parts those of
`Re T ∘ P` (`TauCeti.BundleTest.exists_chartComponent_eq_re_inner`). If `T` is conjugate-linear,
then applying this to `w` and to `i w` recovers the imaginary parts as well: `⟪w, U⟫` is the chart
component of `T` itself, and `⟪v, Op(b) U⟫` that of `T ∘ P`. So the regularity of `T ∘ P` at a
single covector `ξ` is the regularity of `Op(b) U` at the reading of `ξ`, and elliptic regularity of
systems (`TauCeti.Symbol.vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet`)
needs only `ξ ∉ Char(P)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators between sections of vector bundles, their characteristic sets,
  and microlocal elliptic regularity).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §7
  (`WF(u) ⊆ WF(Pu) ∪ Char(P)`).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace Complex InnerProductSpace
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology

namespace TauCeti

variable {n : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

namespace BundleTest

open Bundle.Trivialization

/-! ### The reading of a conjugate-linear functional in a chart -/

/-- The action of a pseudodifferential operator on bundle tests is complex-linear. -/
theorem sectionPseudodifferentialCLM_smul [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (a : ℂ) (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    sectionPseudodifferentialCLM P hP (a • s) = a • sectionPseudodifferentialCLM P hP s := by
  refine BundleTest.ext fun x ↦ ?_
  have hs : ((ofCompactlySupported _ V E).symm (a • s)).val =
      a • ((ofCompactlySupported _ V E).symm s).val :=
    ContMDiffSection.ext fun y ↦ smul_apply_of_normedAlgebra a s y
  rw [smul_apply_of_normedAlgebra, sectionPseudodifferentialCLM_apply,
    sectionPseudodifferentialCLM_apply, hs, map_smul, ContMDiffSection.coe_smul_of_normedAlgebra,
    Pi.smul_apply]

omit [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- **Real parts determine the reading of a conjugate-linear functional.** Let `T` be a
conjugate-linear functional and `S` a distribution on `ℝⁿ` with values in a complex inner product
space `W'`, identified with the model fibre by `e`. If over an open set `B` of the chart target the
real parts `Re ⟪w, S⟫` are the chart components of `Re T` along `e⁻¹ w`, then the components
`⟪w, S⟫` themselves are the chart components of `T`. -/
private theorem restrictCLM_inner_eq_of_re_eq {W' : Type*} [NormedAddCommGroup W']
    [InnerProductSpace ℂ W'] (e : W ≃L[ℂ] W')
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
    {t : Trivialization W (π W F)} [MemTrivializationAtlas t] (hct : c.source ⊆ t.baseSet)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℂ}
    (hT : ∀ s, T (I • s) = -(I * T s)) {B : Opens (CoordinateSpace n)}
    {S : 𝓓'((⊤ : Opens (CoordinateSpace n)), W')}
    (h : ∀ w, (Distribution.restrictCLM (Distribution.mapCLM (ofRealCLM ∘L reCLM)
        (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) S)) : 𝓓'(B, ℂ)) =
      Distribution.restrictCLM (t.chartComponent c hc hct
        (reCLM.postcompCompactConvergenceCLM _ T) (e.symm w))) (w : W') :
    (Distribution.restrictCLM (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) S) :
        𝓓'(B, ℂ)) =
      Distribution.restrictCLM (t.chartComponent c hc hct T (e.symm w)) := by
  ext φ
  have h₁ := congr($(h w) φ)
  have h₂ := congr($(h (I • w)) φ)
  simp only [Distribution.restrictCLM_apply, Distribution.mapCLM_apply, chartComponent_apply,
    ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply, map_smul,
    chartTestCLM_toSpanSingleton_smul, hT, coe_algebraMap, ContinuousLinearMap.comp_apply,
    ofRealCLM_apply, reCLM_apply, ofReal_inj, ContinuousLinearMap.coe_restrictScalars',
    innerSL_apply_apply, inner_smul_left] at h₁ h₂ ⊢
  exact Complex.ext h₁ (by simpa using h₂)

/-! ### Elliptic regularity for an invariant notion of regularity -/

/-- The Euclidean input of the chart argument, for a notion `Pr` of regularity of `T` and a notion
`Qr` of regularity of `T ∘ P`: if all components of `Op(b) U` satisfy `Qr` at a nonzero
noncharacteristic covector of a properly supported system `b` of order `m`, then all components
of `U` satisfy `Pr` there. -/
private def EllipticTransfers (n : ℕ) (m : ℝ) (V' W' : Type*) [NormedAddCommGroup V']
    [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V'] [NormedAddCommGroup W']
    [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
    (Pr Qr : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n →
      CoordinateSpace n → Prop) : Prop :=
  ∀ {R : ℝ} {b : Symbol n W' V' m} (hb : b.HasNearDiagonalKernel R)
    (U : 𝓓'((⊤ : Opens (CoordinateSpace n)), W')) {y η : CoordinateSpace n}, η ≠ 0 →
      (y, η) ∉ b.characteristicSet →
      (∀ v, Qr ⊤ (Distribution.mapCLM ((innerSL ℂ v).restrictScalars ℝ)
        (Symbol.quantizeDistribution hb U)) y η) →
      ∀ w, Pr ⊤ (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U) y η

variable {Pr Qr : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n →
    CoordinateSpace n → Prop}
  {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℂ} {x : M}
  {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}

/-- **Elliptic regularity in a chart.** Let `c` be a chart at `x` over which `E` and `F` are
trivial, and `ρ` a smooth function with compact support in the chart source not vanishing at `x`.
For a conjugate-linear functional `T`, if the transpose of `ρ T` satisfies `Qr` at a nonzero
covector `ξ` which is not characteristic for `P`, then `ρ T` satisfies `Pr` at `ξ`. -/
private theorem isMicrolocallyAt_smulLeftDualCLM_of_conjLinear [SigmaCompactSpace M]
    (hPr : Distribution.IsInvariantMicrolocalRegularity Pr)
    (hQr : Distribution.IsInvariantMicrolocalRegularity Qr)
    (hell : EllipticTransfers n m (EuclideanSpace ℂ (Fin (Module.finrank ℂ V)))
      (EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) Pr Qr)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] (hcE : c.source ⊆ tE.baseSet)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρc : IsCompact (tsupport ρ))
    (hρ : tsupport ρ ⊆ c.source) (hρx : ρ x ≠ 0) (hT : ∀ s, T (I • s) = -(I * T s)) (hξ : ξ ≠ 0)
    (hPξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P)
    (h : IsMicrolocallyAt Qr (sectionPseudodifferentialDualCLM P hP (smulLeftDualCLM ρ T)) x ξ) :
    IsMicrolocallyAt Pr (smulLeftDualCLM ρ T) x ξ := by
  have hxc : x ∈ c.source := hρ (subset_tsupport _ hρx)
  have hcd := contMDiffOn_of_mem_maximalAtlas hc
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas hc
  obtain ⟨eV, eW, R, b, hb, U, B, hBt, hyB, hbc, hY, hU⟩ :=
    exists_chartComponent_eq_re_inner hP hc hcE hcF hρc hρ hρx
      (reCLM.postcompCompactConvergenceCLM _ T)
  -- `ρ T` and its transpose are conjugate-linear, with real parts `ρ Re T` and its transpose.
  have hρT (s) : smulLeftDualCLM ρ T (I • s) = -(I * smulLeftDualCLM ρ T s) := by
    rw [smulLeftDualCLM_apply, smulLeftDualCLM_apply, smulLeftCLM_smul_of_normedAlgebra, hT]
  have hρP (s) : sectionPseudodifferentialDualCLM P hP (smulLeftDualCLM ρ T) (I • s) =
      -(I * sectionPseudodifferentialDualCLM P hP (smulLeftDualCLM ρ T) s) := by
    rw [sectionPseudodifferentialDualCLM_apply, sectionPseudodifferentialDualCLM_apply,
      sectionPseudodifferentialCLM_smul, hρT]
  have hreP : sectionPseudodifferentialDualCLM P hP (smulLeftDualCLM ρ
      (reCLM.postcompCompactConvergenceCLM _ T)) = reCLM.postcompCompactConvergenceCLM _
        (sectionPseudodifferentialDualCLM P hP (smulLeftDualCLM ρ T)) := by
    ext s
    simp only [sectionPseudodifferentialDualCLM_apply, smulLeftDualCLM_apply,
      ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply]
  have hre : smulLeftDualCLM ρ (reCLM.postcompCompactConvergenceCLM _ T) =
      reCLM.postcompCompactConvergenceCLM _ (smulLeftDualCLM ρ T) := by
    ext s
    simp only [smulLeftDualCLM_apply,
      ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply]
  -- So the components of `U` and `Op(b) U` are the chart components of `ρ T` and its transpose.
  have hY' := restrictCLM_inner_eq_of_re_eq (B := B) (S := Symbol.quantizeDistribution hb U) eV
    hcd hcE hρP fun v ↦ by rw [hY v, hreP]
  have hU' := restrictCLM_inner_eq_of_re_eq (B := ⟨c.target, c.open_target⟩) (S := U) eW hcd hcF
    hρT fun w ↦ by
      rw [hU w, hre]
      ext φ
      simp
  have hreg := hell hb U
    ((OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c hcd hcs hxc).not.2 hξ)
    (hbc ξ hPξ) fun v ↦ by
      rw [← hQr.restrictCLM_iff (Ω' := B) le_top hyB, hY' v, hQr.restrictCLM_iff hBt hyB]
      exact (isMicrolocallyAt_iff hQr _ hcd hcs hcE hxc ξ).1 h _
  refine (isMicrolocallyAt_iff hPr _ hcd hcs hcF hxc ξ).2 fun w ↦ ?_
  have hw := hreg (eW w)
  rw [← hPr.restrictCLM_iff (Ω' := ⟨c.target, c.open_target⟩) le_top (c.map_source hxc), hU',
    hPr.restrictCLM_iff le_rfl (c.map_source hxc), eW.symm_apply_apply] at hw
  exact hw

/-- **Elliptic regularity for conjugate-linear functionals**, for a pair of invariant notions of
microlocal regularity: `Pr` of functionals on the tests of `F` and `Qr` of their transposes, where
the transpose by `P` sends `Pr` to `Qr` (`hmic`) and Euclidean elliptic systems of order `m` send
`Qr` back to `Pr` (`hell`). -/
private theorem isMicrolocallyAt_of_sectionPseudodifferentialDualCLM_of_conjLinear
    [SigmaCompactSpace M] (hPr : Distribution.IsInvariantMicrolocalRegularity Pr)
    (hQr : Distribution.IsInvariantMicrolocalRegularity Qr)
    (hell : EllipticTransfers n m (EuclideanSpace ℂ (Fin (Module.finrank ℂ V)))
      (EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) Pr Qr)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hmic : ∀ S : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℂ, IsMicrolocallyAt Pr S x ξ →
      IsMicrolocallyAt Qr (sectionPseudodifferentialDualCLM P hP S) x ξ)
    (hT : ∀ s, T (I • s) = -(I * T s)) (hξ : ξ ≠ 0)
    (hPξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P)
    (h : IsMicrolocallyAt Qr (sectionPseudodifferentialDualCLM P hP T) x ξ) :
    IsMicrolocallyAt Pr T x ξ := by
  -- A chart `c` at `x` over which both bundles are trivial, and a cutoff `ρ` equal to `1` near `x`
  -- with compact support in the chart source.
  obtain ⟨c, hc, hxc, hcE, hcF⟩ :=
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E W F x
  obtain ⟨ρ, hρc, hρs, hρx, hx1, hρT⟩ := exists_smulLeftDualCLM_eq_sub c.open_source hxc T
  rw [← isMicrolocallyAt_smulLeftDualCLM_iff hPr hρx]
  refine isMicrolocallyAt_smulLeftDualCLM_of_conjLinear hPr hQr hell hP hc hcE hcF hρc hρs hρx hT
    hξ hPξ ?_
  -- `(1 - ρ) T` vanishes near `x`, so its transpose satisfies `Qr` at `ξ`, and so does the
  -- transpose of `ρ T = T - (1 - ρ) T`.
  rw [hρT, map_sub, sub_eq_add_neg, ← neg_one_smul ℂ]
  exact h.add hQr
    ((hmic _ (isMicrolocallyAt_smulLeftDualCLM_of_notMem_tsupport Pr hPr T hx1 ξ)).smul hQr _)

/-! ### Conjugate-linear functionals -/

/-- **Microlocal elliptic regularity for conjugate-linear functionals** (Hörmander III, §18.1). Let
`P : Γ(E) → Γ(F)` be a classical pseudodifferential operator, `T` a functional on the bundle tests
of `F` with `T (i s) = -i T s`, and `ξ` a nonzero covector which is not characteristic for `P`. If
the transpose `T ∘ P` is microlocally smooth at `ξ`, then so is `T`. Nothing is assumed at `-ξ`. -/
theorem IsMicrolocallySmoothAt.of_sectionPseudodifferentialDualCLM_of_conjLinear
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hT : ∀ s, T (I • s) = -(I * T s)) (hξ : ξ ≠ 0)
    (hPξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P)
    (h : IsMicrolocallySmoothAt (BundleTest.sectionPseudodifferentialDualCLM P hP T) x ξ) :
    IsMicrolocallySmoothAt T x ξ := by
  rw [isMicrolocallySmoothAt_def] at h ⊢
  refine isMicrolocallyAt_of_sectionPseudodifferentialDualCLM_of_conjLinear
    Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt
    Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt
    (fun hb U y η hη hc hY w ↦ ?_) hP
    (fun S hS ↦ isMicrolocallySmoothAt_def.1
      ((isMicrolocallySmoothAt_def.2 hS).sectionPseudodifferentialDualCLM hP hξ)) hT hξ hPξ h
  refine Distribution.isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hη fun hp ↦
    (Symbol.vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet hb U
      (Distribution.waveFrontSet_mapCLM_subset_vectorWaveFrontSet _ U hp)).elim (fun hYp ↦ ?_) hc
  -- Every component of `Op(b) U` is `⟪v, Op(b) U⟫` for the vector `v` representing it.
  obtain ⟨ℓ, hℓ⟩ := Distribution.mem_vectorWaveFrontSet_iff.1 hYp
  obtain ⟨v, rfl⟩ := (toDual ℂ _).surjective ℓ
  exact (Distribution.mem_waveFrontSet_iff.1 hℓ).2.2 (hY v)

/-- **Microlocal Sobolev elliptic regularity for conjugate-linear functionals** (Hörmander III,
§18.1). Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m`, `T` a
functional on the bundle tests of `F` with `T (i s) = -i T s`, and `ξ` a nonzero covector which is
not characteristic for `P`. If the transpose `T ∘ P` is microlocally `H^s` at `ξ`, then `T` is
microlocally `H^{s + m}` at `ξ`. No a priori regularity of `T` is assumed. -/
theorem IsMicrolocallySobolevAt.of_sectionPseudodifferentialDualCLM_of_conjLinear
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hT : ∀ s, T (I • s) = -(I * T s)) (hξ : ξ ≠ 0)
    (hPξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P) {s : ℝ}
    (h : IsMicrolocallySobolevAt s (BundleTest.sectionPseudodifferentialDualCLM P hP T) x ξ) :
    IsMicrolocallySobolevAt (s + m) T x ξ := by
  rw [isMicrolocallySobolevAt_def] at h ⊢
  refine isMicrolocallyAt_of_sectionPseudodifferentialDualCLM_of_conjLinear
    (Distribution.isInvariantMicrolocalRegularity_isMicrolocallySobolevAt (s + m))
    (Distribution.isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s)
    (fun hb U y η hη hc hY w ↦ ?_) hP
    (fun S hS ↦ ?_) hT hξ hPξ h
  · refine not_not.1 fun hn ↦
      (Symbol.vectorSobolevWaveFrontSet_subset_quantizeDistribution_union_characteristicSet hb s U
        (Distribution.sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet _ _ U
          (Distribution.mem_sobolevWaveFrontSet_iff.2 ⟨trivial, hη, hn⟩))).elim (fun hYp ↦ ?_) hc
    -- Every component of `Op(b) U` is `⟪v, Op(b) U⟫` for the vector `v` representing it.
    obtain ⟨ℓ, hℓ⟩ := Distribution.mem_vectorSobolevWaveFrontSet_iff.1 hYp
    obtain ⟨v, rfl⟩ := (toDual ℂ _).surjective ℓ
    exact (Distribution.mem_sobolevWaveFrontSet_iff.1 hℓ).2.2 (hY v)
  · have hS' := (isMicrolocallySobolevAt_def.2 hS).sectionPseudodifferentialDualCLM hP hξ
    rw [add_sub_cancel_right] at hS'
    exact isMicrolocallySobolevAt_def.1 hS'

/-- **Microlocal elliptic regularity for conjugate-linear functionals** (Hörmander III, §18.1). For
a classical pseudodifferential operator `P : Γ(E) → Γ(F)` and a functional `T` on the bundle tests
of `F` with `T (i s) = -i T s`, `WF(T) ⊆ WF(T ∘ P) ∪ Char(P)`. -/
theorem waveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hT : ∀ s, T (I • s) = -(I * T s)) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) T ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) ∪
        sectionClassicalCharacteristicSet m P := by
  intro p hp
  obtain ⟨hp0, hpT⟩ := mem_waveFrontSet_iff.1 hp
  by_contra hmem
  rw [mem_union, not_or] at hmem
  exact hpT (.of_sectionPseudodifferentialDualCLM_of_conjLinear hP hT hp0 hmem.2
    (not_not.1 fun h ↦ hmem.1 (mem_waveFrontSet_iff.2 ⟨hp0, h⟩)))

/-- **Microlocal Sobolev elliptic regularity for conjugate-linear functionals** (Hörmander III,
§18.1). For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, a functional `T`
on the bundle tests of `F` with `T (i s) = -i T s` and every real `s`,
`WF_{s + m}(T) ⊆ WF_s(T ∘ P) ∪ Char(P)`. -/
theorem sobolevWaveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (hT : ∀ s, T (I • s) = -(I * T s)) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s + m) T ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (sectionPseudodifferentialDualCLM P hP T) ∪
        sectionClassicalCharacteristicSet m P := by
  intro p hp
  obtain ⟨hp0, hpT⟩ := mem_sobolevWaveFrontSet_iff.1 hp
  by_contra hmem
  rw [mem_union, not_or] at hmem
  exact hpT (.of_sectionPseudodifferentialDualCLM_of_conjLinear hP hT hp0 hmem.2
    (not_not.1 fun h ↦ hmem.1 (mem_sobolevWaveFrontSet_iff.2 ⟨hp0, h⟩)))

/-! ### Complex-linear functionals -/

omit [T2Space M] [FiniteDimensional ℂ W] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- The conjugate of a complex-linear functional is conjugate-linear. -/
private theorem conj_postcomp_I_smul (hT : ∀ s, T (I • s) = I * T s)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) W F) :
    conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T (I • s) =
      -(I * conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T s) := by
  simp only [ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply, hT]
  simp

/-- Transposition commutes with conjugating the values of a functional. -/
private theorem sectionPseudodifferentialDualCLM_conj_postcomp [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℂ) :
    sectionPseudodifferentialDualCLM P hP
        (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) =
      conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _
        (sectionPseudodifferentialDualCLM P hP T) := by
  ext s
  simp only [sectionPseudodifferentialDualCLM_apply,
    ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply]

/-- **Microlocal elliptic regularity for complex-linear functionals** (Hörmander III, §18.1). For a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` and a functional `T` on the bundle tests of
`F` with `T (i s) = i T s`, `WF(T) ⊆ WF(T ∘ P) ∪ -Char(P)`, where `-Char(P)` consists of the
covectors `ξ` with `-ξ ∈ Char(P)`. The transpose of `P` for a complex-bilinear pairing has the
principal symbol of `P` at `-ξ`, transposed, which is why the reflected set appears. -/
theorem waveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_complexLinear
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hT : ∀ s, T (I • s) = I * T s) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) T ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) ∪
        {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m P} := by
  intro p hp
  have h := waveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear
    hP (conj_postcomp_I_smul hT) (a := TotalSpace.mk p.proj (-p.snd))
    (mem_waveFrontSet_conj_postcomp_iff.2 (by simpa using hp))
  rw [sectionPseudodifferentialDualCLM_conj_postcomp] at h
  exact h.imp (fun h ↦ by simpa using mem_waveFrontSet_conj_postcomp_iff.1 h) id

/-- **Microlocal Sobolev elliptic regularity for complex-linear functionals** (Hörmander III,
§18.1). For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, a functional `T`
on the bundle tests of `F` with `T (i s) = i T s` and every real `s`,
`WF_{s + m}(T) ⊆ WF_s(T ∘ P) ∪ -Char(P)`, where `-Char(P)` consists of the covectors `ξ` with
`-ξ ∈ Char(P)`. -/
theorem sobolevWaveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_complexLinear
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (hT : ∀ s, T (I • s) = I * T s) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s + m) T ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (sectionPseudodifferentialDualCLM P hP T) ∪
        {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m P} := by
  intro p hp
  have h := sobolevWaveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear
    hP s (conj_postcomp_I_smul hT) (a := TotalSpace.mk p.proj (-p.snd))
    (mem_sobolevWaveFrontSet_conj_postcomp_iff.2 (by simpa using hp))
  rw [sectionPseudodifferentialDualCLM_conj_postcomp] at h
  exact h.imp (fun h ↦ by simpa using mem_sobolevWaveFrontSet_conj_postcomp_iff.1 h) id

end BundleTest

end TauCeti
