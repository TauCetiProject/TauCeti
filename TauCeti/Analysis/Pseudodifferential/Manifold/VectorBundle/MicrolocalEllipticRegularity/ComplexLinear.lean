/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.MicrolocalEllipticRegularity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ComplexLinear
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexLinear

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
  (`waveFrontSet_subset_union_neg_sectionClassicalCharacteristicSet_of_complexLinear`),

and the same with a gain of `m` derivatives on the `H^s` scale.

Conversely, elliptic test operators detect the regular covectors one at a time. If `T` is
conjugate-linear, then `ξ ∉ WF(T)` exactly when some classical pseudodifferential operator
`Q : Γ(F) → Γ(F)` of order `0` with `ξ ∉ Char(Q)` makes `T ∘ Q` smooth
(`notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM_of_conjLinear`), and if `T` is
complex-linear, the condition on `Q` is `-ξ ∉ Char(Q)`
(`notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM_of_complexLinear`). For a real
functional `Q` has to be noncharacteristic at both `ξ` and `-ξ`
(`TauCeti.BundleTest.notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM`). On the `H^s`
scale the same holds with test operators of any fixed order `m` making `T ∘ Q` microlocally
`H^{s - m}`.

All are in the namespace `TauCeti.BundleTest`. The two cases are exchanged by complex conjugation,
which reflects wave front sets. A complex-valued functional which is only real-linear is the sum of
a complex-linear and a conjugate-linear one, and for it both sets are needed.

The conjugate-linear statement is the one that gives `WF(u_ℂ) ⊆ WF((P u)_ℂ) ∪ Char(P)` for the
complex-linear extension `u_ℂ` of a distributional section `u`
(`TauCeti.BundleDistribution.extendComplexCLM`), in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WaveFrontSet.ComplexLinear`.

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

The test operators come from the same remark. If `T` is regular at `ξ`, then `U` itself is regular
on a region `U₀ × Γ` around the reading `(y₀, η₀)` of `ξ`, and a test symbol living in this region,
the identity on a closed cone `C ⊆ Γ` around `η₀`, gives an operator `Q` which is not characteristic
at `ξ` and for which `Re T ∘ Q` is regular
(`TauCeti.BundleTest.exists_sectionPseudodifferentialDualCLM_forall_isMicrolocallyAt`). As `T ∘ Q`
is again conjugate-linear, it is as regular as its real part
(`TauCeti.BundleTest.IsMicrolocallyAt.of_re_of_conjLinear`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators between sections of vector bundles, their characteristic sets,
  and microlocal elliptic regularity).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §7
  (`WF(u) ⊆ WF(Pu) ∪ Char(P)`, and Proposition 7.3 and Corollary 7.4: the wave front set by elliptic
  test operators).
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
  have hre : smulLeftDualCLM ρ (reCLM.postcompCompactConvergenceCLM _ T) =
      reCLM.postcompCompactConvergenceCLM _ (smulLeftDualCLM ρ T) := by
    ext s
    simp only [smulLeftDualCLM_apply,
      ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply]
  -- So the components of `U` and `Op(b) U` are the chart components of `ρ T` and its transpose.
  have hY' := restrictCLM_inner_eq_of_re_eq (B := B) (S := Symbol.quantizeDistribution hb U)
    eV.symm.toLinearMap hcd hcE hρP fun v ↦ by
      rw [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, hY v, hre,
        sectionPseudodifferentialDualCLM_postcomp]
  have hU' := restrictCLM_inner_eq_of_re_eq (B := ⟨c.target, c.open_target⟩) (S := U)
    eW.symm.toLinearMap hcd hcF hρT fun w ↦ by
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
    hPr.restrictCLM_iff le_rfl (c.map_source hxc), LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, eW.symm_apply_apply] at hw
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

/-! ### Test operators of conjugate-linear functionals

A conjugate-linear functional `T` is read in the chart by the components of `U` themselves, and not
only by their real parts. So if `T` is regular at `ξ`, then `U` is regular on a region `U₀ × Γ`
around the reading `(y₀, η₀)` of the single covector `ξ`, and the test symbol only has to live
there. -/

/-- The test operator of a conjugate-linear functional `T` at a covector `ξ`, for an invariant
notion of microlocal regularity `Pr`. The Euclidean input `hreg` says that a vector-valued
distribution `U` whose components satisfy `Pr` at `(y, η)` has a region `U₀ × Γ` around `(y, η)`
such that every distribution `S` singular only there and only where `U` is satisfies `Pr`. -/
private theorem exists_testOperator_of_conjLinear [SigmaCompactSpace M]
    (hPr : Distribution.IsInvariantMicrolocalRegularity Pr)
    (hreg : ∀ (U : 𝓓'((⊤ : Opens (CoordinateSpace n)),
        EuclideanSpace ℂ (Fin (Module.finrank ℂ W)))) {y η : CoordinateSpace n}, η ≠ 0 →
      (∀ w, Pr ⊤ (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U) y η) →
      ∃ U₀ Γ : Set (CoordinateSpace n), IsOpen U₀ ∧ y ∈ U₀ ∧ IsOpen Γ ∧ η ∈ Γ ∧
        (∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ, t • ζ ∈ Γ) ∧
        ∀ S : 𝓓'((⊤ : Opens (CoordinateSpace n)), EuclideanSpace ℂ (Fin (Module.finrank ℂ W))),
          S.vectorWaveFrontSet ⊆ (U₀ ×ˢ Γ) ∩ U.vectorWaveFrontSet →
          (∀ s, S.vectorSobolevWaveFrontSet s ⊆ U.vectorSobolevWaveFrontSet s) →
          ∀ v (z ζ : CoordinateSpace n), ζ ≠ 0 → Pr ⊤ (Distribution.mapCLM (ofRealCLM ∘L reCLM)
            (Distribution.mapCLM ((innerSL ℂ v).restrictScalars ℝ) S)) z ζ)
    (hT : ∀ s, T (I • s) = -(I * T s)) (h : ξ ≠ 0 → IsMicrolocallyAt Pr T x ξ) :
    ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 0),
      TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 Q ∧
      ∀ y (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
        IsMicrolocallyAt Pr (sectionPseudodifferentialDualCLM Q hQ T) y ζ := by
  -- At the zero covector, which is never characteristic, the zero operator will do.
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine ⟨0, zero_mem _, fun h ↦ (mem_sectionClassicalCharacteristicSet_iff.1 h).1 rfl,
      fun y ζ _ ↦ ?_⟩
    convert isMicrolocallyAt_zero (F := W) (V := F) (𝕜 := ℂ) Pr hPr y ζ
    ext
    simp [sectionPseudodifferentialDualCLM_apply]
  obtain ⟨y₀, η₀, U, hη₀, hUP, hQ⟩ :=
    exists_sectionPseudodifferentialDualCLM_forall_isMicrolocallyAt
      (reCLM.postcompCompactConvergenceCLM _ T) hξ
  obtain ⟨U₀, Γ, hU₀, hy₀, hΓ, hη₀Γ, hΓc, hS⟩ :=
    hreg U hη₀ fun w ↦ (hUP Pr hPr w).2.2 T hT rfl (h hξ)
  -- A closed cone `C ⊆ Γ` containing `η₀`, on which the principal symbol is the identity.
  obtain ⟨C, Γ', hC, hCc, hCΓ, -, hη₀Γ', -, hΓ'C⟩ :=
    hΓ.exists_isOpen_cone_subset_isClosed_cone hΓc hη₀Γ
  obtain ⟨Q, hQ, hQξ, -, S, hSWF, hSWFs, hSP⟩ := hQ U₀ Γ C hU₀ hy₀ hΓ hΓc hC hCc hCΓ
  -- `T ∘ Q` is conjugate-linear, and its real part `Re T ∘ Q` is read through `S`.
  refine ⟨Q, hQ, hQξ (hΓ'C hη₀Γ'), fun y ζ hζ ↦ .of_re_of_conjLinear hPr (fun s ↦ ?_) ?_⟩
  · rw [sectionPseudodifferentialDualCLM_apply, sectionPseudodifferentialDualCLM_apply,
      sectionPseudodifferentialCLM_smul, hT]
  · rw [← sectionPseudodifferentialDualCLM_postcomp]
    exact hSP Pr hPr (hS S hSWF hSWFs) y ζ hζ

/-- **Elliptic test operators detect regular covectors of conjugate-linear functionals.** Let `T` be
a functional on the bundle tests of `F` with `T (i s) = -i T s`, and `ξ` a covector at `x` outside
the wave front set of `T`. Some classical pseudodifferential operator `Q : Γ(F) → Γ(F)` of order
`0`, not characteristic at `ξ`, makes the transpose `T ∘ Q` smooth. Nothing is assumed or claimed
at `-ξ`. -/
theorem exists_sectionPseudodifferentialDualCLM_of_notMem_waveFrontSet_of_conjLinear
    [SigmaCompactSpace M] (hT : ∀ s, T (I • s) = -(I * T s))
    (hξ : TotalSpace.mk x ξ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) T) :
    ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 0),
      TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 Q ∧
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  have key := exists_testOperator_of_conjLinear
    Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt ?_ hT
    fun h0 ↦ isMicrolocallySmoothAt_def.1 (not_not.1 fun h ↦ hξ (mem_waveFrontSet_iff.2 ⟨h0, h⟩))
  · obtain ⟨Q, hQ, hQξ, hQT⟩ := key
    exact ⟨Q, hQ, hQξ, eq_empty_iff_forall_notMem.2 fun ⟨y, ζ⟩ hp ↦
      (mem_waveFrontSet_iff.1 hp).2 (isMicrolocallySmoothAt_def.2
        (hQT y ζ (mem_waveFrontSet_iff.1 hp).1))⟩
  · intro U y η hη hU
    -- `U` is smooth on some `U₀ × Γ`, so an `S` singular only there and where `U` is, is smooth.
    obtain ⟨U₀, Γ, hU₀, hy, -, hΓ, hηΓ, hΓc, hU₀Γ⟩ :=
      Distribution.exists_isOpen_cone_forall_notMem_vectorWaveFrontSet (T := U) (x := y) trivial hη
        fun hp ↦ by
          obtain ⟨ℓ, hℓ⟩ := Distribution.mem_vectorWaveFrontSet_iff.1 hp
          obtain ⟨w, rfl⟩ := (toDual ℂ _).surjective ℓ
          exact (Distribution.mem_waveFrontSet_iff.1 hℓ).2.2 (hU w)
    refine ⟨U₀, Γ, hU₀, hy, hΓ, hηΓ, hΓc, fun S hS _ v z ζ hζ ↦ ?_⟩
    have hS0 (p) : p ∉ S.vectorWaveFrontSet := fun hp ↦
      hU₀Γ p.1 (hS hp).1.1 p.2 (hS hp).1.2 (hS hp).2
    exact Distribution.isMicrolocallySmoothAt_re_inner_of_notMem_vectorWaveFrontSet trivial hζ
      (hS0 _) (hS0 _) v

/-- **Elliptic test operators of order `m` detect `H^s` regular covectors of conjugate-linear
functionals.** Let `T` be a functional on the bundle tests of `F` with `T (i s) = -i T s`, and `ξ` a
covector at `x` outside the `H^s` wave front set of `T`. For every real `m`, some classical
pseudodifferential operator `Q : Γ(F) → Γ(F)` of order `m`, not characteristic at `ξ`, makes the
transpose `T ∘ Q` microlocally `H^{s - m}` at every covector. -/
theorem exists_sectionPseudodifferentialDualCLM_of_notMem_sobolevWaveFrontSet_of_conjLinear
    [SigmaCompactSpace M] (hT : ∀ s, T (I • s) = -(I * T s)) {s : ℝ}
    (hξ : TotalSpace.mk x ξ ∉ sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s T) (m : ℝ) :
    ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
      TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m Q ∧
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  have key := exists_testOperator_of_conjLinear
    (Distribution.isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s) ?_ hT
    fun h0 ↦ isMicrolocallySobolevAt_def.1
      (not_not.1 fun h ↦ hξ (mem_sobolevWaveFrontSet_iff.2 ⟨h0, h⟩))
  · obtain ⟨Q₀, hQ₀, hQ₀ξ, hQ₀T⟩ := key
    obtain ⟨Q, hQ, hC, hQT⟩ :=
      exists_sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_eq_empty (T := T) (s := s) hQ₀
        (eq_empty_iff_forall_notMem.2 fun ⟨y, ζ⟩ hp ↦ by
          rw [sub_zero, mem_sobolevWaveFrontSet_iff] at hp
          exact hp.2 (isMicrolocallySobolevAt_def.2 (hQ₀T y ζ hp.1))) m
    exact ⟨Q, hQ, hC ▸ hQ₀ξ, hQT⟩
  · intro U y η hη hU
    -- `U` is microlocally `H^s` on some `U₀ × Γ`, so an `S` singular only there, and microlocally
    -- `H^s` where `U` is, is microlocally `H^s` everywhere.
    obtain ⟨U₀, Γ, hU₀, hy, -, hΓ, hηΓ, hΓc, hU₀Γ⟩ :=
      Distribution.exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet (s := s) (T := U)
        (x := y) trivial hη fun hp ↦ by
          obtain ⟨ℓ, hℓ⟩ := Distribution.mem_vectorSobolevWaveFrontSet_iff.1 hp
          obtain ⟨w, rfl⟩ := (toDual ℂ _).surjective ℓ
          exact (Distribution.mem_sobolevWaveFrontSet_iff.1 hℓ).2.2 (hU w)
    refine ⟨U₀, Γ, hU₀, hy, hΓ, hηΓ, hΓc, fun S hS hSs v z ζ hζ ↦ ?_⟩
    have hS0 (p) : p ∉ S.vectorSobolevWaveFrontSet s := fun hp ↦ by
      have hp' := (hS (Distribution.vectorSobolevWaveFrontSet_subset_vectorWaveFrontSet s S hp)).1
      exact hU₀Γ p.1 hp'.1 p.2 hp'.2 (hSs s hp)
    exact Distribution.isMicrolocallySobolevAt_re_inner_of_notMem_vectorSobolevWaveFrontSet trivial
      hζ (hS0 _) (hS0 _) v

/-- **The wave front set of a conjugate-linear functional by elliptic test operators** (Hörmander
III, §18.1). For a functional `T` on the bundle tests of `F` with `T (i s) = -i T s`, a covector `ξ`
at `x` lies outside `WF(T)` exactly when some classical pseudodifferential operator
`Q : Γ(F) → Γ(F)` of order `0`, not characteristic at `ξ`, makes the transpose `T ∘ Q` smooth. -/
theorem notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM_of_conjLinear
    [SigmaCompactSpace M] (hT : ∀ s, T (I • s) = -(I * T s)) :
    TotalSpace.mk x ξ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) T ↔
      ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 0),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 Q ∧
        waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  refine ⟨exists_sectionPseudodifferentialDualCLM_of_notMem_waveFrontSet_of_conjLinear hT,
    fun ⟨Q, hQ, hQξ, hWF⟩ hp ↦ hQξ ?_⟩
  simpa [hWF] using
    waveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear hQ hT hp

/-- **The `H^s` wave front set of a conjugate-linear functional by elliptic test operators**
(Hörmander III, §18.1). For a functional `T` on the bundle tests of `F` with `T (i s) = -i T s` and
every real `m`, a covector `ξ` at `x` lies outside `WF_s(T)` exactly when some classical
pseudodifferential operator `Q : Γ(F) → Γ(F)` of order `m`, not characteristic at `ξ`, makes the
transpose `T ∘ Q` microlocally `H^{s - m}` at every covector. -/
theorem notMem_sobolevWaveFrontSet_iff_exists_sectionPseudodifferentialDualCLM_of_conjLinear
    [SigmaCompactSpace M] (hT : ∀ s, T (I • s) = -(I * T s)) {s : ℝ} (m : ℝ) :
    TotalSpace.mk x ξ ∉ sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s T ↔
      ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m Q ∧
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
          (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  refine
    ⟨fun h ↦ exists_sectionPseudodifferentialDualCLM_of_notMem_sobolevWaveFrontSet_of_conjLinear
      hT h m, fun ⟨Q, hQ, hQξ, hWF⟩ hp ↦ hQξ ?_⟩
  rw [← sub_add_cancel s m] at hp
  simpa [hWF] using
    sobolevWaveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear hQ _ hT hp

/-! ### Complex-linear functionals -/

omit [T2Space M] [FiniteDimensional ℂ W] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- The conjugate of a complex-linear functional is conjugate-linear. -/
private theorem conj_postcomp_I_smul (hT : ∀ s, T (I • s) = I * T s)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) W F) :
    conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T (I • s) =
      -(I * conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T s) := by
  simp only [ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply, hT]
  simp

/-- **Microlocal elliptic regularity for complex-linear functionals** (Hörmander III, §18.1). For a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` and a functional `T` on the bundle tests of
`F` with `T (i s) = i T s`, `WF(T) ⊆ WF(T ∘ P) ∪ -Char(P)`, where `-Char(P)` consists of the
covectors `ξ` with `-ξ ∈ Char(P)`. The transpose of `P` for a complex-bilinear pairing has the
principal symbol of `P` at `-ξ`, transposed, which is why the reflected set appears. -/
theorem waveFrontSet_subset_union_neg_sectionClassicalCharacteristicSet_of_complexLinear
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hT : ∀ s, T (I • s) = I * T s) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) T ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) ∪
        {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m P} := by
  intro p hp
  have h := waveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear
    hP (conj_postcomp_I_smul hT) (a := TotalSpace.mk p.proj (-p.snd))
    (mem_waveFrontSet_conj_postcomp_iff.2 (by simpa using hp))
  rw [sectionPseudodifferentialDualCLM_postcomp] at h
  exact h.imp (fun h ↦ by simpa using mem_waveFrontSet_conj_postcomp_iff.1 h) id

/-- **Microlocal Sobolev elliptic regularity for complex-linear functionals** (Hörmander III,
§18.1). For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, a functional `T`
on the bundle tests of `F` with `T (i s) = i T s` and every real `s`,
`WF_{s + m}(T) ⊆ WF_s(T ∘ P) ∪ -Char(P)`, where `-Char(P)` consists of the covectors `ξ` with
`-ξ ∈ Char(P)`. -/
theorem sobolevWaveFrontSet_subset_union_neg_sectionClassicalCharacteristicSet_of_complexLinear
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (hT : ∀ s, T (I • s) = I * T s) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s + m) T ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (sectionPseudodifferentialDualCLM P hP T) ∪
        {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m P} := by
  intro p hp
  have h := sobolevWaveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear
    hP s (conj_postcomp_I_smul hT) (a := TotalSpace.mk p.proj (-p.snd))
    (mem_sobolevWaveFrontSet_conj_postcomp_iff.2 (by simpa using hp))
  rw [sectionPseudodifferentialDualCLM_postcomp] at h
  exact h.imp (fun h ↦ by simpa using mem_sobolevWaveFrontSet_conj_postcomp_iff.1 h) id

/-- **The wave front set of a complex-linear functional by elliptic test operators** (Hörmander III,
§18.1). For a functional `T` on the bundle tests of `F` with `T (i s) = i T s`, a covector `ξ` at
`x` lies outside `WF(T)` exactly when some classical pseudodifferential operator `Q : Γ(F) → Γ(F)`
of order `0`, not characteristic at the reflected covector `-ξ`, makes the transpose `T ∘ Q` smooth.
-/
theorem notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM_of_complexLinear
    [SigmaCompactSpace M] (hT : ∀ s, T (I • s) = I * T s) :
    TotalSpace.mk x ξ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) T ↔
      ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 0),
        TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet 0 Q ∧
        waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  refine ⟨fun h ↦ ?_, fun ⟨Q, hQ, hQξ, hWF⟩ hp ↦ hQξ ?_⟩
  · -- The conjugate of `T` is regular at `-ξ`, and conjugation commutes with the transpose.
    obtain ⟨Q, hQ, hQξ, hWF⟩ :=
      exists_sectionPseudodifferentialDualCLM_of_notMem_waveFrontSet_of_conjLinear
        (x := x) (ξ := -ξ) (conj_postcomp_I_smul hT)
        (mem_waveFrontSet_conj_postcomp_iff.not.2 (by simpa using h))
    refine ⟨Q, hQ, hQξ, eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_⟩
    rw [sectionPseudodifferentialDualCLM_postcomp] at hWF
    exact eq_empty_iff_forall_notMem.1 hWF (TotalSpace.mk p.proj (-p.snd))
      (mem_waveFrontSet_conj_postcomp_iff.2 (by simpa using hp))
  · simpa [hWF] using
      waveFrontSet_subset_union_neg_sectionClassicalCharacteristicSet_of_complexLinear hQ hT hp

/-- **The `H^s` wave front set of a complex-linear functional by elliptic test operators**
(Hörmander III, §18.1). For a functional `T` on the bundle tests of `F` with `T (i s) = i T s` and
every real `m`, a covector `ξ` at `x` lies outside `WF_s(T)` exactly when some classical
pseudodifferential operator `Q : Γ(F) → Γ(F)` of order `m`, not characteristic at the reflected
covector `-ξ`, makes the transpose `T ∘ Q` microlocally `H^{s - m}` at every covector. -/
theorem notMem_sobolevWaveFrontSet_iff_exists_sectionPseudodifferentialDualCLM_of_complexLinear
    [SigmaCompactSpace M] (hT : ∀ s, T (I • s) = I * T s) {s : ℝ} (m : ℝ) :
    TotalSpace.mk x ξ ∉ sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s T ↔
      ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
        TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet m Q ∧
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
          (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  refine ⟨fun h ↦ ?_, fun ⟨Q, hQ, hQξ, hWF⟩ hp ↦ hQξ ?_⟩
  · -- The conjugate of `T` is regular at `-ξ`, and conjugation commutes with the transpose.
    obtain ⟨Q, hQ, hQξ, hWF⟩ :=
      exists_sectionPseudodifferentialDualCLM_of_notMem_sobolevWaveFrontSet_of_conjLinear
        (x := x) (ξ := -ξ) (conj_postcomp_I_smul hT)
        (mem_sobolevWaveFrontSet_conj_postcomp_iff.not.2 (by simpa using h)) m
    refine ⟨Q, hQ, hQξ, eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_⟩
    rw [sectionPseudodifferentialDualCLM_postcomp] at hWF
    exact eq_empty_iff_forall_notMem.1 hWF (TotalSpace.mk p.proj (-p.snd))
      (mem_sobolevWaveFrontSet_conj_postcomp_iff.2 (by simpa using hp))
  · rw [← sub_add_cancel s m] at hp
    simpa [hWF] using
      sobolevWaveFrontSet_subset_union_neg_sectionClassicalCharacteristicSet_of_complexLinear hQ _
        hT hp

end BundleTest

end TauCeti
