/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.BundleTest
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Analysis.Pseudodifferential.ProperSupport.Transpose
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Pseudodifferential operators on a compact manifold do not enlarge wave front sets

Let `M` be a compact manifold modelled on `ℝⁿ` and `P` a classical pseudodifferential operator of
order `m` on `M` (`TauCeti.classicalPseudodifferentialOperators`). It acts continuously on the test
functions of `M` (`TauCeti.BundleTest.pseudodifferentialCLM`), and hence by transposition on the
continuous linear functionals `T` on them, such as the distribution densities on `M`:
`T ↦ T ∘ P` (`TauCeti.BundleTest.pseudodifferentialDualCLM`). This file proves that the transpose
is **microlocal**: if `T` is microlocally smooth at a nonzero covector `ξ`, so is `T ∘ P`
(`TauCeti.BundleTest.IsMicrolocallySmoothAt.pseudodifferentialDualCLM`), so that

`WF(T ∘ P) ⊆ WF(T)`

(`TauCeti.BundleTest.waveFrontSet_pseudodifferentialDualCLM_subset`), and the singular support of
`T ∘ P` lies in that of `T`
(`TauCeti.BundleTest.singularSupport_pseudodifferentialDualCLM_subset`). Here the wave front set
of a functional on test functions is that of `TauCeti.BundleTest.waveFrontSet`, read on its
components in charts. For differential operators this is
`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_subset`.

## The argument

On a compact manifold of positive dimension `P` is a finite sum of chart quantizations
(`TauCeti.exists_eq_sum_chartQuantization`), the operators

`Q u = (φ · Op(a) (ψ · (u ∘ e⁻¹))) ∘ e`

for a chart `e` of the maximal atlas, cutoffs `φ`, `ψ` in its target and a classical symbol `a`.
So it suffices to treat one of them. Outside the chart source, `T ∘ Q` does not see a
neighbourhood of the point: it is unchanged by multiplication with a cutoff `f` equal to `1` near
`e⁻¹(supp ψ)` and supported in the chart source, and such a multiple is microlocally smooth off
the support of `f`.

At a point of the chart source, read everything in the chart `e`. A test function `g` on the chart
target, extended to `M` through `e`, is sent by `Q` to the extension of `φ · Op(a) (ψ g)`. The
functional `T` is real, and on the extension of a complex test function `f` it is the real part
of `D (f)`, where `D = S₁ - i Sᵢ` is assembled from the components `S₁`, `Sᵢ` of `T` along `1`
and `i`. Likewise the components `C₁`, `Cᵢ` of `T ∘ Q` assemble to `X = C₁ - i Cᵢ`, and these
two facts say exactly that

`X (χ) = D (φ · Op(a) (ψ χ))`

for every test function `χ` on the chart target. The transpose of a compression does not enlarge
the wave front set (`TauCeti.Symbol.waveFrontSet_subset_of_forall_apply_eq_complexPairing_mul`),
so `WF(X) ⊆ WF(D)`. Since the components of `T` are real, `D` is microlocally smooth at `(y, ±η)`
when `T` is microlocally smooth at the covector read as `η` at `y`. Then so is `X`, and every
component of `T ∘ Q`, being the real part `Re (v X) = (v X + conj (v X)) / 2` for some `v ∈ ℂ`, is
microlocally smooth at `(y, η)`.

## Main results

* `TauCeti.BundleTest.IsMicrolocallySmoothAt.pseudodifferentialDualCLM`: microlocal smoothness at
  a nonzero covector is preserved by the transpose of a pseudodifferential operator.
* `TauCeti.BundleTest.waveFrontSet_pseudodifferentialDualCLM_subset`: `WF(T ∘ P) ⊆ WF(T)`.
* `TauCeti.BundleTest.singularSupport_pseudodifferentialDualCLM_subset`: the singular support of
  `T ∘ P` lies in that of `T`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators on manifolds act on distributions and do not enlarge wave
  front sets).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008, Lecture I,
  Proposition 7.3 and §8.
-/

public section

noncomputable section

open Set Complex Bundle TopologicalSpace Distribution InnerProductSpace
open scoped ContDiff Manifold Distributions SchwartzMap Topology CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] {m : ℝ}

/-! ### A chart quantization in its chart -/

section Chart

variable [MemTrivializationAtlas (Trivial.trivialization M ℂ)]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

/-- Test functions on the chart target, extended to test functions on `M` through the chart. -/
private abbrev chartTest :
    𝓓(⟨e.target, e.open_target⟩, ℂ) →L[ℝ] BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) :=
  (Trivial.trivialization M ℂ).chartTestCLM e (contMDiffOn_of_mem_maximalAtlas he) (by simp)

/-- A chart quantization sends the extension of a test function `g` on the chart target to the
extension of `φ · Op(a) (ψ g)`. -/
private theorem pseudodifferentialCLM_chartTest (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) {g f : 𝓓(⟨e.target, e.open_target⟩, ℂ)}
    {w : 𝓢(CoordinateSpace n, ℂ)} (hw : ∀ y, w y = ψ y • g y)
    (hf : ∀ y, f y = φ y • quantizeSchwartzValue a.toSymbol.coefficient w y) :
    pseudodifferentialCLM (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ ψ a)
      (chartTest he g) = chartTest he f := by
  refine BundleTest.ext fun p ↦ ?_
  rw [← contMDiffMapEquiv_apply, contMDiffMapEquiv_pseudodifferentialCLM, ← contMDiffMapEquiv_apply]
  by_cases hp : p ∈ e.source
  · rw [e.chartQuantization_apply_of_mem he φ ψ a _ (v := w) (fun y ↦ ?_) hp,
      contMDiffMapEquiv_apply, Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hp,
      Trivial.symmL_trivialization, hf]
    · rfl
    rw [hw, contMDiffMapEquiv_apply]
    by_cases hy : y ∈ e.target
    · rw [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ (e.map_target hy), e.right_inv hy,
        Trivial.symmL_trivialization]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (ψ.tsupport_subset h)]
  · rw [e.chartQuantization_apply_of_notMem he φ ψ a _ hp, contMDiffMapEquiv_apply,
      Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hp]

/-- The components along `1` and `i` of a real functional `T` in the chart, assembled into the
complex distribution `S₁ - i Sᵢ`. -/
private abbrev complexComponent (T : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →L_c[ℝ] ℝ) :
    𝓓'(⟨e.target, e.open_target⟩, ℂ) :=
  (Trivial.trivialization M ℂ).chartComponent e (contMDiffOn_of_mem_maximalAtlas he) (by simp) T 1 +
    (-I) • (Trivial.trivialization M ℂ).chartComponent e (contMDiffOn_of_mem_maximalAtlas he)
      (by simp) T I

omit [CompactSpace M] in
/-- A real functional `T` on the extension of a complex test function `f` is the real part of
`(S₁ - i Sᵢ) (f)`. -/
private theorem apply_chartTest_eq_re
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →L_c[ℝ] ℝ)
    (f : 𝓓(⟨e.target, e.open_target⟩, ℂ)) :
    T (chartTest he f) = ((complexComponent he T).complexPairing f).re := by
  -- `f = (re f) • 1 + (im f) • i`.
  have hf : f = TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℂ))
      (TestFunction.postcompCLM (𝕜 := ℝ) reCLM f) +
      TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ I)
        (TestFunction.postcompCLM (𝕜 := ℝ) imCLM f) := by
    ext y
    simp
  conv_lhs => rw [hf]
  simp [complexPairing_apply, Trivialization.chartComponent_apply]

omit [CompactSpace M] in
/-- Every component of a real functional `S` in the chart is the real part of a complex multiple of
`S₁ - i Sᵢ`: the component along `v` is `Re (v (S₁ - i Sᵢ))`. -/
private theorem chartComponent_eq_mapCLM_smul_complexComponent
    (S : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →L_c[ℝ] ℝ) (v : ℂ) :
    (Trivial.trivialization M ℂ).chartComponent e (contMDiffOn_of_mem_maximalAtlas he) (by simp) S
      v = mapCLM (ofRealCLM ∘L reCLM) (v • complexComponent he S) := by
  ext χ
  -- `χ v = (re v) (χ • 1) + (im v) (χ • i)`.
  have hχ : TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) χ =
      v.re • TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℂ)) χ +
        v.im • TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ I) χ := by
    ext y
    apply Complex.ext <;> simp [mul_comm]
  simp [Trivialization.chartComponent_apply, hχ]

omit [CompactSpace M] in
/-- If `S₁ - i Sᵢ` is microlocally smooth at `(y, η)` and at `(y, -η)`, then every component of the
real functional `S` in the chart is microlocally smooth at `(y, η)`. -/
private theorem isMicrolocallySmoothAt_chartComponent_of_complexComponent
    {S : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →L_c[ℝ] ℝ} {y η : CoordinateSpace n}
    (h : (complexComponent he S).IsMicrolocallySmoothAt y η)
    (h' : (complexComponent he S).IsMicrolocallySmoothAt y (-η)) (v : ℂ) :
    ((Trivial.trivialization M ℂ).chartComponent e (contMDiffOn_of_mem_maximalAtlas he) (by simp) S
      v).IsMicrolocallySmoothAt y η := by
  rw [chartComponent_eq_mapCLM_smul_complexComponent, mapCLM_ofRealCLM_comp_reCLM]
  refine ((h.smul v).add ?_).smul _
  rw [isMicrolocallySmoothAt_conj_iff]
  exact h'.smul v

omit [CompactSpace M] in
/-- If every component of the real functional `T` in the chart is microlocally smooth at `(y, η)`,
then `S₁ - i Sᵢ` is microlocally smooth at `(y, η)` and, since the components are real, at
`(y, -η)`. -/
private theorem isMicrolocallySmoothAt_complexComponent
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →L_c[ℝ] ℝ} {y η : CoordinateSpace n}
    (h : ∀ v, ((Trivial.trivialization M ℂ).chartComponent e (contMDiffOn_of_mem_maximalAtlas he)
      (by simp) T v).IsMicrolocallySmoothAt y η) {ζ : CoordinateSpace n} (hζ : ζ = η ∨ ζ = -η) :
    (complexComponent he T).IsMicrolocallySmoothAt y ζ := by
  have hT (v : ℂ) : ((Trivial.trivialization M ℂ).chartComponent e
      (contMDiffOn_of_mem_maximalAtlas he) (by simp) T v).IsMicrolocallySmoothAt y ζ := by
    rcases hζ with rfl | rfl
    · exact h v
    · rw [← isMicrolocallySmoothAt_conj_iff, Trivialization.mapCLM_conj_chartComponent]
      exact h v
  exact (hT 1).add ((hT I).smul (-I))

/-- In the chart, the components of the transpose `T ∘ Q` of a chart quantization `Q` assemble to
the transpose of the compression `φ · Op(a) (ψ ·)` applied to those of `T`:
`(S₁ - i Sᵢ)(T ∘ Q) (χ) = (S₁ - i Sᵢ)(T) (φ · Op(a) (ψ χ))`. -/
private theorem complexComponent_pseudodifferentialDualCLM_apply
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →L_c[ℝ] ℝ)
    (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {w : 𝓢(CoordinateSpace n, ℂ)}
    {f : 𝓓(⟨e.target, e.open_target⟩, ℂ)} (hw : ∀ y, w y = ((ψ y * χ y : ℝ) : ℂ))
    (hf : ∀ y, f y = φ y * quantizeSchwartzValue a.toSymbol.coefficient w y) :
    complexComponent he (pseudodifferentialDualCLM
      (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ ψ a) T) χ =
      (complexComponent he T).complexPairing f := by
  set S := pseudodifferentialDualCLM
    (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ ψ a) T
  set C := (Trivial.trivialization M ℂ).chartComponent e (contMDiffOn_of_mem_maximalAtlas he)
    (by simp) S
  -- The component of `T ∘ Q` along `v` is `Re (v (S₁ - i Sᵢ)(T) (φ · Op(a) (ψ χ)))`.
  have hC (v : ℂ) : C v χ = ((v * (complexComponent he T).complexPairing f).re : ℂ) := by
    simp only [C, S, Trivialization.chartComponent_apply, pseudodifferentialDualCLM_apply]
    rw [pseudodifferentialCLM_chartTest he φ ψ a (w := v • w) (f := v • f) (fun y ↦ ?_)
      (fun y ↦ ?_), apply_chartTest_eq_re, map_smul, smul_eq_mul]
    · simp [hw, mul_comm, mul_left_comm]
    · simp [hf, quantizeSchwartzValue_smul_right, mul_left_comm]
  have hS : complexComponent he S χ = C 1 χ + -I * C I χ := by
    simp [C, complexComponent]
  rw [hS, hC, hC]
  apply Complex.ext <;> simp

/-- **A chart quantization in its chart.** At a point `x` of the chart source and a nonzero
covector `ξ` at which `T` is microlocally smooth, the transpose `T ∘ Q` of a chart quantization
`Q` is microlocally smooth. -/
private theorem isMicrolocallySmoothAt_pseudodifferentialDualCLM_chartQuantization_of_mem
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →L_c[ℝ] ℝ} {x : M}
    (hx : x ∈ e.source) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : IsMicrolocallySmoothAt T x ξ) :
    IsMicrolocallySmoothAt (pseudodifferentialDualCLM
      (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ ψ a) T) x ξ := by
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas he
  have hct : e.source ⊆ (Trivial.trivialization M ℂ).baseSet := by simp
  -- Read microlocal smoothness in the chart `e`, at the covector `η` at `e x`.
  set η := (toDual ℝ (CoordinateSpace n)).symm
    (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) e.symm (e x))
  have hη : η ≠ 0 := mt (e.toDual_symm_comp_mfderiv_symm_eq_zero_iff hc hcs hx).1 hξ
  rw [isMicrolocallySmoothAt_iff _ hc hcs hct hx] at h ⊢
  -- `S₁ - i Sᵢ` of `T ∘ Q` is the transpose of a compression applied to that of `T`, so it is
  -- microlocally smooth at `(e x, ±η)`.
  have hWF := Symbol.waveFrontSet_subset_of_forall_apply_eq_complexPairing_mul φ ψ a.toSymbol
    fun χ _ _ hw hf ↦ complexComponent_pseudodifferentialDualCLM_apply he φ ψ a T χ hw hf
  have hS {ζ : CoordinateSpace n} (hζ : ζ = η ∨ ζ = -η) :
      (complexComponent he (pseudodifferentialDualCLM
        (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ ψ a) T))
        |>.IsMicrolocallySmoothAt (e x) ζ :=
    isMicrolocallySmoothAt_of_notMem_waveFrontSet (e.map_source hx)
      (by rcases hζ with rfl | rfl <;> simpa) fun hm ↦
        (Distribution.mem_waveFrontSet_iff.1 (hWF hm)).2.2
          (isMicrolocallySmoothAt_complexComponent he h hζ)
  exact isMicrolocallySmoothAt_chartComponent_of_complexComponent he (hS (.inl rfl))
    (hS (.inr rfl))

omit [MemTrivializationAtlas (Trivial.trivialization M ℂ)] in
/-- **A chart quantization away from its chart.** At a point outside the chart source, the
transpose `T ∘ Q` of a chart quantization `Q` is microlocally smooth at every covector. -/
private theorem isMicrolocallySmoothAt_pseudodifferentialDualCLM_chartQuantization_of_notMem
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →L_c[ℝ] ℝ) {x : M}
    (hx : x ∉ e.source) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    IsMicrolocallySmoothAt (pseudodifferentialDualCLM
      (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ ψ a) T) x ξ := by
  -- A cutoff `f` on `M`, equal to `1` near `e⁻¹(supp ψ)` and supported in the chart source.
  obtain ⟨ψ₁, hψ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  set f := e.cutoffPullback he ψ₁ 1
  have hxf : x ∉ tsupport f := fun hf ↦ by
    obtain ⟨y, hy, rfl⟩ := e.tsupport_cutoffPullback_subset he ψ₁ 1 hf
    exact hx (e.map_target (ψ₁.tsupport_subset hy))
  set S := pseudodifferentialDualCLM
    (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ ψ a) T
  -- `Q` only sees its input over `e⁻¹(supp ψ)`, where `f = 1`, so `T ∘ Q` is unchanged by `f`.
  have hS : smulLeftDualCLM f S = S := by
    ext u
    rw [smulLeftDualCLM_apply, pseudodifferentialDualCLM_apply, pseudodifferentialDualCLM_apply]
    congr 1
    refine BundleTest.ext fun p ↦ ?_
    rw [← contMDiffMapEquiv_apply, contMDiffMapEquiv_pseudodifferentialCLM,
      ← contMDiffMapEquiv_apply, contMDiffMapEquiv_pseudodifferentialCLM]
    by_cases hp : p ∈ e.source
    · rw [e.chartQuantization_apply_of_mem he φ ψ a _
          (v := e.cutoffPushforwardSchwartz he ψ (contMDiffMapEquiv _ M ℂ u)) (fun y ↦ ?_) hp,
        e.chartQuantization_apply_of_mem he φ ψ a _
          (fun y ↦ e.cutoffPushforwardSchwartz_apply he ψ _ y) hp]
      rw [e.cutoffPushforwardSchwartz_apply he, contMDiffMapEquiv_apply, contMDiffMapEquiv_apply,
        smulLeftCLM_apply]
      by_cases hy : y ∈ tsupport ψ
      · have hyt := ψ.tsupport_subset hy
        rw [e.cutoffPullback_one_apply_of_mem he _ (e.map_target hyt), e.right_inv hyt,
          hψ₁.self_of_nhdsSet y hy, one_smul]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · rw [e.chartQuantization_apply_of_notMem he φ ψ a _ hp,
        e.chartQuantization_apply_of_notMem he φ ψ a _ hp]
  rw [← hS, isMicrolocallySmoothAt_def]
  exact isMicrolocallyAt_smulLeftDualCLM_of_notMem_tsupport _
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt S hxf ξ

end Chart

/-! ### Microlocality -/

variable {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
  C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- **Pseudodifferential operators are microlocal.** On a compact manifold, if a functional `T` on
the test functions is microlocally smooth at a nonzero covector `ξ`, then so is its transpose
`T ∘ P` by a classical pseudodifferential operator `P`. -/
theorem IsMicrolocallySmoothAt.pseudodifferentialDualCLM
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : IsMicrolocallySmoothAt T x ξ) :
    IsMicrolocallySmoothAt (pseudodifferentialDualCLM hP T) x ξ := by
  have : MemTrivializationAtlas (Trivial.trivialization M ℂ) := ⟨mem_singleton _⟩
  -- In dimension zero every covector vanishes.
  have hn : n ≠ 0 := by
    rintro rfl
    refine hξ (ContinuousLinearMap.ext fun v ↦ ?_)
    have hv : v = 0 := Subsingleton.elim (α := CoordinateSpace 0) v 0
    rw [hv, map_zero, _root_.zero_apply]
  have : NeZero n := ⟨hn⟩
  -- `P` is a finite sum of chart quantizations `Qᵢ`, and `T ∘ P = ∑ᵢ T ∘ Qᵢ`.
  obtain ⟨k, e, he, φ, ψ, a, rfl⟩ := exists_eq_sum_chartQuantization hP
  obtain ⟨_, hQ⟩ : ∃ hQ : ∑ i, (e i).chartQuantization (he i) (φ i) (ψ i) (a i) ∈
      classicalPseudodifferentialOperators m, IsMicrolocallySmoothAt
        (pseudodifferentialDualCLM hQ T) x ξ := by
    refine Finset.sum_induction _ (fun Q ↦ ∃ hQ : Q ∈ classicalPseudodifferentialOperators m,
      IsMicrolocallySmoothAt (pseudodifferentialDualCLM hQ T) x ξ) ?_ ?_ fun i _ ↦ ?_
    · rintro Q Q' ⟨hQ, hQT⟩ ⟨hQ', hQ'T⟩
      refine ⟨add_mem hQ hQ', ?_⟩
      rw [pseudodifferentialDualCLM_add hQ hQ']
      exact hQT.add hQ'T
    · refine ⟨zero_mem _, ?_⟩
      have h0 : pseudodifferentialDualCLM (zero_mem (classicalPseudodifferentialOperators
          (M := M) m)) T = 0 := by
        ext u
        have hu : pseudodifferentialCLM (zero_mem (classicalPseudodifferentialOperators (M := M) m))
            u = 0 := BundleTest.ext fun p ↦ by
          rw [← contMDiffMapEquiv_apply, contMDiffMapEquiv_pseudodifferentialCLM]
          simp
        simp [hu]
      rw [h0]
      exact isMicrolocallySmoothAt_zero x ξ
    · refine ⟨(e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) (φ i) (ψ i)
        (a i), ?_⟩
      by_cases hx : x ∈ (e i).source
      · exact isMicrolocallySmoothAt_pseudodifferentialDualCLM_chartQuantization_of_mem (he i) _ _ _
          hx hξ h
      · exact isMicrolocallySmoothAt_pseudodifferentialDualCLM_chartQuantization_of_notMem (he i) _
          _ _ T hx ξ
  exact hQ

/-- **Pseudodifferential operators do not enlarge wave front sets.** On a compact manifold, the
wave front set of the transpose `T ∘ P` of a functional `T` on the test functions by a classical
pseudodifferential operator `P` lies in the wave front set of `T`. -/
theorem waveFrontSet_pseudodifferentialDualCLM_subset
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →L_c[ℝ] ℝ) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) (pseudodifferentialDualCLM hP T) ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) T :=
  fun _ hp ↦ mem_waveFrontSet_iff.2 ⟨(mem_waveFrontSet_iff.1 hp).1,
    fun h ↦ (mem_waveFrontSet_iff.1 hp).2 (h.pseudodifferentialDualCLM hP
      (mem_waveFrontSet_iff.1 hp).1)⟩

/-- **Pseudodifferential operators do not enlarge singular supports.** On a compact manifold, the
singular support of the transpose `T ∘ P` of a functional `T` on the test functions by a classical
pseudodifferential operator `P` lies in the singular support of `T`. -/
theorem singularSupport_pseudodifferentialDualCLM_subset
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →L_c[ℝ] ℝ) :
    singularSupport 𝓘(ℝ, CoordinateSpace n) (pseudodifferentialDualCLM hP T) ⊆
      singularSupport 𝓘(ℝ, CoordinateSpace n) T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet]
  exact image_mono (waveFrontSet_pseudodifferentialDualCLM_subset hP T)

end TauCeti.BundleTest
