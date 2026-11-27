/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Adjoint
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Microlocality

/-!
# The transpose of a properly supported operator on distributions

Let `a` be a scalar symbol on `ℝⁿ` whose quantization has kernel supported within distance `R` of
the diagonal (`TauCeti.Symbol.HasNearDiagonalKernel a R`). Then `Op(a)` acts continuously on the
test functions (`TauCeti.Symbol.quantizeTestFunctionCLM`), so a distribution `T` can be composed
with it: the **transpose** of `Op(a)` sends `T` to the distribution

`φ ↦ T (Op(a) φ)`

(`TauCeti.Symbol.transposeDistribution`, `TauCeti.Symbol.transposeDistribution_apply`). This is
how a pseudodifferential operator acts on distribution densities, and on the continuous functionals
on the test functions of a manifold read in a chart. Up to complex conjugation it is the action of
the adjoint symbol `a*` (`TauCeti.Symbol.properAdjoint`): `φ ↦ T (Op(a) φ)` is the conjugate of
`Op(a*) (conj T)` (`TauCeti.Symbol.transposeDistribution_def`), since
`Op(a*)` acts on distributions by pairing with `conj (Op(a**) φ) = conj (Op(a) φ)`. Hence
microlocality of properly supported operators transposes: the transpose does not enlarge the wave
front set,

`WF(φ ↦ T (Op(a) φ)) ⊆ WF(T)`

(`TauCeti.Symbol.waveFrontSet_transposeDistribution_subset`).

On an open set `Ω`, the same holds for the compression `φ · Op(a) (ψ · ·)` of `Op(a)` by test
functions `φ` and `ψ` on `Ω`, for an arbitrary symbol `a`: a distribution `X` on `Ω` with
`X (χ) = D (φ · Op(a) (ψ χ))` for every test function `χ` has `WF(X) ⊆ WF(D)`
(`TauCeti.Symbol.waveFrontSet_subset_of_forall_apply_eq_complexPairing_mul`). The compression has
compactly supported kernel, so after cutting its kernel off near the diagonal it is the
quantization of a symbol with kernel near the diagonal. This is the form in which a
pseudodifferential operator on a manifold, a finite sum of chart quantizations
`(φ · Op(a) (ψ · (u ∘ e⁻¹))) ∘ e`, acts on distributions in a chart.

## Main declarations

* `TauCeti.Symbol.transposeDistribution`: the transpose `T ↦ T ∘ Op(a)` on distributions, with
  `TauCeti.Symbol.transposeDistribution_apply` and its complex-linear extension
  `TauCeti.Symbol.complexPairing_transposeDistribution`.
* `TauCeti.Symbol.waveFrontSet_transposeDistribution_subset`: the transpose does not enlarge the
  wave front set.
* `TauCeti.Symbol.waveFrontSet_subset_of_forall_apply_eq_complexPairing_mul`: neither does the
  transpose of a compression `φ · Op(a) (ψ · ·)` on an open set.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators act on distributions by transposition, and do not enlarge
  wave front sets).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008, Lecture I,
  Proposition 7.3.
-/

public section

noncomputable section

open Complex Set Metric TopologicalSpace Distribution
open scoped SchwartzMap Distributions ContDiff Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m}

/-! ### The transpose on distributions -/

/-- The **transpose** of a properly supported operator `Op(a)` on distributions: `T` is sent to
`φ ↦ T (Op(a) φ)` (`TauCeti.Symbol.transposeDistribution_apply`). It is defined as the complex
conjugate of the action `TauCeti.Symbol.quantizeDistribution` of the adjoint symbol
`TauCeti.Symbol.properAdjoint` on the conjugate of `T`. -/
def transposeDistribution (ha : a.HasNearDiagonalKernel R) :
    𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ) →L[ℝ] 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ) :=
  mapCLM conjCLE.toContinuousLinearMap ∘L
    (quantizeDistribution (ha.properAdjoint (lt_add_one R))).restrictScalars ℝ ∘L
      mapCLM conjCLE.toContinuousLinearMap

/-- The transpose is the conjugate of the action of the adjoint symbol on the conjugate. -/
theorem transposeDistribution_def (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    transposeDistribution ha T = mapCLM conjCLE.toContinuousLinearMap
      (quantizeDistribution (ha.properAdjoint (lt_add_one R))
        (mapCLM conjCLE.toContinuousLinearMap T)) :=
  (rfl)

/-- **The transpose pairs with a test function `φ` as `T` with `Op(a) φ`.** -/
@[simp]
theorem transposeDistribution_apply (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    transposeDistribution ha T φ =
      T.complexPairing
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM φ)) := by
  rw [transposeDistribution_def, mapCLM_apply, quantizeDistribution_apply,
    complexPairing_mapCLM_conjCLE, adjointTestFunctionCLM_properAdjoint ha (lt_add_one R)]
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, RCLike.conj_conj]
  congr 1
  ext x
  simp

/-- The complex-linear extension of the transpose pairs with a complex test function `ψ` as `T`
with `Op(a) ψ`. -/
@[simp]
theorem complexPairing_transposeDistribution (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (transposeDistribution ha T).complexPairing ψ =
      T.complexPairing (quantizeTestFunctionCLM ha ψ) := by
  -- Split `ψ` into its real and imaginary parts, on which the transpose is given by its values.
  conv_rhs => rw [← TestFunction.postcompCLM_re_add_I_smul_im ψ]
  rw [map_add, map_smul, map_add, map_smul, complexPairing_apply, transposeDistribution_apply,
    transposeDistribution_apply, smul_eq_mul]

/-- **The transpose does not enlarge the wave front set**: `WF(φ ↦ T (Op(a) φ)) ⊆ WF(T)`. -/
theorem waveFrontSet_transposeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (transposeDistribution ha T).waveFrontSet ⊆ T.waveFrontSet := by
  rintro ⟨x, ξ⟩ h
  rw [transposeDistribution_def, waveFrontSet_conj] at h
  have h' := waveFrontSet_quantizeDistribution_subset _ _ h
  rw [waveFrontSet_conj] at h'
  simpa using h'

/-! ### Compressions on an open set -/

/-- A kernel cutoff equal to `1` at all differences `x - y` of points `x ∈ K` and `y ∈ L` of two
compact sets, supported in a ball. -/
private theorem exists_support_subset_ball_and_eq_one {K L : Set (CoordinateSpace n)}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ (χ₀ : 𝓢(CoordinateSpace n, ℂ)) (R : ℝ), Function.support χ₀ ⊆ ball 0 R ∧
      ∀ x ∈ K, ∀ y ∈ L, χ₀ (x - y) = 1 := by
  obtain ⟨r, hr⟩ := ((hK.prod hL).image continuous_sub).isBounded.subset_closedBall 0
  let b : ContDiffBump (0 : CoordinateSpace n) :=
    ⟨max r 0 + 1, max r 0 + 2, by positivity, by linarith⟩
  have hb : ContDiff ℝ ∞ fun z ↦ (b z : ℂ) := ofRealCLM.contDiff.comp b.contDiff
  refine ⟨(b.hasCompactSupport.comp_left ofReal_zero).toSchwartzMap hb, max r 0 + 2,
    fun z hz ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [← b.support_eq]
    simpa using hz
  · have hxy : x - y ∈ closedBall (0 : CoordinateSpace n) b.rIn :=
      closedBall_subset_closedBall (by simp [b]; linarith [le_max_left r 0])
        (hr ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
    simp [b.one_of_mem_closedBall hxy]

/-- The kernel cutoff by `χ₀` of `φ a` quantizes at `y` to `φ(y) Op(a) g (y)`, if `χ₀(y - z) = 1`
wherever `g(z) ≠ 0`. -/
private theorem quantizeSchwartzValue_kernelCutoff_smulLeft {φ : CoordinateSpace n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (χ₀ : 𝓢(CoordinateSpace n, ℂ)) (a : Symbol n ℂ ℂ m)
    (g : 𝓢(CoordinateSpace n, ℂ)) {y : CoordinateSpace n}
    (h : φ y ≠ 0 → ∀ z, g z ≠ 0 → χ₀ (y - z) = 1) :
    quantizeSchwartzValue (kernelCutoff χ₀ (smulLeft hφ a)).coefficient g y =
      φ y * quantizeSchwartzValue a.coefficient g y := by
  rw [quantizeSchwartzValue_kernelCutoff, quantizeSchwartzValue_smulLeft, smul_eq_mul]
  rcases eq_or_ne (φ y) 0 with hy | hy
  · simp [hy]
  congr 2
  ext z
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  rcases eq_or_ne (g z) 0 with hz | hz
  · simp [hz]
  · rw [h hy z hz, one_smul]

variable {Ω : Opens (CoordinateSpace n)}

/-- **The transpose of a compression does not enlarge the wave front set.** Let `φ` and `ψ` be test
functions on an open set `Ω` and `a` a symbol. If a distribution `X` on `Ω` pairs with every test
function `χ` as a distribution `D` with the compression `φ · Op(a) (ψ χ)`,

`X (χ) = D (φ · Op(a) (ψ χ))`,

then `WF(X) ⊆ WF(D)`. -/
theorem waveFrontSet_subset_of_forall_apply_eq_complexPairing_mul (φ ψ : 𝓓(Ω, ℝ))
    (a : Symbol n ℂ ℂ m) {D X : 𝓓'(Ω, ℂ)}
    (hX : ∀ (χ : 𝓓(Ω, ℝ)) (w : 𝓢(CoordinateSpace n, ℂ)) (f : 𝓓(Ω, ℂ)),
      (∀ y, w y = ((ψ y * χ y : ℝ) : ℂ)) →
        (∀ y, f y = φ y * quantizeSchwartzValue a.coefficient w y) → X χ = D.complexPairing f) :
    X.waveFrontSet ⊆ D.waveFrontSet := by
  -- Cut `D` off by `φ₁ = 1` near the support of `φ` to a distribution `D'` on the whole space.
  obtain ⟨φ₁, hφ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := Ω)
    φ.hasCompactSupport.isCompact φ.tsupport_subset
  have hφ₁Ω : tsupport φ₁ ∩ ((⊤ : Opens (CoordinateSpace n)) : Set _) ⊆ Ω :=
    fun y hy ↦ φ₁.tsupport_subset hy.1
  let D' : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ) := cutoffCLM φ₁.contDiff hφ₁Ω D
  -- Cut off the kernel of `φ · Op(a)` near the diagonal, without changing it on inputs supported
  -- in the support of `ψ`.
  obtain ⟨χ₀, R, hχ₀, hχ₀1⟩ := exists_support_subset_ball_and_eq_one
    φ.hasCompactSupport.isCompact ψ.hasCompactSupport.isCompact
  have hφc : ContDiff ℝ ∞ fun y ↦ (φ y : ℂ) := ofRealCLM.contDiff.comp φ.contDiff
  have hc := hasNearDiagonalKernel_kernelCutoff χ₀ hχ₀ (smulLeft hφc a)
  -- On `Ω`, `X` is `ψ` times the transpose of `Op(c)` applied to `D'`.
  have hX' : (restrictCLM (smulLeftCLM ψ.contDiff (transposeDistribution hc D')) : 𝓓'(Ω, ℂ)) =
      X := by
    ext χ
    -- The test function `ψ χ` on the whole space.
    let g : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM
      (TestFunction.smulLeftCLM ψ.contDiff (TestFunction.monoCLM ℝ χ))
    have hg (y : CoordinateSpace n) : g y = ((ψ y * χ y : ℝ) : ℂ) := by
      simp [g, TestFunction.monoCLM_apply, show Ω ≤ ⊤ from le_top]
    simp only [restrictCLM_apply, smulLeftCLM_apply, transposeDistribution_apply, D',
      complexPairing_cutoffCLM]
    refine (hX χ (g.hasCompactSupport.toSchwartzMap g.contDiff) _ (by simpa using hg)
      fun y ↦ ?_).symm
    rw [TestFunction.cutoffCLM_apply, quantizeTestFunctionCLM_apply,
      quantizeSchwartzValue_kernelCutoff_smulLeft hφc _ _ _ fun hy z hz ↦ hχ₀1 _
        (subset_tsupport _ (by simpa using hy)) _ (subset_tsupport _ fun h ↦ hz (by simp [h]))]
    rcases eq_or_ne (φ y) 0 with hy | hy
    · simp [hy]
    · rw [hφ₁.self_of_nhdsSet y (subset_tsupport _ hy), one_smul]
  -- `D'` agrees with `φ₁ D` on `Ω`.
  have hD' : (restrictCLM D' : 𝓓'(Ω, ℂ)) = smulLeftCLM φ₁.contDiff D := by
    ext χ
    simp only [D', restrictCLM_apply, cutoffCLM_apply, smulLeftCLM_apply]
    congr 1
    ext y
    simp [TestFunction.monoCLM_apply, show Ω ≤ ⊤ from le_top]
  rintro ⟨y, ξ⟩ h
  rw [mem_waveFrontSet_iff] at h ⊢
  obtain ⟨hy, hξ, hns⟩ := h
  refine ⟨hy, hξ, fun hs ↦ hns ?_⟩
  rw [← hX', isMicrolocallySmoothAt_restrictCLM_iff le_top hy]
  refine IsMicrolocallySmoothAt.smulLeftCLM ?_ _
  refine isMicrolocallySmoothAt_of_notMem_waveFrontSet (mem_univ y) hξ fun h ↦ ?_
  refine (mem_waveFrontSet_iff.1 (waveFrontSet_transposeDistribution_subset hc D' h)).2.2 ?_
  rw [← isMicrolocallySmoothAt_restrictCLM_iff (Ω' := Ω) le_top hy, hD']
  exact hs.smulLeftCLM _

end Symbol

end TauCeti
