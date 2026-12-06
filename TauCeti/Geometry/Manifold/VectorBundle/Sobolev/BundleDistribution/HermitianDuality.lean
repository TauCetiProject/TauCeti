/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.MetricDuality
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.ComplexStructure
import TauCeti.Geometry.Symplectic.Complex.Module.Basic

/-!
# Hermitian duality of the Bessel-potential spaces of a complex vector bundle

Let `V → M` be a smooth complex vector bundle over a compact manifold without boundary modelled on
`E`, let `1 < p < ∞` and `1 / p + 1 / q = 1`, and let `μ` be a smooth density on `M` without zeros.
A smooth Hermitian metric on `V` is a smooth real fibre metric `g` invariant under multiplication
by `i`, `g(i v, i w) = g(v, w)`; its Hermitian form is `⟪v, w⟫ = g(v, w) + i g(i v, w)`
(`Bundle.ContMDiffRiemannianMetric.complexInnerProductSpace_inner`), conjugate linear in `v` and
complex linear in `w`. The real metric duality
`TauCeti.SquareChartPartition.exists_besselPotentialDualEquiv_of_contMDiffRiemannianMetric`
identifies `H^{-s,q}(V)` with the real continuous dual of `H^{s,p}(V)`, extending
`(ψ, φ) ↦ ∫ g(φ, ψ) μ`. This file gives its Hermitian (Riesz) form.

Multiplication by `i` is an almost complex structure `J` on both spaces
(`TauCeti.SquareChartPartition.besselPotentialComplexStructureL`), and the complex-linear
continuous functionals on `H^{s,p}(V)` are the continuous real-linear maps `f : H^{s,p}(V) → ℂ`
with `f (J T) = i f T`. The theorem
`TauCeti.SquareChartPartition.exists_besselPotentialHermitianPairing_of_contMDiffRiemannianMetric`
gives a continuous real-bilinear pairing `h : H^{-s,q}(V) × H^{s,p}(V) → ℂ` such that

* `h` is complex linear in its second argument and conjugate linear in its first:
  `h S (J T) = i h S T` and `h (J S) T = -i h S T`;
* every complex-linear continuous functional on `H^{s,p}(V)` is `h S` for exactly one `S`, so
  `S ↦ h S` is a conjugate-linear bijection of `H^{-s,q}(V)` onto the complex dual of
  `H^{s,p}(V)`;
* `h` extends the `L²` pairing of sections `(ψ, φ) ↦ ∫ ⟪ψ, φ⟫ μ`: if `S` represents the
  distributional section of a locally integrable section `ψ` and `T` that of a test `φ`, then
  `h S T = ∫ g(ψ, φ) μ + i ∫ g(i ψ, φ) μ`.

This is the comparison of the density duality with the Hermitian metric, consistent with the
convention of Mathlib's inner products, which are conjugate linear in the first argument.

## The argument

Let `e` be the real metric duality. The structure `J` is skew for `e`:
`e (J S) T = -e S (J T)`. On a test `φ` this is the pointwise identity `g(φ, i w) = -g(i φ, w)`,
which follows from the invariance of `g`
(`TauCeti.AlmostComplexStructure.bilinForm_apply_left_eq_neg_apply_right`), and tests are dense
in `H^{s,p}(V)`
(`TauCeti.SquareChartPartition.exists_denseRange_bundleTestToBesselPotentialSpace`). The pairing
is `h S T = e S T + i e (J S) T`. Its real part is `e S T`, so `S` is determined by `h S`, and a
complex-linear functional `f` is `h S` for the `S` with `e S = re ∘ f`, since
`e (J S) T = -re f (J T) = -re (i f T) = im f T`.

## Main results

* `exists_besselPotentialHermitianPairing_of_contMDiffRiemannianMetric` in the namespace
  `TauCeti.SquareChartPartition`: the Hermitian duality of `H^{-s,q}(V)` and `H^{s,p}(V)`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds and the duality of `H^s` and `H^{-s}` through the `L²`
  pairing of a fibre metric and a smooth positive density).
* D. Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, §1.2 (Hermitian structures
  and their real parts).
-/

public section

noncomputable section

open Bundle Set
open scoped ENNReal Manifold ContDiff

universe u

namespace TauCeti.SquareChartPartition

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ κ' : Type*} [Fintype κ] [Fintype κ']
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  {μ : Cₛ^∞⟮𝓘(ℝ, E); ℝ, DensityBundle 𝓘(ℝ, E) M⟯}

/-- Multiplication by `i` on the tests of the complex vector bundle `V`. -/
private def smulITest : BundleTest 𝓘(ℝ, E) F V →L[ℝ] BundleTest 𝓘(ℝ, E) F V :=
  BundleTest.mapCLM (fun x ↦ (Complex.smulIEquiv (V x)).toLinearMap)
    ((smulIDiffeomorph 𝓘(ℝ, E) F ∞ V).contMDiff.congr fun v ↦ by simp)

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
private theorem smulITest_apply (φ : BundleTest 𝓘(ℝ, E) F V) (x : M) :
    smulITest φ x = Complex.I • φ x := by
  simp [smulITest, BundleTest.mapCLM_apply]

/-- If `T ∈ H^{s,p}` represents the distributional section of a test `φ`, then `J T` represents
that of the test `i φ`. -/
private theorem besselPotentialToDistribution_besselPotentialComplexStructureL_eq_smulITest
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {T : B.besselPotentialSpace s p}
    {φ : BundleTest 𝓘(ℝ, E) F V}
    (hT : B.besselPotentialToDistribution s p T = BundleDistribution.ofSection 𝓘(ℝ, E) F φ) :
    B.besselPotentialToDistribution s p (B.besselPotentialComplexStructureL s hp hp_top T) =
      BundleDistribution.ofSection 𝓘(ℝ, E) F (smulITest φ) := by
  rw [B.besselPotentialToDistribution_besselPotentialComplexStructureL_of_eq_ofSection hp hp_top
    φ.contMDiff.continuous hT]
  congr 1
  funext x
  rw [smulITest_apply]

omit [p.HolderConjugate q] in
/-- **Multiplication by `i` is skew for the metric duality.** Let multiplication by `i` be skew for
the metric `g`. If `e` pairs `H^{-s,q}` with `H^{s,p}` as the metric duality does on tests, then
`e (J S) T = -e S (J T)`: on a test `φ` this is the pointwise identity `g(φ, i w) = -g(i φ, w)`,
and tests are dense. -/
private theorem besselPotentialComplexStructureL_skew
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hJ : ∀ x (v w : V x), g.inner x (Complex.I • v) w = -g.inner x v (Complex.I • w))
    (hμ : ∀ x, μ x ≠ 0)
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (C : SquareChartPartition κ' 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hq : 1 < q) (hq_top : q ≠ (∞ : ℝ≥0∞))
    (e : C.besselPotentialSpace (-s) q ≃L[ℝ] StrongDual ℝ (B.besselPotentialSpace s p))
    (he : ∀ (S : C.besselPotentialSpace (-s) q) (T : B.besselPotentialSpace s p)
      (φ : BundleTest 𝓘(ℝ, E) F V),
      B.besselPotentialToDistribution s p T = BundleDistribution.ofSection 𝓘(ℝ, E) F φ →
        e S T = C.besselPotentialToDistribution (-s) q S
          (BundleTest.mapCLM (fun x ↦ (dualDensityEquiv g hμ x).toLinearMap)
            (contMDiff_dualDensityEquiv g hμ) φ))
    (S : C.besselPotentialSpace (-s) q) (T : B.besselPotentialSpace s p) :
    e (C.besselPotentialComplexStructureL (-s) hq hq_top S) T =
      -e S (B.besselPotentialComplexStructureL s hp hp_top T) := by
  obtain ⟨ι, hι, hιφ⟩ := B.exists_denseRange_bundleTestToBesselPotentialSpace s hp hp_top
  refine congr_fun (hι.equalizer (e _).continuous
    ((-e S).comp (B.besselPotentialComplexStructureL s hp hp_top)).continuous
    (funext fun φ ↦ ?_)) T
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, neg_apply]
  rw [he _ _ φ (hιφ φ), he _ _ _
      (B.besselPotentialToDistribution_besselPotentialComplexStructureL_eq_smulITest hp hp_top
        (hιφ φ)),
    besselPotentialToDistribution_besselPotentialComplexStructureL,
    BundleDistribution.mapCLM_apply, ← map_neg (C.besselPotentialToDistribution (-s) q S)]
  congr 1
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [BundleTest.neg_apply, BundleTest.precompCLM_apply, BundleTest.mapCLM_apply,
    BundleTest.mapCLM_apply, smulITest_apply]
  simp [hJ]

omit [CompactSpace M] [NormedSpace ℂ F] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)] [VectorBundle ℂ F V] [p.HolderConjugate q] in
/-- The continuous real-bilinear pairing `(S, T) ↦ e S T + i e (J S) T` built from a real duality
`e` and an endomorphism `J` of `H^{-s,q}`. -/
private theorem exists_besselPotentialPairing_eq_add_I_mul
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (C : SquareChartPartition κ' 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (e : C.besselPotentialSpace (-s) q ≃L[ℝ] StrongDual ℝ (B.besselPotentialSpace s p))
    (J : C.besselPotentialSpace (-s) q →L[ℝ] C.besselPotentialSpace (-s) q) :
    ∃ h : C.besselPotentialSpace (-s) q →L[ℝ] B.besselPotentialSpace s p →L[ℝ] ℂ,
      ∀ S T, h S T = (e S T : ℂ) + Complex.I * (e (J S) T : ℂ) := by
  -- Instance search for `ContinuousAdd` on this space of operators times out, so it is given
  -- directly.
  let : ContinuousAdd (B.besselPotentialSpace s p →L[ℝ] ℂ) :=
    ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd
  exact ⟨ContinuousLinearMap.compL ℝ _ ℝ ℂ Complex.ofRealCLM ∘L e.toContinuousLinearMap +
    ContinuousLinearMap.compL ℝ _ ℝ ℂ
      (ContinuousLinearMap.lsmul ℝ ℂ Complex.I ∘L Complex.ofRealCLM) ∘L
        e.toContinuousLinearMap ∘L J, fun S T ↦ by simp⟩

/-- **Hermitian duality of the bundle Bessel-potential spaces.** Let `M` be compact, `1 < p < ∞`
and `1 / p + 1 / q = 1`, let `g` be a smooth fibre metric on the complex vector bundle `V`
invariant under multiplication by `i`, the real part of a smooth Hermitian metric, and `μ` a
smooth density on `M` without zeros. For square chart partitions `B` and `C` of the
dual-density bundle `V →L |Λ|`, with the complex structures `J` of multiplication by `i`
(`TauCeti.SquareChartPartition.besselPotentialComplexStructureL`), there is a continuous
real-bilinear pairing `h` between the Bessel-potential spaces `H^{-s,q}` of `C` and `H^{s,p}` of
`B`, both made of distributional sections of `V`, such that:

* `h` is complex linear in `T ∈ H^{s,p}`: `h S (J T) = i h S T`;
* `h` is conjugate linear in `S ∈ H^{-s,q}`: `h (J S) T = -(i h S T)`;
* every continuous real-linear `f : H^{s,p} → ℂ` which is complex linear, `f (J T) = i f T`, is
  `h S` for exactly one `S`;
* if `T` represents the distributional section of a test `φ` of `V`, then `h S T` is
  `S (g(φ, ·) μ) + i (J S) (g(φ, ·) μ)`, the values at the dual-density test `x ↦ g(φ x, ·) μ x`
  of the distributional sections represented by `S` and `J S`;
* in particular, if `S` moreover represents the distributional section of a locally integrable
  section `ψ`, then `h S T = ∫ g(ψ, φ) μ + i ∫ g(i ψ, φ) μ`, the integral of the Hermitian form
  `⟪ψ, φ⟫` against `μ`. -/
theorem exists_besselPotentialHermitianPairing_of_contMDiffRiemannianMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (hμ : ∀ x, μ x ≠ 0)
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (C : SquareChartPartition κ' 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ h : C.besselPotentialSpace (-s) q →L[ℝ] B.besselPotentialSpace s p →L[ℝ] ℂ,
      (∀ S T, h S (B.besselPotentialComplexStructureL s hp hp_top T) = Complex.I * h S T) ∧
      (∀ S T, h (C.besselPotentialComplexStructureL (-s)
          ((ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top)
          ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne S) T =
        -(Complex.I * h S T)) ∧
      (∀ f : B.besselPotentialSpace s p →L[ℝ] ℂ,
        (∀ T, f (B.besselPotentialComplexStructureL s hp hp_top T) = Complex.I * f T) →
          ∃! S, h S = f) ∧
      (∀ (S : C.besselPotentialSpace (-s) q) (T : B.besselPotentialSpace s p)
        (φ : BundleTest 𝓘(ℝ, E) F V),
        B.besselPotentialToDistribution s p T = BundleDistribution.ofSection 𝓘(ℝ, E) F φ →
          h S T = (C.besselPotentialToDistribution (-s) q S
              (BundleTest.mapCLM (fun x ↦ (dualDensityEquiv g hμ x).toLinearMap)
                (contMDiff_dualDensityEquiv g hμ) φ) : ℂ) +
            Complex.I * (C.besselPotentialToDistribution (-s) q
              (C.besselPotentialComplexStructureL (-s)
                ((ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top)
                ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne S)
              (BundleTest.mapCLM (fun x ↦ (dualDensityEquiv g hμ x).toLinearMap)
                (contMDiff_dualDensityEquiv g hμ) φ) : ℂ)) ∧
      ∀ (S : C.besselPotentialSpace (-s) q) (T : B.besselPotentialSpace s p)
        (φ : BundleTest 𝓘(ℝ, E) F V) {ψ : ∀ x, V x}, LocallyIntegrableSection 𝓘(ℝ, E) F ψ →
        B.besselPotentialToDistribution s p T = BundleDistribution.ofSection 𝓘(ℝ, E) F φ →
        C.besselPotentialToDistribution (-s) q S = BundleDistribution.ofSection 𝓘(ℝ, E) F ψ →
          h S T = (integralDensity (fun x ↦ g.inner x (ψ x) (φ x) • μ x) : ℂ) +
            Complex.I * (integralDensity fun x ↦ g.inner x (Complex.I • ψ x) (φ x) • μ x : ℂ) := by
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ (∞ : ℝ≥0∞) := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  obtain ⟨e, he, he'⟩ := exists_besselPotentialDualEquiv_of_contMDiffRiemannianMetric (s := s)
    (q := q) g hμ B C hp hp_top
  -- Multiplication by `i` is skew for `g`, since `g` is invariant under it.
  have hJ (x : M) (v w : V x) :
      g.inner x (Complex.I • v) w = -g.inner x v (Complex.I • w) := by
    simpa using
      (AlmostComplexStructure.ofComplexModule (V x)).bilinForm_apply_left_eq_neg_apply_right
        (g := (g.inner x).toBilinForm) (fun v w ↦ by simpa using hI x v w) v w
  have hskew := besselPotentialComplexStructureL_skew g hJ hμ B C hp hp_top hq hq_top e he
  set J := B.besselPotentialComplexStructureL s hp hp_top
  set J' := C.besselPotentialComplexStructureL (-s) hq hq_top
  -- The pairing `h S T = e S T + i e (J S) T`.
  obtain ⟨h, hh⟩ := exists_besselPotentialPairing_eq_add_I_mul B C e J'
  refine ⟨h, fun S T ↦ ?_, fun S T ↦ ?_, fun f hf ↦ ?_, fun S T φ hT ↦ ?_,
    fun S T φ ψ hψ hT hS ↦ ?_⟩
  · -- Complex linearity in `T`, from `J ∘ J = -1` and the skewness.
    rw [hh, hh, hskew, hskew, B.besselPotentialComplexStructureL_besselPotentialComplexStructureL,
      (e S).map_neg]
    push_cast
    linear_combination (e S (J T) : ℂ) * Complex.I_sq
  · -- Conjugate linearity in `S`, likewise.
    rw [hh, hh, hskew (J' S) T, hskew S (J T),
      B.besselPotentialComplexStructureL_besselPotentialComplexStructureL, (e S).map_neg,
      hskew S T]
    push_cast
    linear_combination -(e S (J T) : ℂ) * Complex.I_sq
  · -- Every complex-linear functional is `h S` for the `S` with `e S = re ∘ f`.
    refine ⟨e.symm (Complex.reCLM ∘L f), ContinuousLinearMap.ext fun T ↦ ?_, fun S hS ↦ ?_⟩
    · rw [hh, hskew, ContinuousLinearEquiv.apply_symm_apply]
      apply Complex.ext <;> simp [hf T]
    · exact e.eq_symm_apply.2 (ContinuousLinearMap.ext fun T ↦ by simp [← hS, hh])
  · rw [hh, he S T φ hT, he (J' S) T φ hT]
  · -- `e (J S) T = -e S (J T)`, and `J T` represents the test `i φ`.
    rw [hh, he' S T φ hψ hT hS, hskew, he' S (J T) (smulITest φ) hψ
      (B.besselPotentialToDistribution_besselPotentialComplexStructureL_eq_smulITest hp hp_top hT)
      hS]
    have hsymm : (fun x ↦ g.inner x (φ x) (ψ x) • μ x) = fun x ↦ g.inner x (ψ x) (φ x) • μ x :=
      funext fun x ↦ by rw [g.symm]
    have hneg : (fun x ↦ g.inner x (Complex.I • ψ x) (φ x) • μ x) =
        -fun x ↦ g.inner x (smulITest φ x) (ψ x) • μ x := funext fun x ↦ by
      simp only [Pi.neg_apply, smulITest_apply]
      rw [hJ, g.symm x (ψ x), neg_smul]
    rw [hsymm, hneg, integralDensity_neg]

end TauCeti.SquareChartPartition
