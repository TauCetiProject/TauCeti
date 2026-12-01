/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.BundleTest
public import TauCeti.Analysis.Pseudodifferential.Manifold.Kernel
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.ContinuousMap
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft

/-!
# The Schwartz kernel of a pseudodifferential operator on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ` and `μ` a finite measure on its Borel sets. A
classical pseudodifferential operator `P` of order `m` on `M`
(`TauCeti.classicalPseudodifferentialOperators`) acts continuously on the complex test functions
(`TauCeti.BundleTest.pseudodifferentialCLM`), hence sends each real scalar test `ψ`, read as a
complex function, to a continuous function. By the Schwartz kernel theorem on manifolds it has a
distribution kernel relative to `μ`: the continuous real-linear map `K_P` on the scalar tests on
`M × M`, with values in `ℂ` (`TauCeti.BundleTest.pseudodifferentialKernel`), such that

`K_P (φ ⊗ ψ) = ∫ x, φ x • P ψ x ∂μ`

for all real scalar tests `φ` and `ψ` on `M` (`TauCeti.BundleTest.pseudodifferentialKernel_tensor`),
and these values determine `K_P` (`TauCeti.BundleTest.eq_pseudodifferentialKernel_iff`). Formally
`P u x = ∫ K_P(x, y) u(y) dμ(y)`.

Suppose that `μ` has a smooth nonvanishing density in every chart, as the Riemannian volume does.

* **Order `-∞`.** An operator of order `-∞` has a smooth kernel: `K_P` is integration against a
  smooth function `k` on `M × M` for the product measure,
  `K_P Φ = ∫ p, Φ p • k p ∂(μ.prod μ)`
  (`TauCeti.BundleTest.exists_contMDiff_pseudodifferentialKernel_eq_integral`). Indeed `P` is the
  integral operator `P u x = ∫ y, k (x, y) * u y ∂μ` with a smooth kernel
  (`TauCeti.exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators`),
  and the Schwartz kernel of such an operator is integration against that kernel
  (`ContinuousLinearMap.schwartzKernelWith_eq_integral`).
* **Off the diagonal.** The kernel of every classical operator is smooth off the diagonal: each
  pair `(x, y)` with `x ≠ y` has a neighbourhood `U` and a smooth function `k` on `M × M` with
  `K_P Φ = ∫ p, Φ p • k p ∂(μ.prod μ)` for every test `Φ` supported in `U`
  (`TauCeti.BundleTest.exists_contMDiff_pseudodifferentialKernel_eq_integral_of_ne`). Choose
  smooth cutoffs `f`, `g` equal to `1` near `x` and `y`, and `f₁`, `g₁` equal to `1` on their
  supports, with `f₁` and `g₁` supported in disjoint sets. The operator `Q = f₁ P g₁` has order
  `-∞` by pseudolocality
  (`TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators`), so its kernel is
  a smooth function `k`, and `f P g = f Q g`. So `K_P` and `K_Q` agree on the tests
  `(f ⊗ g) Φ`, by uniqueness of kernels on tensor products, and these are all the tests supported
  where `f ⊗ g = 1`.

## Main declarations

* `TauCeti.BundleTest.pseudodifferentialKernel`: the Schwartz kernel of `P` relative to `μ`.
* `TauCeti.BundleTest.pseudodifferentialKernel_tensor`,
  `TauCeti.BundleTest.eq_pseudodifferentialKernel_iff`: its values on tensor products, which
  determine it; it is linear in `P` (`TauCeti.BundleTest.pseudodifferentialKernel_add`,
  `TauCeti.BundleTest.pseudodifferentialKernel_zero`,
  `TauCeti.BundleTest.pseudodifferentialKernel_smul`).
* `TauCeti.BundleTest.exists_contMDiff_pseudodifferentialKernel_eq_integral`: operators of order
  `-∞` have smooth kernels.
* `TauCeti.BundleTest.exists_contMDiff_pseudodifferentialKernel_eq_integral_of_ne`: the kernel is
  smooth off the diagonal.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (the kernel of a pseudodifferential operator is smooth off the diagonal; operators of order
  `-∞` are those with smooth kernels).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.BundleTest

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m m' : ℝ}

variable (μ) in
/-- The **Schwartz kernel** of a classical pseudodifferential operator `P` on a compact manifold,
relative to a finite measure `μ`: the continuous linear map on the real scalar tests on `M × M`
taking the value `∫ x, φ x • P ψ x ∂μ` on `φ ⊗ ψ`, where `ψ` is read as a complex function
(`TauCeti.BundleTest.pseudodifferentialKernel_tensor`). Formally
`P u x = ∫ K_P(x, y) u(y) dμ(y)`. -/
def pseudodifferentialKernel (hP : P ∈ classicalPseudodifferentialOperators m) :
    BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) ℝ
      (Bundle.Trivial (M × M) ℝ) →L[ℝ] ℂ :=
  (toContinuousMapCLM 𝓘(ℝ, CoordinateSpace n) M ℂ ∘L pseudodifferentialCLM hP ∘L
    postcompCLM 𝓘(ℝ, CoordinateSpace n) M Complex.ofRealCLM).schwartzKernelWith
    𝓘(ℝ, CoordinateSpace n) μ

omit [T2Space M] [MeasurableSpace M] [OpensMeasurableSpace M] in
/-- A real scalar test, read as a complex test, is the complex smooth function of its values. -/
private theorem contMDiffMapEquiv_postcompCLM_ofRealCLM
    (ψ : BundleTest 𝓘(ℝ, CoordinateSpace n) ℝ (Bundle.Trivial M ℝ)) :
    contMDiffMapEquiv _ M ℂ (postcompCLM _ M Complex.ofRealCLM ψ) =
      ContMDiffMap.ofReal (contMDiffMapEquiv _ M ℝ ψ) :=
  ContMDiffMap.ext fun x ↦ by simp

/-- The defining property of the Schwartz kernel of `P`: `K_P (φ ⊗ ψ) = ∫ x, φ x • P ψ x ∂μ`, with
`ψ` read as a complex function. -/
@[simp]
theorem pseudodifferentialKernel_tensor (hP : P ∈ classicalPseudodifferentialOperators m)
    (φ ψ : BundleTest 𝓘(ℝ, CoordinateSpace n) ℝ (Bundle.Trivial M ℝ)) :
    pseudodifferentialKernel μ hP (φ.tensor ψ) =
      ∫ x, (φ x : ℝ) • P (ContMDiffMap.ofReal (contMDiffMapEquiv _ M ℝ ψ)) x ∂μ := by
  simp [pseudodifferentialKernel, contMDiffMapEquiv_postcompCLM_ofRealCLM]

/-- A continuous linear map on the scalar tests on `M × M` is the Schwartz kernel of `P` exactly
when it takes the value `∫ x, φ x • P ψ x ∂μ` on every `φ ⊗ ψ`. -/
theorem eq_pseudodifferentialKernel_iff (hP : P ∈ classicalPseudodifferentialOperators m)
    {K : BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) ℝ
      (Bundle.Trivial (M × M) ℝ) →L[ℝ] ℂ} :
    K = pseudodifferentialKernel μ hP ↔
      ∀ φ ψ : BundleTest 𝓘(ℝ, CoordinateSpace n) ℝ (Bundle.Trivial M ℝ), K (φ.tensor ψ) =
        ∫ x, (φ x : ℝ) • P (ContMDiffMap.ofReal (contMDiffMapEquiv _ M ℝ ψ)) x ∂μ := by
  rw [pseudodifferentialKernel, ContinuousLinearMap.eq_schwartzKernelWith_iff]
  simp [contMDiffMapEquiv_postcompCLM_ofRealCLM]

/-- The Schwartz kernel is additive in the operator. -/
theorem pseudodifferentialKernel_add (hP : P ∈ classicalPseudodifferentialOperators m)
    (hQ : Q ∈ classicalPseudodifferentialOperators m)
    (hPQ : P + Q ∈ classicalPseudodifferentialOperators m := add_mem hP hQ) :
    pseudodifferentialKernel μ hPQ =
      pseudodifferentialKernel μ hP + pseudodifferentialKernel μ hQ := by
  simp only [pseudodifferentialKernel]
  rw [pseudodifferentialCLM_add hP hQ, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.schwartzKernelWith_add]

/-- The Schwartz kernel of the zero operator is zero. -/
@[simp]
theorem pseudodifferentialKernel_zero
    (h : (0 : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] _) ∈
      classicalPseudodifferentialOperators m := zero_mem _) :
    pseudodifferentialKernel μ h = 0 :=
  ((eq_pseudodifferentialKernel_iff h).2 fun φ ψ ↦ by simp).symm

/-- The Schwartz kernel is homogeneous in the operator. -/
theorem pseudodifferentialKernel_smul (c : ℂ) (hP : P ∈ classicalPseudodifferentialOperators m)
    (hcP : c • P ∈ classicalPseudodifferentialOperators m := Submodule.smul_mem _ c hP) :
    pseudodifferentialKernel μ hcP = c • pseudodifferentialKernel μ hP :=
  ((eq_pseudodifferentialKernel_iff hcP).2 fun φ ψ ↦ by
    rw [_root_.smul_apply, pseudodifferentialKernel_tensor, ← integral_smul]
    congr 1 with x
    simp [mul_left_comm c]).symm

/-- **Operators of order `-∞` have smooth kernels.** Let `μ` be a finite measure on a compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, with a smooth nonvanishing density `ρ` in every chart `e` of
the maximal atlas. For an operator `P` of order `-∞`, the Schwartz kernel of `P` is integration
against a smooth function `k` on `M × M` for the product measure:
`K_P Φ = ∫ p, Φ p • k p ∂(μ.prod μ)`. -/
theorem exists_contMDiff_pseudodifferentialKernel_eq_integral [NeZero n]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hS : P ∈ smoothingPseudodifferentialOperators) :
    ∃ k : M × M → ℂ,
      ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ k ∧
        ∀ Φ : BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) ℝ
          (Bundle.Trivial (M × M) ℝ),
          pseudodifferentialKernel μ hP Φ = ∫ p, (Φ p : ℝ) • k p ∂μ.prod μ := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨k, hk, hPk⟩ :=
    exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators hμ hS
  refine ⟨k, hk, ContinuousLinearMap.schwartzKernelWith_eq_integral hk.continuous fun ψ x ↦ ?_⟩
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, toContinuousMapCLM_apply,
    pseudodifferentialCLM_apply, contMDiffMapEquiv_postcompCLM_ofRealCLM, hPk]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [mul_comm]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] [OpensMeasurableSpace M] in
/-- Around a point `x` of an open set `O`, a smooth cutoff `f` equal to `1` near `x`, and a smooth
cutoff `f₁` equal to `1` on the support of `f` and supported in the closure of `O`. -/
private theorem exists_cutoff_cutoff [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {x : M} {O : Set M}
    (hO : IsOpen O) (hx : x ∈ O) :
    ∃ f f₁ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯, (∀ᶠ z in 𝓝 x, f z = 1) ∧
      (∀ z ∈ tsupport f, f₁ z = 1) ∧ tsupport f₁ ⊆ closure O := by
  obtain ⟨C, hCx, hCc, hCO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hx)
  obtain ⟨D, hDx, hDc, hDC⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hCx)
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, CoordinateSpace n) (n := (⊤ : ℕ∞)) hDc hDC
  obtain ⟨f₁, hf₁1, hf₁0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, CoordinateSpace n) (n := (⊤ : ℕ∞)) hCc (hO.interior_eq.symm ▸ hCO)
  have hfC : tsupport f ⊆ C := closure_minimal (fun w hw ↦ by_contra fun h ↦ hw (hf0 w h)) hCc
  have hf₁O : Function.support f₁ ⊆ O := fun w hw ↦ by_contra fun h ↦ hw (hf₁0 w h)
  exact ⟨f, f₁, hf1.filter_mono (nhds_le_nhdsSet (mem_of_mem_nhds hDx)),
    fun z hz ↦ hf₁1.self_of_nhdsSet z (hfC hz), closure_mono hf₁O⟩

/-- **Localizing the kernel.** If `f₁ = 1` on the support of `f` and `g₁ = 1` on the support of
`g`, then `f P g = f Q g` for `Q = f₁ P g₁`, so the kernels of `P` and `Q` agree on the tests
`(f ⊗ g) Φ`. -/
private theorem pseudodifferentialKernel_comp_smulLeftCLM_eq
    {f f₁ g g₁ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hQ : LinearMap.mulLeft ℂ (ContMDiffMap.ofReal f₁) ∘ₗ P ∘ₗ
      LinearMap.mulLeft ℂ (ContMDiffMap.ofReal g₁) ∈ classicalPseudodifferentialOperators m')
    (hff₁ : ∀ z ∈ tsupport f, f₁ z = 1) (hgg₁ : ∀ z ∈ tsupport g, g₁ z = 1) :
    pseudodifferentialKernel μ hP ∘L
        smulLeftCLM (f.comp ContMDiffMap.fst * g.comp ContMDiffMap.snd) =
      pseudodifferentialKernel μ hQ ∘L
        smulLeftCLM (f.comp ContMDiffMap.fst * g.comp ContMDiffMap.snd) := by
  refine ext_tensor fun φ ψ ↦ ?_
  have h : smulLeftCLM (f.comp ContMDiffMap.fst * g.comp ContMDiffMap.snd) (φ.tensor ψ) =
      (smulLeftCLM f φ).tensor (smulLeftCLM g ψ) :=
    BundleTest.ext fun p ↦ by
      simp only [smulLeftCLM_apply, tensor_apply, smul_eq_mul, ContMDiffMap.coe_mul,
        Pi.mul_apply, ContMDiffMap.comp_apply, ContMDiffMap.fst_apply, ContMDiffMap.snd_apply]
      ring
  -- Multiplying by `g₁` does not change a function supported where `g₁ = 1`.
  have hg₁g : ContMDiffMap.ofReal g₁ *
      ContMDiffMap.ofReal (contMDiffMapEquiv _ M ℝ (smulLeftCLM g ψ)) =
        ContMDiffMap.ofReal (contMDiffMapEquiv _ M ℝ (smulLeftCLM g ψ)) :=
    ContMDiffMap.ext fun w ↦ by
      by_cases hw : g w = 0
      · simp [hw]
      · simp [hgg₁ w (subset_tsupport _ hw)]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, h,
    pseudodifferentialKernel_tensor]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : f z = 0
  · simp [hz]
  · simp [hg₁g, hff₁ z (subset_tsupport _ hz)]

/-- **The kernel is smooth off the diagonal.** Let `μ` be a finite measure on a compact manifold
modelled on `ℝⁿ`, `n ≠ 0`, with a smooth nonvanishing density `ρ` in every chart `e` of the
maximal atlas, and `P` a classical pseudodifferential operator. Every pair `(x, y)` with `x ≠ y` has
a neighbourhood `U` on which the Schwartz kernel of `P` is a smooth function: there is a smooth `k`
on `M × M` with `K_P Φ = ∫ p, Φ p • k p ∂(μ.prod μ)` for every test `Φ` supported in `U`. -/
theorem exists_contMDiff_pseudodifferentialKernel_eq_integral_of_ne [NeZero n]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hP : P ∈ classicalPseudodifferentialOperators m) {x y : M} (hxy : x ≠ y) :
    ∃ U ∈ 𝓝 (x, y), ∃ k : M × M → ℂ,
      ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ k ∧
        ∀ Φ : BundleTest (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) ℝ
          (Bundle.Trivial (M × M) ℝ), closure {p | Φ p ≠ 0} ⊆ U →
          pseudodifferentialKernel μ hP Φ = ∫ p, (Φ p : ℝ) • k p ∂μ.prod μ := by
  obtain ⟨O₁, hxO₁, hO₁, O₂, hyO₂, hO₂, hO⟩ := exists_open_nhds_disjoint_closure hxy
  obtain ⟨f, f₁, hf, hff₁, hf₁⟩ := exists_cutoff_cutoff (n := n) hO₁ hxO₁
  obtain ⟨g, g₁, hg, hgg₁, hg₁⟩ := exists_cutoff_cutoff (n := n) hO₂ hyO₂
  -- By pseudolocality `Q = f₁ P g₁` has order `-∞`, so its kernel is a smooth function `k`.
  set Q := LinearMap.mulLeft ℂ (ContMDiffMap.ofReal f₁) ∘ₗ P ∘ₗ
    LinearMap.mulLeft ℂ (ContMDiffMap.ofReal g₁)
  have hQS : Q ∈ smoothingPseudodifferentialOperators :=
    mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP (by
      rw [ContMDiffMap.tsupport_ofReal, ContMDiffMap.tsupport_ofReal]
      exact hO.mono hf₁ hg₁)
  have hQ := mem_smoothingPseudodifferentialOperators_iff.1 hQS m
  obtain ⟨k, hk, hQk⟩ := exists_contMDiff_pseudodifferentialKernel_eq_integral hμ hQ hQS
  -- The kernels of `P` and `Q` agree on the tests `(f ⊗ g) Φ`, since `f P g = f Q g`.
  let fg : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; ℝ⟯ :=
    f.comp ContMDiffMap.fst * g.comp ContMDiffMap.snd
  have hPQ := pseudodifferentialKernel_comp_smulLeftCLM_eq (μ := μ) hP hQ hff₁ hgg₁
  refine ⟨{p | f p.1 = 1 ∧ g p.2 = 1}, prod_mem_nhds hf hg, k, hk, fun Φ hΦ ↦ ?_⟩
  -- On tests supported where `f ⊗ g = 1`, multiplication by `f ⊗ g` is the identity.
  have hΦ' : smulLeftCLM fg Φ = Φ := BundleTest.ext fun p ↦ by
    by_cases hp : Φ p = 0
    · simp [hp]
    · obtain ⟨h₁, h₂⟩ := hΦ (subset_closure hp)
      simp [fg, h₁, h₂]
  rw [← hΦ', ← ContinuousLinearMap.comp_apply, hPQ, ContinuousLinearMap.comp_apply, hΦ', hQk]

end TauCeti.BundleTest
