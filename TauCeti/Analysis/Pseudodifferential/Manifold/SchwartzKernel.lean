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
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Transpose
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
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

**Transposes and formal adjoints.** Transposing an operator swaps the two variables of its kernel.
An operator `Q` is a transpose of `P` for `μ`, `∫ (P u) v dμ = ∫ u (Q v) dμ` for all complex smooth
functions `u` and `v`, exactly when `K_Q Φ = K_P (Φ ∘ swap)`, where `swap (x, y) = (y, x)`
(`TauCeti.BundleTest.pseudodifferentialKernel_eq_comp_swapCLM_iff`); formally
`K_Q(x, y) = K_P(y, x)`. It is a formal adjoint of `P` for `μ`,
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ`, exactly when `K_Q Φ = conj (K_P (Φ ∘ swap))`
(`TauCeti.BundleTest.pseudodifferentialKernel_eq_conj_comp_swapCLM_iff`); formally
`K_Q(x, y) = conj (K_P(y, x))`. Both sides of each identity are determined by their values on
tensor products of real tests (`TauCeti.BundleTest.eq_comp_swapCLM_of_tensor`), and conversely
both sides of the transpose and adjoint identities are complex-linear in `v` (in `u` after
conjugation for the adjoint), so they are determined by their values on real functions, where
they are values of the kernels. When `n ≠ 0` and `μ` has a smooth positive density, such
transposes and adjoints exist
(`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_integral_mul_eq`,
`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_integral_inner_eq`).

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
  supports, with `f₁` and `g₁` supported in disjoint sets
  (`IsCompact.exists_nested_contMDiffMap_cutoffs`). The operator `Q = f₁ P g₁` has order
  `-∞` by pseudolocality
  (`TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators`), so its kernel is
  a smooth function `k`, and `f P g = f Q g`. So `K_P` and `K_Q` agree on the tests
  `(f ⊗ g) Φ`, by uniqueness of kernels on tensor products, and every test supported where
  `f ⊗ g = 1` is of this form, since it equals `(f ⊗ g) Φ`.

## Main declarations

* `TauCeti.BundleTest.pseudodifferentialKernel`: the Schwartz kernel of `P` relative to `μ`.
* `TauCeti.BundleTest.pseudodifferentialKernel_tensor`,
  `TauCeti.BundleTest.eq_pseudodifferentialKernel_iff`: its values on tensor products, which
  determine it; it is linear in `P` (`TauCeti.BundleTest.pseudodifferentialKernel_add`,
  `TauCeti.BundleTest.pseudodifferentialKernel_zero`,
  `TauCeti.BundleTest.pseudodifferentialKernel_smul`).
* `TauCeti.BundleTest.pseudodifferentialKernel_eq_comp_swapCLM_iff`,
  `TauCeti.BundleTest.pseudodifferentialKernel_eq_conj_comp_swapCLM_iff`: transposes and formal
  adjoints are the operators with the swapped, and the conjugate swapped, kernels.
* `TauCeti.BundleTest.exists_contMDiff_pseudodifferentialKernel_eq_integral`: operators of order
  `-∞` have smooth kernels.
* `TauCeti.BundleTest.exists_contMDiff_pseudodifferentialKernel_eq_integral_of_ne`: the kernel is
  smooth off the diagonal.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose of an operator is its kernel with the
  variables swapped).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (the kernel of a pseudodifferential operator is smooth off the diagonal; operators of order
  `-∞` are those with smooth kernels).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ComplexConjugate ContDiff Manifold Topology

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

/-! ### Transposes and formal adjoints -/

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
variable (μ) in
/-- Integration against a fixed complex smooth function `w`, `v ↦ ∫ w v dμ`, as a complex-linear
functional on the complex smooth functions on a compact manifold. -/
private def integralMulₗ (w : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] ℂ where
  toFun v := ∫ x, w x * v x ∂μ
  map_add' v v' := by
    simp only [ContMDiffMap.coe_add, Pi.add_apply, mul_add]
    exact integral_add
      ((w.contMDiff.continuous.mul v.contMDiff.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      ((w.contMDiff.continuous.mul v'.contMDiff.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _))
  map_smul' c v := by
    simp only [ContMDiffMap.complex_smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm _ c,
      integral_const_mul]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
private theorem integralMulₗ_apply (w v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    integralMulₗ μ w v = ∫ x, w x * v x ∂μ :=
  rfl

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
private theorem integralMulₗ_comm (w v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    integralMulₗ μ w v = integralMulₗ μ v w := by
  simp only [integralMulₗ_apply, mul_comm (w _)]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
private theorem conj_integralMulₗ (w v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    conj (integralMulₗ μ w v) = integralMulₗ μ (ContMDiffMap.conj w) (ContMDiffMap.conj v) := by
  simp only [integralMulₗ_apply, ← integral_conj, map_mul, ContMDiffMap.conj_apply,
    Complex.star_def]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
private theorem integral_inner_eq_integralMulₗ (w v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∫ x, inner ℂ (w x) (v x) ∂μ = integralMulₗ μ (ContMDiffMap.conj w) v := by
  simp only [integralMulₗ_apply, RCLike.inner_apply, ContMDiffMap.conj_apply, Complex.star_def,
    mul_comm (v _)]

/-- On the tensor product `φ ⊗ ψ` of real tests, the kernel of `P` is `∫ φ (P ψ) dμ`, with `φ`
and `ψ` read as complex smooth functions. -/
private theorem pseudodifferentialKernel_tensor_eq_integral_mul
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (φ ψ : BundleTest 𝓘(ℝ, CoordinateSpace n) ℝ (Bundle.Trivial M ℝ)) :
    pseudodifferentialKernel μ hP (φ.tensor ψ) =
      ∫ x, ContMDiffMap.ofReal (contMDiffMapEquiv _ M ℝ φ) x *
        P (ContMDiffMap.ofReal (contMDiffMapEquiv _ M ℝ ψ)) x ∂μ := by
  simp [pseudodifferentialKernel_tensor, Complex.real_smul]

/-- **The kernel of the transpose swaps the two variables.** On a compact manifold with a finite
measure `μ`, the operator `Q` is a transpose of `P` for `μ`, `∫ (P u) v dμ = ∫ u (Q v) dμ` for all
complex smooth functions `u` and `v`, exactly when the Schwartz kernel of `Q` is that of `P`
composed with the swap `(x, y) ↦ (y, x)`: `K_Q Φ = K_P (Φ ∘ swap)`. -/
theorem pseudodifferentialKernel_eq_comp_swapCLM_iff
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hQ : Q ∈ classicalPseudodifferentialOperators m') :
    pseudodifferentialKernel μ hQ = (pseudodifferentialKernel μ hP).comp swapCLM ↔
      ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        ∫ x, P u x * v x ∂μ = ∫ x, u x * Q v x ∂μ := by
  refine ⟨fun h u v ↦ ?_, fun h ↦ eq_comp_swapCLM_of_tensor (fun _ _ ↦ rfl) fun ψ φ ↦ ?_⟩
  · -- Both sides are complex-linear in `u` and in `v`, and agree on real functions.
    have hr (a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
        integralMulₗ μ (ContMDiffMap.ofReal b) (P (ContMDiffMap.ofReal a)) =
          integralMulₗ μ (ContMDiffMap.ofReal a) (Q (ContMDiffMap.ofReal b)) := by
      have := DFunLike.congr_fun h (((contMDiffMapEquiv _ M ℝ).symm a).tensor
        ((contMDiffMapEquiv _ M ℝ).symm b))
      rw [ContinuousLinearMap.comp_apply, swapCLM_tensor,
        pseudodifferentialKernel_tensor_eq_integral_mul,
        pseudodifferentialKernel_tensor_eq_integral_mul] at this
      simpa only [integralMulₗ_apply, LinearEquiv.apply_symm_apply] using this.symm
    have hv (a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
        integralMulₗ μ (P (ContMDiffMap.ofReal a)) = integralMulₗ μ (ContMDiffMap.ofReal a) ∘ₗ Q :=
      ContMDiffMap.linearMap_ext_ofReal fun b ↦ by
        rw [LinearMap.comp_apply, integralMulₗ_comm, hr]
    have hu : integralMulₗ μ v ∘ₗ P = integralMulₗ μ (Q v) :=
      ContMDiffMap.linearMap_ext_ofReal fun a ↦ by
        rw [LinearMap.comp_apply, integralMulₗ_comm, DFunLike.congr_fun (hv a) v,
          LinearMap.comp_apply, integralMulₗ_comm]
    have := DFunLike.congr_fun hu u
    rwa [LinearMap.comp_apply, integralMulₗ_comm, integralMulₗ_comm (Q v)] at this
  · rw [pseudodifferentialKernel_tensor_eq_integral_mul,
      pseudodifferentialKernel_tensor_eq_integral_mul, ← h]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- **The kernel of the formal adjoint is the conjugate of the swapped kernel.** On a compact
manifold with a finite measure `μ`, the operator `Q` is a formal adjoint of `P` for `μ`,
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ` for all complex smooth functions `u` and `v`, exactly when the
Schwartz kernel of `Q` is the complex conjugate of that of `P` composed with the swap
`(x, y) ↦ (y, x)`: `K_Q Φ = conj (K_P (Φ ∘ swap))`. -/
theorem pseudodifferentialKernel_eq_conj_comp_swapCLM_iff
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hQ : Q ∈ classicalPseudodifferentialOperators m') :
    pseudodifferentialKernel μ hQ =
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (pseudodifferentialKernel μ hP)).comp swapCLM ↔
      ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ := by
  simp only [integral_inner_eq_integralMulₗ]
  refine ⟨fun h u v ↦ ?_, fun h ↦ eq_comp_swapCLM_of_tensor (fun _ _ ↦ rfl) fun ψ φ ↦ ?_⟩
  · -- Both sides are complex-linear in `v`, and their conjugates are complex-linear in `u`; they
    -- agree on real functions.
    have hr (a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
        integralMulₗ μ (ContMDiffMap.conj (P (ContMDiffMap.ofReal a))) (ContMDiffMap.ofReal b) =
          integralMulₗ μ (ContMDiffMap.ofReal a) (Q (ContMDiffMap.ofReal b)) := by
      have := DFunLike.congr_fun h (((contMDiffMapEquiv _ M ℝ).symm a).tensor
        ((contMDiffMapEquiv _ M ℝ).symm b))
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, swapCLM_tensor,
        pseudodifferentialKernel_tensor_eq_integral_mul,
        pseudodifferentialKernel_tensor_eq_integral_mul] at this
      simp only [LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply] at this
      rw [← integralMulₗ_apply, ← integralMulₗ_apply, conj_integralMulₗ,
        ContMDiffMap.conj_ofReal] at this
      rw [this, integralMulₗ_comm]
    have hv (a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) :
        integralMulₗ μ (ContMDiffMap.conj (P (ContMDiffMap.ofReal a))) =
          integralMulₗ μ (ContMDiffMap.ofReal a) ∘ₗ Q :=
      ContMDiffMap.linearMap_ext_ofReal fun b ↦ by rw [LinearMap.comp_apply, hr]
    have hu : integralMulₗ μ (ContMDiffMap.conj v) ∘ₗ P =
        integralMulₗ μ (ContMDiffMap.conj (Q v)) :=
      ContMDiffMap.linearMap_ext_ofReal fun a ↦ by
        have := congrArg conj (DFunLike.congr_fun (hv a) v)
        rw [LinearMap.comp_apply, conj_integralMulₗ, conj_integralMulₗ, ContMDiffMap.conj_conj,
          ContMDiffMap.conj_ofReal] at this
        rw [LinearMap.comp_apply, integralMulₗ_comm, this, integralMulₗ_comm]
    have := congrArg conj (DFunLike.congr_fun hu u)
    rwa [LinearMap.comp_apply, integralMulₗ_comm, conj_integralMulₗ, conj_integralMulₗ,
      ContMDiffMap.conj_conj, ContMDiffMap.conj_conj, integralMulₗ_comm (Q v)] at this
  · rw [ContinuousLinearMap.comp_apply, pseudodifferentialKernel_tensor_eq_integral_mul,
      pseudodifferentialKernel_tensor_eq_integral_mul, ← integralMulₗ_apply, ← integralMulₗ_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, conj_integralMulₗ,
      ContMDiffMap.conj_ofReal, integralMulₗ_comm _ (ContMDiffMap.conj _), h,
      ContMDiffMap.conj_ofReal]

/-! ### Smooth kernels -/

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
  obtain ⟨f, f₁, hf, hff₁, hf₁⟩ := isCompact_singleton.exists_nested_contMDiffMap_cutoffs
    𝓘(ℝ, CoordinateSpace n) hO₁ (singleton_subset_iff.2 hxO₁)
  obtain ⟨g, g₁, hg, hgg₁, hg₁⟩ := isCompact_singleton.exists_nested_contMDiffMap_cutoffs
    𝓘(ℝ, CoordinateSpace n) hO₂ (singleton_subset_iff.2 hyO₂)
  rw [nhdsSet_singleton] at hf hg
  -- By pseudolocality `Q = f₁ P g₁` has order `-∞`, so its kernel is a smooth function `k`.
  set Q := LinearMap.mulLeft ℂ (ContMDiffMap.ofReal f₁) ∘ₗ P ∘ₗ
    LinearMap.mulLeft ℂ (ContMDiffMap.ofReal g₁)
  have hQS : Q ∈ smoothingPseudodifferentialOperators :=
    mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP (by
      rw [ContMDiffMap.tsupport_ofReal, ContMDiffMap.tsupport_ofReal]
      exact hO.mono (hf₁.trans subset_closure) (hg₁.trans subset_closure))
  have hQ := mem_smoothingPseudodifferentialOperators_iff.1 hQS m
  obtain ⟨k, hk, hQk⟩ := exists_contMDiff_pseudodifferentialKernel_eq_integral hμ hQ hQS
  -- The kernels of `P` and `Q` agree on the tests `(f ⊗ g) Φ`, since `f P g = f Q g`.
  let fg : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; ℝ⟯ :=
    f.comp ContMDiffMap.fst * g.comp ContMDiffMap.snd
  have hPQ := pseudodifferentialKernel_comp_smulLeftCLM_eq (μ := μ) hP hQ hff₁ hgg₁
  refine ⟨{p | f p.1 = 1 ∧ g p.2 = 1}, prod_mem_nhds hf hg, k, hk, fun Φ hΦ ↦ ?_⟩
  -- On tests supported where `f ⊗ g = 1`, multiplication by `f ⊗ g` is the identity.
  have hΦ' : smulLeftCLM fg Φ = Φ := smulLeftCLM_eq_self_of_forall_ne_zero fun p hp ↦ by
    obtain ⟨h₁, h₂⟩ := hΦ (subset_closure hp)
    simp [fg, h₁, h₂]
  rw [← hΦ', ← ContinuousLinearMap.comp_apply, hPQ, ContinuousLinearMap.comp_apply, hΦ', hQk]

end TauCeti.BundleTest
