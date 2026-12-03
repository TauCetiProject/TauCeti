/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Pushforward
public import TauCeti.Analysis.Distribution.SchwartzKernel.Operations
public import TauCeti.Analysis.Distribution.TestFunction.Schwartz
public import TauCeti.Analysis.Pseudodifferential.OffDiagonalKernel
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Basic
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
public import TauCeti.Topology.Sets.Opens.Prod
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic

/-!
# The Schwartz kernel of a pseudodifferential operator

Let `a` be a symbol of order `m` on `ℝⁿ` with values in `V →L[ℂ] W`. Its Kohn–Nirenberg
quantization `Op(a)` sends test functions to smooth functions, continuously in the input, so by the
Schwartz kernel theorem it has a distribution kernel: the `V →L[ℂ] W`-valued distribution `K_a` on
`ℝⁿ × ℝⁿ` (`TauCeti.Symbol.schwartzKernel`) with

`K_a(φ ⊗ ψ) v = ∫ φ(x) Op(a)(ψ v)(x) dx`

for real test functions `φ`, `ψ` and `v ∈ V`, where `(φ ⊗ ψ)(x, y) = ψ(y) φ(x)`
(`TauCeti.Symbol.schwartzKernel_prodSMulCLM_apply`). These pairings determine `K_a`
(`TauCeti.Symbol.eq_schwartzKernel_iff`), and `K_a` is linear in `a`
(`TauCeti.Symbol.schwartzKernelₗ`) and only depends on its coefficient, across orders
(`TauCeti.Symbol.schwartzKernel_congr`). Formally
`K_a(x, y) = (2π)⁻ⁿ ∫ exp(i ⟪x - y, ξ⟫) a(x, ξ) dξ`, an integral that converges only for `m < -n`.
This file identifies `K_a` where it is a function or a measure, and reads off its support:

* **Order below `-n`.** For `m < -n` the kernel is the continuous function
  `TauCeti.quantizationKernel` given by the absolutely convergent integral
  (`TauCeti.Symbol.schwartzKernel_eq_ofFun_quantizationKernel`).
* **Multiplication operators.** The symbol `f(x)` of multiplication by `f` has the kernel
  `f(x) δ(x - y)`, the measure `f(x) dx` carried by the diagonal:
  `K(Φ) = ∫ Φ(x, x) f(x) dx` (`TauCeti.Symbol.schwartzKernel_ofSpatial_apply`). In particular the
  identity has the diagonal measure `δ(x - y)` as its kernel, which is not a function
  (`TauCeti.Symbol.schwartzKernel_const_apply`).
* **Off the diagonal.** Away from the diagonal `K_a` is the smooth function
  `TauCeti.Symbol.offDiagonalKernel a`: its restriction to the complement of the diagonal is that
  function (`TauCeti.Symbol.restrictCLM_schwartzKernel_compl_diagonal`), and so is its value on a
  test function supported off the diagonal
  (`TauCeti.Symbol.schwartzKernel_apply_of_disjoint_diagonal`); the same holds on every open set
  of pairs `(x, y)` with `x ≠ y`
  (`TauCeti.Symbol.restrictCLM_schwartzKernel_eq_ofFun_offDiagonalKernel`).
* **Proper support.** If `Op(a)` has kernel supported within distance `R` of the diagonal in the
  sense of `TauCeti.Symbol.HasNearDiagonalKernel`, then `K_a` vanishes where `R < dist x y`
  (`TauCeti.Symbol.HasNearDiagonalKernel.isVanishingOn_schwartzKernel`), so its support lies in
  `{(x, y) | dist x y ≤ R}` (`TauCeti.Symbol.HasNearDiagonalKernel.dsupport_schwartzKernel_subset`).
* **Spatial support.** For a closed set `C`, `K_a` is supported in `C × ℝⁿ` exactly when `a`
  vanishes at the positions outside `C` (`TauCeti.Symbol.dsupport_schwartzKernel_subset_prod_univ`,
  `TauCeti.Symbol.dsupport_schwartzKernel_subset_prod_univ_iff`), that is, exactly when `Op(a)`
  has output support in `C`
  (`Symbol.dsupport_schwartzKernel_subset_prod_univ_iff_tsupport_quantizeSchwartzValue_subset`).
  So `a` has compact spatial support exactly when `K_a` is supported in `K × ℝⁿ` for a compact `K`
  (`TauCeti.Symbol.hasCompactSpatialSupport_iff_exists_dsupport_schwartzKernel_subset`). This
  differs from proper support: the kernel of the identity lies on the diagonal, but in no
  `C × ℝⁿ` with `C` a closed proper subset
  (`TauCeti.Symbol.not_dsupport_schwartzKernel_const_subset_prod_univ`).

## Construction

The kernel comes from the Schwartz kernel theorem for real bilinear maps with values in a Banach
space (`LinearMap.existsUnique_schwartzKernel_prodSMulCLM_of_continuous`), applied to the pairing
`(φ, ψ) ↦ ∫ φ(x) Op(a)(ψ ·)(x) dx` with values in `V →L[ℂ] W`. To quantize the scalar test function
`ψ` directly, `a` is read as the symbol `z ↦ z a(x, ξ)` on scalar inputs (`TauCeti.Symbol.map`).
The pairing is continuous in `φ`, as the integral against a continuous function, and in `ψ`,
since multiplying the symbol by `φ` gives it compact spatial support, and the quantization of such
a symbol is continuous on Schwartz functions (`TauCeti.Symbol.quantizeUniformCLM`).

Off the diagonal, the complement of the diagonal is covered by rectangles `s × t` with `s` and `t`
disjoint. On tensor products of test functions supported in `s` and `t`, `Op(a)` is integration
against the off-diagonal kernel
(`TauCeti.Symbol.quantizeSchwartzValue_eq_integral_offDiagonalKernel`), and tensor products
determine distributions on a rectangle (`TestFunction.ext_prodSMulCLM`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.2.1 (the Schwartz kernel theorem).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (kernels of pseudodifferential operators, smooth off the diagonal).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §1.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TestFunction Distribution
open scoped SchwartzMap ContDiff Distributions

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-! ### Scalar inputs -/

/-- The coefficient map `T ↦ (z ↦ z • T)`, which turns a symbol with values in `V →L[ℂ] W` into
one acting on scalar inputs with values in `V →L[ℂ] W`. -/
private def toSpanSingletonMap : (V →L[ℂ] W) →L[ℝ] (ℂ →L[ℂ] (V →L[ℂ] W)) :=
  ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := V →L[ℂ] W) :
    (V →L[ℂ] W) →L[ℂ] (ℂ →L[ℂ] (V →L[ℂ] W)))).restrictScalars ℝ

/-- A real test function on `ℝⁿ` as a complex Schwartz function. -/
private def complexSchwartz : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ) →L[ℝ]
    𝓢(CoordinateSpace n, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM ∘L toSchwartzMapCLM ℝ

private theorem complexSchwartz_apply (ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ))
    (y : CoordinateSpace n) : complexSchwartz ψ y = (ψ y : ℂ) := by
  simp [complexSchwartz, toSchwartzMapCLM_apply]

omit [CompleteSpace V] in
/-- The Schwartz function `y ↦ ψ(y) v` for a real test function `ψ` and `v ∈ V`. -/
private def tensorVec (ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (v : V) :
    𝓢(CoordinateSpace n, V) :=
  (toSchwartzMapCLM ℝ ψ).postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v)

omit [CompleteSpace V] in
private theorem tensorVec_apply (ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (v : V)
    (y : CoordinateSpace n) : tensorVec ψ v y = ψ y • v := by
  simp [tensorVec]

/-- Evaluating the quantization of the scalar-input symbol at `v` quantizes `a` on `u v`. -/
private theorem quantizeSchwartzValue_map_toSpanSingletonMap_apply (a : Symbol n V W m)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) (v : V) :
    quantizeSchwartzValue (a.map toSpanSingletonMap).coefficient u x v =
      quantizeSchwartzValue a.coefficient
        (u.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v)) x := by
  have h₁ := quantizeSchwartzValue_comp_comp (ContinuousLinearMap.apply ℂ W v)
    (ContinuousLinearMap.id ℂ ℂ) (a.map toSpanSingletonMap) u x
  have h₂ := quantizeSchwartzValue_comp_comp (ContinuousLinearMap.id ℂ W)
    (ContinuousLinearMap.toSpanSingleton ℂ v) a u x
  have hid : u.postcompCLM (ContinuousLinearMap.id ℂ ℂ) = u := by ext; simp
  rw [hid, ContinuousLinearMap.apply_apply] at h₁
  rw [ContinuousLinearMap.id_apply] at h₂
  rw [← h₁, ← h₂]
  congr 1
  funext p
  ext
  simp [toSpanSingletonMap, coefficient_map]

/-! ### The pairing of the operator with tensor products -/

omit [CompleteSpace V] [CompleteSpace W] in
/-- The integrand `φ(x) Op(a) u (x)` of the pairing is integrable. -/
private theorem integrable_smul_quantizeSchwartzValue {V' W' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W'] (a : Symbol n V' W' m)
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (u : 𝓢(CoordinateSpace n, V')) :
    Integrable fun x ↦ φ x • quantizeSchwartzValue a.coefficient u x :=
  Continuous.integrable_of_hasCompactSupport
    (φ.continuous.smul (contDiff_quantizeSchwartzValue _ _).continuous)
    φ.hasCompactSupport.smul_right


/-- A real test function on `ℝⁿ` as a complex function. -/
private def complexCutoff (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) : CoordinateSpace n → ℂ :=
  fun x ↦ (φ x : ℂ)

private theorem contDiff_complexCutoff (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    ContDiff ℝ ∞ (complexCutoff φ) :=
  Complex.ofRealCLM.contDiff.comp φ.contDiff

private theorem hasCompactSupport_complexCutoff (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    HasCompactSupport (complexCutoff φ) :=
  φ.hasCompactSupport.comp_left Complex.ofReal_zero

/-- The pairing `ψ ↦ ∫ φ(x) Op(a)(ψ ·)(x) dx` of `Op(a)` with a fixed test function `φ` in the
output variable, as a continuous linear map of the test function `ψ` in the input variable with
values in `V →L[ℂ] W`. Multiplying the symbol by `φ` gives it compact spatial support, so its
quantization is continuous on Schwartz functions. -/
private def pairingCLM (a : Symbol n V W m) (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    𝓓((⊤ : Opens (CoordinateSpace n)), ℝ) →L[ℝ] (V →L[ℂ] W) :=
  SchwartzMap.integralCLM ℝ volume ∘L
    (quantizeUniformCLM (smulLeft (contDiff_complexCutoff φ) (a.map toSpanSingletonMap))
      (hasCompactSpatialSupport_smulLeft _ (hasCompactSupport_complexCutoff φ)
        _).isUniform).restrictScalars ℝ ∘L
    complexSchwartz

omit [CompleteSpace V] [CompleteSpace W] in
private theorem pairingCLM_apply (a : Symbol n V W m)
    (φ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    pairingCLM a φ ψ =
      ∫ x, φ x • quantizeSchwartzValue (a.map toSpanSingletonMap).coefficient
        (complexSchwartz ψ) x := by
  rw [pairingCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.integralCLM_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [ContinuousLinearMap.coe_restrictScalars', quantizeUniformCLM_apply]
  exact (quantizeSchwartzValue_smulLeft (contDiff_complexCutoff φ) (a.map toSpanSingletonMap)
    (complexSchwartz ψ) x).trans (Complex.coe_smul (φ x) _)

omit [CompleteSpace V] [CompleteSpace W] in
private theorem pairingCLM_eq_ofFun (a : Symbol n V W m)
    (φ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    pairingCLM a φ ψ = ofFun (⊤ : Opens (CoordinateSpace n))
      (quantizeSchwartzValue (a.map toSpanSingletonMap).coefficient (complexSchwartz ψ))
      volume ⊤ φ := by
  rw [pairingCLM_apply, ofFun_apply
    ((contDiff_quantizeSchwartzValue _ _).continuous.locallyIntegrable.locallyIntegrableOn _)]

/-- The bilinear map `(φ, ψ) ↦ ∫ φ(x) Op(a)(ψ ·)(x) dx` on real test functions. -/
private def pairing (a : Symbol n V W m) :
    𝓓((⊤ : Opens (CoordinateSpace n)), ℝ) →ₗ[ℝ] 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ) →ₗ[ℝ]
      (V →L[ℂ] W) :=
  LinearMap.mk₂ ℝ (fun φ ψ ↦ pairingCLM a φ ψ)
    (fun φ φ' ψ ↦ by simp only [pairingCLM_eq_ofFun, map_add])
    (fun c φ ψ ↦ by simp only [pairingCLM_eq_ofFun, map_smul])
    (fun φ ψ ψ' ↦ map_add _ _ _)
    (fun c φ ψ ↦ map_smul _ _ _)

omit [CompleteSpace V] in
private theorem existsUnique_schwartzKernel (a : Symbol n V W m) :
    ∃! K : 𝓓'((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), V →L[ℂ] W),
      ∀ φ ψ, K (prodSMulCLM ψ Opens.coe_top_prod.symm.subset φ) = pairing a φ ψ :=
  LinearMap.existsUnique_schwartzKernel_prodSMulCLM_of_continuous (pairing a)
    (fun ψ ↦ by
      simp only [pairing, LinearMap.mk₂_apply, pairingCLM_eq_ofFun]
      exact (ofFun _ _ _ _).continuous)
    (fun φ ↦ (pairingCLM a φ).continuous) Opens.coe_top_prod

/-- The pairing of `Op(a)` with `φ ⊗ ψ`, evaluated at `v`, is `∫ φ(x) Op(a)(ψ v)(x) dx`. -/
private theorem pairing_apply_apply (a : Symbol n V W m)
    (φ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (v : V) {u : 𝓢(CoordinateSpace n, V)}
    (hu : ∀ y, u y = ψ y • v) :
    pairing a φ ψ v = ∫ x, φ x • quantizeSchwartzValue a.coefficient u x := by
  have hint := integrable_smul_quantizeSchwartzValue (a.map toSpanSingletonMap) φ
    (complexSchwartz ψ)
  have hu' : (complexSchwartz ψ).postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v) = u := by
    ext y
    simp [hu, complexSchwartz_apply, Complex.coe_smul]
  simp only [pairing, LinearMap.mk₂_apply, pairingCLM_apply,
    ContinuousLinearMap.integral_apply hint, _root_.smul_apply,
    quantizeSchwartzValue_map_toSpanSingletonMap_apply, hu']

/-! ### The Schwartz kernel -/

/-- **The Schwartz kernel** `K_a` of the quantization `Op(a)` of a symbol `a` on `ℝⁿ`: the
distribution on `ℝⁿ × ℝⁿ` with values in `V →L[ℂ] W` such that
`K_a(φ ⊗ ψ) v = ∫ φ(x) Op(a)(ψ v)(x) dx` for real test functions `φ`, `ψ` and `v ∈ V`
(`TauCeti.Symbol.schwartzKernel_prodSMulCLM_apply`), where `(φ ⊗ ψ)(x, y) = ψ(y) φ(x)`. Formally
`K_a(x, y) = (2π)⁻ⁿ ∫ exp(i ⟪x - y, ξ⟫) a(x, ξ) dξ`. -/
def schwartzKernel (a : Symbol n V W m) :
    𝓓'((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), V →L[ℂ] W) :=
  (existsUnique_schwartzKernel a).exists.choose

/-- **The kernel pairs with tensor products as the operator does.** For real test functions `φ`,
`ψ`, a vector `v ∈ V` and the Schwartz function `u = ψ v`,
`K_a(φ ⊗ ψ) v = ∫ φ(x) Op(a) u (x) dx`. -/
theorem schwartzKernel_prodSMulCLM_apply (a : Symbol n V W m)
    (φ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (v : V) {u : 𝓢(CoordinateSpace n, V)}
    (hu : ∀ y, u y = ψ y • v) :
    a.schwartzKernel (prodSMulCLM ψ (subset_univ _) φ) v =
      ∫ x, φ x • quantizeSchwartzValue a.coefficient u x := by
  rw [← pairing_apply_apply a φ ψ v hu]
  exact congrArg (· v) ((existsUnique_schwartzKernel a).exists.choose_spec φ ψ)

/-- **Uniqueness of the Schwartz kernel.** A distribution `K` on `ℝⁿ × ℝⁿ` is the Schwartz
kernel of `Op(a)` exactly when `K(φ ⊗ ψ) v = ∫ φ(x) Op(a)(ψ v)(x) dx` for all real test
functions `φ`, `ψ` and all `v ∈ V`. -/
theorem eq_schwartzKernel_iff {a : Symbol n V W m}
    {K : 𝓓'((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), V →L[ℂ] W)} :
    K = a.schwartzKernel ↔
      ∀ (φ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (v : V) (u : 𝓢(CoordinateSpace n, V)),
        (∀ y, u y = ψ y • v) →
          K (prodSMulCLM ψ (subset_univ _) φ) v =
            ∫ x, φ x • quantizeSchwartzValue a.coefficient u x := by
  refine ⟨fun h ↦ h ▸ fun φ ψ v _ hu ↦ schwartzKernel_prodSMulCLM_apply a φ ψ v hu,
    fun h ↦ (existsUnique_schwartzKernel a).unique (fun φ ψ ↦ ?_)
      (existsUnique_schwartzKernel a).exists.choose_spec⟩
  ext v
  exact (h φ ψ v _ (tensorVec_apply ψ v)).trans
    (pairing_apply_apply a φ ψ v (tensorVec_apply ψ v)).symm

/-- The zero symbol has zero kernel. -/
@[simp]
theorem schwartzKernel_zero : (0 : Symbol n V W m).schwartzKernel = 0 :=
  (eq_schwartzKernel_iff.2 fun φ ψ v u _ ↦ by
    simp [coefficient_zero, quantizeSchwartzValue_zero_left]).symm

/-- The Schwartz kernel is additive in the symbol. -/
@[simp]
theorem schwartzKernel_add (a b : Symbol n V W m) :
    (a + b).schwartzKernel = a.schwartzKernel + b.schwartzKernel :=
  (eq_schwartzKernel_iff.2 fun φ ψ v u hu ↦ by
    simp only [_root_.add_apply, schwartzKernel_prodSMulCLM_apply _ φ ψ v hu,
      coefficient_add, quantizeSchwartzValue_coefficient_add, smul_add]
    exact (integral_add (integrable_smul_quantizeSchwartzValue a φ u)
      (integrable_smul_quantizeSchwartzValue b φ u)).symm).symm

/-- The Schwartz kernel is homogeneous in the symbol. -/
@[simp]
theorem schwartzKernel_smul (c : ℂ) (a : Symbol n V W m) :
    (c • a).schwartzKernel = c • a.schwartzKernel :=
  (eq_schwartzKernel_iff.2 fun φ ψ v u hu ↦ by
    simp only [_root_.smul_apply, schwartzKernel_prodSMulCLM_apply _ φ ψ v hu,
      coefficient_smul, quantizeSchwartzValue_smul_left, smul_comm (φ _) c]
    exact (integral_smul c _).symm).symm

/-- The Schwartz kernel of `-a` is `-K_a`. -/
@[simp]
theorem schwartzKernel_neg (a : Symbol n V W m) : (-a).schwartzKernel = -a.schwartzKernel :=
  eq_neg_of_add_eq_zero_left (by rw [← schwartzKernel_add, neg_add_cancel, schwartzKernel_zero])

/-- The Schwartz kernel is subtractive in the symbol. -/
@[simp]
theorem schwartzKernel_sub (a b : Symbol n V W m) :
    (a - b).schwartzKernel = a.schwartzKernel - b.schwartzKernel := by
  rw [sub_eq_add_neg, schwartzKernel_add, schwartzKernel_neg, ← sub_eq_add_neg]

/-- The Schwartz kernel only depends on the coefficient of the symbol, whatever its order. -/
theorem schwartzKernel_congr {m' : ℝ} {a : Symbol n V W m} {b : Symbol n V W m'}
    (h : a.coefficient = b.coefficient) : a.schwartzKernel = b.schwartzKernel :=
  eq_schwartzKernel_iff.2 fun φ ψ v _ hu ↦ by rw [schwartzKernel_prodSMulCLM_apply a φ ψ v hu, h]

/-- The Schwartz kernel `a ↦ K_a`, as a linear map from symbols of order `m` to distributions. -/
def schwartzKernelₗ :
    Symbol n V W m →ₗ[ℂ]
      𝓓'((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), V →L[ℂ] W) where
  toFun := schwartzKernel
  map_add' := schwartzKernel_add
  map_smul' := schwartzKernel_smul

@[simp]
theorem schwartzKernelₗ_apply (a : Symbol n V W m) : schwartzKernelₗ a = a.schwartzKernel :=
  (rfl)

/-! ### Fubini for kernels -/

omit [CompleteSpace V] [CompleteSpace W] in
/-- Evaluating the integral of `Φ(x, y) K(x, y)` at `v` is the iterated integral of
`Φ(x, y) K(x, y) v`. -/
private theorem integral_smul_apply_eq_integral_integral
    {Φ : CoordinateSpace n × CoordinateSpace n → ℝ}
    {K : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hint : Integrable fun p ↦ Φ p • K p) (v : V) :
    (∫ p, Φ p • K p) v = ∫ x, ∫ y, Φ (x, y) • K (x, y) v := by
  have hint' : Integrable (fun p ↦ Φ p • K p v)
      ((volume : Measure (CoordinateSpace n)).prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa using (ContinuousLinearMap.apply ℂ W v).integrable_comp hint
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [_root_.smul_apply, Measure.volume_eq_prod]
  exact integral_prod _ hint'

/-! ### Symbols of order below `-n` -/

/-- **Absolutely convergent kernels.** For a symbol of order `m < -n` the Schwartz kernel is the
continuous function `K_a(x, y) = (2π)⁻ⁿ ∫ exp(i ⟪x - y, ξ⟫) a(x, ξ) dξ`
(`TauCeti.quantizationKernel`). -/
theorem schwartzKernel_eq_ofFun_quantizationKernel (a : Symbol n V W m) (hm : m < -n) :
    a.schwartzKernel =
      ofFun ⊤ (Function.uncurry (quantizationKernel a.coefficient)) volume ⊤ := by
  have hK := a.continuous_quantizationKernel hm
  refine (eq_schwartzKernel_iff.2 fun φ ψ v u hu ↦ ?_).symm
  set Φ : 𝓓((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), ℝ) :=
    prodSMulCLM ψ (subset_univ _) φ
  have hint : Integrable (fun p ↦ Φ p • Function.uncurry (quantizationKernel a.coefficient) p) :=
    (Φ.continuous.smul hK).integrable_of_hasCompactSupport Φ.hasCompactSupport.smul_right
  rw [ofFun_apply (hK.locallyIntegrable.locallyIntegrableOn _),
    integral_smul_apply_eq_integral_integral hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [quantizeSchwartzValue_eq_integral_quantizationKernel (a.integrable_coefficient hm x),
    ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [Φ, prodSMulCLM_apply, hu, smul_smul, mul_comm]

/-! ### Multiplication operators -/

/-- **Kernels of multiplication operators.** A symbol `f(x)` independent of the frequency
quantizes to multiplication by `f` (`TauCeti.Symbol.quantizeSchwartzValue_ofSpatial`), whose
Schwartz kernel is the measure `f(x) dx` carried by the diagonal: `K(Φ) = ∫ Φ(x, x) f(x) dx`. It is
the pushforward of the density `f(x) dx` along the diagonal map `x ↦ (x, x)`. -/
theorem schwartzKernel_ofSpatial_apply (f : CoordinateSpace n → V →L[ℂ] W)
    (hf : ContDiff ℝ ∞ f) (Φ : 𝓓((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), ℝ)) :
    (ofSpatial f hf).schwartzKernel Φ = ∫ x, Φ (x, x) • f x := by
  have hfl : LocallyIntegrableOn f (⊤ : Opens (CoordinateSpace n)) volume :=
    hf.continuous.locallyIntegrable.locallyIntegrableOn _
  have hdiag : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : CoordinateSpace n ↦ (x, x))
      (⊤ : Opens (CoordinateSpace n)) :=
    (contDiff_id.prodMk contDiff_id).contDiffOn
  -- The diagonal map is proper: the preimage of `K` is a closed subset of its first projection.
  have hT : IsProperOnSupport (ofFun (⊤ : Opens (CoordinateSpace n)) f volume ⊤)
      (fun x ↦ (x, x)) ⊤ :=
    isProperOnSupport_of_isCompact_inter_preimage _ fun K hK _ ↦ by
      simpa using (hK.image continuous_fst).of_isClosed_subset
        (hK.isClosed.preimage (continuous_id.prodMk continuous_id)) fun x hx ↦ ⟨(x, x), hx, rfl⟩
  have hD : pushforward (ofFun ⊤ f volume ⊤) _ hdiag hT = (ofSpatial f hf).schwartzKernel := by
    refine eq_schwartzKernel_iff.2 fun φ ψ v u hu ↦ ?_
    have hint : Integrable fun x ↦ (ψ x * φ x) • f x :=
      ((ψ.continuous.mul φ.continuous).smul hf.continuous).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.mul_left.smul_right)
    rw [pushforward_ofFun_apply hfl]
    simp only [Opens.coe_top, Measure.restrict_univ, prodSMulCLM_apply, smul_eq_mul]
    rw [ContinuousLinearMap.integral_apply hint]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [quantizeSchwartzValue_ofSpatial, hu, smul_smul, mul_comm]
  rw [← hD, pushforward_ofFun_apply hfl]
  simp

/-- **The kernel of a constant symbol.** The constant symbol `T` quantizes to `T`, and its kernel
is `T` times the Lebesgue measure carried by the diagonal: `K(Φ) = (∫ Φ(x, x) dx) T`. In
particular the identity operator has the diagonal measure `δ(x - y)` as its kernel, not a
function. -/
theorem schwartzKernel_const_apply (T : V →L[ℂ] W)
    (Φ : 𝓓((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), ℝ)) :
    (const T : Symbol n V W 0).schwartzKernel Φ = (∫ x, Φ (x, x)) • T := by
  have h : (const T : Symbol n V W 0) = ofSpatial (fun _ ↦ T) contDiff_const :=
    Symbol.ext (funext fun p ↦ by simp [coefficient_const])
  rw [h, schwartzKernel_ofSpatial_apply, integral_smul_const]

/-! ### Supports -/

/-- If `φ ⊗ ψ` pairs to zero with `Op(a)` evaluated at every `v`, the kernel vanishes on it. -/
private theorem schwartzKernel_prodSMulCLM_eq_zero {a : Symbol n V W m}
    {φ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)}
    (h : ∀ x, φ x ≠ 0 → ∀ v : V, ∀ u : 𝓢(CoordinateSpace n, V), (∀ y, u y = ψ y • v) →
      quantizeSchwartzValue a.coefficient u x = 0) :
    a.schwartzKernel (prodSMulCLM ψ (subset_univ _) φ) = 0 := by
  ext v
  rw [_root_.zero_apply, schwartzKernel_prodSMulCLM_apply a φ ψ v (tensorVec_apply ψ v)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hx : φ x = 0
  · simp [hx]
  · rw [h x hx v (tensorVec ψ v) (tensorVec_apply ψ v), smul_zero]

/-- **Kernels of properly supported operators.** If `Op(a)` has kernel supported within distance
`R` of the diagonal in the sense of `TauCeti.Symbol.HasNearDiagonalKernel`, its Schwartz kernel
vanishes on the open set of pairs `(x, y)` with `R < dist x y`. -/
theorem HasNearDiagonalKernel.isVanishingOn_schwartzKernel {a : Symbol n V W m} {R : ℝ}
    (ha : a.HasNearDiagonalKernel R) :
    IsVanishingOn a.schwartzKernel
      {p : CoordinateSpace n × CoordinateSpace n | R < dist p.1 p.2} := by
  -- Cover the set by rectangles `B(x₀, r) × B(y₀, r)` with `R + 2 r = dist x₀ y₀`.
  set S := {p : CoordinateSpace n × CoordinateSpace n | R < dist p.1 p.2}
  let r : S → ℝ := fun p ↦ (dist p.val.1 p.val.2 - R) / 2
  have hr (p : S) : 0 < r p := half_pos (sub_pos.2 p.property)
  refine (isVanishingOn_iUnion _
    (U := fun p : S ↦ Metric.ball p.val.1 (r p) ×ˢ Metric.ball p.val.2 (r p))
    (fun p ↦ Metric.isOpen_ball.prod Metric.isOpen_ball)
    (fun p ↦ ?_)).mono (fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, ?_⟩)
  · refine (isVanishingOn_prod_iff_kernelOperator Opens.coe_top_prod Metric.isOpen_ball
      Metric.isOpen_ball _).2
      fun ψ hψ φ hφ ↦ ?_
    rw [kernelOperator_apply]
    refine schwartzKernel_prodSMulCLM_eq_zero (a := a) fun x hx v u hu ↦ ?_
    have hx' : x ∈ Metric.ball p.val.1 (r p) := hφ (subset_tsupport _ hx)
    refine hasNearDiagonalKernel_iff.1 ha u x fun y hy ↦ ?_
    have hy' : y ∉ Metric.ball p.val.2 (r p) := by
      rw [Metric.mem_ball, not_lt]
      have := dist_triangle4 p.val.1 x y p.val.2
      rw [Metric.mem_ball] at hx' hy
      have hrp : r p = (dist p.val.1 p.val.2 - R) / 2 := rfl
      linarith [dist_comm p.val.1 x, dist_comm x y]
    rw [hu, image_eq_zero_of_notMem_tsupport fun h ↦ hy' (hψ h), zero_smul]
  · exact ⟨Metric.mem_ball_self (hr _), Metric.mem_ball_self (hr _)⟩

/-- **Kernels of properly supported operators.** If `Op(a)` has kernel supported within distance
`R` of the diagonal (`TauCeti.Symbol.HasNearDiagonalKernel`), the support of its Schwartz kernel
lies in `{(x, y) | dist x y ≤ R}`. -/
theorem HasNearDiagonalKernel.dsupport_schwartzKernel_subset {a : Symbol n V W m} {R : ℝ}
    (ha : a.HasNearDiagonalKernel R) :
    dsupport a.schwartzKernel ⊆ {p : CoordinateSpace n × CoordinateSpace n | dist p.1 p.2 ≤ R} := by
  have h := ((isVanishingOn_iff_disjoint_dsupport _ (isOpen_lt continuous_const
    (continuous_fst.dist continuous_snd))).1 ha.isVanishingOn_schwartzKernel).subset_compl_left
  intro p hp
  simpa using h hp

/-- **Spatial support.** If `a` vanishes at the positions outside a closed set `C`, then the
Schwartz kernel of `Op(a)` is supported in `C × ℝⁿ`. -/
theorem dsupport_schwartzKernel_subset_prod_univ (a : Symbol n V W m)
    {C : Set (CoordinateSpace n)} (hC : IsClosed C)
    (ha : ∀ x ∉ C, ∀ ξ, a.coefficient (x, ξ) = 0) :
    dsupport a.schwartzKernel ⊆ C ×ˢ univ := by
  have hvan : IsVanishingOn a.schwartzKernel (Cᶜ ×ˢ univ) :=
    (isVanishingOn_prod_iff_kernelOperator Opens.coe_top_prod hC.isOpen_compl isOpen_univ _).2
      fun ψ _ φ hφ ↦ by
        rw [kernelOperator_apply]
        refine schwartzKernel_prodSMulCLM_eq_zero (a := a) fun x hx v u _ ↦ ?_
        have hxC : x ∉ C := hφ (subset_tsupport _ hx)
        simp [quantizeSchwartzValue_def, ha x hxC]
  have h := ((isVanishingOn_iff_disjoint_dsupport _
    (hC.isOpen_compl.prod isOpen_univ)).1 hvan).subset_compl_left
  intro p hp
  by_contra hpC
  exact h hp ⟨fun h' ↦ hpC ⟨h', mem_univ _⟩, mem_univ _⟩

/-- If `Op(a)(ψ v)` vanishes at `x` for every real test function `ψ` and every `v ∈ V`, then the
quantization of the scalar-input symbol vanishes at `x` on every compactly supported complex
Schwartz function `u`: write `u v` as `(re u) v + (im u) (i v)`. -/
private theorem quantizeSchwartzValue_map_toSpanSingletonMap_eq_zero {a : Symbol n V W m}
    {x : CoordinateSpace n}
    (h : ∀ (ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (v : V),
      quantizeSchwartzValue a.coefficient (tensorVec ψ v) x = 0)
    (u : 𝓢(CoordinateSpace n, ℂ)) (hu : HasCompactSupport u) :
    quantizeSchwartzValue (a.map toSpanSingletonMap).coefficient u x = 0 := by
  ext v
  rw [quantizeSchwartzValue_map_toSpanSingletonMap_apply, _root_.zero_apply]
  set φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) := u.toTestFunction hu (subset_univ _)
  set ψ₁ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ) := TestFunction.postcompCLM Complex.reCLM φ
  set ψ₂ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ) := TestFunction.postcompCLM Complex.imCLM φ
  have hsplit : u.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v) =
      tensorVec ψ₁ v + tensorVec ψ₂ (Complex.I • v) := by
    ext y
    simp only [_root_.add_apply, tensorVec_apply, SchwartzMap.postcompCLM_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ψ₁, ψ₂, φ, TestFunction.postcompCLM_apply,
      SchwartzMap.coe_toTestFunction, Function.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply]
    conv_lhs => rw [← Complex.re_add_im (u y)]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  obtain ⟨C, hC⟩ := a.exists_norm_coefficient_le {x} isCompact_singleton
  rw [hsplit, quantizeSchwartzValue_add_right
    (a.continuous_coefficient_slice x).aestronglyMeasurable (hC x rfl), h, h, add_zero]

/-- **Spatial support and the kernel.** For a closed set `C` of positions, the Schwartz kernel of
`Op(a)` is supported in `C × ℝⁿ` exactly when `a` vanishes at the positions outside `C`. -/
theorem dsupport_schwartzKernel_subset_prod_univ_iff (a : Symbol n V W m)
    {C : Set (CoordinateSpace n)} (hC : IsClosed C) :
    dsupport a.schwartzKernel ⊆ C ×ˢ univ ↔ ∀ x ∉ C, ∀ ξ, a.coefficient (x, ξ) = 0 := by
  refine ⟨fun h ↦ ?_, dsupport_schwartzKernel_subset_prod_univ a hC⟩
  have hvan : IsVanishingOn a.schwartzKernel (Cᶜ ×ˢ univ) :=
    (isVanishingOn_iff_disjoint_dsupport _ (hC.isOpen_compl.prod isOpen_univ)).2
      (disjoint_left.2 fun _ hp hp' ↦ hp.1 (h hp').1)
  -- The kernel vanishes on `(ℝⁿ \ C) × ℝⁿ`, so `∫ φ(x) Op(a)(ψ v)(x) dx = 0` for every test
  -- function `φ` supported off `C`: the smooth function `Op(a)(ψ v)` vanishes off `C`, for every
  -- real test function `ψ` and every `v ∈ V`.
  have hzero (ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (v : V) {x : CoordinateSpace n}
      (hx : x ∉ C) : quantizeSchwartzValue a.coefficient (tensorVec ψ v) x = 0 := by
    have hf : Continuous (quantizeSchwartzValue a.coefficient (tensorVec ψ v)) :=
      (contDiff_quantizeSchwartzValue _ _).continuous
    have hae := hC.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrable.locallyIntegrableOn _) fun g hg hgc hgC ↦ by
        let φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ) := ⟨g, hg, hgc, subset_univ _⟩
        have hφ := schwartzKernel_prodSMulCLM_apply a φ ψ v (tensorVec_apply ψ v)
        rw [hvan _ ((tsupport_prodSMulCLM_subset φ).trans (prod_mono hgC (subset_univ _))),
          _root_.zero_apply] at hφ
        exact hφ.symm
    exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hC.isOpen_compl.measurableSet).2 hae)
      hC.isOpen_compl hf.continuousOn continuousOn_const hx
  -- The quantization determines the symbol at each position `x ∉ C`.
  intro x hx ξ
  obtain ⟨C', hC'⟩ := (a.map toSpanSingletonMap).exists_norm_coefficient_le {x} isCompact_singleton
  have hb := eq_zero_of_forall_quantizeSchwartzValue_eq_zero
    ((a.map toSpanSingletonMap).continuous_coefficient_slice x) (hC' x rfl)
    (quantizeSchwartzValue_map_toSpanSingletonMap_eq_zero fun ψ v ↦ hzero ψ v hx) ξ
  simpa [coefficient_map, toSpanSingletonMap] using congr($hb 1)

/-- **Output support and the kernel.** For a closed set `C` of positions, the Schwartz kernel of
`Op(a)` is supported in `C × ℝⁿ` exactly when `Op(a)` has output support in `C`: `Op(a) u` is
supported in `C` for every compactly supported Schwartz function `u`. Both say that `a` vanishes at
the positions outside `C` (`TauCeti.Symbol.dsupport_schwartzKernel_subset_prod_univ_iff`,
`TauCeti.tsupport_quantizeSchwartzValue_subset_iff`). -/
theorem dsupport_schwartzKernel_subset_prod_univ_iff_tsupport_quantizeSchwartzValue_subset
    (a : Symbol n V W m) {C : Set (CoordinateSpace n)} (hC : IsClosed C) :
    dsupport a.schwartzKernel ⊆ C ×ˢ univ ↔
      ∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u →
        tsupport (quantizeSchwartzValue a.coefficient u) ⊆ C :=
  (dsupport_schwartzKernel_subset_prod_univ_iff a hC).trans
    (tsupport_quantizeSchwartzValue_subset_iff hC (fun x _ ↦ a.continuous_coefficient_slice x)
      fun x _ ↦ (a.exists_norm_coefficient_le {x} isCompact_singleton).imp fun _ hC' ↦
        ⟨m, hC' x rfl⟩).symm

/-- A symbol has compact spatial support exactly when the Schwartz kernel of its quantization is
supported in `K × ℝⁿ` for a compact set `K`. -/
theorem hasCompactSpatialSupport_iff_exists_dsupport_schwartzKernel_subset {a : Symbol n V W m} :
    a.HasCompactSpatialSupport ↔
      ∃ K : Set (CoordinateSpace n), IsCompact K ∧ dsupport a.schwartzKernel ⊆ K ×ˢ univ := by
  rw [hasCompactSpatialSupport_iff]
  exact exists_congr fun K ↦ and_congr_right fun hK ↦
    (dsupport_schwartzKernel_subset_prod_univ_iff a hK.isClosed).symm

/-- The kernel of a nonzero constant symbol `T`, such as the identity, is not supported in
`C × ℝⁿ` for any closed proper subset `C`, although it is the measure carried by the diagonal
(`TauCeti.Symbol.schwartzKernel_const_apply`): proper support of the kernel is weaker than spatial
support of the symbol. -/
theorem not_dsupport_schwartzKernel_const_subset_prod_univ {T : V →L[ℂ] W} (hT : T ≠ 0)
    {C : Set (CoordinateSpace n)} (hC : IsClosed C) (hCu : C ≠ univ) :
    ¬dsupport (const T : Symbol n V W 0).schwartzKernel ⊆ C ×ˢ univ := by
  rw [dsupport_schwartzKernel_subset_prod_univ_iff _ hC]
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem C).1 hCu
  exact fun h ↦ hT (by simpa [coefficient_const] using h x hx 0)

/-! ### The kernel off the diagonal -/

omit [CompleteSpace V] [CompleteSpace W] in
private theorem locallyIntegrableOn_offDiagonalKernel (a : Symbol n V W m) :
    LocallyIntegrableOn (Function.uncurry (offDiagonalKernel a))
      (Opens.diagonalCompl (CoordinateSpace n) : Set (CoordinateSpace n × CoordinateSpace n))
      volume :=
  (continuousOn_offDiagonalKernel a).locallyIntegrableOn
    (Opens.diagonalCompl (CoordinateSpace n)).isOpen.measurableSet

/-- The kernel agrees with the off-diagonal kernel on tensor products of test functions with
disjoint supports. -/
private theorem schwartzKernel_prodSMulCLM_apply_of_disjoint (a : Symbol n V W m)
    {φ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)} (hφψ : Disjoint (tsupport φ) (tsupport ψ))
    (v : V) :
    a.schwartzKernel (prodSMulCLM ψ (subset_univ _) φ) v =
      ∫ x, ∫ y, (ψ y * φ x) • offDiagonalKernel a x y v := by
  set u : 𝓢(CoordinateSpace n, V) := tensorVec ψ v
  have hu (y : CoordinateSpace n) : u y = ψ y • v := tensorVec_apply ψ v y
  have hut : tsupport u ⊆ tsupport ψ := by
    rw [show ⇑u = fun y ↦ ψ y • v from funext hu]
    exact tsupport_smul_subset_left _ _
  rw [schwartzKernel_prodSMulCLM_apply a φ ψ v hu]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport φ
  · dsimp only
    rw [quantizeSchwartzValue_eq_integral_offDiagonalKernel a
      (ψ.hasCompactSupport.mono' ((subset_tsupport _).trans hut))
      fun h ↦ hφψ.notMem_of_mem_left hx (hut h), ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [hu, smul_smul, mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport hx]

omit [CompleteSpace V] [CompleteSpace W] in
/-- A continuous compactly supported function with support off the diagonal, times the off-diagonal
kernel, is integrable. -/
private theorem integrable_smul_offDiagonalKernel (a : Symbol n V W m)
    {Φ : CoordinateSpace n × CoordinateSpace n → ℝ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ)
    (hΦd : tsupport Φ ⊆ (diagonal (CoordinateSpace n))ᶜ) :
    Integrable fun p ↦ Φ p • Function.uncurry (offDiagonalKernel a) p := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hΦc.smul_right
  exact (hΦ.continuousOn.smul (continuousOn_offDiagonalKernel a)).continuous_of_tsupport_subset
    isClosed_diagonal.isOpen_compl ((tsupport_smul_subset_left _ _).trans hΦd)

/-- On a rectangle `s × t` off the diagonal, the restriction of the Schwartz kernel to the
complement of the diagonal is the off-diagonal kernel. -/
private theorem isVanishingOn_restrictCLM_sub_ofFun (a : Symbol n V W m)
    {s t : Opens (CoordinateSpace n)} (hst : Disjoint (s : Set (CoordinateSpace n)) t) :
    IsVanishingOn (restrictCLM a.schwartzKernel -
      ofFun (Opens.diagonalCompl _) (Function.uncurry (offDiagonalKernel a)) volume ⊤ :
        𝓓'(Opens.diagonalCompl (CoordinateSpace n), V →L[ℂ] W)) ((s : Set _) ×ˢ (t : Set _)) := by
  intro χ hχ
  let V' : Opens (CoordinateSpace n × CoordinateSpace n) :=
    ⟨(s : Set _) ×ˢ (t : Set _), s.isOpen.prod t.isOpen⟩
  have hV'W : V' ≤ Opens.diagonalCompl _ := fun p hp ↦
    Opens.mem_diagonalCompl.2 (hst.ne_of_mem hp.1 hp.2)
  -- The restriction to `V'` vanishes on tensor products, hence vanishes.
  have hT' : (restrictCLM (restrictCLM a.schwartzKernel -
      ofFun (Opens.diagonalCompl _) (Function.uncurry (offDiagonalKernel a)) volume ⊤ :
        𝓓'(Opens.diagonalCompl (CoordinateSpace n), V →L[ℂ] W)) : 𝓓'(V', V →L[ℂ] W)) = 0 :=
    TestFunction.ext_prodSMulCLM (Ω := s) (O := t) rfl fun ψ φ ↦ by
      set φ₀ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ) := monoCLM ℝ φ
      set ψ₀ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ) := monoCLM ℝ ψ
      have hφ₀ : ⇑φ₀ = φ := coe_monoCLM_of_le le_rfl le_top φ
      have hψ₀ : ⇑ψ₀ = ψ := coe_monoCLM_of_le le_rfl le_top ψ
      have hdisj : Disjoint (tsupport φ₀) (tsupport ψ₀) := by
        rw [hφ₀, hψ₀]
        exact hst.mono φ.tsupport_subset ψ.tsupport_subset
      -- The tensor product, extended by zero to the complement of the diagonal.
      set Φ : 𝓓(Opens.diagonalCompl (CoordinateSpace n), ℝ) :=
        monoCLM ℝ (prodSMulCLM ψ (V := V') subset_rfl φ)
      have hΦ : ⇑Φ = fun p ↦ ψ p.2 * φ p.1 := by
        rw [coe_monoCLM_of_le le_rfl hV'W]
        ext p
        simp [prodSMulCLM_apply]
      have hΦ₀ : (monoCLM ℝ Φ : 𝓓((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), ℝ)) =
          prodSMulCLM ψ₀ (subset_univ _) φ₀ := by
        ext p
        rw [coe_monoCLM_of_le le_rfl le_top, hΦ, prodSMulCLM_apply, hφ₀, hψ₀, smul_eq_mul]
      have hint : Integrable fun p ↦ Φ p • Function.uncurry (offDiagonalKernel a) p :=
        integrable_smul_offDiagonalKernel a Φ.continuous Φ.hasCompactSupport Φ.tsupport_subset
      rw [zero_apply, restrictCLM_apply, sub_apply, restrictCLM_apply, hΦ₀,
        ofFun_apply (locallyIntegrableOn_offDiagonalKernel a), sub_eq_zero]
      ext v
      rw [schwartzKernel_prodSMulCLM_apply_of_disjoint a hdisj,
        integral_smul_apply_eq_integral_integral hint]
      simp [hΦ, hφ₀, hψ₀]
  obtain ⟨χ', rfl⟩ := exists_monoCLM_eq_of_tsupport_subset ℝ hV'W hχ
  rw [← restrictCLM_apply, hT', zero_apply]

/-- **The kernel is the off-diagonal kernel away from the diagonal.** Restricted to the
complement of the diagonal, the Schwartz kernel of `Op(a)` is the smooth function
`TauCeti.Symbol.offDiagonalKernel a` (`TauCeti.Symbol.contDiffOn_offDiagonalKernel`). So the
singularities of `K_a` lie on the diagonal. -/
theorem restrictCLM_schwartzKernel_compl_diagonal (a : Symbol n V W m) :
    (restrictCLM a.schwartzKernel :
        𝓓'(Opens.diagonalCompl (CoordinateSpace n), V →L[ℂ] W)) =
      ofFun _ (Function.uncurry (offDiagonalKernel a)) volume ⊤ := by
  -- The difference vanishes on the rectangles `B(x, r) × B(y, r)` with `2 r = dist x y`, which
  -- cover the complement of the diagonal.
  let r : Opens.diagonalCompl (CoordinateSpace n) → ℝ := fun q ↦ dist q.val.1 q.val.2 / 2
  have hr (q : Opens.diagonalCompl (CoordinateSpace n)) : 0 < r q :=
    half_pos (dist_pos.2 (Opens.mem_diagonalCompl.1 q.property))
  have hT := isVanishingOn_of_forall_inter _
    (U := fun q : Opens.diagonalCompl (CoordinateSpace n) ↦
      Metric.ball q.val.1 (r q) ×ˢ Metric.ball q.val.2 (r q))
    (fun q ↦ Metric.isOpen_ball.prod Metric.isOpen_ball)
    (fun q ↦ ⟨Metric.mem_ball_self (hr q), Metric.mem_ball_self (hr q)⟩)
    (Opens.diagonalCompl _).isOpen
    fun q ↦ (isVanishingOn_restrictCLM_sub_ofFun a (s := ⟨_, Metric.isOpen_ball⟩)
      (t := ⟨_, Metric.isOpen_ball⟩) (Metric.ball_disjoint_ball (add_halves _).le)).mono
        inter_subset_left
  exact sub_eq_zero.1 (ContinuousLinearMap.ext fun χ ↦ hT χ χ.tsupport_subset)

/-- **The kernel is smooth off the diagonal.** On every open set `U` of pairs `(x, y)` with
`x ≠ y`, the Schwartz kernel of `Op(a)` is the function `TauCeti.Symbol.offDiagonalKernel a`. -/
theorem restrictCLM_schwartzKernel_eq_ofFun_offDiagonalKernel (a : Symbol n V W m)
    {U : Opens (CoordinateSpace n × CoordinateSpace n)}
    (hU : (U : Set (CoordinateSpace n × CoordinateSpace n)) ⊆ {p | p.1 ≠ p.2}) :
    (restrictCLM a.schwartzKernel : 𝓓'(U, V →L[ℂ] W)) =
      ofFun U (Function.uncurry (offDiagonalKernel a)) volume ⊤ := by
  have hU' : U ≤ Opens.diagonalCompl (CoordinateSpace n) := fun p hp ↦
    Opens.mem_diagonalCompl.2 (hU hp)
  rw [← restrictCLM_restrictCLM hU' le_top, restrictCLM_schwartzKernel_compl_diagonal]
  ext φ
  rw [restrictCLM_apply, ofFun_apply (locallyIntegrableOn_offDiagonalKernel a),
    ofFun_apply ((locallyIntegrableOn_offDiagonalKernel a).mono_set hU'),
    coe_monoCLM_of_le le_rfl hU']

/-- **The kernel off the diagonal.** On a test function `Φ` whose support misses the diagonal, the
Schwartz kernel of `Op(a)` is integration against the smooth off-diagonal kernel:
`K_a(Φ) = ∫ Φ(x, y) K_a(x, y) d(x, y)` with `K_a(x, y) = TauCeti.Symbol.offDiagonalKernel a x y`. -/
theorem schwartzKernel_apply_of_disjoint_diagonal (a : Symbol n V W m)
    {Φ : 𝓓((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), ℝ)}
    (hΦ : Disjoint (tsupport Φ) (diagonal (CoordinateSpace n))) :
    a.schwartzKernel Φ = ∫ p, Φ p • offDiagonalKernel a p.1 p.2 := by
  obtain ⟨Φ', rfl⟩ := exists_monoCLM_eq_of_tsupport_subset ℝ
    (Ω' := Opens.diagonalCompl (CoordinateSpace n)) le_top
    (hΦ.subset_compl_right.trans (Opens.coe_diagonalCompl _).ge)
  refine ((restrictCLM_apply _ Φ').symm.trans
    (DFunLike.congr_fun (restrictCLM_schwartzKernel_compl_diagonal a) Φ')).trans
    ((ofFun_apply (locallyIntegrableOn_offDiagonalKernel a)).trans ?_)
  rw [coe_monoCLM_of_le le_rfl le_top, Function.uncurry_def]

end Symbol

end TauCeti
