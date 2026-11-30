/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzKernel.Operations
public import TauCeti.Analysis.Pseudodifferential.OffDiagonalKernel
public import TauCeti.Analysis.Distribution.TestFunction.Schwartz
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
import TauCeti.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# The Schwartz kernel of a pseudodifferential operator

Let `a` be a scalar symbol of order `m` on `ℝⁿ` (`TauCeti.Symbol n ℂ ℂ m`), with only local
estimates in the position. Its Kohn–Nirenberg quantization `Op(a)` sends a real test function `ψ`
to the smooth function `Op(a) ψ` (`TauCeti.quantizeSchwartzValue`), hence to the distribution
`φ ↦ ∫ φ · Op(a) ψ`. This file attaches to `Op(a)` its **Schwartz kernel**: the unique
complex-valued distribution `K_a` on `ℝⁿ × ℝⁿ` with

`K_a (φ ⊗ ψ) = ∫ φ(x) Op(a) ψ (x) dx`

for all real test functions `φ` and `ψ` (`TauCeti.Symbol.schwartzKernel`). Formally
`K_a(x, y) = (2π)⁻ⁿ ∫ exp(i ⟪x - y, ξ⟫) a(x, ξ) dξ`; this integral converges only for `m < -n`, and
in general `K_a` is a distribution, for instance the Dirac mass on the diagonal for `a = 1`.

It exists by the Schwartz kernel theorem (`LinearMap.existsUnique_kernelOperator_eq`): for a fixed
test function `φ`, the pairing `ψ ↦ ∫ φ · Op(a) ψ` is continuous on test functions, because on the
support of `φ` the operator `Op(a)` agrees with `Op(θ a)` for a cutoff `θ` equal to `1` there, and
`θ a` has growth bounds uniform in the position, so that `Op(θ a)` is continuous from Schwartz
space to bounded continuous functions (`TauCeti.quantizeSchwartzCLM`).

The kernel recovers the operator, `kernelOperator K_a ψ = Op(a) ψ`
(`TauCeti.Symbol.kernelOperator_schwartzKernel`), and is the only distribution doing so
(`TauCeti.Symbol.eq_schwartzKernel_iff`). It is linear in the symbol
(`TauCeti.Symbol.schwartzKernelₗ`) and only depends on its coefficient. The function kernels of
`TauCeti.Analysis.Pseudodifferential.Kernel` and
`TauCeti.Analysis.Pseudodifferential.OffDiagonalKernel` are identified with it:

* for `m < -n` it is the continuous function `TauCeti.quantizationKernel`
  (`TauCeti.Symbol.schwartzKernel_eq_ofFun_quantizationKernel`);
* for every order, on every open set of pairs `(x, y)` with `x ≠ y`, so away from the diagonal,
  it is the smooth function `TauCeti.Symbol.offDiagonalKernel`
  (`TauCeti.Symbol.restrictCLM_schwartzKernel_eq_ofFun_offDiagonalKernel`).

The support of the kernel reflects the supports of the operator:

* if `Op(a)` has its kernel within distance `R` of the diagonal in the sense of
  `TauCeti.Symbol.HasNearDiagonalKernel`, a condition stated on Schwartz inputs, then the
  distribution `K_a` is supported in `{(x, y) | dist x y ≤ R}`
  (`TauCeti.Symbol.HasNearDiagonalKernel.dsupport_schwartzKernel_subset`);
* if `a` vanishes at the positions outside a closed set `C`, then `K_a` is supported in `C × ℝⁿ`
  (`TauCeti.Symbol.dsupport_schwartzKernel_subset_prod_univ`).

## Main definitions

* `TauCeti.Symbol.schwartzKernel`: the Schwartz kernel `K_a` of `Op(a)`.
* `TauCeti.Symbol.schwartzKernelₗ`: the Schwartz kernel as a linear map in the symbol.

## Main results

* `TauCeti.Symbol.kernelOperator_schwartzKernel`, `TauCeti.Symbol.schwartzKernel_apply_prodSMulCLM`:
  `K_a (φ ⊗ ψ) = ∫ φ · Op(a) ψ`.
* `TauCeti.Symbol.eq_schwartzKernel_iff`: uniqueness of the kernel.
* `TauCeti.Symbol.schwartzKernel_add`, `TauCeti.Symbol.schwartzKernel_smul`,
  `TauCeti.Symbol.schwartzKernel_zero`, `TauCeti.Symbol.schwartzKernel_neg`,
  `TauCeti.Symbol.schwartzKernel_sub`, `TauCeti.Symbol.schwartzKernel_congr`: linearity in the
  symbol, and dependence on the coefficient only.
* `TauCeti.Symbol.schwartzKernel_eq_ofFun_quantizationKernel`: the function kernel for `m < -n`.
* `TauCeti.Symbol.restrictCLM_schwartzKernel_eq_ofFun_offDiagonalKernel`: the smooth kernel off
  the diagonal.
* `TauCeti.Symbol.HasNearDiagonalKernel.dsupport_schwartzKernel_subset`,
  `TauCeti.Symbol.dsupport_schwartzKernel_subset_prod_univ`: support bounds.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.2.1 (the Schwartz kernel theorem).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (the kernel of a pseudodifferential operator, smooth off the diagonal).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §1.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Distribution
open scoped SchwartzMap Distributions BoundedContinuousFunction ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ}

/-- The open set `ℝⁿ × ℝⁿ` is the product of the open sets `ℝⁿ`. -/
private theorem coe_top_eq_prod :
    ((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)) :
        Set (CoordinateSpace n × CoordinateSpace n)) =
      ((⊤ : Opens (CoordinateSpace n)) : Set (CoordinateSpace n)) ×ˢ
        ((⊤ : Opens (CoordinateSpace n)) : Set (CoordinateSpace n)) := by
  simp

/-- The lift `y ↦ (ψ y : ℂ)` of a real test function `ψ` has the same topological support. -/
private theorem tsupport_postcompCLM_ofRealCLM (ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    tsupport (SchwartzMap.postcompCLM Complex.ofRealCLM (TestFunction.toSchwartzMapCLM ℝ ψ)) =
      tsupport ψ := by
  unfold tsupport
  congr 1
  ext y
  simp

/-- A scalar continuous linear map applied to the lift `(ψ y : ℂ)` of a real test function `ψ` is
`ψ y` times its value at `1`. -/
private theorem clm_apply_postcompCLM_ofRealCLM (k : ℂ →L[ℂ] ℂ)
    (ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (y : CoordinateSpace n) :
    k (SchwartzMap.postcompCLM Complex.ofRealCLM (TestFunction.toSchwartzMapCLM ℝ ψ) y) =
      ψ y • k 1 := by
  rw [SchwartzMap.postcompCLM_apply, TestFunction.toSchwartzMapCLM_apply, Complex.ofRealCLM_apply,
    ← Complex.coe_smul, ← map_smul, smul_eq_mul, mul_one]

/-- The operator `ψ ↦ Op(a) ψ` from real test functions to complex-valued distributions. -/
private def quantizeOfFunₗ (a : Symbol n ℂ ℂ m) :
    𝓓((⊤ : Opens (CoordinateSpace n)), ℝ) →ₗ[ℝ] 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ) where
  toFun ψ := ofFun ⊤ (quantizeSchwartzValue a.coefficient
    (SchwartzMap.postcompCLM Complex.ofRealCLM (TestFunction.toSchwartzMapCLM ℝ ψ))) volume ⊤
  map_add' ψ ψ' := by
    rw [map_add, map_add,
      ← ofFun_add ((a.locallyIntegrable_quantizeSchwartzValue_coefficient _).locallyIntegrableOn _)
        ((a.locallyIntegrable_quantizeSchwartzValue_coefficient _).locallyIntegrableOn _)]
    congr 1
    funext x
    obtain ⟨C, -, hC⟩ := a.exists_bound_coefficient_slice x
    exact quantizeSchwartzValue_add_right (a.continuous_coefficient_slice x).aestronglyMeasurable
      hC _ _
  map_smul' c ψ := by
    rw [map_smul, map_smul, RingHom.id_apply, ← ofFun_smul]
    congr 1
    funext x
    rw [← Complex.coe_smul, quantizeSchwartzValue_smul_right, Pi.smul_apply, Complex.coe_smul]

private theorem quantizeOfFunₗ_apply (a : Symbol n ℂ ℂ m)
    (ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    quantizeOfFunₗ a ψ = ofFun ⊤ (quantizeSchwartzValue a.coefficient
      (SchwartzMap.postcompCLM Complex.ofRealCLM (TestFunction.toSchwartzMapCLM ℝ ψ))) volume ⊤ :=
  rfl

/-- For a fixed test function `φ`, the pairing `ψ ↦ ∫ φ · Op(a) ψ` is continuous on test
functions. On the support of `φ`, `Op(a)` agrees with `Op(θ a)` for a cutoff `θ` equal to `1`
there, and `Op(θ a)` is continuous into bounded continuous functions. -/
private theorem continuous_quantizeOfFunₗ_apply (a : Symbol n ℂ ℂ m)
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    Continuous fun ψ ↦ quantizeOfFunₗ a ψ φ := by
  obtain ⟨θ, hθ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := (⊤ : Opens (CoordinateSpace n))) φ.hasCompactSupport.isCompact (by simp)
  -- The cut-off symbol `θ(x) a(x, ξ)` has compact spatial support, so it is uniform.
  have hθc : ContDiff ℝ ∞ fun y ↦ (θ y : ℂ) := Complex.ofRealCLM.contDiff.comp θ.contDiff
  have hu := (hasCompactSpatialSupport_smulLeft hθc
    (θ.hasCompactSupport.comp_left Complex.ofReal_zero) a).isUniform
  -- On the support of `φ`, the quantizations of `a` and `θ a` agree.
  have heq (ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) : quantizeOfFunₗ a ψ φ =
      ∫ x, φ x • quantizeUniformCLM (smulLeft hθc a) hu
        (SchwartzMap.postcompCLM Complex.ofRealCLM (TestFunction.toSchwartzMapCLM ℝ ψ)) x := by
    rw [quantizeOfFunₗ_apply,
      ofFun_apply ((a.locallyIntegrable_quantizeSchwartzValue_coefficient _).locallyIntegrableOn _)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · rw [quantizeUniformCLM_apply, quantizeSchwartzValue_smulLeft, hθ.self_of_nhdsSet x hx,
        Complex.ofReal_one, one_smul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp_rw [heq]
  exact (φ.continuous.integrable_of_hasCompactSupport
    φ.hasCompactSupport).continuous_integral_smul.comp
      ((((SchwartzMap.toBoundedContinuousFunctionCLM ℂ _ _).comp
        (quantizeUniformCLM (smulLeft hθc a) hu)).restrictScalars ℝ).continuous.comp
        ((SchwartzMap.postcompCLM Complex.ofRealCLM).continuous.comp
          (TestFunction.toSchwartzMapCLM ℝ).continuous))

/-- The **Schwartz kernel** of the quantization of a scalar symbol `a`: the unique complex-valued
distribution `K_a` on `ℝⁿ × ℝⁿ` with `K_a (φ ⊗ ψ) = ∫ φ · Op(a) ψ` for all real test functions
`φ` and `ψ` (`TauCeti.Symbol.schwartzKernel_apply_prodSMulCLM`,
`TauCeti.Symbol.eq_schwartzKernel_iff`). -/
def schwartzKernel (a : Symbol n ℂ ℂ m) :
    𝓓'((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), ℂ) :=
  (LinearMap.existsUnique_kernelOperator_eq (quantizeOfFunₗ a)
    (continuous_quantizeOfFunₗ_apply a) coe_top_eq_prod).exists.choose

/-- **The kernel recovers the operator.** The operator with Schwartz kernel `K_a` sends a real test
function `ψ` to the distribution of the function `Op(a) ψ`. -/
@[simp]
theorem kernelOperator_schwartzKernel (a : Symbol n ℂ ℂ m)
    (ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    kernelOperator (subset_univ _) a.schwartzKernel ψ = ofFun ⊤ (quantizeSchwartzValue
      a.coefficient (SchwartzMap.postcompCLM Complex.ofRealCLM
        (TestFunction.toSchwartzMapCLM ℝ ψ))) volume ⊤ :=
  LinearMap.congr_fun (LinearMap.existsUnique_kernelOperator_eq (quantizeOfFunₗ a)
    (continuous_quantizeOfFunₗ_apply a) coe_top_eq_prod).exists.choose_spec ψ

/-- The Schwartz kernel `K_a` takes the value `∫ φ · Op(a) ψ` on the tensor product `φ ⊗ ψ` of real
test functions. -/
@[simp]
theorem schwartzKernel_apply_prodSMulCLM (a : Symbol n ℂ ℂ m)
    (ψ φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    a.schwartzKernel (TestFunction.prodSMulCLM ψ (subset_univ _) φ) =
      ∫ x, φ x • quantizeSchwartzValue a.coefficient (SchwartzMap.postcompCLM Complex.ofRealCLM
        (TestFunction.toSchwartzMapCLM ℝ ψ)) x := by
  rw [← kernelOperator_apply, kernelOperator_schwartzKernel,
    ofFun_apply ((a.locallyIntegrable_quantizeSchwartzValue_coefficient _).locallyIntegrableOn _)]

/-- **Uniqueness of the kernel.** A distribution on `ℝⁿ × ℝⁿ` is the Schwartz kernel of `Op(a)`
exactly when its operator sends every real test function `ψ` to `Op(a) ψ`. -/
theorem eq_schwartzKernel_iff (a : Symbol n ℂ ℂ m)
    {K : 𝓓'((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), ℂ)} :
    K = a.schwartzKernel ↔ ∀ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ),
      kernelOperator (subset_univ _) K ψ = ofFun ⊤ (quantizeSchwartzValue a.coefficient
        (SchwartzMap.postcompCLM Complex.ofRealCLM (TestFunction.toSchwartzMapCLM ℝ ψ))) volume ⊤ :=
  ⟨fun h ↦ h ▸ kernelOperator_schwartzKernel a, fun h ↦ kernelOperator_injective coe_top_eq_prod
    (LinearMap.ext fun ψ ↦ (h ψ).trans (kernelOperator_schwartzKernel a ψ).symm)⟩

/-- The Schwartz kernel only depends on the coefficient of the symbol, whatever its order. -/
theorem schwartzKernel_congr {m' : ℝ} {a : Symbol n ℂ ℂ m} {b : Symbol n ℂ ℂ m'}
    (h : a.coefficient = b.coefficient) : a.schwartzKernel = b.schwartzKernel :=
  (eq_schwartzKernel_iff b).2 fun ψ ↦ by rw [kernelOperator_schwartzKernel, h]

/-- The Schwartz kernel of a sum of symbols is the sum of their Schwartz kernels. -/
@[simp]
theorem schwartzKernel_add (a b : Symbol n ℂ ℂ m) :
    (a + b).schwartzKernel = a.schwartzKernel + b.schwartzKernel := by
  refine ((eq_schwartzKernel_iff (a + b)).2 fun ψ ↦ ?_).symm
  rw [map_add, LinearMap.add_apply, kernelOperator_schwartzKernel, kernelOperator_schwartzKernel,
    ← ofFun_add ((a.locallyIntegrable_quantizeSchwartzValue_coefficient _).locallyIntegrableOn _)
      ((b.locallyIntegrable_quantizeSchwartzValue_coefficient _).locallyIntegrableOn _),
    coefficient_add]
  congr 1
  funext x
  exact (quantizeSchwartzValue_coefficient_add a b _ x).symm

/-- The Schwartz kernel of `c • a` is `c` times the Schwartz kernel of `a`. -/
@[simp]
theorem schwartzKernel_smul (c : ℂ) (a : Symbol n ℂ ℂ m) :
    (c • a).schwartzKernel = c • a.schwartzKernel := by
  refine ((eq_schwartzKernel_iff (c • a)).2 fun ψ ↦ ?_).symm
  ext φ
  rw [kernelOperator_apply, smul_apply, schwartzKernel_apply_prodSMulCLM,
    ofFun_apply
      (((c • a).locallyIntegrable_quantizeSchwartzValue_coefficient _).locallyIntegrableOn _),
    ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [coefficient_smul, quantizeSchwartzValue_smul_left]
  exact smul_comm c (φ x) _

/-- The Schwartz kernel of the zero symbol is zero. -/
@[simp]
theorem schwartzKernel_zero : (0 : Symbol n ℂ ℂ m).schwartzKernel = 0 := by
  refine ((eq_schwartzKernel_iff 0).2 fun ψ ↦ ?_).symm
  have h (u : 𝓢(CoordinateSpace n, ℂ)) :
      quantizeSchwartzValue (0 : Symbol n ℂ ℂ m).coefficient u = 0 :=
    funext fun x ↦ by rw [coefficient_zero, quantizeSchwartzValue_zero_left, Pi.zero_apply]
  rw [map_zero, LinearMap.zero_apply, h, ofFun_zero]

/-- The Schwartz kernel `a ↦ K_a`, as a linear map from symbols of order `m` to distributions. -/
def schwartzKernelₗ :
    Symbol n ℂ ℂ m →ₗ[ℂ] 𝓓'((⊤ : Opens (CoordinateSpace n × CoordinateSpace n)), ℂ) where
  toFun := schwartzKernel
  map_add' := schwartzKernel_add
  map_smul' := schwartzKernel_smul

@[simp]
theorem schwartzKernelₗ_apply (a : Symbol n ℂ ℂ m) : schwartzKernelₗ a = a.schwartzKernel :=
  (rfl)

/-- The Schwartz kernel of `-a` is minus the Schwartz kernel of `a`. -/
@[simp]
theorem schwartzKernel_neg (a : Symbol n ℂ ℂ m) : (-a).schwartzKernel = -a.schwartzKernel :=
  map_neg schwartzKernelₗ a

/-- The Schwartz kernel of a difference of symbols is the difference of their Schwartz kernels. -/
@[simp]
theorem schwartzKernel_sub (a b : Symbol n ℂ ℂ m) :
    (a - b).schwartzKernel = a.schwartzKernel - b.schwartzKernel :=
  map_sub schwartzKernelₗ a b

/-- **The function kernel of a symbol of order below `-n`.** For `m < -n` the Schwartz kernel of
`Op(a)` is the continuous function `K_a(x, y) = ∫ exp(2πi ⟪ζ, x - y⟫) a(x, 2πζ) dζ`
(`TauCeti.quantizationKernel`). -/
theorem schwartzKernel_eq_ofFun_quantizationKernel (a : Symbol n ℂ ℂ m) (hm : m < -n) :
    a.schwartzKernel =
      ofFun ⊤ (fun p ↦ quantizationKernel a.coefficient p.1 p.2 1) volume ⊤ := by
  have hk : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
      quantizationKernel a.coefficient p.1 p.2 1 :=
    (a.continuous_quantizationKernel hm).clm_apply continuous_const
  refine ((eq_schwartzKernel_iff a).2 fun ψ ↦ ?_).symm
  rw [Measure.volume_eq_prod, kernelOperator_ofFun _ (hk.locallyIntegrable.locallyIntegrableOn _)]
  congr 1
  funext x
  rw [quantizeSchwartzValue_eq_integral_quantizationKernel (a.integrable_coefficient hm x)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ (clm_apply_postcompCLM_ofRealCLM _ ψ y).symm)

/-- On an open rectangle `Ω × O` with `Ω` and `O` disjoint, the Schwartz kernel of `Op(a)` is the
function `TauCeti.Symbol.offDiagonalKernel`. -/
private theorem restrictCLM_schwartzKernel_eq_ofFun_offDiagonalKernel_of_prod
    (a : Symbol n ℂ ℂ m) {Ω O : Opens (CoordinateSpace n)}
    (hΩO : Disjoint (Ω : Set (CoordinateSpace n)) O)
    {V : Opens (CoordinateSpace n × CoordinateSpace n)}
    (hV : (V : Set (CoordinateSpace n × CoordinateSpace n)) = (Ω : Set _) ×ˢ (O : Set _)) :
    (restrictCLM a.schwartzKernel : 𝓓'(V, ℂ)) =
      ofFun V (fun p ↦ offDiagonalKernel a p.1 p.2 1) volume ⊤ := by
  have hVdiag : (V : Set (CoordinateSpace n × CoordinateSpace n)) ⊆ {p | p.1 ≠ p.2} := by
    rw [hV]
    rintro p ⟨h₁, h₂⟩ h
    exact disjoint_left.1 hΩO h₁ (h ▸ h₂)
  have hk : LocallyIntegrableOn (fun p : CoordinateSpace n × CoordinateSpace n ↦
      offDiagonalKernel a p.1 p.2 1) V (volume.prod volume) :=
    ((a.continuousOn_offDiagonalKernel.clm_apply continuousOn_const).mono
      hVdiag).locallyIntegrableOn V.isOpen.measurableSet
  refine kernelOperator_injective hV (LinearMap.ext fun ψ ↦ ?_)
  rw [kernelOperator_restrictCLM (subset_univ _) hV.symm.subset le_top le_top le_top,
    kernelOperator_schwartzKernel, Measure.volume_eq_prod, kernelOperator_ofFun _ hk]
  -- Both sides are distributions of functions on `Ω`, which agree there since `ψ` is supported
  -- in `O`, away from `Ω`.
  ext φ
  rw [restrictCLM_apply,
    ofFun_apply ((a.locallyIntegrable_quantizeSchwartzValue_coefficient _).locallyIntegrableOn _),
    ofFun_apply (locallyIntegrableOn_integral_smul hV.symm.subset hk ψ),
    TestFunction.coe_monoCLM_of_le le_rfl le_top]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ tsupport φ
  · have hxΩ : x ∈ (Ω : Set (CoordinateSpace n)) := φ.tsupport_subset hx
    have hψ : ⇑(TestFunction.monoCLM ℝ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) = ψ :=
      TestFunction.coe_monoCLM_of_le le_rfl le_top ψ
    have hxψ : x ∉ tsupport (SchwartzMap.postcompCLM Complex.ofRealCLM
        (TestFunction.toSchwartzMapCLM ℝ (TestFunction.monoCLM ℝ ψ :
          𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)))) := by
      rw [tsupport_postcompCLM_ofRealCLM, hψ]
      exact fun hx' ↦ disjoint_left.1 hΩO hxΩ (ψ.tsupport_subset hx')
    have hψc : HasCompactSupport (SchwartzMap.postcompCLM Complex.ofRealCLM
        (TestFunction.toSchwartzMapCLM ℝ (TestFunction.monoCLM ℝ ψ :
          𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)))) := by
      rw [HasCompactSupport, tsupport_postcompCLM_ofRealCLM]
      exact (TestFunction.monoCLM ℝ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)).hasCompactSupport
    rw [quantizeSchwartzValue_eq_integral_offDiagonalKernel a hψc hxψ]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [clm_apply_postcompCLM_ofRealCLM, hψ]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **The kernel is smooth off the diagonal.** On every open set `V` of pairs `(x, y)` with
`x ≠ y`, for instance the whole complement of the diagonal, the Schwartz kernel of `Op(a)` is the
function `TauCeti.Symbol.offDiagonalKernel`, which is smooth there
(`TauCeti.Symbol.contDiffOn_offDiagonalKernel`). -/
theorem restrictCLM_schwartzKernel_eq_ofFun_offDiagonalKernel (a : Symbol n ℂ ℂ m)
    {V : Opens (CoordinateSpace n × CoordinateSpace n)}
    (hV : (V : Set (CoordinateSpace n × CoordinateSpace n)) ⊆ {p | p.1 ≠ p.2}) :
    (restrictCLM a.schwartzKernel : 𝓓'(V, ℂ)) =
      ofFun V (fun p ↦ offDiagonalKernel a p.1 p.2 1) volume ⊤ := by
  set f : CoordinateSpace n × CoordinateSpace n → ℂ := fun p ↦ offDiagonalKernel a p.1 p.2 1
  have hk : ContinuousOn f V :=
    (a.continuousOn_offDiagonalKernel.clm_apply continuousOn_const).mono hV
  -- Around each point `p` of `V`, a rectangle of disjoint balls inside `V`.
  have hr (p : V) : ∃ r > 0, Metric.ball p.val.1 r ×ˢ Metric.ball p.val.2 r ⊆ V ∧
      Disjoint (Metric.ball p.val.1 r) (Metric.ball p.val.2 r) := by
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 V.isOpen p.val p.property
    have hd : 0 < dist p.val.1 p.val.2 := dist_pos.2 (hV p.property)
    refine ⟨min ε (dist p.val.1 p.val.2 / 2), lt_min hε (half_pos hd), ?_,
      Metric.ball_disjoint_ball (by linarith [min_le_right ε (dist p.val.1 p.val.2 / 2)])⟩
    rw [ball_prod_same]
    exact (Metric.ball_subset_ball (min_le_left _ _)).trans hεV
  choose r hr0 hrV hrd using hr
  -- The difference of both sides vanishes on each of these rectangles.
  have hvan (p : V) : IsVanishingOn
      ((restrictCLM a.schwartzKernel : 𝓓'(V, ℂ)) - ofFun V f volume ⊤)
      (Metric.ball p.val.1 (r p) ×ˢ Metric.ball p.val.2 (r p)) := by
    intro χ hχ
    let W : Opens (CoordinateSpace n × CoordinateSpace n) :=
      ⟨Metric.ball p.val.1 (r p) ×ˢ Metric.ball p.val.2 (r p),
        Metric.isOpen_ball.prod Metric.isOpen_ball⟩
    have hWV : W ≤ V := hrV p
    obtain ⟨χ', rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset hWV hχ
    have h := restrictCLM_schwartzKernel_eq_ofFun_offDiagonalKernel_of_prod a (V := W)
      (Ω := ⟨Metric.ball p.val.1 (r p), Metric.isOpen_ball⟩)
      (O := ⟨Metric.ball p.val.2 (r p), Metric.isOpen_ball⟩) (hrd p) rfl
    rw [sub_apply, ← restrictCLM_apply, restrictCLM_restrictCLM hWV le_top, h,
      ofFun_apply ((hk.mono hWV).locallyIntegrableOn W.isOpen.measurableSet),
      ofFun_apply (hk.locallyIntegrableOn V.isOpen.measurableSet),
      TestFunction.coe_monoCLM_of_le le_rfl hWV, sub_self]
  have hvanV := isVanishingOn_iUnion _ (fun p ↦ Metric.isOpen_ball.prod Metric.isOpen_ball) hvan
  refine sub_eq_zero.1 (ContinuousLinearMap.ext fun φ ↦ hvanV φ fun q hq ↦ ?_)
  have hqV : q ∈ V := φ.tsupport_subset hq
  exact mem_iUnion.2 ⟨⟨q, hqV⟩, Metric.mem_ball_self (hr0 _), Metric.mem_ball_self (hr0 _)⟩

/-- **Proper support.** If `Op(a)` has its kernel within distance `R` of the diagonal, then the
Schwartz kernel of `Op(a)` is supported in `{(x, y) | dist x y ≤ R}`. -/
theorem HasNearDiagonalKernel.dsupport_schwartzKernel_subset {a : Symbol n ℂ ℂ m} {R : ℝ}
    (ha : a.HasNearDiagonalKernel R) :
    dsupport a.schwartzKernel ⊆ {p | dist p.1 p.2 ≤ R} := by
  -- The kernel vanishes on every rectangle `B(x, r) × B(y, r)` with `R + 2 r = dist x y`.
  have hrect (p : CoordinateSpace n × CoordinateSpace n) :
      IsVanishingOn a.schwartzKernel
        (Metric.ball p.1 ((dist p.1 p.2 - R) / 2) ×ˢ Metric.ball p.2 ((dist p.1 p.2 - R) / 2)) := by
    rw [isVanishingOn_prod_iff_kernelOperator coe_top_eq_prod Metric.isOpen_ball Metric.isOpen_ball]
    intro ψ hψ
    rw [kernelOperator_schwartzKernel]
    -- The output `Op(a) ψ` vanishes on the ball around `p.1`, hence so does its distribution.
    refine (isVanishingOn_iff_disjoint_dsupport _ Metric.isOpen_ball).2 <|
      (Disjoint.closure_right (disjoint_left.2 fun x hx (hxf : x ∈ Function.support _) ↦ hxf ?_)
        Metric.isOpen_ball).mono_right
        (dsupport_ofFun_subset_tsupport _ volume)
    refine hasNearDiagonalKernel_iff.1 ha _ x fun y hy ↦ ?_
    -- A point `y` within `R` of `x` is outside the support of `ψ`.
    have hyψ : y ∉ tsupport ψ := fun hy' ↦ by
      have h₁ := Metric.mem_ball.1 hx
      have h₂ := Metric.mem_ball.1 (hψ hy')
      have h₃ := Metric.mem_ball.1 hy
      have := dist_triangle4 p.1 x y p.2
      rw [dist_comm p.1 x, dist_comm x y] at this
      linarith
    simp [image_eq_zero_of_notMem_tsupport hyψ]
  have hW : IsOpen {p : CoordinateSpace n × CoordinateSpace n | R < dist p.1 p.2} :=
    isOpen_lt continuous_const (continuous_fst.dist continuous_snd)
  have hvan : IsVanishingOn a.schwartzKernel {p | R < dist p.1 p.2} := fun χ hχ ↦
    isVanishingOn_iUnion a.schwartzKernel
      (U := fun p : {p : CoordinateSpace n × CoordinateSpace n | R < dist p.1 p.2} ↦
        Metric.ball p.val.1 ((dist p.val.1 p.val.2 - R) / 2) ×ˢ
          Metric.ball p.val.2 ((dist p.val.1 p.val.2 - R) / 2))
      (fun _ ↦ Metric.isOpen_ball.prod Metric.isOpen_ball) (fun p ↦ hrect p.val) χ
      fun q hq ↦ by
        have hq' : R < dist q.1 q.2 := hχ hq
        exact mem_iUnion.2 ⟨⟨q, hq'⟩, Metric.mem_ball_self (div_pos (sub_pos.2 hq') two_pos),
          Metric.mem_ball_self (div_pos (sub_pos.2 hq') two_pos)⟩
  intro p hp
  by_contra h
  have h' : R < dist p.1 p.2 := lt_of_not_ge h
  exact disjoint_left.1 ((isVanishingOn_iff_disjoint_dsupport _ hW).1 hvan) h' hp

/-- **Spatial support.** If `a` vanishes at the positions outside a closed set `C`, then the
Schwartz kernel of `Op(a)` is supported in `C × ℝⁿ`. -/
theorem dsupport_schwartzKernel_subset_prod_univ (a : Symbol n ℂ ℂ m)
    {C : Set (CoordinateSpace n)} (hC : IsClosed C)
    (ha : ∀ x ∉ C, ∀ ξ, a.coefficient (x, ξ) = 0) :
    dsupport a.schwartzKernel ⊆ C ×ˢ univ := by
  have hvan : IsVanishingOn a.schwartzKernel (Cᶜ ×ˢ univ) :=
    (dsupport_kernelOperator_subset_iff coe_top_eq_prod hC _).1 fun ψ ↦ by
      rw [kernelOperator_schwartzKernel]
      refine (dsupport_ofFun_subset_tsupport _ volume).trans (closure_minimal (fun x hx ↦ ?_) hC)
      by_contra hxC
      exact hx (by simp [quantizeSchwartzValue_def, ha x hxC])
  intro p hp
  by_contra h
  have hpC : p ∈ Cᶜ ×ˢ (univ : Set (CoordinateSpace n)) := ⟨fun h' ↦ h ⟨h', mem_univ _⟩, mem_univ _⟩
  exact disjoint_left.1 ((isVanishingOn_iff_disjoint_dsupport _
    (hC.isOpen_compl.prod isOpen_univ)).1 hvan) hpC hp

end Symbol

end TauCeti
