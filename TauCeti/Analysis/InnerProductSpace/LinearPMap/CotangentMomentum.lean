/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HalfLineMomentum
public import TauCeti.MeasureTheory.Function.Lp.Curry
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The momentum operator on the cotangent bundle of the half-line

The cotangent bundle of the half-line is `T*(0, ∞) = (0, ∞) × ℝ`, with position `q > 0` and
momentum `p`, and its Liouville measure is `dq dp`. For a real `ℏ`, the momentum operator
`P φ = iℏ ∂φ/∂q` on `L²((0, ∞) × ℝ)`, with domain the test functions `C_c^∞((0, ∞) × ℝ)`, is
`TauCeti.cotangentHalfLineMomentum ℏ`. It is densely defined and, by integration by parts in `q`,
symmetric. For `ℏ > 0`, writing `P†` for its adjoint, its deficiency spaces are

* `ker (P† - i) = 0`;
* `ker (P† + i) = {e^{-q/ℏ} g(p) : g ∈ L²(ℝ)}`, the tensor product of the deficiency vector
  `e^{-q/ℏ}` of the momentum on the half-line (`TauCeti.halfLineMomentumDeficiencyVector`) with
  `L²(ℝ)`, which is infinite-dimensional.

So the deficiency indices are `(0, ∞)`, against `(0, 1)` for the momentum `iℏ d/dq` on `L²(0, ∞)`
(`TauCeti.halfLineMomentum`). As there, a self-adjoint extension would force the two deficiency
spaces to vanish together, so `P` has no self-adjoint extension and is not essentially
self-adjoint.

The deficiency spaces are computed slice by slice in the momentum variable. Fubini's theorem for
Bochner spaces identifies `L²((0, ∞) × ℝ)` with `L²((0, ∞); L²(ℝ))`, sending `u` to
`U(q) = u(q, ·)` (`MeasureTheory.Lp.curryₗᵢ`). Testing `P† u = c ℏ i u` against the products
`ψ(p) g(q)` of test functions shows that `U` is a distributional solution of `U' = c U` with
values in `L²(ℝ)`, hence `U(q) = e^{c q} g` for some `g ∈ L²(ℝ)`; this is square-integrable on
`(0, ∞)` only when `c < 0` or `g = 0`. Conversely, integration by parts in `q` shows that
`e^{-q/ℏ} g(p)` lies in `ker (P† + i)` for every `g`.

In geometric quantization, with the exact prequantum connection `∇ = d + iθ/ℏ` for the
tautological form `θ = p dq` on `T*(0, ∞)`, the Hamiltonian vector field of the momentum `p` is
`∂/∂q`, and the prequantum operator `Q_p = iℏ ∇_{∂/∂q} + p` is `iℏ ∂/∂q`. So `P` is `Q_p` on the
compactly supported smooth sections of the prequantum line. The Hamiltonian flow of `p`
translates `q` and leaves `T*(0, ∞)` in finite time, and `P` shows that essential
self-adjointness of prequantum operators can fail when the Hamiltonian flow is incomplete.

## Main declarations

* `TauCeti.cotangentHalfLineMomentum ℏ`: the operator `φ ↦ iℏ ∂φ/∂q` on `L²((0, ∞) × ℝ)` with
  domain `C_c^∞((0, ∞) × ℝ)`.
* `TauCeti.mem_domain_cotangentHalfLineMomentum_iff`, `TauCeti.cotangentHalfLineMomentum_apply`
  and `TauCeti.coeFn_cotangentHalfLineMomentum_apply`: its domain and values.
* `TauCeti.dense_domain_cotangentHalfLineMomentum`,
  `TauCeti.isFormalAdjoint_cotangentHalfLineMomentum`: it is densely defined and symmetric.
* `TauCeti.ker_subScalar_I_adjoint_cotangentHalfLineMomentum_eq_bot`: the deficiency space
  `ker (P† - i)` is `0`.
* `TauCeti.ker_subScalar_neg_I_adjoint_cotangentHalfLineMomentum_eq_range`: the deficiency space
  `ker (P† + i)` is the image of `g ↦ e^{-q/ℏ} g(p)` on `L²(ℝ)`, and
  `TauCeti.not_finiteDimensional_ker_subScalar_neg_I_adjoint_cotangentHalfLineMomentum`: it is
  infinite-dimensional.
* `TauCeti.not_isSelfAdjoint_of_cotangentHalfLineMomentum_le` and
  `TauCeti.not_isSelfAdjoint_closure_cotangentHalfLineMomentum`: `P` has no self-adjoint
  extension, and is not essentially self-adjoint.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Section X.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Filter TopologicalSpace Complex
open scoped ContDiff Distributions InnerProductSpace ComplexConjugate _root_.LinearPMap LineDeriv

/-- The cotangent bundle `(0, ∞) × ℝ` of the half-line, as an open subset of `ℝ × ℝ`. -/
local notation "T₊" =>
  Opens.mk (SProd.sprod (Ioi (0 : ℝ)) (univ : Set ℝ) : Set (ℝ × ℝ))
    (IsOpen.prod isOpen_Ioi isOpen_univ)

/-- The open half-line `(0, ∞)`, as an open subset of `ℝ`. -/
local notation "Ω₊" => Opens.mk (Ioi (0 : ℝ)) isOpen_Ioi

/-- The Liouville measure `dq dp` on `(0, ∞) × ℝ`. -/
local notation "μT" => Measure.prod (volume.restrict (Ioi (0 : ℝ))) (volume : Measure ℝ)

/-- The Hilbert space `L²((0, ∞) × ℝ)`. -/
local notation "L²T" => Lp ℂ 2 μT

/-- The class in `L²((0, ∞) × ℝ)` of a test function on `(0, ∞) × ℝ`, as a `ℂ`-linear map. -/
local notation "ιT" =>
  ((TestFunction.ambientToLp ℂ 2 μT : 𝓓(T₊, ℂ) →L[ℂ] L²T) : 𝓓(T₊, ℂ) →ₗ[ℂ] L²T)

/-- The position direction `∂/∂q`. -/
local notation "e₁" => ((1 : ℝ), (0 : ℝ))

/-- The slices `q ↦ u(q, ·)` of `u ∈ L²((0, ∞) × ℝ)`, an element of `L²((0, ∞); L²(ℝ))`. -/
local notation "curryT" =>
  Lp.curryₗᵢ (p := 2) ℂ ℂ (volume.restrict (Ioi (0 : ℝ))) (volume : Measure ℝ)
    ENNReal.ofNat_ne_top

/-! ### The Liouville measure as a restriction of Lebesgue measure -/

/-- The Liouville measure on `(0, ∞) × ℝ` is Lebesgue measure on `ℝ × ℝ` restricted to
`(0, ∞) × ℝ`. -/
private theorem prod_restrict_Ioi_eq : μT = volume.restrict (Ioi (0 : ℝ) ×ˢ univ) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- An integral over `(0, ∞) × ℝ` of a function vanishing off `(0, ∞) × ℝ` is an integral over
the whole plane. -/
private theorem integral_prod_restrict_Ioi_eq {F : ℝ × ℝ → ℂ}
    (hF : ∀ z ∉ Ioi (0 : ℝ) ×ˢ univ, F z = 0) : ∫ z, F z ∂μT = ∫ z, F z := by
  rw [prod_restrict_Ioi_eq, setIntegral_eq_integral_of_forall_compl_eq_zero hF]

/-- A function integrable on `(0, ∞) × ℝ` and vanishing off it is integrable on the plane. -/
private theorem integrable_of_integrable_prod_restrict_Ioi {F : ℝ × ℝ → ℂ}
    (hF : ∀ z ∉ Ioi (0 : ℝ) ×ˢ univ, F z = 0) (h : Integrable F μT) : Integrable F := by
  rw [prod_restrict_Ioi_eq] at h
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero h hF

/-- A test function on `(0, ∞) × ℝ` vanishes off `(0, ∞) × ℝ`. -/
private theorem apply_eq_zero_of_notMem (φ : 𝓓(T₊, ℂ)) {z : ℝ × ℝ}
    (hz : z ∉ Ioi (0 : ℝ) ×ˢ univ) : φ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hz (φ.tsupport_subset h)

/-! ### Test functions on `(0, ∞) × ℝ` in `L²` -/

/-- A test function on `(0, ∞) × ℝ` is determined by its class in `L²((0, ∞) × ℝ)`. -/
private theorem ambientToLp_injective :
    Function.Injective (TestFunction.ambientToLp ℂ 2 μT : 𝓓(T₊, ℂ) → L²T) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ ↦
    TestFunction.ambientToLp_restrict_injective (𝕜 := ℂ) (p := 2) (μ := volume) ?_
  rw [map_zero, Lp.eq_zero_iff_ae_eq_zero]
  have hae := (TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := μT) φ).symm.trans
    (Lp.eq_zero_iff_ae_eq_zero.mp hφ)
  rw [prod_restrict_Ioi_eq] at hae
  exact (TestFunction.coeFn_ambientToLp φ).trans hae

/-- The `L²((0, ∞) × ℝ)` pairing with the class of a test function. -/
private theorem inner_ambientToLp_left (φ : 𝓓(T₊, ℂ)) (u : L²T) :
    ⟪ιT φ, u⟫_ℂ = ∫ z, conj (φ z) * u z ∂μT := by
  rw [ContinuousLinearMap.coe_coe, TestFunction.inner_ambientToLp_left]
  simp_rw [RCLike.inner_apply']

private theorem inner_ambientToLp_ambientToLp (φ ψ : 𝓓(T₊, ℂ)) :
    ⟪ιT φ, ιT ψ⟫_ℂ = ∫ z, conj (φ z) * ψ z ∂μT := by
  rw [inner_ambientToLp_left]
  refine integral_congr_ae ?_
  filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := μT) ψ] with z hz
  rw [ContinuousLinearMap.coe_coe, hz]

/-- **Integration by parts in `q` against a test function on `(0, ∞) × ℝ`.** If `W` has the
derivative `W'` in the direction `∂/∂q` on the support of `φ`, and `W`, `W'` are square-integrable
on `(0, ∞) × ℝ`, then `∫ conj (∂φ/∂q) W = -∫ conj φ W'`. -/
private theorem integral_conj_lineDerivOp_mul (φ : 𝓓(T₊, ℂ)) {W W' : ℝ × ℝ → ℂ}
    (hW : ∀ z ∈ tsupport φ, HasLineDerivAt ℝ W (W' z) z e₁) (hWm : MemLp W 2 μT)
    (hW'm : MemLp W' 2 μT) :
    ∫ z, conj (∂_{e₁} φ z) * W z ∂μT = -∫ z, conj (φ z) * W' z ∂μT := by
  -- The pairing `(a, b) ↦ conj a * b` is real bilinear.
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp conjCLE.toContinuousLinearMap
  have hB (a b : ℂ) : B a b = conj a * b := by simp [B]
  have hφ' (z : ℝ × ℝ) (hz : z ∉ Ioi (0 : ℝ) ×ˢ univ) : ∂_{e₁} φ z = 0 :=
    apply_eq_zero_of_notMem _ hz
  -- Lebesgue measure on `ℝ × ℝ` is the product of the Lebesgue measures.
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (ℝ × ℝ))) (B := B) (f := φ) (f' := fun z ↦ ∂_{e₁} φ z) (g := W)
    (g' := W') (v := e₁)
    (integrable_of_integrable_prod_restrict_Ioi (fun z hz ↦ by simp [hφ' z hz])
      ((∂_{e₁} φ).integrable_bilin_of_memLp B hWm))
    (integrable_of_integrable_prod_restrict_Ioi
      (fun z hz ↦ by simp [apply_eq_zero_of_notMem φ hz]) (φ.integrable_bilin_of_memLp B hW'm))
    (integrable_of_integrable_prod_restrict_Ioi
      (fun z hz ↦ by simp [apply_eq_zero_of_notMem φ hz]) (φ.integrable_bilin_of_memLp B hWm))
    (fun z _ ↦ by
      rw [TestFunction.lineDerivOp_apply]
      exact (φ.contDiff.differentiable (by simp) z).lineDifferentiableAt.hasLineDerivAt) hW
  simp only [hB] at key
  rw [integral_prod_restrict_Ioi_eq fun z hz ↦ by simp [hφ' z hz],
    integral_prod_restrict_Ioi_eq fun z hz ↦ by simp [apply_eq_zero_of_notMem φ hz], key,
    neg_neg]

/-! ### The operator -/

/-- The operator `φ ↦ iℏ ∂φ/∂q` on the test functions on `(0, ∞) × ℝ`. -/
private def cotangentMomentumTest (ℏ : ℝ) : 𝓓(T₊, ℂ) →ₗ[ℂ] 𝓓(T₊, ℂ) :=
  (I * ℏ) • (TestFunction.lineDerivCLM ℂ e₁ : 𝓓(T₊, ℂ) →L[ℂ] 𝓓(T₊, ℂ)).toLinearMap

private theorem cotangentMomentumTest_apply (ℏ : ℝ) (φ : 𝓓(T₊, ℂ)) :
    cotangentMomentumTest ℏ φ = (I * ℏ) • ∂_{e₁} φ :=
  (rfl)

private theorem cotangentMomentumTest_apply_apply (ℏ : ℝ) (φ : 𝓓(T₊, ℂ)) (z : ℝ × ℝ) :
    cotangentMomentumTest ℏ φ z = I * ℏ * ∂_{e₁} φ z := by
  rw [cotangentMomentumTest_apply, smul_apply, smul_eq_mul]

/-- **The momentum operator on the cotangent bundle of the half-line**: the operator
`φ ↦ iℏ ∂φ/∂q` on `L²((0, ∞) × ℝ)`, for the Liouville measure `dq dp`, with domain the classes of
the test functions on `(0, ∞) × ℝ`. -/
def cotangentHalfLineMomentum (ℏ : ℝ) : L²T →ₗ.[ℂ] L²T :=
  LinearMap.domainOperator ιT (ιT ∘ₗ cotangentMomentumTest ℏ) ambientToLp_injective

variable {ℏ : ℝ}

/-- The domain of the momentum on `T*(0, ∞)` consists of the classes of test functions on
`(0, ∞) × ℝ`. -/
theorem mem_domain_cotangentHalfLineMomentum_iff {u : L²T} :
    u ∈ (cotangentHalfLineMomentum ℏ).domain ↔
      ∃ φ : 𝓓(T₊, ℂ), TestFunction.ambientToLp ℂ 2 μT φ = u := by
  simp only [cotangentHalfLineMomentum, LinearMap.mem_domain_domainOperator_iff,
    ContinuousLinearMap.coe_coe]

/-- The class of a test function on `(0, ∞) × ℝ` lies in the domain of the momentum on
`T*(0, ∞)`. -/
@[simp]
theorem ambientToLp_mem_domain_cotangentHalfLineMomentum (φ : 𝓓(T₊, ℂ)) :
    TestFunction.ambientToLp ℂ 2 μT φ ∈ (cotangentHalfLineMomentum ℏ).domain :=
  mem_domain_cotangentHalfLineMomentum_iff.2 ⟨φ, rfl⟩

private theorem cotangentHalfLineMomentum_ambientToLp (φ : 𝓓(T₊, ℂ)) :
    cotangentHalfLineMomentum ℏ ⟨ιT φ, ambientToLp_mem_domain_cotangentHalfLineMomentum φ⟩ =
      ιT (cotangentMomentumTest ℏ φ) := by
  -- This lemma, `mem_domain_cotangentHalfLineMomentum_iff`, and
  -- `isFormalAdjoint_cotangentHalfLineMomentum` unfold the definition as a
  -- `LinearMap.domainOperator`.
  exact (LinearMap.domainOperator_apply_mk ιT (ιT ∘ₗ cotangentMomentumTest ℏ)
    ambientToLp_injective φ _).trans (LinearMap.comp_apply _ _ φ)

/-- The momentum on `T*(0, ∞)` sends the class of a test function `φ` to the class of
`iℏ ∂φ/∂q`. -/
@[simp]
theorem cotangentHalfLineMomentum_apply (φ : 𝓓(T₊, ℂ)) :
    cotangentHalfLineMomentum ℏ ⟨_, ambientToLp_mem_domain_cotangentHalfLineMomentum φ⟩ =
      TestFunction.ambientToLp ℂ 2 μT ((I * ℏ) • ∂_{e₁} φ) := by
  simpa only [ContinuousLinearMap.coe_coe, cotangentMomentumTest_apply] using
    cotangentHalfLineMomentum_ambientToLp (ℏ := ℏ) φ

/-- A representative of the momentum on `T*(0, ∞)` of the class of a test function `φ` is
`(q, p) ↦ iℏ ∂φ/∂q (q, p)`. -/
theorem coeFn_cotangentHalfLineMomentum_apply (φ : 𝓓(T₊, ℂ)) :
    cotangentHalfLineMomentum ℏ ⟨_, ambientToLp_mem_domain_cotangentHalfLineMomentum φ⟩ =ᵐ[μT]
      fun z ↦ I * ℏ * lineDeriv ℝ (φ : ℝ × ℝ → ℂ) z e₁ := by
  rw [cotangentHalfLineMomentum_apply]
  filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := μT)
    ((I * ℏ) • ∂_{e₁} φ)] with z hz
  rw [hz, smul_apply, smul_eq_mul, TestFunction.lineDerivOp_apply]

/-- The momentum on `T*(0, ∞)` is densely defined: an `L²((0, ∞) × ℝ)` function orthogonal to
every test function vanishes. -/
theorem dense_domain_cotangentHalfLineMomentum :
    Dense ((cotangentHalfLineMomentum ℏ).domain : Set L²T) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro u hu
  have hloc : LocallyIntegrableOn u (Ioi (0 : ℝ) ×ˢ univ) volume := by
    refine locallyIntegrableOn_of_locallyIntegrable_restrict ?_
    rw [← prod_restrict_Ioi_eq]
    exact (Lp.memLp u).locallyIntegrable (by norm_num)
  have h : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), u z = 0 :=
    (ae_restrict_iff' (measurableSet_Ioi.prod .univ)).mpr <|
      (isOpen_Ioi.prod isOpen_univ).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
        fun g hg hgc hgs ↦ by
          set φ : 𝓓(T₊, ℂ) :=
            TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM ⟨g, hg, hgc, hgs⟩
          have hφ (z : ℝ × ℝ) : φ z = g z := by
            rw [TestFunction.postcompCLM_apply, Function.comp_apply, ofRealCLM_apply,
              TestFunction.coe_mk]
          have h := (Submodule.mem_orthogonal _ _).mp hu (ιT φ)
            (ambientToLp_mem_domain_cotangentHalfLineMomentum φ)
          rw [inner_ambientToLp_left, integral_prod_restrict_Ioi_eq fun z hz ↦ by
            simp [apply_eq_zero_of_notMem φ hz]] at h
          simpa only [hφ, conj_ofReal, real_smul] using h
  rw [← prod_restrict_Ioi_eq] at h
  exact Lp.eq_zero_iff_ae_eq_zero.mpr h

/-- The momentum on `T*(0, ∞)` is symmetric, by integration by parts in `q`. -/
theorem isFormalAdjoint_cotangentHalfLineMomentum :
    (cotangentHalfLineMomentum ℏ).IsFormalAdjoint (cotangentHalfLineMomentum ℏ) := by
  refine (LinearMap.isFormalAdjoint_domainOperator_iff
    (ι := ιT) (A := ιT ∘ₗ cotangentMomentumTest ℏ)
    (ι' := ιT) (B := ιT ∘ₗ cotangentMomentumTest ℏ)).2 ?_
  intro φ ψ
  simp only [LinearMap.comp_apply, inner_ambientToLp_ambientToLp,
    cotangentMomentumTest_apply_apply, map_mul, conj_I, conj_ofReal]
  have hparts := integral_conj_lineDerivOp_mul φ (W := ψ) (W' := fun z ↦ ∂_{e₁} ψ z)
    (fun z _ ↦ by
      rw [TestFunction.lineDerivOp_apply]
      exact (ψ.contDiff.differentiable (by simp) z).lineDifferentiableAt.hasLineDerivAt)
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport)
    ((∂_{e₁} ψ).continuous.memLp_of_hasCompactSupport (∂_{e₁} ψ).hasCompactSupport)
  calc ∫ z, -I * ℏ * conj (∂_{e₁} φ z) * ψ z ∂μT
      = -I * ℏ * ∫ z, conj (∂_{e₁} φ z) * ψ z ∂μT := by
        rw [← integral_const_mul]; simp only [mul_assoc]
    _ = ∫ z, conj (φ z) * (I * ℏ * ∂_{e₁} ψ z) ∂μT := by
        rw [hparts, ← integral_neg, ← integral_const_mul]
        congr 1; ext z; ring

/-! ### The deficiency spaces -/

/-- If `P† u = c ℏ i u`, then `u` is a distributional solution of `∂u/∂q = c u` on
`(0, ∞) × ℝ`, tested against the products `ψ(p) h(q)` with `h = g' + c g`. -/
private theorem integral_mul_smul_eq_zero (hℏ : ℏ ≠ 0) {c : ℝ} {u : L²T}
    (hu : u ∈ (cotangentHalfLineMomentum ℏ)†.domain)
    (hAu : (cotangentHalfLineMomentum ℏ)† ⟨u, hu⟩ = ((c : ℂ) * ℏ * I) • u) (g : 𝓓(Ω₊, ℝ))
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ z, (ψ z.2 * (deriv g z.1 + c * g z.1)) • u z ∂μT = 0 := by
  have hV : ((Ω₊ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) ⊆ (T₊ : Set (ℝ × ℝ)) :=
    fun _ h ↦ ⟨h.1, mem_univ _⟩
  set φ : 𝓓(T₊, ℂ) :=
    TestFunction.prodSMulCLM ψ hV (TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM g)
  have hφ (z : ℝ × ℝ) : φ z = ψ z.2 * g z.1 := by
    rw [TestFunction.prodSMulCLM_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
      ofRealCLM_apply, real_smul]
  have hφ' (z : ℝ × ℝ) : ∂_{e₁} φ z = ψ z.2 * deriv g z.1 := by
    rw [TestFunction.lineDerivOp_prodSMulCLM, LineDeriv.lineDerivOp_left_zero]
    simp only [add_apply, TestFunction.prodSMulCLM_apply,
      zero_apply, zero_smul, add_zero, TestFunction.lineDerivOp_one_apply_eq_deriv]
    have hd := (g.contDiff.differentiable (by simp) z.1).hasDerivAt.ofReal_comp
    have hcoe : (TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM g : ℝ → ℂ) = fun x ↦ (g x : ℂ) :=
      funext fun x ↦ by rw [TestFunction.postcompCLM_apply, Function.comp_apply, ofRealCLM_apply]
    rw [hcoe, hd.deriv, real_smul]
  have hsymm : ⟪ιT (cotangentMomentumTest ℏ φ), u⟫_ℂ = ⟪ιT φ, ((c : ℂ) * ℏ * I) • u⟫_ℂ := by
    rw [← cotangentHalfLineMomentum_ambientToLp, ← hAu]
    exact (LinearPMap.adjoint_isFormalAdjoint dense_domain_cotangentHalfLineMomentum).symm
      ⟨ιT φ, ambientToLp_mem_domain_cotangentHalfLineMomentum φ⟩ ⟨u, hu⟩
  -- The class of `iℏ (∂φ/∂q + c φ)` is orthogonal to `u`.
  have h0 : ⟪ιT (cotangentMomentumTest ℏ φ + ((I * ℏ * c : ℂ)) • φ), u⟫_ℂ = 0 := by
    rw [map_add, map_smul, inner_add_left, inner_smul_left, hsymm, inner_smul_right]
    simp only [map_mul, conj_I, conj_ofReal]
    ring
  rw [inner_ambientToLp_left] at h0
  have hval (z : ℝ × ℝ) :
      conj ((cotangentMomentumTest ℏ φ + ((I * ℏ * c : ℂ)) • φ) z) * u z =
        -I * ℏ * ((ψ z.2 * (deriv g z.1 + c * g z.1)) • u z) := by
    rw [add_apply, smul_apply, cotangentMomentumTest_apply_apply, hφ',
      hφ, real_smul]
    simp only [smul_eq_mul, map_add, map_mul, conj_I, conj_ofReal, ofReal_add, ofReal_mul]
    ring
  simp_rw [hval] at h0
  rw [integral_const_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by simp [hℏ])

/-- If `P† u = c ℏ i u`, then the slices `U(q) = u(q, ·)` form a distributional solution of
`U' = c U` on `(0, ∞)` with values in `L²(ℝ)`. -/
private theorem integral_smul_curry_eq_zero (hℏ : ℏ ≠ 0) {c : ℝ} {u : L²T}
    (hu : u ∈ (cotangentHalfLineMomentum ℏ)†.domain)
    (hAu : (cotangentHalfLineMomentum ℏ)† ⟨u, hu⟩ = ((c : ℂ) * ℏ * I) • u) (g : 𝓓(Ω₊, ℝ)) :
    ∫ x, (deriv g x + c * g x) • curryT u x = 0 := by
  set h : 𝓓(Ω₊, ℝ) := ∂_{(1 : ℝ)} g + c • g
  have hh (x : ℝ) : h x = deriv g x + c * g x := by
    simp [h]
  have hV : ((Ω₊ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) ⊆ (T₊ : Set (ℝ × ℝ)) :=
    fun _ h ↦ ⟨h.1, mem_univ _⟩
  simp_rw [← hh]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (h.tsupport_subset h')]]
  refine Lp.eq_zero_of_forall_integral_testFunction_smul_eq_zero fun ψ ↦ ?_
  -- Pairing with `ψ` in the momentum variable commutes with the integral in `q`.
  set Λ : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] ℂ :=
    TestFunction.lpPairingCLM (ContinuousLinearMap.lsmul ℝ ℝ) 2 volume ψ
  have hΛ (w : Lp ℂ 2 (volume : Measure ℝ)) : Λ w = ∫ p, ψ p • w p := by
    simp [Λ]
  rw [← hΛ, ← Λ.integral_comp_comm (h.integrable_smul_of_memLp (Lp.memLp (curryT u)))]
  have hslice : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      Λ (h x • curryT u x) = ∫ p, (ψ p * h x) • u (x, p) := by
    filter_upwards [Lp.ae_ae_curryₗᵢ_apply (p := 2) ℂ ENNReal.ofNat_ne_top u] with x hx
    rw [map_smul, hΛ, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hx] with p hp
    rw [hp, smul_smul, mul_comm]
  rw [integral_congr_ae hslice]
  have hint : Integrable (fun z : ℝ × ℝ ↦ (ψ z.2 * h z.1) • u z) μT := by
    simpa only [TestFunction.prodSMulCLM_apply, smul_eq_mul] using
      (TestFunction.prodSMulCLM ψ hV h).integrable_smul_of_memLp (Lp.memLp u)
  rw [← integral_prod _ hint]
  simpa only [hh] using integral_mul_smul_eq_zero hℏ hu hAu g ψ

/-- If `P† u = c ℏ i u`, then the slices of `u` are `u(q, ·) = e^{c q} v` for some
`v ∈ L²(ℝ)`. -/
private theorem exists_ae_eq_exp_smul (hℏ : ℏ ≠ 0) {c : ℝ} {u : L²T}
    (hu : u ∈ (cotangentHalfLineMomentum ℏ)†.domain)
    (hAu : (cotangentHalfLineMomentum ℏ)† ⟨u, hu⟩ = ((c : ℂ) * ℏ * I) • u) :
    ∃ v : Lp ℂ 2 (volume : Measure ℝ),
      curryT u =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun q ↦ Real.exp (c * q) • v :=
  (Lp.locallyIntegrableOn (curryT u) (by norm_num)
    ).exists_ae_eq_exp_smul_Ioi_of_integral_deriv_add_mul_smul_eq_zero c
      fun g hg hgc hgs ↦ integral_smul_curry_eq_zero hℏ hu hAu ⟨g, hg, hgc, hgs⟩

/-- **The deficiency space `ker (P† - i)` of the momentum on `T*(0, ∞)` vanishes.** The slices
of a solution of `iℏ ∂u/∂q = i u` are `e^{q/ℏ} v`, which is square-integrable in `q` only if
`v = 0`. -/
theorem ker_subScalar_I_adjoint_cotangentHalfLineMomentum_eq_bot (hℏ : 0 < ℏ) :
    ((cotangentHalfLineMomentum ℏ)†.subScalar I).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  obtain ⟨hu, hAu⟩ := LinearPMap.mem_ker_subScalar_iff.mp hu
  obtain ⟨v, hv⟩ := exists_ae_eq_exp_smul hℏ.ne' (c := ℏ⁻¹) hu (by
    rw [hAu, ofReal_inv, inv_mul_cancel₀ (ofReal_ne_zero.2 hℏ.ne'), one_mul])
  have hv0 : v = 0 := by
    by_contra hne
    have hmem : MemLp (fun _ : ℝ ↦ v) 2 (volume.restrict (Ioi (0 : ℝ))) := by
      refine (Lp.memLp (curryT u)).mono aestronglyMeasurable_const ?_
      filter_upwards [hv, ae_restrict_mem measurableSet_Ioi] with x hx hx0
      rw [hx, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact le_mul_of_one_le_left (norm_nonneg v)
        (Real.one_le_exp (mul_nonneg (inv_nonneg.2 hℏ.le) (le_of_lt hx0)))
    rw [memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top] at hmem
    simp [hne, Real.volume_Ioi] at hmem
  refine (curryT).injective ?_
  rw [map_zero]
  refine Lp.eq_zero_iff_ae_eq_zero.mpr (hv.trans (Eventually.of_forall fun x ↦ ?_))
  simp [hv0]

/-- The decaying exponential `q ↦ e^{-q/ℏ}` times a function of `p`, and its derivative in the
direction `∂/∂q`. -/
private theorem hasLineDerivAt_exp_neg_div_mul (g : ℝ → ℂ) (z : ℝ × ℝ) :
    HasLineDerivAt ℝ (fun z : ℝ × ℝ ↦ (Real.exp (-z.1 / ℏ) : ℂ) * g z.2)
      (-ℏ⁻¹ * ((Real.exp (-z.1 / ℏ) : ℂ) * g z.2)) z e₁ := by
  have h : HasDerivAt (fun q : ℝ ↦ (Real.exp (-q / ℏ) : ℂ)) (-ℏ⁻¹ * Real.exp (-z.1 / ℏ) : ℝ)
      (z.1 + 0) := by
    rw [add_zero]
    exact ((hasDerivAt_neg z.1).div_const ℏ).exp.ofReal_comp.congr_deriv (by congr 1; ring)
  have hline := (h.comp_const_add z.1 0).mul_const (g z.2)
  simp only [HasLineDerivAt, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one,
    mul_zero, add_zero]
  convert hline using 1
  push_cast
  ring

/-- Integration by parts in `q` against `e^{-q/ℏ} g(p)`, for `g ∈ L²(ℝ)`: the pairing
`⟪iℏ ∂φ/∂q, e^{-q/ℏ} g⟫` is `⟪φ, -i e^{-q/ℏ} g⟫`. -/
private theorem inner_cotangentMomentumTest_prodMul (hℏ : 0 < ℏ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓓(T₊, ℂ)) :
    ⟪ιT (cotangentMomentumTest ℏ φ), Lp.prodMul (halfLineMomentumDeficiencyVector hℏ) g⟫_ℂ =
      ⟪ιT φ, (-I) • Lp.prodMul (halfLineMomentumDeficiencyVector hℏ) g⟫_ℂ := by
  set w := Lp.prodMul (halfLineMomentumDeficiencyVector hℏ) g
  set W : ℝ × ℝ → ℂ := fun z ↦ (Real.exp (-z.1 / ℏ) : ℂ) * g z.2
  have hWm : MemLp W 2 μT :=
    ((Lp.memLp (halfLineMomentumDeficiencyVector hℏ)).ae_eq
      (coeFn_halfLineMomentumDeficiencyVector hℏ)).mul_prod (Lp.memLp g)
  have hw : w =ᵐ[μT] W := by
    filter_upwards [Lp.coeFn_prodMul (halfLineMomentumDeficiencyVector hℏ) g,
      Measure.quasiMeasurePreserving_fst.ae (coeFn_halfLineMomentumDeficiencyVector hℏ)]
      with z h₁ h₂
    rw [h₁, h₂]
  have hparts := integral_conj_lineDerivOp_mul φ (W := W)
    (W' := fun z ↦ -ℏ⁻¹ * W z) (fun z _ ↦ hasLineDerivAt_exp_neg_div_mul g z) hWm
    (hWm.const_mul _)
  have h₁ : ∫ z, conj (cotangentMomentumTest ℏ φ z) * w z ∂μT =
      -I * ℏ * ∫ z, conj (∂_{e₁} φ z) * W z ∂μT := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hw] with z hz
    rw [hz, cotangentMomentumTest_apply_apply]
    simp only [map_mul, conj_I, conj_ofReal]
    ring
  have h₂ : ∫ z, conj (φ z) * w z ∂μT = ∫ z, conj (φ z) * W z ∂μT := by
    refine integral_congr_ae ?_
    filter_upwards [hw] with z hz
    rw [hz]
  have h₃ : ∫ z, conj (φ z) * (-ℏ⁻¹ * W z) ∂μT = -ℏ⁻¹ * ∫ z, conj (φ z) * W z ∂μT := by
    rw [← integral_const_mul]
    congr 1
    ext z
    ring
  have hℏ' : (ℏ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℏ.ne'
  rw [inner_smul_right, inner_ambientToLp_left, inner_ambientToLp_left, h₁, h₂, hparts, h₃]
  push_cast
  linear_combination (-I * ∫ z, conj (φ z) * W z ∂μT) * mul_inv_cancel₀ hℏ'

/-- For `g ∈ L²(ℝ)`, the function `e^{-q/ℏ} g(p)` lies in the deficiency space `ker (P† + i)`. -/
private theorem prodMul_mem_ker_subScalar_neg_I (hℏ : 0 < ℏ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.prodMul (halfLineMomentumDeficiencyVector hℏ) g ∈
      ((cotangentHalfLineMomentum ℏ)†.subScalar (-I)).ker := by
  set w := Lp.prodMul (halfLineMomentumDeficiencyVector hℏ) g
  have hcond : ∀ x : (cotangentHalfLineMomentum ℏ).domain,
      ⟪(-I) • w, (x : L²T)⟫_ℂ = ⟪w, cotangentHalfLineMomentum ℏ x⟫_ℂ := by
    rintro ⟨_, hφ⟩
    obtain ⟨φ, hφu⟩ := mem_domain_cotangentHalfLineMomentum_iff.mp hφ
    rw [← ContinuousLinearMap.coe_coe] at hφu
    subst hφu
    rw [Submodule.coe_mk, cotangentHalfLineMomentum_ambientToLp, ← inner_conj_symm,
      ← inner_cotangentMomentumTest_prodMul hℏ g φ, inner_conj_symm]
  have hdom : w ∈ (cotangentHalfLineMomentum ℏ)†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists w ⟨_, hcond⟩
  exact LinearPMap.mem_ker_subScalar_iff.mpr
    ⟨hdom, LinearPMap.adjoint_apply_eq dense_domain_cotangentHalfLineMomentum _ hcond⟩

/-- **The deficiency space `ker (P† + i)` of the momentum on `T*(0, ∞)`** consists of the
functions `e^{-q/ℏ} g(p)` with `g ∈ L²(ℝ)`: it is the image of `L²(ℝ)` under the tensor product
with the deficiency vector `e^{-q/ℏ}` of the momentum on the half-line. -/
theorem ker_subScalar_neg_I_adjoint_cotangentHalfLineMomentum_eq_range (hℏ : 0 < ℏ) :
    ((cotangentHalfLineMomentum ℏ)†.subScalar (-I)).ker =
      LinearMap.range ((Lp.prodMulL ℂ (halfLineMomentumDeficiencyVector hℏ) :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] L²T) : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] L²T) := by
  ext u
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Lp.prodMulL_apply]
  constructor
  · intro hu
    obtain ⟨hu, hAu⟩ := LinearPMap.mem_ker_subScalar_iff.mp hu
    obtain ⟨v, hv⟩ := exists_ae_eq_exp_smul hℏ.ne' (c := -ℏ⁻¹) hu (by
      rw [hAu, ofReal_neg, ofReal_inv, neg_mul, inv_mul_cancel₀ (ofReal_ne_zero.2 hℏ.ne'),
        neg_one_mul])
    refine ⟨v, (curryT).injective (Lp.ext ?_)⟩
    filter_upwards [Lp.curryₗᵢ_prodMul_ae_eq (p := 2) ENNReal.ofNat_ne_top
      (halfLineMomentumDeficiencyVector hℏ) v, coeFn_halfLineMomentumDeficiencyVector hℏ, hv]
      with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, Complex.coe_smul]
    congr 2
    ring
  · rintro ⟨v, rfl⟩
    exact prodMul_mem_ker_subScalar_neg_I hℏ v

/-- **The deficiency space `ker (P† + i)` of the momentum on `T*(0, ∞)` is
infinite-dimensional.** Together with `ker_subScalar_I_adjoint_cotangentHalfLineMomentum_eq_bot`,
the deficiency indices are `(0, ∞)`. -/
theorem not_finiteDimensional_ker_subScalar_neg_I_adjoint_cotangentHalfLineMomentum
    (hℏ : 0 < ℏ) :
    ¬ FiniteDimensional ℂ ((cotangentHalfLineMomentum ℏ)†.subScalar (-I)).ker := by
  intro hfin
  set e := halfLineMomentumDeficiencyVector hℏ
  -- `g ↦ e^{-q/ℏ} g(p)` is injective: its slices are `e^{-q/ℏ} g`.
  have hinj (v : Lp ℂ 2 (volume : Measure ℝ)) (hv : Lp.prodMul e v = 0) : v = 0 := by
    have hA : curryT (Lp.prodMul e v) = 0 := by rw [hv, map_zero]
    have hae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), (Real.exp (-x / ℏ) : ℂ) • v = 0 := by
      filter_upwards [Lp.curryₗᵢ_prodMul_ae_eq (p := 2) ENNReal.ofNat_ne_top e v,
        coeFn_halfLineMomentumDeficiencyVector hℏ,
        Lp.coeFn_zero (Lp ℂ 2 (volume : Measure ℝ)) 2 (volume.restrict (Ioi (0 : ℝ)))]
        with x h₁ h₂ h₃
      rw [hA, h₃, h₂] at h₁
      exact h₁.symm
    have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot :=
      ae_restrict_neBot.2 (by simp [Real.volume_Ioi])
    obtain ⟨x, hx⟩ := hae.exists
    exact (smul_eq_zero.mp hx).resolve_left (ofReal_ne_zero.2 (Real.exp_pos _).ne')
  let T : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] ((cotangentHalfLineMomentum ℏ)†.subScalar (-I)).ker :=
    LinearMap.codRestrict _ ((Lp.prodMulL ℂ e : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] L²T) :
      Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] L²T) fun v ↦ by
        rw [ker_subScalar_neg_I_adjoint_cotangentHalfLineMomentum_eq_range hℏ]
        exact LinearMap.mem_range_self _ v
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv ↦
    hinj v (by simpa [T] using congrArg Subtype.val hv)
  refine L2.not_finiteDimensional_of_pairwise_disjoint (𝕜 := ℂ) (μ := (volume : Measure ℝ))
    (A := fun k : ℕ ↦ Ioo (k : ℝ) (k + 1)) (fun _ ↦ measurableSet_Ioo)
    (fun _ ↦ by simp [Real.volume_Ioo]) (fun _ ↦ by simp [Real.volume_Ioo]) ?_
    (FiniteDimensional.of_injective T hT)
  intro j k hjk
  have h := pairwise_disjoint_Ioo_intCast (α := ℝ) (i := (j : ℤ)) (j := (k : ℤ))
    (by exact_mod_cast hjk)
  simpa only [Function.onFun, Int.cast_natCast] using h

/-- **The momentum on `T*(0, ∞)` has no self-adjoint extension**: its deficiency spaces
`ker (P† - i) = 0` and `ker (P† + i)`, which is infinite-dimensional, would have to vanish
together. -/
theorem not_isSelfAdjoint_of_cotangentHalfLineMomentum_le (hℏ : 0 < ℏ) {B : L²T →ₗ.[ℂ] L²T}
    (hB : cotangentHalfLineMomentum ℏ ≤ B) : ¬ IsSelfAdjoint B := fun hBs ↦ by
  have h := hBs.ker_subScalar_adjoint_conj_eq_bot hB dense_domain_cotangentHalfLineMomentum
    (c := I) (by simp) (ker_subScalar_I_adjoint_cotangentHalfLineMomentum_eq_bot hℏ)
  have h1 := not_finiteDimensional_ker_subScalar_neg_I_adjoint_cotangentHalfLineMomentum hℏ
  rw [← conj_I, h] at h1
  exact h1 inferInstance

/-- **The momentum on `T*(0, ∞)` is not essentially self-adjoint**: its closure is not
self-adjoint. -/
theorem not_isSelfAdjoint_closure_cotangentHalfLineMomentum (hℏ : 0 < ℏ) :
    ¬ IsSelfAdjoint (cotangentHalfLineMomentum ℏ).closure :=
  not_isSelfAdjoint_of_cotangentHalfLineMomentum_le hℏ (cotangentHalfLineMomentum ℏ).le_closure

end TauCeti
