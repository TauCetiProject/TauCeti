/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.Analysis.Distribution.TestFunction.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# Smooth multiplication of test forms and the Leibniz rule for currents

For an open set `Ω` of a real normed space `E`, a smooth scalar function `f : E → 𝕜` acts on
test functions on `Ω` by pointwise multiplication, and a smooth covector field `α : E → E →L[ℝ] ℝ`
acts on test `k`-forms by the wedge product `ω ↦ α ∧ ω`, with values in test `(k + 1)`-forms.
Both are continuous linear maps for the LF topology: the first is Mathlib's
`TestFunction.smulLeftCLM`, the second is built from Mathlib's `TestFunction.bilinLeftCLM`. They
do not enlarge supports and commute with extension of test
functions to a larger open set. Multiplication by a function `g : E → 𝕜` that is `C^n` on `Ω` only,
with no condition off `Ω`, is also a continuous `𝕜`-linear map: on a finite-dimensional space its
restriction to the tests supported in a compact `K ⊆ Ω` is multiplication by a globally `C^n`
function equal to it near `K`, and on an infinite-dimensional space every test function is zero.

The exterior derivative satisfies the Leibniz rule `d (f ω) = df ∧ ω + f dω` on test forms.
Transposing, for a current `T` (a continuous linear functional on test `(k + 1)`-forms), the
current `fT = T ∘ (f ·)` has boundary
`∂(fT) = f ∂T - T ⌞ df`, where `∂T = T ∘ d` and `(T ⌞ df) ω = T (df ∧ ω)`.

The wedge `α ∧ ω` with a one-form is the alternatization of `v ↦ α v • ω`, the operation through
which Mathlib's `extDeriv` is defined, so that it lands in degree `k + 1` like the exterior
derivative. `ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply` identifies it with
the paired wedge `ContinuousAlternatingMap.pairedWedge` of the one-form `α` with `ω`.

## Main declarations

* `TestFunction.tsupport_smulLeftCLM_subset`, `TestFunction.smulLeftCLM_monoCLM`: Mathlib's
  multiplication `φ ↦ f φ` of test functions does not enlarge supports and commutes with extension
  of test functions.
* `TestFunction.smulLeftCLM_of_not_contDiff`: Mathlib's multiplication is zero on a multiplier
  that is not `C^n`.
* `TestFunction.smulLeftCLM_const`, `TestFunction.smulLeftCLM_smul`: multiplication by a constant
  function is scalar multiplication, and multiplication is homogeneous in the multiplier.
* `TestFunction.bilinLeftCLMOfContDiffOn`: the product `φ ↦ B (φ ·) (g ·)` of test functions on `Ω`
  with a function `C^n` on `Ω` only, along a continuous bilinear map `B`. It depends only on the
  values of `g` on `Ω`, is linear in `g`, does not enlarge supports
  (`TestFunction.tsupport_bilinLeftCLMOfContDiffOn_subset`) and commutes with extension of test
  functions.
* `TestFunction.smulLeftCLMOfContDiffOn`: multiplication `φ ↦ g φ` of test functions on `Ω` by a
  function `C^n` on `Ω` only, which depends only on the values of the multiplier on `Ω`
  (`TestFunction.smulLeftCLMOfContDiffOn_congr`).
* `TestFunction.norm_iteratedFDeriv_smulLeftCLM_le`: the Leibniz bound for `a Ψ` when the
  derivatives of `a` are only controlled on a set containing the support of `Ψ`.
* `TestFunction.exists_mul_eq_of_forall_ne_zero`: a test function divided by a `C^m` function
  that does not vanish near its support is a test function, with derivative bounds.
* `TestFunction.exists_sum_mul_eq_ite_of_forall_det_ne_zero`: the same for a matrix of `C^m`
  functions whose determinant does not vanish near the support: the columns of `A⁻¹ φ` are test
  functions, with derivative bounds.
* `TestFunction.hasTemperateGrowth_mul`: the product `χ f` of a test function with a function
  smooth on `Ω` has temperate growth.
* `TestFunction.exists_divergenceCLM_smul_eq`: the bounded test field for the divergence
  product rule.
* `TestFunction.oneFormWedgeCLM`: the wedge `ω ↦ α ∧ ω` of test forms with a smooth one-form.
* `TestFunction.norm_oneFormWedgeCLM_apply_le`: the pointwise bound
  `‖(α ∧ ω) x‖ ≤ (k + 1) ‖α x‖ ‖ω x‖`, with its extended-norm form
  `TestFunction.enorm_oneFormWedgeCLM_apply_le`.
* `TestFunction.pairedWedgeLeftCLM`: the wedge `ω ↦ α ∧ ω` with a function `α` smooth on `Ω`, for
  test functions with values in the alternating forms on a normed space `V`, and
  `TestFunction.extDerivAlongCLM_pairedWedgeLeftCLM`: its Leibniz rule for the exterior derivative
  along a linear map `V → E`.
* `TestFunction.extDerivCLM_smulLeftCLM`: the Leibniz rule `d (f ω) = df ∧ ω + f dω`.
* `ContinuousLinearMap.comp_smulLeftCLM_comp_extDerivCLM`: the boundary of a smooth multiple of
  a current, `∂(fT) = f ∂T - T ⌞ df`.
* `ContDiffMapSupportedIn.seminorm_bilinLeftCLM_mul_le`: the Leibniz bound
  `N_i(χ g) ≤ 2 ^ k N_k(χ) M` for the product of a `C^n` function `χ` supported in a compact set
  `K` with a `C^n` function `g` whose derivatives of order at most `k ≤ n` are bounded by `M` on
  `K`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7.
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6.
-/

public section

namespace TestFunction

open TopologicalSpace ContinuousAlternatingMap
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω Ω' : Opens E} {n : ℕ∞} {k : ℕ}

section SmulLeft

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]

/-- Mathlib's `TestFunction.smulLeftCLM` takes the junk value `0` on a multiplier that is not
`C^n`. -/
@[simp]
theorem smulLeftCLM_of_not_contDiff {g : E → 𝕜} (hg : ¬ ContDiff ℝ n g) :
    smulLeftCLM Ω F n g = 0 := by
  simp [smulLeftCLM, hg]

/-- Multiplying by a function does not enlarge the support of a test function. This holds for
every `f`, since Mathlib's `TestFunction.smulLeftCLM` is zero when `f` is not `C^n`. -/
theorem tsupport_smulLeftCLM_subset (f : E → 𝕜) (φ : 𝓓^{n}(Ω, F)) :
    tsupport (smulLeftCLM Ω F n f φ : E → F) ⊆ tsupport f ∩ tsupport φ :=
  Set.subset_inter (tsupport_smulLeftCLM_subset_left f φ) (tsupport_smulLeftCLM_subset_right f φ)

/-- Multiplying by a constant function is scalar multiplication. -/
@[simp]
theorem smulLeftCLM_const (c : 𝕜) :
    smulLeftCLM Ω F n (fun _ ↦ c) = c • ContinuousLinearMap.id 𝕜 𝓓^{n}(Ω, F) := by
  ext φ x
  simp [contDiff_const]

/-- Multiplication by a function is homogeneous in the multiplier. This holds for every `f`,
since Mathlib's `TestFunction.smulLeftCLM` is zero when the multiplier is not `C^n`. -/
theorem smulLeftCLM_smul (f : E → 𝕜) (c : 𝕜) :
    smulLeftCLM Ω F n (c • f) = c • smulLeftCLM Ω F n f := by
  rcases eq_or_ne c 0 with rfl | hc
  · ext φ x
    simp [Pi.zero_def]
  · by_cases hf : ContDiff ℝ n f
    · have hcf : ContDiff ℝ n (c • f) := hf.const_smul c
      ext φ x
      simp [hcf, hf, smul_smul]
    · have hcf : ¬ ContDiff ℝ n (c • f) := fun h ↦ hf <| by
        simpa [Pi.smul_def, smul_eq_mul, inv_mul_cancel_left₀ hc] using h.const_smul c⁻¹
      simp [smulLeftCLM_of_not_contDiff hf, smulLeftCLM_of_not_contDiff hcf]

/-- Multiplication by a function commutes with extending test functions from `Ω'` to `Ω`. This
holds for every `f`, since Mathlib's `TestFunction.smulLeftCLM` is zero when `f` is not `C^n`. -/
@[simp]
theorem smulLeftCLM_monoCLM {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [Algebra ℝ 𝕜']
    [NormedSpace 𝕜' F] [IsScalarTower ℝ 𝕜' F] (f : E → 𝕜) (φ : 𝓓^{n}(Ω', F)) :
    smulLeftCLM Ω F n f (monoCLM 𝕜' φ) = monoCLM 𝕜' (smulLeftCLM Ω' F n f φ) := by
  by_cases hf : ContDiff ℝ n f
  · ext x
    by_cases h : Ω' ≤ Ω <;> simp [monoCLM_apply, h, hf]
  · simp [smulLeftCLM_of_not_contDiff hf]

end Field

open scoped ContDiff in
/-- The product of a test function on `Ω` with a function smooth on `Ω` has temperate growth: it is
smooth with compact support. Such products are the multipliers that localize a differential
operator near the support of the test function. -/
theorem hasTemperateGrowth_mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (χ : 𝓓(Ω, R)) {f : E → R} (hf : ContDiffOn ℝ ∞ f Ω) :
    (fun x ↦ χ x * f x).HasTemperateGrowth :=
  χ.hasCompactSupport.mul_right.hasTemperateGrowth <|
    (ContinuousLinearMap.mul ℝ R).flip.contDiff_of_tsupport_subset_right hf χ.contDiff.contDiffOn
      Ω.isOpen χ.tsupport_subset

end SmulLeft

section Bounds

open Set
open scoped ContDiff Topology

/-- **Dividing a test function by a `C^m` function.** Let `φ` be a `C^m` test function supported
in `K`, and let `p` be `C^m` and nonvanishing on a neighbourhood `W` of `K`. Then `φ / p` is a
`C^m` test function `Ψ` supported in `K` with `p Ψ = φ`. If the derivatives of order at most
`n ≤ m` of `p⁻¹` are bounded by `Q ≥ 0` on `K` and those of `φ` by `B`, then those of `Ψ` are
bounded by `2 ^ n Q B`. -/
theorem exists_mul_eq_of_forall_ne_zero {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {m : ℕ∞}
    (φ : 𝓓^{m}(Ω, 𝕜)) {K W : Set E} (hW : W ∈ 𝓝ˢ K) (hφK : tsupport φ ⊆ K) {p : E → 𝕜}
    (hp : ContDiffOn ℝ m p W) (hpW : ∀ y ∈ W, p y ≠ 0) {n : ℕ} (hn : (n : ℕ∞) ≤ m) {Q B : ℝ}
    (hQ0 : 0 ≤ Q) (hQ : ∀ i ≤ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ i (fun z ↦ (p z)⁻¹) y‖ ≤ Q)
    (hB : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i φ y‖ ≤ B) :
    ∃ Ψ : 𝓓^{m}(Ω, 𝕜), tsupport Ψ ⊆ K ∧ (∀ y, p y * Ψ y = φ y) ∧
      ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i Ψ y‖ ≤ 2 ^ n * Q * B := by
  have hKW : K ⊆ interior W := subset_interior_iff_mem_nhdsSet.2 hW
  have hinv : ContDiffOn ℝ m (fun y ↦ (p y)⁻¹) (interior W) :=
    (hp.inv hpW).mono interior_subset
  have hcd : ContDiff ℝ m (fun y ↦ (p y)⁻¹ * φ y) :=
    (ContinuousLinearMap.mul ℝ 𝕜).contDiff_of_tsupport_subset_right hinv φ.contDiff.contDiffOn
      isOpen_interior (hφK.trans hKW)
  have hts : tsupport (fun y ↦ (p y)⁻¹ * φ y) ⊆ tsupport φ := tsupport_mul_subset_right
  refine ⟨⟨fun y ↦ (p y)⁻¹ * φ y, hcd, φ.hasCompactSupport.mono' (subset_tsupport _ |>.trans hts),
    hts.trans φ.tsupport_subset⟩, hts.trans hφK, fun y ↦ ?_, fun i hi y ↦ ?_⟩
  · by_cases hy : y ∈ W
    · exact mul_inv_cancel_left₀ (hpW y hy) (φ y)
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (interior_subset (hKW (hφK h)))]
  · refine (TauCeti.norm_iteratedFDeriv_mul_le_of_tsupport_subset isOpen_interior hKW hinv
      φ.contDiff hφK (by exact_mod_cast (Nat.cast_le.2 hi).trans hn) hQ0
      (fun l hl z hz ↦ hQ l (hl.trans hi) z hz) (fun l hl z ↦ hB l (hl.trans hi) z) y).trans ?_
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) y)
    gcongr
    exact one_le_two

/-- **Dividing a test function by a matrix of `C^m` functions.** Let `φ` be a `C^m` test function
supported in `K`, and let `A` be a matrix of functions `C^m` on a neighbourhood `W` of `K` whose
determinant does not vanish on `W`. For each `k` there are `C^m` test functions `Ψ j` supported in
`K` with `∑ j, A y i j Ψ j y = δ_ik φ y`, namely `Ψ j = (A⁻¹) j k φ`. If the derivatives of order
at most `n ≤ m` of the reciprocal of the determinant are bounded by `Q ≥ 0` on `K`, those of the
entries of the adjugate by `G ≥ 0` on `K`, and those of `φ` by `B`, then those of every `Ψ j` are
bounded by `2 ^ n Q (2 ^ n G B)`. -/
theorem exists_sum_mul_eq_ite_of_forall_det_ne_zero {𝕜 ι : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Fintype ι] [DecidableEq ι] {m : ℕ∞} (φ : 𝓓^{m}(Ω, 𝕜)) {K W : Set E}
    (hW : W ∈ 𝓝ˢ K) (hφK : tsupport φ ⊆ K) {A : E → Matrix ι ι 𝕜}
    (hA : ∀ i j, ContDiffOn ℝ m (fun z ↦ A z i j) W) (hAW : ∀ y ∈ W, (A y).det ≠ 0) {n : ℕ}
    (hn : (n : ℕ∞) ≤ m) {Q G B : ℝ} (hQ0 : 0 ≤ Q) (hG0 : 0 ≤ G)
    (hQ : ∀ l ≤ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (fun z ↦ ((A z).det)⁻¹) y‖ ≤ Q)
    (hG : ∀ j k, ∀ l ≤ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (fun z ↦ (A z).adjugate j k) y‖ ≤ G)
    (hB : ∀ l ≤ n, ∀ y, ‖iteratedFDeriv ℝ l φ y‖ ≤ B) (k : ι) :
    ∃ Ψ : ι → 𝓓^{m}(Ω, 𝕜), (∀ j, tsupport (Ψ j) ⊆ K) ∧
      (∀ i y, ∑ j, A y i j * Ψ j y = if i = k then φ y else 0) ∧
      ∀ j, ∀ l ≤ n, ∀ y, ‖iteratedFDeriv ℝ l (Ψ j) y‖ ≤ 2 ^ n * Q * (2 ^ n * G * B) := by
  have hKW : K ⊆ interior W := subset_interior_iff_mem_nhdsSet.2 hW
  have hadj (j : ι) := (ContDiffOn.matrix_adjugate hA j k).mono interior_subset
  -- The test functions `adj(A) j k φ`.
  choose φ' hφ' using fun j ↦ exists_coe_eq_of_tsupport_subset
    (f := fun z ↦ (A z).adjugate j k * φ z)
    ((ContinuousLinearMap.mul ℝ 𝕜).contDiff_of_tsupport_subset_right (hadj j)
      φ.contDiff.contDiffOn isOpen_interior (hφK.trans hKW)).contDiffOn
    (tsupport_mul_subset_right (f := fun z ↦ (A z).adjugate j k))
  have hφ'K (j : ι) : tsupport (φ' j) ⊆ K := by
    rw [hφ' j]
    exact tsupport_mul_subset_right.trans hφK
  have hφ'B (j : ι) : ∀ l ≤ n, ∀ y, ‖iteratedFDeriv ℝ l (φ' j) y‖ ≤ 2 ^ n * G * B := by
    intro l hl y
    rw [hφ' j]
    refine (TauCeti.norm_iteratedFDeriv_mul_le_of_tsupport_subset isOpen_interior hKW
      (hadj j) φ.contDiff hφK (by exact_mod_cast (Nat.cast_le.2 hl).trans hn) hG0
      (fun l' hl' z hz ↦ hG j k l' (hl'.trans hl) z hz) (fun l' hl' z ↦ hB l' (hl'.trans hl) z)
      y).trans ?_
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) y)
    gcongr
    exact one_le_two
  -- Divide them by the determinant.
  choose Ψ hΨK hΨ hΨB using fun j ↦ (φ' j).exists_mul_eq_of_forall_ne_zero hW (hφ'K j)
    (ContDiffOn.matrix_det hA) hAW hn hQ0 hQ (hφ'B j)
  refine ⟨Ψ, hΨK, fun i y ↦ ?_, hΨB⟩
  by_cases hy : y ∈ W
  · refine mul_left_cancel₀ (hAW y hy) ?_
    have h := congrFun (Matrix.mul_adjugate (A y)) i
    have h' := congrFun h k
    rw [Matrix.mul_apply] at h'
    calc (A y).det * ∑ j, A y i j * Ψ j y = ∑ j, A y i j * (A y).adjugate j k * φ y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := congrFun (hφ' j) y
          rw [← hΨ j y] at hj
          rw [mul_assoc, ← hj]
          ring
      _ = (A y).det * if i = k then φ y else 0 := by
          rw [← Finset.sum_mul, h']
          split_ifs with hik <;> simp [hik]
  · have hy' : y ∉ K := fun h ↦ hy (interior_subset (hKW h))
    have hφy : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy' (hφK h)
    have hΨy (j : ι) : Ψ j y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy' (hΨK j h)
    simp [hφy, hΨy]

/-- The derivatives of order at most `n ≤ m` of a multiple `a Ψ` of a `C^m` test function supported
in `K` are bounded by `2 ^ n G B`, if those of `a` are bounded by `G ≥ 0` on `K` and those of `Ψ`
by `B`. This holds for every `a`, since Mathlib's `TestFunction.smulLeftCLM` is zero when `a` is
not `C^m`. -/
theorem norm_iteratedFDeriv_smulLeftCLM_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] {m : ℕ∞} (a : E → 𝕜)
    (Ψ : 𝓓^{m}(Ω, F)) {K : Set E} (hΨK : tsupport Ψ ⊆ K) {n : ℕ} (hn : (n : ℕ∞) ≤ m) {G B : ℝ}
    (hG0 : 0 ≤ G) (hG : ∀ l ≤ n, ∀ y ∈ K, ‖iteratedFDeriv ℝ l a y‖ ≤ G)
    (hB : ∀ l ≤ n, ∀ y, ‖iteratedFDeriv ℝ l Ψ y‖ ≤ B) :
    ∀ l ≤ n, ∀ y, ‖iteratedFDeriv ℝ l (smulLeftCLM Ω F m a Ψ) y‖ ≤ 2 ^ n * G * B := by
  intro l hl y
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) y)
  by_cases ha : ContDiff ℝ m a
  · by_cases hy : y ∈ K
    · rw [smulLeftCLM_apply ha]
      exact TauCeti.norm_iteratedFDeriv_smul_le_of_uniform_bounds isOpen_univ (mem_univ y)
        (ha.of_le (by exact_mod_cast hn)).contDiffOn
        (Ψ.contDiff.of_le (by exact_mod_cast hn)).contDiffOn
        (fun i hi ↦ hG i hi y hy) (fun i hi ↦ hB i hi y) l hl
    · have h0 : iteratedFDeriv ℝ l (smulLeftCLM Ω F m a Ψ) y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦
          hy (hΨK (tsupport_smulLeftCLM_subset_right a Ψ (tsupport_iteratedFDeriv_subset l h)))
      rw [h0, norm_zero]
      positivity
  · simp only [smulLeftCLM_of_not_contDiff ha, FunLike.coe_zero, Pi.zero_apply,
      iteratedFDeriv_zero, norm_zero]
    positivity

end Bounds

section BilinLeftOfContDiffOn

open Set

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- A globally `C^n` function that agrees with `g` near the compact set `K ⊆ Ω`. -/
private noncomputable def extendOn [FiniteDimensional ℝ E] {g : E → F₂}
    (hg : ContDiffOn ℝ n g Ω) {K : Compacts E} (hK : (K : Set E) ⊆ Ω) : E → F₂ :=
  (hg.exists_contDiff_eventuallyEq_on_isCompact K.isCompact Ω.isOpen hK).choose

private theorem contDiff_extendOn [FiniteDimensional ℝ E] {g : E → F₂}
    (hg : ContDiffOn ℝ n g Ω) {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    ContDiff ℝ n (extendOn hg hK) :=
  (hg.exists_contDiff_eventuallyEq_on_isCompact K.isCompact Ω.isOpen hK).choose_spec.1

private theorem extendOn_eventuallyEq [FiniteDimensional ℝ E] {g : E → F₂}
    (hg : ContDiffOn ℝ n g Ω) {K : Compacts E} (hK : (K : Set E) ⊆ Ω) {x : E}
    (hx : x ∈ (K : Set E)) : extendOn hg hK =ᶠ[nhds x] g := by
  obtain ⟨-, -, -, -, h⟩ :=
    (hg.exists_contDiff_eventuallyEq_on_isCompact K.isCompact Ω.isOpen hK).choose_spec
  exact h x hx

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedSpace 𝕜 F₁] [NormedSpace 𝕜 F₂] [NormedSpace 𝕜 F₃]

/-- **The bilinear product with a function `C^n` on `Ω`**, `φ ↦ B (φ ·) (g ·)`, as a continuous
`𝕜`-linear map between spaces of `C^n` test functions on `Ω`. Nothing is required of `g` off `Ω`;
when `g` is `C^n` on all of `E` this is Mathlib's `TestFunction.bilinLeftCLM`
(`TestFunction.bilinLeftCLMOfContDiffOn_eq_bilinLeftCLM`). On a finite-dimensional space, on the
tests supported in a compact `K ⊆ Ω` it is the product with a globally `C^n` function that agrees
with `g` near `K`; on an infinite-dimensional space every test function is zero. -/
noncomputable def bilinLeftCLMOfContDiffOn (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {g : E → F₂}
    (hg : ContDiffOn ℝ n g Ω) : 𝓓^{n}(Ω, F₁) →L[𝕜] 𝓓^{n}(Ω, F₃) :=
  open scoped Classical in
  if hE : FiniteDimensional ℝ E then
    TestFunction.limitCLM 𝕜 (fun φ ↦ (exists_coe_eq_bilin_of_contDiffOn B hg φ).choose)
      (fun K hK ↦ bilinLeftCLM B (contDiff_extendOn hg hK) ∘L ofSupportedInCLM 𝕜 hK)
      (fun K hK φ ↦ by
        ext x
        rw [ContinuousLinearMap.comp_apply, bilinLeftCLM_apply,
          (exists_coe_eq_bilin_of_contDiffOn B hg _).choose_spec, coe_ofSupportedInCLM]
        by_cases hx : x ∈ (K : Set E)
        · simp only [(extendOn_eventuallyEq hg hK hx).eq_of_nhds]
        · simp [φ.zero_on_compl hx])
  else 0

@[simp]
theorem bilinLeftCLMOfContDiffOn_apply (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {g : E → F₂}
    (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F₁)) (x : E) :
    bilinLeftCLMOfContDiffOn B hg φ x = B (φ x) (g x) := by
  rw [bilinLeftCLMOfContDiffOn]
  split_ifs with hE
  · rw [limitCLM_apply, (exists_coe_eq_bilin_of_contDiffOn B hg φ).choose_spec]
  · simp [eq_zero_of_not_finiteDimensional φ hE]

/-- The bilinear product with a function `C^n` on `Ω`, as a function, is the pointwise product. -/
theorem coe_bilinLeftCLMOfContDiffOn (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {g : E → F₂}
    (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F₁)) :
    ⇑(bilinLeftCLMOfContDiffOn B hg φ) = fun x ↦ B (φ x) (g x) :=
  funext (bilinLeftCLMOfContDiffOn_apply B hg φ)

/-- The bilinear product with a function `C^n` on `Ω` does not enlarge the support of a test
function. -/
theorem tsupport_bilinLeftCLMOfContDiffOn_subset (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {g : E → F₂}
    (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F₁)) :
    tsupport (bilinLeftCLMOfContDiffOn B hg φ) ⊆ tsupport g ∩ tsupport φ := by
  refine subset_inter (closure_mono fun x hx ↦ ?_) (closure_mono fun x hx ↦ ?_) <;>
    contrapose hx <;> simp [Function.notMem_support.1 hx]

/-- For a function `C^n` on all of `E`, the bilinear product with it is
`TestFunction.bilinLeftCLM`. -/
theorem bilinLeftCLMOfContDiffOn_eq_bilinLeftCLM (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {g : E → F₂}
    (hg : ContDiff ℝ n g) :
    (bilinLeftCLMOfContDiffOn B hg.contDiffOn : 𝓓^{n}(Ω, F₁) →L[𝕜] 𝓓^{n}(Ω, F₃)) =
      bilinLeftCLM B hg := by
  ext φ x
  simp

/-- The bilinear product with a function `C^n` on `Ω` depends only on the values of this function
on `Ω`. -/
theorem bilinLeftCLMOfContDiffOn_congr (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {f g : E → F₂}
    (hf : ContDiffOn ℝ n f Ω) (hg : ContDiffOn ℝ n g Ω) (hfg : EqOn f g Ω) :
    bilinLeftCLMOfContDiffOn B hf = bilinLeftCLMOfContDiffOn B hg := by
  ext φ x
  by_cases hx : x ∈ (Ω : Set E)
  · simp [hfg hx]
  · simp [φ.zero_on_compl hx]

/-- The bilinear product with a function `C^n` on `Ω` is additive in this function. -/
theorem bilinLeftCLMOfContDiffOn_add (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {f g : E → F₂}
    (hf : ContDiffOn ℝ n f Ω) (hg : ContDiffOn ℝ n g Ω) :
    bilinLeftCLMOfContDiffOn B (hf.add hg) =
      bilinLeftCLMOfContDiffOn B hf + bilinLeftCLMOfContDiffOn B hg := by
  ext φ x
  simp

/-- The bilinear product with a function `C^n` on `Ω` is homogeneous in this function. -/
theorem bilinLeftCLMOfContDiffOn_smul (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {f : E → F₂}
    (hf : ContDiffOn ℝ n f Ω) (c : 𝕜) :
    bilinLeftCLMOfContDiffOn B (hf.const_smul c) = c • bilinLeftCLMOfContDiffOn B hf := by
  ext φ x
  simp

/-- The bilinear product with a function `C^n` on `Ω` commutes with extending test functions from
`Ω' ≤ Ω` to `Ω`. -/
@[simp]
theorem bilinLeftCLMOfContDiffOn_monoCLM {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [Algebra ℝ 𝕜']
    [NormedSpace 𝕜' F₁] [IsScalarTower ℝ 𝕜' F₁] [NormedSpace 𝕜' F₃] [IsScalarTower ℝ 𝕜' F₃]
    (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {g : E → F₂} (hg : ContDiffOn ℝ n g Ω) (h : Ω' ≤ Ω)
    (φ : 𝓓^{n}(Ω', F₁)) :
    bilinLeftCLMOfContDiffOn B hg (monoCLM 𝕜' φ : 𝓓^{n}(Ω, F₁)) =
      monoCLM 𝕜' (bilinLeftCLMOfContDiffOn B (hg.mono h) φ) := by
  ext x
  simp [monoCLM_apply, h]

end BilinLeftOfContDiffOn

section SmulLeftOfContDiffOn

open Set

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] {f g : E → 𝕜}

/-- **Multiplication by a function `C^n` on `Ω`**, `φ ↦ g φ`, as a continuous `𝕜`-linear map on the
`C^n` test functions on `Ω`: the case of scalar multiplication of
`TestFunction.bilinLeftCLMOfContDiffOn`. Nothing is required of `g` off `Ω`; when `g` is `C^n` on
all of `E` this is `TestFunction.smulLeftCLM`
(`TestFunction.smulLeftCLMOfContDiffOn_eq_smulLeftCLM`). -/
noncomputable def smulLeftCLMOfContDiffOn (hg : ContDiffOn ℝ n g Ω) :
    𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(Ω, F) :=
  letI : NontriviallyNormedField 𝕜 := ⟨NormedSpace.exists_lt_norm ℝ 𝕜 1⟩
  bilinLeftCLMOfContDiffOn (ContinuousLinearMap.lsmul 𝕜 𝕜).flip hg

@[simp]
theorem smulLeftCLMOfContDiffOn_apply (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) (x : E) :
    smulLeftCLMOfContDiffOn hg φ x = g x • φ x := by
  simp [smulLeftCLMOfContDiffOn]

/-- A multiple of a test function by a function `C^n` on `Ω`, as a function, is the pointwise
product. -/
theorem coe_smulLeftCLMOfContDiffOn (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) :
    (smulLeftCLMOfContDiffOn hg φ : E → F) = g • ⇑φ :=
  funext (smulLeftCLMOfContDiffOn_apply hg φ)

/-- Multiplying by a function `C^n` on `Ω` does not enlarge the support of a test function. -/
theorem tsupport_smulLeftCLMOfContDiffOn_subset (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) :
    tsupport (smulLeftCLMOfContDiffOn hg φ : E → F) ⊆ tsupport g ∩ tsupport φ := by
  unfold smulLeftCLMOfContDiffOn
  let : NontriviallyNormedField 𝕜 := ⟨NormedSpace.exists_lt_norm ℝ 𝕜 1⟩
  exact tsupport_bilinLeftCLMOfContDiffOn_subset _ hg φ

/-- For a function `C^n` on all of `E`, multiplication by it is `TestFunction.smulLeftCLM`. -/
theorem smulLeftCLMOfContDiffOn_eq_smulLeftCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] {g : E → 𝕜} (hg : ContDiff ℝ n g) :
    (smulLeftCLMOfContDiffOn hg.contDiffOn : 𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(Ω, F)) =
      smulLeftCLM Ω F n g := by
  ext φ x
  simp [hg]

/-- Multiplication by a function `C^n` on `Ω` depends only on the values of the multiplier on
`Ω`. -/
theorem smulLeftCLMOfContDiffOn_congr (hf : ContDiffOn ℝ n f Ω) (hg : ContDiffOn ℝ n g Ω)
    (hfg : EqOn f g Ω) :
    (smulLeftCLMOfContDiffOn hf : 𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(Ω, F)) = smulLeftCLMOfContDiffOn hg := by
  unfold smulLeftCLMOfContDiffOn
  let : NontriviallyNormedField 𝕜 := ⟨NormedSpace.exists_lt_norm ℝ 𝕜 1⟩
  exact bilinLeftCLMOfContDiffOn_congr _ hf hg hfg

/-- Multiplication by a function `C^n` on `Ω` is additive in the multiplier. -/
theorem smulLeftCLMOfContDiffOn_add (hf : ContDiffOn ℝ n f Ω) (hg : ContDiffOn ℝ n g Ω) :
    (smulLeftCLMOfContDiffOn (hf.add hg) : 𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(Ω, F)) =
      smulLeftCLMOfContDiffOn hf + smulLeftCLMOfContDiffOn hg := by
  unfold smulLeftCLMOfContDiffOn
  let : NontriviallyNormedField 𝕜 := ⟨NormedSpace.exists_lt_norm ℝ 𝕜 1⟩
  exact bilinLeftCLMOfContDiffOn_add _ hf hg

/-- Multiplication by a function `C^n` on `Ω` is homogeneous in the multiplier. -/
theorem smulLeftCLMOfContDiffOn_smul (hf : ContDiffOn ℝ n f Ω) (c : 𝕜) :
    (smulLeftCLMOfContDiffOn (hf.const_smul c) : 𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(Ω, F)) =
      c • smulLeftCLMOfContDiffOn hf := by
  unfold smulLeftCLMOfContDiffOn
  let : NontriviallyNormedField 𝕜 := ⟨NormedSpace.exists_lt_norm ℝ 𝕜 1⟩
  exact bilinLeftCLMOfContDiffOn_smul _ hf c

/-- Multiplying by two functions `C^n` on `Ω` in turn is multiplying by their product. -/
@[simp]
theorem smulLeftCLMOfContDiffOn_smulLeftCLMOfContDiffOn (hf : ContDiffOn ℝ n f Ω)
    (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) :
    smulLeftCLMOfContDiffOn hf (smulLeftCLMOfContDiffOn hg φ) =
      smulLeftCLMOfContDiffOn (hf.mul hg) φ := by
  ext x
  simp [smul_smul]

/-- Multiplication by a function `C^n` on `Ω` commutes with extending test functions from
`Ω' ≤ Ω` to `Ω`. -/
@[simp]
theorem smulLeftCLMOfContDiffOn_monoCLM {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [Algebra ℝ 𝕜']
    [NormedSpace 𝕜' F] [IsScalarTower ℝ 𝕜' F] (hg : ContDiffOn ℝ n g Ω) (h : Ω' ≤ Ω)
    (φ : 𝓓^{n}(Ω', F)) :
    smulLeftCLMOfContDiffOn hg (monoCLM 𝕜' φ : 𝓓^{n}(Ω, F)) =
      monoCLM 𝕜' (smulLeftCLMOfContDiffOn (hg.mono h) φ) := by
  unfold smulLeftCLMOfContDiffOn
  let : NontriviallyNormedField 𝕜 := ⟨NormedSpace.exists_lt_norm ℝ 𝕜 1⟩
  exact bilinLeftCLMOfContDiffOn_monoCLM _ hg h φ

end SmulLeftOfContDiffOn

section OneFormWedge

variable {α : E → E →L[ℝ] ℝ}

/-- The wedge `α ∧ ω` of a test `k`-form `ω` on `Ω` with a `C^n` one-form `α`, as a continuous
linear map into test `(k + 1)`-forms. Pointwise, `α ∧ ω` is the alternatization of
`v ↦ α v • ω`, see `TestFunction.oneFormWedgeCLM_apply`. -/
noncomputable def oneFormWedgeCLM (hα : ContDiff ℝ n α) :
    𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] 𝓓^{n}(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) :=
  bilinLeftCLM (covectorWedgeCLM ℝ E F k).flip hα

@[simp]
theorem oneFormWedgeCLM_apply (hα : ContDiff ℝ n α) (ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F)) (x : E) :
    oneFormWedgeCLM hα ω x = alternatizeUncurryFin ((α x).smulRight (ω x)) := by
  simp [oneFormWedgeCLM]

/-- Pointwise, the wedge `α ∧ ω` is bounded in operator norm by `(k + 1) ‖α x‖ ‖ω x‖`. -/
theorem norm_oneFormWedgeCLM_apply_le (hα : ContDiff ℝ n α) (ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F))
    (x : E) : ‖oneFormWedgeCLM hα ω x‖ ≤ (k + 1) * ‖α x‖ * ‖ω x‖ := by
  rw [oneFormWedgeCLM_apply, mul_assoc, ← ContinuousLinearMap.norm_smulRight_apply]
  exact norm_alternatizeUncurryFin_le _

/-- The pointwise bound `‖(α ∧ ω) x‖ₑ ≤ (k + 1) ‖α x‖ₑ ‖ω x‖ₑ` in extended norms. -/
theorem enorm_oneFormWedgeCLM_apply_le (hα : ContDiff ℝ n α)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F)) (x : E) :
    ‖oneFormWedgeCLM hα ω x‖ₑ ≤ (k + 1) * ‖α x‖ₑ * ‖ω x‖ₑ := by
  simp only [eNorm_eq_nnNorm]
  exact_mod_cast norm_oneFormWedgeCLM_apply_le hα ω x

/-- The wedge with a smooth one-form does not enlarge the support of a test form. -/
theorem tsupport_oneFormWedgeCLM_subset (hα : ContDiff ℝ n α)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    tsupport (oneFormWedgeCLM hα ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F) ⊆ tsupport α ∩ tsupport ω := by
  rw [oneFormWedgeCLM, ← bilinLeftCLMOfContDiffOn_eq_bilinLeftCLM]
  exact tsupport_bilinLeftCLMOfContDiffOn_subset _ hα.contDiffOn ω

/-- The wedge with a smooth one-form commutes with extending test forms from `Ω'` to `Ω`. -/
@[simp]
theorem oneFormWedgeCLM_monoCLM (hα : ContDiff ℝ n α) (ω : 𝓓^{n}(Ω', E [⋀^Fin k]→L[ℝ] F)) :
    oneFormWedgeCLM hα (monoCLM ℝ ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] F)) =
      monoCLM ℝ (oneFormWedgeCLM hα ω) := by
  have h₀ : alternatizeUncurryFin (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) = 0 :=
    map_zero (alternatizeUncurryFinCLM ℝ E F)
  ext x : 1
  by_cases h : Ω' ≤ Ω <;> simp [monoCLM_apply, h, h₀]

end OneFormWedge

section PairedWedge

variable {V F₁ F₂ F₃ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {l m : ℕ} {s : ℕ∞}
  {α β : E → V [⋀^Fin k]→L[ℝ] F₁}

/-- The wedge `α ∧ ω` of a function `α`, `C^n` on `Ω` with values in the alternating `k`-forms on
`V`, with a test function `ω` on `Ω` with values in the alternating `l`-forms on `V`, along a
bilinear pairing `μ` of the coefficients, as a continuous linear map in `ω`. Nothing is required of
`α` off `Ω`. The degree of the product is any `m` with a proof that `k + l = m`, so that products
whose degrees are equal only propositionally can be compared. -/
noncomputable def pairedWedgeLeftCLM (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ n α Ω) :
    𝓓^{n}(Ω, V [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] 𝓓^{n}(Ω, V [⋀^Fin m]→L[ℝ] F₃) :=
  h ▸ bilinLeftCLMOfContDiffOn (ContinuousAlternatingMap.pairedWedgeCLM μ).flip hα

/-- When the degree of the product is `k + l` itself, the wedge is the bilinear product along
`ContinuousAlternatingMap.pairedWedgeCLM`. -/
theorem pairedWedgeLeftCLM_rfl (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (hα : ContDiffOn ℝ n α Ω) :
    (pairedWedgeLeftCLM μ rfl hα : 𝓓^{n}(Ω, V [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] _) =
      bilinLeftCLMOfContDiffOn (ContinuousAlternatingMap.pairedWedgeCLM μ).flip hα :=
  (rfl)

@[simp]
theorem pairedWedgeLeftCLM_apply_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ n α Ω) (ω : 𝓓^{n}(Ω, V [⋀^Fin l]→L[ℝ] F₂)) (x : E) (v : Fin m → V) :
    pairedWedgeLeftCLM μ h hα ω x v =
      pairedWedge μ μ.continuous₂ (α x) (ω x) (v ∘ Fin.cast h) := by
  subst h
  simp [pairedWedgeLeftCLM_rfl]

/-- When the degree of the product is `k + l` itself, the wedge is pointwise
`ContinuousAlternatingMap.pairedWedge`. -/
@[simp]
theorem pairedWedgeLeftCLM_rfl_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (hα : ContDiffOn ℝ n α Ω)
    (ω : 𝓓^{n}(Ω, V [⋀^Fin l]→L[ℝ] F₂)) (x : E) :
    pairedWedgeLeftCLM μ rfl hα ω x = pairedWedge μ μ.continuous₂ (α x) (ω x) := by
  ext v
  simp

/-- When the degree of the product is `k + l` itself, the wedge, as a function, is the pointwise
wedge. -/
theorem coe_pairedWedgeLeftCLM_rfl (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (hα : ContDiffOn ℝ n α Ω)
    (ω : 𝓓^{n}(Ω, V [⋀^Fin l]→L[ℝ] F₂)) :
    ⇑(pairedWedgeLeftCLM μ rfl hα ω) = fun x ↦ pairedWedge μ μ.continuous₂ (α x) (ω x) :=
  funext (pairedWedgeLeftCLM_rfl_apply μ hα ω)

/-- The wedge with a function `C^n` on `Ω` does not enlarge the support of a test function. -/
theorem tsupport_pairedWedgeLeftCLM_subset (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ n α Ω) (ω : 𝓓^{n}(Ω, V [⋀^Fin l]→L[ℝ] F₂)) :
    tsupport (pairedWedgeLeftCLM μ h hα ω) ⊆ tsupport α ∩ tsupport ω := by
  subst h
  simpa only [pairedWedgeLeftCLM_rfl] using tsupport_bilinLeftCLMOfContDiffOn_subset _ hα ω

/-- The wedge with a test function on `Ω` depends only on the values of the other factor on `Ω`. -/
theorem pairedWedgeLeftCLM_congr (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ n α Ω) (hβ : ContDiffOn ℝ n β Ω) (hαβ : Set.EqOn α β Ω) :
    (pairedWedgeLeftCLM μ h hα : 𝓓^{n}(Ω, V [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] _) =
      pairedWedgeLeftCLM μ h hβ := by
  subst h
  simpa only [pairedWedgeLeftCLM_rfl] using bilinLeftCLMOfContDiffOn_congr _ hα hβ hαβ

/-- The wedge with a test function is additive in the other factor. -/
theorem pairedWedgeLeftCLM_add (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ n α Ω) (hβ : ContDiffOn ℝ n β Ω) :
    (pairedWedgeLeftCLM μ h (hα.add hβ) : 𝓓^{n}(Ω, V [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] _) =
      pairedWedgeLeftCLM μ h hα + pairedWedgeLeftCLM μ h hβ := by
  subst h
  simpa only [pairedWedgeLeftCLM_rfl] using bilinLeftCLMOfContDiffOn_add _ hα hβ

/-- The wedge with a test function is homogeneous in the other factor. -/
theorem pairedWedgeLeftCLM_smul (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ n α Ω) (c : ℝ) :
    (pairedWedgeLeftCLM μ h (hα.const_smul c) : 𝓓^{n}(Ω, V [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] _) =
      c • pairedWedgeLeftCLM μ h hα := by
  subst h
  simpa only [pairedWedgeLeftCLM_rfl] using bilinLeftCLMOfContDiffOn_smul _ hα c

/-- The wedge with a function `C^n` on `Ω` commutes with extending test functions from `Ω' ≤ Ω` to
`Ω`. -/
@[simp]
theorem pairedWedgeLeftCLM_monoCLM (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ n α Ω) (hΩ : Ω' ≤ Ω) (ω : 𝓓^{n}(Ω', V [⋀^Fin l]→L[ℝ] F₂)) :
    pairedWedgeLeftCLM μ h hα (monoCLM ℝ ω : 𝓓^{n}(Ω, V [⋀^Fin l]→L[ℝ] F₂)) =
      monoCLM ℝ (pairedWedgeLeftCLM μ h (hα.mono hΩ) ω) := by
  subst h
  simpa only [pairedWedgeLeftCLM_rfl] using bilinLeftCLMOfContDiffOn_monoCLM _ hα hΩ ω

/-- **The Leibniz rule for the exterior derivative along a linear map** `P : V → E`, for the wedge
of a function `α`, `C^n` on `Ω`, with a `C^n` test function `ω` on `Ω`:
`D_P (α ∧ ω) = D_P α ∧ ω + (-1) ^ k • α ∧ D_P ω` as `C^s` test functions for `s + 1 ≤ n`, where `k`
is the degree of `α`. In the first term `ω` is regarded as a `C^s` test function. -/
theorem extDerivAlongCLM_pairedWedgeLeftCLM (P : V →L[ℝ] E) (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (h : k + l = m) (hs : s + 1 ≤ n) (hα : ContDiffOn ℝ n α Ω)
    (ω : 𝓓^{n}(Ω, V [⋀^Fin l]→L[ℝ] F₂)) :
    (extDerivAlongCLM P (pairedWedgeLeftCLM μ h hα ω) : 𝓓^{s}(Ω, V [⋀^Fin (m + 1)]→L[ℝ] F₃)) =
      pairedWedgeLeftCLM μ (show k + 1 + l = m + 1 by omega)
          (hα.extDerivAlong P Ω.isOpen (mod_cast hs)) (monoCLM ℝ ω) +
        (-1 : ℝ) ^ k • pairedWedgeLeftCLM μ (show k + (l + 1) = m + 1 by omega)
          (hα.of_le (mod_cast le_self_add.trans hs)) (extDerivAlongCLM P ω) := by
  subst h
  have hn : (n : WithTop ℕ∞) ≠ 0 := mod_cast (add_pos_of_right zero_lt_one s).trans_le hs |>.ne'
  ext x v
  by_cases hx : x ∈ (Ω : Set E)
  · have hαx := (hα.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt hn
    simpa [coe_pairedWedgeLeftCLM_rfl, hs, le_self_add.trans hs] using
      P.extDerivAlong_pairedWedge μ hαx (ω.contDiff.differentiable hn x) v
  · have hω : (extDerivAlongCLM P ω : 𝓓^{s}(Ω, V [⋀^Fin (l + 1)]→L[ℝ] F₂)) x = 0 :=
      TestFunction.zero_on_compl _ hx
    rw [TestFunction.zero_on_compl _ hx]
    simp [ω.zero_on_compl hx, hω, le_self_add.trans hs, -coe_extDerivAlongCLM]

end PairedWedge

section Leibniz

variable {f : E → ℝ}

/-- **The Leibniz rule** for test forms: `d (f ω) = df ∧ ω + f dω` for a smooth function `f`. -/
theorem extDerivCLM_smulLeftCLM (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    extDerivCLM (smulLeftCLM Ω _ ⊤ f ω) =
      oneFormWedgeCLM (contDiff_infty_iff_fderiv.1 hf).2 ω +
        smulLeftCLM Ω _ ⊤ f (extDerivCLM ω) := by
  ext x : 1
  rw [extDerivCLM_apply, smulLeftCLM_apply hf, ← Pi.smul_def',
    TauCeti.extDeriv_function_smul (hf.differentiable (by simp) x)
      (ω.contDiff.differentiable (by simp) x)]
  simp [hf, add_comm]

end Leibniz

end TestFunction

namespace ContinuousLinearMap

open TestFunction
open scoped Distributions

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] {Ω : TopologicalSpace.Opens E} {k : ℕ} {f : E → ℝ}

/-- **The boundary of a smooth multiple of a current**: for a continuous linear functional `T` on
test `(k + 1)`-forms and a smooth function `f`, `∂(fT) = f ∂T - T ⌞ df`. Here `fT = T ∘ (f ·)`,
the boundary is `∂T = T ∘ d`, and `(T ⌞ df) ω = T (df ∧ ω)`. -/
theorem comp_smulLeftCLM_comp_extDerivCLM
    (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] G) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (T ∘L smulLeftCLM Ω _ ⊤ f) ∘L extDerivCLM =
      (T ∘L extDerivCLM) ∘L smulLeftCLM Ω _ ⊤ f -
        T ∘L oneFormWedgeCLM (contDiff_infty_iff_fderiv.1 hf).2 := by
  ext ω
  simp [extDerivCLM_smulLeftCLM hf ω]

end ContinuousLinearMap

namespace ContDiffMapSupportedIn

open TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Compacts E}

/-- The `C^i` seminorms, `i ≤ k ≤ n`, of `χ g` are bounded by `2 ^ k N_k(χ) M` when `M` bounds the
derivatives of `g` of order at most `k` on `K`. -/
theorem seminorm_bilinLeftCLM_mul_le {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra 𝕜 A] {n : ℕ∞}
    (χ : 𝓓^{n}_{K}(E, A)) {g : E → A} (hg : ContDiff ℝ n g) {k : ℕ} (hk : (k : ℕ∞) ≤ n) {M : ℝ}
    (hM : ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j g x‖ ≤ M) {i : ℕ} (hi : i ≤ k) :
    N[𝕜]_{K, n, i} (bilinLeftCLM (ContinuousLinearMap.mul 𝕜 A) hg χ) ≤
      2 ^ k * ContDiffMapSupportedIn.supSeminorm 𝕜 E A n K k χ * M := by
  rcases (K : Set E).eq_empty_or_nonempty with hK | ⟨x₀, hx₀⟩
  · have hχ : χ = 0 := by
      ext x
      exact χ.zero_on_compl (by simp [hK])
    simp [hχ]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le k) x₀ hx₀)
  refine (ContDiffMapSupportedIn.seminorm_le_iff 𝕜 (by positivity) i _).2 fun _ x hx ↦ ?_
  rw [bilinLeftCLM_apply]
  simp only [ContinuousLinearMap.mul_apply']
  refine (norm_iteratedFDeriv_mul_le χ.contDiff hg x (by exact_mod_cast (Nat.cast_le.2 hi).trans hk)
    ).trans ?_
  calc _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ContDiffMapSupportedIn.supSeminorm 𝕜 E A n K k χ * M := by
        gcongr with j hj
        · exact (norm_iteratedFDeriv_apply_le_seminorm 𝕜
              ((Nat.cast_le.2 ((Finset.mem_range_succ_iff.1 hj).trans hi)).trans hk)).trans
            (Seminorm.le_finset_sup_apply (Finset.mem_Iic.2
              ((Finset.mem_range_succ_iff.1 hj).trans hi)))
        · exact hM _ ((Nat.sub_le i j).trans hi) x hx
    _ = 2 ^ i * ContDiffMapSupportedIn.supSeminorm 𝕜 E A n K k χ * M := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
    _ ≤ _ := by gcongr; exact one_le_two

end ContDiffMapSupportedIn

namespace TestFunction

open Function Set TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A multiplier smooth and bounded on `W` sends a test vector field on `W` to the specified open
region, with pointwise value `χ x • φ x`, a controlled norm and the divergence product rule. -/
theorem exists_divergenceCLM_smul_eq {W U : Opens E} (φ : 𝓓(W, E))
    (hφ : ∀ x, ‖φ x‖ ≤ 1) {χ : E → ℝ} (hχ : ContDiffOn ℝ ∞ χ W)
    {c : ℝ} (hχc : ∀ x ∈ W, |χ x| ≤ c) (hU : tsupport χ ∩ W ⊆ U) :
    ∃ (ψ : 𝓓(U, E)) (η : 𝓓(U, ℝ)), (∀ x, ψ x = χ x • φ x) ∧
      (∀ x, ‖ψ x‖ ≤ max c 0) ∧
      (∀ x, η x = fderiv ℝ χ x (φ x)) ∧
      ∀ x, divergenceCLM ψ x = χ x * divergenceCLM φ x + η x := by
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (A := fun x ↦ χ x • ContinuousLinearMap.id ℝ E) (hχ.smul contDiffOn_const)
    ((inter_subset_inter_left _ (tsupport_smul_subset_left χ fun _ ↦ ContinuousLinearMap.id ℝ E)
      ).trans hU) φ
  obtain ⟨η, hη⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (hχ.fderiv_of_isOpen W.isOpen le_rfl)
    ((inter_subset_inter_left _ (tsupport_fderiv_subset ℝ)).trans hU) φ
  have hψ' : (ψ : E → E) = fun x ↦ χ x • φ x := by
    funext x
    simp [hψ]
  refine ⟨ψ, η, fun x ↦ congrFun hψ' x, fun x ↦ ?_, fun x ↦ congrFun hη x, fun x ↦ ?_⟩
  · by_cases hx : x ∈ W
    · rw [hψ', norm_smul, Real.norm_eq_abs]
      exact ((mul_le_of_le_one_right (abs_nonneg _) (hφ x)).trans (hχc x hx)).trans
        (le_max_left _ _)
    · simp [hψ', image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]
  · by_cases hx : x ∈ W
    · rw [divergenceCLM_apply, divergenceCLM_apply, hψ', hη,
        TauCeti.trace_fderiv_smul
          ((hχ.contDiffAt (W.isOpen.mem_nhds hx)).differentiableAt (by simp))
          (φ.contDiff.differentiable (by simp) x)]
    · have hφ0 : (φ : E → E) =ᶠ[nhds x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (φ.tsupport_subset h)
      have hψ0 : (ψ : E → E) =ᶠ[nhds x] 0 := by
        filter_upwards [hφ0] with y hy
        simp [hψ', hy]
      simp [divergenceCLM_apply, hη, hφ0.fderiv_eq, hψ0.fderiv_eq, hφ0.eq_of_nhds]

end TestFunction
