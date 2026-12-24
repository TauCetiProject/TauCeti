/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Analysis.Normed.Module.Dual.Interpolation

/-!
# Scalar reproducing kernels and minimal-norm interpolation

Pairing with the kernel vector `RKHS.kerFun H x 1` of a real or complex RKHS evaluates at `x`
(`RKHS.kerFun_one_inner`). A finite combination `∑ᵢ cᵢ K_{xᵢ}` of kernel vectors takes the value
`∑ᵢ cᵢ K(s, xᵢ)` at `s` (`RKHS.sum_smul_kerFun_one_apply`), and its squared norm is the Hermitian
form `∑ᵢ ∑ⱼ conj(cᵢ) cⱼ K(xᵢ, xⱼ)` of the Gram matrix (`RKHS.norm_sum_smul_kerFun_one_sq`), which
in a real RKHS reads `∑ᵢ ∑ⱼ cᵢ cⱼ K(xᵢ, xⱼ)` (`RKHS.norm_sum_smul_kerFun_one_sq_real`).

The scalar reproducing kernel `RKHS.kernel H x y 1` is conjugate symmetric
(`RKHS.kernel_one_eq_conj`), and its diagonal value at `x` is the squared norm of the kernel vector
`RKHS.kerFun H x 1` (`RKHS.kernel_self_one_eq_norm_sq`), which is the maximum of `‖h x‖²` over the
unit ball of `H` (`RKHS.isGreatest_norm_apply_sq`).

Its expansion over an orthonormal or Hilbert basis is Mathlib's `RKHS.sum_outerKernel` and
`RKHS.hasSum_outerKernel_apply`, evaluated at `1`.

A scalar function `m` is a function of the space of norm at most `M` if and only if
`|∑ aₓ conj(m x)| ≤ M ‖∑ aₓ K(·, x)‖` for every finite linear combination of the kernel vectors
(`RKHS.exists_norm_le_and_coe_eq_iff`).

For a real RKHS on a measure space whose kernel vectors `x ↦ RKHS.kerFun H x 1` are Bochner
integrable, every function of the space is integrable (`RKHS.integrable_apply`), its integral is
its inner product with the integral of the kernel vectors (`RKHS.inner_integral_kerFun`), and that
integral is the function `y ↦ ∫ K(y, x) dx` (`RKHS.integral_kerFun_apply`).

For an RKHS `H` of functions `X → V` with values in any Hilbert space `V`, among the functions of
`H` with prescribed values at finitely many points, a combination
`∑ᵢ K_{xᵢ} bᵢ` of kernel vectors at these points has the least norm, and it is the only one of that
norm (`RKHS.norm_sum_kerFun_le`, `RKHS.eq_sum_kerFun_of_norm_le`).

## The representer theorem for finitely many points

For finitely many points `xᵢ` and finite-dimensional values, the kernel vectors at the `xᵢ` span a
finite-dimensional, hence closed, subspace (`RKHS.finiteDimensional_span_kerFun`). Mathlib's
generalized representer theorem `RKHS.mem_topologicalClosure_span_kerFun` therefore places every
minimizer of `f ↦ L (f ∘ x) + Ω ‖f‖`, with `Ω` strictly increasing on `[0, ∞)`, in the span itself
(`RKHS.mem_span_kerFun_of_forall_le`). For a scalar RKHS this span is that of the kernel vectors
`K(·, xᵢ) = RKHS.kerFun H xᵢ 1` (`RKHS.mem_span_kerFun_one_of_forall_le`), and every minimizer of a
regularized empirical risk `n⁻¹ ∑ᵢ L(yᵢ, g(xᵢ)) + λ ‖g‖²` with `λ > 0` is a combination
`∑ᵢ cᵢ K(·, xᵢ)` (`RKHS.mem_span_kerFun_of_isMinOn`). This is how a kernel method reduces to a
finite-dimensional problem in the coefficients `cᵢ`.

## References

* G. Wahba, *Spline models for observational data*, CBMS-NSF Regional Conference Series in
  Applied Mathematics 59, SIAM, 1990, Theorem 1.3.1 (the representer theorem for squared loss).
* B. Schölkopf, R. Herbrich and A. J. Smola, *A generalized representer theorem*, COLT 2001,
  Lecture Notes in Computer Science 2111, pp. 416–426 (arbitrary losses and strictly increasing
  functions of the norm).
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace RKHS

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

/-- **The reproducing property** of a scalar reproducing kernel: pairing with the kernel vector at
`x` evaluates at `x`. -/
theorem kerFun_one_inner (x : X) (h : H) : ⟪kerFun H x 1, h⟫_𝕜 = h x := by
  rw [kerFun_inner, RCLike.inner_apply, map_one, mul_one]

/-- The value at `s` of a finite combination of kernel vectors:
`(∑ᵢ cᵢ K_{xᵢ})(s) = ∑ᵢ cᵢ K(s, xᵢ)`. -/
@[simp]
theorem sum_smul_kerFun_one_apply {ι : Type*} [Fintype ι] (x : ι → X) (c : ι → 𝕜) (s : X) :
    (∑ i, c i • kerFun H (x i) 1) s = ∑ i, c i * kernel H s (x i) 1 := by
  rw [← eval_apply, map_sum]
  simp only [map_smul, eval_apply, kerFun_apply, smul_eq_mul]

/-- The inner product of two kernel vectors is the corresponding scalar kernel value. -/
theorem inner_kerFun_one_kerFun_one (x y : X) :
    ⟪kerFun H x 1, kerFun H y 1⟫_𝕜 = kernel H x y 1 := by
  simp only [kerFun_inner, kerFun_apply, RCLike.inner_apply, map_one, mul_one]

/-- The squared norm of a finite combination of kernel vectors is the Hermitian form of the Gram
matrix: `‖∑ᵢ cᵢ K_{xᵢ}‖² = ∑ᵢ ∑ⱼ conj(cᵢ) cⱼ K(xᵢ, xⱼ)`. -/
theorem norm_sum_smul_kerFun_one_sq {ι : Type*} [Fintype ι] (x : ι → X) (c : ι → 𝕜) :
    (‖∑ i, c i • kerFun H (x i) 1‖ : 𝕜) ^ 2 =
      ∑ i, ∑ j, conj (c i) * c j * kernel H (x i) (x j) 1 := by
  rw [← inner_self_eq_norm_sq_to_K, TauCeti.inner_sum_smul_sum_smul]
  simp only [inner_kerFun_one_kerFun_one, RCLike.star_def]

/-- **Conjugate symmetry of a scalar reproducing kernel**: `K(x, y) = conj K(y, x)`. -/
theorem kernel_one_eq_conj (x y : X) : kernel H x y 1 = conj (kernel H y x 1) := by
  simpa only [kerFun_inner, kerFun_apply, RCLike.inner_apply, map_one, one_mul, mul_one] using
    (inner_conj_symm (𝕜 := 𝕜) (kerFun H x 1) (kerFun H y 1)).symm

/-- The diagonal value of a scalar reproducing kernel at `x` is the squared norm of the kernel
vector at `x`. -/
theorem kernel_self_one_eq_norm_sq (x : X) : kernel H x x 1 = (‖kerFun H x 1‖ : 𝕜) ^ 2 := by
  simpa only [kerFun_inner, kerFun_apply, RCLike.inner_apply, map_one, one_mul, mul_one] using
    inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (kerFun H x 1)

/-- **The extremal property of a scalar reproducing kernel**: the diagonal value `K(x, x)` is the
maximum of `‖h x‖²` over the unit ball of the space. -/
theorem isGreatest_norm_apply_sq (x : X) :
    IsGreatest {r | ∃ h : H, ‖h‖ ≤ 1 ∧ ‖h x‖ ^ 2 = r} (RCLike.re (kernel H x x 1)) := by
  simp_rw [← kerFun_one_inner (𝕜 := 𝕜) x]
  set k := kerFun H x 1
  have hkx : RCLike.re (kernel H x x 1) = ‖k‖ ^ 2 := by
    rw [kernel_self_one_eq_norm_sq, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hkx]
  constructor
  · refine ⟨((‖k‖⁻¹ : ℝ) : 𝕜) • k, ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      exact inv_mul_le_one
    · rcases eq_or_ne ‖k‖ 0 with h0 | h0
      · simp [norm_eq_zero.1 h0]
      · have h1 : ‖⟪k, ((‖k‖⁻¹ : ℝ) : 𝕜) • k⟫_𝕜‖ = ‖k‖⁻¹ * ‖k‖ ^ 2 := by
          simp [inner_smul_right, inner_self_eq_norm_sq_to_K]
        rw [h1]
        field_simp
  · rintro _ ⟨h, hh, rfl⟩
    gcongr
    exact (norm_inner_le_norm k h).trans (mul_le_of_le_one_right (norm_nonneg k) hh)

/-- **Membership in a reproducing kernel Hilbert space.** For `0 ≤ M`, a scalar function `m` is a
function of the space `H` of norm at most `M` if and only if
`‖∑ x, a x * conj (m x)‖ ≤ M * ‖∑ x, a x • kerFun H x 1‖` for all finitely supported scalars
`a`. -/
theorem exists_norm_le_and_coe_eq_iff (m : X → 𝕜) {M : ℝ} (hM : 0 ≤ M) :
    (∃ h : H, ‖h‖ ≤ M ∧ ⇑h = m) ↔
      ∀ a : X →₀ 𝕜, ‖Finsupp.linearCombination 𝕜 (fun x ↦ conj (m x)) a‖ ≤
        M * ‖Finsupp.linearCombination 𝕜 (fun x ↦ kerFun H x 1) a‖ := by
  rw [← TauCeti.exists_strongDual_norm_le_and_forall_apply_eq_iff _ _ hM,
    (InnerProductSpace.toDual 𝕜 H).surjective.exists]
  simp [funext_iff, InnerProductSpace.toDual_apply_apply, RCLike.inner_apply,
    (starRingEnd 𝕜).injective.eq_iff]

end RKHS

namespace RKHS

section MinimalNorm

variable {𝕜 H X V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X V] [Fintype ι] {x : ι → X} {b : ι → V} {h : H}

/-- **Pythagoras for interpolation.** If `h` takes the same values as the combination of kernel
vectors `g = ∑ᵢ K_{xᵢ} bᵢ` at the points `xᵢ`, then `‖h‖² = ‖g‖² + ‖h - g‖²`: the difference
`h - g` vanishes at the `xᵢ`, hence is orthogonal to the kernel vectors there. -/
theorem norm_sq_eq_norm_sum_kerFun_sq_add
    (hb : ∀ i, h (x i) = (∑ j, kerFun H (x j) (b j)) (x i)) :
    ‖h‖ ^ 2 = ‖∑ j, kerFun H (x j) (b j)‖ ^ 2 + ‖h - ∑ j, kerFun H (x j) (b j)‖ ^ 2 := by
  have horth : ⟪∑ j, kerFun H (x j) (b j), h - ∑ j, kerFun H (x j) (b j)⟫_𝕜 = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [kerFun_inner, coe_sub, Pi.sub_apply, hb i, sub_self, inner_zero_right]
  simpa only [add_sub_cancel, sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (𝕜 := 𝕜) _ _ horth

/-- **Minimal-norm interpolation.** Among the functions of a reproducing kernel Hilbert space with
given values at the points `xᵢ`, a combination `∑ᵢ K_{xᵢ} bᵢ` of the kernel vectors at these points
has the least norm. -/
theorem norm_sum_kerFun_le (hb : ∀ i, h (x i) = (∑ j, kerFun H (x j) (b j)) (x i)) :
    ‖∑ j, kerFun H (x j) (b j)‖ ≤ ‖h‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_eq_norm_sum_kerFun_sq_add hb]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Uniqueness of the minimal-norm interpolant**: a function with the same values as
`∑ᵢ K_{xᵢ} bᵢ` at the points `xᵢ`, and of at most the same norm, is equal to it. -/
theorem eq_sum_kerFun_of_norm_le (hb : ∀ i, h (x i) = (∑ j, kerFun H (x j) (b j)) (x i))
    (hle : ‖h‖ ≤ ‖∑ j, kerFun H (x j) (b j)‖) : h = ∑ j, kerFun H (x j) (b j) := by
  have hsq := norm_sq_eq_norm_sum_kerFun_sq_add hb
  have h' : ‖h‖ ^ 2 ≤ ‖∑ j, kerFun H (x j) (b j)‖ ^ 2 := by gcongr
  have h0 : ‖h - ∑ j, kerFun H (x j) (b j)‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖h - ∑ j, kerFun H (x j) (b j)‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))

end MinimalNorm

section Representer

open Submodule

variable {𝕜 H X V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X V]

variable (H) in
/-- For finitely many points `xᵢ` and finite-dimensional values `V`, the kernel vectors
`K_{xᵢ} v` at these points span a finite-dimensional subspace of the RKHS. -/
theorem finiteDimensional_span_kerFun [Finite ι] [FiniteDimensional 𝕜 V] (x : ι → X) :
    FiniteDimensional 𝕜 (span 𝕜 (Set.range fun iv : ι × V ↦ kerFun H (x iv.1) iv.2)) := by
  refine Submodule.finiteDimensional_of_le
    (S₂ := ⨆ i, LinearMap.range (kerFun H (x i) : V →ₗ[𝕜] H)) (span_le.2 ?_)
  rintro _ ⟨⟨i, v⟩, rfl⟩
  exact mem_iSup_of_mem i ⟨v, rfl⟩

/-- **Representer theorem** for finitely many points and finite-dimensional values. For data
points `xᵢ`, an objective `L` that sees `f` only through its values `(f (xᵢ))ᵢ`, and a regularizer
`Ω` that is strictly increasing on `[0, ∞)`, every minimizer of `f ↦ L (f ∘ x) + Ω ‖f‖` over the
RKHS `H` lies in the span of the kernel vectors `K_{xᵢ} v`. This sharpens Mathlib's
`RKHS.mem_topologicalClosure_span_kerFun`, whose closed span is the span itself here. -/
theorem mem_span_kerFun_of_forall_le [Finite ι] [FiniteDimensional 𝕜 V] (x : ι → X)
    (L : (ι → V) → ℝ) (Ω : ℝ → ℝ) (hΩ : StrictMonoOn Ω (Set.Ici 0)) {f : H}
    (hf : ∀ p : H, L (fun i ↦ f (x i)) + Ω ‖f‖ ≤ L (fun i ↦ p (x i)) + Ω ‖p‖) :
    f ∈ span 𝕜 (Set.range fun iv : ι × V ↦ kerFun H (x iv.1) iv.2) := by
  have := finiteDimensional_span_kerFun H (V := V) x
  simpa only [topologicalClosure_eq_self] using mem_topologicalClosure_span_kerFun x L Ω hΩ f hf

omit [CompleteSpace V] [RKHS 𝕜 H X V] in
/-- For scalar values, the kernel vectors `K_{xᵢ} v` and the kernel vectors `K_{xᵢ} 1` at the
points `xᵢ` span the same subspace. -/
theorem span_range_kerFun_eq_span_range_kerFun_one [RKHS 𝕜 H X 𝕜] (x : ι → X) :
    span 𝕜 (Set.range fun iv : ι × 𝕜 ↦ kerFun H (x iv.1) iv.2) =
      span 𝕜 (Set.range fun i ↦ kerFun H (x i) 1) := by
  refine le_antisymm (span_le.2 ?_) (span_mono ?_)
  · rintro _ ⟨⟨i, v⟩, rfl⟩
    have hv : kerFun H (x i) v = v • kerFun H (x i) 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    simp only [SetLike.mem_coe, hv]
    exact smul_mem _ v (subset_span (Set.mem_range_self i))
  · rintro _ ⟨i, rfl⟩
    exact ⟨(i, 1), rfl⟩

omit [CompleteSpace V] [RKHS 𝕜 H X V] in
/-- **Representer theorem** for a scalar RKHS and finitely many points. For data points `xᵢ`, an
objective `L` that sees `f` only through its values `(f (xᵢ))ᵢ`, and a regularizer `Ω` that is
strictly increasing on `[0, ∞)`, every minimizer of `f ↦ L (f ∘ x) + Ω ‖f‖` over the RKHS `H` is a
linear combination `∑ᵢ cᵢ K(·, xᵢ)` of the kernel vectors at the data points. -/
theorem mem_span_kerFun_one_of_forall_le [RKHS 𝕜 H X 𝕜] [Finite ι] (x : ι → X)
    (L : (ι → 𝕜) → ℝ) (Ω : ℝ → ℝ) (hΩ : StrictMonoOn Ω (Set.Ici 0)) {f : H}
    (hf : ∀ p : H, L (fun i ↦ f (x i)) + Ω ‖f‖ ≤ L (fun i ↦ p (x i)) + Ω ‖p‖) :
    f ∈ span 𝕜 (Set.range fun i ↦ kerFun H (x i) 1) :=
  span_range_kerFun_eq_span_range_kerFun_one (H := H) x ▸
    mem_span_kerFun_of_forall_le x L Ω hΩ hf

omit [CompleteSpace V] [RKHS 𝕜 H X V] in
/-- **Representer theorem for regularized empirical risk.** For points `xᵢ` and responses `yᵢ`
indexed by a finite type of cardinality `n`, any loss `L` and `λ > 0`, every minimizer of
`g ↦ n⁻¹ ∑ᵢ L(yᵢ, g(xᵢ)) + λ ‖g‖²` over a scalar RKHS `H` lies in the span of the kernel vectors
`K(·, xᵢ)`. -/
theorem mem_span_kerFun_of_isMinOn [RKHS 𝕜 H X 𝕜] [Fintype ι] {Y : Type*} (x : ι → X) (y : ι → Y)
    (L : Y → 𝕜 → ℝ) {lam : ℝ} (hlam : 0 < lam) {f : H}
    (hf : IsMinOn (fun g : H ↦ (Fintype.card ι : ℝ)⁻¹ * (∑ i, L (y i) (g (x i))) +
      lam * ‖g‖ ^ 2) Set.univ f) :
    f ∈ span 𝕜 (Set.range fun i ↦ kerFun H (x i) 1) := by
  refine mem_span_kerFun_one_of_forall_le x (fun v ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, L (y i) (v i))
    (fun t ↦ lam * t ^ 2) (fun s hs t _ hst ↦ ?_) fun p ↦ hf (Set.mem_univ p)
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hst hs two_ne_zero) hlam

end Representer

section Integral

open MeasureTheory

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] {μ : Measure X}

/-- If the kernel vectors of a real RKHS are Bochner integrable, so is every function of the
space. -/
theorem integrable_apply (hint : Integrable (fun x ↦ kerFun H x 1) μ) (f : H) :
    Integrable (fun x ↦ f x) μ :=
  (hint.const_inner f).congr (.of_forall fun x ↦ by simp)

/-- **The integral as an inner product.** If the kernel vectors of a real RKHS are Bochner
integrable, the integral of every function `f` of the space is its inner product with the integral
of the kernel vectors. -/
theorem inner_integral_kerFun (hint : Integrable (fun x ↦ kerFun H x 1) μ) (f : H) :
    ⟪∫ x, kerFun H x 1 ∂μ, f⟫_ℝ = ∫ x, f x ∂μ := by
  rw [real_inner_comm, ← integral_inner hint f]
  simp

/-- If the kernel vectors of a real RKHS are Bochner integrable, their integral is the function
`y ↦ ∫ K(y, x) dx` of the space. -/
theorem integral_kerFun_apply (hint : Integrable (fun x ↦ kerFun H x 1) μ) (y : X) :
    (∫ x, kerFun H x 1 ∂μ) y = ∫ x, kernel H y x 1 ∂μ := by
  rw [← eval_apply, ← (eval H y).integral_comp_comm hint]
  simp only [eval_apply, kerFun_apply]

end Integral

section Real

variable {H X ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [Fintype ι]

/-- The squared norm of a finite combination of kernel vectors of a real RKHS is the quadratic
form of the Gram matrix: `‖∑ᵢ cᵢ K_{xᵢ}‖² = ∑ᵢ ∑ⱼ cᵢ cⱼ K(xᵢ, xⱼ)`. This is the real case of
`RKHS.norm_sum_smul_kerFun_one_sq`. -/
theorem norm_sum_smul_kerFun_one_sq_real (x : ι → X) (c : ι → ℝ) :
    ‖∑ i, c i • kerFun H (x i) 1‖ ^ 2 = ∑ i, ∑ j, c i * c j * kernel H (x i) (x j) 1 := by
  simpa only [RCLike.ofReal_real_eq_id, id, conj_trivial] using
    norm_sum_smul_kerFun_one_sq (𝕜 := ℝ) (H := H) x c

end Real

end RKHS
