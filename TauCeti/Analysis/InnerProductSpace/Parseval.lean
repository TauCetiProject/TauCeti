/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Parseval identities for functionals and coisometric contractions

Mathlib (`Mathlib.Analysis.InnerProductSpace.l2Space`) provides the norm-square Parseval identities
for a Hilbert basis (`HilbertBasis.hasSum_norm_inner_sq`, `HilbertBasis.tsum_norm_inner_sq`,
`HilbertBasis.summable_norm_inner_sq`, and `HilbertBasis.tsum_eNorm_inner_sq`). This file supplies
the functional Parseval identity, Bessel's inequality for functionals, finite
coisometric contractions, and a Cauchy–Schwarz bound for Hilbert basis coordinates:

* For a continuous linear functional `A` on a finite orthonormal basis, the squared values
  `‖A (b i)‖ ^ 2` sum to `‖A‖ ^ 2` (`OrthonormalBasis.sum_sq_norm_apply_eq_norm_sq`).
* On finite orthonormal bases, if `f : E → F` has an inner-product-preserving adjoint `g : F → E`
  (`⟪f x, y⟫ = ⟪x, g y⟫` and `⟪g x, g y⟫ = ⟪x, y⟫`), then pulling linear or bilinear maps into an
  inner product space back along `f` preserves their inner-product contractions over orthonormal
  bases.
* For a continuous linear functional `φ` on an orthonormal family in a (possibly incomplete,
  seminormed) inner product space, the finite sums of `‖φ (v i)‖ ^ 2` are at most `‖φ‖ ^ 2`
  (`Orthonormal.sum_norm_apply_sq_le`), so `‖φ (v i)‖ ^ 2` is summable
  (`Orthonormal.summable_norm_apply_sq`).
* In a complete space, an orthonormal expansion with bounded partial sums converges
  (`Orthonormal.summable_smul_of_norm_sum_le`).
* For a Hilbert basis `b`, the products `⟪x, b i⟫ ⟪b i, y⟫` are absolutely summable with sum of
  norms at most `‖x‖ ‖y‖` (`HilbertBasis.tsum_norm_inner_mul_inner_le`).
* The coefficients of a convergent expansion `∑ⱼ cⱼ vⱼ = x` along an orthonormal family are the
  inner products `⟪vᵢ, x⟫` (`Orthonormal.inner_eq_of_hasSum`), and the inner product of two such
  expansions `x = ∑ᵢ cᵢ vᵢ` and `y = ∑ᵢ dᵢ vᵢ` is `∑ᵢ conj cᵢ dᵢ`
  (`Orthonormal.hasSum_conj_mul_of_hasSum`).

## Main declarations

* `OrthonormalBasis.sum_sq_norm_apply_eq_norm_sq` — the squared values of a continuous linear
  functional on a finite orthonormal basis sum to the square of its operator norm.
* `OrthonormalBasis.sum_inner_comp_eq_of_inner_eq` — coisometric Parseval contraction of two
  linear maps along a map whose adjoint preserves inner products.
* `OrthonormalBasis.sum_sum_inner_comp_eq_of_inner_eq` — double coisometric Parseval contraction
  of two bilinear maps along a map whose adjoint preserves inner products.
* `HilbertBasis.summable_norm_inner_mul_inner` and `HilbertBasis.tsum_norm_inner_mul_inner_le` —
  the products `⟪x, bᵢ⟫ ⟪bᵢ, y⟫` are absolutely summable, with sum of norms at most `‖x‖ ‖y‖`.
* `Orthonormal.sum_norm_apply_sq_le` — Bessel's inequality for a functional: the squared values of
  a continuous linear functional on finitely many members of an orthonormal family sum to at most
  the square of its norm.
* `Orthonormal.summable_norm_apply_sq` — the squared values of a continuous linear functional on an
  orthonormal family are summable.
* `Orthonormal.summable_smul_of_norm_sum_le` — an orthonormal expansion with bounded partial sums
  converges in a complete space.
* `Orthonormal.inner_eq_of_hasSum` — the coefficients of a convergent orthonormal expansion.
* `Orthonormal.hasSum_conj_mul_of_hasSum` — Parseval's identity for two orthonormal expansions.
* `TauCeti.sum_norm_sq_le_of_forall_sum_norm_inner_sq_le` — if the square function
  `z ↦ ∑ⱼ ‖⟪z, uⱼ⟫‖²` of a finite family is dominated by that of another, so is its square sum
  `∑ⱼ ‖uⱼ‖²`.
-/

public section

namespace TauCeti

variable {ι : Type*} {𝕜 : Type*} {E : Type*} [RCLike 𝕜]

section Normed

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The products `⟪x, bᵢ⟫ ⟪bᵢ, y⟫` of the coordinates of two vectors in a Hilbert basis are
absolutely summable; `HilbertBasis.hasSum_inner_mul_inner` computes their sum. -/
theorem _root_.HilbertBasis.summable_norm_inner_mul_inner (b : _root_.HilbertBasis ι 𝕜 E)
    (x y : E) : Summable fun i ↦ ‖inner 𝕜 x (b i) * inner 𝕜 (b i) y‖ := by
  simpa only [b.repr_apply_apply, norm_mul, norm_inner_symm x] using
    lp.summable_mul (p := 2) (q := 2) (by simpa using Real.HolderConjugate.two_two)
      (b.repr x) (b.repr y)

/-- **Cauchy–Schwarz for Hilbert basis coordinates.** `∑ᵢ ‖⟪x, bᵢ⟫ ⟪bᵢ, y⟫‖ ≤ ‖x‖ ‖y‖`. -/
theorem _root_.HilbertBasis.tsum_norm_inner_mul_inner_le (b : _root_.HilbertBasis ι 𝕜 E)
    (x y : E) : ∑' i, ‖inner 𝕜 x (b i) * inner 𝕜 (b i) y‖ ≤ ‖x‖ * ‖y‖ := by
  simpa only [b.repr_apply_apply, b.repr.norm_map, norm_mul, norm_inner_symm x] using
    lp.tsum_mul_le_mul_norm' (p := 2) (q := 2) (by simpa using Real.HolderConjugate.two_two)
      (b.repr x) (b.repr y)

/-- **Parseval's identity for a functional.** The squared values of a continuous linear functional
on a finite orthonormal basis sum to the square of its operator norm: by the Riesz representation,
they are the squared coordinates of the representing vector. -/
theorem _root_.OrthonormalBasis.sum_sq_norm_apply_eq_norm_sq [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (A : E →L[𝕜] 𝕜) :
    ∑ i, ‖A (b i)‖ ^ 2 = ‖A‖ ^ 2 := by
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [← (InnerProductSpace.toDual 𝕜 E).symm.norm_map A, ← b.sum_sq_norm_inner_left]
  simp_rw [InnerProductSpace.toDual_symm_apply]

/-- **Coisometric Parseval contraction for linear maps.** If `f : E → F` has an
inner-product-preserving adjoint `g : F → E` (`⟪f x, y⟫ = ⟪x, g y⟫` and `⟪g x, g y⟫ = ⟪x, y⟫`),
then pulling two linear maps `φ, ψ : F →ₗ[𝕜] G` back along `f` preserves their inner-product
contraction over orthonormal bases:
`∑ p, ⟪φ (f (bE p)), ψ (f (bE p))⟫ = ∑ a, ⟪φ (bF a), ψ (bF a)⟫`. -/
theorem _root_.OrthonormalBasis.sum_inner_comp_eq_of_inner_eq [Fintype ι] {κ F G : Type*}
    [Fintype κ] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [SeminormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    (bE : OrthonormalBasis ι 𝕜 E) (bF : OrthonormalBasis κ 𝕜 F)
    {f : E → F} {g : F → E} (hfg : ∀ x y, inner 𝕜 (f x) y = inner 𝕜 x (g y))
    (hg : ∀ x y, inner 𝕜 (g x) (g y) = inner 𝕜 x y)
    (φ ψ : F →ₗ[𝕜] G) :
    ∑ p, inner 𝕜 (φ (f (bE p))) (ψ (f (bE p))) = ∑ a, inner 𝕜 (φ (bF a)) (ψ (bF a)) := by
  classical
  have hexp (h : F →ₗ[𝕜] G) (p : ι) :
      h (f (bE p)) = ∑ a, inner 𝕜 (g (bF a)) (bE p) • h (bF a) := by
    conv_lhs => rw [← bF.sum_repr' (f (bE p)), map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, ← inner_conj_symm (bF a) (f (bE p)), hfg, inner_conj_symm]
  simp_rw [hexp φ, hexp ψ, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_conj_symm (bE _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  have hsum : ∀ c,
      (∑ p, inner 𝕜 (bE p) (g (bF a)) *
          (inner 𝕜 (g (bF c)) (bE p) * inner 𝕜 (φ (bF a)) (ψ (bF c)))) =
        inner 𝕜 (bF c) (bF a) * inner 𝕜 (φ (bF a)) (ψ (bF c)) := by
    intro c
    have hp : (∑ p, inner 𝕜 (g (bF c)) (bE p) * inner 𝕜 (bE p) (g (bF a))) =
        inner 𝕜 (bF c) (bF a) := by
      rw [bE.sum_inner_mul_inner, hg]
    calc (∑ p, inner 𝕜 (bE p) (g (bF a)) *
            (inner 𝕜 (g (bF c)) (bE p) * inner 𝕜 (φ (bF a)) (ψ (bF c))))
        = (∑ p, inner 𝕜 (g (bF c)) (bE p) * inner 𝕜 (bE p) (g (bF a))) *
            inner 𝕜 (φ (bF a)) (ψ (bF c)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
      _ = inner 𝕜 (bF c) (bF a) * inner 𝕜 (φ (bF a)) (ψ (bF c)) := by rw [hp]
  simp_rw [hsum, orthonormal_iff_ite.mp bF.orthonormal]
  simp

/-- **Double coisometric Parseval contraction for bilinear maps.** If `f : E → F` has an
inner-product-preserving adjoint `g : F → E` (`⟪f x, y⟫ = ⟪x, g y⟫` and `⟪g x, g y⟫ = ⟪x, y⟫`),
then pulling two bilinear maps `M, N : F →ₗ[𝕜] F →ₗ[𝕜] G` back along `f` preserves their double
inner-product contraction over orthonormal bases:
`∑ p, ∑ q, ⟪M (f (bE p)) (f (bE q)), N (f (bE p)) (f (bE q))⟫ =
  ∑ a, ∑ c, ⟪M (bF a) (bF c), N (bF a) (bF c)⟫`. -/
theorem _root_.OrthonormalBasis.sum_sum_inner_comp_eq_of_inner_eq [Fintype ι] {κ F G : Type*}
    [Fintype κ] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [SeminormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    (bE : OrthonormalBasis ι 𝕜 E) (bF : OrthonormalBasis κ 𝕜 F)
    {f : E → F} {g : F → E} (hfg : ∀ x y, inner 𝕜 (f x) y = inner 𝕜 x (g y))
    (hg : ∀ x y, inner 𝕜 (g x) (g y) = inner 𝕜 x y)
    (M N : F →ₗ[𝕜] F →ₗ[𝕜] G) :
    (∑ p, ∑ q, inner 𝕜 (M (f (bE p)) (f (bE q))) (N (f (bE p)) (f (bE q)))) =
      ∑ a, ∑ c, inner 𝕜 (M (bF a) (bF c)) (N (bF a) (bF c)) := by
  have hinner (p : ι) :
      (∑ q, inner 𝕜 (M (f (bE p)) (f (bE q))) (N (f (bE p)) (f (bE q)))) =
        ∑ c, inner 𝕜 (M (f (bE p)) (bF c)) (N (f (bE p)) (bF c)) :=
    bE.sum_inner_comp_eq_of_inner_eq bF hfg hg (M (f (bE p))) (N (f (bE p)))
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have houter (c : κ) :
      (∑ p, inner 𝕜 (M (f (bE p)) (bF c)) (N (f (bE p)) (bF c))) =
        ∑ a, inner 𝕜 (M (bF a) (bF c)) (N (bF a) (bF c)) :=
    bE.sum_inner_comp_eq_of_inner_eq bF hfg hg (M.flip (bF c)) (N.flip (bF c))
  simp_rw [houter]
  exact Finset.sum_comm

/-- If the scalar square function `∑ⱼ ‖⟪z, uⱼ⟫‖²` of a finite family `u` in an inner product space
is dominated by that of `w` at every vector `z`, then `∑ⱼ ‖uⱼ‖² ≤ ∑ᵢ ‖wᵢ‖²`. -/
theorem sum_norm_sq_le_of_forall_sum_norm_inner_sq_le {κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → E) (u : κ → E)
    (h : ∀ z : E, ∑ j, ‖inner 𝕜 z (u j)‖ ^ 2 ≤ ∑ i, ‖inner 𝕜 z (w i)‖ ^ 2) :
    ∑ j, ‖u j‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := by
  set K := Submodule.span 𝕜 (Set.range u)
  have : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range u)
  set b := stdOrthonormalBasis 𝕜 K
  have hb : Orthonormal 𝕜 fun k ↦ (b k : E) := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hu (j : κ) : ‖u j‖ ^ 2 = ∑ k, ‖inner 𝕜 (b k : E) (u j)‖ ^ 2 := by
    have hmem : u j ∈ K := Submodule.subset_span ⟨j, rfl⟩
    have := b.sum_sq_norm_inner_right ⟨u j, hmem⟩
    rw [← Submodule.norm_coe] at this
    simpa only [Submodule.coe_inner] using this.symm
  calc ∑ j, ‖u j‖ ^ 2 = ∑ k, ∑ j, ‖inner 𝕜 (b k : E) (u j)‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ hu j
    _ ≤ ∑ k, ∑ i, ‖inner 𝕜 (b k : E) (w i)‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ h _
    _ = ∑ i, ∑ k, ‖inner 𝕜 (b k : E) (w i)‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i, ‖w i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Orthonormal.sum_inner_products_le (w i) hb

/-- **Bounded orthonormal sums converge.** In a complete space, a linear combination
`∑ᵢ cᵢ vᵢ` along an orthonormal family `v` is summable as soon as its finite partial sums are
bounded. -/
theorem _root_.Orthonormal.summable_smul_of_norm_sum_le [CompleteSpace E] {v : ι → E}
    (hv : Orthonormal 𝕜 v) {c : ι → 𝕜} {R : ℝ} (h : ∀ s : Finset ι, ‖∑ i ∈ s, c i • v i‖ ≤ R) :
    Summable fun i ↦ c i • v i := by
  have hsum := (hv.orthogonalFamily.summable_iff_norm_sq_summable c).2 <|
    summable_of_sum_le (c := R ^ 2) (fun _ ↦ by positivity) fun s ↦ by
      rw [← hv.orthogonalFamily.norm_sum c s]
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using h s) 2
  simpa using hsum

end Normed

section Seminormed

variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Bessel's inequality for a functional.** The squared values of a continuous linear functional
`φ` on finitely many members of an orthonormal family sum to at most `‖φ‖ ^ 2`. The space need not
be complete, and its seminorm need not be a norm. -/
theorem _root_.Orthonormal.sum_norm_apply_sq_le {v : ι → E} (hv : Orthonormal 𝕜 v)
    (φ : StrongDual 𝕜 E) (s : Finset ι) : ∑ i ∈ s, ‖φ (v i)‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  -- Test `φ` on `w = ∑ i ∈ s, conj (φ (v i)) • v i`: both `φ w` and `‖w‖ ^ 2` are the sum `S`.
  set S : ℝ := ∑ i ∈ s, ‖φ (v i)‖ ^ 2
  set w : E := ∑ i ∈ s, starRingEnd 𝕜 (φ (v i)) • v i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ by positivity
  have hw : ‖w‖ ^ 2 = S := by
    simpa [w, S] using hv.orthogonalFamily.norm_sum (fun i ↦ starRingEnd 𝕜 (φ (v i))) s
  have hφw : φ w = (S : 𝕜) := by simp [w, S, map_sum, RCLike.conj_mul]
  have hle : S ≤ ‖φ‖ * ‖w‖ := by
    simpa [hφw, abs_of_nonneg hS] using φ.le_opNorm w
  nlinarith [sq_nonneg (‖φ‖ - ‖w‖)]

/-- The values of a continuous linear functional `φ` on an orthonormal family are square summable.
The space need not be complete, and its seminorm need not be a norm. -/
theorem _root_.Orthonormal.summable_norm_apply_sq {v : ι → E} (hv : Orthonormal 𝕜 v)
    (φ : StrongDual 𝕜 E) : Summable fun i ↦ ‖φ (v i)‖ ^ 2 :=
  summable_of_sum_le (fun _ ↦ by positivity) (hv.sum_norm_apply_sq_le φ)

/-- **Coefficients of a convergent orthonormal expansion.** If `∑ⱼ cⱼ vⱼ` converges to `x` along an
orthonormal family `v`, then `⟪vᵢ, x⟫ = cᵢ`. -/
theorem _root_.Orthonormal.inner_eq_of_hasSum {v : ι → E} (hv : Orthonormal 𝕜 v) {c : ι → 𝕜}
    {x : E} (h : HasSum (fun j ↦ c j • v j) x) (i : ι) : inner 𝕜 (v i) x = c i := by
  classical
  have hi := h.mapL (innerSL 𝕜 (v i))
  simp only [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.1 hv i, mul_ite, mul_one,
    mul_zero] at hi
  exact hi.unique (hasSum_single i fun j hj ↦ ite_eq_right (Ne.symm hj)) |>.trans (ite_eq_left rfl)

/-- **Parseval's identity for orthonormal expansions.** If `x = ∑ᵢ cᵢ vᵢ` and `y = ∑ᵢ dᵢ vᵢ` along
an orthonormal family `v`, then `⟪x, y⟫ = ∑ᵢ conj cᵢ dᵢ`. -/
theorem _root_.Orthonormal.hasSum_conj_mul_of_hasSum {v : ι → E} (hv : Orthonormal 𝕜 v)
    {c d : ι → 𝕜} {x y : E} (hx : HasSum (fun i ↦ c i • v i) x)
    (hy : HasSum (fun i ↦ d i • v i) y) :
    HasSum (fun i ↦ starRingEnd 𝕜 (c i) * d i) (inner 𝕜 x y) := by
  refine (hy.mapL (innerSL 𝕜 x)).congr_fun fun i ↦ ?_
  rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm, hv.inner_eq_of_hasSum hx, mul_comm]

end Seminormed

end TauCeti
