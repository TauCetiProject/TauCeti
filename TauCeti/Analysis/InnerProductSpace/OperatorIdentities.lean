/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Opus 5,
  qwen3.8-27b-dbirks-hyperqwen-huge, GPT-6
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Ring.List

/-!
# Diagonal, polarization, and absorption identities for linear operators

This module collects operator identities independent of projection-valued measures.

* `LinearMap.inner_polarization` recovers `⟪ψ, T ξ⟫` from four diagonal values, and
  `LinearMap.norm_inner_le_add` bounds `‖⟪ψ, T ξ⟫‖` by a quarter of the sum of their norms.
* `LinearMap.norm_sub_sq_of_isSymmetric_idempotent_absorption` computes the squared
  distance between `S x` and `T x` when `S` is a symmetric idempotent absorbed by `T`.
* `ContinuousLinearMap.eq_of_diagonal` uses complex polarization to identify operators from
  their diagonal inner products.
* `ContinuousLinearMap.opNorm_le_two_mul_of_norm_inner_self_apply_le` bounds the operator norm by
  twice a bound on the numerical radius (via polarization and the parallelogram law).
* `ContinuousLinearMap.adjoint_ofReal_smul`: the adjoint commutes with real scalars.
* `ContinuousLinearMap.adjoint_apply_one`: the adjoint of an operator on the scalars takes the
  conjugate value at `1`.
* `ContinuousLinearMap.norm_apply_sq_of_adjoint_comp_eq_smul`: if `T† T = c` for a real scalar
  `c`, then `‖T x‖² = c ‖x‖²`.
* `ContinuousLinearMap.adjoint_smul_comp_smul`: multiplying `T` by a scalar `c` multiplies
  `T† T` by `‖c‖²`.
* `ContinuousLinearMap.adjoint_comp_self_sum_smul_pow` expands `(T† T)ⁿ` into words when `T` is a
  finite linear combination of operators.
* `ContinuousLinearMap.adjoint_ofReal_smul_comp_ofReal_smul` and
  `ContinuousLinearMap.ofReal_smul_comp_adjoint_ofReal_smul`: if `T† T` (respectively `T T†`)
  is a real scalar `s`, then the same product for `c T` is `c² s`.
* `ContinuousLinearMap.re_inner_apply_ofReal_smul_add_ofReal_smul_one` and
  `ContinuousLinearMap.re_inner_ofReal_smul_add_ofReal_smul_one`: for real `c` and `b`,
  `re ⟪G (c T + b) v, v⟫ = c re ⟪G T v, v⟫ + b re ⟪G v, v⟫`, and for `G = 1`,
  `re ⟪(c T + b) v, v⟫ = c re ⟪T v, v⟫ + b ‖v‖²`.
* `ContinuousLinearMap.isSelfAdjoint_of_im_apply_one_eq_zero` and
  `ContinuousLinearMap.re_inner_apply_self_eq_re_apply_one_mul`: an operator on `ℂ` with real
  value `T 1` is self-adjoint, and every operator on `ℂ` has `re ⟪T v, v⟫ = re (T 1) ‖v‖²`.
* `TauCeti.tendsto_inner_of_forall_mem`: for a family `A i` of linear maps and a filter on the
  indices, if `⟪v, A i v⟫ → 0` for every vector `v` of a subspace `K`, then `⟪g, A i f⟫ → 0`
  for any `f, g ∈ K`. `TauCeti.tendsto_average_norm_inner_of_forall_mem` is the same statement
  for the norms along a family of averages, such as Cesàro means.
* `TauCeti.inner_star_mul_right` and `TauCeti.norm_sq_apply_eq_re_inner_star_mul`: for any
  multiplicative star-preserving map `π` into bounded operators on a real or complex Hilbert
  space, `⟪ξ, π (star f * g) η⟫ = ⟪π f ξ, π g η⟫` and
  `‖π f ξ‖² = re ⟪ξ, π (star f * f) ξ⟫`.

The first two identities and the polarization bound use only linearity, so they are stated
for linear maps on seminormed inner product spaces; apply them to a continuous linear map `T`
through its coercion `(T : E →ₗ[𝕜] E)`.

Use `eq_of_diagonal` to identify bounded complex-linear operators when
their diagonal inner products agree on every vector. Use
`norm_sub_sq_of_isSymmetric_idempotent_absorption` to compare two operators
when the first is an orthogonal projection absorbed by the second.
The latter identity applies over real or complex scalars, needs no completeness,
and does not require the second operator to be symmetric.
-/

public section

open scoped InnerProduct InnerProductSpace

namespace LinearMap

/-- The complex polarization identity for the sesquilinear form of a linear
operator, recovered from its diagonal quadratic form. This is the complex conjugate of
Mathlib's `inner_map_polarization'`, written with the operator on the right. -/
theorem inner_polarization {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (ψ ξ : H) :
    (1 / 4 : ℂ) *
        (⟪ξ + ψ, T (ξ + ψ)⟫_ℂ
          + Complex.I * ⟪ξ + Complex.I • ψ, T (ξ + Complex.I • ψ)⟫_ℂ
          - ⟪ξ - ψ, T (ξ - ψ)⟫_ℂ
          - Complex.I * ⟪ξ - Complex.I • ψ, T (ξ - Complex.I • ψ)⟫_ℂ)
      = ⟪ψ, T ξ⟫_ℂ := by
  rw [← inner_conj_symm ψ, inner_map_polarization' T ξ ψ]
  simp only [map_div₀, map_sub, map_add, map_mul, inner_conj_symm, Complex.conj_I, map_ofNat]
  ring

/-- The polarization bound for the sesquilinear form of a linear operator: `‖⟪ψ, T ξ⟫‖` is at most
a quarter of the sum of the four diagonal values `‖⟪v, T v⟫‖` for `v = ξ + ψ`, `ξ - ψ`,
`ξ + i ψ` and `ξ - i ψ`. -/
theorem norm_inner_le_add {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (ψ ξ : H) :
    ‖⟪ψ, T ξ⟫_ℂ‖ ≤ (‖⟪ξ + ψ, T (ξ + ψ)⟫_ℂ‖ + ‖⟪ξ - ψ, T (ξ - ψ)⟫_ℂ‖ +
      ‖⟪ξ + Complex.I • ψ, T (ξ + Complex.I • ψ)⟫_ℂ‖ +
      ‖⟪ξ - Complex.I • ψ, T (ξ - Complex.I • ψ)⟫_ℂ‖) / 4 := by
  rw [← T.inner_polarization ψ ξ, norm_mul, one_div, norm_inv, RCLike.norm_ofNat,
    inv_mul_eq_div]
  gcongr
  generalize ⟪ξ + ψ, T (ξ + ψ)⟫_ℂ = a, ⟪ξ - ψ, T (ξ - ψ)⟫_ℂ = b,
    ⟪ξ + Complex.I • ψ, T (ξ + Complex.I • ψ)⟫_ℂ = c,
    ⟪ξ - Complex.I • ψ, T (ξ - Complex.I • ψ)⟫_ℂ = d
  have h₁ := norm_sub_le (a + Complex.I * c - b) (Complex.I * d)
  have h₂ := norm_sub_le (a + Complex.I * c) b
  have h₃ := norm_add_le a (Complex.I * c)
  rw [norm_mul, Complex.norm_I, one_mul] at h₁ h₃
  linarith

/-- Over either the real or complex scalars, if `S` is symmetric, idempotent,
and satisfies `S * T = S`, then the squared norm of `(S - T) x` is the difference
of the squared norms. The operator `T` need not be symmetric. -/
theorem norm_sub_sq_of_isSymmetric_idempotent_absorption {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (S T : E →ₗ[𝕜] E) (hS : S.IsSymmetric) (hSS : S * S = S) (hST : S * T = S) (x : E) :
    ‖S x - T x‖ ^ 2 = ‖T x‖ ^ 2 - ‖S x‖ ^ 2 := by
  have hcross : ⟪S x, T x⟫_𝕜 = ⟪S x, S x⟫_𝕜 := by
    calc
      ⟪S x, T x⟫_𝕜 = ⟪x, S (T x)⟫_𝕜 := hS x (T x)
      _ = ⟪x, S x⟫_𝕜 := by rw [← mul_apply_eq_comp, hST]
      _ = ⟪x, S (S x)⟫_𝕜 := by rw [← mul_apply_eq_comp, hSS]
      _ = ⟪S x, S x⟫_𝕜 := (hS x (S x)).symm
  rw [norm_sub_sq (𝕜 := 𝕜), hcross, ← norm_sq_eq_re_inner (𝕜 := 𝕜)]
  ring

end LinearMap

namespace ContinuousLinearMap

/-- Complex polarization: equality of all diagonal inner products determines a continuous
linear operator. This specializes Mathlib's `ext_inner_map` to continuous linear maps. -/
theorem eq_of_diagonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S T : H →L[ℂ] H) (h : ∀ x : H, ⟪x, S x⟫_ℂ = ⟪x, T x⟫_ℂ) : S = T :=
  coe_injective <| (ext_inner_map _ _).mp fun x => by
    simpa only [coe_coe, inner_conj_symm] using congrArg (starRingEnd ℂ) (h x)

/-- An operator on a complex inner product space whose diagonal quadratic form satisfies
`‖⟪v, T v⟫‖ ≤ C ‖v‖²` has operator norm at most `2 C`, by complex polarization and the
parallelogram law. -/
theorem opNorm_le_two_mul_of_norm_inner_self_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : H, ‖⟪v, T v⟫_ℂ‖ ≤ C * ‖v‖ ^ 2) : ‖T‖ ≤ 2 * C := by
  refine opNorm_le_of_re_inner_le (by positivity) fun x y hx hy => ?_
  have hpol : ‖⟪y, T x⟫_ℂ‖ ≤
      (‖⟪x + y, T (x + y)⟫_ℂ‖ + ‖⟪x - y, T (x - y)⟫_ℂ‖ +
        ‖⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ‖ +
        ‖⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ‖) / 4 :=
    T.toLinearMap.norm_inner_le_add y x
  have hpar₁ : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 := by
    have hp := parallelogram_law_with_norm ℂ x y; rw [hx, hy] at hp; linarith
  have hpar₂ : ‖x + Complex.I • y‖ ^ 2 + ‖x - Complex.I • y‖ ^ 2 = 4 := by
    have hp := parallelogram_law_with_norm ℂ x (Complex.I • y)
    rw [norm_smul, Complex.norm_I, one_mul, hx, hy] at hp; linarith
  have hre : RCLike.re ⟪T x, y⟫_ℂ ≤ ‖⟪y, T x⟫_ℂ‖ := by
    rw [← inner_conj_symm, RCLike.conj_re]; exact RCLike.re_le_norm _
  have hsum : ‖⟪x + y, T (x + y)⟫_ℂ‖ + ‖⟪x - y, T (x - y)⟫_ℂ‖ +
      ‖⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ‖ +
      ‖⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ‖ ≤ 8 * C := by
    calc _ ≤ C * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 +
            (‖x + Complex.I • y‖ ^ 2 + ‖x - Complex.I • y‖ ^ 2)) := by
          linarith [h (x + y), h (x - y), h (x + Complex.I • y), h (x - Complex.I • y)]
      _ = 8 * C := by rw [hpar₁, hpar₂]; ring
  linarith

/-- The real part of the quadratic form of `G (c T + b)` for real scalars `c` and `b`:
`re ⟪G (c T + b) v, v⟫ = c re ⟪G T v, v⟫ + b re ⟪G v, v⟫`. -/
theorem re_inner_apply_ofReal_smul_add_ofReal_smul_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (G T : H →L[ℂ] H) (c b : ℝ) (v : H) :
    RCLike.re ⟪G ((((c : ℂ) • T + (b : ℂ) • (1 : H →L[ℂ] H))) v), v⟫_ℂ =
      c * RCLike.re ⟪G (T v), v⟫_ℂ + b * RCLike.re ⟪G v, v⟫_ℂ := by
  simp only [add_apply, smul_apply, one_apply_eq_self, map_add, map_smul, inner_add_left,
    inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]

/-- The real part of the quadratic form of `c T + b` for real scalars `c` and `b`:
`re ⟪(c T + b) v, v⟫ = c re ⟪T v, v⟫ + b ‖v‖²`. -/
theorem re_inner_ofReal_smul_add_ofReal_smul_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (c b : ℝ) (v : H) :
    RCLike.re ⟪((c : ℂ) • T + (b : ℂ) • (1 : H →L[ℂ] H)) v, v⟫_ℂ =
      c * RCLike.re ⟪T v, v⟫_ℂ + b * ‖v‖ ^ 2 := by
  simpa [← inner_self_eq_norm_sq (𝕜 := ℂ)] using
    re_inner_apply_ofReal_smul_add_ofReal_smul_one 1 T c b v

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- An operator on the scalars is multiplication by its value `T 1`, and its adjoint is
multiplication by the conjugate value: `T† 1 = conj (T 1)`. -/
theorem adjoint_apply_one (T : 𝕜 →L[𝕜] 𝕜) : T.adjoint 1 = starRingEnd 𝕜 (T 1) := by
  have h := T.adjoint_inner_left 1 1
  simp only [RCLike.inner_apply, map_one, mul_one, one_mul] at h
  rw [← h, starRingEnd_self_apply]

/-- The adjoint commutes with multiplication by a real scalar. -/
theorem adjoint_ofReal_smul (r : ℝ) (T : E →L[𝕜] F) :
    ((r : 𝕜) • T).adjoint = (r : 𝕜) • T.adjoint := by
  rw [map_smulₛₗ, RCLike.conj_ofReal]

/-- An operator `T` with `T† T = c` for a real scalar `c` multiplies norms squared by `c`. -/
theorem norm_apply_sq_of_adjoint_comp_eq_smul {T : E →L[𝕜] F} {c : ℝ}
    (hT : T.adjoint ∘L T = (c : 𝕜) • 1) (x : E) : ‖T x‖ ^ 2 = c * ‖x‖ ^ 2 := by
  rw [apply_norm_sq_eq_inner_adjoint_left, hT]
  simp [inner_smul_left, inner_self_eq_norm_sq_to_K]

/-- Multiplying an operator by a scalar `c` multiplies `T† T` by `‖c‖²`. -/
theorem adjoint_smul_comp_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).adjoint ∘L (c • T) = ((‖c‖ ^ 2 : ℝ) : 𝕜) • (T.adjoint ∘L T) := by
  rw [map_smulₛₗ, smul_comp, comp_smul, smul_smul, RCLike.conj_mul, RCLike.ofReal_pow]

open scoped ComplexConjugate in
/-- The expansion of `(T† T)ⁿ` into words for a finite linear combination `T = ∑ᵢ zᵢ Xᵢ`. -/
theorem adjoint_comp_self_sum_smul_pow {ι : Type*} [Fintype ι] (z : ι → 𝕜)
    (X : ι → E →L[𝕜] F) (n : ℕ) :
    ((∑ i, z i • X i)† ∘L ∑ i, z i • X i) ^ n =
      ∑ w : Fin n → ι × ι, (∏ k, conj (z (w k).1) * z (w k).2) •
        (List.ofFn fun k ↦ (X (w k).1)† ∘L X (w k).2).prod := by
  have h : (∑ i, z i • X i)† ∘L ∑ i, z i • X i =
      ∑ q : ι × ι, (conj (z q.1) * z q.2) • ((X q.1)† ∘L X q.2) := by
    simp only [map_sum, map_smulₛₗ, finsetSum_comp, comp_finsetSum, smul_comp, comp_smul,
      smul_smul, Fintype.sum_prod_type_right, Finset.smul_sum, mul_comm (z _) (conj _)]
  rw [h, TauCeti.sum_pow_eq_sum_prod_ofFn]
  exact Finset.sum_congr rfl fun w _ ↦
    (MultilinearMap.mkPiAlgebraFin 𝕜 n (E →L[𝕜] E)).map_smul_univ _ _

/-- If `T† T = s` for a real scalar `s`, then `(c T)† (c T) = c² s` for real `c`. -/
theorem adjoint_ofReal_smul_comp_ofReal_smul {T : E →L[𝕜] F} {s : ℝ}
    (hT : T.adjoint ∘L T = (s : 𝕜) • 1) (c : ℝ) :
    ((c : 𝕜) • T).adjoint ∘L ((c : 𝕜) • T) = ((c ^ 2 * s : ℝ) : 𝕜) • 1 := by
  simp [adjoint_ofReal_smul, hT, smul_smul, sq, mul_assoc]

/-- If `T T† = s` for a real scalar `s`, then `(c T) (c T)† = c² s` for real `c`. -/
theorem ofReal_smul_comp_adjoint_ofReal_smul {T : E →L[𝕜] F} {s : ℝ}
    (hT : T ∘L T.adjoint = (s : 𝕜) • 1) (c : ℝ) :
    ((c : 𝕜) • T) ∘L ((c : 𝕜) • T).adjoint = ((c ^ 2 * s : ℝ) : 𝕜) • 1 := by
  simp [adjoint_ofReal_smul, hT, smul_smul, sq, mul_assoc]

end RCLike

/-- An operator `T` on `ℂ` whose value `T 1` is real is self-adjoint. -/
theorem isSelfAdjoint_of_im_apply_one_eq_zero {T : ℂ →L[ℂ] ℂ} (hT : (T 1).im = 0) :
    IsSelfAdjoint T :=
  ext_ring <| by rw [star_eq_adjoint, adjoint_apply_one, Complex.conj_eq_iff_im.2 hT]

/-- The real part of the quadratic form of an operator `T` on `ℂ`, which is multiplication by
`T 1`: `re ⟪T v, v⟫ = re (T 1) ‖v‖²`. -/
theorem re_inner_apply_self_eq_re_apply_one_mul (T : ℂ →L[ℂ] ℂ) (v : ℂ) :
    RCLike.re ⟪T v, v⟫_ℂ = (T 1).re * ‖v‖ ^ 2 := by
  have hTv : T v = v * T 1 := by simpa using T.map_smul v 1
  rw [hTv, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [RCLike.inner_apply]
  ring

end ContinuousLinearMap

namespace TauCeti

/-- If the correlations `⟪v, A i v⟫` of every `v ∈ K` tend to `0` along a family of averages, so do
the correlations of any two vectors of `K`. Here `L j a` is the `j`-th average of `a : ι → ℝ`; any
monotone, additive average will do, for instance a Cesàro mean, or evaluation at `j` for the
convergence along a filter of `TauCeti.tendsto_inner_of_forall_mem`. -/
theorem tendsto_average_norm_inner_of_forall_mem {H ι κ : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {l : Filter κ} (A : ι → H →ₗ[ℂ] H) {K : Submodule ℂ H}
    {L : κ → (ι → ℝ) → ℝ} (hLmono : ∀ j a b, (∀ i, a i ≤ b i) → L j a ≤ L j b)
    (hLadd : ∀ j a b, L j (fun i ↦ a i + b i) = L j a + L j b)
    (h : ∀ v ∈ K, Filter.Tendsto (fun j ↦ L j fun i ↦ ‖⟪v, A i v⟫_ℂ‖) l (nhds 0))
    {f g : H} (hf : f ∈ K) (hg : g ∈ K) :
    Filter.Tendsto (fun j ↦ L j fun i ↦ ‖⟪g, A i f⟫_ℂ‖) l (nhds 0) := by
  -- Additivity forces `L j 0 = 0`, hence nonnegativity, and commuting with division by `4`.
  have hL0 : ∀ j a, (∀ i, 0 ≤ a i) → 0 ≤ L j a := fun j a ha ↦ by
    have h0 : L j 0 = L j 0 + L j 0 :=
      (congrArg (L j) (funext fun _ ↦ (add_zero _).symm)).trans (hLadd j 0 0)
    linarith [hLmono j 0 a ha]
  have hLdiv : ∀ j a, L j (fun i ↦ a i / 4) = L j a / 4 := fun j a ↦ by
    have h2 := hLadd j (fun i ↦ a i / 2) (fun i ↦ a i / 2)
    have h4 := hLadd j (fun i ↦ a i / 4) (fun i ↦ a i / 4)
    simp only [add_halves] at h2
    rw [show (fun i ↦ a i / 4 + a i / 4) = fun i ↦ a i / 2 from funext fun i ↦ by ring] at h4
    linarith
  have hIg := K.smul_mem Complex.I hg
  have hlim := ((((h _ (K.add_mem hf hg)).add (h _ (K.sub_mem hf hg))).add
    (h _ (K.add_mem hf hIg))).add (h _ (K.sub_mem hf hIg))).div_const 4
  simp only [add_zero, zero_div] at hlim
  refine squeeze_zero (fun j ↦ hL0 j _ fun i ↦ norm_nonneg _) (fun j ↦ ?_) hlim
  exact (hLmono j _ _ fun i ↦ (A i).norm_inner_le_add g f).trans_eq
    (by simp only [hLdiv, hLadd])

/-- If the correlations of the vectors of a subspace with themselves under a family of linear maps
tend to `0` along a filter, so do the correlations of any two of its vectors. -/
theorem tendsto_inner_of_forall_mem {H ι : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {l : Filter ι} (A : ι → H →ₗ[ℂ] H) {K : Submodule ℂ H}
    (h : ∀ v ∈ K, Filter.Tendsto (fun i ↦ ⟪v, A i v⟫_ℂ) l (nhds 0)) {f g : H} (hf : f ∈ K)
    (hg : g ∈ K) : Filter.Tendsto (fun i ↦ ⟪g, A i f⟫_ℂ) l (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <|
    tendsto_average_norm_inner_of_forall_mem A (L := fun i a ↦ a i) (fun _ _ _ hab ↦ hab _)
      (fun _ _ _ ↦ rfl) (fun v hv ↦ by simpa only [norm_zero] using (h v hv).norm) hf hg

variable {𝕜 A H F : Type*} [RCLike 𝕜] [Mul A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [FunLike F A (H →L[𝕜] H)] [MulHomClass F A (H →L[𝕜] H)] [StarHomClass F A (H →L[𝕜] H)]

/-- Moving the left factor of a multiplicative star-preserving map across an inner product
takes its `star`: `⟪ξ, π (star f * g) η⟫ = ⟪π f ξ, π g η⟫`. -/
theorem inner_star_mul_right (π : F) (ξ η : H) (f g : A) :
    ⟪ξ, π (star f * g) η⟫_𝕜 = ⟪π f ξ, π g η⟫_𝕜 := by
  simp [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- The squared norm of a represented vector equals the real part of its
quadratic matrix coefficient, for any multiplicative star-preserving map into bounded operators
on a Hilbert space. -/
theorem norm_sq_apply_eq_re_inner_star_mul (π : F) (ξ : H) (f : A) :
    ‖π f ξ‖ ^ 2 = RCLike.re ⟪ξ, π (star f * f) ξ⟫_𝕜 := by
  rw [inner_star_mul_right, inner_self_eq_norm_sq]

end TauCeti
