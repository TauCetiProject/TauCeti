/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Łojasiewicz's inequality for the norm square of a weight moment map

Let `E` be a finite-dimensional real inner product space, `W ⊆ E` a subspace, `ν ∈ E`, and let
`w i ∈ E`, for `i` in a finite type `ι`, be weights. A torus whose dual Lie algebra is identified
with `E` acts on `ℂ^ι` with weights `w i` and quadratic moment map `z ↦ ∑ ‖zᵢ‖² wᵢ`, up to the
normalization of the weights. Near an orbit with stabilizer `T₀`, the moment map of a
Hamiltonian torus action is, in symplectic slice coordinates, `ν + η + μ_V(z)` with `η` in the
annihilator `W` of the Lie algebra of `T₀` and `μ_V` the moment map of the slice representation.
So the norm square of the moment map is locally the polynomial

`p(η, z) = ‖ν + η + ∑ ‖zᵢ‖² wᵢ‖²` on `W × ℂ^ι`,

whose gradient flow is Kirwan's norm-square flow. This file proves that `p` satisfies
Łojasiewicz's gradient inequality with exponent `3 / 4` near every point `x₀`:

`λ |p x - p x₀| ^ 3 ≤ ‖Dp(x)‖ ^ 4`, that is, `‖Dp(x)‖ ≥ λ' |p x - p x₀| ^ (3 / 4)`

(`TauCeti.exists_mul_abs_sub_pow_three_le_norm_fderiv_pow_four`). With this exponent, the
finite-length theorem `TauCeti.integral_le_rpow_sub_rpow_of_lojasiewicz` applies to gradient
trajectories of `p`. The critical points of `p` are degenerate in general, and the exponent `1 / 2`
of a nondegenerate or Morse–Bott critical point fails: for a single nonzero weight, `ν = 0` and
`W = 0`, the polynomial is `p(z) = ‖w‖² |z|⁴`, whose gradient has norm `4 ‖w‖² |z|³`, of the
order of `p ^ (3 / 4)`.

## The argument

Write `sᵢ = ‖zᵢ‖²`, `u = ν + η + ∑ sᵢ wᵢ`, and `G = ‖P_W u‖² + ∑ sᵢ ⟪u, wᵢ⟫²`, where `P_W` is the
orthogonal projection onto `W`. Testing `Dp` on the vector `(P_W u, (⟪u, wᵢ⟫ zᵢ)ᵢ)` shows
`4 G ≤ ‖Dp‖²`, so it suffices to bound `|p - p x₀| ^ 3` by a multiple of `G²`, with `p` and `G`
read as functions of `(η, s)` on the region `s ≥ 0`.

At a critical point `x₀ = (η₀, s⁰)`, with residual `u₀`, the indices split three ways: `sᵢ⁰ > 0`,
which forces `⟪u₀, wᵢ⟫ = 0`; `sᵢ⁰ = 0` with `⟪u₀, wᵢ⟫ ≠ 0`, where `sᵢ = O(G)`; and `sᵢ⁰ = 0` with
`⟪u₀, wᵢ⟫ = 0`. Let `K` be the span of `W` and of the weights of the first kind. The component of
`u - u₀` in `K` has square `O(G)`, because `‖P_W y‖² + ∑ ⟪y, wᵢ⟫²` over the first kind is a
positive definite form on `K`. The component orthogonal to `K` is, up to `O(G)`, the combination
`∑ sᵢ bᵢ` of the projections `bᵢ` of the weights of the third kind, and its cube is `O(G)` by the
**cone inequality**: for finitely many vectors `bᵢ` there is `c > 0` with

`c ‖∑ sᵢ bᵢ‖³ ≤ ∑ sᵢ ⟪∑ sⱼ bⱼ, bᵢ⟫²` for all `s ≥ 0`

(`TauCeti.exists_pos_mul_norm_sum_smul_pow_three_le`). Finally `p - p x₀` is `2 ⟪u₀, u - u₀⟫ +
‖u - u₀‖²`, and `⟪u₀, u - u₀⟫` only involves the indices of the second kind.

The cone inequality is the case `W = 0`, `ν = 0` of the gradient inequality at the origin. Both of
its sides are homogeneous of degree three in `s`, so it suffices to prove it on the standard
simplex, which is compact. Near a point of the simplex where `∑ sᵢ bᵢ ≠ 0` the right side is
bounded below. Near a point where `∑ sᵢ bᵢ = 0` some coordinate is positive, so the indices of the
third kind form a proper subset, and the local estimate above applies, granted the cone inequality
for fewer vectors. This is an induction on the number of vectors.

## Main results

* `TauCeti.exists_pos_mul_norm_sum_smul_pow_three_le`: the cone inequality.
* `TauCeti.exists_mul_abs_sub_pow_three_le_norm_fderiv_pow_four`: Łojasiewicz's gradient
  inequality with exponent `3 / 4` for `p(η, z) = ‖ν + η + ∑ ‖zᵢ‖² wᵢ‖²`.

## References

* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, CNRS, Paris, 1963, 87–89.
* F. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984 (the norm square of a moment map).
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (Łojasiewicz's inequality for the norm-square flow).
-/

public section

noncomputable section

open Asymptotics Filter Finset Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-! ### Elementary estimates -/

private theorem add_add_sq_le {x y z : ℝ} : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

private theorem mul_sq_le_of_eq_add {t u p q g S P Q : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hg : u = p + g + q) (hu : t * u ^ 2 ≤ S) (hp : p ^ 2 ≤ P) (hq : q ^ 2 ≤ Q) :
    t * g ^ 2 ≤ 3 * S + 3 * P + 3 * Q := by
  have hg' : u + -p + -q = g := by linarith
  have h := add_add_sq_le (x := u) (y := -p) (z := -q)
  rw [hg', neg_sq, neg_sq] at h
  nlinarith [mul_le_mul_of_nonneg_left h ht0, mul_le_of_le_one_left (sq_nonneg p) ht1,
    mul_le_of_le_one_left (sq_nonneg q) ht1]

/-- Near a point where `g` vanishes, a power `g ^ n` with `n ≥ 1` is `O(g)`. -/
private theorem isBigO_pow_self {α : Type*} {l : Filter α} {g : α → ℝ}
    (hg : Tendsto g l (𝓝 0)) {n : ℕ} (hn : 1 ≤ n) : (fun x ↦ g x ^ n) =O[l] g := by
  refine IsBigO.of_bound' ?_
  filter_upwards [hg.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with x hx
  rw [dist_zero_right] at hx
  rw [norm_pow]
  calc ‖g x‖ ^ n ≤ ‖g x‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hx hn
    _ = ‖g x‖ := pow_one _

/-! ### The cone inequality -/

/-- The cone inequality `c ‖∑ sᵢ aᵢ‖³ ≤ ∑ sᵢ ⟪∑ sⱼ aⱼ, aᵢ⟫²` for the vectors `a i`, `i ∈ T`, and
all `s ≥ 0` on `T`, for some `c > 0`. -/
private def ConeIneq (T : Finset ι) (a : ι → E) : Prop :=
  ∃ c > 0, ∀ s : ι → ℝ, (∀ i ∈ T, 0 ≤ s i) →
    c * ‖∑ i ∈ T, s i • a i‖ ^ 3 ≤ ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ ^ 2

/-- `‖∑ sᵢ aᵢ‖² = ∑ sᵢ ⟪∑ sⱼ aⱼ, aᵢ⟫`. -/
private theorem norm_sum_smul_sq (T : Finset ι) (a : ι → E) (s : ι → ℝ) :
    ‖∑ i ∈ T, s i • a i‖ ^ 2 = ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  simp only [inner_smul_right]

/-- If `∑ sᵢ ⟪g, aᵢ⟫² = 0` for `s ≥ 0` and `g = ∑ sⱼ aⱼ`, then `g = 0`. -/
private theorem sum_smul_eq_zero_of_sum_eq_zero {T : Finset ι} {a : ι → E} {s : ι → ℝ}
    (hs : ∀ i ∈ T, 0 ≤ s i) (h : ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ ^ 2 = 0) :
    ∑ i ∈ T, s i • a i = 0 := by
  rw [sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg (hs i hi) (sq_nonneg _)] at h
  have : ‖∑ i ∈ T, s i • a i‖ ^ 2 = 0 := by
    rw [norm_sum_smul_sq]
    refine sum_eq_zero fun i hi ↦ ?_
    rcases mul_eq_zero.1 (h i hi) with h0 | h0
    · simp [h0]
    · simp [pow_eq_zero_iff two_ne_zero |>.1 h0]
  simpa using this

/-! ### The residual and the slope -/

/-- The residual `ν + η + ∑ sᵢ aᵢ` at `x = (η, s)`. -/
private def resid (ν : E) (a : ι → E) (T : Finset ι) (x : E × (ι → ℝ)) : E :=
  ν + x.1 + ∑ i ∈ T, x.2 i • a i

/-- The slope `‖P_W u‖² + ∑ sᵢ ⟪u, aᵢ⟫²` at `x = (η, s)`, where `u` is the residual. -/
private def slope (W : Submodule ℝ E) [W.HasOrthogonalProjection] (ν : E) (a : ι → E)
    (T : Finset ι) (x : E × (ι → ℝ)) : ℝ :=
  ‖W.starProjection (resid ν a T x)‖ ^ 2 + ∑ i ∈ T, x.2 i * ⟪resid ν a T x, a i⟫ ^ 2

/-- The feasible pairs `(η, s)`: `η ∈ W` and `s ≥ 0` on `T`. -/
private def feasible (W : Submodule ℝ E) (T : Finset ι) : Set (E × (ι → ℝ)) :=
  {x | x.1 ∈ W ∧ ∀ i ∈ T, 0 ≤ x.2 i}

private theorem continuous_resid (ν : E) (a : ι → E) (T : Finset ι) :
    Continuous (resid ν a T) :=
  (continuous_const.add continuous_fst).add <| continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_snd).smul continuous_const

private theorem continuous_slope (W : Submodule ℝ E) [W.HasOrthogonalProjection] (ν : E)
    (a : ι → E) (T : Finset ι) : Continuous (slope W ν a T) :=
  ((W.starProjection.continuous.comp (continuous_resid ν a T)).norm.pow 2).add <|
    continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_snd).mul
      (((continuous_resid ν a T).inner continuous_const).pow 2)

private theorem sq_norm_starProjection_le_slope (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (ν : E) (a : ι → E) {T : Finset ι} {x : E × (ι → ℝ)} (hx : ∀ i ∈ T, 0 ≤ x.2 i) :
    ‖W.starProjection (resid ν a T x)‖ ^ 2 ≤ slope W ν a T x :=
  le_add_of_nonneg_right <| sum_nonneg fun i hi ↦ mul_nonneg (hx i hi) (sq_nonneg _)

private theorem mul_inner_sq_le_slope (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (ν : E) (a : ι → E) {T : Finset ι} {x : E × (ι → ℝ)} (hx : ∀ i ∈ T, 0 ≤ x.2 i) {i : ι}
    (hi : i ∈ T) : x.2 i * ⟪resid ν a T x, a i⟫ ^ 2 ≤ slope W ν a T x := by
  unfold slope
  exact (single_le_sum (f := fun j ↦ x.2 j * ⟪resid ν a T x, a j⟫ ^ 2)
    (fun j hj ↦ mul_nonneg (hx j hj) (sq_nonneg _)) hi).trans
    (le_add_of_nonneg_left (sq_nonneg _))

private theorem slope_nonneg (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (ν : E) (a : ι → E) {T : Finset ι} {x : E × (ι → ℝ)} (hx : ∀ i ∈ T, 0 ≤ x.2 i) :
    0 ≤ slope W ν a T x :=
  (sq_nonneg _).trans (sq_norm_starProjection_le_slope W ν a hx)

private theorem resid_sub_resid (ν : E) (a : ι → E) (T : Finset ι) (x y : E × (ι → ℝ)) :
    resid ν a T x - resid ν a T y = (x.1 - y.1) + ∑ i ∈ T, (x.2 i - y.2 i) • a i := by
  simp only [resid, sub_smul, sum_sub_distrib]
  abel

/-- A vector orthogonal to `W` and to the vectors `a i`, `i ∈ N`, is orthogonal to their span. -/
private theorem mem_orthogonal_sup_span {W : Submodule ℝ E} {a : ι → E} {N : Finset ι} {y : E}
    (hW : y ∈ Wᗮ) (hN : ∀ i ∈ N, ⟪y, a i⟫ = 0) :
    y ∈ (W ⊔ Submodule.span ℝ (a '' N))ᗮ := by
  rw [← Submodule.inf_orthogonal]
  refine ⟨hW, ?_⟩
  have : Submodule.span ℝ (a '' N) ≤ (ℝ ∙ y)ᗮ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hN i hi)
  exact (Submodule.mem_orthogonal' _ _).2 fun u hu ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (this hu)

private theorem inner_sq_le_norm_sq_mul (x y : E) : ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2

/-! ### The local estimate at a critical point -/

section Local

variable [FiniteDimensional ℝ E] (W : Submodule ℝ E) (ν : E) (a : ι → E)
  (T : Finset ι) (x₀ : E × (ι → ℝ))

/-- On the span `K` of `W` and of finitely many vectors `a i`, `i ∈ N`, the quadratic form
`‖P_W y‖² + ∑_{i ∈ N} ⟪y, aᵢ⟫²` dominates a multiple of `‖P_K y‖²`. -/
private theorem exists_sq_norm_starProjection_le (N : Finset ι) :
    ∃ C, ∀ y : E, ‖(W ⊔ Submodule.span ℝ (a '' N)).starProjection y‖ ^ 2 ≤
      C * (‖W.starProjection y‖ ^ 2 + ∑ i ∈ N, ⟪y, a i⟫ ^ 2) := by
  set K := W ⊔ Submodule.span ℝ (a '' N)
  let L : K →ₗ[ℝ] E × (N → ℝ) :=
    LinearMap.prod (W.starProjection.toLinearMap ∘ₗ K.subtype)
      (LinearMap.pi fun i : N ↦ (innerSL ℝ (a i)).toLinearMap ∘ₗ K.subtype)
  have hL1 (z : K) : (L z).1 = W.starProjection (z : E) := rfl
  have hL2 (z : K) (i : N) : (L z).2 i = ⟪a i, (z : E)⟫ := rfl
  have hL : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun y hy ↦ ?_
    have h1 : W.starProjection (y : E) = 0 := by rw [← hL1, hy]; rfl
    have h2 : ∀ i ∈ N, ⟪a i, (y : E)⟫ = 0 := fun i hi ↦ by rw [← hL2 y ⟨i, hi⟩, hy]; rfl
    have hyK : (y : E) ∈ Kᗮ := mem_orthogonal_sup_span
      ((Submodule.starProjection_apply_eq_zero_iff W).1 h1) fun i hi ↦ by
        rw [real_inner_comm]; exact h2 i hi
    have : (y : E) ∈ K ⊓ Kᗮ := ⟨y.property, hyK⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext this
  obtain ⟨C₀, -, hC₀⟩ := LinearMap.exists_antilipschitzWith L hL
  refine ⟨(C₀ : ℝ) ^ 2, fun y ↦ ?_⟩
  set q := ‖W.starProjection y‖ ^ 2 + ∑ i ∈ N, ⟪y, a i⟫ ^ 2
  have hq : 0 ≤ q := add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hy := hC₀.le_mul_norm (map_zero L) ⟨K.starProjection y, K.starProjection_apply_mem y⟩
  have hLy : ‖L ⟨K.starProjection y, K.starProjection_apply_mem y⟩‖ ≤ √q := by
    refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_⟩
    · have : W.starProjection (K.starProjection y) = W.starProjection y := by
        simpa using congrArg (· y) (Submodule.starProjection_comp_starProjection_of_le
          (le_sup_left : W ≤ K))
      rw [hL1, this]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _))
    · have hai : a i ∈ K := le_sup_right (α := Submodule ℝ E)
        (Submodule.subset_span ⟨i, i.property, rfl⟩)
      have : ⟪a i, K.starProjection y⟫ = ⟪y, a i⟫ := by
        rw [← Submodule.inner_starProjection_left_eq_right,
          (Submodule.starProjection_eq_self_iff).2 hai, real_inner_comm]
      rw [hL2, this, Real.norm_eq_abs]
      exact Real.abs_le_sqrt <| (single_le_sum (f := fun j ↦ ⟪y, a j⟫ ^ 2)
        (fun _ _ ↦ sq_nonneg _) i.property).trans (le_add_of_nonneg_left (sq_nonneg _))
  calc ‖K.starProjection y‖ ^ 2 ≤ ((C₀ : ℝ) * √q) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hy.trans (by gcongr)) 2
    _ = (C₀ : ℝ) ^ 2 * q := by rw [mul_pow, Real.sq_sqrt hq]

/-- The span of `W` and of the vectors `a i` with `x₀.2 i > 0`. -/
private def critSpan : Submodule ℝ E :=
  W ⊔ Submodule.span ℝ (a '' ↑(T.filter fun i ↦ 0 < x₀.2 i))

variable {W ν a T x₀}

omit [FiniteDimensional ℝ E] in
private theorem mem_critSpan {i : ι} (hi : i ∈ T) (h : 0 < x₀.2 i) : a i ∈ critSpan W a T x₀ :=
  le_sup_right (α := Submodule ℝ E) (Submodule.subset_span ⟨i, by simp [hi, h], rfl⟩)

private theorem resid_mem_orthogonal_critSpan (hW : W.starProjection (resid ν a T x₀) = 0)
    (hT : ∀ i ∈ T, x₀.2 i * ⟪resid ν a T x₀, a i⟫ = 0) :
    resid ν a T x₀ ∈ (critSpan W a T x₀)ᗮ :=
  mem_orthogonal_sup_span ((Submodule.starProjection_apply_eq_zero_iff W).1 hW) fun i hi ↦ by
    rw [Finset.mem_filter] at hi
    exact (mul_eq_zero.1 (hT i hi.1)).resolve_left hi.2.ne'

private theorem slope_eq_zero (hW : W.starProjection (resid ν a T x₀) = 0)
    (hT : ∀ i ∈ T, x₀.2 i * ⟪resid ν a T x₀, a i⟫ = 0) : slope W ν a T x₀ = 0 := by
  unfold slope
  rw [hW, norm_zero, zero_pow two_ne_zero, zero_add]
  exact sum_eq_zero fun i hi ↦ by rw [sq, ← mul_assoc, hT i hi, zero_mul]

private theorem tendsto_slope (hW : W.starProjection (resid ν a T x₀) = 0)
    (hT : ∀ i ∈ T, x₀.2 i * ⟪resid ν a T x₀, a i⟫ = 0) :
    Tendsto (slope W ν a T) (𝓝[feasible W T] x₀) (𝓝 0) := by
  rw [← slope_eq_zero hW hT]
  exact ((continuous_slope W ν a T).tendsto x₀).mono_left nhdsWithin_le_nhds

omit [FiniteDimensional ℝ E] in
private theorem tendsto_snd_apply (i : ι) :
    Tendsto (fun x : E × (ι → ℝ) ↦ x.2 i) (𝓝[feasible W T] x₀) (𝓝 (x₀.2 i)) :=
  (((continuous_apply i).comp continuous_snd).tendsto x₀).mono_left nhdsWithin_le_nhds

/-- A coefficient whose weight is not orthogonal to the critical residual is `O(slope)`. -/
private theorem isBigO_snd_slope {i : ι} (hi : i ∈ T) (hc : ⟪resid ν a T x₀, a i⟫ ≠ 0) :
    (fun x ↦ x.2 i) =O[𝓝[feasible W T] x₀] slope W ν a T := by
  set c := ⟪resid ν a T x₀, a i⟫
  have hlim : Tendsto (fun x ↦ ⟪resid ν a T x, a i⟫ ^ 2) (𝓝[feasible W T] x₀) (𝓝 (c ^ 2)) :=
    ((((continuous_resid ν a T).inner continuous_const).pow 2).tendsto x₀).mono_left
      nhdsWithin_le_nhds
  have hc2 : 0 < c ^ 2 := by positivity
  refine IsBigO.of_bound (2 / c ^ 2) ?_
  filter_upwards [hlim.eventually_const_lt (half_lt_self hc2), self_mem_nhdsWithin] with x hx hxS
  have h1 := mul_inner_sq_le_slope W ν a hxS.2 hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hxS.2 i hi),
    abs_of_nonneg (slope_nonneg W ν a hxS.2), div_mul_eq_mul_div, le_div_iff₀ hc2]
  nlinarith [mul_le_mul_of_nonneg_left hx.le (hxS.2 i hi)]

/-- The component of the displacement of the residual along `critSpan` is `O(slope)`. -/
private theorem isBigO_sq_norm_starProjection_critSpan
    (hW : W.starProjection (resid ν a T x₀) = 0)
    (hT : ∀ i ∈ T, x₀.2 i * ⟪resid ν a T x₀, a i⟫ = 0) :
    (fun x ↦ ‖(critSpan W a T x₀).starProjection (resid ν a T x - resid ν a T x₀)‖ ^ 2)
      =O[𝓝[feasible W T] x₀] slope W ν a T := by
  obtain ⟨C, hC⟩ := exists_sq_norm_starProjection_le W a (T.filter fun i ↦ 0 < x₀.2 i)
  have h0 : (critSpan W a T x₀).starProjection (resid ν a T x₀) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 (resid_mem_orthogonal_critSpan hW hT)
  have hq : (fun x ↦ ‖W.starProjection (resid ν a T x)‖ ^ 2 +
      ∑ i ∈ T.filter (fun i ↦ 0 < x₀.2 i), ⟪resid ν a T x, a i⟫ ^ 2)
        =O[𝓝[feasible W T] x₀] slope W ν a T := by
    refine IsBigO.add (IsBigO.of_bound' ?_) (IsBigO.fun_sum fun i hi ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (slope_nonneg W ν a hx.2)]
      exact sq_norm_starProjection_le_slope W ν a hx.2
    · rw [Finset.mem_filter] at hi
      refine IsBigO.of_bound (2 / x₀.2 i) ?_
      filter_upwards [(tendsto_snd_apply i).eventually_const_lt (half_lt_self hi.2),
        self_mem_nhdsWithin] with x hx hxS
      have h1 := mul_inner_sq_le_slope W ν a hxS.2 hi.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (slope_nonneg W ν a hxS.2), div_mul_eq_mul_div, le_div_iff₀ hi.2]
      nlinarith [mul_le_mul_of_nonneg_right hx.le (sq_nonneg ⟪resid ν a T x, a i⟫)]
  refine IsBigO.trans (IsBigO.of_bound C (Eventually.of_forall fun x ↦ ?_)) hq
  rw [map_sub, h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))]
  exact hC _

/-- Off `critSpan`, the displacement of the residual is the combination of the projected weights
with the coefficients `x.2 i`, split along the indices where the critical coefficient and the
critical pairing both vanish, and the others. -/
private theorem orthogonal_starProjection_resid_sub (hx₀ : x₀ ∈ feasible W T) {x : E × (ι → ℝ)}
    (hx : x ∈ feasible W T) :
    (critSpan W a T x₀)ᗮ.starProjection (resid ν a T x - resid ν a T x₀) =
      ∑ i ∈ T.filter (fun i ↦ x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0),
          x.2 i • (critSpan W a T x₀)ᗮ.starProjection (a i) +
        ∑ i ∈ T.filter (fun i ↦ ¬(x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0)),
          x.2 i • (critSpan W a T x₀)ᗮ.starProjection (a i) := by
  have h1 : x.1 - x₀.1 ∈ critSpan W a T x₀ :=
    le_sup_left (α := Submodule ℝ E) (W.sub_mem hx.1 hx₀.1)
  rw [sum_filter_add_sum_filter_not, resid_sub_resid, map_add, map_sum,
    Submodule.starProjection_orthogonal_apply_eq_zero h1, zero_add]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [map_smul, sub_smul]
  rcases (hx₀.2 i hi).lt_or_eq with h | h
  · rw [Submodule.starProjection_orthogonal_apply_eq_zero (mem_critSpan hi h)]; simp
  · simp [← h]

/-- The part of the displacement off `critSpan` along indices with a nonzero critical pairing is
`O(slope)`. -/
private theorem isBigO_sum_not_slope (hx₀ : x₀ ∈ feasible W T) :
    (fun x : E × (ι → ℝ) ↦ ∑ i ∈ T.filter (fun i ↦ ¬(x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0)),
        x.2 i • (critSpan W a T x₀)ᗮ.starProjection (a i))
      =O[𝓝[feasible W T] x₀] slope W ν a T := by
  refine IsBigO.fun_sum fun i hi ↦ ?_
  rw [Finset.mem_filter, not_and_or] at hi
  by_cases hc : ⟪resid ν a T x₀, a i⟫ = 0
  · have h : 0 < x₀.2 i := by
      rcases hi.2 with h | h
      · exact lt_of_le_of_ne (hx₀.2 i hi.1) (Ne.symm h)
      · exact absurd hc h
    simp only [Submodule.starProjection_orthogonal_apply_eq_zero (mem_critSpan hi.1 h), smul_zero]
    exact isBigO_zero _ _
  · refine IsBigO.trans (isBigO_of_le _ fun x ↦ ?_)
      ((isBigO_snd_slope hi.1 hc).const_mul_left ‖(critSpan W a T x₀)ᗮ.starProjection (a i)‖)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm, mul_comm]

/-- On the indices where the critical coefficient and pairing both vanish, the pairing of the
residual with a weight splits into the pairings of the three parts of the displacement. -/
private theorem inner_resid_eq (hx₀ : x₀ ∈ feasible W T) {x : E × (ι → ℝ)}
    (hx : x ∈ feasible W T) {i : ι} (hi : ⟪resid ν a T x₀, a i⟫ = 0) :
    ⟪resid ν a T x, a i⟫ =
      ⟪(critSpan W a T x₀).starProjection (resid ν a T x - resid ν a T x₀), a i⟫ +
        ⟪∑ j ∈ T.filter (fun j ↦ x₀.2 j = 0 ∧ ⟪resid ν a T x₀, a j⟫ = 0),
          x.2 j • (critSpan W a T x₀)ᗮ.starProjection (a j),
          (critSpan W a T x₀)ᗮ.starProjection (a i)⟫ +
        ⟪∑ j ∈ T.filter (fun j ↦ ¬(x₀.2 j = 0 ∧ ⟪resid ν a T x₀, a j⟫ = 0)),
          x.2 j • (critSpan W a T x₀)ᗮ.starProjection (a j),
          (critSpan W a T x₀)ᗮ.starProjection (a i)⟫ := by
  set K := critSpan W a T x₀
  set δ := resid ν a T x - resid ν a T x₀
  have hb : ⟪Kᗮ.starProjection δ, a i⟫ = ⟪Kᗮ.starProjection δ, Kᗮ.starProjection (a i)⟫ := by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  rw [add_assoc, ← inner_add_left, ← orthogonal_starProjection_resid_sub hx₀ hx, ← hb,
    ← inner_add_left, Submodule.starProjection_add_starProjection_orthogonal,
    ← zero_add ⟪δ, a i⟫, ← hi, ← inner_add_left, add_sub_cancel]

/-- The part of the displacement off `critSpan` along the indices where the critical coefficient
and pairing both vanish has cube `O(slope)`, by the cone inequality for the projected weights. -/
private theorem isBigO_norm_sum_zero_pow_three (hx₀ : x₀ ∈ feasible W T)
    (hW : W.starProjection (resid ν a T x₀) = 0)
    (hT : ∀ i ∈ T, x₀.2 i * ⟪resid ν a T x₀, a i⟫ = 0)
    (hcone : ConeIneq (T.filter fun i ↦ x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0)
      fun i ↦ (critSpan W a T x₀)ᗮ.starProjection (a i)) :
    (fun x : E × (ι → ℝ) ↦ ‖∑ i ∈ T.filter (fun i ↦ x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0),
        x.2 i • (critSpan W a T x₀)ᗮ.starProjection (a i)‖ ^ 3)
      =O[𝓝[feasible W T] x₀] slope W ν a T := by
  obtain ⟨c, hc, hcone⟩ := hcone
  have hl := tendsto_slope hW hT
  have hr : (fun x ↦ ‖∑ i ∈ T.filter (fun i ↦ ¬(x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0)),
      x.2 i • (critSpan W a T x₀)ᗮ.starProjection (a i)‖ ^ 2)
        =O[𝓝[feasible W T] x₀] slope W ν a T :=
    ((isBigO_sum_not_slope hx₀).norm_left.pow 2).trans (isBigO_pow_self hl one_le_two)
  have hsum := IsBigO.fun_sum (l := 𝓝[feasible W T] x₀) (g := slope W ν a T)
    (A := fun i (x : E × (ι → ℝ)) ↦ x.2 i * ⟪∑ j ∈ T.filter
      (fun j ↦ x₀.2 j = 0 ∧ ⟪resid ν a T x₀, a j⟫ = 0), x.2 j • (critSpan W a T x₀)ᗮ.starProjection
        (a j), (critSpan W a T x₀)ᗮ.starProjection (a i)⟫ ^ 2)
    (s := T.filter fun i ↦ x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0) fun i hi ↦ by
    have hiZ := Finset.mem_filter.1 hi
    refine IsBigO.trans (IsBigO.of_bound' ?_) ((((isBigO_refl _ _).const_mul_left 3).add
      ((isBigO_sq_norm_starProjection_critSpan hW hT).const_mul_left (3 * ‖a i‖ ^ 2))).add
      (hr.const_mul_left (3 * ‖(critSpan W a T x₀)ᗮ.starProjection (a i)‖ ^ 2)))
    filter_upwards [self_mem_nhdsWithin, (tendsto_snd_apply i).eventually_lt_const
      (by rw [hiZ.2.1]; exact one_pos : x₀.2 i < 1)] with x hx hx1
    have h0 : 0 ≤ x.2 i := hx.2 i hiZ.1
    rw [Real.norm_of_nonneg (mul_nonneg h0 (sq_nonneg _)), Real.norm_of_nonneg
      (add_nonneg (add_nonneg (mul_nonneg zero_le_three (slope_nonneg W ν a hx.2))
        (by positivity)) (by positivity))]
    refine (mul_sq_le_of_eq_add h0 hx1.le (inner_resid_eq hx₀ hx hiZ.2.2)
      (mul_inner_sq_le_slope W ν a hx.2 hiZ.1) (inner_sq_le_norm_sq_mul _ _)
      (inner_sq_le_norm_sq_mul _ _)).trans_eq ?_
    ring
  refine IsBigO.trans (IsBigO.of_bound c⁻¹ ?_) hsum
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sum_nonneg fun i hi ↦
    mul_nonneg (hx.2 i (Finset.mem_filter.1 hi).1) (sq_nonneg _)), le_inv_mul_iff₀ hc]
  exact hcone x.2 fun i hi ↦ hx.2 i (Finset.mem_filter.1 hi).1

/-- The displacement of the residual has cube `O(slope)`. -/
private theorem isBigO_norm_resid_sub_pow_three (hx₀ : x₀ ∈ feasible W T)
    (hW : W.starProjection (resid ν a T x₀) = 0)
    (hT : ∀ i ∈ T, x₀.2 i * ⟪resid ν a T x₀, a i⟫ = 0)
    (hcone : ConeIneq (T.filter fun i ↦ x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0)
      fun i ↦ (critSpan W a T x₀)ᗮ.starProjection (a i)) :
    (fun x ↦ ‖resid ν a T x - resid ν a T x₀‖ ^ 3) =O[𝓝[feasible W T] x₀] slope W ν a T := by
  have hl := tendsto_slope hW hT
  have hδ : Tendsto (fun x ↦ resid ν a T x - resid ν a T x₀) (𝓝[feasible W T] x₀) (𝓝 0) := by
    rw [← sub_self (resid ν a T x₀)]
    exact (((continuous_resid ν a T).sub continuous_const).tendsto x₀).mono_left
      nhdsWithin_le_nhds
  have hP3 : (fun x ↦ ‖(critSpan W a T x₀).starProjection (resid ν a T x - resid ν a T x₀)‖ ^ 3)
      =O[𝓝[feasible W T] x₀] slope W ν a T := by
    refine IsBigO.trans (IsBigO.of_bound' ?_) (isBigO_sq_norm_starProjection_critSpan hW hT)
    filter_upwards [hδ.norm.eventually (ge_mem_nhds (by simp : ‖(0 : E)‖ < 1))] with x hx
    rw [norm_pow, norm_pow, norm_norm]
    exact pow_le_pow_of_le_one (norm_nonneg _)
      ((Submodule.norm_starProjection_apply_le _ _).trans hx) (by norm_num)
  have hr := ((isBigO_sum_not_slope hx₀).norm_left.pow 3).trans
    (isBigO_pow_self hl (by norm_num : 1 ≤ 3))
  refine IsBigO.trans (IsBigO.of_bound' ?_) (((hP3.const_mul_left 4).add
    ((isBigO_norm_sum_zero_pow_three hx₀ hW hT hcone).const_mul_left 16)).add
      (hr.const_mul_left 16))
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hdec := Submodule.starProjection_add_starProjection_orthogonal (K := critSpan W a T x₀)
    (resid ν a T x - resid ν a T x₀)
  rw [orthogonal_starProjection_resid_sub hx₀ hx] at hdec
  have hn : ‖resid ν a T x - resid ν a T x₀‖ ≤
      ‖(critSpan W a T x₀).starProjection (resid ν a T x - resid ν a T x₀)‖ +
        (‖∑ i ∈ T.filter (fun i ↦ x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0),
          x.2 i • (critSpan W a T x₀)ᗮ.starProjection (a i)‖ +
        ‖∑ i ∈ T.filter (fun i ↦ ¬(x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0)),
          x.2 i • (critSpan W a T x₀)ᗮ.starProjection (a i)‖) := by
    conv_lhs => rw [← hdec]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  set p := ‖(critSpan W a T x₀).starProjection (resid ν a T x - resid ν a T x₀)‖
  set q := ‖∑ i ∈ T.filter (fun i ↦ x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0),
    x.2 i • (critSpan W a T x₀)ᗮ.starProjection (a i)‖
  set r := ‖∑ i ∈ T.filter (fun i ↦ ¬(x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0)),
    x.2 i • (critSpan W a T x₀)ᗮ.starProjection (a i)‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hr' : 0 ≤ r := norm_nonneg _
  rw [norm_pow, norm_norm, Real.norm_of_nonneg (by positivity)]
  calc ‖resid ν a T x - resid ν a T x₀‖ ^ 3 ≤ (p + (q + r)) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 3
    _ ≤ 4 * (p ^ 3 + (q + r) ^ 3) := (add_pow_le hp (add_nonneg hq hr') 3).trans_eq (by norm_num)
    _ ≤ 4 * (p ^ 3 + 4 * (q ^ 3 + r ^ 3)) := by
        gcongr; exact (add_pow_le hq hr' 3).trans_eq (by norm_num)
    _ = 4 * p ^ 3 + 16 * q ^ 3 + 16 * r ^ 3 := by ring

/-- **The local estimate at a critical point.** At a critical point `x₀` of the slope, where the
projection of the residual to `W` and every product `x₀.2 i * ⟪u₀, a i⟫` vanish, the cube of the
change of `‖u‖²` is `O(slope²)`, provided the cone inequality holds for the projected weights on
the indices where `x₀.2 i` and `⟪u₀, a i⟫` both vanish. -/
private theorem isBigO_abs_sub_pow_three_of_crit (hx₀ : x₀ ∈ feasible W T)
    (hW : W.starProjection (resid ν a T x₀) = 0)
    (hT : ∀ i ∈ T, x₀.2 i * ⟪resid ν a T x₀, a i⟫ = 0)
    (hcone : ConeIneq (T.filter fun i ↦ x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0)
      fun i ↦ (critSpan W a T x₀)ᗮ.starProjection (a i)) :
    (fun x ↦ |‖resid ν a T x‖ ^ 2 - ‖resid ν a T x₀‖ ^ 2| ^ 3)
      =O[𝓝[feasible W T] x₀] fun x ↦ slope W ν a T x ^ 2 := by
  have hl := tendsto_slope hW hT
  have hlin : (fun x : E × (ι → ℝ) ↦ ∑ i ∈ T, x.2 i * ⟪resid ν a T x₀, a i⟫)
      =O[𝓝[feasible W T] x₀] slope W ν a T := by
    refine IsBigO.fun_sum fun i hi ↦ ?_
    by_cases hc : ⟪resid ν a T x₀, a i⟫ = 0
    · simp only [hc, mul_zero]
      exact isBigO_zero _ _
    · simpa only [mul_comm] using (isBigO_snd_slope hi hc).const_mul_left ⟪resid ν a T x₀, a i⟫
  have h3 : (fun x ↦ slope W ν a T x ^ 3) =O[𝓝[feasible W T] x₀]
      fun x ↦ slope W ν a T x ^ 2 := by
    exact ((isBigO_refl (fun x ↦ slope W ν a T x ^ 2) _).mul (hl.isBigO_one ℝ)).congr
      (fun x ↦ by ring) fun x ↦ mul_one _
  have hA := ((hlin.const_mul_left 2).norm_left.pow 3).trans h3
  have hB := (isBigO_norm_resid_sub_pow_three hx₀ hW hT hcone).pow 2
  refine IsBigO.trans (IsBigO.of_bound' ?_) ((hA.add hB).const_mul_left 4)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hu₀ : resid ν a T x₀ ∈ Wᗮ := (Submodule.starProjection_apply_eq_zero_iff W).1 hW
  have hinner : ⟪resid ν a T x₀, resid ν a T x - resid ν a T x₀⟫ =
      ∑ i ∈ T, x.2 i * ⟪resid ν a T x₀, a i⟫ := by
    rw [resid_sub_resid, inner_add_right,
      Submodule.inner_left_of_mem_orthogonal (W.sub_mem hx.1 hx₀.1) hu₀, zero_add, inner_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [inner_smul_right, sub_mul, hT i hi, sub_zero]
  have key : ‖resid ν a T x‖ ^ 2 - ‖resid ν a T x₀‖ ^ 2 =
      2 * ∑ i ∈ T, x.2 i * ⟪resid ν a T x₀, a i⟫ + ‖resid ν a T x - resid ν a T x₀‖ ^ 2 := by
    rw [← hinner, ← add_sub_cancel (resid ν a T x₀) (resid ν a T x), norm_add_sq_real,
      add_sub_cancel_left]
    ring
  set A := |2 * ∑ i ∈ T, x.2 i * ⟪resid ν a T x₀, a i⟫|
  set B := ‖resid ν a T x - resid ν a T x₀‖
  have hAB : |‖resid ν a T x‖ ^ 2 - ‖resid ν a T x₀‖ ^ 2| ≤ A + B ^ 2 := by
    rw [key]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg B)])
  rw [norm_pow, Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs]
  calc |‖resid ν a T x‖ ^ 2 - ‖resid ν a T x₀‖ ^ 2| ^ 3 ≤ (A + B ^ 2) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hAB 3
    _ ≤ 4 * (A ^ 3 + (B ^ 2) ^ 3) :=
        (add_pow_le (abs_nonneg _) (sq_nonneg B) 3).trans_eq (by norm_num)
    _ = 4 * (|2 * ∑ i ∈ T, x.2 i * ⟪resid ν a T x₀, a i⟫| ^ 3 + (B ^ 3) ^ 2) := by ring

/-- **The local estimate.** At every feasible point `x₀`, the cube of the change of `‖u‖²` is
`O(slope²)`, provided the cone inequality holds for the projected weights on the indices where
`x₀.2 i` and `⟪u₀, a i⟫` both vanish. -/
private theorem isBigO_abs_sub_pow_three (hx₀ : x₀ ∈ feasible W T)
    (hcone : ConeIneq (T.filter fun i ↦ x₀.2 i = 0 ∧ ⟪resid ν a T x₀, a i⟫ = 0)
      fun i ↦ (critSpan W a T x₀)ᗮ.starProjection (a i)) :
    (fun x ↦ |‖resid ν a T x‖ ^ 2 - ‖resid ν a T x₀‖ ^ 2| ^ 3)
      =O[𝓝[feasible W T] x₀] fun x ↦ slope W ν a T x ^ 2 := by
  rcases (slope_nonneg W ν a hx₀.2).lt_or_eq with h | h
  · -- Away from the critical set the slope is bounded below.
    have hf : Tendsto (fun x ↦ |‖resid ν a T x‖ ^ 2 - ‖resid ν a T x₀‖ ^ 2| ^ 3)
        (𝓝[feasible W T] x₀) (𝓝 0) := by
      have : Continuous fun x ↦ |‖resid ν a T x‖ ^ 2 - ‖resid ν a T x₀‖ ^ 2| ^ 3 :=
        ((((continuous_resid ν a T).norm.pow 2).sub continuous_const).abs).pow 3
      simpa using (this.tendsto x₀).mono_left nhdsWithin_le_nhds
    have hs := (((continuous_slope W ν a T).tendsto x₀).mono_left
      (nhdsWithin_le_nhds (s := feasible W T))).eventually_const_lt (half_lt_self h)
    refine IsBigO.of_bound ((slope W ν a T x₀ / 2) ^ 2)⁻¹ ?_
    filter_upwards [hf.eventually (Metric.closedBall_mem_nhds 0 one_pos), hs] with x hx hsx
    rw [dist_zero_right] at hx
    rw [Real.norm_of_nonneg (sq_nonneg (slope W ν a T x)), le_inv_mul_iff₀ (by positivity)]
    calc (slope W ν a T x₀ / 2) ^ 2 * ‖|‖resid ν a T x‖ ^ 2 - ‖resid ν a T x₀‖ ^ 2| ^ 3‖
        ≤ (slope W ν a T x₀ / 2) ^ 2 * 1 := by gcongr
      _ ≤ slope W ν a T x ^ 2 := by
        rw [mul_one]; exact pow_le_pow_left₀ (half_pos h).le hsx.le 2
  · -- At a critical point both parts of the slope vanish.
    have hsum := h.symm
    unfold slope at hsum
    have hnn : 0 ≤ ∑ i ∈ T, x₀.2 i * ⟪resid ν a T x₀, a i⟫ ^ 2 :=
      sum_nonneg fun i hi ↦ mul_nonneg (hx₀.2 i hi) (sq_nonneg _)
    have hW : W.starProjection (resid ν a T x₀) = 0 := by
      have : ‖W.starProjection (resid ν a T x₀)‖ ^ 2 = 0 := by
        linarith [sq_nonneg (‖W.starProjection (resid ν a T x₀)‖)]
      simpa using this
    have hT : ∀ i ∈ T, x₀.2 i * ⟪resid ν a T x₀, a i⟫ = 0 := by
      have h0 := (sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg (hx₀.2 i hi) (sq_nonneg _)).1
        (by linarith [sq_nonneg (‖W.starProjection (resid ν a T x₀)‖)])
      intro i hi
      rcases mul_eq_zero.1 (h0 i hi) with h1 | h1
      · rw [h1, zero_mul]
      · rw [pow_eq_zero_iff two_ne_zero |>.1 h1, mul_zero]
    exact isBigO_abs_sub_pow_three_of_crit hx₀ hW hT hcone

end Local

/-! ### Proof of the cone inequality -/

section Cone

/-- The standard simplex on the coordinates in `T`. -/
private def simplexOn (T : Finset ι) : Set (ι → ℝ) :=
  {s | (∀ i, 0 ≤ s i) ∧ (∀ i ∉ T, s i = 0) ∧ ∑ i ∈ T, s i = 1}

private theorem isCompact_simplexOn (T : Finset ι) : IsCompact (simplexOn T) := by
  have hclosed : IsClosed (simplexOn T) := by
    simp only [simplexOn, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply i) continuous_const).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const))
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hclosed ?_
  rintro s ⟨h0, hT, h1⟩ i -
  refine ⟨h0 i, ?_⟩
  by_cases hi : i ∈ T
  · exact h1 ▸ single_le_sum (fun j _ ↦ h0 j) hi
  · rw [hT i hi]; exact zero_le_one

variable [FiniteDimensional ℝ E]

/-- Near a point of the simplex where `∑ sᵢ aᵢ` vanishes, the cone inequality holds, granted it
for proper subsets: the local estimate applies, with `W = ⊥` and `ν = 0`. -/
private theorem exists_coneIneq_nhdsWithin_of_sum_smul_eq_zero {T : Finset ι}
    (ih : ∀ T' ⊂ T, ∀ b : ι → E, ConeIneq T' b) (a : ι → E) {s₀ : ι → ℝ}
    (hs₀ : s₀ ∈ simplexOn T) (hg : ∑ i ∈ T, s₀ i • a i = 0) :
    ∃ t ∈ 𝓝[simplexOn T] s₀, ∃ c > 0, ∀ s ∈ t,
      c * ‖∑ i ∈ T, s i • a i‖ ^ 3 ≤ ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ ^ 2 := by
  classical
  have hres (s : ι → ℝ) : resid (0 : E) a T ((0 : E), s) = ∑ i ∈ T, s i • a i := by
    simp [resid]
  have hZ : (T.filter fun i ↦ s₀ i = 0 ∧ ⟪resid (0 : E) a T ((0 : E), s₀), a i⟫ = 0) ⊂ T := by
    refine Finset.filter_ssubset.2 ?_
    by_contra! hall
    have h1 := hs₀.2.2
    rw [sum_eq_zero fun i hi ↦ (hall i hi).1] at h1
    exact zero_ne_one h1
  have hx₀ : ((0 : E), s₀) ∈ feasible (⊥ : Submodule ℝ E) T :=
    ⟨Submodule.zero_mem _, fun i _ ↦ hs₀.1 i⟩
  have hmap : Tendsto (fun s : ι → ℝ ↦ ((0 : E), s)) (𝓝[simplexOn T] s₀)
      (𝓝[feasible (⊥ : Submodule ℝ E) T] ((0 : E), s₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.prodMk continuous_id).tendsto s₀).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs ↦
        ⟨Submodule.zero_mem _, fun i _ ↦ hs.1 i⟩⟩
  obtain ⟨C, hC, hCb⟩ := ((isBigO_abs_sub_pow_three hx₀ (ih _ hZ _)).comp_tendsto hmap).exists_pos
  refine ⟨_, inter_mem hCb.bound self_mem_nhdsWithin, (C + 1)⁻¹, by positivity,
    fun s ⟨hs, hsT⟩ ↦ ?_⟩
  have hQ : 0 ≤ ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (hsT.1 i) (sq_nonneg _)
  simp only [Set.mem_ofPred_eq, Function.comp_apply, slope, hres, hg, norm_zero,
    Submodule.starProjection_bot, zero_apply, zero_pow two_ne_zero, sub_zero, zero_add] at hs
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hs
  rw [inv_mul_le_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (‖∑ i ∈ T, s i • a i‖ ^ 3) ^ 2 = (‖∑ i ∈ T, s i • a i‖ ^ 2) ^ 3 := by ring
    _ ≤ C * (∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ ^ 2) ^ 2 := hs
    _ ≤ ((C + 1) * ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ ^ 2) ^ 2 := by
      rw [mul_pow]; gcongr; nlinarith

omit [FiniteDimensional ℝ E] in
/-- Near a point of the simplex where `∑ sᵢ aᵢ` does not vanish, the cone inequality holds, since
its right side is bounded below there. -/
private theorem exists_coneIneq_nhdsWithin_of_sum_smul_ne_zero {T : Finset ι} (a : ι → E)
    {s₀ : ι → ℝ} (hs₀ : s₀ ∈ simplexOn T) (hg : ∑ i ∈ T, s₀ i • a i ≠ 0) :
    ∃ t ∈ 𝓝[simplexOn T] s₀, ∃ c > 0, ∀ s ∈ t,
      c * ‖∑ i ∈ T, s i • a i‖ ^ 3 ≤ ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ ^ 2 := by
  have hcg : Continuous fun s : ι → ℝ ↦ ∑ i ∈ T, s i • a i :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hcQ : Continuous fun s : ι → ℝ ↦ ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ ^ 2 :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul ((hcg.inner continuous_const).pow 2)
  have hQ0 : 0 < ∑ i ∈ T, s₀ i * ⟪∑ j ∈ T, s₀ j • a j, a i⟫ ^ 2 :=
    lt_of_le_of_ne (sum_nonneg fun i _ ↦ mul_nonneg (hs₀.1 i) (sq_nonneg _))
      fun h ↦ hg (sum_smul_eq_zero_of_sum_eq_zero (fun i _ ↦ hs₀.1 i) h.symm)
  have h1 := (hcQ.tendsto s₀).eventually_const_lt (half_lt_self hQ0)
  have h2 := ((hcg.norm.pow 3).tendsto s₀).eventually_lt_const
    (lt_add_one (‖∑ i ∈ T, s₀ i • a i‖ ^ 3))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (h1.and h2),
    (∑ i ∈ T, s₀ i * ⟪∑ j ∈ T, s₀ j • a j, a i⟫ ^ 2) / 2 / (‖∑ i ∈ T, s₀ i • a i‖ ^ 3 + 1),
    by positivity, fun s ⟨hs1, hs2⟩ ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc (∑ i ∈ T, s₀ i * ⟪∑ j ∈ T, s₀ j • a j, a i⟫ ^ 2) / 2 * ‖∑ i ∈ T, s i • a i‖ ^ 3
      ≤ (∑ i ∈ T, s₀ i * ⟪∑ j ∈ T, s₀ j • a j, a i⟫ ^ 2) / 2 *
        (‖∑ i ∈ T, s₀ i • a i‖ ^ 3 + 1) := by gcongr; exact hs2.le
    _ ≤ _ := by gcongr

/-- The cone inequality holds for every finite family of vectors in a finite-dimensional space. -/
private theorem coneIneq (T : Finset ι) (a : ι → E) : ConeIneq T a := by
  classical
  induction T using Finset.strongInduction generalizing a with
  | H T ih =>
  obtain ⟨c, hc, hcs⟩ : ∃ c > 0, ∀ s ∈ simplexOn T,
      c * ‖∑ i ∈ T, s i • a i‖ ^ 3 ≤ ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ ^ 2 := by
    refine (isCompact_simplexOn T).induction_on (p := fun U ↦ ∃ c > 0, ∀ s ∈ U,
      c * ‖∑ i ∈ T, s i • a i‖ ^ 3 ≤ ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ ^ 2)
      ⟨1, one_pos, fun _ h ↦ h.elim⟩ (fun U V hUV ⟨c, hc, h⟩ ↦ ⟨c, hc, fun s hs ↦ h s (hUV hs)⟩)
      (fun U V ⟨c, hc, h⟩ ⟨d, hd, h'⟩ ↦ ⟨min c d, lt_min hc hd, fun s hs ↦ ?_⟩) fun s hs ↦ ?_
    · rcases hs with hs | hs
      · exact (mul_le_mul_of_nonneg_right (min_le_left c d) (by positivity)).trans (h s hs)
      · exact (mul_le_mul_of_nonneg_right (min_le_right c d) (by positivity)).trans (h' s hs)
    · by_cases hg : ∑ i ∈ T, s i • a i = 0
      · exact exists_coneIneq_nhdsWithin_of_sum_smul_eq_zero ih a hs hg
      · exact exists_coneIneq_nhdsWithin_of_sum_smul_ne_zero a hs hg
  refine ⟨c, hc, fun s hs ↦ ?_⟩
  rcases (sum_nonneg hs : 0 ≤ ∑ i ∈ T, s i).lt_or_eq with hl | hl
  · -- Rescale `s` into the simplex; both sides are homogeneous of degree three.
    set lam := ∑ i ∈ T, s i
    let s' : ι → ℝ := fun i ↦ if i ∈ T then lam⁻¹ * s i else 0
    have hs' : s' ∈ simplexOn T := by
      refine ⟨fun i ↦ ?_, fun i hi ↦ by simp [s', hi], ?_⟩
      · by_cases hi : i ∈ T
        · simpa [s', hi] using mul_nonneg (inv_nonneg.2 hl.le) (hs i hi)
        · simp [s', hi]
      · rw [sum_congr rfl (g := fun i ↦ lam⁻¹ * s i) fun i hi ↦ by simp [s', hi], ← mul_sum,
          inv_mul_cancel₀ hl.ne']
    have hg' : ∑ i ∈ T, s' i • a i = lam⁻¹ • ∑ i ∈ T, s i • a i := by
      rw [smul_sum]
      exact sum_congr rfl fun i hi ↦ by simp [s', hi, mul_smul]
    have hQ' : ∑ i ∈ T, s' i * ⟪∑ j ∈ T, s' j • a j, a i⟫ ^ 2 =
        lam⁻¹ ^ 3 * ∑ i ∈ T, s i * ⟪∑ j ∈ T, s j • a j, a i⟫ ^ 2 := by
      rw [hg', mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      simp only [s', hi, ite_true, real_inner_smul_left]
      ring
    have h := hcs s' hs'
    rw [hQ', hg', norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hl.le),
      mul_left_comm] at h
    exact le_of_mul_le_mul_left h (by positivity)
  · -- If `s` vanishes on `T`, both sides vanish.
    have h0 : ∀ i ∈ T, s i = 0 := (sum_eq_zero_iff_of_nonneg hs).1 hl.symm
    rw [sum_eq_zero fun i hi ↦ by rw [h0 i hi, zero_smul], norm_zero, zero_pow three_ne_zero,
      mul_zero]
    exact sum_nonneg fun i hi ↦ mul_nonneg (hs i hi) (sq_nonneg _)

end Cone

/-! ### The derivative of the norm square -/

/-- The differential of `p(η, z) = ‖ν + η + ∑ ‖zᵢ‖² wᵢ‖²` at `x`, with residual
`u = ν + η + ∑ ‖zᵢ‖² wᵢ`, takes the value `2 (‖P_W u‖² + 2 ∑ ‖zᵢ‖² ⟪u, wᵢ⟫²)` on the vector
`(P_W u, (⟪u, wᵢ⟫ zᵢ)ᵢ)`. -/
private theorem fderiv_normSq_apply [Fintype ι] (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (ν : E) (w : ι → E) (x : W × (ι → ℂ)) :
    fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x
        (W.orthogonalProjectionOnto (ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i),
          fun i ↦ ⟪ν + x.1 + ∑ j, ‖x.2 j‖ ^ 2 • w j, w i⟫ • x.2 i) =
      2 * (‖W.starProjection (ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i)‖ ^ 2 +
        2 * ∑ i, ‖x.2 i‖ ^ 2 * ⟪ν + x.1 + ∑ j, ‖x.2 j‖ ^ 2 • w j, w i⟫ ^ 2) := by
  have hU : HasFDerivAt (fun y : W × (ι → ℂ) ↦ ν + (y.1 : E) + ∑ i, ‖y.2 i‖ ^ 2 • w i)
      (W.subtypeL.comp (ContinuousLinearMap.fst ℝ W (ι → ℂ)) + ∑ i,
        ((2 • innerSL ℝ (x.2 i)).comp ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.snd ℝ W (ι → ℂ)))).smulRight (w i)) x := by
    have h1 : HasFDerivAt (fun y : W × (ι → ℂ) ↦ (y.1 : E))
        (W.subtypeL.comp (ContinuousLinearMap.fst ℝ W (ι → ℂ))) x :=
      (W.subtypeL.comp (ContinuousLinearMap.fst ℝ W (ι → ℂ))).hasFDerivAt
    have h2 (i : ι) : HasFDerivAt (fun y : W × (ι → ℂ) ↦ ‖y.2 i‖ ^ 2 • w i)
        (((2 • innerSL ℝ (x.2 i)).comp ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.snd ℝ W (ι → ℂ)))).smulRight (w i)) x :=
      (((hasFDerivAt_apply i x.2).comp x hasFDerivAt_snd).norm_sq).smul_const (w i)
    exact (h1.const_add ν).add (HasFDerivAt.fun_sum fun i _ ↦ h2 i)
  rw [hU.norm_sq.fderiv]
  generalize ν + (x.1 : E) + ∑ i, ‖x.2 i‖ ^ 2 • w i = u
  have hPu : ⟪u, W.starProjection u⟫ = ‖W.starProjection u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_add, smul_add,
    Complex.real_smul, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', Submodule.coe_subtypeL, Submodule.subtype_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, coe_innerSL_apply, hPu, nsmul_eq_mul,
    Nat.cast_ofNat, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, Complex.inner, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re, Complex.mul_im, add_zero,
    Complex.conj_im, mul_neg, sub_neg_eq_add, map_sum, map_smul, smul_eq_mul, mul_sum]
  rw [mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The differential of `p(η, z) = ‖ν + η + ∑ ‖zᵢ‖² wᵢ‖²` dominates the slope at
`(η, (‖zᵢ‖²)ᵢ)`: `4 · slope ≤ ‖Dp‖²`. It is tested on the vector `(P_W u, (⟪u, wᵢ⟫ zᵢ)ᵢ)`. -/
private theorem four_mul_slope_le_norm_fderiv_sq [Fintype ι] (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (ν : E) (w : ι → E) (x : W × (ι → ℂ)) :
    4 * slope W ν w univ ((x.1 : E), fun i ↦ ‖x.2 i‖ ^ 2) ≤
      ‖fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x‖ ^ 2 := by
  have hval := fderiv_normSq_apply W ν w x
  set u := ν + (x.1 : E) + ∑ i, ‖x.2 i‖ ^ 2 • w i
  set S := slope W ν w univ ((x.1 : E), fun i ↦ ‖x.2 i‖ ^ 2)
  set L := fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x
  set h : W × (ι → ℂ) := (W.orthogonalProjectionOnto u, fun i ↦ ⟪u, w i⟫ • x.2 i)
  have hS : S = ‖W.starProjection u‖ ^ 2 + ∑ i, ‖x.2 i‖ ^ 2 * ⟪u, w i⟫ ^ 2 := rfl
  have hS0 : 0 ≤ S := slope_nonneg W ν w fun i _ ↦ sq_nonneg _
  have hLh : 2 * S ≤ L h := by
    rw [hval, hS]
    nlinarith [sum_nonneg fun i (_ : i ∈ univ) ↦
      mul_nonneg (sq_nonneg ‖x.2 i‖) (sq_nonneg ⟪u, w i⟫)]
  have hh : ‖h‖ ≤ √S := by
    refine norm_prod_le_iff.2 ⟨Real.le_sqrt_of_sq_le ?_,
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ Real.le_sqrt_of_sq_le ?_⟩
    · rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
      exact hS ▸ le_add_of_nonneg_right (sum_nonneg fun i _ ↦ by positivity)
    · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hS, mul_comm]
      exact (single_le_sum (f := fun j ↦ ‖x.2 j‖ ^ 2 * ⟪u, w j⟫ ^ 2) (fun j _ ↦ by positivity)
        (mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hL : |L h| ≤ ‖L‖ * √S := by
    simpa only [Real.norm_eq_abs] using
      (L.le_opNorm h).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg L))
  have hLh' : 2 * S ≤ ‖L‖ * √S := hLh.trans ((le_abs_self _).trans hL)
  rcases hS0.lt_or_eq with hpos | hzero
  · have hs : 0 < √S := Real.sqrt_pos.2 hpos
    have h2 : 2 * √S ≤ ‖L‖ := by
      rw [← mul_le_mul_iff_of_pos_right hs, mul_assoc, Real.mul_self_sqrt hS0]
      exact hLh'
    nlinarith [Real.sq_sqrt hS0, mul_self_le_mul_self (by positivity) h2]
  · rw [← hzero, mul_zero]
    exact sq_nonneg _

/-! ### Main results -/

/-- **The cone inequality.** For finitely many vectors `a i` of a real inner product space there
is `c > 0` such that `c ‖∑ sᵢ aᵢ‖³ ≤ ∑ sᵢ ⟪∑ sⱼ aⱼ, aᵢ⟫²` for all nonnegative coefficients `s`.
The right side is a quarter of the squared norm of the gradient of `z ↦ ‖∑ ‖zᵢ‖² aᵢ‖²` at a point
with `‖zᵢ‖² = sᵢ`, and `‖∑ sᵢ aᵢ‖²` is its value, so this is Łojasiewicz's gradient inequality with
exponent `3 / 4` at the origin. The exponent `3 / 4` cannot be lowered: for a single vector, both
sides are multiples of `s³`. -/
theorem exists_pos_mul_norm_sum_smul_pow_three_le [Fintype ι] (a : ι → E) :
    ∃ c > 0, ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) →
      c * ‖∑ i, s i • a i‖ ^ 3 ≤ ∑ i, s i * ⟪∑ j, s j • a j, a i⟫ ^ 2 := by
  classical
  -- Work in the finite-dimensional span of the vectors.
  let F := Submodule.span ℝ (Set.range a)
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.finite_range a)
  let b : ι → F := fun i ↦ ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩
  obtain ⟨c, hc, h⟩ := coneIneq univ b
  refine ⟨c, hc, fun s hs ↦ ?_⟩
  have hb : ((∑ i, s i • b i : F) : E) = ∑ i, s i • a i := by simp [b]
  simpa only [← Submodule.norm_coe, Submodule.coe_inner, hb] using h s fun i _ ↦ hs i

/-- **Łojasiewicz's gradient inequality for the norm square of a weight moment map.** Let `W` be
a subspace of a finite-dimensional real inner product space `E`, let `ν ∈ E`, and let `w i ∈ E`
be finitely many weights. The polynomial

`p(η, z) = ‖ν + η + ∑ ‖zᵢ‖² wᵢ‖²`

on `W × ℂ^ι` satisfies, near every point `x₀`, the gradient inequality with exponent `3 / 4`:
`λ |p x - p x₀| ^ 3 ≤ ‖Dp(x)‖ ^ 4` for some `λ > 0`, that is,
`‖Dp(x)‖ ≥ λ' |p x - p x₀| ^ (3 / 4)`. At degenerate critical points the exponent `1 / 2` of a
Morse–Bott point fails, as for `p(z) = |z|⁴` (one weight, `ν = 0`, `W = 0`). -/
theorem exists_mul_abs_sub_pow_three_le_norm_fderiv_pow_four [FiniteDimensional ℝ E] [Fintype ι]
    {W : Submodule ℝ E} (ν : E) (w : ι → E) (x₀ : W × (ι → ℂ)) :
    ∃ lam > 0, ∀ᶠ x in 𝓝 x₀,
      lam * |‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2 - ‖ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i‖ ^ 2| ^ 3
        ≤ ‖fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x‖ ^ 4 := by
  classical
  let π : W × (ι → ℂ) → E × (ι → ℝ) := fun x ↦ ((x.1 : E), fun i ↦ ‖x.2 i‖ ^ 2)
  have hπ : Continuous π := (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_pi fun i ↦ ((continuous_apply i).comp continuous_snd).norm.pow 2)
  have hmap : Tendsto π (𝓝 x₀) (𝓝[feasible W univ] (π x₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hπ.tendsto x₀, Eventually.of_forall fun x ↦
      ⟨x.1.property, fun i _ ↦ sq_nonneg _⟩⟩
  obtain ⟨C, hC, hCb⟩ := ((isBigO_abs_sub_pow_three (W := W) (ν := ν) (a := w) (T := univ)
    (x₀ := π x₀) ⟨x₀.1.property, fun i _ ↦ sq_nonneg _⟩ (coneIneq _ _)).comp_tendsto
      hmap).exists_pos
  refine ⟨16 / C, by positivity, ?_⟩
  filter_upwards [hCb.bound] with x hx
  have hS0 : 0 ≤ slope W ν w univ (π x) := slope_nonneg W ν w fun i _ ↦ sq_nonneg _
  rw [Function.comp_apply, Function.comp_apply, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (sq_nonneg _)] at hx
  calc 16 / C * |‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2 -
        ‖ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i‖ ^ 2| ^ 3
      ≤ 16 / C * (C * slope W ν w univ (π x) ^ 2) := by gcongr; exact hx
    _ = (4 * slope W ν w univ (π x)) ^ 2 := by field_simp; ring
    _ ≤ (‖fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (four_mul_slope_le_norm_fderiv_sq W ν w x) 2
    _ = _ := by ring

end TauCeti
