/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NNNorm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.Seminorm.Net
import TauCeti.Analysis.Normed.Ring.Units

/-!
# Basic facts about bounded operators

A bounded semilinear map with a value of nonzero seminorm has an isometric scalar homomorphism
(`LinearMap.ringHomIsometric_of_bound`). A semilinear map into a normed space with bounded
values vanishes
(`LinearMap.eq_zero_of_forall_norm_apply_le`). For continuous semilinear maps from a seminormed
space to a normed space, zero operator norm forces the map to vanish. The corresponding normed
group structure is available as an explicit construction, including for strong duals of
seminormed spaces. Every right scalar-multiplication map `toSpanSingleton R e` under a bounded
scalar action of a seminormed ring (`ContinuousLinearMap.exists_norm_toSpanSingleton_apply_le`)
admits a uniform linear norm bound.

The squared norm lost under a continuous semilinear map is bounded below by
`(1 - ‖L‖ ^ 2) * ‖x‖ ^ 2` (`ContinuousLinearMap.one_sub_opNorm_sq_mul_norm_sq_le`).

This file also records a shared uniform-bound lemma for continuous semilinear maps between
seminormed spaces, with respect to an isometric scalar homomorphism. It lets an evaluation
`T i (g i)` pass to the limit when the operators `T i` are eventually uniformly bounded, their
values at the limiting argument converge, and the arguments `g i` converge.
In particular, it supplies the common continuity step for
`StronglyContinuousSemigroup.tendsto_realOperator_apply` and
`StronglyContinuousGroup.tendsto_apply`. It holds more generally for additive maps with a
uniform pointwise bound `‖T i x‖ ≤ C * ‖x‖` (`AddMonoidHomClass.tendsto_apply_of_eventually_bound`).
Consequently a strongly continuous family of such maps `T a` sends a continuous function `f` to
the continuous function `a ↦ T a (f a)` (`AddMonoidHomClass.continuousOn_apply_of_bound`,
`AddMonoidHomClass.continuous_apply_of_bound`). The error of a Newton-type step through an
additive map `D` obeys `‖D (x + s - z)‖ ≤ ‖v + D s‖ + ‖v - D (x - z)‖` for every `v`
(`AddMonoidHomClass.norm_apply_add_sub_le`). Continuous semilinear maps over an isometric scalar
homomorphism whose operator norms tend to zero eventually map any bounded set into any
neighbourhood of `0` (`Filter.Tendsto.eventually_clm_mapsTo_of_opNorm_tendsto_zero`), and they
tend to `T₀` in operator norm when `‖T i - T₀‖` is eventually bounded by a function tending to
zero (`ContinuousLinearMap.tendsto_of_norm_sub_le`).

A left inverse `S` of `T` modulo an error term gives the estimate
`‖x‖ ≤ ‖S‖ ‖T x‖ + ‖(S ∘ T - 1) x‖`
(`ContinuousLinearMap.norm_le_opNorm_mul_norm_add_norm_comp_sub_one`). For a real endomorphism
`T` with `‖T‖ ≤ M`, `‖a v + b T v‖² ≤ (1 + M²) (a² + b²) ‖v‖²`
(`ContinuousLinearMap.norm_smul_add_smul_apply_sq_le`), and over `ℝ` or `ℂ` an endomorphism `B`
with `‖B‖ ≤ 1` satisfies `‖v • B f + conj v • f‖ ≤ 2 ‖v‖ ‖f‖`
(`ContinuousLinearMap.norm_smul_apply_add_conj_smul_le`). A real operator `L` satisfies
`‖L (‖x‖⁻¹ • x)‖ ≤ ‖L‖` (`ContinuousLinearMap.norm_apply_inv_norm_smul_le`). The difference of
two compositions obeys the three-term estimate
`‖A' ∘ B' - A ∘ B‖ ≤ ‖A' - A‖ ‖B' - B‖ + ‖A' - A‖ ‖B‖ + ‖A‖ ‖B' - B‖`
(`ContinuousLinearMap.enorm_comp_sub_comp_le` in extended norms,
`ContinuousLinearMap.norm_comp_sub_comp_le` in operator norms). The conjugates `G ∘ K ∘ M` and
`G' ∘ K' ∘ M'`, with `G` a left inverse of `M` and `G'` a right inverse of `M'`, differ by at most a
combination of `‖K - K'‖` and `‖M - M'‖` (`ContinuousLinearMap.norm_comp_comp_sub_comp_comp_le`),
using the triple-composition bound `ContinuousLinearMap.opNorm_comp_comp_le`, which also bounds
the difference of two inverses through the resolvent identity,
`‖f⁻¹ - g⁻¹‖ ≤ ‖f⁻¹‖ ‖g - f‖ ‖g⁻¹‖`
(`ContinuousLinearMap.IsInvertible.norm_inverse_sub_inverse_le`). An operator of the form
`a - b ∘ T ∘ M` changes by at most
`‖a - a'‖ + ‖b - b'‖ ‖T‖ ‖M‖ + ‖b'‖ ‖T - T'‖ ‖M‖ + ‖b'‖ ‖T'‖ ‖M - M'‖`
(`ContinuousLinearMap.norm_sub_comp_comp_sub_le`). Precomposition by an
operator `T`, as a map between spaces of operators, has norm at most `‖T‖`
(`ContinuousLinearMap.norm_precomp_le`), and any multiple of `‖(T - S) ∘ L‖` is small for `S` near
`T` (`ContinuousLinearMap.eventually_mul_norm_sub_comp_lt`). Composing a `K`-Lipschitz family of
operators `g` with an operator `T` of norm at most `β` gives `‖T ∘ (g x - g y)‖ ≤ β K dist x y`
(`LipschitzOnWith.norm_clm_comp_sub_le`). A finite combination `∑ i ∈ s, c i • L i` of operators
with `‖c i‖ ≤ M i` has norm at most `∑ i ∈ s, M i * ‖L i‖`
(`ContinuousLinearMap.norm_sum_smul_le`).

Finally, an operator bounded below is injective
(`ContinuousLinearMap.injective_of_forall_norm_le`), so a lower bound `α ‖x‖ ≤ ‖f x‖` with
`0 < α` gives a trivial kernel (`ContinuousLinearMap.ker_eq_bot_of_forall_mul_norm_le`), its
lower and upper bounds satisfy `1 ≤ ‖f‖ M` on a nontrivial space
(`ContinuousLinearMap.one_le_opNorm_mul_of_forall_norm_le`),
it stays nonzero under a sufficiently small perturbation
(`ContinuousLinearMap.apply_add_ne_zero_of_forall_norm_le`), and it is invertible if it is also
surjective
(`ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le`), with inverse bounded by the
same constant (`ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le`). Conversely, an
invertible operator `A : E →L F` satisfies `‖x‖ ≤ ‖A.inverse‖ ‖A x‖`
(`ContinuousLinearMap.IsInvertible.norm_le_norm_inverse_mul_norm`); an invertible
operator `A` on a normed space cancels against its inverse
(`ContinuousLinearMap.ringInverse_apply_apply`, `ContinuousLinearMap.apply_ringInverse_apply`),
and conversely a lower bound `‖x‖ ≤ M ‖A x‖` bounds the norm of the inverse by `M`
(`ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le`). If `1 - A S` is invertible, then
`x = (1 - A S)⁻¹ (A e)` solves the linear equation `x = A (e + S x)`
(`ContinuousLinearMap.ringInverse_one_sub_comp_apply_eq`) and, on a Banach space, depends
continuously on `A` (`ContinuousLinearMap.continuousAt_ringInverse_one_sub_comp_apply`).
An operator bounded below
is invertible if a sufficiently nearby operator is invertible
(`ContinuousLinearMap.isUnit_of_forall_mul_norm_le_of_norm_sub_lt`). On a Banach space, an
operator bounded below with dense range is bijective
(`ContinuousLinearMap.bijective_of_denseRange_of_norm_le`), and for
`‖A‖ < 1` the Neumann series solves `v + A x = x` with `‖x‖ ≤ ‖v‖ / (1 - ‖A‖)`
(`ContinuousLinearMap.exists_add_apply_eq_of_norm_lt_one`).
A family of operators continuous at a point and invertible there changes the size of a
function near that point only up to constant factors (`TauCeti.isTheta_clm_apply_of_isUnit`),
and a family continuous and invertible on a compact set does so uniformly there
(`TauCeti.exists_norm_clm_apply_le_and_norm_le_of_isUnit`).

For a sequence `A` of continuous semilinear maps over a common isometric scalar homomorphism and a
sequence `v` of vectors, the weighted norm of the finite Cauchy product
`∑ k ∈ Finset.range (n + 1), A (n - k) (v k)` is bounded termwise by the Cauchy product of the
weighted norms `‖A m‖ * r ^ m` and `‖v k‖ * r ^ k` for `0 ≤ r`
(`TauCeti.norm_sum_range_clm_apply_mul_pow_le`).

The sum `a • L v + b • M w` is bounded using separate bounds on both coefficients,
both operators and both vectors (`ContinuousLinearMap.norm_smul_apply_add_smul_apply_le`).

Over `ℝ` or `ℂ`, two-sided norm bounds `1 - δ < ‖T v‖ < 1 + δ` on a `δ`-net of the unit sphere
extend to bounds `(1 - 3 δ) ‖v‖ ≤ ‖T v‖ ≤ (1 + 3 δ) ‖v‖` on the whole space
(`ContinuousLinearMap.norm_apply_bounds_of_net`). Over a normed `ℝ`-algebra the operator norm is
homogeneous for integer multiples (`ContinuousLinearMap.normSMulClass_int`), and an operator sending
the ball `ball 0 r`, `r > 0`, into `ball 0 s` has operator norm at most `s / r`
(`ContinuousLinearMap.opNorm_le_of_mapsTo_ball`), so at most one when it maps `ball 0 r` into
itself (`ContinuousLinearMap.opNorm_le_one_of_mapsTo_ball`). Conversely, a continuous semilinear
map of operator norm at most `κ` maps `ball y (r / κ)` into `ball (L y) r`
(`ContinuousLinearMap.mapsTo_ball_div_of_opNorm_le`).

If `J * J = -1` for a continuous linear operator `J` on a normed space over any nontrivially
normed field, then the block-diagonal operator `diag(J, J)` on `V × V` also squares to `-1`
(`TauCeti.prodMap_mul_self_eq_neg_one`), and `a + J b = y` holds exactly when `b - J a = -J y`
(`ContinuousLinearMap.add_apply_eq_iff_sub_apply_eq_neg_apply`).

A first-order estimate for continuous semilinear maps `B B' : F →SL[σ] E` over the same isometric
scalar homomorphism `σ`: if `B` sends `y` to `v`, with `‖B‖ ≤ K`, and `u` is within `ε' ‖v‖` of
`y`, where `0 ≤ ε'` and `K ε' ≤ 1 / 2`, then any `B'` close to `B` sends `u` close to `v`
(`ContinuousLinearMap.norm_sub_apply_le_of_apply_eq`). If a perturbation `(ΔA, Δb)` makes `y`
an exact solution, `(A + ΔA) y = b + Δb`, then the residual satisfies
`‖b - A y‖ ≤ ‖ΔA‖ ‖y‖ + ‖Δb‖` (`ContinuousLinearMap.norm_sub_apply_le_of_add_apply_eq`).

If `a₀ ‖w‖² ≤ g w` and `‖S‖ ≤ m`, then `‖p‖² + ‖q‖² + ‖v‖²` is bounded by
`(2 + 2 m²) / a₀ (g p + g (q - S v) + g v)`, comparing an energy density with a perturbed middle
term to the squared norms (`TauCeti.norm_sq_add_norm_sq_add_norm_sq_le`).

For a continuous linear map `c` valued in a normed algebra `𝕜'` over the scalars and a vector `f`
of a normed `𝕜'`-space, the rank-one map `c.smulRight f : x ↦ c x • f` has norm at most `‖c‖ ‖f‖`
(`ContinuousLinearMap.norm_smulRight_le`). Mathlib's `ContinuousLinearMap.norm_smulRight_apply`
is the equality for scalar-valued `c`; the inequality applies for instance to the real-linear maps
`(ContinuousLinearMap.id ℝ ℂ).smulRight f` into a complex normed space, which have norm at most
`‖f‖` (`ContinuousLinearMap.norm_id_smulRight_le`). If the norms `‖c i‖` sum to one and `‖A i‖ ≤ C`,
then `∑ i ∈ s, (c i • A i + (a i).smulRight (w i))` has norm at most `C + ∑ i ∈ s, ‖a i‖ * ‖w i‖`
(`ContinuousLinearMap.norm_sum_smul_add_smulRight_le`).

A **metric quotient map**, an operator `q` with `‖q‖ ≤ 1` lifting every vector of norm less than
`r` to a vector of norm less than `r`, maps each open ball about `0` onto the open ball of the same
radius (`ContinuousLinearMap.image_ball_eq_ball`). On a function supported in `closedBall 0 t`,
scalar multiplication by the values of a continuous semilinear map `L` costs at most `t * ‖L‖`
(`ContinuousLinearMap.norm_apply_smul_le_of_support_subset_closedBall`).

The identity operator `1` has operator norm at most one on every seminormed space
(`ContinuousLinearMap.norm_one_le`), and the affine map `z ↦ A z + v` given by a continuous
semilinear map `A` is `‖A‖₊`-Lipschitz (`ContinuousLinearMap.lipschitzWith_add_const`).
Bounded linear endomorphisms of a seminormed space act continuously on it
(`ContinuousLinearMap.instContinuousSMul`).
-/

public section

open scoped Topology
open Filter

/-- A bounded semilinear map with a value of nonzero seminorm forces its scalar homomorphism
to be isometric. No continuity or density of scalar norms is required. -/
theorem LinearMap.ringHomIsometric_of_bound
    {𝕜 𝕜₂ E F : Type*} [NormedField 𝕜] [NormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] {σ₁₂ : 𝕜 →+* 𝕜₂}
    (f : E →ₛₗ[σ₁₂] F) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C * ‖x‖) {y : E}
    (hy : ‖f y‖ ≠ 0) : RingHomIsometric σ₁₂ := by
  have hfy : 0 < ‖f y‖ := (norm_nonneg _).lt_of_ne' hy
  have hle (c : 𝕜) : ‖σ₁₂ c‖ ≤ ‖c‖ := by
    by_contra! hlt
    have hc : 0 < ‖c‖ := norm_pos_iff.2 (by rintro rfl; simp at hlt)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C * ‖y‖ / ‖f y‖) ((one_lt_div hc).2 hlt)
    rw [div_pow, div_lt_div_iff₀ hfy (pow_pos hc n)] at hn
    have := hC (c ^ n • y)
    rw [map_smulₛₗ, norm_smul, norm_smul, map_pow, norm_pow, norm_pow] at this
    linarith
  exact ⟨fun {c} ↦ by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have := hle c⁻¹
    rw [map_inv₀, norm_inv, norm_inv] at this
    exact (hle c).antisymm ((inv_le_inv₀ (norm_pos_iff.2 ((map_ne_zero σ₁₂).2 hc))
      (norm_pos_iff.2 hc)).1 this)⟩

namespace LinearMap

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜₂] [AddCommGroup E]
  [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

/-- A semilinear map with bounded values is zero: scaling a vector with nonzero image by a scalar
of large norm makes its image arbitrarily large. -/
theorem eq_zero_of_forall_norm_apply_le {f : E →ₛₗ[σ] F} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    f = 0 := by
  ext x
  by_contra hx
  have hpos : 0 < ‖f x‖ := norm_pos_iff.2 hx
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (C / ‖f x‖)
  have := h (c • x)
  rw [map_smulₛₗ, norm_smul, RingHomIsometric.norm_map] at this
  exact ((le_div_iff₀ hpos).2 this).not_gt hc

end LinearMap

namespace AddMonoidHomClass

variable {G X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [FunLike G X Y]
  [AddMonoidHomClass G X Y]

/-- If the additive maps `T i` are eventually bounded by `‖T i x‖ ≤ C * ‖x‖`, `T i z` tends to
`w`, and `g i` tends to `z`, then the moving evaluations `T i (g i)` tend to `w`. -/
theorem tendsto_apply_of_eventually_bound {ι : Type*} {l : Filter ι} {T : ι → G} {C : ℝ}
    {g : ι → X} {z : X} {w : Y} (hT : ∀ᶠ i in l, ∀ x, ‖T i x‖ ≤ C * ‖x‖)
    (hz : Tendsto (fun i => T i z) l (𝓝 w)) (hg : Tendsto g l (𝓝 z)) :
    Tendsto (fun i => T i (g i)) l (𝓝 w) := by
  have hmove : Tendsto (fun i => T i (g i - z)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i => C * ‖g i - z‖) ?_ ?_
    · filter_upwards [hT] with i hi
      exact hi _
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul C
  simpa only [map_sub, sub_add_cancel, zero_add] using hmove.add hz

/-- A family of additive maps `T a` that is strongly continuous on `s` and bounded there by
`‖T a x‖ ≤ C * ‖x‖` sends a function continuous on `s` to a function continuous on `s`:
`a ↦ T a (f a)`. -/
theorem continuousOn_apply_of_bound {α : Type*} [TopologicalSpace α] {T : α → G} {f : α → X}
    {s : Set α} {C : ℝ} (hT : ∀ x, ContinuousOn (fun a => T a x) s)
    (hC : ∀ a ∈ s, ∀ x, ‖T a x‖ ≤ C * ‖x‖) (hf : ContinuousOn f s) :
    ContinuousOn (fun a => T a (f a)) s :=
  fun a ha => tendsto_apply_of_eventually_bound (eventually_mem_nhdsWithin.mono hC)
    (hT (f a) a ha) (hf a ha)

/-- A strongly continuous family of additive maps `T a` with a uniform bound
`‖T a x‖ ≤ C * ‖x‖` sends a continuous function `f` to the continuous function
`a ↦ T a (f a)`. -/
theorem continuous_apply_of_bound {α : Type*} [TopologicalSpace α] {T : α → G} {f : α → X}
    {C : ℝ} (hT : ∀ x, Continuous fun a => T a x) (hC : ∀ a x, ‖T a x‖ ≤ C * ‖x‖)
    (hf : Continuous f) : Continuous fun a => T a (f a) :=
  continuousOn_univ.1 <| continuousOn_apply_of_bound (fun x => (hT x).continuousOn)
    (fun a _ => hC a) hf.continuousOn

/-- The error of a Newton-type step through an additive map `D`: for every `v`,
`‖D (x + s - z)‖ ≤ ‖v + D s‖ + ‖v - D (x - z)‖`. -/
theorem norm_apply_add_sub_le (D : G) (v : Y) (x s z : X) :
    ‖D (x + s - z)‖ ≤ ‖v + D s‖ + ‖v - D (x - z)‖ := by
  have h : D (x + s - z) = (v + D s) - (v - D (x - z)) := by
    simp only [map_sub, map_add]
    abel
  rw [h]
  exact norm_sub_le _ _

end AddMonoidHomClass

namespace ContinuousLinearMap

/-- The extended operator norm is continuous for the operator topology. This instance also
fixes the standard extended norm when forming integrability statements for iterated operators. -/
noncomputable instance instContinuousENorm {𝕜 𝕜₂ E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] : ContinuousENorm (E →SL[σ] F) :=
  (@SeminormedAddGroup.toESeminormedAddMonoid (E →SL[σ] F) inferInstance).toContinuousENorm

/-- The squared norm decrease under an operator is bounded below in terms of its operator norm. -/
theorem one_sub_opNorm_sq_mul_norm_sq_le {𝕜 𝕜₂ E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] (L : E →SL[σ] F) (x : E) :
    (1 - ‖L‖ ^ 2) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖L x‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
  nlinarith [mul_pow ‖L‖ ‖x‖ 2]

section Semilinear

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

/-- An operator from a seminormed space to a normed space has zero norm exactly when it is zero.
This generalizes `opNorm_zero_iff` to seminormed sources. -/
@[simp]
theorem opNorm_zero_iff' (f : E →SL[σ] F) : ‖f‖ = 0 ↔ f = 0 := by
  constructor
  · intro hf
    ext x
    exact norm_le_zero_iff.mp (by simpa only [hf, zero_mul] using f.le_opNorm x)
  · rintro rfl
    exact norm_zero

/-- The nonnegative operator norm vanishes exactly at zero, even for a seminormed source. -/
@[simp]
theorem opNNNorm_eq_zero_iff (f : E →SL[σ] F) : ‖f‖₊ = 0 ↔ f = 0 := by
  simpa only [← NNReal.coe_eq_zero, coe_nnNorm] using f.opNorm_zero_iff'

/-- The extended operator norm vanishes exactly at zero, even for a seminormed source. -/
@[simp]
theorem opENorm_eq_zero_iff (f : E →SL[σ] F) : ‖f‖ₑ = 0 ↔ f = 0 := by
  simpa only [eNorm_eq_nnNorm, ENNReal.coe_eq_zero] using f.opNNNorm_eq_zero_iff

/-- Continuous semilinear maps from a seminormed space to a normed space form a normed group
for the operator norm. Use this construction locally when the source is only seminormed. -/
noncomputable abbrev normedAddCommGroup : NormedAddCommGroup (E →SL[σ] F) :=
  .ofSeparation fun f ↦ f.opNorm_zero_iff'.mp

end Semilinear

/-- The affine map `z ↦ A z + v` given by a continuous semilinear map `A` between seminormed spaces
is Lipschitz with constant `‖A‖₊`. -/
theorem lipschitzWith_add_const {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]
    (A : E →SL[σ] F) (v : F) : LipschitzWith ‖A‖₊ fun z ↦ A z + v := by
  simpa using A.lipschitzWith.add (LipschitzWith.const v)

/-- Right scalar multiplication `r ↦ r • e` by `e : E` under a bounded scalar action of a
seminormed ring `R` is uniformly bounded. -/
theorem exists_norm_toSpanSingleton_apply_le (R : Type*) {E : Type*} [SeminormedRing R]
    [SeminormedAddCommGroup E] [Module R E] [IsBoundedSMul R E] (e : E) :
    ∃ C, ∀ r : R, ‖toSpanSingleton R e r‖ ≤ C * ‖r‖ :=
  ⟨‖e‖, fun r ↦ by simpa only [toSpanSingleton_apply, mul_comm ‖e‖] using norm_smul_le r e⟩

/-- Applying `a + b T`, for a real endomorphism `T` with `‖T‖ ≤ M`, scales the norm squared by at
most `(1 + M²) (a² + b²)`. -/
theorem norm_smul_add_smul_apply_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {M : ℝ} (hM : ‖T‖ ≤ M) (a b : ℝ) (v : E) :
    ‖a • v + b • T v‖ ^ 2 ≤ (1 + M ^ 2) * (a ^ 2 + b ^ 2) * ‖v‖ ^ 2 := by
  have hTv : ‖T v‖ ≤ M * ‖v‖ := T.le_of_opNorm_le hM v
  calc ‖a • v + b • T v‖ ^ 2 ≤ (a ^ 2 + b ^ 2) * (‖v‖ ^ 2 + ‖T v‖ ^ 2) :=
        TauCeti.norm_smul_add_smul_sq_le a b v (T v)
    _ ≤ (a ^ 2 + b ^ 2) * (‖v‖ ^ 2 + (M * ‖v‖) ^ 2) := by gcongr
    _ = (1 + M ^ 2) * (a ^ 2 + b ^ 2) * ‖v‖ ^ 2 := by ring

/-- For an endomorphism `B` of norm at most one over `ℝ` or `ℂ`, `‖v • B f + conj v • f‖` is at
most `2 ‖v‖ ‖f‖`. -/
theorem norm_smul_apply_add_conj_smul_le {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {B : E →L[𝕜] E} (hB : ‖B‖ ≤ 1) (v : 𝕜) (f : E) :
    ‖v • B f + (starRingEnd 𝕜) v • f‖ ≤ 2 * ‖v‖ * ‖f‖ := by
  have hB' : ‖B f‖ ≤ ‖f‖ := (B.le_of_opNorm_le hB f).trans (one_mul _).le
  calc ‖v • B f + (starRingEnd 𝕜) v • f‖ ≤ ‖v‖ * ‖B f‖ + ‖v‖ * ‖f‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, RCLike.norm_conj]
    _ ≤ 2 * ‖v‖ * ‖f‖ := by nlinarith [norm_nonneg v]

/-- A real operator applied to the normalized vector `‖x‖⁻¹ • x` has norm at most its operator
norm. -/
theorem norm_apply_inv_norm_smul_le {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) :
    ‖L (‖x‖⁻¹ • x)‖ ≤ ‖L‖ :=
  (L.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (TauCeti.norm_inv_norm_smul_le_one x))

section SemilinearFamily

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] {ι : Type*} {l : Filter ι} {T : ι → E →SL[σ] F}

/-- For a family of continuous semilinear maps `T i : E →SL[σ] F` over an isometric scalar
homomorphism `σ`, if `T i` is eventually uniformly bounded, `T i z` tends to `w`, and `g i` tends
to `z`, then the moving evaluations `T i (g i)` tend to `w`. -/
theorem tendsto_apply_of_eventually_norm_le {C : ℝ} {g : ι → E} {z : E} {w : F}
    (hT : ∀ᶠ i in l, ‖T i‖ ≤ C) (hz : Tendsto (fun i => T i z) l (𝓝 w))
    (hg : Tendsto g l (𝓝 z)) : Tendsto (fun i => T i (g i)) l (𝓝 w) :=
  AddMonoidHomClass.tendsto_apply_of_eventually_bound
    (hT.mono fun i hi => (T i).le_of_opNorm_le hi) hz hg

/-- For a family of continuous semilinear maps `T i : E →SL[σ] F` over an isometric scalar
homomorphism `σ`, if the operator norms `‖T i‖` tend to zero, then eventually `T i` maps the
bounded set `s` into any prescribed neighbourhood of `0`. -/
theorem _root_.Filter.Tendsto.eventually_clm_mapsTo_of_opNorm_tendsto_zero
    (hT : Tendsto (fun i ↦ ‖T i‖) l (𝓝 0)) {s : Set E} (hs : Bornology.IsBounded s) {V : Set F}
    (hV : V ∈ 𝓝 0) : ∀ᶠ i in l, Set.MapsTo (T i) s V :=
  (tendsto_zero_iff_norm_tendsto_zero.mpr hT).eventually
    (eventually_nhds_zero_mapsTo ((NormedSpace.isVonNBounded_iff 𝕜).2 hs) hV)

/-- **Convergence of operators from bounds on differences.** If `‖T i - T₀‖ ≤ g i` eventually
along `l` and `g i → 0`, then `T i → T₀` in operator norm.

This is `squeeze_zero'` and `tendsto_iff_norm_sub_tendsto_zero` for the space of operators, and
gives continuity of a family of operators from a bound on the differences. It is stated with the
domain and codomain as variables: applied directly to operators between concrete function spaces,
the generic lemmas must unify the operator-norm topology with the topology of the continuity goal,
which is slow for spaces such as `Lᵖ` spaces or Sobolev spaces of sections. -/
theorem tendsto_of_norm_sub_le {T₀ : E →SL[σ] F} {g : ι → ℝ} (hT : ∀ᶠ i in l, ‖T i - T₀‖ ≤ g i)
    (hg : Tendsto g l (𝓝 0)) : Tendsto T l (𝓝 T₀) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hT hg)

end SemilinearFamily

/-- Composing an operator-valued map `g`, `K`-Lipschitz on `s`, with a continuous semilinear map
`T` of norm at most `β` gives `‖T ∘ (g x - g y)‖ ≤ β K dist x y` on `s`. -/
theorem _root_.LipschitzOnWith.norm_clm_comp_sub_le {α 𝕜₁ 𝕜₂ 𝕜₃ E F G : Type*}
    [PseudoMetricSpace α] [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
    [NontriviallyNormedField 𝕜₃] [SeminormedAddCommGroup E] [NormedSpace 𝕜₁ E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] [SeminormedAddCommGroup G] [NormedSpace 𝕜₃ G]
    {σ₁₂ : 𝕜₁ →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜₁ →+* 𝕜₃} [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
    [RingHomIsometric σ₁₂] [RingHomIsometric σ₂₃]
    {g : α → E →SL[σ₁₂] F} {s : Set α} {K : NNReal} (hg : LipschitzOnWith K g s)
    {T : F →SL[σ₂₃] G} {β : ℝ} (hT : ‖T‖ ≤ β) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    ‖T.comp (g x - g y)‖ ≤ β * K * dist x y := by
  rw [mul_assoc]
  refine (opNorm_comp_le _ _).trans (mul_le_mul hT ?_ (norm_nonneg _) ((norm_nonneg _).trans hT))
  simpa only [dist_eq_norm] using hg.dist_le_mul x hx y hy

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Bound a sum of two scaled operator evaluations using separate bounds for both coefficients,
both operators and their arguments. -/
theorem norm_smul_apply_add_smul_apply_le {Z : Type*} [SeminormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (L : X →L[𝕜] Z) (M : Y →L[𝕜] Z) {a b : 𝕜} {v : X} {w : Y}
    {A B C D R S : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hL : ‖L‖ ≤ C) (hM : ‖M‖ ≤ D)
    (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ S) : ‖a • L v + b • M w‖ ≤ A * C * R + B * D * S := by
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_smul, mul_assoc]
    exact mul_le_mul ha (L.le_of_opNorm_le_of_le hL hv) (norm_nonneg _)
      ((norm_nonneg _).trans ha)
  · rw [norm_smul, mul_assoc]
    exact mul_le_mul hb (M.le_of_opNorm_le_of_le hM hw) (norm_nonneg _)
      ((norm_nonneg _).trans hb)

/-- The identity operator `1 : X →L[𝕜] X` has norm at most one, also on the trivial space, where
Mathlib's `norm_one` does not apply. -/
theorem norm_one_le : ‖(1 : X →L[𝕜] X)‖ ≤ 1 := by
  rw [one_def]
  exact norm_id_le

/-- The a priori estimate attached to a left inverse modulo an error term: since
`x = S (T x) - (S ∘ T - 1) x`, the norm of `x` is controlled by `‖T x‖` and the error
`(S ∘ T - 1) x`. When `S ∘ T - 1` is compact this is the compact-error estimate behind the
semi-Fredholm property. -/
theorem norm_le_opNorm_mul_norm_add_norm_comp_sub_one (T : X →L[𝕜] Y) (S : Y →L[𝕜] X) (x : X) :
    ‖x‖ ≤ ‖S‖ * ‖T x‖ + ‖(S.comp T - 1 : X →L[𝕜] X) x‖ := by
  have hx : x = S (T x) - (S.comp T - 1 : X →L[𝕜] X) x := by simp
  calc ‖x‖ = ‖S (T x) - (S.comp T - 1 : X →L[𝕜] X) x‖ := congrArg _ hx
    _ ≤ ‖S (T x)‖ + ‖(S.comp T - 1 : X →L[𝕜] X) x‖ := norm_sub_le _ _
    _ ≤ ‖S‖ * ‖T x‖ + ‖(S.comp T - 1 : X →L[𝕜] X) x‖ := by gcongr; exact S.le_opNorm _

/-- The three-term estimate for the difference of two compositions:
`‖A' ∘ B' - A ∘ B‖ ≤ ‖A' - A‖ ‖B' - B‖ + ‖A' - A‖ ‖B‖ + ‖A‖ ‖B' - B‖`, in extended norms. -/
theorem enorm_comp_sub_comp_le {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (A' A : Y →L[𝕜] Z) (B' B : X →L[𝕜] Y) :
    ‖A'.comp B' - A.comp B‖ₑ ≤
      ‖A' - A‖ₑ * ‖B' - B‖ₑ + ‖A' - A‖ₑ * ‖B‖ₑ + ‖A‖ₑ * ‖B' - B‖ₑ := by
  have hsplit : A'.comp B' - A.comp B =
      (A' - A).comp (B' - B) + (A' - A).comp B + A.comp (B' - B) := by
    ext v
    simp only [add_apply, sub_apply, coe_comp, Function.comp_apply, map_sub]
    abel
  rw [hsplit]
  calc _ ≤ ‖(A' - A).comp (B' - B)‖ₑ + ‖(A' - A).comp B‖ₑ + ‖A.comp (B' - B)‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
    _ ≤ _ := by gcongr <;> exact opENorm_comp_le _ _

/-- The three-term estimate for the difference of two compositions:
`‖A' ∘ B' - A ∘ B‖ ≤ ‖A' - A‖ ‖B' - B‖ + ‖A' - A‖ ‖B‖ + ‖A‖ ‖B' - B‖`. This is the version of
`ContinuousLinearMap.enorm_comp_sub_comp_le` for operator norms. -/
theorem norm_comp_sub_comp_le {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (A' A : Y →L[𝕜] Z) (B' B : X →L[𝕜] Y) :
    ‖A'.comp B' - A.comp B‖ ≤ ‖A' - A‖ * ‖B' - B‖ + ‖A' - A‖ * ‖B‖ + ‖A‖ * ‖B' - B‖ := by
  have h := enorm_comp_sub_comp_le A' A B' B
  simp only [eNorm_eq_nnNorm] at h
  exact_mod_cast h

/-- The operator norm of a triple composition is at most the product of the operator norms. -/
theorem opNorm_comp_comp_le {Z U : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [SeminormedAddCommGroup U] [NormedSpace 𝕜 U] (f : Z →L[𝕜] U) (g : Y →L[𝕜] Z)
    (h : X →L[𝕜] Y) : ‖f.comp (g.comp h)‖ ≤ ‖f‖ * ‖g‖ * ‖h‖ :=
  (opNorm_comp_le _ _).trans <| by
    rw [mul_assoc]
    gcongr
    exact opNorm_comp_le _ _

/-- The inverses of two invertible operators differ in operator norm by at most
`‖f⁻¹‖ ‖g - f‖ ‖g⁻¹‖`, by the resolvent identity
`ContinuousLinearMap.IsInvertible.inverse_sub_inverse`. With uniform bounds on the inverses,
inversion is thus Lipschitz on a family of invertible operators. -/
theorem IsInvertible.norm_inverse_sub_inverse_le {f g : X →L[𝕜] Y} (hf : f.IsInvertible)
    (hg : g.IsInvertible) : ‖f.inverse - g.inverse‖ ≤ ‖f.inverse‖ * ‖g - f‖ * ‖g.inverse‖ := by
  rw [hf.inverse_sub_inverse hg]
  exact opNorm_comp_comp_le _ _ _

/-- Precomposition by `T` has operator norm at most `‖T‖`. -/
theorem norm_precomp_le {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (T : X →L[𝕜] Y) : ‖(precomp Z T : (Y →L[𝕜] Z) →L[𝕜] X →L[𝕜] Z)‖ ≤ ‖T‖ :=
  opNorm_le_bound _ (norm_nonneg T) fun f ↦ by
    simpa only [precomp_apply, mul_comm] using opNorm_comp_le f T

/-- For a fixed bounded operator `L`, a multiple of the norm of `(T - S) ∘ L` is small for `S` near
`T` in operator norm. -/
theorem eventually_mul_norm_sub_comp_lt {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (T : Y →L[𝕜] Z) (L : X →L[𝕜] Y) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ S in 𝓝 T, c * ‖(T - S) ∘L L‖ < δ := by
  have : Continuous fun S : Y →L[𝕜] Z ↦ c * ‖(T - S) ∘L L‖ := by fun_prop
  exact this.continuousAt.eventually_lt_const (by simpa using hδ)

/-- A combination `∑ i ∈ s, c i • L i` of operators with coefficients `‖c i‖ ≤ M i` has operator
norm at most `∑ i ∈ s, M i * ‖L i‖`. -/
theorem norm_sum_smul_le {ι : Type*} (s : Finset ι) (L : ι → X →L[𝕜] Y) {c : ι → 𝕜}
    {M : ι → ℝ} (hc : ∀ i, ‖c i‖ ≤ M i) : ‖∑ i ∈ s, c i • L i‖ ≤ ∑ i ∈ s, M i * ‖L i‖ :=
  -- bounding the operators pointwise, rather than through `norm_sum_le` in the space of operators,
  -- also covers operators between quotient spaces such as the sum spaces of compatible couples,
  -- where unifying the instances of the generic lemma times out
  opNorm_le_bound _ (Finset.sum_nonneg fun i _ ↦ mul_nonneg ((norm_nonneg _).trans (hc i))
    (norm_nonneg _)) fun x ↦ by
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [norm_smul, mul_assoc]
    exact mul_le_mul (hc i) ((L i).le_opNorm x) (by positivity) ((norm_nonneg _).trans (hc i))

/-- The perturbation estimate for an operator of the form `a - b ∘ T ∘ M`:
`‖(a - b ∘ T ∘ M) - (a' - b' ∘ T' ∘ M')‖ ≤
‖a - a'‖ + ‖b - b'‖ ‖T‖ ‖M‖ + ‖b'‖ ‖T - T'‖ ‖M‖ + ‖b'‖ ‖T'‖ ‖M - M'‖`.
The middle factor `T` changes in the third term only, and the outer factor `b` enters the last two
terms through `b'` alone. -/
theorem norm_sub_comp_comp_sub_le {Z U : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [SeminormedAddCommGroup U] [NormedSpace 𝕜 U] (a a' : X →L[𝕜] Y) (b b' : Z →L[𝕜] Y)
    (T T' : U →L[𝕜] Z) (M M' : X →L[𝕜] U) :
    ‖(a - b.comp (T.comp M)) - (a' - b'.comp (T'.comp M'))‖ ≤
      ‖a - a'‖ + ‖b - b'‖ * ‖T‖ * ‖M‖ + ‖b'‖ * ‖T - T'‖ * ‖M‖ + ‖b'‖ * ‖T'‖ * ‖M - M'‖ := by
  have hsplit : (a - b.comp (T.comp M)) - (a' - b'.comp (T'.comp M')) =
      (a - a') - (b - b').comp (T.comp M) - b'.comp ((T - T').comp M) -
        b'.comp (T'.comp (M - M')) := by
    ext v
    simp only [sub_apply, coe_comp, Function.comp_apply, map_sub]
    abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_)) ?_) <;>
    exact opNorm_comp_comp_le _ _ _

/-- The conjugates `G ∘ K ∘ M` and `G' ∘ K' ∘ M'`, with `G` a left inverse of `M` and `G'` a
right inverse of `M'`, differ by at most the differences of `K, K'` and of `M, M'`. -/
theorem norm_comp_comp_sub_comp_comp_le {G G' : Y →L[𝕜] X} {K K' : Y →L[𝕜] Y}
    {M M' : X →L[𝕜] Y} (hGM : G.comp M = ContinuousLinearMap.id 𝕜 X)
    (hMG : M'.comp G' = ContinuousLinearMap.id 𝕜 Y) :
    ‖G.comp (K.comp M) - G'.comp (K'.comp M')‖ ≤
      ‖G‖ * ‖M - M'‖ * ‖G'‖ * ‖K‖ * ‖M‖ + ‖G'‖ * ‖K - K'‖ * ‖M‖ +
        ‖G'‖ * ‖K'‖ * ‖M - M'‖ := by
  -- `G - G' = G ∘ (M' - M) ∘ G'`, since `G ∘ M = id` and `M' ∘ G' = id`.
  have hG : ‖G - G'‖ ≤ ‖G‖ * ‖M - M'‖ * ‖G'‖ := by
    rw [show G - G' = G.comp ((M' - M).comp G') by
      simp [sub_comp, comp_sub, ← comp_assoc, hGM, hMG], norm_sub_rev M]
    exact opNorm_comp_comp_le _ _ _
  have h := norm_sub_comp_comp_sub_le 0 0 G G' K K' M M'
  rw [sub_self, norm_zero, zero_add, zero_sub, zero_sub, neg_sub_neg, norm_sub_rev] at h
  refine h.trans ?_
  gcongr

section Inverse

/-- An injective continuous linear map into a normed space separates points in its
seminormed domain, so the existing seminorm is a norm. -/
abbrev normedAddCommGroupOfInjective {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →L[𝕜] F) (hf : Function.Injective f) :
    NormedAddCommGroup E :=
  NormedAddCommGroup.ofSeparation fun x hx ↦ hf <|
    (norm_eq_zero.mp (norm_image_of_norm_eq_zero f f.continuous (x := x) hx)).trans f.map_zero.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An operator bounded below, `‖x‖ ≤ M ‖f x‖`, is injective. -/
theorem injective_of_forall_norm_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E →L[𝕜] F} {M : ℝ} (h : ∀ x, ‖x‖ ≤ M * ‖f x‖) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ norm_le_zero_iff.mp ?_
  simpa [hx] using h x

/-- An operator bounded below, `α ‖x‖ ≤ ‖f x‖` with `0 < α`, has trivial kernel. -/
theorem ker_eq_bot_of_forall_mul_norm_le {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E →L[𝕜] F} {α : ℝ} (hα : 0 < α) (h : ∀ x, α * ‖x‖ ≤ ‖f x‖) :
    LinearMap.ker (f : E →ₗ[𝕜] F) = ⊥ :=
  LinearMap.ker_eq_bot.2 (injective_of_forall_norm_le fun x ↦ (le_inv_mul_iff₀ hα).2 (h x))

/-- An operator bounded below, `‖x‖ ≤ M ‖f x‖`, stays nonzero at `x ≠ 0` under a perturbation `w`
with `‖w‖ ≤ ε ‖x‖`, provided `M ε < 1`. -/
theorem apply_add_ne_zero_of_forall_norm_le {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E →L[𝕜] F} {M ε : ℝ} (h : ∀ x, ‖x‖ ≤ M * ‖f x‖) (hMε : M * ε < 1)
    {x : E} (hx : x ≠ 0) {w : F} (hw : ‖w‖ ≤ ε * ‖x‖) : f x + w ≠ 0 := by
  intro hsum
  have hfx : ‖f x‖ ≤ ε * ‖x‖ := by rwa [eq_neg_of_add_eq_zero_left hsum, norm_neg]
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hM : 0 < M := pos_of_mul_pos_left (hpos.trans_le (h x)) (norm_nonneg _)
  nlinarith [h x, mul_le_mul_of_nonneg_left hfx hM.le]

/-- On a nontrivial space, an operator bounded below, `‖x‖ ≤ M ‖f x‖`, satisfies
`1 ≤ ‖f‖ M`. -/
theorem one_le_opNorm_mul_of_forall_norm_le [Nontrivial E] {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E →L[𝕜] F} {M : ℝ}
    (h : ∀ x, ‖x‖ ≤ M * ‖f x‖) : 1 ≤ ‖f‖ * M := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hM : 0 < M := pos_of_mul_pos_left (hpos.trans_le (h x)) (norm_nonneg _)
  refine le_of_mul_le_mul_right ?_ hpos
  calc 1 * ‖x‖ ≤ M * ‖f x‖ := by rw [one_mul]; exact h x
    _ ≤ M * (‖f‖ * ‖x‖) := by gcongr; exact f.le_opNorm x
    _ = ‖f‖ * M * ‖x‖ := by ring

/-- A surjective continuous linear map that is bounded below, `‖x‖ ≤ C * ‖L x‖`, is invertible.
Neither space needs to be complete. -/
theorem isInvertible_of_surjective_of_forall_norm_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {L : E →L[𝕜] F} {C : ℝ}
    (hL : Function.Surjective L) (hC : ∀ x, ‖x‖ ≤ C * ‖L x‖) : L.IsInvertible := by
  let e := LinearEquiv.ofBijective (L : E →ₗ[𝕜] F) ⟨injective_of_forall_norm_le hC, hL⟩
  have he : ∀ x, e x = L x := fun x ↦ LinearEquiv.ofBijective_apply _ x
  -- `toContinuousLinearEquivOfBounds` has no coercion lemma; it applies as `e` by definition.
  refine ⟨e.toContinuousLinearEquivOfBounds ‖L‖ C L.le_opNorm fun y ↦ ?_, ext he⟩
  calc ‖e.symm y‖ ≤ C * ‖e (e.symm y)‖ := hC (e.symm y)
    _ = C * ‖y‖ := by rw [e.apply_symm_apply]

/-- The inverse of a surjective continuous linear map with `‖x‖ ≤ C * ‖L x‖` satisfies
`‖L⁻¹ y‖ ≤ C * ‖y‖`. -/
theorem norm_inverse_apply_le_of_forall_norm_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {L : E →L[𝕜] F} {C : ℝ}
    (hL : Function.Surjective L) (hC : ∀ x, ‖x‖ ≤ C * ‖L x‖) (y : F) :
    ‖L.inverse y‖ ≤ C * ‖y‖ := by
  simpa [(isInvertible_of_surjective_of_forall_norm_le hL hC).self_apply_inverse]
    using hC (L.inverse y)

/-- An invertible operator is bounded below by the reciprocal of the norm of its inverse,
`‖x‖ ≤ ‖A⁻¹‖ ‖A x‖`. -/
theorem IsInvertible.norm_le_norm_inverse_mul_norm {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {A : E →L[𝕜] F} (hA : A.IsInvertible) (x : E) :
    ‖x‖ ≤ ‖A.inverse‖ * ‖A x‖ := by
  simpa [hA.inverse_apply_self] using A.inverse.le_opNorm (A x)

/-- The inverse of an invertible operator undoes the operator. -/
@[simp]
theorem ringInverse_apply_apply {V : Type*} [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
    {A : V →L[𝕜] V} (hA : IsUnit A) (x : V) :
    Ring.inverse A (A x) = x := by
  rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel A hA, one_apply_eq_self]

/-- An invertible operator undoes its inverse. -/
@[simp]
theorem apply_ringInverse_apply {V : Type*} [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
    {A : V →L[𝕜] V} (hA : IsUnit A) (y : V) :
    A (Ring.inverse A y) = y := by
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel A hA, one_apply_eq_self]

/-- When `1 - A S` is invertible, `x = (1 - A S)⁻¹ (A e)` solves the linear equation
`x = A (e + S x)`. -/
theorem ringInverse_one_sub_comp_apply_eq {V W : Type*} [SeminormedAddCommGroup V]
    [NormedSpace 𝕜 V] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] (A : W →L[𝕜] V)
    (S : V →L[𝕜] W) (e : W) (h : IsUnit (1 - A ∘L S)) :
    Ring.inverse (1 - A ∘L S) (A e) = A (e + S (Ring.inverse (1 - A ∘L S) (A e))) := by
  have h1 := apply_ringInverse_apply h (A e)
  rwa [sub_apply, one_apply_eq_self, comp_apply, sub_eq_iff_eq_add, ← map_add] at h1

/-- The solution `(1 - A S)⁻¹ (A e)` of the linear equation `x = A (e + S x)` depends continuously
on the operator `A` where `1 - A S` is invertible. -/
theorem continuousAt_ringInverse_one_sub_comp_apply [CompleteSpace E] {W : Type*}
    [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] (A : W →L[𝕜] E) (S : E →L[𝕜] W) (e : W)
    (h : IsUnit (1 - A ∘L S)) :
    ContinuousAt (fun A : W →L[𝕜] E ↦ Ring.inverse (1 - A ∘L S) (A e)) A :=
  (ContinuousAt.ringInverse (f := fun A : W →L[𝕜] E ↦ 1 - A ∘L S) (by fun_prop) h).clm_apply
    (by fun_prop)

/-- An operator bounded below by `M⁻¹` has an inverse of norm at most `M`. If `A` is not a unit,
`Ring.inverse A = 0` and the bound is trivial. -/
theorem norm_ringInverse_le_of_forall_norm_le {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace 𝕜 V] {A : V →L[𝕜] V} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x, ‖x‖ ≤ M * ‖A x‖) : ‖Ring.inverse A‖ ≤ M := by
  by_cases hA : IsUnit A
  · refine opNorm_le_bound _ hM fun y ↦ ?_
    simpa only [apply_ringInverse_apply hA] using h (Ring.inverse A y)
  · rw [Ring.inverse_non_unit _ hA, norm_zero]
    exact hM

/-- An operator bounded below by `c` is invertible if its distance from an invertible operator is
less than `c / 2`; in particular `c > 0`. -/
theorem isUnit_of_forall_mul_norm_le_of_norm_sub_lt [CompleteSpace E]
    {A B : E →L[𝕜] E} {c : ℝ}
    (hbound : ∀ x : E, c * ‖x‖ ≤ ‖A x‖) (hB : IsUnit B) (hAB : ‖A - B‖ < c / 2) :
    IsUnit A := by
  have hc : 0 < c := by linarith [norm_nonneg (A - B)]
  nontriviality E →L[𝕜] E
  obtain ⟨u, rfl⟩ := hB
  -- The nearby invertible operator is bounded below by `c / 2`, so its inverse has norm at most
  -- `2 / c`.
  have hinv : ‖(↑u⁻¹ : E →L[𝕜] E)‖ ≤ 2 / c := by
    rw [← Ring.inverse_unit]
    refine norm_ringInverse_le_of_forall_norm_le (by positivity) fun x ↦ ?_
    have hAx : ‖A x‖ ≤ ‖A - u‖ * ‖x‖ + ‖(u : E →L[𝕜] E) x‖ := by
      simpa only [sub_apply, sub_add_cancel] using
        norm_add_le_of_le ((A - u).le_opNorm x) (le_refl ‖(u : E →L[𝕜] E) x‖)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [hbound x, mul_le_mul_of_nonneg_right hAB.le (norm_nonneg x)]
  -- The inverse bound places `A` within Mathlib's nearby-unit radius.
  have hnear : ‖A - u‖ < ‖(↑u⁻¹ : E →L[𝕜] E)‖⁻¹ :=
    hAB.trans_le ((inv_div 2 c).symm.trans_le (inv_anti₀ (Units.norm_pos u⁻¹) hinv))
  exact (u.ofNearby A hnear).isUnit

/-- **The Neumann series solves `v + A x = x`.** On a Banach space, if `‖A‖ < 1` then the
equation `v + A x = x` has the solution `x = (1 - A)⁻¹ v`, and `‖x‖ ≤ ‖v‖ / (1 - ‖A‖)`. -/
theorem exists_add_apply_eq_of_norm_lt_one [CompleteSpace E] (v : E) {A : E →L[𝕜] E}
    (hA : ‖A‖ < 1) : ∃ x, v + A x = x ∧ ‖x‖ ≤ ‖v‖ / (1 - ‖A‖) := by
  set u := Units.oneSub A hA
  set x := (↑u⁻¹ : E →L[𝕜] E) v
  have hx : x - A x = v := by
    have h := congr($(u.mul_inv) v)
    rwa [Units.val_oneSub, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
      one_apply_eq_self] at h
  refine ⟨x, by rw [← hx, sub_add_cancel], ?_⟩
  rw [le_div_iff₀ (sub_pos.2 hA), ← hx]
  calc ‖x‖ * (1 - ‖A‖) = ‖x‖ - ‖A‖ * ‖x‖ := by ring
    _ ≤ ‖x‖ - ‖A x‖ := by gcongr; exact le_opNorm A x
    _ ≤ ‖x - A x‖ := norm_sub_norm_le _ _

/-- **An operator bounded below with dense range is bijective.** On a Banach space, a continuous
linear map with `‖x‖ ≤ C * ‖L x‖` and dense range is bijective: its range is complete, hence
closed. -/
theorem bijective_of_denseRange_of_norm_le [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (L : E →L[𝕜] F) {C : ℝ} (hC : ∀ x, ‖x‖ ≤ C * ‖L x‖) (hL : DenseRange L) :
    Function.Bijective L := by
  have hanti := L.antilipschitz_of_bound fun x ↦
    (hC x).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  exact ⟨hanti.injective, Set.range_eq_univ.mp
    ((hanti.isClosed_range L.uniformContinuous).closure_eq.symm.trans hL.closure_range)⟩

end Inverse

section SmulRight

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]

/-- The rank-one map `x ↦ c x • f` has norm at most `‖c‖ ‖f‖`. -/
theorem norm_smulRight_le (c : E →L[𝕜] 𝕜') (f : F) : ‖c.smulRight f‖ ≤ ‖c‖ * ‖f‖ :=
  opNorm_le_bound _ (by positivity) fun x ↦ by
    rw [smulRight_apply, norm_smul, mul_right_comm]
    gcongr
    exact c.le_opNorm x

/-- The rank-one map `x ↦ x • f` on `𝕜'` has norm at most `‖f‖`. -/
theorem norm_id_smulRight_le (f : F) : ‖(ContinuousLinearMap.id 𝕜 𝕜').smulRight f‖ ≤ ‖f‖ :=
  (norm_smulRight_le _ f).trans (mul_le_of_le_one_left (norm_nonneg f) norm_id_le)

/-- A combination `∑ i ∈ s, c i • A i` of operators of norm at most `C`, with coefficients whose
norms sum to one (for instance a convex combination), plus the rank-one maps `x ↦ a i x • w i`, has
norm at most `C + ∑ i ∈ s, ‖a i‖ * ‖w i‖`. -/
theorem norm_sum_smul_add_smulRight_le {ι : Type*} {s : Finset ι} {c : ι → 𝕜} {A : ι → E →L[𝕜] F}
    {C : ℝ} (hc : ∑ i ∈ s, ‖c i‖ = 1) (hA : ∀ i ∈ s, ‖A i‖ ≤ C) (a : ι → E →L[𝕜] 𝕜') (w : ι → F) :
    ‖∑ i ∈ s, (c i • A i + (a i).smulRight (w i))‖ ≤ C + ∑ i ∈ s, ‖a i‖ * ‖w i‖ := by
  calc _ ≤ ∑ i ∈ s, (‖c i‖ * C + ‖a i‖ * ‖w i‖) := norm_sum_le_of_le _ fun i hi ↦
        norm_add_le_of_le ((norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hA i hi) (norm_nonneg _))) (norm_smulRight_le _ _)
    _ = C + ∑ i ∈ s, ‖a i‖ * ‖w i‖ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hc, one_mul]

end SmulRight

section Net

variable {𝕜 V F : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Two-sided bounds `1 - δ < ‖T v‖ < 1 + δ` on a `δ`-net of the unit sphere, for `δ ≤ 1 / 6`,
give `(1 - 3 δ) ‖v‖ ≤ ‖T v‖ ≤ (1 + 3 δ) ‖v‖` everywhere. -/
theorem norm_apply_bounds_of_net (T : V →L[𝕜] F) {t : Set V} {δ : ℝ}
    (hnear : ∀ w : V, ‖w‖ = 1 → ∃ v ∈ t, ‖w - v‖ < δ)
    (hlow : ∀ v ∈ t, 1 - δ < ‖T v‖) (hup : ∀ v ∈ t, ‖T v‖ < 1 + δ)
    (hδ1 : δ ≤ 1 / 6) :
    (∀ v, (1 - 3 * δ) * ‖v‖ ≤ ‖T v‖) ∧ ∀ v, ‖T v‖ ≤ (1 + 3 * δ) * ‖v‖ := by
  -- On a trivial space both bounds hold for any `δ`; otherwise the net forces `0 ≤ δ`.
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨fun v ↦ by rw [Subsingleton.elim v 0]; simp, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hδ : 0 ≤ δ := by
    obtain ⟨v, -, hwv⟩ := hnear ((‖x‖⁻¹ : 𝕜) • x) (norm_smul_inv_norm hx)
    exact (norm_nonneg _).trans hwv.le
  lift δ to NNReal using hδ
  -- Apply the net bounds for seminorms to the seminorm `p v = ‖T v‖`.
  let p : Seminorm 𝕜 V := (normSeminorm 𝕜 F).comp T.toLinearMap
  have hp (v : V) : p v = ‖T v‖ := by simp [p]
  have hC (v : V) : p v ≤ ‖T‖ * ‖v‖ := hp v ▸ T.le_opNorm v
  have hN : Metric.IsCover δ (Metric.sphere (0 : V) 1) t := fun w hw ↦ by
    obtain ⟨v, hv, hwv⟩ := hnear w (mem_sphere_zero_iff_norm.1 hw)
    refine ⟨v, hv, ?_⟩
    simpa [edist_dist, dist_eq_norm, ← NNReal.coe_le_coe] using hwv.le
  have hδ' : δ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    linarith
  have ha : ∀ v ∈ t, p v ≤ 1 + δ := fun v hv ↦ (hp v).trans_le (hup v hv).le
  have hb : ∀ v ∈ t, 1 - δ ≤ p v := fun v hv ↦ (hlow v hv).le.trans_eq (hp v).symm
  have hK : (1 + δ : ℝ) / (1 - δ) ≤ 1 + 3 * δ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [δ.coe_nonneg]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩ <;> rw [← hp v]
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      (p.mul_norm_le_apply_of_isCover_sphere hC hN hδ' ha hb v)
    nlinarith [mul_le_mul_of_nonneg_left hK δ.coe_nonneg, δ.coe_nonneg]
  · exact (p.apply_le_div_mul_norm_of_isCover_sphere hC hN hδ' ha v).trans (by gcongr)

end Net

section IntSMul

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The operator norm is homogeneous for integer multiples, `‖n • L‖ = ‖n‖ * ‖L‖`, when the scalar
field is a normed `ℝ`-algebra: the operators then form a real normed space. -/
instance normSMulClass_int : NormSMulClass ℤ (E →L[𝕜] F) :=
  let _ : NormedSpace ℝ (E →L[𝕜] F) := NormedSpace.restrictScalars ℝ 𝕜 (E →L[𝕜] F)
  ⟨fun n L ↦ by simpa only [Int.norm_cast_real] using norm_zsmul ℝ n L⟩

end IntSMul

section MapsToBall

section

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- A continuous semilinear map `L` with `‖L‖ ≤ κ` maps the ball `ball y (r / κ)` into
`ball (L y) r`. -/
theorem mapsTo_ball_div_of_opNorm_le (L : E →SL[σ₁₂] F) {κ : NNReal} (hL : ‖L‖ ≤ κ) (y : E)
    (r : ℝ) : Set.MapsTo L (Metric.ball y (r / κ)) (Metric.ball (L y) r) := fun x hx => by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp at hx
  have h := (L.lipschitzWith.weaken (by exact_mod_cast hL)).mapsTo_ball hκ y (r / κ) hx
  rwa [mul_div_cancel₀ r (NNReal.coe_ne_zero.2 hκ)] at h

end

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear map sending `ball 0 r`, `r > 0`, into `ball 0 s` has operator norm at most
`s / r`. -/
theorem opNorm_le_of_mapsTo_ball {L : E →L[𝕜] F} {r s : ℝ} (hr : 0 < r)
    (hL : Set.MapsTo L (Metric.ball 0 r) (Metric.ball 0 s)) : ‖L‖ ≤ s / r := by
  have hs : 0 < s := by simpa using hL (Metric.mem_ball_self hr)
  -- Rescale `x` to a point of norm just below `r`.
  refine L.opNorm_le_bound (by positivity) fun x => le_of_forall_pos_lt_add fun ε hε => ?_
  set c : ℝ := r / (‖x‖ + ε * r / s)
  have hc : 0 < c := by positivity
  have hcr : c * (‖x‖ + ε * r / s) = r := div_mul_cancel₀ r (by positivity)
  have hx : algebraMap ℝ 𝕜 c • x ∈ Metric.ball (0 : E) r := by
    rw [mem_ball_zero_iff, norm_smul, norm_algebraMap', Real.norm_of_nonneg hc.le, ← hcr]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right ‖x‖ (by positivity)) hc
  have hLx : c * ‖L x‖ < s := by
    simpa only [map_smul, mem_ball_zero_iff, norm_smul, norm_algebraMap',
      Real.norm_of_nonneg hc.le] using hL hx
  calc ‖L x‖ < s / c := (lt_div_iff₀ hc).2 (by linarith)
    _ = s / r * ‖x‖ + ε := by
      simp only [c]
      field_simp

/-- A continuous linear map sending `ball 0 r`, `r > 0`, into `ball 0 r` has operator norm at most
one. -/
theorem opNorm_le_one_of_mapsTo_ball {L : E →L[𝕜] F} {r : ℝ} (hr : 0 < r)
    (hL : Set.MapsTo L (Metric.ball 0 r) (Metric.ball 0 r)) : ‖L‖ ≤ 1 :=
  (L.opNorm_le_of_mapsTo_ball hr hL).trans_eq (div_self hr.ne')

end MapsToBall

section MetricQuotient

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- A **metric quotient map** maps each open ball onto the open ball of the same radius: if
`‖q‖ ≤ 1` and `q` lifts every vector of norm less than `r` to a vector of norm less than `r`,
then `q` maps each open ball about `0` onto the open ball of the same radius. -/
theorem image_ball_eq_ball {q : E →SL[σ₁₂] F} (h₁ : ‖q‖ ≤ 1)
    (h : ∀ r, Metric.ball (0 : F) r ⊆ q '' Metric.ball 0 r) (r : ℝ) :
    q '' Metric.ball 0 r = Metric.ball 0 r := by
  refine subset_antisymm ?_ (h r)
  have h' : ‖q‖₊ ≤ 1 := by rwa [← NNReal.coe_le_one, coe_nnNorm]
  simpa using ((q.lipschitzWith.weaken h').mapsTo_ball one_ne_zero 0 r).image_subset

end MetricQuotient

section Support

variable {𝕜 𝕜₂ E F G : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] [SeminormedAddGroup G] [SMulZeroClass F G]
  [IsBoundedSMul F G]

/-- On a function supported in `Metric.closedBall 0 t`, scalar multiplication by the values of a
continuous semilinear map `L` costs at most the factor `t * ‖L‖`. -/
theorem norm_apply_smul_le_of_support_subset_closedBall (L : E →SL[σ] F) {g : E → G} {t : ℝ}
    (hg : Function.support g ⊆ Metric.closedBall 0 t) (x : E) :
    ‖L x • g x‖ ≤ t * ‖L‖ * ‖g x‖ := by
  by_cases hx : x ∈ Function.support g
  · refine (norm_smul_le _ _).trans ?_
    gcongr
    refine (L.le_opNorm x).trans ?_
    rw [mul_comm]
    gcongr
    simpa using hg hx
  · simp [Function.notMem_support.mp hx]

end Support

/-- A pointwise squared-norm bound gives the square-root bound on the operator norm. -/
theorem opNorm_le_sqrt_of_forall_sq_norm_le {𝕜₂ Z : Type*} [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜₂ Z] {σ : 𝕜 →+* 𝕜₂} (T : X →SL[σ] Z) {c : ℝ}
    (h : ∀ x, ‖T x‖ ^ 2 ≤ c * ‖x‖ ^ 2) : ‖T‖ ≤ Real.sqrt c :=
  T.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ by
    simpa only [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] using
      Real.le_sqrt_of_sq_le (h x)

end ContinuousLinearMap

namespace TauCeti

section

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- If `J² = -1`, then `J₂ = diag(J, J)` satisfies `J₂² = -1`. -/
theorem prodMap_mul_self_eq_neg_one {A : V →L[𝕜] V} (hA : A * A = -1) :
    A.prodMap A * A.prodMap A = -1 := by
  have h (v : V) : A (A v) = -v := by simpa using congr($hA v)
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp [h]

end

section

open Filter Topology

variable {𝕜 α E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace α] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {Φ : α → E →L[𝕜] E} {σ : α → E} {a : α}

/-- A family of linear maps continuous at `a` and invertible there changes the size of a
function near `a` only up to constant factors. -/
theorem isTheta_clm_apply_of_isUnit (hΦ : ContinuousAt Φ a) (hΦa : IsUnit (Φ a)) :
    (fun x ↦ Φ x (σ x)) =Θ[𝓝 a] σ := by
  -- a family of operators bounded near `a` changes a function only up to a constant factor
  have hbound : ∀ {M : α → E →L[𝕜] E} {τ : α → E}, ContinuousAt M a →
      (fun x ↦ M x (τ x)) =O[𝓝 a] τ := fun {M τ} hM ↦ by
    refine .of_bound (‖M a‖ + 1) ?_
    filter_upwards [hM.norm.eventually (gt_mem_nhds (lt_add_one ‖M a‖))] with x hx
    exact (M x).le_of_opNorm_le hx.le (τ x)
  refine ⟨hbound hΦ, ?_⟩
  -- near `a` the operators stay invertible, and `σ` is recovered by applying their inverses
  have hinv : ContinuousAt (fun x ↦ Ring.inverse (Φ x)) a :=
    (NormedRing.inverse_continuousAt hΦa.unit).comp_of_eq hΦ hΦa.unit_spec.symm
  refine (hbound (τ := fun x ↦ Φ x (σ x)) hinv).congr' ?_ EventuallyEq.rfl
  filter_upwards [hΦ.eventually (Units.isOpen.mem_nhds hΦa)] with x hx
  exact ContinuousLinearMap.ringInverse_apply_apply hx (σ x)

/-- A family of linear maps continuous on a compact set `S` and invertible there changes norms only
up to a constant factor, uniformly on `S`: `‖Φ x v‖ ≤ c ‖v‖` and `‖v‖ ≤ c ‖Φ x v‖`. -/
theorem exists_norm_clm_apply_le_and_norm_le_of_isUnit {S : Set α} (hS : IsCompact S)
    (hΦ : ContinuousOn Φ S) (hΦS : ∀ x ∈ S, IsUnit (Φ x)) :
    ∃ c, 1 ≤ c ∧ ∀ x ∈ S, ∀ v, ‖Φ x v‖ ≤ c * ‖v‖ ∧ ‖v‖ ≤ c * ‖Φ x v‖ := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn hΦ
  have hinv : ContinuousOn (fun x ↦ Ring.inverse (Φ x)) S := fun x hx ↦
    (NormedRing.inverse_continuousAt (hΦS x hx).unit).comp_continuousWithinAt_of_eq (hΦ x hx)
      (hΦS x hx).unit_spec.symm
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hinv
  refine ⟨max 1 (max A B), le_max_left _ _, fun x hx v ↦ ⟨?_, ?_⟩⟩
  · calc ‖Φ x v‖ ≤ ‖Φ x‖ * ‖v‖ := (Φ x).le_opNorm v
      _ ≤ max 1 (max A B) * ‖v‖ := by
        gcongr
        exact (hA x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hΦx := ContinuousLinearMap.isInvertible_iff_isUnit.mpr (hΦS x hx)
    calc ‖v‖ ≤ ‖Ring.inverse (Φ x)‖ * ‖Φ x v‖ := by
          simpa only [ContinuousLinearMap.ringInverse_eq_inverse] using
            hΦx.norm_le_norm_inverse_mul_norm v
      _ ≤ max 1 (max A B) * ‖Φ x v‖ := by
        gcongr
        exact (hB x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

end

/-- Weighted norm bound for the Cauchy product `∑_{k=0}^n A_{n-k}(v_k)` of a sequence of continuous
semilinear maps over a common isometric scalar homomorphism and a sequence of vectors. -/
theorem norm_sum_range_clm_apply_mul_pow_le
    {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]
    (A : ℕ → E →SL[σ] F) (v : ℕ → E) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), A (n - k) (v k)‖ * r ^ n ≤
      ∑ k ∈ Finset.range (n + 1), (‖A (n - k)‖ * r ^ (n - k)) * (‖v k‖ * r ^ k) := by
  calc
    ‖∑ k ∈ Finset.range (n + 1), A (n - k) (v k)‖ * r ^ n
        ≤ (∑ k ∈ Finset.range (n + 1), ‖A (n - k) (v k)‖) * r ^ n := by
          gcongr
          exact norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n + 1), ‖A (n - k) (v k)‖ * r ^ n := Finset.sum_mul ..
    _ ≤ ∑ k ∈ Finset.range (n + 1), (‖A (n - k)‖ * r ^ (n - k)) * (‖v k‖ * r ^ k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : n - k + k = n :=
            Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          calc
            ‖A (n - k) (v k)‖ * r ^ n
                ≤ (‖A (n - k)‖ * ‖v k‖) * r ^ (n - k + k) := by
                  rw [hkn]
                  gcongr
                  exact (A (n - k)).le_opNorm (v k)
            _ = (‖A (n - k)‖ * r ^ (n - k)) * (‖v k‖ * r ^ k) := by
                  rw [pow_add]
                  ring

section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Comparison of energy densities.** If `a₀ ‖w‖² ≤ g w` for all `w`, with `a₀ > 0`, and
`‖S‖ ≤ m`, then `‖p‖² + ‖q‖² + ‖v‖² ≤ (2 + 2 m²) / a₀ (g p + g (q - S v) + g v)`, since
`‖q‖² ≤ 2 ‖q - S v‖² + 2 m² ‖v‖²`. -/
theorem norm_sq_add_norm_sq_add_norm_sq_le {g : E → ℝ} {a₀ m : ℝ} (ha₀ : 0 < a₀)
    (hg : ∀ w, a₀ * ‖w‖ ^ 2 ≤ g w) {S : E →L[𝕜] E} (hS : ‖S‖ ≤ m) (p q v : E) :
    ‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖v‖ ^ 2 ≤ (2 + 2 * m ^ 2) / a₀ * (g p + g (q - S v) + g v) := by
  have hm₀ : 0 ≤ m := (norm_nonneg _).trans hS
  have hq : ‖q‖ ≤ ‖q - S v‖ + m * ‖v‖ :=
    calc ‖q‖ = ‖(q - S v) + S v‖ := by rw [sub_add_cancel]
      _ ≤ ‖q - S v‖ + ‖S v‖ := norm_add_le _ _
      _ ≤ ‖q - S v‖ + m * ‖v‖ := by gcongr; exact S.le_of_opNorm_le hS v
  have hq₂ : ‖q‖ ^ 2 ≤ 2 * ‖q - S v‖ ^ 2 + 2 * m ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_nonneg q, sq_nonneg (‖q - S v‖ - m * ‖v‖), mul_nonneg hm₀ (norm_nonneg v)]
  calc _ ≤ (2 + 2 * m ^ 2) * (‖p‖ ^ 2 + ‖q - S v‖ ^ 2 + ‖v‖ ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg ‖p‖),
          mul_nonneg (sq_nonneg m) (sq_nonneg ‖q - S v‖), sq_nonneg ‖p‖, sq_nonneg ‖v‖]
    _ = (2 + 2 * m ^ 2) / a₀ * (a₀ * ‖p‖ ^ 2 + a₀ * ‖q - S v‖ ^ 2 + a₀ * ‖v‖ ^ 2) := by
        field_simp
    _ ≤ _ := by gcongr <;> exact hg _

end

end TauCeti

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- If `A² = -1`, then `a + A b = y` holds exactly when `b - A a = -A y`: apply `A`. For a complex
structure `J` on the target of a map `u : ℂ → V` with derivative `D`, this rewrites the
Cauchy–Riemann equation tested on `∂ₛ`, `D 1 + J D i = η`, as the one tested on `∂ₜ`,
`D i - J D 1 = -J η`. -/
theorem add_apply_eq_iff_sub_apply_eq_neg_apply {A : V →L[𝕜] V} (hA : A * A = -1) {a b y : V} :
    a + A b = y ↔ b - A a = -A y := by
  have hAA (x : V) : A (A x) = -x := by simpa using congr($hA x)
  constructor
  · rintro rfl
    simp [hAA, sub_eq_add_neg]
  · intro h
    have h' := congrArg A h
    simp only [map_sub, map_neg, hAA, neg_neg] at h'
    rw [← h']
    abel

/-- Bounded linear endomorphisms of a seminormed space act continuously on it. -/
instance instContinuousSMul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : ContinuousSMul (E →L[𝕜] E) E where
  continuous_smul := continuous_fst.clm_apply continuous_snd

section FirstOrder

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ F]
  {σ : 𝕜₂ →+* 𝕜₁} [RingHomIsometric σ]

/-- Let `B B' : F →SL[σ] E` be continuous semilinear maps over the same isometric scalar
homomorphism `σ`. Let `B` send `y` to `v`, with `‖B‖ ≤ K`, let `u` be within `ε' ‖v‖` of `y`, where
`0 ≤ ε'` and `K ε' ≤ 1 / 2`, and let `B'` be within `η` of `B`. Then `v` is within
`(2 K² ε' + η) ‖u‖` of `B' u`. Typically `B` inverts an operator `T` on `v` and `y = T v`. -/
theorem norm_sub_apply_le_of_apply_eq (B : F →SL[σ] E) {B' : F →SL[σ] E} {y u : F} {v : E}
    {K ε' η : ℝ} (hBy : B y = v) (hB : ‖B‖ ≤ K) (hKε : K * ε' ≤ 1 / 2) (hε' : 0 ≤ ε')
    (hu : ‖u - y‖ ≤ ε' * ‖v‖) (hη : ‖B' - B‖ ≤ η) :
    ‖v - B' u‖ ≤ (2 * K ^ 2 * ε' + η) * ‖u‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hB
  have hy : ‖y‖ ≤ ‖u‖ + ε' * ‖v‖ :=
    (norm_le_insert' y u).trans (by rw [norm_sub_rev]; gcongr)
  -- First, `‖v‖ ≤ 2 K ‖u‖`.
  have hv : ‖v‖ ≤ 2 * K * ‖u‖ := by
    have : ‖v‖ ≤ K * (‖u‖ + ε' * ‖v‖) :=
      calc ‖v‖ = ‖B y‖ := by rw [hBy]
        _ ≤ ‖B‖ * ‖y‖ := B.le_opNorm _
        _ ≤ K * (‖u‖ + ε' * ‖v‖) := mul_le_mul hB hy (norm_nonneg _) hK
    nlinarith [norm_nonneg v, norm_nonneg u]
  have key : v - B' u = B (y - u) + (B - B') u := by
    rw [map_sub, hBy, sub_apply]
    abel
  calc ‖v - B' u‖ ≤ ‖B‖ * ‖y - u‖ + ‖B - B'‖ * ‖u‖ := by
        rw [key]
        exact norm_add_le_of_le (B.le_opNorm _) ((B - B').le_opNorm _)
    _ ≤ K * (ε' * (2 * K * ‖u‖)) + η * ‖u‖ := by
        rw [norm_sub_rev, norm_sub_rev B]
        gcongr
        exact hu.trans (by gcongr)
    _ = (2 * K ^ 2 * ε' + η) * ‖u‖ := by ring

/-- If a perturbation `(ΔA, Δb)` makes `y` an exact solution, `(A + ΔA) y = b + Δb`, then the
residual `b - A y` has norm at most `‖ΔA‖ ‖y‖ + ‖Δb‖`. -/
theorem norm_sub_apply_le_of_add_apply_eq {A ΔA : F →SL[σ] E} {y : F} {b Δb : E}
    (h : (A + ΔA) y = b + Δb) : ‖b - A y‖ ≤ ‖ΔA‖ * ‖y‖ + ‖Δb‖ := by
  rw [add_apply] at h
  have hr : b - A y = ΔA y - Δb :=
    sub_eq_sub_iff_add_eq_add.2 (h.symm.trans (add_comm _ _))
  calc ‖b - A y‖ = ‖ΔA y - Δb‖ := by rw [hr]
    _ ≤ ‖ΔA y‖ + ‖Δb‖ := norm_sub_le _ _
    _ ≤ ‖ΔA‖ * ‖y‖ + ‖Δb‖ := by gcongr; exact ΔA.le_opNorm y

end FirstOrder

end ContinuousLinearMap

end
