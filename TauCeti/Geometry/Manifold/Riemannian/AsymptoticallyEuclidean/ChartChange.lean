/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Calculus.MeanValue.Infinity
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Changes of asymptotically Euclidean coordinates are rigid motions at infinity

Let `E` be a Euclidean space of dimension at least two. A Riemannian metric on the exterior of a
ball in `E` is written here as a field `G` of self-adjoint operators, the metric being
`(u, v) ↦ ⟪G x u, v⟫`; in the standard basis of `EuclideanSpace ℝ (Fin n)`, `G x` is the matrix of
metric coefficients `g_ij(x)` acting on vectors. The metric is asymptotically Euclidean of order
`t > 0` when `G - 1` is `O(‖x‖ ^ (-t))` with first derivatives `O(‖x‖ ^ (-t - 1))`: a symbol of
order `-t` and regularity one at infinity (`TauCeti.IsSymbolAtInfinity 1 (-t)`).

Let `G₁` and `G₂` be two such metrics of order `t`, and let `ψ` be a `C²` map near infinity pulling
the second back to the first, `⟪G₁ x u, v⟫ = ⟪G₂ (ψ x) (Dψ(x) u), Dψ(x) v⟫`, and going off to
infinity at least linearly, `‖x‖ = O(‖ψ x‖)`. Such a `ψ` is the change of coordinates between two
asymptotically Euclidean parametrizations of the same end of a Riemannian manifold. Then `ψ` is a
rigid motion up to lower order terms: there is a linear isometry `A` of `E` such that

* `Dψ - A` is `O₁(‖x‖ ^ (-t))`
  (`TauCeti.exists_isSymbolAtInfinity_fderiv_sub_of_pullback`), and
* for every `ε > 0` there is a translation `c` with `ψ - A - c` of class `O₂(‖x‖ ^ (1 - t + ε))`
  (`TauCeti.exists_isSymbolAtInfinity_sub_of_pullback`).

This is the rigidity of asymptotically Euclidean coordinates through which the mass of an end is
shown not to depend on its parametrization.

The proof has three steps.

* **The second derivative.** Differentiating the pullback identity gives
  `⟪DG₁(x) a b, c⟫ = ⟪DG₂(ψ x)(Dψ a)(Dψ b), Dψ c⟫ + ⟪G₂(ψ x)(D²ψ(a, b)), Dψ c⟫
    + ⟪G₂(ψ x)(Dψ b), D²ψ(a, c)⟫`
  (`TauCeti.inner_fderiv_apply_eq_of_pullback`). As `D²ψ` is symmetric, Koszul's formula recovers
  `2 ⟪G₂(ψ x)(D²ψ(a, b)), Dψ c⟫` from the left side and the first term with permuted arguments,
  as the Christoffel symbols are recovered from the derivatives of a metric
  (`TauCeti.norm_le_of_apply_eq_add`). Near infinity both metrics are uniformly equivalent to the
  Euclidean one, so `Dψ` and its inverse are bounded, and
  `D²ψ(x) = O(‖DG₁(x)‖ + ‖DG₂(ψ x)‖) = O(‖x‖ ^ (-t - 1))`
  (`TauCeti.isBigO_fderiv_fderiv_of_pullback`).
* **The linear part.** A map whose derivative is `O(‖x‖ ^ (-t - 1))` converges at infinity at rate
  `‖x‖ ^ (-t)` (`TauCeti.exists_isBigO_sub_rpow_of_isBigO_fderiv`), so `Dψ` tends to a linear map
  `A`. Passing to the limit in the pullback identity, `A` preserves norms.
* **The translation.** Then `D(ψ - A) = O(‖x‖ ^ (-t))`. For `t > 1` the map `ψ - A` converges to
  some `c` at rate `‖x‖ ^ (1 - t)`; for `t ≤ 1` it grows at most like `‖x‖ ^ (1 - t + ε)`
  (`TauCeti.isBigO_rpow_of_isBigO_fderiv`). The loss of `ε` absorbs the logarithm at `t = 1`.

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §3 (the rigidity of asymptotic coordinates).
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §9
  (Theorem 9.5 and its use in Theorem 9.6).
-/

public section

open Set Filter Asymptotics Bornology
open scoped Topology RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The Koszul formula and the pullback identity -/

/-- **Koszul's formula as an estimate.** Let `S` be a symmetric bilinear map and `B` a symmetric
function of two vectors, coercive with constant `m > 0`, and let `L` be a linear map with right
inverses of norm at most `k`. If `D a b c = B (S a b) (L c) + B (L b) (S a c)` and
`|D a b c| ≤ κ ‖a‖ ‖b‖ ‖c‖`, then `‖S‖ ≤ 3 k κ / (2 m)`. Indeed
`2 B (S a b) (L c) = D a b c + D b a c - D c a b`, as for the Christoffel symbols of a metric in
terms of its derivatives; take `c` with `L c = S a b`. -/
theorem norm_le_of_apply_eq_add {L : E →L[ℝ] E} {S : E →L[ℝ] E →L[ℝ] E} {B : E → E → ℝ}
    {D : E → E → E → ℝ} {m k κ : ℝ} (hm : 0 < m) (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (hS : ∀ a b, S a b = S b a) (hB : ∀ u v, B u v = B v u)
    (hD : ∀ a b c, D a b c = B (S a b) (L c) + B (L b) (S a c))
    (hDκ : ∀ a b c, |D a b c| ≤ κ * ‖a‖ * ‖b‖ * ‖c‖) (hBm : ∀ v, m * ‖v‖ ^ 2 ≤ B v v)
    (hL : ∀ v, ∃ c, L c = v ∧ ‖c‖ ≤ k * ‖v‖) :
    ‖S‖ ≤ 3 * k * κ / (2 * m) := by
  refine S.opNorm_le_bound₂ (by positivity) fun a b ↦ ?_
  obtain ⟨c, hc, hck⟩ := hL (S a b)
  have hkoszul : 2 * B (S a b) (S a b) = D a b c + D b a c - D c a b := by
    rw [hD, hD, hD, hS b a, hS c a, hS c b, hB (L b) (S a c), hc]
    ring
  have h1 : 2 * m * ‖S a b‖ ^ 2 ≤ 3 * k * κ * ‖a‖ * ‖b‖ * ‖S a b‖ := by
    have hD₁ := abs_le.1 (hDκ a b c)
    have hD₂ := abs_le.1 (hDκ b a c)
    have hD₃ := abs_le.1 (hDκ c a b)
    have hc' : κ * ‖a‖ * ‖b‖ * ‖c‖ ≤ κ * ‖a‖ * ‖b‖ * (k * ‖S a b‖) := by gcongr
    nlinarith [hBm (S a b)]
  rcases (norm_nonneg (S a b)).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith

/-- **Differentiating the pullback identity.** If `⟪G₁ y u, v⟫ = ⟪G₂ (ψ y) (Dψ(y) u), Dψ(y) v⟫`
for all `y` near `x`, then
`⟪DG₁(x) a b, c⟫ = ⟪DG₂(ψ x)(Dψ a)(Dψ b), Dψ c⟫ + ⟪G₂(ψ x)(D²ψ(a, b)), Dψ c⟫
  + ⟪G₂(ψ x)(Dψ b), D²ψ(a, c)⟫`. -/
theorem inner_fderiv_apply_eq_of_pullback {G₁ G₂ : E → E →L[ℝ] E} {ψ : E → E} {x : E}
    (hG₁ : DifferentiableAt ℝ G₁ x) (hG₂ : DifferentiableAt ℝ G₂ (ψ x)) (hψ : ContDiffAt ℝ 2 ψ x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, ⟪G₁ y u, v⟫ = ⟪G₂ (ψ y) (fderiv ℝ ψ y u), fderiv ℝ ψ y v⟫)
    (a b c : E) :
    ⟪fderiv ℝ G₁ x a b, c⟫ =
      ⟪fderiv ℝ G₂ (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b), fderiv ℝ ψ x c⟫ +
        ⟪G₂ (ψ x) (fderiv ℝ (fderiv ℝ ψ) x a b), fderiv ℝ ψ x c⟫ +
        ⟪G₂ (ψ x) (fderiv ℝ ψ x b), fderiv ℝ (fderiv ℝ ψ) x a c⟫ := by
  have hψ1 : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hDψ : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x) x :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hG₂ψ := hG₂.hasFDerivAt.comp x hψ1.hasFDerivAt
  -- The two sides of the pullback identity, evaluated at `b` and `c`, have the same derivative.
  have hleft := (hG₁.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).inner ℝ (hasFDerivAt_const c x)
  have hright := (hG₂ψ.clm_apply (hDψ.clm_apply (hasFDerivAt_const b x))).inner ℝ
    (hDψ.clm_apply (hasFDerivAt_const c x))
  have heq := hleft.unique (hright.congr_of_eventuallyEq
    (h.mono fun y hy ↦ by simpa only [Function.comp_apply] using hy b c))
  have := congrArg (fun T ↦ T a) heq
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply, zero_apply,
    fderivInnerCLM_apply, inner_zero_right, Function.comp_apply, add_apply] at this
  rw [this, inner_add_left]
  ring

/-! ### Rigidity of the change of coordinates -/

variable [FiniteDimensional ℝ E] {G₁ G₂ : E → E →L[ℝ] E} {ψ : E → E} {t : ℝ}

omit [FiniteDimensional ℝ E] in
/-- An operator within `1 / 2` of the identity has `|⟪B v, v⟫ - ‖v‖²| ≤ ‖v‖² / 2`. -/
private theorem abs_inner_apply_sub_norm_sq_le {B : E →L[ℝ] E} (hB : ‖B - 1‖ ≤ 1 / 2) (v : E) :
    |⟪B v, v⟫ - ‖v‖ ^ 2| ≤ 1 / 2 * ‖v‖ ^ 2 := by
  have h : ⟪B v, v⟫ - ‖v‖ ^ 2 = ⟪(B - 1) v, v⟫ := by
    rw [sub_apply, one_apply_eq_self, inner_sub_left, real_inner_self_eq_norm_sq]
  rw [h]
  calc |⟪(B - 1) v, v⟫| ≤ ‖(B - 1) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖B - 1‖ * ‖v‖ * ‖v‖ := by gcongr; exact (B - 1).le_opNorm v
    _ ≤ 1 / 2 * ‖v‖ * ‖v‖ := by gcongr
    _ = 1 / 2 * ‖v‖ ^ 2 := by ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `‖x‖ = O(‖ψ x‖)` at infinity, then `ψ` tends to infinity. -/
private theorem tendsto_cobounded_of_isBigO (hψx : (fun x ↦ x) =O[cobounded E] ψ) :
    Tendsto ψ (cobounded E) (cobounded E) := by
  obtain ⟨c, hc, h⟩ := hψx.exists_pos
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ ?_ (tendsto_norm_cobounded_atTop.atTop_div_const hc)
  filter_upwards [h.bound] with x hx
  rw [div_le_iff₀ hc, mul_comm]
  exact hx

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `‖x‖ = O(‖ψ x‖)` at infinity, then `‖ψ x‖ ^ s = O(‖x‖ ^ s)` for `s ≤ 0`. -/
private theorem isBigO_norm_comp_rpow (hψx : (fun x ↦ x) =O[cobounded E] ψ) {s : ℝ}
    (hs : s ≤ 0) : (fun x ↦ ‖ψ x‖ ^ s) =O[cobounded E] fun x ↦ ‖x‖ ^ s := by
  obtain ⟨c, hc, h⟩ := hψx.exists_pos
  refine IsBigO.of_bound (c ^ (-s)) ?_
  filter_upwards [h.bound, eventually_cobounded_le_norm 1] with x hx hx1
  have hx0 : 0 < ‖x‖ / c := div_pos (by linarith) hc
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖ψ x‖ ^ s ≤ (‖x‖ / c) ^ s :=
        Real.rpow_le_rpow_of_nonpos hx0 (by rw [div_le_iff₀ hc, mul_comm]; exact hx) hs
    _ = c ^ (-s) * ‖x‖ ^ s := by
        rw [Real.div_rpow (norm_nonneg _) hc.le, Real.rpow_neg hc.le, div_eq_mul_inv, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- The derivative of an operator field differing from the identity by a symbol of order `-t` and
regularity one is `O(‖x‖ ^ (-t - 1))`, and the field is differentiable near infinity. -/
private theorem isBigO_fderiv_of_isSymbolAtInfinity {G : E → E →L[ℝ] E}
    (hG : IsSymbolAtInfinity 1 (-t) fun x ↦ G x - 1) :
    (fderiv ℝ G =O[cobounded E] fun x ↦ ‖x‖ ^ (-t - 1)) ∧
      ∀ᶠ x in cobounded E, DifferentiableAt ℝ G x := by
  refine ⟨?_, hG.eventually_contDiffAt.mono fun x hx ↦ ?_⟩
  · exact (IsSymbolAtInfinity.fderiv (k := 0) hG).isBigO.congr_left fun x ↦ fderiv_sub_const 1
  · have h := (hx.differentiableAt (by norm_num)).add_const 1
    simp only [sub_add_cancel] at h
    exact h

/-- The common consequences of the hypotheses near infinity: `Dψ` is invertible, with
`‖Dψ‖ ≤ 2` and right inverses of norm at most `2 ‖v‖`, and `G₂ (ψ x)` is coercive with constant
`1 / 2`. -/
private theorem eventually_pullback_bounds (ht : 0 < t)
    (hG₁ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₁ x - 1)
    (hG₂ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₂ x - 1)
    (hψlim : Tendsto ψ (cobounded E) (cobounded E))
    (hpull : ∀ᶠ x in cobounded E, ∀ u v,
      ⟪G₁ x u, v⟫ = ⟪G₂ (ψ x) (fderiv ℝ ψ x u), fderiv ℝ ψ x v⟫) :
    ∀ᶠ x in cobounded E, ‖fderiv ℝ ψ x‖ ≤ 2 ∧
      (∀ v, ∃ c, fderiv ℝ ψ x c = v ∧ ‖c‖ ≤ 2 * ‖v‖) ∧
      ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ ⟪G₂ (ψ x) v, v⟫ := by
  have hnear : ∀ {G : E → E →L[ℝ] E}, (IsSymbolAtInfinity 1 (-t) fun x ↦ G x - 1) →
      ∀ᶠ x in cobounded E, ‖G x - 1‖ ≤ 1 / 2 := fun hG ↦ by
    have h := (hG.tendsto_zero (by linarith)).norm
    rw [norm_zero] at h
    exact (h.eventually (gt_mem_nhds one_half_pos)).mono fun _ hx ↦ hx.le
  filter_upwards [hnear hG₁, hψlim.eventually (hnear hG₂), hpull] with x h₁ h₂ hx
  -- `‖Dψ v‖² ≤ 2 G₂(Dψ v, Dψ v) = 2 G₁(v, v) ≤ 3 ‖v‖²`, and symmetrically `‖v‖² ≤ 3 ‖Dψ v‖²`.
  have hcomp : ∀ v, ‖fderiv ℝ ψ x v‖ ^ 2 ≤ 3 * ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ 3 * ‖fderiv ℝ ψ x v‖ ^ 2 :=
    fun v ↦ by
      have h₁' := abs_le.1 (abs_inner_apply_sub_norm_sq_le h₁ v)
      have h₂' := abs_le.1 (abs_inner_apply_sub_norm_sq_le h₂ (fderiv ℝ ψ x v))
      rw [hx v v] at h₁'
      constructor <;> linarith
  have hsq : ∀ {a b : ℝ}, 0 ≤ b → a ^ 2 ≤ 3 * b ^ 2 → a ≤ 2 * b := fun {a b} hb h ↦ by
    nlinarith [sq_nonneg (a - 2 * b), sq_nonneg (a + 2 * b)]
  have hinj : Function.Injective (fderiv ℝ ψ x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have := (hcomp v).2
    rw [hv, norm_zero] at this
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])
  have hsurj : Function.Surjective (fderiv ℝ ψ x) :=
    LinearMap.surjective_of_injective (f := (fderiv ℝ ψ x : E →ₗ[ℝ] E)) hinj
  refine ⟨(fderiv ℝ ψ x).opNorm_le_bound zero_le_two fun v ↦ hsq (norm_nonneg v) (hcomp v).1,
    fun v ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := hsurj v
    exact ⟨c, rfl, hsq (norm_nonneg _) (hcomp c).2⟩
  · linarith [abs_le.1 (abs_inner_apply_sub_norm_sq_le h₂ v)]

omit [FiniteDimensional ℝ E] in
/-- `|⟪T a b, c⟫| ≤ ‖T‖ ‖a‖ ‖b‖ ‖c‖`. -/
private theorem abs_inner_apply_apply_le (T : E →L[ℝ] E →L[ℝ] E) (a b c : E) :
    |⟪T a b, c⟫| ≤ ‖T‖ * ‖a‖ * ‖b‖ * ‖c‖ :=
  (abs_real_inner_le_norm _ _).trans (by gcongr; exact T.le_opNorm₂ a b)

/-- **The second derivative of a change of asymptotically Euclidean coordinates.** Let `G₁` and
`G₂` be fields of operators differing from the identity by symbols of order `-t < 0` and regularity
one at infinity, `G₂` self-adjoint near infinity, so that `⟪G₁ x u, v⟫` and `⟪G₂ y u, v⟫` are
asymptotically Euclidean metrics. Let `ψ` be `C²` near infinity, with `‖x‖ = O(‖ψ x‖)`, pulling the
second metric back to the first. Then `D²ψ(x) = O(‖x‖ ^ (-t - 1))`. -/
theorem isBigO_fderiv_fderiv_of_pullback (ht : 0 < t)
    (hG₁ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₁ x - 1)
    (hG₂ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₂ x - 1)
    (hG₂s : ∀ᶠ y in cobounded E, IsSelfAdjoint (G₂ y))
    (hψ : ∀ᶠ x in cobounded E, ContDiffAt ℝ 2 ψ x) (hψx : (fun x ↦ x) =O[cobounded E] ψ)
    (hpull : ∀ᶠ x in cobounded E, ∀ u v,
      ⟪G₁ x u, v⟫ = ⟪G₂ (ψ x) (fderiv ℝ ψ x u), fderiv ℝ ψ x v⟫) :
    fderiv ℝ (fderiv ℝ ψ) =O[cobounded E] fun x ↦ ‖x‖ ^ (-t - 1) := by
  have hψlim := tendsto_cobounded_of_isBigO hψx
  obtain ⟨hDG₁, hd₁⟩ := isBigO_fderiv_of_isSymbolAtInfinity hG₁
  obtain ⟨hDG₂, hd₂⟩ := isBigO_fderiv_of_isSymbolAtInfinity hG₂
  -- `‖DG₂(ψ x)‖ = O(‖ψ x‖ ^ (-t - 1)) = O(‖x‖ ^ (-t - 1))`, as `‖x‖ = O(‖ψ x‖)`.
  have hDG₂ψ : (fun x ↦ fderiv ℝ G₂ (ψ x)) =O[cobounded E] fun x ↦ ‖x‖ ^ (-t - 1) :=
    (hDG₂.comp_tendsto hψlim).trans (isBigO_norm_comp_rpow hψx (by linarith))
  obtain ⟨C₁, hC₁⟩ := hDG₁.bound
  obtain ⟨C₂, hC₂⟩ := hDG₂ψ.bound
  refine IsBigO.of_bound (6 * (C₁ + 8 * C₂)) ?_
  filter_upwards [eventually_pullback_bounds ht hG₁ hG₂ hψlim hpull, hd₁, hψlim.eventually hd₂,
    hψlim.eventually hG₂s, Metric.eventually_cobounded_eventually_nhds.2 hpull, hψ, hC₁, hC₂]
    with x ⟨hL, hLinv, hm⟩ hd₁x hd₂x hsymm hnhds hψx2 hC₁x hC₂x
  set L := fderiv ℝ ψ x
  have hL' : ∀ v, ‖L v‖ ≤ 2 * ‖v‖ := fun v ↦ (L.le_opNorm v).trans (by gcongr)
  -- Koszul's formula bounds `D²ψ` by the derivatives of the metrics.
  have hbound := norm_le_of_apply_eq_add (L := L) (S := fderiv ℝ (fderiv ℝ ψ) x)
    (B := fun u v ↦ ⟪G₂ (ψ x) u, v⟫)
    (D := fun a b c ↦ ⟪fderiv ℝ G₁ x a b, c⟫ - ⟪fderiv ℝ G₂ (ψ x) (L a) (L b), L c⟫)
    (κ := ‖fderiv ℝ G₁ x‖ + ‖fderiv ℝ G₂ (ψ x)‖ * 8) one_half_pos zero_le_two (by positivity)
    (fun a b ↦ hψx2.isSymmSndFDerivAt (by simp) a b)
    (fun u v ↦ by
      have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsymm u v
      exact (by simpa using h : ⟪G₂ (ψ x) u, v⟫ = ⟪u, G₂ (ψ x) v⟫).trans (real_inner_comm _ _))
    (fun a b c ↦ by
      rw [inner_fderiv_apply_eq_of_pullback hd₁x hd₂x hψx2 hnhds a b c]
      ring)
    (fun a b c ↦ by
      -- `|⟪DG₁ a b, c⟫ - ⟪DG₂(L a, L b), L c⟫| ≤ (‖DG₁‖ + 8 ‖DG₂‖) ‖a‖ ‖b‖ ‖c‖`, as `‖L‖ ≤ 2`.
      have h₂ := abs_inner_apply_apply_le (fderiv ℝ G₂ (ψ x)) (L a) (L b) (L c)
      have h₂' : ‖fderiv ℝ G₂ (ψ x)‖ * ‖L a‖ * ‖L b‖ * ‖L c‖ ≤
          ‖fderiv ℝ G₂ (ψ x)‖ * (2 * ‖a‖) * (2 * ‖b‖) * (2 * ‖c‖) := by
        gcongr <;> exact hL' _
      calc |⟪fderiv ℝ G₁ x a b, c⟫ - ⟪fderiv ℝ G₂ (ψ x) (L a) (L b), L c⟫|
          ≤ |⟪fderiv ℝ G₁ x a b, c⟫| + |⟪fderiv ℝ G₂ (ψ x) (L a) (L b), L c⟫| := abs_sub _ _
        _ ≤ ‖fderiv ℝ G₁ x‖ * ‖a‖ * ‖b‖ * ‖c‖ +
            ‖fderiv ℝ G₂ (ψ x)‖ * (2 * ‖a‖) * (2 * ‖b‖) * (2 * ‖c‖) :=
          add_le_add (abs_inner_apply_apply_le _ a b c) (h₂.trans h₂')
        _ = (‖fderiv ℝ G₁ x‖ + ‖fderiv ℝ G₂ (ψ x)‖ * 8) * ‖a‖ * ‖b‖ * ‖c‖ := by ring)
    hm hLinv
  calc ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ 3 * 2 * (‖fderiv ℝ G₁ x‖ + ‖fderiv ℝ G₂ (ψ x)‖ * 8) /
        (2 * (1 / 2)) := hbound
    _ = 6 * (‖fderiv ℝ G₁ x‖ + 8 * ‖fderiv ℝ G₂ (ψ x)‖) := by ring
    _ ≤ 6 * (C₁ * ‖‖x‖ ^ (-t - 1)‖ + 8 * (C₂ * ‖‖x‖ ^ (-t - 1)‖)) := by gcongr
    _ = 6 * (C₁ + 8 * C₂) * ‖‖x‖ ^ (-t - 1)‖ := by ring

/-- **The derivative of a change of asymptotically Euclidean coordinates tends to an isometry.**
Under the hypotheses of `TauCeti.isBigO_fderiv_fderiv_of_pullback`, in dimension at least two,
there is a linear isometry `A` of `E` with `Dψ - A` a symbol of order `-t` and regularity one at
infinity: `Dψ(x) - A = O(‖x‖ ^ (-t))` and `D²ψ(x) = O(‖x‖ ^ (-t - 1))`. -/
theorem exists_isSymbolAtInfinity_fderiv_sub_of_pullback (hE : 1 < Module.finrank ℝ E)
    (ht : 0 < t) (hG₁ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₁ x - 1)
    (hG₂ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₂ x - 1)
    (hG₂s : ∀ᶠ y in cobounded E, IsSelfAdjoint (G₂ y))
    (hψ : ∀ᶠ x in cobounded E, ContDiffAt ℝ 2 ψ x) (hψx : (fun x ↦ x) =O[cobounded E] ψ)
    (hpull : ∀ᶠ x in cobounded E, ∀ u v,
      ⟪G₁ x u, v⟫ = ⟪G₂ (ψ x) (fderiv ℝ ψ x u), fderiv ℝ ψ x v⟫) :
    ∃ A : E ≃ₗᵢ[ℝ] E, IsSymbolAtInfinity 1 (-t) fun x ↦ fderiv ℝ ψ x - (A : E →L[ℝ] E) := by
  have hD2 := isBigO_fderiv_fderiv_of_pullback ht hG₁ hG₂ hG₂s hψ hψx hpull
  have hdiff : ∀ᶠ x in cobounded E, DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    hψ.mono fun x hx ↦ (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- `Dψ` converges to some `A₀` at rate `‖x‖ ^ (-t)`.
  obtain ⟨A₀, hA₀⟩ := exists_isBigO_sub_rpow_of_isBigO_fderiv hE ht hdiff hD2
  have hlim : Tendsto (fderiv ℝ ψ) (cobounded E) (𝓝 A₀) := by
    have h := hA₀.trans_tendsto
      ((tendsto_rpow_neg_atTop ht).comp (tendsto_norm_cobounded_atTop (E := E)))
    simpa using h.add_const A₀
  -- Passing to the limit in `⟪G₁ x u, u⟫ = ⟪G₂ (ψ x) (Dψ u), Dψ u⟫` gives `‖u‖² = ‖A₀ u‖²`.
  have hiso : ∀ u, ‖A₀ u‖ = ‖u‖ := fun u ↦ by
    have hF : Continuous fun p : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ ⟪p.1 (p.2 u), p.2 u⟫ :=
      (continuous_fst.clm_apply (continuous_snd.clm_apply continuous_const)).inner
        (continuous_snd.clm_apply continuous_const)
    have h₁ := (hF.tendsto ((1 : E →L[ℝ] E), (1 : E →L[ℝ] E))).comp
      ((hG₁.tendsto_of_sub (by linarith)).prodMk_nhds tendsto_const_nhds)
    have h₂ := (hF.tendsto ((1 : E →L[ℝ] E), A₀)).comp
      (((hG₂.tendsto_of_sub (by linarith)).comp (tendsto_cobounded_of_isBigO hψx)).prodMk_nhds
        hlim)
    have h := tendsto_nhds_unique (h₁.congr' (hpull.mono fun x hx ↦ by simpa using hx u u)) h₂
    simp only [one_apply_eq_self, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.symm
  refine ⟨LinearIsometry.toLinearIsometryEquiv ⟨(A₀ : E →ₗ[ℝ] E), hiso⟩ rfl, ?_⟩
  have hA : ((LinearIsometry.toLinearIsometryEquiv ⟨(A₀ : E →ₗ[ℝ] E), hiso⟩ rfl :
      E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) = A₀ := by
    ext; rfl
  rw [hA]
  refine (isSymbolAtInfinity_add_one_iff (k := 0)).2 ⟨?_, hA₀, ?_⟩
  · exact hψ.mono fun x hx ↦ (hx.fderiv_right (m := 1) (by norm_num)).sub contDiffAt_const
  · rw [show fderiv ℝ (fun x ↦ fderiv ℝ ψ x - A₀) = fderiv ℝ (fderiv ℝ ψ) from
      funext fun x ↦ fderiv_sub_const A₀]
    refine isSymbolAtInfinity_iff.2 ⟨hψ.mono fun x hx ↦
      ((hx.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)), ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa using isBigO_iteratedFDeriv_zero_iff (𝕜 := ℝ) |>.2 hD2

/-- **Changes of asymptotically Euclidean coordinates are rigid motions at infinity.** Let `G₁`
and `G₂` be fields of operators on a Euclidean space `E` of dimension at least two, differing from
the identity by symbols of order `-t < 0` and regularity one at infinity, `G₂` self-adjoint near
infinity, so that `⟪G₁ x u, v⟫` and `⟪G₂ y u, v⟫` are asymptotically Euclidean metrics of order
`t`. Let `ψ` be `C²` near infinity, with `‖x‖ = O(‖ψ x‖)`, pulling the second metric back to the
first: `⟪G₁ x u, v⟫ = ⟪G₂ (ψ x) (Dψ u), Dψ v⟫`. Then there is a linear isometry `A` of `E` such
that for every `ε > 0` there is a translation `c` with `ψ x - A x - c` a symbol of order
`1 - t + ε` and regularity two at infinity. -/
theorem exists_isSymbolAtInfinity_sub_of_pullback (hE : 1 < Module.finrank ℝ E) (ht : 0 < t)
    (hG₁ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₁ x - 1)
    (hG₂ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₂ x - 1)
    (hG₂s : ∀ᶠ y in cobounded E, IsSelfAdjoint (G₂ y))
    (hψ : ∀ᶠ x in cobounded E, ContDiffAt ℝ 2 ψ x) (hψx : (fun x ↦ x) =O[cobounded E] ψ)
    (hpull : ∀ᶠ x in cobounded E, ∀ u v,
      ⟪G₁ x u, v⟫ = ⟪G₂ (ψ x) (fderiv ℝ ψ x u), fderiv ℝ ψ x v⟫) :
    ∃ A : E ≃ₗᵢ[ℝ] E, ∀ ε > 0, ∃ c : E,
      IsSymbolAtInfinity 2 (1 - t + ε) fun x ↦ ψ x - A x - c := by
  obtain ⟨A, hA⟩ := exists_isSymbolAtInfinity_fderiv_sub_of_pullback hE ht hG₁ hG₂ hG₂s hψ hψx hpull
  refine ⟨A, fun ε hε ↦ ?_⟩
  set e : E → E := fun x ↦ ψ x - A x
  have hde : ∀ᶠ x in cobounded E, fderiv ℝ e x = fderiv ℝ ψ x - (A : E →L[ℝ] E) :=
    hψ.mono fun x hx ↦ by
      exact ((hx.differentiableAt (by norm_num)).hasFDerivAt.sub
        (A : E →L[ℝ] E).hasFDerivAt).fderiv
  have hdiff : ∀ᶠ x in cobounded E, DifferentiableAt ℝ e x :=
    hψ.mono fun x hx ↦ (hx.differentiableAt (by norm_num)).sub
      (A : E →L[ℝ] E).differentiableAt
  have hDe : IsSymbolAtInfinity 1 (-t) (fderiv ℝ e) := hA.congr (hde.mono fun x hx ↦ hx.symm)
  -- The map `e = ψ - A` converges at infinity if `t > 1`, and grows slower than `‖x‖ ^ (1 - t + ε)`
  -- otherwise.
  obtain ⟨c, hc⟩ : ∃ c : E, (fun x ↦ e x - c) =O[cobounded E] fun x ↦ ‖x‖ ^ (1 - t + ε) := by
    rcases lt_or_ge 1 t with h1 | h1
    · obtain ⟨c, hc⟩ := exists_isBigO_sub_rpow_of_isBigO_fderiv hE (τ := t - 1)
        (by linarith) hdiff (by simpa using hDe.isBigO)
      exact ⟨c, hc.trans (isBigO_norm_rpow_norm_rpow_cobounded (by linarith))⟩
    · have h := isBigO_rpow_of_isBigO_fderiv (σ := 1 - t + ε) (by linarith) hdiff
        (hDe.isBigO.trans (isBigO_norm_rpow_norm_rpow_cobounded (by linarith)))
      exact ⟨0, by simpa using h⟩
  refine ⟨c, (isSymbolAtInfinity_add_one_iff (k := 1)).2 ⟨?_, hc, ?_⟩⟩
  · exact hψ.mono fun x hx ↦ (hx.sub (A : E →L[ℝ] E).contDiff.contDiffAt).sub contDiffAt_const
  · rw [show fderiv ℝ (fun x ↦ e x - c) = fderiv ℝ e from funext fun x ↦ fderiv_sub_const c]
    exact hDe.mono (by linarith)

end TauCeti
