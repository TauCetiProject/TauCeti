/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.Matrix.Diagonal
public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Coordinate
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.MeanValue.Infinity
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Matrix.EuclideanLin.QuadraticForm
import TauCeti.Analysis.Normed.Operator.Bilinear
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
* for every order `σ ≥ 1 - t`, with `σ > 0` when `t = 1`, there is a translation `c` with
  `ψ - A - c` of class `O₂(‖x‖ ^ σ)`
  (`TauCeti.exists_forall_isSymbolAtInfinity_sub_of_pullback`, with coordinate-matrix form
  `TauCeti.exists_forall_isSymbolAtInfinity_sub_of_coordinatePullback`). For `t ≠ 1` this is the
  sharp order `1 - t`; for every `t` it gives, for every `ε > 0`, the order `1 - t + ε`
  (`TauCeti.exists_isSymbolAtInfinity_sub_of_pullback`).

This is the rigidity of asymptotically Euclidean coordinates through which the mass of an end is
shown not to depend on its parametrization.

The proof has three steps.

* **The second derivative.** Differentiating the pullback identity gives, by the general identity
  `TauCeti.inner_fderiv_apply_eq_of_pullback`,
  `⟪DG₁(x) a b, c⟫ = ⟪DG₂(ψ x)(Dψ a)(Dψ b), Dψ c⟫ + ⟪G₂(ψ x)(D²ψ(a, b)), Dψ c⟫
    + ⟪G₂(ψ x)(Dψ b), D²ψ(a, c)⟫`.
  As `D²ψ` is symmetric, Koszul's formula recovers
  `2 ⟪G₂(ψ x)(D²ψ(a, b)), Dψ c⟫` from the left side and the first term with permuted arguments,
  as the Christoffel symbols are recovered from the derivatives of a metric
  (`TauCeti.opNorm_le_of_abs_le_of_coercive`). Near infinity both metrics are uniformly
  equivalent to the Euclidean one, so `Dψ` and its inverse are bounded, and
  `D²ψ(x) = O(‖DG₁(x)‖ + ‖DG₂(ψ x)‖) = O(‖x‖ ^ (-t - 1))`
  (`TauCeti.isBigO_fderiv_fderiv_of_pullback`).
* **The linear part.** A map whose derivative is `O(‖x‖ ^ (-t - 1))` converges at infinity at rate
  `‖x‖ ^ (-t)` (`TauCeti.exists_isBigO_sub_rpow_of_isBigO_fderiv`), so `Dψ` tends to a linear map
  `A`. Passing to the limit in the pullback identity, `A` preserves norms.
* **The translation.** Then `D(ψ - A) = O(‖x‖ ^ (-t))`. For `t > 1` the map `ψ - A` converges to
  some `c` at rate `‖x‖ ^ (1 - t)`; for `t ≤ 1` it grows at most like `‖x‖ ^ σ` for every
  `σ ≥ 1 - t` with `σ > 0` (`TauCeti.isBigO_rpow_of_isBigO_fderiv`). Only at `t = 1` is an order
  lost, to a logarithm.

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §3 (the rigidity of asymptotic coordinates).
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §9
  (Theorem 9.5 and its use in Theorem 9.6).

The coordinate-matrix form `TauCeti.exists_forall_isSymbolAtInfinity_sub_of_coordinatePullback` is
adapted from https://github.com/TauCetiProject/TauCeti/pull/59837 (removing the symmetry
hypothesis on the metric coefficients).
-/

public section

open Set Filter Asymptotics Bornology
open scoped Topology RealInnerProductSpace

namespace TauCeti

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Rigidity of the change of coordinates -/

variable [FiniteDimensional ℝ E] {G₁ G₂ : E → E →L[ℝ] E} {ψ : E → E} {t : ℝ}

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
  -- An operator `B` within `1 / 2` of the identity has `|⟪B v, v⟫ - ‖v‖²| ≤ ‖v‖² / 2`.
  have hquad : ∀ {B : E →L[ℝ] E}, ‖B - 1‖ ≤ 1 / 2 → ∀ v, |⟪B v, v⟫ - ‖v‖ ^ 2| ≤ 1 / 2 * ‖v‖ ^ 2 :=
    fun {B} hB v ↦ (B.abs_inner_apply_sub_norm_sq_le v).trans (by gcongr)
  filter_upwards [hnear hG₁, hψlim.eventually (hnear hG₂), hpull] with x h₁ h₂ hx
  -- `‖Dψ v‖² ≤ 2 G₂(Dψ v, Dψ v) = 2 G₁(v, v) ≤ 3 ‖v‖²`, and symmetrically `‖v‖² ≤ 3 ‖Dψ v‖²`.
  have hcomp : ∀ v, ‖fderiv ℝ ψ x v‖ ^ 2 ≤ 3 * ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ 3 * ‖fderiv ℝ ψ x v‖ ^ 2 :=
    fun v ↦ by
      have h₁' := abs_le.1 (hquad h₁ v)
      have h₂' := abs_le.1 (hquad h₂ (fderiv ℝ ψ x v))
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
  · linarith [abs_le.1 (hquad h₂ v)]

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
  have hψlim := tendsto_cobounded_of_isBigO_id hψx
  -- The metrics are differentiable near infinity, with derivatives `O(‖x‖ ^ (-t - 1))`.
  have hd : ∀ {G : E → E →L[ℝ] E}, (IsSymbolAtInfinity 1 (-t) fun x ↦ G x - 1) →
      ∀ᶠ x in cobounded E, DifferentiableAt ℝ G x := fun hG ↦
    (hG.eventually_differentiableAt le_rfl).mono fun _ hx ↦ by simpa using hx.add_const 1
  have hDG₁ := (hG₁.fderiv_of_sub (k := 0)).isBigO
  have hDG₂ := (hG₂.fderiv_of_sub (k := 0)).isBigO
  -- `‖DG₂(ψ x)‖ = O(‖ψ x‖ ^ (-t - 1)) = O(‖x‖ ^ (-t - 1))`, as `‖x‖ = O(‖ψ x‖)`.
  have hDG₂ψ : (fun x ↦ fderiv ℝ G₂ (ψ x)) =O[cobounded E] fun x ↦ ‖x‖ ^ (-t - 1) :=
    (hDG₂.comp_tendsto hψlim).trans (isBigO_norm_comp_rpow_norm_rpow_cobounded hψx (by linarith))
  obtain ⟨C₁, hC₁⟩ := hDG₁.bound
  obtain ⟨C₂, hC₂⟩ := hDG₂ψ.bound
  refine IsBigO.of_bound (6 * (C₁ + 8 * C₂)) ?_
  filter_upwards [eventually_pullback_bounds ht hG₁ hG₂ hψlim hpull, hd hG₁,
    hψlim.eventually (hd hG₂), hψlim.eventually hG₂s,
    Metric.eventually_cobounded_eventually_nhds.2 hpull, hψ, hC₁, hC₂]
    with x ⟨hL, hLinv, hm⟩ hd₁x hd₂x hsymm hnhds hψx2 hC₁x hC₂x
  set L := fderiv ℝ ψ x
  have hL' : ∀ v, ‖L v‖ ≤ 2 * ‖v‖ := fun v ↦ (L.le_opNorm v).trans (by gcongr)
  -- Koszul's formula bounds `D²ψ` by the derivatives of the metrics.
  have hbound := opNorm_le_of_abs_le_of_coercive (L := L) (S := fderiv ℝ (fderiv ℝ ψ) x)
    (B := fun u v ↦ ⟪G₂ (ψ x) u, v⟫)
    (D := fun a b c ↦ ⟪fderiv ℝ G₁ x a b, c⟫ - ⟪fderiv ℝ G₂ (ψ x) (L a) (L b), L c⟫)
    (κ := ‖fderiv ℝ G₁ x‖ + ‖fderiv ℝ G₂ (ψ x)‖ * 8) one_half_pos zero_le_two (by positivity)
    (fun a b ↦ hψx2.isSymmSndFDerivAt (by simp) a b)
    (fun u v ↦ by
      have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsymm u v
      exact (by simpa using h : ⟪G₂ (ψ x) u, v⟫ = ⟪u, G₂ (ψ x) v⟫).trans (real_inner_comm _ _))
    (fun a b c ↦ by
      rw [inner_fderiv_apply_eq_of_pullback hd₁x hd₂x (hψx2.differentiableAt (by norm_num))
        ((hψx2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) hnhds a b c]
      ring)
    (fun a b c ↦ by
      -- `|⟪DG₁ a b, c⟫ - ⟪DG₂(L a, L b), L c⟫| ≤ (‖DG₁‖ + 8 ‖DG₂‖) ‖a‖ ‖b‖ ‖c‖`, as `‖L‖ ≤ 2`.
      have h₂ := (fderiv ℝ G₂ (ψ x)).abs_inner_apply₂_le (L a) (L b) (L c)
      have h₂' : ‖fderiv ℝ G₂ (ψ x)‖ * ‖L a‖ * ‖L b‖ * ‖L c‖ ≤
          ‖fderiv ℝ G₂ (ψ x)‖ * (2 * ‖a‖) * (2 * ‖b‖) * (2 * ‖c‖) := by
        gcongr <;> exact hL' _
      calc |⟪fderiv ℝ G₁ x a b, c⟫ - ⟪fderiv ℝ G₂ (ψ x) (L a) (L b), L c⟫|
          ≤ |⟪fderiv ℝ G₁ x a b, c⟫| + |⟪fderiv ℝ G₂ (ψ x) (L a) (L b), L c⟫| := abs_sub _ _
        _ ≤ ‖fderiv ℝ G₁ x‖ * ‖a‖ * ‖b‖ * ‖c‖ +
            ‖fderiv ℝ G₂ (ψ x)‖ * (2 * ‖a‖) * (2 * ‖b‖) * (2 * ‖c‖) :=
          add_le_add ((fderiv ℝ G₁ x).abs_inner_apply₂_le a b c) (h₂.trans h₂')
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
  have hψlim := tendsto_cobounded_of_isBigO_id hψx
  -- `Dψ` converges to some `A₀` at rate `‖x‖ ^ (-t)`.
  obtain ⟨A₀, hA₀⟩ :=
    exists_isBigO_sub_rpow_of_isBigO_fderiv (Module.one_lt_rank_of_one_lt_finrank hE) ht hdiff hD2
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
      (((hG₂.tendsto_of_sub (by linarith)).comp hψlim).prodMk_nhds hlim)
    have h := tendsto_nhds_unique (h₁.congr' (hpull.mono fun x hx ↦ by simpa using hx u u)) h₂
    simp only [one_apply_eq_self, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.symm
  refine ⟨LinearIsometry.toLinearIsometryEquiv ⟨(A₀ : E →ₗ[ℝ] E), hiso⟩ rfl, ?_⟩
  have hA : ((LinearIsometry.toLinearIsometryEquiv ⟨(A₀ : E →ₗ[ℝ] E), hiso⟩ rfl :
      E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) = A₀ := by
    ext; simp
  rw [hA]
  refine (isSymbolAtInfinity_add_one_iff (k := 0)).2 ⟨?_, hA₀, ?_⟩
  · exact hψ.mono fun x hx ↦ (hx.fderiv_right (m := 1) (by norm_num)).sub contDiffAt_const
  · rw [fderiv_sub_const_fun]
    refine isSymbolAtInfinity_iff.2 ⟨hψ.mono fun x hx ↦
      ((hx.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)), ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa using isBigO_iteratedFDeriv_zero_iff (𝕜 := ℝ) |>.2 hD2

/-- **Changes of asymptotically Euclidean coordinates are rigid motions at infinity, sharp form.**
Let `G₁` and `G₂` be fields of operators on a Euclidean space `E` of dimension at least two,
differing from the identity by symbols of order `-t < 0` and regularity one at infinity, `G₂`
self-adjoint near infinity, so that `⟪G₁ x u, v⟫` and `⟪G₂ y u, v⟫` are asymptotically Euclidean
metrics of order `t`. Let `ψ` be `C²` near infinity, with `‖x‖ = O(‖ψ x‖)`, pulling the second
metric back to the first: `⟪G₁ x u, v⟫ = ⟪G₂ (ψ x) (Dψ u), Dψ v⟫`. Then there is a linear isometry
`A` of `E` such that for every order `σ ≥ 1 - t`, with `σ > 0` when `t = 1`, there is a translation
`c` with `ψ x - A x - c` a symbol of order `σ` and regularity two at infinity. For `t ≠ 1` this
gives the sharp order `σ = 1 - t`; for `t = 1` the order `0` is lost to a logarithm. -/
theorem exists_forall_isSymbolAtInfinity_sub_of_pullback (hE : 1 < Module.finrank ℝ E)
    (ht : 0 < t) (hG₁ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₁ x - 1)
    (hG₂ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₂ x - 1)
    (hG₂s : ∀ᶠ y in cobounded E, IsSelfAdjoint (G₂ y))
    (hψ : ∀ᶠ x in cobounded E, ContDiffAt ℝ 2 ψ x) (hψx : (fun x ↦ x) =O[cobounded E] ψ)
    (hpull : ∀ᶠ x in cobounded E, ∀ u v,
      ⟪G₁ x u, v⟫ = ⟪G₂ (ψ x) (fderiv ℝ ψ x u), fderiv ℝ ψ x v⟫) :
    ∃ A : E ≃ₗᵢ[ℝ] E, ∀ σ, 1 - t ≤ σ → (t = 1 → 0 < σ) → ∃ c : E,
      IsSymbolAtInfinity 2 σ fun x ↦ ψ x - A x - c := by
  obtain ⟨A, hA⟩ := exists_isSymbolAtInfinity_fderiv_sub_of_pullback hE ht hG₁ hG₂ hG₂s hψ hψx hpull
  refine ⟨A, fun σ hσ hσ1 ↦ ?_⟩
  set e : E → E := fun x ↦ ψ x - A x
  have hde : ∀ᶠ x in cobounded E, fderiv ℝ e x = fderiv ℝ ψ x - (A : E →L[ℝ] E) :=
    hψ.mono fun x hx ↦ ((hx.differentiableAt (by norm_num)).hasFDerivAt.sub
      (A : E →L[ℝ] E).hasFDerivAt).fderiv
  have hdiff : ∀ᶠ x in cobounded E, DifferentiableAt ℝ e x :=
    hψ.mono fun x hx ↦ (hx.differentiableAt (by norm_num)).sub
      (A : E →L[ℝ] E).differentiableAt
  have hDe : IsSymbolAtInfinity 1 (-t) (fderiv ℝ e) := hA.congr (hde.mono fun x hx ↦ hx.symm)
  -- The map `e = ψ - A` converges at rate `‖x‖ ^ (1 - t)` if `t > 1`, and is `O(‖x‖ ^ σ)` for
  -- `σ > 0` otherwise.
  obtain ⟨c, hc⟩ : ∃ c : E, (fun x ↦ e x - c) =O[cobounded E] fun x ↦ ‖x‖ ^ σ := by
    rcases lt_or_ge 1 t with h1 | h1
    · obtain ⟨c, hc⟩ := exists_isBigO_sub_rpow_of_isBigO_fderiv
        (Module.one_lt_rank_of_one_lt_finrank hE) (τ := t - 1) (by linarith) hdiff
        (by simpa using hDe.isBigO)
      exact ⟨c, hc.trans (isBigO_norm_rpow_norm_rpow_cobounded (by linarith))⟩
    · have hσ0 : 0 < σ := h1.lt_or_eq.elim (fun h ↦ by linarith) hσ1
      have h := isBigO_rpow_of_isBigO_fderiv hσ0 hdiff
        (hDe.isBigO.trans (isBigO_norm_rpow_norm_rpow_cobounded (by linarith)))
      exact ⟨0, by simpa using h⟩
  refine ⟨c, (isSymbolAtInfinity_add_one_iff (k := 1)).2 ⟨?_, hc, ?_⟩⟩
  · exact hψ.mono fun x hx ↦ (hx.sub (A : E →L[ℝ] E).contDiff.contDiffAt).sub contDiffAt_const
  · rw [fderiv_sub_const_fun]
    exact hDe.mono (by linarith)

/-- **Changes of asymptotically Euclidean coordinates are rigid motions at infinity.** Under the
hypotheses of `TauCeti.exists_forall_isSymbolAtInfinity_sub_of_pullback`, there is a linear
isometry `A` of `E` such that for every `ε > 0` there is a translation `c` with `ψ x - A x - c` a
symbol of order `1 - t + ε` and regularity two at infinity. -/
theorem exists_isSymbolAtInfinity_sub_of_pullback (hE : 1 < Module.finrank ℝ E) (ht : 0 < t)
    (hG₁ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₁ x - 1)
    (hG₂ : IsSymbolAtInfinity 1 (-t) fun x ↦ G₂ x - 1)
    (hG₂s : ∀ᶠ y in cobounded E, IsSelfAdjoint (G₂ y))
    (hψ : ∀ᶠ x in cobounded E, ContDiffAt ℝ 2 ψ x) (hψx : (fun x ↦ x) =O[cobounded E] ψ)
    (hpull : ∀ᶠ x in cobounded E, ∀ u v,
      ⟪G₁ x u, v⟫ = ⟪G₂ (ψ x) (fderiv ℝ ψ x u), fderiv ℝ ψ x v⟫) :
    ∃ A : E ≃ₗᵢ[ℝ] E, ∀ ε > 0, ∃ c : E,
      IsSymbolAtInfinity 2 (1 - t + ε) fun x ↦ ψ x - A x - c := by
  obtain ⟨A, hA⟩ :=
    exists_forall_isSymbolAtInfinity_sub_of_pullback hE ht hG₁ hG₂ hG₂s hψ hψx hpull
  exact ⟨A, fun ε hε ↦ hA _ (by linarith) fun h ↦ by linarith⟩

end

/-- Coordinate-matrix form of rigidity for a pullback between two asymptotically Euclidean metrics
of order `t > 0` in dimension at least two. The transition map differs near infinity from a
Euclidean rigid motion by a symbol of order `σ ≥ 1 - t` (with `σ > 0` when `t = 1`) and regularity
`2`. No symmetry assumption on `g₁` or `g₂` is needed. -/
theorem exists_forall_isSymbolAtInfinity_sub_of_coordinatePullback
    {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ ι → ι → ι → ℝ}
    {ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hι : 1 < Fintype.card ι) (ht : 0 < t)
    (hg₁ : ∀ i j, IsSymbolAtInfinity 1 (-t) fun x ↦ g₁ x i j - (1 : Matrix ι ι ℝ) i j)
    (hg₂ : ∀ i j, IsSymbolAtInfinity 1 (-t) fun x ↦ g₂ x i j - (1 : Matrix ι ι ℝ) i j)
    (hψ : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 ψ x)
    (hψx : (fun x ↦ x) =O[cobounded _] ψ)
    (hpull : g₁ =ᶠ[cobounded _] coordinatePullback ψ g₂) :
    ∃ A : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      ∀ σ, 1 - t ≤ σ → (t = 1 → 0 < σ) → ∃ c : EuclideanSpace ℝ ι,
        IsSymbolAtInfinity 2 σ fun x ↦ ψ x - A x - c := by
  -- Symmetrizing both coefficient fields preserves the pullback identity and the symbol bounds,
  -- and makes `g₂` yield a self-adjoint operator field.
  let sym (g : EuclideanSpace ℝ ι → ι → ι → ℝ) : EuclideanSpace ℝ ι → Matrix ι ι ℝ :=
    fun x i j ↦ (2⁻¹ : ℝ) * (g x i j + g x j i)
  have hsym_decay {g : EuclideanSpace ℝ ι → ι → ι → ℝ}
      (hg : ∀ i j, IsSymbolAtInfinity 1 (-t) fun x ↦ g x i j - (1 : Matrix ι ι ℝ) i j)
      (i j : ι) :
      IsSymbolAtInfinity 1 (-t) fun x ↦ sym g x i j - (1 : Matrix ι ι ℝ) i j := by
    have h1 : (1 : Matrix ι ι ℝ) j i = (1 : Matrix ι ι ℝ) i j := by
      simp [Matrix.one_apply, eq_comm]
    refine IsSymbolAtInfinity.congr (((hg i j).add (hg j i)).const_smul (2⁻¹ : ℝ))
      (.of_forall fun x ↦ ?_)
    simp only [sym, smul_eq_mul, h1]
    ring
  refine exists_forall_isSymbolAtInfinity_sub_of_pullback (by rwa [finrank_euclideanSpace]) ht
    (isSymbolAlong_toEuclideanCLM_sub_one_iff.2 (hsym_decay hg₁))
    (isSymbolAlong_toEuclideanCLM_sub_one_iff.2 (hsym_decay hg₂))
    (.of_forall fun y ↦ IsSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℝ))
      (by ext i j; rw [Matrix.star_apply, star_trivial]; exact congrArg (2⁻¹ * ·) (add_comm _ _)))
    hψ hψx (hpull.mono fun x hx u v ↦ ?_)
  have hpull_sym (i j : ι) : sym g₁ x i j = coordinatePullback ψ (fun y ↦ sym g₂ y) x i j := by
    have hij := (congrFun (congrFun hx i) j).trans (coordinatePullback_apply ψ g₂ x i j)
    have hji := (congrFun (congrFun hx j) i).trans (coordinatePullback_apply ψ g₂ x j i)
    simp only [sym, hij, hji, coordinatePullback_apply]
    rw [Finset.sum_comm (f := fun k l ↦ g₂ (ψ x) k l *
      fderiv ℝ ψ x (EuclideanSpace.single j 1) k * fderiv ℝ ψ x (EuclideanSpace.single i 1) l)]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h1 := Matrix.inner_toEuclideanLin_eq_of_pullback (sym g₁ x) (M₂ := sym g₂ (ψ x))
    (L := (fderiv ℝ ψ x).toLinearMap)
    (fun i j ↦ (hpull_sym i j).trans (coordinatePullback_apply _ _ x i j)) u v
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ) (sym g₁ x),
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ) (sym g₂ (ψ x))] at h1
  simpa only [ContinuousLinearMap.coe_coe] using h1

end TauCeti
