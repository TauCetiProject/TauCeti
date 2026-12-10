/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Newton.Limit
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.RootMultigraph

/-!
# Limits of slices of closed two-forms lie on a `J_N`-holomorphic curve

Let `T n` be smooth closed two-forms on `ℂ × ℂ`, with base coordinate `z` and normal coordinate
`w`, vanishing outside the product of `ℂ` with a closed disc of the normal fibre. Over a base point
`z` the normal slice `μ_z = T n (z, w)(∂_x, ∂_y) dw` has moments `M_k = ∫ wᵏ dμ_z` and Newton
coefficients `b_j`, the coefficients of the monic polynomial `P_z` of degree `m` whose roots have
power sums `M_1, …, M_m`. In Taubes's passage from Seiberg–Witten solutions to pseudoholomorphic
curves, `T n` is the dilated cutoff curvature form of a sequence of solutions in a tube about a
curve, and the limiting curve is reconstructed from the limits of the `b_j`.

Under the inputs that the coupled equations supply (the hypotheses of
`TauCeti.exists_strictMono_contDiffOn_newtonCoeff_sliceMoment`: flux `m`, negative parts and
Newton variances tending to zero, the part of `T n` anti-invariant under the complex structures of
`\bar∂ + ν_n W + μ_n \bar W` tending to zero in `Lᵖ`, `p > 2`, and `ν_n`, `μ_n` converging to
Hölder forms `ν₀`, `μ₀`), this file shows that along a subsequence the slices converge to the
counting measures of multisets `R₀(z)` of `m` points whose graph
`{(z, w) : z ∈ U, w ∈ R₀(z)}`, the root multigraph of the limits of the `b_j`, is a curve for the
almost complex structure `J_N = TauCeti.normalModelStructure` of the limiting operator
`\bar∂ + ν₀ W + μ₀ \bar W`
(`TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_sliceMoment_isJHolomorphicOn`):

* for every continuous weight `g`, `∫ g dμ_z` converges locally uniformly to `∑_{w ∈ R₀(z)} g(w)`;
* at every point of a connected open set `U` of the base, the root multigraph is normalized by
  finitely many injective `C¹` `J_N`-holomorphic discs `t ↦ (x + t^(kₐ), vₐ(t))`, with sheet
  numbers `kₐ` and multiplicities `Nₐ`, `∑ Nₐ kₐ = m`, collisions and multiply covered
  components included;
* its part over every compact subset of `U` has finite two-dimensional Hausdorff measure.

The limits of the Newton coefficients are `C¹` classical solutions of the equation of the
elementary symmetric functions of `m` solutions of the limiting operator
(`TauCeti.exists_strictMono_contDiffOn_newtonCoeff_sliceMoment`), which is the input of the
normalization of the root multigraph
(`TauCeti.exists_eq_sum_map_nthRoots_isJHolomorphicOn_of_isPreconnected`,
`TauCeti.hausdorffMeasure_setOf_mem_lt_top_of_isPreconnected`).

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §6.
-/

public section

open Complex Filter Metric Polynomial Set Topology MeasureTheory
open scoped ComplexConjugate NNReal ENNReal ContDiff

namespace TauCeti

/-- **The limits of the slices lie on a `J_N`-holomorphic curve.** Under the hypotheses of
`TauCeti.exists_strictMono_contDiffOn_newtonCoeff_sliceMoment`, with `U` connected,
there are a subsequence and multisets `R₀(z)` of `m` points such that:

* the slices `μ_z` of the subsequence converge to the counting measures of the `R₀(z)`: for every
  continuous weight `g`, `∫ g dμ_z` converges locally uniformly on `U` to `∑_{w ∈ R₀(z)} g(w)`;
* at every point `x ∈ U` the root multigraph `{(y, w) : y ∈ U, w ∈ R₀(y)}` is normalized by
  finitely many injective `C¹` discs `t ↦ (x + t^(kₐ), vₐ(t))` lying over `U`, holomorphic for the
  almost complex structure `J_N` of the limiting operator `\bar∂ + ν₀ W + μ₀ \bar W`, meeting one
  another only over `x`, with sheet numbers `kₐ ≥ 1` and multiplicities `Nₐ ≥ 1`, `∑ Nₐ kₐ = m`,
  all equal to one where the points of `R₀(x)` are distinct;
* the part of the root multigraph over every compact subset of `U` has finite two-dimensional
  Hausdorff measure. -/
theorem exists_strictMono_tendstoLocallyUniformlyOn_sliceMoment_isJHolomorphicOn {R : ℝ}
    {m : ℕ} {p : ℝ≥0} (hp : 2 < p) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {Λ : ℝ≥0} {T : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {L : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {ν μ : ℕ → ℂ → ℂ →L⋆[ℂ] ℂ} {ν₀ μ₀ : ℂ → ℂ →L⋆[ℂ] ℂ} (hTc : ∀ n, ContDiff ℝ ∞ (T n))
    (hT : ∀ n z, ∀ w ∉ closedBall (0 : ℂ) R, T n (z, w) = 0)
    (hdT : ∀ n, ∀ z ∈ U, ∀ w, extDeriv (T n) (z, w) = 0)
    (hL₁ : ∀ n z w v, L n (z, w) (v, 0) = (I • v, 2 * I * (ν n z v * w + μ n z v * conj w)))
    (hL₂ : ∀ n z w v, L n (z, w) (0, v) = (0, I * v)) (hνc : ∀ n, ContinuousOn (ν n) U)
    (hμc : ∀ n, ContinuousOn (μ n) U) (hνΛ : ∀ n, ∀ z ∈ U, ‖ν n z‖ ≤ Λ)
    (hμΛ : ∀ n, ∀ z ∈ U, ‖μ n z‖ ≤ Λ) (hν : TendstoLocallyUniformlyOn ν ν₀ atTop U)
    (hν₀ : ∀ S ⊆ U, IsCompact S → ∃ C, HolderOnWith C ((1 - 2 / p) / m) ν₀ S)
    (hμ : TendstoLocallyUniformlyOn μ μ₀ atTop U)
    (hμ₀ : ∀ S ⊆ U, IsCompact S → ∃ C, HolderOnWith C ((1 - 2 / p) / m) μ₀ S)
    (hm : ∀ n, ∀ z ∈ U, ∫ w, T n (z, w) ![(0, 1), (0, I)] = m)
    (hneg : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ U, ∫ w, max (-T n (z, w) ![(0, 1), (0, I)]) 0 ≤ δ)
    (hvar : ∀ S ⊆ U, IsCompact S → ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ S,
      ∫ w, max (T n (z, w) ![(0, 1), (0, I)]) 0 *
        ‖(newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).eval w‖ ^ 2 ≤ δ)
    (hΔ : ∀ S ⊆ U, IsCompact S → Tendsto (fun n ↦ eLpNorm (fun z ↦
      ∫ w, ‖T n (z, w) - (T n (z, w)).compContinuousLinearMap (L n (z, w))‖) p
        (volume.restrict S)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ : ℂ → Multiset ℂ,
      (∀ z ∈ U, Multiset.card (R₀ z) = m) ∧
      (∀ g : ℂ → ℂ, Continuous g → TendstoLocallyUniformlyOn
        (fun n z ↦ sliceMoment (T (φ n)) g z) (fun z ↦ ((R₀ z).map g).sum) atTop U) ∧
      (∀ x ∈ U, ∃ (ι : Type) (_ : Fintype ι) (k N : ι → ℕ) (v : ι → ℂ → ℂ), ∃ ε > 0, ∃ δ > 0,
        (∀ a, 0 < k a) ∧ (∀ a, 0 < N a) ∧ ∑ a, N a * k a = m ∧
        (∀ s ∈ ball (0 : ℂ) ε, R₀ (x + s) = ∑ a, N a • (nthRoots (k a) s).map (v a)) ∧
        (∀ a, ∀ s ∈ ball (0 : ℂ) ε, ∀ t ∈ nthRoots (k a) s, t ∈ ball (0 : ℂ) δ) ∧
        (∀ a, InjOn (fun t ↦ (x + t ^ k a, v a t)) (ball 0 δ)) ∧
        (∀ a a', a ≠ a' → ∀ t ∈ ball (0 : ℂ) δ, ∀ t' ∈ ball (0 : ℂ) δ, t ≠ 0 →
          (x + t ^ k a, v a t) ≠ (x + t' ^ k a', v a' t')) ∧
        (∀ a, MapsTo (fun t ↦ x + t ^ k a) (ball 0 δ) U) ∧
        (∀ a, ContDiffOn ℝ 1 (v a) (ball 0 δ)) ∧
        (∀ a, IsJHolomorphicOn (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
          (normalModelStructure (ν₀ · 1) (μ₀ · 1)) (fun t ↦ (x + t ^ k a, v a t)) (ball 0 δ)) ∧
        ((R₀ x).Nodup → ∀ a, k a = 1 ∧ N a = 1)) ∧
      ∀ S ⊆ U, IsCompact S → μH[2] {q : ℂ × ℂ | q.1 ∈ S ∧ q.2 ∈ R₀ q.1} < ⊤ := by
  obtain ⟨φ, hφ, c, R₀, hc, hR₀, heq, hslice⟩ :=
    exists_strictMono_contDiffOn_newtonCoeff_sliceMoment hp hU hTc hT hdT hL₁ hL₂ hνc hμc hνΛ hμΛ
      hν hν₀ hμ hμ₀ hm hneg hvar hΔ
  rcases eq_or_ne m 0 with rfl | hm0
  · -- Without roots the root multigraph is empty over `U`.
    have hR₀0 (z : ℂ) (hz : z ∈ U) : R₀ z = 0 := Multiset.card_eq_zero.1 (hR₀ z hz).1
    refine ⟨φ, hφ, R₀, fun z hz ↦ (hR₀ z hz).1, hslice, fun x hx ↦ ?_, fun S hSU _ ↦ ?_⟩
    · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
      refine ⟨Empty, inferInstance, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ id, ε, hε, 1, one_pos,
        by simp, by simp, by simp, fun s hs ↦ ?_, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp⟩
      rw [hR₀0 _ (hεU (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, ← mem_ball_zero_iff]))]
      simp
    · have hempty : {q : ℂ × ℂ | q.1 ∈ S ∧ q.2 ∈ R₀ q.1} = ∅ :=
        eq_empty_of_forall_notMem fun q hq ↦ by
          simpa [hR₀0 q.1 (hSU hq.1)] using hq.2
      simp [hempty]
  -- The Hölder exponent of the limit forms is positive since `m ≠ 0`.
  have hp0 : (0 : ℝ≥0) < p := zero_lt_two.trans hp
  have hα : 0 < (1 - 2 / p) / (m : ℝ≥0) :=
    div_pos (tsub_pos_of_lt ((div_lt_one hp0).2 hp)) (by exact_mod_cast Nat.pos_of_ne_zero hm0)
  have hcU (j : ℕ) (hj : j ∈ Finset.Icc 1 m) := (hc j hj).2
  have heq' (y : ℂ) (hy : y ∈ U) (j : ℕ) (hj : j ∈ Finset.Icc 1 m) := heq j hj y hy
  exact ⟨φ, hφ, R₀, fun z hz ↦ (hR₀ z hz).1, hslice,
    fun x hx ↦ exists_eq_sum_map_nthRoots_isJHolomorphicOn_of_isPreconnected hU hUc hcU hR₀ hα
      hν₀ hμ₀ heq' hx,
    fun S hSU hS ↦ hausdorffMeasure_setOf_mem_lt_top_of_isPreconnected hU hUc hcU hR₀ hα hν₀ hμ₀
      heq' hS hSU⟩

end TauCeti
