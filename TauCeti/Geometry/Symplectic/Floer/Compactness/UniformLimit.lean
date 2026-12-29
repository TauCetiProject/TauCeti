/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Bubble
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Locally uniform limits of Floer solutions are limits in `C¹`

Let `u_n` be smooth solutions of the Floer equation `(du - X_K)^{0,1} = 0` on an open set
`U ⊆ ℝ × ℝ`, for domain-dependent data on a symplectic vector space `V`. The elliptic estimates for
the derivatives of the `u_n` need a bound on the derivatives to start with, and in general such a
bound fails: spheres bubble off. This file shows that nothing bubbles off when the `u_n` converge
locally uniformly on `U`. Then the derivatives converge too, locally uniformly, and the limit is a
solution. No bound on the energy is assumed, and no taming of the almost complex structures.

The reason is that a bubble is seen at a single point: if the derivatives blew up at points
`z_n → z₀`, the rescaled maps `w ↦ u_n(c_n + ε_n w)`, with `c_n → z₀` and `ε_n → 0`, would converge
to a map whose derivative at `0` has norm one
(`TauCeti.SymplecticForm.exists_tendstoLocallyUniformly_rescale_of_tendsto_norm_fderiv`). But a
locally uniform limit `v` of the `u_n` is continuous, so the rescaled maps converge to the constant
`v z₀`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `not_tendsto_norm_fderiv_atTop_of_tendstoLocallyUniformlyOn`: the derivatives of locally uniformly
  convergent Floer solutions do not blow up at any point.
* `tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn`: a locally uniform limit of Floer
  solutions is a `C¹` solution, and the derivatives converge to its derivative.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 4.2, on rescaling where the derivatives blow up, and
  Appendix B.4, on elliptic bootstrapping.
-/

public section

open Filter Function Metric Set Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ks Kt : ℝ × ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V} {U : Set (ℝ × ℝ)}
  {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V}

/-- **Locally uniformly convergent Floer solutions do not bubble.** Let the perturbation
`Ks ds + Kt dt` be `C²` and `J(z, x)` be `C¹` on `U × V` for an open set `U ⊆ ℝ × ℝ`, and let `u_n`
be maps converging locally uniformly on `U` which for large `n` are smooth solutions of the Floer
equation `(du - X_{Ks,Kt})^{0,1} = 0` for `J(z, u)` on `U`. Then the derivatives `‖du_n(z_n)‖` do
not tend to infinity along any sequence of points `z_n → z₀ ∈ U`. -/
theorem not_tendsto_norm_fderiv_atTop_of_tendstoLocallyUniformlyOn (ω : SymplecticForm V)
    (hU : IsOpen U) (hKs : ContDiffOn ℝ 2 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry Kt) (U ×ˢ univ))
    (hJ : ContDiffOn ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (U ×ˢ univ))
    (hu : ∀ᶠ n in atTop, ContDiffOn ℝ (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ᶠ n in atTop, ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
        (ω.perturbedFDeriv Ks Kt (u n) z : ℝ × ℝ →ₗ[ℝ] V))
    (hlim : TendstoLocallyUniformlyOn u v atTop U) {z : ℕ → ℝ × ℝ} {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U)
    (hz : Tendsto z atTop (𝓝 z₀)) : ¬ Tendsto (fun n ↦ ‖fderiv ℝ (u n) (z n)‖) atTop atTop := by
  intro hblow
  have hUz := hU.mem_nhds hz₀
  have hv : ContinuousAt v z₀ :=
    (hlim.continuousOn (hu.mono fun _ h ↦ h.continuousOn).frequently).continuousAt hUz
  -- On a neighbourhood `U'` of `z₀` the solutions eventually take values near `v z₀`.
  obtain ⟨t, ht, hclose⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hlim 1 one_pos z₀ hz₀
  obtain ⟨U', hU't, hU', hz₀'⟩ := _root_.mem_nhds_iff.1 (inter_mem hUz
    (inter_mem (hU.nhdsWithin_eq hz₀ ▸ ht) (hv.preimage_mem_nhds (ball_mem_nhds _ one_pos))))
  have hU'U : U' ⊆ U := fun y hy ↦ (hU't hy).1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hclose.and (hu.and hfl))
  have hmaps (n : ℕ) : MapsTo (u (n + N)) U' (closedBall (v z₀) 2) := fun y hy ↦ by
    have h₁ := (hN (n + N) (Nat.le_add_left N n)).1 y (hU't hy).2.1
    have h₂ : dist (v y) (v z₀) < 1 := (hU't hy).2.2
    rw [mem_closedBall]
    linarith [dist_triangle (u (n + N) y) (v y) (v z₀), dist_comm (u (n + N) y) (v y)]
  have hsub : U' ×ˢ (univ : Set V) ⊆ U ×ˢ univ := prod_mono hU'U subset_rfl
  obtain ⟨φ, c, ε, b, hφ, -, hc, hε, hb, -, -, -, -, hb0, -⟩ :=
    ω.exists_tendstoLocallyUniformly_rescale_of_tendsto_norm_fderiv (u := fun n ↦ u (n + N))
      (z := fun n ↦ z (n + N)) hU' hz₀' (isCompact_closedBall (v z₀) 2) (hKs.mono hsub)
      (hKt.mono hsub) (hJ.mono hsub) (fun n ↦ (hN _ (Nat.le_add_left N n)).2.1.mono hU'U)
      hmaps (fun n y hy ↦ (hN _ (Nat.le_add_left N n)).2.2 y (hU'U hy))
      (hz.comp (tendsto_add_atTop_nat N)) (hblow.comp (tendsto_add_atTop_nat N))
  -- The rescaled maps converge to the constant `v z₀`, but their limit is not constant.
  have hconst (w : ℝ × ℝ) : b w = v z₀ := tendsto_nhds_unique (hb.tendsto_at w)
    (((hlim.comp_tendsto ((tendsto_add_atTop_nat N).comp
      hφ.tendsto_atTop)).tendstoLocallyUniformly_comp_add_smul hUz hv hc hε).tendsto_at w)
  rw [funext hconst] at hb0
  simp at hb0

/-- **Locally uniform limits of Floer solutions are limits in `C¹`.** Let the perturbation
`Ks ds + Kt dt` be `C²` and `J(z, x)` be `C¹` on `U × V` for an open set `U ⊆ ℝ × ℝ`, and let `u_n`
be maps converging to `v` locally uniformly on `U` which for large `n` are smooth solutions of the
Floer equation `(du - X_{Ks,Kt})^{0,1} = 0` for `J(z, u)` on `U`. Then `v` is a `C¹` solution on `U`
and the derivatives of the `u_n` converge to the derivative of `v`, locally uniformly on `U`. No
bound on the energies or on the derivatives of the `u_n` is assumed. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn (ω : SymplecticForm V)
    (hU : IsOpen U) (hKs : ContDiffOn ℝ 2 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry Kt) (U ×ˢ univ))
    (hJ : ContDiffOn ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (U ×ˢ univ))
    (hu : ∀ᶠ n in atTop, ContDiffOn ℝ (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ᶠ n in atTop, ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
        (ω.perturbedFDeriv Ks Kt (u n) z : ℝ × ℝ →ₗ[ℝ] V))
    (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ContDiffOn ℝ 1 v U ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop U ∧
      ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V) := by
  -- Drop finitely many terms, so that every `u_n` is a solution.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.and hfl)
  have hu' (n : ℕ) := (hN (n + N) (Nat.le_add_left N n)).1
  have hfl' (n : ℕ) := (hN (n + N) (Nat.le_add_left N n)).2
  have hlim' := hlim.comp_tendsto (tendsto_add_atTop_nat N)
  -- The derivatives are bounded on a compact set, uniformly in `n`: otherwise they would blow up.
  have hbd (D : Set (ℝ × ℝ)) (hD : IsCompact D) (hDU : D ⊆ U) :
      ∃ M, ∀ n, ∀ z ∈ D, ‖fderiv ℝ (u (n + N)) z‖ ≤ M := by
    have htail : ∃ m : ℕ, ∀ n ≥ m, ∀ z ∈ D, ‖fderiv ℝ (u (n + N)) z‖ ≤ m := by
      by_contra! hcon
      choose n hn z hzD hz using hcon
      obtain ⟨z₀, hz₀, ψ, hψ, hzψ⟩ := hD.tendsto_subseq hzD
      have hnψ : Tendsto (fun k ↦ n (ψ k)) atTop atTop :=
        (tendsto_atTop_mono hn tendsto_id).comp hψ.tendsto_atTop
      refine ω.not_tendsto_norm_fderiv_atTop_of_tendstoLocallyUniformlyOn hU hKs hKt hJ
        (.of_forall fun k ↦ hu' (n (ψ k))) (.of_forall fun k ↦ hfl' (n (ψ k)))
        (hlim'.comp_tendsto hnψ) (hDU hz₀) hzψ ?_
      exact tendsto_atTop_mono (fun k ↦ (hz (ψ k)).le)
        (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)
    obtain ⟨m, hm⟩ := htail
    choose B hB using fun n ↦ hD.exists_bound_of_continuousOn
      (((hu' n).continuousOn_fderiv_of_isOpen hU (by simp)).mono hDU)
    obtain ⟨M, hM⟩ := ((Finset.range m).image B).exists_le
    refine ⟨max m M, fun n z hz ↦ ?_⟩
    rcases le_or_gt m n with hmn | hmn
    · exact (hm n hmn z hz).trans (le_max_left _ _)
    · exact (hB n z hz).trans ((hM _ (Finset.mem_image_of_mem B (Finset.mem_range.2 hmn))).trans
        (le_max_right _ _))
  obtain ⟨hv, hd, hvfl⟩ := ω.tendstoLocallyUniformlyOn_fderiv_of_floer (hU.prod isOpen_univ) hKs hKt
    hJ hU (fun z hz ↦ ⟨hz, mem_univ _⟩) hu' hfl' hbd fun z hz ↦ hlim'.tendsto_at hz
  refine ⟨hv, ?_, hvfl⟩
  rw [← map_add_atTop_eq_nat N, tendstoLocallyUniformlyOn_map_iff]
  exact hd

end TauCeti.SymplecticForm
