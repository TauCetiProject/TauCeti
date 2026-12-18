/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck
import TauCeti.Analysis.SpecialFunctions.Exp.Shift

/-!
# Uniform neck and end bounds for families of Floer half-cylinders

Let `g_k` be maps on the half-cylinder `s > R₁` of `ℝ × ℝ`, of period one in `t`, with values in a
compact set `K`, solving the Floer equation `∂_s g + J_t(g) (∂_t g - X_{H_t}(g)) = 0` of the
cylindrical datum `H_t dt` there, in a symplectic inner product space `(V, ω)`. Such families are
the readings, in end coordinates, of maps converging to a configuration that breaks at an end: of
pairs of pants in the positive end charts of the thrice-punctured sphere
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.APriori`), and of PSS planes in the end
lift of the plane (`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.APriori`). To compare such
maps with pre-glued maps, one needs exponential bounds on their necks and ends that are uniform in
`k`. This file proves them, for families whose necks and ends are *thin*: for every `δ > 0` and
every large `T`, for all large `k`, the map is `δ`-close to an orbit and has energy at most `δ` on
the corresponding windows.

* **An end** (in the namespace `TauCeti.SymplecticForm`,
  `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`). If for
  offsets `c_k ≥ 0` every window `[c_k + T, b] × [0, 1]` is thin near an orbit `y`, then `g_k` is
  within `C e^{-κ (s - c_k)}` of the stationary cylinder over `y` in `C¹` for `s ≥ c_k + ρ`. The
  offset `c_k = 0` bounds an end that does not break, and `c_k = 2 R_k` the end beyond a neck.
* **A neck** (in the same namespace,
  `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck`). If the
  neck `[T, 2 R_k - T] × [0, 1]` is thin near an orbit `x` and every window beyond `2 R_k + T` is
  thin near an orbit `x₊`, then `g_k` is within `C e^{-κ (R_k - |s - R_k|)}` of the stationary
  cylinder over `x` for `|s - R_k| ≤ R_k - ρ`, and within `C e^{-κ (s - 2 R_k)}` of that over `x₊`
  for `s ≥ 2 R_k + ρ`.

The constants `C`, `κ > 0` and `ρ ≥ 0` do not depend on `k`. Both bounds are the exponential decay
of Floer necks of small energy
(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`),
applied on the windows `[T, 2 R_k - T]` and `[c_k + T, 2 s - c_k - T]`, the latter centred at the
point `s` where the bound is read. For maps on the whole cylinder with two ends, the corresponding
bounds are
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function MeasureTheory Real

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V} {ι : Type*} {l : Filter ι} {g : ι → ℝ × ℝ → V} {R₁ : ℝ}

/-- The decay of Floer necks of small energy near an orbit `y`
(`exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`) for maps `g_k` on the
half-cylinder `s > R₁`, on every window `[a, b]` with `R₁ < a`. The bound is stated at every rate
`κ' ≤ κ` and every distance `0 ≤ d ≤ min (s - a) (b - s)`, with a nonnegative constant. -/
private theorem exists_pos_forall_norm_sub_add_le_mul_exp
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hy1 : y 1 = y 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (y t)) 1 v = v →
      v = 0)
    (hg : ∀ k, ContDiffOn ℝ 3 (g k) {ζ | R₁ < ζ.1})
    (hgper : ∀ k s, R₁ < s → Periodic (fun t ↦ g k (s, t)) 1)
    (hgK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → g k ζ ∈ K)
    (hgF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 (g k ζ)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (g k) ζ :
        ℝ × ℝ →ₗ[ℝ] V)) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C ≥ 0, ∀ k a b, R₁ < a →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖g k z - y z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (g k) z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ κ' ≤ κ, ∀ d, 0 ≤ d → d ≤ min (s - a) (b - s) →
        ∀ t ∈ Icc (0 : ℝ) 1, ‖g k (s, t) - y t‖ +
          ‖fderiv ℝ (g k) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
              C * exp (-(κ' * d)) := by
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hdec⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min hH hHper hW hJ hJper
      hK hKW hJt hy hy1 hnd
  refine ⟨δ, hδ, ρ, hρ, κ, hκ, max C 0, le_max_right _ _,
    fun k a b ha hclose hE s hs κ' hκ' d hd₀ hd t ht ↦ ?_⟩
  refine (hdec (isOpen_lt continuous_const continuous_fst) (hg k)
    (fun ζ hζ ↦ ha.trans_le hζ.1.1) (fun σ hσ ↦ hgper k σ (ha.trans_le hσ.1))
    (fun σ hσ τ ↦ hgK k (σ, τ) (ha.trans_le hσ.1))
    (fun z hz ↦ hgF k z (ha.trans_le hz.1.1)) hclose hE s hs t ht).trans ?_
  exact mul_le_mul (le_max_left _ _)
    (exp_le_exp.2 (neg_le_neg (mul_le_mul hκ' hd hd₀ hκ.le))) (exp_pos _).le (le_max_right _ _)

/-- **Uniform bounds on a thin end of a family of Floer half-cylinders.** Let `H` be a `C³`
Hamiltonian of period one in time and `J_t(y)` a family of almost complex structures of period one,
`C²` on an open set `W ⊇ ℝ × K` and tamed by `ω` on a compact set `K`, and let `y` be an orbit of
`H` with `y(1) = y(0)` whose linearized return map has no fixed vector, as in
`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`.
Let `g_k` be `C³` maps on the half-cylinder `s > R₁`, of period one in `t`, with values in `K`,
solving the Floer equation of `(J, H)` there. Let `c_k` be offsets with `c_k ≥ 0` for all large
`k`, and suppose that for every `δ > 0` and every large `T`, for all large `k`, on every window
`[c_k + T, b] × [0, 1]` the map `g_k` is `δ`-close to `y` and has energy at most `δ`. Then there
are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k`, `s ≥ c_k + ρ` and `t ∈ [0, 1]`, the
distance `‖g_k(s, t) - y(t)‖ + ‖dg_k(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over
`y` is at most `C e^{-κ (s - c_k)}`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hy1 : y 1 = y 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (y t)) 1 v = v →
      v = 0)
    (hg : ∀ k, ContDiffOn ℝ 3 (g k) {ζ | R₁ < ζ.1})
    (hgper : ∀ k s, R₁ < s → Periodic (fun t ↦ g k (s, t)) 1)
    (hgK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → g k ζ ∈ K)
    (hgF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 (g k ζ)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (g k) ζ :
        ℝ × ℝ →ₗ[ℝ] V))
    {c : ι → ℝ} (hc : ∀ᶠ k in l, 0 ≤ c k)
    (hend : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (c k + T) b ×ˢ Icc 0 1, ‖g k z - y z.2‖ ≤ δ) ∧
      ∫ z in Icc (c k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (g k) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ k in l, ∀ s, c k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖g k (s, t) - y t‖ + ‖fderiv ℝ (g k) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
          C * exp (-(κ * (s - c k))) := by
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, -, hdec⟩ :=
    exists_pos_forall_norm_sub_add_le_mul_exp hH hHper hW hJ hJper hK hKW hJt hy hy1 hnd hg hgper
      hgK hgF
  obtain ⟨T, hT, hTR⟩ := ((hend δ hδ).and ((eventually_gt_atTop R₁).and
    (eventually_ge_atTop 0))).exists
  refine ⟨C * exp (κ * T), κ, hκ, T + ρ, by linarith [hTR.2], ?_⟩
  -- On the window `[c_k + T, 2 s - c_k - T]` centred at `s`, at distance `s - c_k - T` from its
  -- ends.
  filter_upwards [hT, hc] with k hk hck s hs t ht
  have h := hdec k _ _ (by linarith [hTR.1]) (hk (2 * s - (c k + T))).1 (hk _).2 s
    ⟨by linarith, by linarith⟩ κ le_rfl (s - c k - T) (by linarith)
    (le_min (by linarith) (by linarith)) t ht
  rwa [exp_neg_mul_sub, ← mul_assoc] at h

/-- **Uniform bounds on a thin neck of a family of Floer half-cylinders and beyond it.** Let `H`,
`J`, `K` and the maps `g_k` on the half-cylinder `s > R₁` be as in
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`, and let `x`
and `x₊` be orbits of `H` with `x(1) = x(0)` and `x₊(1) = x₊(0)` whose linearized return maps have
no fixed vector. Let `R_k ≥ 0` be gluing parameters such that for every `δ > 0` and every large `T`,
for all large `k`:

* on the neck `[T, 2 R_k - T] × [0, 1]`, the map `g_k` is `δ`-close to `x` and has energy at most
  `δ`;
* on every window `[2 R_k + T, b] × [0, 1]` beyond the neck, it is `δ`-close to `x₊` and has energy
  at most `δ`.

Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k` and `t ∈ [0, 1]`, the
distance `‖g_k(s, t) - y(t)‖ + ‖dg_k(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over
the orbit `y` is at most `C e^{-κ (R_k - |s - R_k|)}` for `y = x` and `|s - R_k| ≤ R_k - ρ`, and at
most `C e^{-κ (s - 2 R_k)}` for `y = x₊` and `s ≥ 2 R_k + ρ`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (xp t)) 1 v = v → v = 0)
    (hg : ∀ k, ContDiffOn ℝ 3 (g k) {ζ | R₁ < ζ.1})
    (hgper : ∀ k s, R₁ < s → Periodic (fun t ↦ g k (s, t)) 1)
    (hgK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → g k ζ ∈ K)
    (hgF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 (g k ζ)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (g k) ζ :
        ℝ × ℝ →ₗ[ℝ] V))
    {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖g k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (g k) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1, ‖g k z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (g k) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖g k (s, t) - x t‖ + ‖fderiv ℝ (g k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
            C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖g k (s, t) - xp t‖ + ‖fderiv ℝ (g k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
            C * exp (-(κ * (s - 2 * R k)))) := by
  -- The decay of necks of small energy near `x` on windows of the half-cylinder, and the bound
  -- beyond the neck from the end bound with offset `2 R_k`.
  obtain ⟨δx, hδx, ρx, hρx, κx, hκx, Cx, -, hdx⟩ :=
    exists_pos_forall_norm_sub_add_le_mul_exp hH hHper hW hJ hJper hK hKW hJt hx hx1 hnd hg hgper
      hgK hgF
  obtain ⟨Cp, κp, hκp, ρp, hρp, hfar⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end hH hHper hW
      hJ hJper hK hKW hJt hxp hxp1 hndp hg hgper hgK hgF (hR.mono fun k hk ↦ by linarith) hendp
  obtain ⟨Tx, hTx, hTxR⟩ := ((hneck δx hδx).and ((eventually_gt_atTop R₁).and
    (eventually_ge_atTop 0))).exists
  set κ := min κx κp
  set C := max (Cx * exp (κ * Tx)) (max Cp 0)
  refine ⟨C, κ, lt_min hκx hκp, max (Tx + ρx) ρp, le_max_of_le_left (by linarith [hTxR.2]), ?_, ?_⟩
  · -- On the neck, the window `[T, 2 R_k - T]`, at distance `R_k - |s - R_k| - T` from `s`.
    filter_upwards [hTx] with k ⟨hclose, hE⟩ s hs t ht
    have hρ := le_max_left (Tx + ρx) ρp
    have habs₁ := neg_abs_le (s - R k)
    have habs₂ := le_abs_self (s - R k)
    have h := hdx k _ _ hTxR.1 hclose hE s ⟨by linarith, by linarith⟩ κ (min_le_left _ _)
      (R k - |s - R k| - Tx) (by linarith) (le_min (by linarith) (by linarith)) t ht
    rw [exp_neg_mul_sub, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · -- Beyond the neck, at the smaller rate and the larger constant.
    filter_upwards [hfar] with k hk s hs t ht
    have hρ := le_max_right (Tx + ρx) ρp
    exact (hk s (by linarith) t ht).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))))
      (exp_pos _).le ((le_max_right _ _).trans (le_max_right _ _)))

end TauCeti.SymplecticForm
