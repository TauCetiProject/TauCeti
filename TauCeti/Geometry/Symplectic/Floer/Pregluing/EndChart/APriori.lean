/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck
import TauCeti.Analysis.SpecialFunctions.Exp.Shift

/-!
# Uniform neck and end bounds along a cylindrical end

Let `w_k` be maps on `ℝ × ℝ` which, beyond a height `R₁`, take values in a compact set `K` and
solve the Floer equation `∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` of a cylindrical datum `H_t dt`
with structures `J_t` tamed on `K`, in a symplectic inner product space `(V, ω)`. These are the
readings of maps on a punctured surface in a cylindrical end chart, such as the positive end
charts of the pair of pants (`TauCeti.Floer.positiveEndChart`) or the end lift of a PSS plane
(`TauCeti.Floer.PSSPlane.cylindricalEndLift`), in which the end is the half-cylinder beyond `R₁`.
The gluing theorem at such an end describes the solutions near the pre-glued maps, which are the
original map up to the height `R - 1` and a translate `v(s - 2R, t)` of a Floer cylinder `v` beyond
`R + 1`. To apply it to a sequence `w_k` converging to a broken configuration, one needs gluing
parameters `R_k` for which the differences from the pre-glued maps are small, and for that,
uniform exponential bounds on the neck and on the end of `w_k`.

The hypotheses say that the neck and the end are thin: for every `δ > 0` and every large `T`, for
all large `k`, `w_k` is `δ`-close to an orbit and has energy at most `δ`

* on the neck `[T, 2 R_k - T] × [0, 1]`, near an orbit `x`;
* on every window `[c_k + T, b] × [0, 1]` beyond an offset `c_k ≥ 0`, near an orbit `y`; the end
  of a map that does not break has `c_k = 0`, and the end beyond the neck has `c_k = 2 R_k`.

Then, with constants `C`, `κ > 0` and `ρ ≥ 0` independent of `k`, for all large `k` the distance
`‖w_k(s, t) - y(t)‖ + ‖dw_k(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over the orbit
`y` is at most

* `C e^{-κ (s - c_k)}` for `s ≥ c_k + ρ` (in the namespace `TauCeti.SymplecticForm`,
  `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`);
* `C e^{-κ (R_k - |s - R_k|)}` for `y = x` on the neck `|s - R_k| ≤ R_k - ρ`, together with
  `C e^{-κ (s - 2 R_k)}` beyond the neck (in the same namespace,
  `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck`).

Both are the exponential decay of Floer necks of small energy
(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`)
on the windows `[T, 2 R_k - T]` and `[c_k + T, 2 s - c_k - T]`, the latter centred at the point
`s` where the bound is read. They are the half-cylinder counterparts of the neck and end bounds for
Floer cylinders near a broken trajectory,
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`,
in which the maps are Floer cylinders on the whole of `ℝ × ℝ`. Their readings in end charts are
the neck bounds of the pair of pants, in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`,
of the output end of the pair of pants recentred at `c`, in the same namespace,
`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_smulRight_le_of_neck`,
and of the PSS plane, in the namespace `TauCeti.Floer.PSSPlane`,
`exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`.

The bounds `C_r e^{-κ_r s}` on finitely many ends that do not break hold with one choice of the
constants (`TauCeti.exists_pos_eventually_le_mul_exp_of_ends`), and so do the neck bounds of an end
that breaks together with them (`TauCeti.exists_pos_eventually_le_mul_exp_of_neck_of_ends`).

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
  {W : Set (ℝ × V)} {K : Set V}

/-- The decay of Floer necks of small energy near an orbit `y`
(`exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`) for maps `w_k` which
solve the Floer equation of `(J, H)` beyond the height `R₁`, on every window `[a, b]` beyond `R₁`.
The bound is stated at every rate `κ' ≤ κ` and every distance `0 ≤ d ≤ min (s - a) (b - s)`, with
a nonnegative constant. -/
private theorem exists_pos_forall_norm_sub_add_le_mul_exp_of_halfCylinder {ι : Type*}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hy1 : y 1 = y 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (y t)) 1 v = v →
      v = 0)
    {w : ι → ℝ × ℝ → V} {R₁ : ℝ} (hw : ∀ k, ContDiffOn ℝ 3 (w k) {ζ : ℝ × ℝ | R₁ < ζ.1})
    (hwper : ∀ k s, R₁ < s → Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → w k ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 (w k ζ)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) ζ : ℝ × ℝ →ₗ[ℝ] V)) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C ≥ 0, ∀ k a b, R₁ < a →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖w k z - y z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ κ' ≤ κ, ∀ d, 0 ≤ d → d ≤ min (s - a) (b - s) →
        ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - y t‖ +
          ‖fderiv ℝ (w k) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
              C * exp (-(κ' * d)) := by
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hdec⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min hH hHper hW hJ hJper
      hK hKW hJt hy hy1 hnd
  refine ⟨δ, hδ, ρ, hρ, κ, hκ, max C 0, le_max_right _ _,
    fun k a b ha hclose hE s hs κ' hκ' d hd₀ hd t ht ↦ ?_⟩
  refine (hdec (isOpen_lt continuous_const continuous_fst) (hw k)
    (fun ζ hζ ↦ ha.trans_le hζ.1.1) (fun σ hσ ↦ hwper k σ (ha.trans_le hσ.1))
    (fun σ hσ τ ↦ hwK k (σ, τ) (ha.trans_le hσ.1))
    (fun z hz ↦ hwF k z (ha.trans_le hz.1.1)) hclose hE s hs t ht).trans ?_
  exact mul_le_mul (le_max_left _ _)
    (exp_le_exp.2 (neg_le_neg (mul_le_mul hκ' hd hd₀ hκ.le))) (exp_pos _).le (le_max_right _ _)

/-- **Uniform bounds along an end.** Let `H` be a `C³` Hamiltonian of period one in time and
`J_t(y)` a family of almost complex structures of period one, `C²` on an open set `W ⊇ ℝ × K` and
tamed by `ω` on a compact set `K`, and let `y` be an orbit of `H` with `y(1) = y(0)` whose
linearized return map has no fixed vector, as in
`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`.
Let `w_k` be maps, `C³` beyond the height `R₁`, with loops of period one there in `K`, which solve
the Floer equation of `(J, H)` beyond `R₁`. Let `c_k` be offsets with `c_k ≥ 0` for all large
`k`, and suppose that for every `δ > 0` and every large `T`, for all large `k`, on every window
`[c_k + T, b] × [0, 1]` the map `w_k` is `δ`-close to `y` and has energy at most `δ`. Then there are
`C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k`, `s ≥ c_k + ρ` and `t ∈ [0, 1]`, the distance
`‖w_k(s, t) - y(t)‖ + ‖dw_k(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over `y` is at
most `C e^{-κ (s - c_k)}`. The offset `c_k = 0` bounds an end that does not break, and
`c_k = 2 R_k` the end beyond the neck where a map breaks. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end
    {ι : Type*} {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hy1 : y 1 = y 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (y t)) 1 v = v →
      v = 0)
    {w : ι → ℝ × ℝ → V} {c : ι → ℝ} (hc : ∀ᶠ k in l, 0 ≤ c k)
    {R₁ : ℝ} (hw : ∀ k, ContDiffOn ℝ 3 (w k) {ζ : ℝ × ℝ | R₁ < ζ.1})
    (hwper : ∀ k s, R₁ < s → Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → w k ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 (w k ζ)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hend : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (c k + T) b ×ˢ Icc 0 1, ‖w k z - y z.2‖ ≤ δ) ∧
      ∫ z in Icc (c k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ k in l, ∀ s, c k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (s, t) - y t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
            C * exp (-(κ * (s - c k))) := by
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, -, hdec⟩ :=
    exists_pos_forall_norm_sub_add_le_mul_exp_of_halfCylinder hH hHper hW hJ hJper hK hKW hJt hy
      hy1 hnd hw hwper hwK hwF
  obtain ⟨T, hT, hTR⟩ := ((hend δ hδ).and (eventually_gt_atTop (max R₁ 0))).exists
  have hR₁ := le_max_left R₁ 0
  have h₀ := le_max_right R₁ 0
  refine ⟨C * exp (κ * T), κ, hκ, T + ρ, by linarith, ?_⟩
  -- On the window `[c_k + T, 2 s - c_k - T]` centred at `s`, at distance `s - c_k - T` from its
  -- ends.
  filter_upwards [hT, hc] with k hk hck s hs t ht
  have h := hdec k _ _ (by linarith) (hk (2 * s - (c k + T))).1 (hk _).2 s
    ⟨by linarith, by linarith⟩ κ le_rfl (s - c k - T) (by linarith)
    (le_min (by linarith) (by linarith)) t ht
  rwa [exp_neg_mul_sub, ← mul_assoc] at h

/-- **Uniform bounds on a neck along an end and beyond it.** Let `H`, `J`, `K` be as in
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`, and let `x`
and `x₊` be orbits of `H` with `x(1) = x(0)` and `x₊(1) = x₊(0)` whose linearized return maps have
no fixed vector. Let `w_k` be maps, `C³` beyond the height `R₁`, with loops of period one there in
`K`, which solve the Floer equation of `(J, H)` beyond `R₁`, and let `R_k ≥ 0` be gluing
parameters, such that for every `δ > 0` and every large `T`, for all large `k`:

* on the neck `[T, 2 R_k - T] × [0, 1]`, `w_k` is `δ`-close to `x` and has energy at most `δ`;
* on every window `[2 R_k + T, b] × [0, 1]` beyond the neck, `w_k` is `δ`-close to `x₊` and has
  energy at most `δ`.

Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k` and `t ∈ [0, 1]`, the
distance `‖w_k(s, t) - y(t)‖ + ‖dw_k(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over
the orbit `y` is at most `C e^{-κ (R_k - |s - R_k|)}` for `y = x` and `|s - R_k| ≤ R_k - ρ`, and at
most `C e^{-κ (s - 2 R_k)}` for `y = x₊` and `s ≥ 2 R_k + ρ`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck
    {ι : Type*} {l : Filter ι}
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
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    {R₁ : ℝ} (hw : ∀ k, ContDiffOn ℝ 3 (w k) {ζ : ℝ × ℝ | R₁ < ζ.1})
    (hwper : ∀ k s, R₁ < s → Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → w k ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 (w k ζ)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1, ‖w k z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (s, t) - x t‖ +
          ‖fderiv ℝ (w k) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
              C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (s, t) - xp t‖ +
          ‖fderiv ℝ (w k) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
              C * exp (-(κ * (s - 2 * R k)))) := by
  -- The decay of necks of small energy near `x` on windows of the end, and the bound beyond the
  -- neck from the end bound with offset `2 R_k`.
  obtain ⟨δx, hδx, ρx, hρx, κx, hκx, Cx, -, hdx⟩ :=
    exists_pos_forall_norm_sub_add_le_mul_exp_of_halfCylinder hH hHper hW hJ hJper hK hKW hJt hx
      hx1 hnd hw hwper hwK hwF
  obtain ⟨Cp, κp, hκp, ρp, hρp, hfar⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end
      hH hHper hW hJ hJper hK hKW hJt hxp hxp1 hndp (hR.mono fun k hk ↦ by linarith) hw hwper
      hwK hwF hendp
  obtain ⟨Tx, hTx, hTxR⟩ := ((hneck δx hδx).and (eventually_gt_atTop (max R₁ 0))).exists
  have hR₁ := le_max_left R₁ 0
  have h₀ := le_max_right R₁ 0
  set κ := min κx κp
  set C := max (Cx * exp (κ * Tx)) (max Cp 0)
  refine ⟨C, κ, lt_min hκx hκp, max (Tx + ρx) ρp, le_max_of_le_left (by linarith), ?_, ?_⟩
  · -- On the neck, the window `[T, 2 R_k - T]`, at distance `R_k - |s - R_k| - T` from `s`.
    filter_upwards [hTx] with k ⟨hclose, hE⟩ s hs t ht
    have hρ := le_max_left (Tx + ρx) ρp
    have habs₁ := neg_abs_le (s - R k)
    have habs₂ := le_abs_self (s - R k)
    have h := hdx k _ _ (by linarith) hclose hE s ⟨by linarith, by linarith⟩ κ (min_le_left _ _)
      (R k - |s - R k| - Tx) (by linarith) (le_min (by linarith) (by linarith)) t ht
    rw [exp_neg_mul_sub, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · -- Beyond the neck, at the smaller rate and the larger constant.
    filter_upwards [hfar] with k hk s hs t ht
    have hρ := le_max_right (Tx + ρx) ρp
    exact (hk s (by linarith) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      (min_le_right _ _) (by linarith))

end TauCeti.SymplecticForm

namespace TauCeti

/-- **One choice of constants on finitely many ends.** Bounds `h_{r,k}(s, t) ≤ C_r e^{-κ_r s}` for
`s ≥ ρ_r`, with rates `κ_r > 0` and heights `ρ_r ≥ 0`, on every end `r` of a set `E` of ends of a
finite type, such as the bounds of `TauCeti.SymplecticForm.`
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end` on the ends
of a punctured surface that do not break, all hold with one constant, one rate and one height: the
largest constant `max C_r 0`, the slowest rate and the largest height over `E`. -/
theorem exists_pos_eventually_le_mul_exp_of_ends {ι α : Type*} [Finite α] {l : Filter ι}
    {E : Set α} {h : α → ι → ℝ → ℝ → ℝ}
    (hB : ∀ r ∈ E, ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      h r k s t ≤ C * exp (-(κ * s))) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      h r k s t ≤ C * exp (-(κ * s)) := by
  classical
  rcases isEmpty_or_nonempty α with hα | ⟨⟨r₀⟩⟩
  · exact ⟨0, 1, one_pos, 0, le_rfl, fun r ↦ isEmptyElim r⟩
  cases nonempty_fintype α
  choose! CB κB hκB ρB hρB hB using hB
  -- The slowest rate, the largest constant and the largest height over the ends of `E`; the
  -- ends outside `E` contribute the neutral values `1` and `0`.
  have hne : (Finset.univ : Finset α).Nonempty := ⟨r₀, Finset.mem_univ _⟩
  set κ := Finset.univ.inf' hne fun r ↦ if r ∈ E then κB r else 1
  set C := Finset.univ.sup' hne fun r ↦ if r ∈ E then max (CB r) 0 else 0
  set ρ := Finset.univ.sup' hne fun r ↦ if r ∈ E then ρB r else 0
  have hκ : 0 < κ := (Finset.lt_inf'_iff _).2 fun r _ ↦ by
    split_ifs with hr
    exacts [hκB r hr, one_pos]
  have hC : 0 ≤ C := (Finset.le_sup'_iff _).2 ⟨r₀, Finset.mem_univ _, by split_ifs <;> simp⟩
  have hρ : 0 ≤ ρ := (Finset.le_sup'_iff _).2 ⟨r₀, Finset.mem_univ _, by
    split_ifs with hr
    exacts [hρB _ hr, le_rfl]⟩
  refine ⟨C, κ, hκ, ρ, hρ, fun r hr ↦ ?_⟩
  have hκr : κ ≤ κB r := by
    simpa only [hr, ↓reduceIte] using Finset.inf'_le (fun r ↦ if r ∈ E then κB r else 1)
      (Finset.mem_univ r)
  have hCr : max (CB r) 0 ≤ C := by
    simpa only [hr, ↓reduceIte] using
      Finset.le_sup' (fun r ↦ if r ∈ E then max (CB r) 0 else 0) (Finset.mem_univ r)
  have hρr : ρB r ≤ ρ := by
    simpa only [hr, ↓reduceIte] using Finset.le_sup' (fun r ↦ if r ∈ E then ρB r else 0)
      (Finset.mem_univ r)
  filter_upwards [hB r hr] with k hk s hs t ht
  exact (hk s (hρr.trans hs) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
    ((le_max_left _ _).trans hCr) hC hκr ((hρB r hr).trans (hρr.trans hs)))

end TauCeti
