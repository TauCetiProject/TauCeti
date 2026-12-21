/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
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
in which the maps are Floer cylinders on the whole of `ℝ × ℝ`.

The same bounds hold for the readings `w_k ∘ φ` of maps `w_k`, `C³` on a set `U` of the plane, in
a `C³` chart `φ` that maps the half-plane `s > a₀` into `U` and is of period one in `t`, such as
a positive end chart of the pair of pants (`TauCeti.Floer.positiveEndChart`), the chart
`φ'_∞ + (c, 0)` of its output end recentred at `c`, or the chart of an end of a sphere with moving
input ends (`TauCeti.Floer.movingEndChart`): on an end (in the same namespace,
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end`) and on the neck
and beyond it at an end that breaks
(`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_neck`). The PSS-plane
counterpart is, in the namespace `TauCeti.Floer.PSSPlane`,
`exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`.

The bounds on a set `E` of ends that do not break hold with one choice of the constants
(`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_ends`, by
`TauCeti.exists_pos_forall_mem_eventually_le_mul_exp`), and so do the neck bounds of an end that
breaks together with those on `E`
(`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin`, by
`TauCeti.exists_pos_eventually_le_mul_exp_of_neck_of_ends`). Nothing is assumed on the ends
outside `E`, so with the input end at `1` breaking and `E = {∞}` the same theorem bounds maps on
the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), which has no end at `0`.

That the necks and ends of a sequence of maps converging to a configuration broken at an end are
thin, read in end charts, is proved in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.ThinNeck`, by the energy accounting and the
isolation of the orbits along the sequence.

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

omit [FiniteDimensional ℝ V] in
/-- The readings `w_k ∘ φ` of maps `w_k`, `C³` on a set `U` of the plane, in a `C³` chart `φ` that
maps the half-plane `s > a₀` into `U` and is of period one in `t`, are `C³` beyond the height
`max R₁ a₀` and of period one in time, the hypotheses of the half-cylinder bounds
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`. -/
private theorem contDiffOn_comp_and_periodic {ι : Type*} {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ × ℝ}
    (hφ : ContDiff ℝ 3 φ) {a₀ : ℝ} (hφU : ∀ z : ℝ × ℝ, a₀ < z.1 → φ z ∈ U)
    (hφper : ∀ s t, φ (s, t + 1) = φ (s, t)) {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) U) (R₁ : ℝ) :
    (∀ k, ContDiffOn ℝ 3 (w k ∘ φ) {ζ : ℝ × ℝ | max R₁ a₀ < ζ.1}) ∧
      ∀ k s, max R₁ a₀ < s → Periodic (fun t ↦ (w k ∘ φ) (s, t)) 1 :=
  ⟨fun k ↦ (hw k).comp hφ.contDiffOn fun _ hζ ↦ hφU _ ((le_max_right R₁ a₀).trans_lt hζ),
    fun k s _ t ↦ by simp only [comp_apply, hφper]⟩

/-- **Uniform bounds on an end read in a chart.** Let `H`, `J`, `K` and the orbit `y` be as in
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`. Let `φ` be a
`C³` chart that maps the half-plane `s > a₀` into a set `U` of the plane and is of period one in
`t`, such as a positive end chart of the pair of pants (`TauCeti.Floer.positiveEndChart`), the
chart of its output end recentred at `c`, or the chart of an end of a sphere with moving input ends
(`TauCeti.Floer.movingEndChart`). Let `w_k` be `C³` maps on `U` whose readings `w_k ∘ φ` take
values in `K` and solve the Floer equation of `(J, H)` beyond the height `R₁`. Let `c_k` be offsets
with `c_k ≥ 0` for all large `k`, and suppose that for every `δ > 0` and every large `T`, for all
large `k`, on every window `[c_k + T, b] × [0, 1]` the reading is `δ`-close to `y` and has energy
at most `δ`. Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k`, `s ≥ c_k + ρ`
and `t ∈ [0, 1]`, the distance
`‖w_k(φ(s, t)) - y(t)‖ + ‖d(w_k ∘ φ)(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over
`y` is at most `C e^{-κ (s - c_k)}`. The offset `c_k = 0` bounds an end that does not break, and
`c_k = 2 R_k` the end beyond the neck where a map breaks. -/
theorem exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end
    {ι : Type*} {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hy1 : y 1 = y 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (y t)) 1 v = v →
      v = 0)
    {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 3 φ) {a₀ : ℝ}
    (hφU : ∀ z : ℝ × ℝ, a₀ < z.1 → φ z ∈ U) (hφper : ∀ s t, φ (s, t + 1) = φ (s, t))
    {w : ι → ℝ × ℝ → V} {c : ι → ℝ} (hc : ∀ᶠ k in l, 0 ≤ c k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) U)
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ φ) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ φ) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hend : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (c k + T) b ×ˢ Icc 0 1, ‖(w k ∘ φ) z - y z.2‖ ≤ δ) ∧
      ∫ z in Icc (c k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ k in l, ∀ s, c k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ φ) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ φ) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
            C * exp (-(κ * (s - c k))) := by
  obtain ⟨hwr, hwper⟩ := contDiffOn_comp_and_periodic hφ hφU hφper hw R₁
  exact exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end hH
    hHper hW hJ hJper hK hKW hJt hy hy1 hnd hc hwr hwper
    (fun k ζ hζ ↦ hwK k ζ ((le_max_left _ _).trans hζ.le))
    (fun k ζ hζ ↦ hwF k ζ ((le_max_left _ _).trans hζ.le)) hend

/-- **Uniform bounds on the neck and beyond it at an end that breaks, read in a chart.** Let `H`,
`J`, `K` be as in
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck`, and let `x`
and `x₊` be orbits of `H` with `x(1) = x(0)` and `x₊(1) = x₊(0)` whose linearized return maps have
no fixed vector. Let `φ` be a `C³` chart that maps the half-plane `s > a₀` into a set `U` of the
plane and is of period one in `t`, as in
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end`. Let `w_k` be `C³`
maps on `U` whose readings `w_k ∘ φ` take values in `K` and solve the Floer equation of `(J, H)`
beyond the height `R₁`, and let `R_k ≥ 0` be gluing parameters, such that for every `δ > 0` and
every large `T`, for all large `k`:

* on the neck `[T, 2 R_k - T] × [0, 1]`, the reading is `δ`-close to `x` and has energy at most
  `δ`;
* on every window `[2 R_k + T, b] × [0, 1]` beyond the neck, the reading is `δ`-close to `x₊` and
  has energy at most `δ`.

Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k` and `t ∈ [0, 1]`, the
distance `‖w_k(φ(s, t)) - y(t)‖ + ‖d(w_k ∘ φ)(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary
cylinder over the orbit `y` is at most `C e^{-κ (R_k - |s - R_k|)}` for `y = x` and
`|s - R_k| ≤ R_k - ρ`, and at most `C e^{-κ (s - 2 R_k)}` for `y = x₊` and `s ≥ 2 R_k + ρ`. -/
theorem exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_neck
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
    {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 3 φ) {a₀ : ℝ}
    (hφU : ∀ z : ℝ × ℝ, a₀ < z.1 → φ z ∈ U) (hφper : ∀ s t, φ (s, t + 1) = φ (s, t))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) U)
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ φ) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ φ) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖(w k ∘ φ) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1, ‖(w k ∘ φ) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ φ) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ φ) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
              C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ φ) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ φ) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
              C * exp (-(κ * (s - 2 * R k)))) := by
  obtain ⟨hwr, hwper⟩ := contDiffOn_comp_and_periodic hφ hφU hφper hw R₁
  exact exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck hH
    hHper hW hJ hJper hK hKW hJt hx hx1 hnd hxp hxp1 hndp hR hwr hwper
    (fun k ζ hζ ↦ hwK k ζ ((le_max_left _ _).trans hζ.le))
    (fun k ζ hζ ↦ hwF k ζ ((le_max_left _ _).trans hζ.le)) hneck hendp

/-- **Uniform bounds on a set of ends that do not break, read in charts.** Let `E` be a set of
indices of a finite type of ends, and for every `r ∈ E` let `H_r`, `J_r`, `K` be as in
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end`, `y_r` an orbit of
`H_r` with `y_r(1) = y_r(0)` whose linearized return map has no fixed vector, and `ψ_r` a `C³` chart
that maps the half-plane `s > a₀` into a set `U` of the plane and is of period one in `t`. Let `w_k`
be `C³` maps on `U` whose readings `w_k ∘ ψ_r`, for `r ∈ E`, take values in `K` and solve the Floer
equations of `(J_r, H_r)` beyond the height `R₁`, such that the end of every `r ∈ E` beyond `T` is
thin near `y_r`. Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for every `r ∈ E`, all large
`k`, `s ≥ ρ` and `t ∈ [0, 1]`, the bound `C e^{-κ s}` on the distance
`‖w_k(ψ_r(s, t)) - y_r(t)‖ + ‖d(w_k ∘ ψ_r)(s, t) - dt ⊗ X_{H_r,t}(y_r(t))‖` to the stationary
cylinder over `y_r`. Nothing is assumed on the ends outside `E`: on the capped surface `ℂ ∖ {1}`
the end at `0` of the pair of pants is filled in. -/
theorem exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_ends
    {ι : Type*} {l : Filter ι} {ε : Type*} [Finite ε] {E : Set ε} {H : ε → ℝ → V → ℝ}
    {J : ε → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ r ∈ E, ContDiff ℝ 3 (uncurry (H r))) (hHper : ∀ r ∈ E, Periodic (H r) 1)
    (hW : IsOpen W)
    (hJ : ∀ r ∈ E, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ r ∈ E, Periodic (J r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ r ∈ E, ∀ t, ∀ y ∈ K, ω.Tames (J r t y)) {y : ε → ℝ → V}
    (hy : ∀ r ∈ E, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hy1 : ∀ r ∈ E, y r 1 = y r 0)
    (hndy : ∀ r ∈ E, ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H r t)) (y r t)) 1 v = v →
        v = 0)
    {U : Set (ℝ × ℝ)} {ψ : ε → ℝ × ℝ → ℝ × ℝ} (hψ : ∀ r ∈ E, ContDiff ℝ 3 (ψ r)) {a₀ : ℝ}
    (hψU : ∀ r ∈ E, ∀ z : ℝ × ℝ, a₀ < z.1 → ψ r z ∈ U)
    (hψper : ∀ r ∈ E, ∀ s t, ψ r (s, t + 1) = ψ r (s, t))
    {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 3 (w k) U)
    {R₁ : ℝ} (hwK : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ ψ r) ζ ∈ K)
    (hwF : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J r ζ.2 ((w k ∘ ψ r) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ ψ r) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hend : ∀ r ∈ E, ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc T b ×ˢ Icc 0 1, ‖(w k ∘ ψ r) z - y r z.2‖ ≤ δ) ∧
      ∫ z in Icc T b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ ψ r) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ ψ r) (s, t) - y r t‖ +
        ‖fderiv ℝ (w k ∘ ψ r) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C * exp (-(κ * s)) :=
  exists_pos_forall_mem_eventually_le_mul_exp fun r hr ↦ by
    simpa only [zero_add, sub_zero] using
      exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end (hH r hr)
        (hHper r hr) hW (hJ r hr) (hJper r hr) hK hKW (hJt r hr) (hy r hr) (hy1 r hr) (hndy r hr)
        (hψ r hr) (hψU r hr) (hψper r hr) (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl) hw
        (hwK r hr) (hwF r hr) (by simpa only [zero_add] using hend r hr)

/-- **Uniform bounds on the neck and the ends near a configuration broken at an end, read in
charts.** Let `φ` be the chart of the end that breaks, with end data `(J, H)` as in
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_neck` and orbits `x`,
`x₊` of `H`, and let `E` be a set of indices of a finite type of ends that do not break, with charts
`ψ_r`, end data `(J'_r, H'_r)` and orbits `y_r` of `H'_r` as in
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_ends`. All the charts map
the half-plane `s > a₀` into a set `U` of the plane and are of period one in `t`. Let `w_k` be `C³`
maps on `U` whose readings in these charts take values in `K` and solve the Floer equations of the
end data beyond the height `R₁`, and let `R_k ≥ 0` be gluing parameters, such that the neck
`[T, 2 R_k - T]` of the end that breaks is thin near `x`, that end beyond `2 R_k + T` is thin near
`x₊`, and the end of every `r ∈ E` beyond `T` is thin near `y_r`. Then one choice of `C`, `κ > 0`
and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds `C e^{-κ (R_k - |s - R_k|)}` to
the stationary cylinder over `x` on the neck `|s - R_k| ≤ R_k - ρ` of the end that breaks,
`C e^{-κ (s - 2 R_k)}` to that over `x₊` for `s ≥ 2 R_k + ρ` on that end, and `C e^{-κ s}` to that
over `y_r` for `s ≥ ρ` on every end `r ∈ E`.

Nothing is assumed on the ends outside `E`. For a pair of pants broken at its end `q`, `φ = φ'_q`
and `E` consists of the two other ends; along the input-exchange family `φ` is the chart
`φ'_∞ + (c, 0)` of the recentred output end and `E` consists of the two input ends; on the capped
surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), whose end at `0` is filled in, `E = {1}`. -/
theorem exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    {ι : Type*} {l : Filter ι} {ε : Type*} [Finite ε] {E : Set ε} {H' : ε → ℝ → V → ℝ}
    {J' : ε → ℝ → V → AlmostComplexStructure V}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hH' : ∀ r ∈ E, ContDiff ℝ 3 (uncurry (H' r))) (hHper' : ∀ r ∈ E, Periodic (H' r) 1)
    (hJ' : ∀ r ∈ E, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper' : ∀ r ∈ E, Periodic (J' r) 1) (hJt' : ∀ r ∈ E, ∀ t, ∀ y ∈ K, ω.Tames (J' r t y))
    {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (xp t)) 1 v = v → v = 0)
    {y : ε → ℝ → V}
    (hy : ∀ r ∈ E, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H' r t) (y r t)) t)
    (hy1 : ∀ r ∈ E, y r 1 = y r 0)
    (hndy : ∀ r ∈ E, ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H' r t)) (y r t)) 1 v = v →
        v = 0)
    {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 3 φ) {a₀ : ℝ}
    (hφU : ∀ z : ℝ × ℝ, a₀ < z.1 → φ z ∈ U) (hφper : ∀ s t, φ (s, t + 1) = φ (s, t))
    {ψ : ε → ℝ × ℝ → ℝ × ℝ} (hψ : ∀ r ∈ E, ContDiff ℝ 3 (ψ r))
    (hψU : ∀ r ∈ E, ∀ z : ℝ × ℝ, a₀ < z.1 → ψ r z ∈ U)
    (hψper : ∀ r ∈ E, ∀ s t, ψ r (s, t + 1) = ψ r (s, t))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) U)
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ φ) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ φ) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hwK' : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ ψ r) ζ ∈ K)
    (hwF' : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' r ζ.2 ((w k ∘ ψ r) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H' r z.2) (w k ∘ ψ r) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖(w k ∘ φ) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1, ‖(w k ∘ φ) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) z ≤ δ)
    (hend : ∀ r ∈ E, ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc T b ×ˢ Icc 0 1, ‖(w k ∘ ψ r) z - y r z.2‖ ≤ δ) ∧
      ∫ z in Icc T b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H' r z.2) (w k ∘ ψ r) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ φ) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ φ) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
              C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ φ) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ φ) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
              C * exp (-(κ * (s - 2 * R k)))) ∧
      (∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ ψ r) (s, t) - y r t‖ +
          ‖fderiv ℝ (w k ∘ ψ r) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H' r t) (y r t))‖ ≤ C * exp (-(κ * s))) :=
  exists_pos_eventually_le_mul_exp_of_neck_of_ends
    (exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_neck hH hHper hW hJ
      hJper hK hKW hJt hx hx1 hnd hxp hxp1 hndp hφ hφU hφper hR hw hwK hwF hneck hendp)
    (exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_ends hH' hHper' hW hJ'
      hJper' hK hKW hJt' hy hy1 hndy hψ hψU hψper hw hwK' hwF' hend)

end TauCeti.SymplecticForm
