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
in which the maps are Floer cylinders on the whole of `ℝ × ℝ`. Their readings in the end chart of
the PSS plane are, in the namespace `TauCeti.Floer.PSSPlane`,
`exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`.

The neck bounds of an end that breaks and the bounds on a set of ends that do not break hold with
one choice of the constants (`TauCeti.exists_pos_eventually_le_mul_exp_of_neck_of_ends`).

For maps `w_k`, `C³` on a domain `U ⊆ ℝ × ℝ`, read along ends in charts `φ` that map the
half-plane `s > a₀` into `U` and are of period one in `t`, the readings `w_k ∘ φ` are `C³` and of
period one beyond the height `a₀` (`TauCeti.Floer.contDiffOn_comp_and_periodic`). The bounds on a
finite set `E` of ends that do not break, read in charts `φ_r`, hold with one choice of the
constants (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_ends`), and so do those
together with the bounds on the neck of an end `q` that breaks, read in its own chart `ψ`, and
beyond it (in the same namespace,
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin`). The charts are,
for instance, the positive end charts of the pair of pants (`TauCeti.Floer.positiveEndChart`,
`a₀ = 0`), the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)` of its output end recentred at `c`, or the charts of
the ends of a sphere with moving input ends (`TauCeti.Floer.movingEndChart`, `a₀ = 1`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function MeasureTheory Real

namespace TauCeti.Floer

/-- **Readings in an end chart are `C³` and periodic.** Let `φ` be a `C³` chart that maps the
half-plane `s > a₀` into a domain `U` and is of period one in `t`, such as the positive end chart
of an end of the pair of pants (`a₀ = 0`) or the chart of an end of a sphere with moving input ends
(`a₀ = 1`). The reading `w ∘ φ` of a map `w`, `C³` on `U`, is `C³` beyond the height `max R₁ a₀`
and of period one in time there, as the half-cylinder bounds (in the namespace
`TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`) ask. -/
theorem contDiffOn_comp_and_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × ℝ)} {a₀ : ℝ} {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφU : ∀ z : ℝ × ℝ, a₀ < z.1 → φ z ∈ U) (hφper : ∀ s t, φ (s, t + 1) = φ (s, t))
    {w : ℝ × ℝ → E} (hw : ContDiffOn ℝ 3 w U) (R₁ : ℝ) :
    ContDiffOn ℝ 3 (w ∘ φ) {ζ : ℝ × ℝ | max R₁ a₀ < ζ.1} ∧
      ∀ s, max R₁ a₀ < s → Periodic (fun t ↦ (w ∘ φ) (s, t)) 1 :=
  ⟨hw.comp hφ.contDiffOn fun z hz ↦ hφU z ((le_max_right R₁ a₀).trans_lt hz),
    fun s _ t ↦ by simp only [comp_apply, hφper]⟩

end TauCeti.Floer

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


/-- **Uniform bounds on a set of ends that do not break, read in end charts.** Let `w_k` be `C³`
maps on a domain `U ⊆ ℝ × ℝ`, read along the ends `r` of a finite set `E` of ends in `C³` charts
`φ_r` that map the half-plane `s > a₀` into `U` and are of period one in `t`. For every `r ∈ E` let
`H_r`, `J_r`, `K` be as in
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end` and `y_r` an
orbit of `H_r` with `y_r(1) = y_r(0)` whose linearized return map has no fixed vector. Suppose that
the readings `w_k ∘ φ_r` of the ends `r ∈ E` take values in `K` and solve the Floer equations of
`(J_r, H_r)` beyond the height `R₁`, and that for every `δ > 0` and every large `T`, for all large
`k`, on every window `[T, b] × [0, 1]` of every end `r ∈ E` the reading is `δ`-close to `y_r` and
has energy at most `δ`. Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for every `r ∈ E`, all
large `k`, `s ≥ ρ` and `t ∈ [0, 1]`, the bound `C e^{-κ s}` on the distance
`‖w_k(φ_r(s, t)) - y_r(t)‖ + ‖d(w_k ∘ φ_r)(s, t) - dt ⊗ X_{H_r,t}(y_r(t))‖` to the stationary
cylinder over `y_r`. Nothing is assumed on the ends outside `E`. -/
theorem exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_ends
    {α : Type*} {E : Set α} (hE : E.Finite) {U : Set (ℝ × ℝ)} {a₀ : ℝ} {φ : α → ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ r ∈ E, ContDiff ℝ 3 (φ r)) (hφU : ∀ r ∈ E, ∀ z : ℝ × ℝ, a₀ < z.1 → φ r z ∈ U)
    (hφper : ∀ r ∈ E, ∀ s t, φ r (s, t + 1) = φ r (s, t))
    {ι : Type*} {l : Filter ι} {H : α → ℝ → V → ℝ}
    {J : α → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ r ∈ E, ContDiff ℝ 3 (uncurry (H r))) (hHper : ∀ r ∈ E, Periodic (H r) 1)
    (hW : IsOpen W)
    (hJ : ∀ r ∈ E, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ r ∈ E, Periodic (J r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ r ∈ E, ∀ t, ∀ y ∈ K, ω.Tames (J r t y)) {y : α → ℝ → V}
    (hy : ∀ r ∈ E, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hy1 : ∀ r ∈ E, y r 1 = y r 0)
    (hndy : ∀ r ∈ E, ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H r t)) (y r t)) 1 v = v →
        v = 0)
    {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 3 (w k) U) {R₁ : ℝ}
    (hwK : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ φ r) ζ ∈ K)
    (hwF : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J r ζ.2 ((w k ∘ φ r) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ φ r) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hend : ∀ r ∈ E, ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc T b ×ˢ Icc 0 1, ‖(w k ∘ φ r) z - y r z.2‖ ≤ δ) ∧
      ∫ z in Icc T b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ φ r) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ φ r) (s, t) - y r t‖ +
        ‖fderiv ℝ (w k ∘ φ r) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C * exp (-(κ * s)) := by
  -- Each end of `E`, read as a Floer half-cylinder beyond the height `max R₁ a₀`, is bounded with
  -- the offsets `0`; the constants of the finitely many ends are merged.
  refine exists_pos_eventually_le_mul_exp_of_forall_mem hE fun r hr ↦ ?_
  have hreg (k : ι) :=
    Floer.contDiffOn_comp_and_periodic (hφ r hr) (hφU r hr) (hφper r hr) (hw k) R₁
  simpa only [zero_add, sub_zero] using
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end
      (hH r hr) (hHper r hr) hW (hJ r hr) (hJper r hr) hK hKW (hJt r hr) (hy r hr) (hy1 r hr)
      (hndy r hr) (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl) (fun k ↦ (hreg k).1)
      (fun k ↦ (hreg k).2) (fun k ζ hζ ↦ hwK r hr k ζ ((le_max_left _ _).trans hζ.le))
      (fun k ζ hζ ↦ hwF r hr k ζ ((le_max_left _ _).trans hζ.le))
      (by simpa only [zero_add] using hend r hr)

/-- **Uniform bounds on the neck and the ends near a broken configuration, read in end charts.**
Let `w_k` be `C³` maps on a domain `U ⊆ ℝ × ℝ`. Read the end `q` where the maps break in a `C³`
chart `ψ`, and the ends `r` of a finite set `E` of ends in `C³` charts `φ_r`, all of which map
the half-plane `s > a₀` into `U` and are of period one in `t`. For `r = q` and every `r ∈ E` let
`H_r`, `J_r`, `K` be as in
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`. Let `x` and
`x₊` be orbits of `H_q` and, for every `r ∈ E`, `y_r` an orbit of `H_r`, all with `y(1) = y(0)` and
linearized return maps without fixed vectors. Suppose that the readings `w_k ∘ ψ` of `q`, and
`w_k ∘ φ_r` of the ends of `E`, take values in `K` and solve the Floer equations of `(J_q, H_q)`
and of `(J_r, H_r)` beyond the height `R₁`, and let `R_k ≥ 0` be gluing parameters, such that for
every `δ > 0` and every large `T`, for all large `k`:

* on the neck `[T, 2 R_k - T] × [0, 1]` of `q`, the reading is `δ`-close to `x` and has energy at
  most `δ`;
* on every window `[2 R_k + T, b] × [0, 1]` of `q` beyond the neck, the reading is `δ`-close to
  `x₊` and has energy at most `δ`;
* on every window `[T, b] × [0, 1]` of every end `r ∈ E`, the reading is `δ`-close to `y_r` and
  has energy at most `δ`.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck `|s - R_k| ≤ R_k - ρ`
of `q`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for `s ≥ 2 R_k + ρ` on `q`, and `C e^{-κ s}` to
that over `y_r` for `s ≥ ρ` on every end `r ∈ E`. Nothing is assumed on the ends outside
`insert q E`.

The positive end charts `φ'_r` of the pair of pants `S = ℂ ∖ {0, 1}`
(`TauCeti.Floer.positiveEndChart`) map the half-plane `s > 0` into `S`
(`TauCeti.Floer.positiveEndChart_mem_thricePuncturedSphereReal`) and are of period one in `t`
(`TauCeti.Floer.positiveEndChart_add_one`), so they are charts as above with `U = S`, `a₀ = 0`
and `ψ = φ'_q`. For `|c| ≤ 1` so is the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)` of the output end
recentred at `c` (`TauCeti.Floer.positiveEndChart_inf_add_mem_thricePuncturedSphereReal`), along
which the input-exchange family of the pair-of-pants product breaks. For the charts
`TauCeti.Floer.movingEndChart c a` of a sphere with moving input ends (`a₀ = 1`, by
`TauCeti.Floer.movingEndChart_mem_of_one_lt`), with `ψ` the chart of `q` and `E` the ends other
than `q`, and with `X_{H_t}(y(t)) = y'(t)` for the orbits `x`, `x₊` and `y_r`, the bounds are the
neck and end hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`
for the output end `q = none`, and of
`Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds`
for an input end `q = some i`. -/
theorem exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    {α : Type*} {E : Set α} (hE : E.Finite) {U : Set (ℝ × ℝ)} {a₀ : ℝ} {ψ : ℝ × ℝ → ℝ × ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hψU : ∀ z : ℝ × ℝ, a₀ < z.1 → ψ z ∈ U)
    (hψper : ∀ s t, ψ (s, t + 1) = ψ (s, t)) {φ : α → ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ r ∈ E, ContDiff ℝ 3 (φ r)) (hφU : ∀ r ∈ E, ∀ z : ℝ × ℝ, a₀ < z.1 → φ r z ∈ U)
    (hφper : ∀ r ∈ E, ∀ s t, φ r (s, t + 1) = φ r (s, t))
    {ι : Type*} {l : Filter ι} {H : α → ℝ → V → ℝ}
    {J : α → ℝ → V → AlmostComplexStructure V} {q : α}
    (hH : ∀ r ∈ insert q E, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r ∈ insert q E, Periodic (H r) 1) (hW : IsOpen W)
    (hJ : ∀ r ∈ insert q E, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ r ∈ insert q E, Periodic (J r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ r ∈ insert q E, ∀ t, ∀ y ∈ K, ω.Tames (J r t y)) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H q t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H q t)) (x t)) 1 v = v → v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H q t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H q t)) (xp t)) 1 v = v →
        v = 0)
    {y : α → ℝ → V}
    (hy : ∀ r ∈ E, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hy1 : ∀ r ∈ E, y r 1 = y r 0)
    (hndy : ∀ r ∈ E, ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H r t)) (y r t)) 1 v = v →
        v = 0)
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) U) {R₁ : ℝ}
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ ψ) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J q ζ.2 ((w k ∘ ψ) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H q z.2) (w k ∘ ψ) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hwKE : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ φ r) ζ ∈ K)
    (hwFE : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J r ζ.2 ((w k ∘ φ r) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ φ r) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖(w k ∘ ψ) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H q z.2) (w k ∘ ψ) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1, ‖(w k ∘ ψ) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H q z.2) (w k ∘ ψ) z ≤ δ)
    (hend : ∀ r ∈ E, ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc T b ×ˢ Icc 0 1, ‖(w k ∘ φ r) z - y r z.2‖ ≤ δ) ∧
      ∫ z in Icc T b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ φ r) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ ψ) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ ψ) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (x t))‖ ≤
              C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ ψ) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ ψ) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (xp t))‖ ≤
              C * exp (-(κ * (s - 2 * R k)))) ∧
      (∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ φ r) (s, t) - y r t‖ +
          ‖fderiv ℝ (w k ∘ φ r) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C * exp (-(κ * s))) := by
  have hreg (k : ι) := Floer.contDiffOn_comp_and_periodic hψ hψU hψper (hw k) R₁
  have hq := mem_insert q E
  have hqE {r : α} (hr : r ∈ E) : r ∈ insert q E := mem_insert_of_mem q hr
  -- The neck of `q` and that end beyond it, read as a Floer half-cylinder beyond the height
  -- `max R₁ a₀`, and the ends of `E`; the constants of the two are merged.
  exact exists_pos_eventually_le_mul_exp_of_neck_of_ends
    (exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck (hH q hq)
      (hHper q hq) hW (hJ q hq) (hJper q hq) hK hKW (hJt q hq) hx hx1 hnd hxp hxp1 hndp hR
      (fun k ↦ (hreg k).1) (fun k ↦ (hreg k).2)
      (fun k ζ hζ ↦ hwK k ζ ((le_max_left _ _).trans hζ.le))
      (fun k ζ hζ ↦ hwF k ζ ((le_max_left _ _).trans hζ.le)) hneck hendp)
    (exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_ends hE hφ hφU hφper
      (fun r hr ↦ hH r (hqE hr)) (fun r hr ↦ hHper r (hqE hr)) hW (fun r hr ↦ hJ r (hqE hr))
      (fun r hr ↦ hJper r (hqE hr)) hK hKW (fun r hr ↦ hJt r (hqE hr)) hy hy1 hndy hw hwKE hwFE
      hend)

end TauCeti.SymplecticForm
