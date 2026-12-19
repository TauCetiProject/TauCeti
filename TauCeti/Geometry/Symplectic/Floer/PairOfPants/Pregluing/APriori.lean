/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori
import TauCeti.Analysis.SpecialFunctions.Exp.Shift

/-!
# Uniform neck and end bounds near a broken pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and let
`v` be a Floer cylinder breaking off its end `q` at a nondegenerate orbit `x`, with far orbit `x₊`.
The gluing theorem describes the solutions near the pre-glued pairs of pants
`w_R = TauCeti.Floer.preglueEnd q x u v R`, which are `u` up to the height `R - 1` of the end `q`
and the translate `v(s - 2R, t)` beyond `R + 1`. To apply it to a sequence of maps `w_k` on `S`
converging to the broken pair of pants `(u, v)`, one needs gluing parameters `R_k` for which the
differences `w_k - w_{R_k}` are small, and for that, uniform exponential bounds on the neck and on
the ends of `w_k`. This file proves these bounds, for maps whose ends, read in the positive end
charts `φ'_r` (`TauCeti.Floer.positiveEndChart`), solve the Floer equation
`∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` of the end data beyond a height `R₁`, with values there
in a compact set `K` on which the structures are tame, in a symplectic inner product space `(V, ω)`.

The hypotheses say that the neck and the ends are thin: for every `δ > 0` and every large `T`, for
all large `k`, the reading `w_k ∘ φ'_r` is `δ`-close to an orbit and has energy at most `δ` on the
corresponding window,

* on the neck `[T, 2 R_k - T] × [0, 1]` of the end `q`, near `x`;
* on every window `[2 R_k + T, b] × [0, 1]` beyond the neck of the end `q`, near `x₊`;
* on every window `[T, b] × [0, 1]` of an end `r` that does not break, near its orbit `y_r`.

Then, with constants `C`, `κ > 0` and `ρ ≥ 0` independent of `k`, for all large `k` the distance
`‖w_k(φ'_r(s, t)) - y(t)‖ + ‖d(w_k ∘ φ'_r)(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder
over the orbit `y` is at most

* `C e^{-κ (R_k - |s - R_k|)}` for `y = x` on the neck `|s - R_k| ≤ R_k - ρ` of the end `q`
  (in the namespace `TauCeti.SymplecticForm`,
  `exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`);
* `C e^{-κ (s - 2 R_k)}` for `y = x₊` and `s ≥ 2 R_k + ρ` on the end `q`, by the same theorem;
* `C e^{-κ s}` for `y = y_r` and `s ≥ ρ` on an end `r` that does not break (in the same namespace,
  `exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_end`,
  which for an end thin beyond offsets `c_k ≥ 0` gives `C e^{-κ (s - c_k)}` for `s ≥ c_k + ρ`,
  and with `c_k = 2 R_k` the bound beyond the neck).

The bounds on any set `E` of ends that do not break hold with one choice of the constants (in the
same namespace,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_ends`),
and so do the bounds on the neck and beyond it at the end `q` together with those on `E` (in the
same namespace,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`),
the constants of the two being merged by `TauCeti.exists_pos_eventually_le_mul_exp_of_neck_of_ends`.
Nothing is assumed on the ends outside `E` and `q`, so with `q = 1` and `E = {∞}` the same theorem
bounds maps on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), which has no end at
`0`, near a capped surface broken at its input end at `1`.

Each of these bounds is a bound along a cylindrical end of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori` (in the same namespace,
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck` and
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`),
applied to the readings in the end charts, which are `C³` on the half-plane `s > 0` and of period
one in `t`. They come from the exponential decay of Floer necks of small energy
(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`)
on the windows `[T, 2 R_k - T]` and `[c_k + T, 2 s - c_k - T]` of the end charts, the latter
centred at the point `s` where the bound is read. These are the pair-of-pants
counterparts of the neck and end bounds for Floer cylinders near a broken trajectory,
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`.
For a Floer pair of pants whose data are cylindrical on the ends, the readings in the positive end
charts solve the Floer equation of the end data by
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function MeasureTheory Real TauCeti.ThricePuncturedSphere

namespace TauCeti

/-- **One choice of constants for the neck, beyond it and on the ends.** Bounds
`f_k(s, t) ≤ C_A e^{-κ_A (R_k - |s - R_k|)}` on the neck `|s - R_k| ≤ R_k - ρ_A` and
`g_k(s, t) ≤ C_A e^{-κ_A (s - 2 R_k)}` for `s ≥ 2 R_k + ρ_A`, together with bounds
`h_{r,k}(s, t) ≤ C_B e^{-κ_B s}` for `s ≥ ρ_B` on every end `r ∈ E`, all hold with the constant
`max (max C_A C_B) 0`, the slower rate `min κ_A κ_B` and the larger height `max ρ_A ρ_B`. This
merges the neck bounds of an end that breaks with the bounds on the ends that do not. -/
theorem exists_pos_eventually_le_mul_exp_of_neck_of_ends {ι α : Type*} {l : Filter ι}
    {E : Set α} {R : ι → ℝ} {f g : ι → ℝ → ℝ → ℝ} {h : α → ι → ℝ → ℝ → ℝ}
    (hA : ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        f k s t ≤ C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        g k s t ≤ C * exp (-(κ * (s - 2 * R k)))))
    (hB : ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      h r k s t ≤ C * exp (-(κ * s))) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        f k s t ≤ C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        g k s t ≤ C * exp (-(κ * (s - 2 * R k)))) ∧
      (∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        h r k s t ≤ C * exp (-(κ * s))) := by
  obtain ⟨CA, κA, hκA, ρA, hρA, hneckA, hfarA⟩ := hA
  obtain ⟨CB, κB, hκB, ρB, hρB, hB⟩ := hB
  set C := max (max CA CB) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hρA' := le_max_left ρA ρB
  have hρB' := le_max_right ρA ρB
  refine ⟨C, min κA κB, lt_min hκA hκB, max ρA ρB, hρA.trans hρA', ?_, ?_, fun r hr ↦ ?_⟩
  · filter_upwards [hneckA] with k hk s hs t ht
    exact (hk s (by linarith) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
      ((le_max_left _ _).trans (le_max_left _ _)) hC (min_le_left _ _)
      (by linarith [abs_nonneg (s - R k)]))
  · filter_upwards [hfarA] with k hk s hs t ht
    exact (hk s (by linarith) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
      ((le_max_left _ _).trans (le_max_left _ _)) hC (min_le_left _ _) (by linarith))
  · filter_upwards [hB r hr] with k hk s hs t ht
    exact (hk s (hρB'.trans hs) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
      ((le_max_right _ _).trans (le_max_left _ _)) hC (min_le_right _ _)
      (hρB.trans (hρB'.trans hs)))

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V}

omit [FiniteDimensional ℝ V] in
/-- The readings `w_k ∘ φ'_r` of maps on the pair of pants in the positive end chart of `r` are
`C³` beyond the height `max R₁ 0` and of period one in time, the hypotheses of the half-cylinder
bounds `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`. -/
private theorem contDiffOn_comp_positiveEndChart_and_periodic {ι : Type*} (r : Puncture)
    {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal) (R₁ : ℝ) :
    (∀ k, ContDiffOn ℝ 3 (w k ∘ positiveEndChart r) {ζ : ℝ × ℝ | max R₁ 0 < ζ.1}) ∧
      ∀ k s, max R₁ 0 < s → Periodic (fun t ↦ (w k ∘ positiveEndChart r) (s, t)) 1 :=
  ⟨fun k ↦ (hw k).comp (contDiff_positiveEndChart r 3).contDiffOn
    fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right R₁ 0).trans_lt hζ),
    fun k s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one]⟩

/-- **Uniform bounds on an end that does not break.** Let `H` be a `C³` Hamiltonian of period one
in time and `J_t(y)` a family of almost complex structures of period one, `C²` on an open set
`W ⊇ ℝ × K` and tamed by `ω` on a compact set `K`, and let `y` be an orbit of `H` with
`y(1) = y(0)` whose linearized return map has no fixed vector, as in
`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`.
Let `w_k` be `C³` maps on `S = ℂ ∖ {0, 1}` whose readings `w_k ∘ φ'_r` in the positive end chart of
the end `r` take values in `K` and solve the Floer equation of `(J, H)` beyond the height `R₁`.
Let `c_k` be offsets with `c_k ≥ 0` for all large `k`, and suppose that for every `δ > 0` and
every large `T`, for all large `k`, on every window `[c_k + T, b] × [0, 1]` of the end the reading
is `δ`-close to `y` and has energy at most `δ`. Then there are `C`, `κ > 0` and `ρ ≥ 0` such that,
for all large `k`, `s ≥ c_k + ρ` and `t ∈ [0, 1]`, the distance
`‖w_k(φ'_r(s, t)) - y(t)‖ + ‖d(w_k ∘ φ'_r)(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary
cylinder over `y` is at most `C e^{-κ (s - c_k)}`. The offset `c_k = 0` bounds an end that does not
break, and `c_k = 2 R_k` the end beyond the neck where a pair of pants breaks. -/
theorem
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_end
    {ι : Type*} {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hy1 : y 1 = y 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (y t)) 1 v = v →
      v = 0)
    (r : Puncture) {w : ι → ℝ × ℝ → V} {c : ι → ℝ} (hc : ∀ᶠ k in l, 0 ≤ c k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ positiveEndChart r) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ positiveEndChart r) ζ :
        ℝ × ℝ →ₗ[ℝ] V))
    (hend : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (c k + T) b ×ˢ Icc 0 1, ‖(w k ∘ positiveEndChart r) z - y z.2‖ ≤ δ) ∧
      ∫ z in Icc (c k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ positiveEndChart r) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ k in l, ∀ s, c k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
            C * exp (-(κ * (s - c k))) := by
  obtain ⟨hwr, hwper⟩ := contDiffOn_comp_positiveEndChart_and_periodic r hw R₁
  exact exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end hH
    hHper hW hJ hJper hK hKW hJt hy hy1 hnd hc hwr hwper
    (fun k ζ hζ ↦ hwK k ζ ((le_max_left _ _).trans hζ.le))
    (fun k ζ hζ ↦ hwF k ζ ((le_max_left _ _).trans hζ.le)) hend

/-- **Uniform bounds on the neck and beyond it at the end where a pair of pants breaks.** Let `H`,
`J`, `K` be as in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_end`,
and let `x` and `x₊` be orbits of `H` with `x(1) = x(0)` and `x₊(1) = x₊(0)` whose linearized
return maps have no fixed vector. Let `w_k` be `C³` maps on `S = ℂ ∖ {0, 1}` whose readings
`w_k ∘ φ'_q` in the positive end chart of the end `q` take values in `K` and solve the Floer
equation of `(J, H)` beyond the height `R₁`, and let `R_k ≥ 0` be gluing parameters, such that for
every `δ > 0` and every large `T`, for all large `k`:

* on the neck `[T, 2 R_k - T] × [0, 1]`, the reading is `δ`-close to `x` and has energy at most
  `δ`;
* on every window `[2 R_k + T, b] × [0, 1]` beyond the neck, the reading is `δ`-close to `x₊` and
  has energy at most `δ`.

Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k` and `t ∈ [0, 1]`, the
distance `‖w_k(φ'_q(s, t)) - y(t)‖ + ‖d(w_k ∘ φ'_q)(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary
cylinder over the orbit `y` is at most `C e^{-κ (R_k - |s - R_k|)}` for `y = x` and
`|s - R_k| ≤ R_k - ρ`, and at most `C e^{-κ (s - 2 R_k)}` for `y = x₊` and `s ≥ 2 R_k + ρ`. -/
theorem
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck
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
    (q : Puncture) {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart q) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ positiveEndChart q) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ positiveEndChart q) ζ :
        ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖(w k ∘ positiveEndChart q) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ positiveEndChart q) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1, ‖(w k ∘ positiveEndChart q) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ positiveEndChart q) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
              C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart q) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
              C * exp (-(κ * (s - 2 * R k)))) := by
  obtain ⟨hwr, hwper⟩ := contDiffOn_comp_positiveEndChart_and_periodic q hw R₁
  exact exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck hH
    hHper hW hJ hJper hK hKW hJt hx hx1 hnd hxp hxp1 hndp hR hwr hwper
    (fun k ζ hζ ↦ hwK k ζ ((le_max_left _ _).trans hζ.le))
    (fun k ζ hζ ↦ hwF k ζ ((le_max_left _ _).trans hζ.le)) hneck hendp

/-- **Uniform bounds on a set of ends that do not break.** Let `E` be a set of ends of
`S = ℂ ∖ {0, 1}`, and for every `r ∈ E` let `H_r`, `J_r`, `K` be as in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_end` and
`y_r` an orbit of `H_r` with `y_r(1) = y_r(0)` whose linearized return map has no fixed vector. Let
`w_k` be `C³` maps on `S` whose readings `w_k ∘ φ'_r` in the positive end charts of the ends
`r ∈ E` take values in `K` and solve the Floer equations of `(J_r, H_r)` beyond the height `R₁`,
such that the end of every `r ∈ E` beyond `T` is thin near `y_r`. Then one choice of `C`, `κ > 0`
and `ρ ≥ 0` gives, for every `r ∈ E`, all large `k`, `s ≥ ρ` and `t ∈ [0, 1]`, the bound
`C e^{-κ s}` on the distance
`‖w_k(φ'_r(s, t)) - y_r(t)‖ + ‖d(w_k ∘ φ'_r)(s, t) - dt ⊗ X_{H_r,t}(y_r(t))‖` to the stationary
cylinder over `y_r`. Nothing is assumed on the ends outside `E`: on the capped surface `ℂ ∖ {1}`
the end at `0` is filled in. -/
theorem
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_ends
    {ι : Type*} {l : Filter ι} {H : Puncture → ℝ → V → ℝ}
    {J : Puncture → ℝ → V → AlmostComplexStructure V} {E : Set Puncture}
    (hH : ∀ r ∈ E, ContDiff ℝ 3 (uncurry (H r))) (hHper : ∀ r ∈ E, Periodic (H r) 1)
    (hW : IsOpen W)
    (hJ : ∀ r ∈ E, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ r ∈ E, Periodic (J r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ r ∈ E, ∀ t, ∀ y ∈ K, ω.Tames (J r t y)) {y : Puncture → ℝ → V}
    (hy : ∀ r ∈ E, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hy1 : ∀ r ∈ E, y r 1 = y r 0)
    (hndy : ∀ r ∈ E, ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H r t)) (y r t)) 1 v = v →
        v = 0)
    {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    {R₁ : ℝ} (hwK : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hwF : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J r ζ.2 ((w k ∘ positiveEndChart r) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ positiveEndChart r) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hend : ∀ r ∈ E, ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc T b ×ˢ Icc 0 1, ‖(w k ∘ positiveEndChart r) z - y r z.2‖ ≤ δ) ∧
      ∫ z in Icc T b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ positiveEndChart r) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C * exp (-(κ * s)) := by
  classical
  choose! CB κB hκB ρB hρB hB using fun r (hr : r ∈ E) ↦ by
    simpa only [zero_add, sub_zero] using
      exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_end
        (hH r hr) (hHper r hr) hW (hJ r hr) (hJper r hr) hK hKW (hJt r hr) (hy r hr) (hy1 r hr)
        (hndy r hr) r (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl) hw (hwK r hr) (hwF r hr)
        (by simpa only [zero_add] using hend r hr)
  -- The slowest rate, the largest constant and the largest height over the ends of `E`; the
  -- ends outside `E` contribute the neutral values `1` and `0`.
  have hne : (Finset.univ : Finset Puncture).Nonempty := ⟨Puncture.inf, Finset.mem_univ _⟩
  set κ := Finset.univ.inf' hne fun r ↦ if r ∈ E then κB r else 1
  set C := Finset.univ.sup' hne fun r ↦ if r ∈ E then max (CB r) 0 else 0
  set ρ := Finset.univ.sup' hne fun r ↦ if r ∈ E then ρB r else 0
  have hκ : 0 < κ := (Finset.lt_inf'_iff _).2 fun r _ ↦ by
    split_ifs with hr
    exacts [hκB r hr, one_pos]
  have hC : 0 ≤ C :=
    (Finset.le_sup'_iff _).2 ⟨Puncture.inf, Finset.mem_univ _, by split_ifs <;> simp⟩
  have hρ : 0 ≤ ρ := (Finset.le_sup'_iff _).2 ⟨Puncture.inf, Finset.mem_univ _, by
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

/-- **Uniform bounds on the neck and the ends near a broken pair of pants.**
Let `q` be an end of `S = ℂ ∖ {0, 1}` and `E` a set of ends, and let `H_r`, `J_r`, `K` be as in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_end` for
`r = q` and every `r ∈ E`. Let `x` and `x₊` be orbits of `H_q` and, for every `r ∈ E`, `y_r` an
orbit of `H_r`, all with `y(1) = y(0)` and linearized return maps without fixed vectors. Let `w_k`
be `C³` maps on `S` whose readings `w_k ∘ φ'_r` in the positive end charts of `q` and of the ends
of `E` take values in `K` and solve the Floer equations of `(J_r, H_r)` beyond the height `R₁`, and
let `R_k ≥ 0` be gluing parameters, such that the neck `[T, 2 R_k - T]` of the end `q` is thin near
`x`, the end of `q` beyond `2 R_k + T` is thin near `x₊`, and the end of every `r ∈ E` beyond `T`
is thin near `y_r`, as in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`
and `exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_ends`.
Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ` of the end `q`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for
`s ≥ 2 R_k + ρ` on the end `q`, and `C e^{-κ s}` to that over `y_r` for `s ≥ ρ` on every end
`r ∈ E`.

Nothing is assumed on the ends outside `insert q E`. For a pair of pants `E` consists of the two
ends other than `q`. For `q = 1` and `E = {∞}` the theorem bounds maps on the capped surface
`ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), restricted to `S`, broken at their input end at `1`; the
end at `0` is filled in there. -/
theorem
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    {ι : Type*} {l : Filter ι} {H : Puncture → ℝ → V → ℝ}
    {J : Puncture → ℝ → V → AlmostComplexStructure V} {q : Puncture} {E : Set Puncture}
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
    {y : Puncture → ℝ → V}
    (hy : ∀ r ∈ E, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hy1 : ∀ r ∈ E, y r 1 = y r 0)
    (hndy : ∀ r ∈ E, ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H r t)) (y r t)) 1 v = v →
        v = 0)
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    {R₁ : ℝ}
    (hwK : ∀ r ∈ insert q E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hwF : ∀ r ∈ insert q E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J r ζ.2 ((w k ∘ positiveEndChart r) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ positiveEndChart r) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖(w k ∘ positiveEndChart q) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H q z.2) (w k ∘ positiveEndChart q) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1, ‖(w k ∘ positiveEndChart q) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H q z.2) (w k ∘ positiveEndChart q) z ≤ δ)
    (hend : ∀ r ∈ E, ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc T b ×ˢ Icc 0 1, ‖(w k ∘ positiveEndChart r) z - y r z.2‖ ≤ δ) ∧
      ∫ z in Icc T b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ positiveEndChart r) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (x t))‖ ≤
              C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart q) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (xp t))‖ ≤
              C * exp (-(κ * (s - 2 * R k)))) ∧
      (∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C * exp (-(κ * s))) := by
  have hq := mem_insert q E
  have hE {r : Puncture} (hr : r ∈ E) : r ∈ insert q E := mem_insert_of_mem q hr
  exact exists_pos_eventually_le_mul_exp_of_neck_of_ends
    (exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck
      (hH q hq) (hHper q hq) hW (hJ q hq) (hJper q hq) hK hKW (hJt q hq) hx hx1 hnd hxp hxp1 hndp q
      hR hw (hwK q hq) (hwF q hq) hneck hendp)
    (exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_ends
      (fun r hr ↦ hH r (hE hr)) (fun r hr ↦ hHper r (hE hr)) hW (fun r hr ↦ hJ r (hE hr))
      (fun r hr ↦ hJper r (hE hr)) hK hKW (fun r hr ↦ hJt r (hE hr)) hy hy1 hndy hw
      (fun r hr ↦ hwK r (hE hr)) (fun r hr ↦ hwF r (hE hr)) hend)

end SymplecticForm

end TauCeti
