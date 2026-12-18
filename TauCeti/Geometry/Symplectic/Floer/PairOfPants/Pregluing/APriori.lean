/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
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

All three bounds hold with one choice of the constants (in the same namespace,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`).
They are the exponential decay of Floer necks of small energy
(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`)
on the windows `[T, 2 R_k - T]` and `[c_k + T, 2 s - c_k - T]` of the end charts, the latter
centred at the point `s` where the bound is read. These are the pair-of-pants
counterparts of the neck and end bounds for Floer cylinders near a broken trajectory,
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`.
For a Floer pair of pants whose data are cylindrical on the ends, the readings in the positive end
charts solve the Floer equation of the end data by
`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart`.

That the necks and ends of a sequence of Floer pairs of pants converging to a broken pair of pants
are thin is proved in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.ThinNeck`, by the
energy accounting and the isolation of the orbits along the sequence.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function MeasureTheory Real TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V}

/-- The decay of Floer necks of small energy near an orbit `y`
(`exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`) for the readings
`w_k ∘ φ'_r` of maps on the pair of pants in the positive end chart of `r`, on every window
`[a, b]` beyond the height `max R₁ 0` past which they solve the Floer equation of `(J, H)`. The
bound is stated at every rate `κ' ≤ κ` and every distance `0 ≤ d ≤ min (s - a) (b - s)`, with a
nonnegative constant. -/
private theorem exists_pos_forall_norm_comp_positiveEndChart_sub_add_le_mul_exp {ι : Type*}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hy1 : y 1 = y 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (y t)) 1 v = v →
      v = 0)
    (r : Puncture) {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ positiveEndChart r) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ positiveEndChart r) ζ :
        ℝ × ℝ →ₗ[ℝ] V)) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C ≥ 0, ∀ k a b, max R₁ 0 < a →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖(w k ∘ positiveEndChart r) z - y z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ positiveEndChart r) z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ κ' ≤ κ, ∀ d, 0 ≤ d → d ≤ min (s - a) (b - s) →
        ∀ t ∈ Icc (0 : ℝ) 1, ‖(w k ∘ positiveEndChart r) (s, t) - y t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
              C * exp (-(κ' * d)) := by
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hdec⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min hH hHper hW hJ hJper
      hK hKW hJt hy hy1 hnd
  refine ⟨δ, hδ, ρ, hρ, κ, hκ, max C 0, le_max_right _ _,
    fun k a b ha hclose hE s hs κ' hκ' d hd₀ hd t ht ↦ ?_⟩
  have h₀ := le_max_right R₁ 0
  -- The reading is `C³` on the half-plane `s > 0`, which the end chart maps into `S`.
  have hwr : ContDiffOn ℝ 3 (w k ∘ positiveEndChart r) {ζ : ℝ × ℝ | 0 < ζ.1} :=
    (hw k).comp (contDiff_positiveEndChart r 3).contDiffOn
      fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ
  refine (hdec (isOpen_lt continuous_const continuous_fst) hwr
    (fun ζ hζ ↦ (h₀.trans_lt ha).trans_le hζ.1.1)
    (fun σ _ τ ↦ by simp only [comp_apply, positiveEndChart_add_one])
    (fun σ hσ τ ↦ hwK k (σ, τ) ((le_max_left R₁ 0).trans (ha.le.trans hσ.1)))
    (fun z hz ↦ hwF k z ((le_max_left R₁ 0).trans (ha.le.trans hz.1.1))) hclose hE s hs t
    ht).trans ?_
  exact mul_le_mul (le_max_left _ _)
    (exp_le_exp.2 (neg_le_neg (mul_le_mul hκ' hd hd₀ hκ.le))) (exp_pos _).le (le_max_right _ _)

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
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, -, hdec⟩ :=
    exists_pos_forall_norm_comp_positiveEndChart_sub_add_le_mul_exp hH hHper hW hJ hJper hK hKW
      hJt hy hy1 hnd r hw hwK hwF
  obtain ⟨T, hT, hTR⟩ := ((hend δ hδ).and (eventually_gt_atTop (max R₁ 0))).exists
  have h₀ := le_max_right R₁ 0
  refine ⟨C * exp (κ * T), κ, hκ, T + ρ, by linarith, ?_⟩
  -- On the window `[c_k + T, 2 s - c_k - T]` centred at `s`, at distance `s - c_k - T` from its
  -- ends.
  filter_upwards [hT, hc] with k hk hck s hs t ht
  have h := hdec k _ _ (by linarith) (hk (2 * s - (c k + T))).1 (hk _).2 s
    ⟨by linarith, by linarith⟩ κ le_rfl (s - c k - T) (by linarith)
    (le_min (by linarith) (by linarith)) t ht
  rwa [exp_neg_mul_sub, ← mul_assoc] at h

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
  -- The decay of necks of small energy near `x` on windows of the end `q`, and the bound
  -- beyond the neck from the end bound with offset `2 R_k`.
  obtain ⟨δx, hδx, ρx, hρx, κx, hκx, Cx, -, hdx⟩ :=
    exists_pos_forall_norm_comp_positiveEndChart_sub_add_le_mul_exp hH hHper hW hJ hJper hK hKW
      hJt hx hx1 hnd q hw hwK hwF
  obtain ⟨Cp, κp, hκp, ρp, hρp, hfar⟩ :=
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_end
      hH hHper hW hJ hJper hK hKW hJt hxp hxp1 hndp q (hR.mono fun k hk ↦ by linarith) hw hwK hwF
      hendp
  obtain ⟨Tx, hTx, hTxR⟩ := ((hneck δx hδx).and (eventually_gt_atTop (max R₁ 0))).exists
  have h₀ := le_max_right R₁ 0
  set κ := min κx κp
  set C := max (Cx * exp (κ * Tx)) (max Cp 0)
  refine ⟨C, κ, lt_min hκx hκp, max (Tx + ρx) ρp, le_max_of_le_left (by linarith), ?_, ?_⟩
  · -- On the neck, the window `[T, 2 R_k - T]`, at distance `R_k - |s - R_k| - T` from `s`.
    filter_upwards [hTx] with k ⟨hclose, hE⟩ s hs t ht
    have hρ := le_max_left (Tx + ρx) ρp
    have habs₁ := neg_abs_le (s - R k)
    have habs₂ := le_abs_self (s - R k)
    have h := hdx k _ _ hTxR hclose hE s ⟨by linarith, by linarith⟩ κ (min_le_left _ _)
      (R k - |s - R k| - Tx) (by linarith) (le_min (by linarith) (by linarith)) t ht
    rw [exp_neg_mul_sub, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · -- Beyond the neck, at the smaller rate and the larger constant.
    filter_upwards [hfar] with k hk s hs t ht
    have hρ := le_max_right (Tx + ρx) ρp
    exact (hk s (by linarith) t ht).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))))
      (exp_pos _).le ((le_max_right _ _).trans (le_max_right _ _)))

/-- **Uniform bounds on the neck and the ends near a broken pair of pants.** Let `H_r` be `C³`
Hamiltonians of period one in time and `J_r` families of almost complex structures of period one,
`C²` on an open set `W ⊇ ℝ × K` and tamed by `ω` on a compact set `K`, for the ends `r` of
`S = ℂ ∖ {0, 1}`. Let `x` and `x₊` be orbits of `H_q` and, for every end `r ≠ q`, `y_r` an orbit
of `H_r`, all with `y(1) = y(0)` and linearized return maps without fixed vectors. Let `w_k` be
`C³` maps on `S` whose readings `w_k ∘ φ'_r` in the positive end charts take values in `K` and
solve the Floer equations of `(J_r, H_r)` beyond the height `R₁`, and let `R_k ≥ 0` be gluing
parameters, such that the neck `[T, 2 R_k - T]` of the end `q` is thin near `x`, the end of `q`
beyond `2 R_k + T` is thin near `x₊`, and the end of every `r ≠ q` beyond `T` is thin near `y_r`,
as in the theorems
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`
and `exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_end`.
Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ` of the end `q`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for
`s ≥ 2 R_k + ρ` on the end `q`, and `C e^{-κ s}` to that over `y_r` for `s ≥ ρ` on every end
`r ≠ q`. -/
theorem
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    {ι : Type*} {l : Filter ι} {H : Puncture → ℝ → V → ℝ}
    {J : Puncture → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r))) (hHper : ∀ r, Periodic (H r) 1) (hW : IsOpen W)
    (hJ : ∀ r, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ r, Periodic (J r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ r t, ∀ y ∈ K, ω.Tames (J r t y)) (q : Puncture) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H q t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H q t)) (x t)) 1 v = v → v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H q t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H q t)) (xp t)) 1 v = v →
        v = 0)
    {y : Puncture → ℝ → V}
    (hy : ∀ r ≠ q, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hy1 : ∀ r ≠ q, y r 1 = y r 0)
    (hndy : ∀ r ≠ q, ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H r t)) (y r t)) 1 v = v →
        v = 0)
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    {R₁ : ℝ} (hwK : ∀ r k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hwF : ∀ r k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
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
    (hend : ∀ r ≠ q, ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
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
      (∀ r ≠ q, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C * exp (-(κ * s))) := by
  obtain ⟨CA, κA, hκA, ρA, hρA, hneckA, hfarA⟩ :=
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck
      (hH q) (hHper q) hW (hJ q) (hJper q) hK hKW (hJt q) hx hx1 hnd hxp hxp1 hndp q hR hw
      (hwK q) (hwF q) hneck hendp
  choose! CB κB hκB ρB hρB hB using fun r (hr : r ≠ q) ↦ by
    simpa only [zero_add, sub_zero] using
      exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_end
        (hH r) (hHper r) hW (hJ r) (hJper r) hK hKW (hJt r) (hy r hr) (hy1 r hr) (hndy r hr) r
        (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl) hw (hwK r) (hwF r)
        (by simpa only [zero_add] using hend r hr)
  -- The slowest rate, the largest constant and the largest height over the ends.
  have hne : (Finset.univ : Finset Puncture).Nonempty := ⟨q, Finset.mem_univ q⟩
  set κ := min κA (Finset.univ.inf' hne fun r ↦ if r = q then κA else κB r)
  set C := max (max CA 0) (Finset.univ.sup' hne fun r ↦ if r = q then 0 else max (CB r) 0)
  set ρ := max ρA (Finset.univ.sup' hne fun r ↦ if r = q then 0 else ρB r)
  have hκ : 0 < κ := lt_min hκA ((Finset.lt_inf'_iff _).2 fun r _ ↦ by
    split_ifs with hr
    exacts [hκA, hκB r hr])
  have hC : 0 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hκr (r : Puncture) (hr : r ≠ q) : κ ≤ κB r := by
    have h := Finset.inf'_le (fun r ↦ if r = q then κA else κB r) (Finset.mem_univ r)
    simp only [hr, ↓reduceIte] at h
    exact (min_le_right _ _).trans h
  have hCr (r : Puncture) (hr : r ≠ q) : CB r ≤ C := by
    have h := Finset.le_sup' (fun r ↦ if r = q then 0 else max (CB r) 0) (Finset.mem_univ r)
    simp only [hr, ↓reduceIte] at h
    exact (le_max_left _ _).trans (h.trans (le_max_right _ _))
  have hρr (r : Puncture) (hr : r ≠ q) : ρB r ≤ ρ := by
    have h := Finset.le_sup' (fun r ↦ if r = q then 0 else ρB r) (Finset.mem_univ r)
    simp only [hr, ↓reduceIte] at h
    exact h.trans (le_max_right _ _)
  have hρA' : ρA ≤ ρ := le_max_left _ _
  -- A smaller rate and a larger constant weaken an exponential bound at a nonnegative distance.
  have hmono {C' κ' D : ℝ} (hC' : C' ≤ C) (hκ' : κ ≤ κ') (hD : 0 ≤ D) :
      C' * exp (-(κ' * D)) ≤ C * exp (-(κ * D)) :=
    mul_le_mul hC' (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hκ' hD))) (exp_pos _).le
      hC
  refine ⟨C, κ, hκ, ρ, hρA.trans hρA', ?_, ?_, fun r hr ↦ ?_⟩
  · filter_upwards [hneckA] with k hk s hs t ht
    exact (hk s (by linarith) t ht).trans (hmono ((le_max_left _ _).trans (le_max_left _ _))
      (min_le_left _ _) (by linarith [abs_nonneg (s - R k)]))
  · filter_upwards [hfarA] with k hk s hs t ht
    exact (hk s (by linarith) t ht).trans (hmono ((le_max_left _ _).trans (le_max_left _ _))
      (min_le_left _ _) (by linarith))
  · filter_upwards [hB r hr] with k hk s hs t ht
    exact (hk s ((hρr r hr).trans hs) t ht).trans (hmono (hCr r hr) (hκr r hr)
      ((hρB r hr).trans ((hρr r hr).trans hs)))

end TauCeti.SymplecticForm
