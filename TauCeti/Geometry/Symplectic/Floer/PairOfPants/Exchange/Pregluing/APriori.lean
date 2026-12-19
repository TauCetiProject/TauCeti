/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.APriori
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# Uniform neck and end bounds near a pair of pants broken at its recentred output end

Along the input-exchange family of the pair-of-pants product, and on the capped surface `ℂ ∖ {1}`
of the left unit, the output end of the member `c ∈ [0, 1]` is the output end of the pair of pants
`S = ℂ ∖ {0, 1}` recentred at `c`, read in the chart `ψ_c(ζ) = φ'_∞(ζ) + (c, 0)`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. A Floer cylinder `v` breaking off there at a nondegenerate orbit `x`, with
far orbit `x₊`, is pre-glued to a map `u` by `w_R = TauCeti.Floer.preglueAffineEnd c 1 ∞ x u v R`,
which is `u` up to the height `R - 1` of the recentred output end and the translate `v(s - 2R, t)`
beyond `R + 1`. To place a sequence of maps `w_k` converging to the broken configuration `(u, v)`
near these pre-glued maps, one needs uniform exponential bounds on the neck of `w_k` along the
recentred output end and on its input ends. This file proves these bounds, for maps on `S` whose
readings `ζ ↦ w_k(ψ_c(ζ))` along the recentred output end and `w_k ∘ φ'_r` along the input ends
solve the Floer equation `∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` of the end data beyond a height
`R₁`, with values there in a compact set `K` on which the structures are tame, in a symplectic
inner product space `(V, ω)`.

The hypotheses say that the neck and the ends are thin: for every `δ > 0` and every large `T`, for
all large `k`, the reading is `δ`-close to an orbit and has energy at most `δ`

* on the neck `[T, 2 R_k - T] × [0, 1]` of the recentred output end, near `x`;
* on every window `[2 R_k + T, b] × [0, 1]` of that end beyond the neck, near `x₊`;
* on every window `[T, b] × [0, 1]` of an end `r` in a set `E` of ends that do not break, near its
  orbit `y_r`.

Then, with constants `C`, `κ > 0` and `ρ ≥ 0` independent of `k`, for all large `k` the distance to
the stationary cylinder over the orbit is at most `C e^{-κ (R_k - |s - R_k|)}` on the neck
`|s - R_k| ≤ R_k - ρ`, `C e^{-κ (s - 2 R_k)}` for `s ≥ 2 R_k + ρ` beyond it, and `C e^{-κ s}` for
`s ≥ ρ` on the ends of `E` (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_smulRight_le_of_thin`,
with the neck and the far bounds alone in
`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_smulRight_le_of_neck`).
For the input-exchange family `E` consists of the two input ends. On the capped surface, whose
end at `0` is filled in, `E = {1}`, and its maps, `C³` on `ℂ ∖ {1}`, are in particular `C³` on `S`.

The bounds along the recentred output end are the bounds along a cylindrical end of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori` (in the same namespace,
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck`), applied
to the readings `w_k ∘ ψ_c`. For `|c| ≤ 1` these are `C³` on the half-plane `s > 0`, which `ψ_c`
maps into `S` (`TauCeti.Floer.positiveEndChart_inf_add_mem_thricePuncturedSphereReal`), and of
period one in `t`. The bounds on the ends of `E` are those of the pair of pants, in the same
namespace,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_ends`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

omit [FiniteDimensional ℝ V] in
/-- The readings `ζ ↦ w_k(φ'_∞(ζ) + (c, 0))` along the output end recentred at `c`, `|c| ≤ 1`, of
maps on the pair of pants are `C³` beyond the height `max R₁ 0` and of period one in time, the
hypotheses of the half-cylinder bounds
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck`. -/
private theorem contDiffOn_positiveEndChart_inf_add_and_periodic {ι : Type*} {c : ℝ}
    (hc : |c| ≤ 1) {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    (R₁ : ℝ) :
    (∀ k, ContDiffOn ℝ 3 (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0)))
      {ζ : ℝ × ℝ | max R₁ 0 < ζ.1}) ∧
      ∀ k s, max R₁ 0 < s → Periodic (fun t ↦ w k (positiveEndChart inf (s, t) + (c, 0))) 1 :=
  ⟨fun k ↦ (hw k).comp ((contDiff_positiveEndChart inf 3).add contDiff_const).contDiffOn
    fun _ hζ ↦ positiveEndChart_inf_add_mem_thricePuncturedSphereReal hc
      ((le_max_right R₁ 0).trans_lt hζ),
    fun k s _ t ↦ by simp only [positiveEndChart_add_one]⟩

/-- **Uniform bounds on the neck and beyond it at the recentred output end.** Let `H` be a `C³`
Hamiltonian of period one in time and `J_t(y)` a family of almost complex structures of period one,
`C²` on an open set `W ⊇ ℝ × K` and tamed by `ω` on a compact set `K`, and let `x` and `x₊` be
orbits of `H` with `x(1) = x(0)` and `x₊(1) = x₊(0)` whose linearized return maps have no fixed
vector. Let `|c| ≤ 1`, and let `w_k` be `C³` maps on `S = ℂ ∖ {0, 1}` whose readings
`ζ ↦ w_k(φ'_∞(ζ) + (c, 0))` along the output end recentred at `c` take values in `K` and solve the
Floer equation of `(J, H)` beyond the height `R₁`. Let `R_k ≥ 0` be gluing parameters such that for
every `δ > 0` and every large `T`, for all large `k`:

* on the neck `[T, 2 R_k - T] × [0, 1]`, the reading is `δ`-close to `x` and has energy at most
  `δ`;
* on every window `[2 R_k + T, b] × [0, 1]` beyond the neck, the reading is `δ`-close to `x₊` and
  has energy at most `δ`.

Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k` and `t ∈ [0, 1]`, the
distance `‖w_k(φ'_∞(s, t) + (c, 0)) - y(t)‖ + ‖d(w_k ∘ ψ_c)(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the
stationary cylinder over the orbit `y` is at most `C e^{-κ (R_k - |s - R_k|)}` for `y = x` and
`|s - R_k| ≤ R_k - ρ`, and at most `C e^{-κ (s - 2 R_k)}` for `y = x₊` and `s ≥ 2 R_k + ρ`. -/
theorem
    exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_smulRight_le_of_neck
    {ι : Type*} {l : Filter ι} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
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
    {c : ℝ} (hc : |c| ≤ 1) {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → w k (positiveEndChart inf ζ + (c, 0)) ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 (w k (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2)
        (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖w k (positiveEndChart inf z + (c, 0)) - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
          (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ‖w k (positiveEndChart inf z + (c, 0)) - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
          (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
          ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
              C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (positiveEndChart inf (s, t) + (c, 0)) - xp t‖ +
          ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
              C * exp (-(κ * (s - 2 * R k)))) := by
  obtain ⟨hwr, hwper⟩ := contDiffOn_positiveEndChart_inf_add_and_periodic hc hw R₁
  exact exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck hH
    hHper hW hJ hJper hK hKW hJt hx hx1 hnd hxp hxp1 hndp hR hwr hwper
    (fun k ζ hζ ↦ hwK k ζ ((le_max_left _ _).trans hζ.le))
    (fun k ζ hζ ↦ hwF k ζ ((le_max_left _ _).trans hζ.le)) hneck hendp

/-- **Uniform bounds on the neck and the ends near a pair of pants broken at its recentred output
end.** Let `H_r`, `J_r`, `K` be as in
`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_smulRight_le_of_neck`
for `r = ∞` and for every end `r` of a set `E` of ends of `S = ℂ ∖ {0, 1}`. Let `x` and `x₊` be
orbits of `H_∞` and, for every `r ∈ E`, `y_r` an orbit of `H_r`, all with `y(1) = y(0)` and
linearized return maps without fixed vectors. Let `|c| ≤ 1`, and let `w_k` be `C³` maps on `S`
whose readings `ζ ↦ w_k(φ'_∞(ζ) + (c, 0))` along the output end recentred at `c`, and
`w_k ∘ φ'_r` along the ends `r ∈ E`, take values in `K` and solve the Floer equations of
`(J_∞, H_∞)` and of `(J_r, H_r)` beyond the height `R₁`. Let `R_k ≥ 0` be gluing parameters such
that the neck `[T, 2 R_k - T]` of the recentred output end is thin near `x`, that end beyond
`2 R_k + T` is thin near `x₊`, and the end of every `r ∈ E` beyond `T` is thin near `y_r`. Then one
choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ` of the recentred output end, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for
`s ≥ 2 R_k + ρ` on that end, and `C e^{-κ s}` to that over `y_r` for `s ≥ ρ` on every end
`r ∈ E`.

Nothing is assumed on the ends outside `E`. For the input-exchange family `E` consists of the two
input ends; on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), whose end at `0` is
filled in, `E = {1}`. -/
theorem
    exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    {ι : Type*} {l : Filter ι} {H : Puncture → ℝ → V → ℝ}
    {J : Puncture → ℝ → V → AlmostComplexStructure V} {E : Set Puncture}
    (hH : ∀ r ∈ insert inf E, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r ∈ insert inf E, Periodic (H r) 1) (hW : IsOpen W)
    (hJ : ∀ r ∈ insert inf E, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ r ∈ insert inf E, Periodic (J r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ r ∈ insert inf E, ∀ t, ∀ y ∈ K, ω.Tames (J r t y)) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H inf t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H inf t)) (x t)) 1 v = v →
        v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H inf t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H inf t)) (xp t)) 1 v = v →
        v = 0)
    {y : Puncture → ℝ → V}
    (hy : ∀ r ∈ E, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hy1 : ∀ r ∈ E, y r 1 = y r 0)
    (hndy : ∀ r ∈ E, ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H r t)) (y r t)) 1 v = v →
        v = 0)
    {c : ℝ} (hc : |c| ≤ 1) {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → w k (positiveEndChart inf ζ + (c, 0)) ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J inf ζ.2 (w k (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H inf z.2)
        (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hwKE : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hwFE : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J r ζ.2 ((w k ∘ positiveEndChart r) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ positiveEndChart r) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖w k (positiveEndChart inf z + (c, 0)) - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H inf z.2)
          (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ‖w k (positiveEndChart inf z + (c, 0)) - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H inf z.2)
          (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) z ≤ δ)
    (hend : ∀ r ∈ E, ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc T b ×ˢ Icc 0 1, ‖(w k ∘ positiveEndChart r) z - y r z.2‖ ≤ δ) ∧
      ∫ z in Icc T b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ positiveEndChart r) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
          ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H inf t) (x t))‖ ≤
            C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (positiveEndChart inf (s, t) + (c, 0)) - xp t‖ +
          ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H inf t) (xp t))‖ ≤
            C * exp (-(κ * (s - 2 * R k)))) ∧
      (∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C * exp (-(κ * s))) := by
  have hq := mem_insert inf E
  have hE {r : Puncture} (hr : r ∈ E) : r ∈ insert inf E := mem_insert_of_mem inf hr
  obtain ⟨CA, κA, hκA, ρA, hρA, hneckA, hfarA⟩ :=
    exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_smulRight_le_of_neck
      (hH inf hq) (hHper inf hq) hW (hJ inf hq) (hJper inf hq) hK hKW (hJt inf hq) hx hx1 hnd hxp
      hxp1 hndp hc hR hw hwK hwF hneck hendp
  obtain ⟨CB, κB, hκB, ρB, hρB, hB⟩ :=
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_ends
      (fun r hr ↦ hH r (hE hr)) (fun r hr ↦ hHper r (hE hr)) hW (fun r hr ↦ hJ r (hE hr))
      (fun r hr ↦ hJper r (hE hr)) hK hKW (fun r hr ↦ hJt r (hE hr)) hy hy1 hndy hw hwKE hwFE
      hend
  -- The slower rate, the larger constant and the larger height of the neck and of the ends.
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

end TauCeti.SymplecticForm
