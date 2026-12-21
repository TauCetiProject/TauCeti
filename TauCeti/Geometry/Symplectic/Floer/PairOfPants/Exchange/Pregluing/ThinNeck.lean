/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.ThinNeck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# Thin necks near a pair of pants broken at its recentred output end

Along the input-exchange family of the pair-of-pants product, and on the capped surface `ℂ ∖ {1}`
of the left unit, a Floer cylinder breaks off at the output end of the pair of pants
`S = ℂ ∖ {0, 1}` recentred at `c`, `|c| ≤ 1`, read in the chart `ψ_c(ζ) = φ'_∞(ζ) + (c, 0)`, in
the real coordinates `ℝ × ℝ ≃ ℂ`. Let maps `w_k`, `C³` on `S`, converge to a configuration broken
there: `w_k → u` in `C¹`, locally uniformly on `S`, and the translates `w_k(ψ_c(s + 2R_k, t))`, for
gluing parameters `R_k → ∞`, converge to a Floer cylinder `v` from `x` to `x₊` in `C¹`, locally
uniformly. Suppose that the readings `w_k ∘ ψ_c` and `w_k ∘ φ'_r`, for the ends `r` of a set `E`
that do not break, solve the Floer equations of the end data beyond a height `R₁` with values in a
compact set `K` on which every one-periodic orbit of the end Hamiltonians is nondegenerate, and that
no energy is lost at these ends: the actions of the loops converge to those of the asymptotic
orbits.

This file proves that one choice of constants `C`, `κ > 0` and `ρ ≥ 0` then gives, for all large
`k`, the bounds `C e^{-κ (R_k - |s - R_k|)}` on the neck of the recentred output end,
`C e^{-κ (s - 2 R_k)}` beyond it, and `C e^{-κ s}` on the ends of `E`
(in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto`).
These are the uniform exponential bounds needed to place such a sequence near the pre-glued maps
`TauCeti.Floer.preglueAffineEnd c 1 ∞ x u v R`, which are `u` up to the height `R - 1` of the
recentred output end and the translate `v(s - 2R, t)` beyond `R + 1`. They are proved as for the
pair of pants in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`.
For the input-exchange family `E` consists of the two input ends; on the capped surface, whose end
at `0` is filled in, `E = {1}`, and its maps, `C³` on `ℂ ∖ {1}`, are in particular `C³` on `S`.

The neck and the end beyond it of the recentred output end are thin by
`eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end` for the chart `ψ_c`, which
maps the half-plane `s > 0` into `S` when `|c| ≤ 1`
(`TauCeti.Floer.positiveEndChart_inf_add_mem_thricePuncturedSphereReal`), and the ends of `E` by
`eventually_eventually_forall_norm_comp_sub_le_and_integral_le` for the end charts `φ'_r`. The
bounds are then the a priori bounds read in end charts,
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin`, with `ψ_c` as the
chart of the end that breaks.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
-/

public section

open Filter Set Function Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-- **Uniform neck and end bounds near a pair of pants broken at its recentred output end.** Let
`H_r`, `J_r`, `K` be as in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`
for `r = ∞` and for every end `r` of a set `E` of ends of `S = ℂ ∖ {0, 1}`, and let `|c| ≤ 1`.
Read the output end recentred at `c` in the chart `ψ_c(ζ) = φ'_∞(ζ) + (c, 0)`. Let `x`, `x₊` be
one-periodic orbits of `H_∞` in `K` and `y_r` one of `H_r` in `K` for every `r ∈ E`. Let `u` be a
`C¹` map on `S` whose readings in `ψ_c` and in the `φ'_r`, `r ∈ E`, converge to `x` and to the
`y_r` at `t = 0` and in action, and `v` a `C¹` map whose loops have actions tending to `A_H(x)` as
`s → -∞` and to `A_H(x₊)` as `s → ∞`, with `v(s, 0) → x₊(0)`. Let `w_k` be maps `C³` on `S` whose
readings in `ψ_c` and in the `φ'_r`, `r ∈ E`, lie in `K` beyond the height `R₁` and solve the Floer
equations of the end data there, with actions tending to `A_H(x₊)` along the recentred output end
and to `A_H(y_r)` along every `r ∈ E`, and `R_k → ∞`, such that `w_k → u` in `C¹` locally
uniformly on `S` and the translates `w_k(ψ_c(s + 2R_k, t))` converge to `v` in `C¹` locally
uniformly.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck `|s - R_k| ≤ R_k - ρ`
of the recentred output end, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for `s ≥ 2 R_k + ρ` on that
end, and `C e^{-κ s}` to that over `y_r` for `s ≥ ρ` on every end `r ∈ E`.

Nothing is assumed on the ends outside `E`. For members of the input-exchange family `E` consists
of the two input ends; for maps on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`),
whose end at `0` is filled in, `E = {1}`. -/
theorem exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {H : Puncture → ℝ → V → ℝ}
    {J : Puncture → ℝ → V → AlmostComplexStructure V} {E : Set Puncture}
    (hH : ∀ r ∈ insert inf E, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r ∈ insert inf E, Periodic (H r) 1) (hW : IsOpen W)
    (hJ : ∀ r ∈ insert inf E, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ r ∈ insert inf E, Periodic (J r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ r ∈ insert inf E, ∀ t, ∀ y ∈ K, ω.Tames (J r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r ∈ insert inf E, LipschitzWith (L r) (ω.timeDependentHamiltonianSuspension (H r)))
    (hnd : ∀ r (hr : r ∈ insert inf E), ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H r t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H r) (hL r hr) 0 1) (y 0))
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H inf t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H inf t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V}
    (hy : ∀ r ∈ E, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hyper : ∀ r ∈ E, Periodic (y r) 1) (hyK : ∀ r ∈ E, ∀ t, y r t ∈ K)
    {c : ℝ} (hc : |c| ≤ 1)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ u (positiveEndChart inf (s, 0) + (c, 0))) atTop (𝓝 (x 0)))
    (hAux : Tendsto
      (fun s ↦ ω.hamiltonianAction (H inf) (fun t ↦ u (positiveEndChart inf (s, t) + (c, 0))))
      atTop (𝓝 (ω.hamiltonianAction (H inf) x)))
    (huy : ∀ r ∈ E, Tendsto (fun s ↦ (u ∘ positiveEndChart r) (s, 0)) atTop (𝓝 (y r 0)))
    (hAuy : ∀ r ∈ E, Tendsto
      (fun s ↦ ω.hamiltonianAction (H r) (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H r) (y r))))
    (hAvx : Tendsto (fun s ↦ ω.hamiltonianAction (H inf) (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction (H inf) x)))
    (hvxp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvxp : Tendsto (fun s ↦ ω.hamiltonianAction (H inf) (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H inf) xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal) {R₁ : ℝ}
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → w k (positiveEndChart inf ζ + (c, 0)) ∈ K)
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
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (H inf)
      (fun t ↦ w k (positiveEndChart inf (s, t) + (c, 0)))) atTop
      (𝓝 (ω.hamiltonianAction (H inf) xp)))
    (hAwy : ∀ r ∈ E, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H r) (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H r) (y r))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
          ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H inf t) (x t))‖ ≤
            C * Real.exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (positiveEndChart inf (s, t) + (c, 0)) - xp t‖ +
          ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H inf t) (xp t))‖ ≤
            C * Real.exp (-(κ * (s - 2 * R k)))) ∧
      (∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C * Real.exp (-(κ * s))) := by
  have hq := mem_insert inf E
  have hE {r : Puncture} (hr : r ∈ E) : r ∈ insert inf E := mem_insert_of_mem inf hr
  -- The neck of the recentred output end and that end beyond it are thin: the chart `ψ_c` maps
  -- the half-plane `s > 0` into `S` and is of period one in `t`.
  obtain ⟨hneck, hend⟩ := eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end
    isOpen_thricePuncturedSphereReal (a₀ := 0) (φ := fun ζ ↦ positiveEndChart inf ζ + (c, 0))
    ((contDiff_positiveEndChart inf 3).add contDiff_const)
    (fun _ hz ↦ positiveEndChart_inf_add_mem_thricePuncturedSphereReal hc hz)
    (fun s t ↦ by rw [positiveEndChart_add_one]) (hH inf hq) (hHper inf hq) hW (hJ inf hq)
    (hJper inf hq) hK hKW (hJt inf hq) (hL inf hq) (hnd inf hq) hxper hx hxK hxpper hxp hxpK hu hv
    hux hAux hAvx hvxp hAvxp hR hw hwK hwF hAwxp hwu hdwu hwv hdwv
  -- The ends of `E`, which do not break, are thin; the return maps at the asymptotic orbits fix
  -- no nonzero vector.
  exact exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    (ψ := fun ζ ↦ positiveEndChart inf ζ + (c, 0))
    ((contDiff_positiveEndChart inf 3).add contDiff_const)
    (fun _ hz ↦ positiveEndChart_inf_add_mem_thricePuncturedSphereReal hc hz)
    (fun s t ↦ by simp only [positiveEndChart_add_one]) (fun r ↦ contDiff_positiveEndChart r 3)
    (fun _ _ hz ↦ positiveEndChart_mem_thricePuncturedSphereReal hz) positiveEndChart_add_one
    hH hHper hW hJ hJper hK hKW hJt hx (by simpa using hxper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL inf hq)
      ((hH inf hq).of_le (by norm_num)) hx (hnd inf hq x hxper hx hxK))
    hxp (by simpa using hxpper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL inf hq)
      ((hH inf hq).of_le (by norm_num)) hxp (hnd inf hq xp hxpper hxp hxpK))
    hy (fun r hr ↦ by simpa using hyper r hr 0)
    (fun r hr _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL r (hE hr))
      ((hH r (hE hr)).of_le (by norm_num)) (hy r hr)
      (hnd r (hE hr) (y r) (hyper r hr) (hy r hr) (hyK r hr)))
    (hR.eventually_ge_atTop 0) hw hwK hwF hwKE hwFE hneck hend fun r hr ↦
      eventually_eventually_forall_norm_comp_sub_le_and_integral_le
        isOpen_thricePuncturedSphereReal (a₀ := 0) (contDiff_positiveEndChart r 3)
        (fun _ hz ↦ positiveEndChart_mem_thricePuncturedSphereReal hz)
        (positiveEndChart_add_one r)
        (hH r (hE hr)) (hHper r (hE hr)) hW (hJ r (hE hr)) (hJper r (hE hr)) hK hKW
        (hJt r (hE hr)) (hL r (hE hr)) (hnd r (hE hr)) (hyper r hr) (hy r hr) (hyK r hr) hu
        (huy r hr) (hAuy r hr) hw (hwKE r hr) (hwFE r hr) (hAwy r hr) hwu hdwu

end TauCeti.SymplecticForm
