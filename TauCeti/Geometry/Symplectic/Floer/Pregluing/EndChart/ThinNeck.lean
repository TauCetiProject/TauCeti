/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck

/-!
# Thin necks and ends read in end charts

Let `U` be an open set of the plane, in the real coordinates `ℝ × ℝ ≃ ℂ`, such as the pair of pants
`ℂ ∖ {0, 1}` or a sphere with moving input ends, and let `φ` be a `C³` chart that maps a half-plane
`s > a₀` into `U` and is of period one in `t`, such as a positive end chart of the pair of pants
(`TauCeti.Floer.positiveEndChart`), the chart of its output end recentred along the input-exchange
family, or an end chart of a sphere with moving input ends (`TauCeti.Floer.movingEndChart`). Let
maps `w_k`, `C³` on `U`, have readings `w_k ∘ φ` that solve the Floer equation
`∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` of `(J, H)` beyond a height `R₁`, with values there in a
compact set `K` on which every one-periodic orbit of `H` is nondegenerate, and suppose that
`w_k → u` in `C¹`, locally uniformly on `U`, with no energy lost at the end. This file proves that
the end is then thin, in the namespace `TauCeti.SymplecticForm`:

* an end along which the `w_k` break, for gluing parameters `R_k → ∞`, at an orbit `x` into a Floer
  cylinder `v` from `x` to `x₊`, has a thin neck `[T, 2R_k - T] × [0, 1]` near `x` and a thin end
  beyond it near `x₊` (`eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end`);
* an end that does not break is thin near its orbit
  (`eventually_eventually_forall_norm_comp_sub_le_and_integral_le`).

The readings of `w_k` in such a chart are Floer half-cylinders beyond the height `max R₁ a₀`, of
period one in `t`. Their necks and ends are thin by the energy accounting and the isolation of
nondegenerate orbits for half-cylinders
(`TauCeti.SymplecticForm.`
`eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck` and
`TauCeti.SymplecticForm.`
`eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end`),
which ask only for the convergence of the loops of `w_k` at `t = 0` and in action. On the side of
`u` these follow from the `C¹` convergence on `U` read through the chart
(`TauCeti.SymplecticForm.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn`),
and on the side of `v` from the locally uniform convergence of the translates
(`TauCeti.SymplecticForm.tendsto_hamiltonianAction_comp_add`).

For charts `φ_e` of the finitely many ends `e` of `U`, broken at the end `e₀`, the thin necks and
ends then give the uniform exponential neck and end bounds behind the gluing theorem
(`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`, in the same
namespace), through the bounds from thin necks and ends
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin` of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori`. Its readings in the positive end
charts of the pair of pants and in the end charts of a sphere with moving input ends are in the
namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`
and
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a punctured sphere.
-/

public section

open Filter Set Function Topology
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-- The reading `w ∘ φ` of a map `w`, `C³` on a set `U`, in a `C³` chart `φ` that maps the
half-plane `s > a₀` into `U` and is of period one in `t`, such as the positive end chart of an end
of the pair of pants or the chart of the recentred output end, whose reading lies in `K` and solves
the Floer equation of `(J, H)` beyond the height `R₁`, is a Floer half-cylinder on
`(max R₁ a₀, ∞) × ℝ` with loops of period one in `K`: `contDiffOn_comp_and_periodic` together with
the hypotheses on `w ∘ φ` restricted to that half-plane. -/
private theorem contDiffOn_comp_and_floer {U : Set (ℝ × ℝ)} {a₀ : ℝ} {φ : ℝ × ℝ → ℝ × ℝ}
    (hφ : ContDiff ℝ 3 φ) (hφU : ∀ z : ℝ × ℝ, a₀ < z.1 → φ z ∈ U)
    (hφper : ∀ s t, φ (s, t + 1) = φ (s, t)) {H : ℝ → V → ℝ}
    {J : ℝ → V → AlmostComplexStructure V} {w : ℝ × ℝ → V}
    (hw : ContDiffOn ℝ 3 w U) {R₁ : ℝ}
    (hwK : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w ∘ φ) ζ ∈ K)
    (hwF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w ∘ φ) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w ∘ φ) ζ : ℝ × ℝ →ₗ[ℝ] V)) :
    ContDiffOn ℝ 3 (w ∘ φ) (Ioi (max R₁ a₀) ×ˢ univ) ∧
      (∀ s ∈ Ioi (max R₁ a₀), Periodic (fun t ↦ (w ∘ φ) (s, t)) 1) ∧
      (∀ s ∈ Ioi (max R₁ a₀), ∀ t, (w ∘ φ) (s, t) ∈ K) ∧
      ∀ z ∈ Ioi (max R₁ a₀) ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 ((w ∘ φ) z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w ∘ φ) z : ℝ × ℝ →ₗ[ℝ] V) :=
  have h := contDiffOn_comp_and_periodic hφ hφU hφper hw R₁
  ⟨h.1.mono fun _ hz ↦ hz.1, h.2,
    fun s hs t ↦ hwK (s, t) ((le_max_left _ _).trans (le_of_lt hs)),
    fun z hz ↦ hwF z ((le_max_left _ _).trans (le_of_lt hz.1))⟩

/-- **An end that breaks has a thin neck and a thin end beyond it.** Let `U` be an open set, such
as the pair of pants or a sphere with moving input ends, and `φ` a `C³` chart that maps the
half-plane `s > a₀` into `U` and is of period one in `t`, such as the positive end chart of an end
or the chart of the recentred output end. Let the readings `w_k ∘ φ` of maps `w_k`, `C³` on `U`,
lie in `K` and solve the Floer equation of `(J, H)` beyond the height `R₁`, with actions tending to
`A_H(x₊)`, for one-periodic orbits `x`, `x₊` of `H` in `K`. Suppose that `w_k → u` in `C¹`,
locally uniformly on `U`, where the loops of `u ∘ φ` converge to `x` at `t = 0` and in action, and
that for `R_k → ∞` the translates `(w_k ∘ φ)(s + 2R_k, t)` converge to `v` in `C¹`, locally
uniformly, where `v` is `C¹`, its loops have actions tending to `A_H(x)` as `s → -∞`, and they
converge to `x₊` at `t = 0` and in action as `s → ∞`. Then for every `δ > 0`, every large `T` and
all large `k`, the readings are `δ`-close to `x` and have energy at most `δ` on the neck
`[T, 2R_k - T] × [0, 1]`, and they are `δ`-close to `x₊` and have energy at most `δ` on every
window `[2R_k + T, b] × [0, 1]` beyond it. -/
theorem eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a₀ : ℝ} {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφU : ∀ z : ℝ × ℝ, a₀ < z.1 → φ z ∈ U)
    (hφper : ∀ s t, φ (s, t + 1) = φ (s, t)) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {x xp : ℝ → V} (hxper : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxK : ∀ t, x t ∈ K)
    (hxpper : Periodic xp 1)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxpK : ∀ t, xp t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ (u ∘ φ) (s, 0)) atTop (𝓝 (x 0)))
    (hAux : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ (u ∘ φ) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)))
    (hAvx : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H x)))
    (hvxp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvxp : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) U) {R₁ : ℝ}
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ φ) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ φ) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction H (fun t ↦ (w k ∘ φ) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    (hwu : TendstoLocallyUniformlyOn w u l U)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l U)
    (hwv : TendstoLocallyUniformly (fun k z ↦ (w k ∘ φ) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ φ) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    (∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖(w k ∘ φ) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) z ≤ δ) ∧
    ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1, ‖(w k ∘ φ) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) z ≤ δ := by
  -- The readings of `w_k` in `φ` are Floer half-cylinders beyond `max R₁ a₀`.
  choose hφC hφper' hφK hφF using fun k ↦ contDiffOn_comp_and_floer hφ hφU hφper (hw k) (hwK k)
    (hwF k)
  -- The loops of the readings of `w_k` converge to those of `u` near the first level, and to
  -- those of `v` near the broken-off level.
  have hslice := (eventually_gt_atTop a₀).mono fun _ hs ↦
    ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn hH.continuous hU hu
      (fun k ↦ (hw k).of_le (by norm_num)) hwu hdwu (hφ.of_le (by norm_num))
      (fun z hz ↦ hφU z hz.1) hs
  have hR2 : Tendsto (fun k ↦ 2 * R k) l atTop := hR.const_mul_atTop two_pos
  -- Once `2 R_k ≥ max R₁ a₀ - s + 1`, the readings are `C¹` near the loop at `s + 2 R_k`.
  have hAv (s : ℝ) := ω.tendsto_hamiltonianAction_comp_add hH.continuous (s := s)
    ((hR2.eventually_ge_atTop (max R₁ a₀ - s + 1)).mono fun k hk ↦ ((hφC k).of_le
      (by norm_num)).mono (prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl)) hv hwv hdwv
  exact ⟨eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck hH hHper hW hJ
      hJper hK hKW hJt hL hnd hxper hx hxK hux hAux hAvx hR2 hφC hφper' hφK hφF
      (hslice.mono fun _ h ↦ h.1) (hslice.mono fun _ h ↦ h.2) (.of_forall hAv),
    eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end hH hHper hW hJ
      hJper hK hKW hJt hL hnd hxpper hxp hxpK hvxp hAvxp (hR2.eventually_ge_atTop 0) hφC hφper' hφK
      hφF hAwxp
      (.of_forall fun s ↦ by simpa only [Prod.mk_add_mk, add_zero] using
        (hwv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (s, 0)))
      (.of_forall hAv)⟩

/-- **An end that does not break is thin.** Let `U` be an open set, such as the pair of pants or a
sphere with moving input ends, and `φ` a `C³` chart that maps the half-plane `s > a₀` into `U` and
is of period one in `t`, such as the positive end chart `φ'_r` of an end `r` of the pair of pants.
Let the readings `w_k ∘ φ` of maps `w_k`, `C³` on `U`, lie in `K` and solve the Floer equation of
`(J, H)` beyond the height `R₁`, with actions tending to `A_H(y)` for an orbit `y` of `H` in `K`.
If `w_k → u` in `C¹`, locally uniformly on `U`, and the loops of `u ∘ φ` converge to `y` at
`t = 0` and in action, then for every `δ > 0`, every large `T` and all large `k`, the readings are
`δ`-close to `y` and have energy at most `δ` on every window `[T, b] × [0, 1]`. -/
theorem eventually_eventually_forall_norm_comp_sub_le_and_integral_le
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a₀ : ℝ} {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφU : ∀ z : ℝ × ℝ, a₀ < z.1 → φ z ∈ U)
    (hφper : ∀ s t, φ (s, t + 1) = φ (s, t)) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} (hH : ContDiff ℝ 3 (uncurry H))
    (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {y : ℝ → V} (hyper : Periodic y 1)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hyK : ∀ t, y t ∈ K)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u U)
    (huy : Tendsto (fun s ↦ (u ∘ φ) (s, 0)) atTop (𝓝 (y 0)))
    (hAuy : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ (u ∘ φ) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 3 (w k) U) {R₁ : ℝ}
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ φ) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ φ) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hAwy : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction H (fun t ↦ (w k ∘ φ) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    (hwu : TendstoLocallyUniformlyOn w u l U)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l U) :
    ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc T b ×ˢ Icc 0 1, ‖(w k ∘ φ) z - y z.2‖ ≤ δ) ∧
      ∫ z in Icc T b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) z ≤ δ := by
  choose hφC hφper' hφK hφF using fun k ↦ contDiffOn_comp_and_floer hφ hφU hφper (hw k) (hwK k)
    (hwF k)
  have hslice := (eventually_gt_atTop a₀).mono fun _ hs ↦
    ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn hH.continuous hU hu
      (fun k ↦ (hw k).of_le (by norm_num)) hwu hdwu (hφ.of_le (by norm_num))
      (fun z hz ↦ hφU z hz.1) hs
  -- This is the thinness beyond the last level for the offsets `0`.
  have h := eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end hH
    hHper hW hJ hJper hK hKW hJt hL hnd hyper hy hyK huy hAuy (c := fun _ ↦ 0)
    (.of_forall fun _ ↦ le_rfl) hφC hφper' hφK hφF hAwy
    (hslice.mono fun _ h ↦ by simpa only [add_zero] using h.1)
    (hslice.mono fun _ h ↦ by simpa only [add_zero] using h.2)
  simpa only [zero_add] using h

/-- **Uniform neck and end bounds for maps converging to a broken configuration, read in end
charts.** Let `U` be an open set of the plane and `φ_e`, for the ends `e` of a finite type, `C³`
charts that map the half-plane `s > a₀` into `U` and are of period one in `t`, as in
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin`. Let the end data
`(J_e, H_e)` and the compact set `K` be as there, for every end `e`, with the suspension of every
`X_{H_e}` globally Lipschitz and every one-periodic orbit of every `H_e` in `K` nondegenerate. Let
`e₀` be an end, `x`, `x₊` one-periodic orbits of `H_{e₀}` in `K` and `y_e` one of `H_e` in `K` for
every end `e ≠ e₀`. Let `u` be a `C¹` map on `U` whose readings `u ∘ φ_e` converge to `x` along
`e₀` and to the `y_e` along the other ends, at `t = 0` and in action, and `v` a `C¹` map whose loops
have actions tending to `A_H(x)` as `s → -∞` and to `A_H(x₊)` as `s → ∞`, with `v(s, 0) → x₊(0)`.
Let `w_k` be `C³` maps on `U` whose readings `w_k ∘ φ_e` beyond the height `R₁` lie in `K` and
solve the Floer equations of the end data, with actions tending to `A_H(x₊)` along `e₀` and to
`A_H(y_e)` along every other end `e`, and `R_k → ∞`, such that `w_k → u` in `C¹` locally uniformly
on `U` and the translates `w_k(φ_{e₀}(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ` of the end `e₀`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for
`s ≥ 2 R_k + ρ` along `e₀`, and `C e^{-κ s}` to that over `y_e` for `s ≥ ρ` along every end
`e ≠ e₀`. -/
theorem exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    {α : Type*} [Finite α] {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a₀ : ℝ} {φ : α → ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ e, ContDiff ℝ 3 (φ e)) (hφU : ∀ e, ∀ z : ℝ × ℝ, a₀ < z.1 → φ e z ∈ U)
    (hφper : ∀ e s t, φ e (s, t + 1) = φ e (s, t)) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {H : α → ℝ → V → ℝ} {J : α → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ e, ContDiff ℝ 3 (uncurry (H e))) (hHper : ∀ e, Periodic (H e) 1) (hW : IsOpen W)
    (hJ : ∀ e, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ e, Periodic (J e) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ e t, ∀ y ∈ K, ω.Tames (J e t y)) {L : α → ℝ≥0}
    (hL : ∀ e, LipschitzWith (L e) (ω.timeDependentHamiltonianSuspension (H e)))
    (hnd : ∀ e, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H e t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H e) (hL e) 0 1) (y 0))
    (e₀ : α) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H e₀ t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H e₀ t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : α → ℝ → V}
    (hy : ∀ e ≠ e₀, ∀ t, HasDerivAt (y e) (ω.hamiltonianVectorField (H e t) (y e t)) t)
    (hyper : ∀ e ≠ e₀, Periodic (y e) 1) (hyK : ∀ e ≠ e₀, ∀ t, y e t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ (u ∘ φ e₀) (s, 0)) atTop (𝓝 (x 0)))
    (hAux : Tendsto (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ (u ∘ φ e₀) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) x)))
    (huy : ∀ e ≠ e₀, Tendsto (fun s ↦ (u ∘ φ e) (s, 0)) atTop (𝓝 (y e 0)))
    (hAuy : ∀ e ≠ e₀, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (u ∘ φ e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hAvx : Tendsto (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction (H e₀) x)))
    (hvxp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvxp : Tendsto (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) U)
    {R₁ : ℝ} (hwK : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ φ e) ζ ∈ K)
    (hwF : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J e ζ.2 ((w k ∘ φ e) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ φ e) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ (w k ∘ φ e₀) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) xp)))
    (hAwy : ∀ e ≠ e₀, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (w k ∘ φ e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hwu : TendstoLocallyUniformlyOn w u l U)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l U)
    (hwv : TendstoLocallyUniformly (fun k z ↦ (w k ∘ φ e₀) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ φ e₀) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ φ e₀) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ φ e₀) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e₀ t) (x t))‖ ≤
            C * Real.exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ φ e₀) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ φ e₀) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e₀ t) (xp t))‖ ≤
            C * Real.exp (-(κ * (s - 2 * R k)))) ∧
      (∀ e ≠ e₀, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ φ e) (s, t) - y e t‖ +
          ‖fderiv ℝ (w k ∘ φ e) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤ C * Real.exp (-(κ * s))) := by
  -- The neck of the end `e₀` and the end `e₀` beyond it are thin.
  obtain ⟨hneck, hend⟩ := eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end hU
    (hφ e₀) (hφU e₀) (hφper e₀) (hH e₀) (hHper e₀) hW (hJ e₀) (hJper e₀) hK hKW (hJt e₀) (hL e₀)
    (hnd e₀) hxper hx hxK hxpper hxp hxpK hu hv hux hAux hAvx hvxp hAvxp hR hw (hwK e₀) (hwF e₀)
    hAwxp hwu hdwu hwv hdwv
  -- The ends `e ≠ e₀`, which do not break, are thin; the return maps at the asymptotic orbits fix
  -- no nonzero vector.
  exact exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin (hφ e₀)
    (hφU e₀) (hφper e₀) hφ hφU hφper (E := {e | e ≠ e₀}) (fun e _ ↦ hH e) (fun e _ ↦ hHper e) hW
    (fun e _ ↦ hJ e) (fun e _ ↦ hJper e) hK hKW (fun e _ ↦ hJt e) hx (by simpa using hxper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e₀) ((hH e₀).of_le (by norm_num)) hx
      (hnd e₀ x hxper hx hxK))
    hxp (by simpa using hxpper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e₀) ((hH e₀).of_le (by norm_num)) hxp
      (hnd e₀ xp hxpper hxp hxpK))
    hy (fun e he ↦ by simpa using hyper e he 0)
    (fun e he _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e) ((hH e).of_le (by norm_num))
      (hy e he) (hnd e (y e) (hyper e he) (hy e he) (hyK e he)))
    (hR.eventually_ge_atTop 0) hw (hwK e₀) (hwF e₀) (fun e _ ↦ hwK e) (fun e _ ↦ hwF e) hneck hend
    fun e he ↦
      eventually_eventually_forall_norm_comp_sub_le_and_integral_le hU (hφ e) (hφU e) (hφper e)
        (hH e) (hHper e) hW (hJ e) (hJper e) hK hKW (hJt e) (hL e) (hnd e) (hyper e he) (hy e he)
        (hyK e he) hu (huy e he) (hAuy e he) hw (hwK e) (hwF e) (hAwy e he) hwu hdwu

end TauCeti.SymplecticForm
