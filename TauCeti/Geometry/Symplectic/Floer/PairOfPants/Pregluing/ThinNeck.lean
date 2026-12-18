/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.APriori
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Reading
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Thin necks of pairs of pants converging to a broken pair of pants

Let `w_k` be Floer pairs of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
ends, read in the positive end charts `φ'_r` (`TauCeti.Floer.positiveEndChart`), solve the Floer
equation `∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` of the end data beyond a height `R₁`, with values
there in a compact set `K` on which every one-periodic orbit of the end Hamiltonians is
nondegenerate. Suppose that the `w_k` converge to a pair of pants `u` broken at its end `q` at an
orbit `x` into a Floer cylinder `v` from `x` to `x₊`, with gluing parameters `R_k → ∞`:

* `w_k → u` in `C¹`, locally uniformly on `S`;
* read in `φ'_q`, the translates `w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹`, locally
  uniformly;
* no energy is lost at the ends: the loops of `u` along `q` have actions tending to `A_H(x)`, those
  of `v` to `A_H(x)` and `A_H(x₊)`, and along every other end `r` the loops of `u` have actions
  tending to `A_H(y_r)`; the loops of `w_k` have actions tending to `A_H(x₊)` along `q` and to
  `A_H(y_r)` along `r`.

This file proves that the necks and ends of such a sequence are thin, and hence that it satisfies
the uniform exponential neck and end bounds behind the gluing theorem
(in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`):
with constants `C`, `κ > 0` and `ρ ≥ 0` independent of `k`, for all large `k` the readings of `w_k`
are within `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ` of the end `q`, within `C e^{-κ (s - 2 R_k)}` of that over `x₊` for
`s ≥ 2 R_k + ρ`, and within `C e^{-κ s}` of that over `y_r` for `s ≥ ρ` on every other end `r`.
These are the conclusions of
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`,
with its hypotheses on the necks and ends derived from the convergence and the actions at the ends
rather than assumed, as for Floer cylinders in
`TauCeti.SymplecticForm.`
`eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction`.

The readings of `w_k` in the end charts are Floer half-cylinders beyond the height `max R₁ 0`, of
period one in `t` (`TauCeti.Floer.positiveEndChart_add_one`). Their necks and ends are thin by the
energy accounting and the isolation of nondegenerate orbits for half-cylinders
(`TauCeti.SymplecticForm.`
`eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck` and
`TauCeti.SymplecticForm.`
`eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end`),
which ask only for the convergence of the loops of `w_k` at `t = 0` and in action. On the side of
`u` these follow from the `C¹` convergence of the readings on compact windows
(`TauCeti.Floer.eventually_forall_norm_comp_positiveEndChart_sub_add_norm_sub_le`), and on the
side of `v` from the locally uniform convergence of the translates, through the convergence of
actions under uniform `C¹` convergence on a slice
(`TauCeti.SymplecticForm.tendsto_hamiltonianAction_slice_of_tendstoUniformlyOn`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
-/

public section

open Filter Set Function Topology TauCeti.ThricePuncturedSphere
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-- If maps on the pair of pants converge to `u` in `C¹`, locally uniformly, then read in the
positive end chart of an end `r`, their loops at every height `s > 0` converge to those of `u`, at
`t = 0` and in action. -/
private theorem eventually_tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction
    (r : Puncture) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {H : ℝ → V → ℝ}
    (hH : Continuous (uncurry H))
    {w : ι → ℝ × ℝ → V} {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal) :
    ∀ᶠ s in atTop,
      Tendsto (fun k ↦ (w k ∘ positiveEndChart r) (s, 0)) l
        (𝓝 ((u ∘ positiveEndChart r) (s, 0))) ∧
      Tendsto (fun k ↦ ω.hamiltonianAction H (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) l
        (𝓝 (ω.hamiltonianAction H (fun t ↦ (u ∘ positiveEndChart r) (s, t)))) := by
  have hφ {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) :
      ContDiffOn ℝ 1 (f ∘ positiveEndChart r) (Ioi 0 ×ˢ univ) :=
    hf.comp (contDiff_positiveEndChart r 1).contDiffOn fun z hz ↦
      positiveEndChart_mem_thricePuncturedSphereReal hz.1
  filter_upwards [eventually_gt_atTop 0] with s hs
  -- On the segment `{s} × [0, 1]` the readings converge uniformly in `C¹`.
  have h {ε : ℝ} (hε : 0 < ε) := eventually_forall_norm_comp_positiveEndChart_sub_add_norm_sub_le
    r hu hw hwu hdwu hs s (half_pos hε)
  have h₀ : TendstoUniformlyOn (fun k t ↦ (w k ∘ positiveEndChart r) (s, t))
      (fun t ↦ (u ∘ positiveEndChart r) (s, t)) l (Icc 0 1) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ by
      filter_upwards [h hε] with k hk t ht
      have hkt := hk (s, t) ⟨⟨le_rfl, le_rfl⟩, ht⟩
      rw [dist_comm, dist_eq_norm]
      linarith [norm_nonneg (fderiv ℝ (w k ∘ positiveEndChart r) (s, t) -
        fderiv ℝ (u ∘ positiveEndChart r) (s, t))]
  have h₁ : TendstoUniformlyOn (fun k t ↦ fderiv ℝ (w k ∘ positiveEndChart r) (s, t))
      (fun t ↦ fderiv ℝ (u ∘ positiveEndChart r) (s, t)) l (Icc 0 1) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ by
      filter_upwards [h hε] with k hk t ht
      have hkt := hk (s, t) ⟨⟨le_rfl, le_rfl⟩, ht⟩
      rw [dist_comm, dist_eq_norm]
      linarith [norm_nonneg ((w k ∘ positiveEndChart r) (s, t) - (u ∘ positiveEndChart r) (s, t))]
  exact ⟨h₀.tendsto_at ⟨le_rfl, zero_le_one⟩,
    ω.tendsto_hamiltonianAction_slice_of_tendstoUniformlyOn hH (isOpen_Ioi.prod isOpen_univ)
      (fun t _ ↦ ⟨hs, mem_univ t⟩) (.of_forall fun k ↦ hφ (hw k)) (hφ hu) h₀ h₁⟩

/-- If the readings `w_k ∘ φ'_q` in the positive end chart of an end `q` are `C¹` beyond a height
`a₀`, and their translates `w_k(φ'_q(s + 2R_k, t))`, for `2 R_k → ∞`, converge to `v` in `C¹`,
locally uniformly, then their loops at every height `s + 2R_k` converge to those of `v`, at `t = 0`
and in action. -/
private theorem tendsto_comp_positiveEndChart_add_and_tendsto_hamiltonianAction (q : Puncture)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {H : ℝ → V → ℝ}
    (hH : Continuous (uncurry H)) {w : ι → ℝ × ℝ → V} {v : ℝ × ℝ → V} {R : ι → ℝ} {a₀ : ℝ}
    (hR : Tendsto (fun k ↦ 2 * R k) l atTop)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k ∘ positiveEndChart q) (Ioi a₀ ×ˢ univ)) (hv : ContDiff ℝ 1 v)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (s : ℝ) :
    Tendsto (fun k ↦ (w k ∘ positiveEndChart q) (s + 2 * R k, 0)) l (𝓝 (v (s, 0))) ∧
      Tendsto (fun k ↦ ω.hamiltonianAction H
          (fun t ↦ (w k ∘ positiveEndChart q) (s + 2 * R k, t))) l
        (𝓝 (ω.hamiltonianAction H (fun t ↦ v (s, t)))) := by
  have hd : (fun k ↦ fderiv ℝ (fun z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0)))) =
      fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0)) :=
    funext fun k ↦ funext fun z ↦ fderiv_comp_add_right _
  have h₀ := (hwv.tendstoLocallyUniformlyOn (s := univ)).tendstoUniformlyOn_slice_right (a := s)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun _ _ ↦ mem_univ _
  have h₁ := ((hd ▸ hdwv).tendstoLocallyUniformlyOn (s := univ)).tendstoUniformlyOn_slice_right
    (a := s) (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun _ _ ↦ mem_univ _
  -- Once `2 R_k ≥ a₀ - s + 1`, the translates are `C¹` near the segment `{s} × [0, 1]`.
  have hC : ∀ᶠ k in l, ContDiffOn ℝ 1
      (fun z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (Ioi (s - 1) ×ˢ univ) := by
    filter_upwards [hR.eventually_ge_atTop (a₀ - s + 1)] with k hk
    -- The first coordinate of the translate of `z` is `z.1 + 2 R_k`, by definition of the sum.
    exact (hw k).comp (contDiff_id.add contDiff_const).contDiffOn
      fun z hz ↦ ⟨show a₀ < z.1 + 2 * R k by linarith [mem_Ioi.1 hz.1], mem_univ _⟩
  have hA := ω.tendsto_hamiltonianAction_slice_of_tendstoUniformlyOn hH
    (isOpen_Ioi.prod isOpen_univ) (fun t _ ↦ ⟨sub_one_lt s, mem_univ t⟩) hC hv.contDiffOn h₀ h₁
  exact ⟨by simpa only [Prod.mk_add_mk, add_zero] using h₀.tendsto_at ⟨le_rfl, zero_le_one⟩,
    by simpa only [Prod.mk_add_mk, add_zero] using hA⟩

/-- The reading `w ∘ φ'_r` in the positive end chart of an end `r` of a map `w`, `C³` on the pair of
pants, whose reading lies in `K` and solves the Floer equation of `(J, H)` beyond the height `R₁`,
is a Floer half-cylinder on `(max R₁ 0, ∞) × ℝ` with loops of period one in `K`. -/
private theorem contDiffOn_comp_positiveEndChart_and_floer {H : ℝ → V → ℝ}
    {J : ℝ → V → AlmostComplexStructure V} {w : ℝ × ℝ → V}
    (hw : ContDiffOn ℝ 3 w thricePuncturedSphereReal) (r : Puncture) {R₁ : ℝ}
    (hwK : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w ∘ positiveEndChart r) ζ ∈ K)
    (hwF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w ∘ positiveEndChart r) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w ∘ positiveEndChart r) ζ :
        ℝ × ℝ →ₗ[ℝ] V)) :
    ContDiffOn ℝ 3 (w ∘ positiveEndChart r) (Ioi (max R₁ 0) ×ˢ univ) ∧
      (∀ s ∈ Ioi (max R₁ 0), Periodic (fun t ↦ (w ∘ positiveEndChart r) (s, t)) 1) ∧
      (∀ s ∈ Ioi (max R₁ 0), ∀ t, (w ∘ positiveEndChart r) (s, t) ∈ K) ∧
      ∀ z ∈ Ioi (max R₁ 0) ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 ((w ∘ positiveEndChart r) z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w ∘ positiveEndChart r) z :
          ℝ × ℝ →ₗ[ℝ] V) :=
  ⟨hw.comp (contDiff_positiveEndChart r 3).contDiffOn fun z hz ↦
      positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hz.1),
    fun s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one],
    fun s hs t ↦ hwK (s, t) ((le_max_left _ _).trans (le_of_lt hs)),
    fun z hz ↦ hwF z ((le_max_left _ _).trans (le_of_lt hz.1))⟩

/-- **Uniform neck and end bounds for pairs of pants converging to a broken pair of pants.** Let
the end data `(J_r, H_r)` and the compact set `K` be as in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`,
with the suspension of every `X_{H_r}` globally Lipschitz and every one-periodic orbit of every
`H_r` in `K` nondegenerate. Let `x`, `x₊` be one-periodic orbits of `H_q` in `K` and `y_r` one of
`H_r` in `K` for every end `r ≠ q`. Let `u` be a `C¹` map on `S` whose readings along the ends
converge to `x` and to the `y_r` at `t = 0` and in action, and `v` a `C¹` map whose loops have
actions tending to `A_H(x)` as `s → -∞` and to `A_H(x₊)` as `s → ∞`, with `v(s, 0) → x₊(0)`. Let
`w_k` be maps `C³` on `S` whose readings beyond the height `R₁` lie in `K` and solve the Floer
equation of the end data, with actions tending to `A_H(x₊)` along `q` and to `A_H(y_r)` along
every other end `r`, and `R_k → ∞`, such that `w_k → u` in `C¹` locally uniformly on `S` and the
translates `w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ` of the end `q`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for
`s ≥ 2 R_k + ρ` on the end `q`, and `C e^{-κ s}` to that over `y_r` for `s ≥ ρ` on every end
`r ≠ q`. -/
theorem
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {H : Puncture → ℝ → V → ℝ}
    {J : Puncture → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r))) (hHper : ∀ r, Periodic (H r) 1) (hW : IsOpen W)
    (hJ : ∀ r, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ r, Periodic (J r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ r t, ∀ y ∈ K, ω.Tames (J r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r) (ω.timeDependentHamiltonianSuspension (H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H r t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H r) (hL r) 0 1) (y 0))
    (q : Puncture) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H q t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H q t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V}
    (hy : ∀ r ≠ q, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hyper : ∀ r ≠ q, Periodic (y r) 1) (hyK : ∀ r ≠ q, ∀ t, y r t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ (u ∘ positiveEndChart q) (s, 0)) atTop (𝓝 (x 0)))
    (hAux : Tendsto
      (fun s ↦ ω.hamiltonianAction (H q) (fun t ↦ (u ∘ positiveEndChart q) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H q) x)))
    (huy : ∀ r ≠ q, Tendsto (fun s ↦ (u ∘ positiveEndChart r) (s, 0)) atTop (𝓝 (y r 0)))
    (hAuy : ∀ r ≠ q, Tendsto
      (fun s ↦ ω.hamiltonianAction (H r) (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H r) (y r))))
    (hAvx : Tendsto (fun s ↦ ω.hamiltonianAction (H q) (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction (H q) x)))
    (hvxp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvxp : Tendsto (fun s ↦ ω.hamiltonianAction (H q) (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H q) xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    {R₁ : ℝ} (hwK : ∀ r k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hwF : ∀ r k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J r ζ.2 ((w k ∘ positiveEndChart r) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ positiveEndChart r) ζ :
        ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H q) (fun t ↦ (w k ∘ positiveEndChart q) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H q) xp)))
    (hAwy : ∀ r ≠ q, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H r) (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H r) (y r))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (x t))‖ ≤
              C * Real.exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart q) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (xp t))‖ ≤
              C * Real.exp (-(κ * (s - 2 * R k)))) ∧
      (∀ r ≠ q, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C * Real.exp (-(κ * s))) := by
  -- The readings of `w_k` in the end charts are Floer half-cylinders beyond `max R₁ 0`.
  have hwr (r : Puncture) (k : ι) :=
    contDiffOn_comp_positiveEndChart_and_floer (hw k) r (hwK r k) (hwF r k)
  -- The loops of the readings of `w_k` converge to those of `u` near the first level, and to
  -- those of `v` near the broken-off level.
  have hslice (r : Puncture) :=
    eventually_tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction (ω := ω) r
      (hH r).continuous hu (fun k ↦ (hw k).of_le (by norm_num)) hwu hdwu
  have hR2 : Tendsto (fun k ↦ 2 * R k) l atTop := hR.const_mul_atTop two_pos
  have hvslice := tendsto_comp_positiveEndChart_add_and_tendsto_hamiltonianAction (ω := ω) q
    (hH q).continuous hR2 (fun k ↦ (hwr q k).1.of_le (by norm_num)) hv hwv hdwv
  -- The return maps at the asymptotic orbits fix no nonzero vector.
  have hdy (r : Puncture) {z : ℝ → V} (hzper : Periodic z 1)
      (hz : ∀ t, HasDerivAt z (ω.hamiltonianVectorField (H r t) (z t)) t) (hzK : ∀ t, z t ∈ K)
      (v : V) (hv : dysonSeriesLeft
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H r t)) (z t)) 1 v = v) : v = 0 :=
    ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL r) ((hH r).of_le (by norm_num)) hz
      (hnd r z hzper hz hzK) hv
  refine
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    hH hHper hW hJ hJper hK hKW hJt q hx (by simpa using hxper 0) (hdy q hxper hx hxK)
    hxp (by simpa using hxpper 0) (hdy q hxpper hxp hxpK) hy
    (fun r hr ↦ by simpa using hyper r hr 0)
    (fun r hr ↦ hdy r (hyper r hr) (hy r hr) (hyK r hr)) (hR.eventually_ge_atTop 0) hw hwK hwF
    ?_ ?_ fun r hr ↦ ?_
  -- The neck of the end `q` is thin.
  · exact eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck (hH q)
      (hHper q) hW (hJ q) (hJper q) hK hKW (hJt q) (hL q) (hnd q) hxper hx hxK hux hAux hAvx hR2
      (fun k ↦ (hwr q k).1) (fun k ↦ (hwr q k).2.1)
      (fun k ↦ (hwr q k).2.2.1) (fun k ↦ (hwr q k).2.2.2) ((hslice q).mono fun _ h ↦ h.1)
      ((hslice q).mono fun _ h ↦ h.2) (.of_forall fun s ↦ (hvslice s).2)
  -- The end `q` beyond the neck is thin.
  · exact eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end (hH q)
      (hHper q) hW (hJ q) (hJper q) hK hKW (hJt q) (hL q) (hnd q) hxpper hxp hxpK hvxp hAvxp
      (hR2.eventually_ge_atTop 0) (fun k ↦ (hwr q k).1) (fun k ↦ (hwr q k).2.1)
      (fun k ↦ (hwr q k).2.2.1) (fun k ↦ (hwr q k).2.2.2) hAwxp
      (.of_forall fun s ↦ (hvslice s).1) (.of_forall fun s ↦ (hvslice s).2)
  -- The ends `r ≠ q`, which do not break, are thin.
  · have h := eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end
      (hH r) (hHper r) hW (hJ r) (hJper r) hK hKW (hJt r) (hL r) (hnd r) (hyper r hr) (hy r hr)
      (hyK r hr) (huy r hr) (hAuy r hr) (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl)
      (fun k ↦ (hwr r k).1) (fun k ↦ (hwr r k).2.1) (fun k ↦ (hwr r k).2.2.1)
      (fun k ↦ (hwr r k).2.2.2) (hAwy r hr)
      ((hslice r).mono fun _ h ↦ by simpa only [add_zero] using h.1)
      ((hslice r).mono fun _ h ↦ by simpa only [add_zero] using h.2)
    simpa only [zero_add] using h

end TauCeti.SymplecticForm
