/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.APriori
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck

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

The thinness is proved end by end, read in the positive end chart `φ'_r` of each end, which maps
the half-plane `s > 0` into `S` and is of period one in `t`
(`TauCeti.Floer.positiveEndChart_add_one`): an end that breaks has a thin neck and a thin end
beyond it (`eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end`), and an end that
does not break is thin (`eventually_eventually_forall_norm_comp_sub_le_and_integral_le`), both in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck` for maps on any open set of the plane. Their
proofs are the energy accounting and the isolation of nondegenerate orbits for half-cylinders,
applied to the readings of `w_k`.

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
  -- The neck of the end `q` and the end `q` beyond it are thin.
  obtain ⟨hneck, hend⟩ := eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end
    isOpen_thricePuncturedSphereReal (a₀ := 0) (contDiff_positiveEndChart q 3)
    (fun _ hz ↦ positiveEndChart_mem_thricePuncturedSphereReal hz) (positiveEndChart_add_one q)
    (hH q) (hHper q) hW (hJ q) (hJper q) hK hKW (hJt q) (hL q) (hnd q) hxper hx hxK hxpper hxp hxpK
    hu hv hux hAux hAvx hvxp hAvxp hR hw (hwK q) (hwF q) hAwxp hwu hdwu hwv hdwv
  -- The ends `r ≠ q`, which do not break, are thin; the return maps at the asymptotic orbits fix
  -- no nonzero vector.
  exact
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    (E := {r | r ≠ q}) (fun r _ ↦ hH r) (fun r _ ↦ hHper r) hW (fun r _ ↦ hJ r)
    (fun r _ ↦ hJper r) hK hKW (fun r _ ↦ hJt r) hx (by simpa using hxper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL q) ((hH q).of_le (by norm_num)) hx
      (hnd q x hxper hx hxK))
    hxp (by simpa using hxpper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL q) ((hH q).of_le (by norm_num)) hxp
      (hnd q xp hxpper hxp hxpK))
    hy (fun r hr ↦ by simpa using hyper r hr 0)
    (fun r hr _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL r) ((hH r).of_le (by norm_num))
      (hy r hr) (hnd r (y r) (hyper r hr) (hy r hr) (hyK r hr)))
    (hR.eventually_ge_atTop 0) hw (fun r _ ↦ hwK r) (fun r _ ↦ hwF r) hneck hend fun r hr ↦
      eventually_eventually_forall_norm_comp_sub_le_and_integral_le
        isOpen_thricePuncturedSphereReal (a₀ := 0) (contDiff_positiveEndChart r 3)
        (fun _ hz ↦ positiveEndChart_mem_thricePuncturedSphereReal hz)
        (positiveEndChart_add_one r) (hH r) (hHper r) hW (hJ r) (hJper r) hK hKW (hJt r) (hL r)
        (hnd r) (hyper r hr) (hy r hr) (hyK r hr) hu (huy r hr) (hAuy r hr) hw (hwK r) (hwF r)
        (hAwy r hr) hwu hdwu

end TauCeti.SymplecticForm
