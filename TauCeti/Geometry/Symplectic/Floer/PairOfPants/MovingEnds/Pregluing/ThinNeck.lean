/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.APriori
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.ThinNeck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds

/-!
# Thin necks near a broken sphere with moving input ends

A sphere with moving input ends has input ends at the centers `c i`, of nonzero scales `a i`, and
an output end at `∞`; in real coordinates it is the plane minus the centers,
`U = TauCeti.Floer.movingEndsDomain c`, and its end `e` is read in the chart
`ψ_e = TauCeti.Floer.movingEndChart c a e`. Along the associativity family of the pair-of-pants
product a Floer cylinder breaks off such a sphere at one of its ends `e₀`. Let maps `w_k`, `C³` on
`U`, converge to a configuration broken there: `w_k → u` in `C¹`, locally uniformly on `U`, and
the translates `w_k(ψ_{e₀}(s + 2R_k, t))`, for gluing parameters `R_k → ∞`, converge to a Floer
cylinder `v` from `x` to `x₊` in `C¹`, locally uniformly. Suppose that the readings `w_k ∘ ψ_e`
solve the Floer equations of the end data beyond a height `R₁` with values in a compact set `K` on
which every one-periodic orbit of the end Hamiltonians is nondegenerate, and that no energy is lost
at the ends: the actions of the loops converge to those of the asymptotic orbits.

This file proves that one choice of constants `C`, `κ > 0` and `ρ ≥ 0` then gives, for all large
`k`, the bounds `C e^{-κ (R_k - |s - R_k|)}` on the neck of `e₀`, `C e^{-κ (s - 2 R_k)}` beyond it,
and `C e^{-κ s}` on the other ends (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`).
These are the conclusions of
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`, with
its hypotheses on the necks and ends derived from the convergence rather than assumed, as for the
pair of pants in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`.
With `X_{H_t}(y(t)) = y'(t)` they are the neck and end hypotheses of the convergence of the
orthonormal jets near a broken sphere with moving input ends
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`
and its counterpart at the input ends), the input of the surjectivity of gluing along the
associativity family.

When the discs `|w - c i| < |a i| / 2` of the input ends are pairwise disjoint and lie in the disc
`|w| ≤ 2 exp (2π)`, every chart `ψ_e` maps the half-plane `s > 1` into `U`
(`TauCeti.Floer.movingEndChart_mem_of_one_lt`) and is of period one in `t`. The neck and the end
beyond it of `e₀` are then thin by
`eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end`, and the other ends by
`eventually_eventually_forall_norm_comp_sub_le_and_integral_le`, both read in the charts `ψ_e` on
the domain `U`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends.
-/

public section

open Filter Set Function Topology
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V} {ι : Type*} [Finite ι] {c a : ι → ℂ}

/-- **Uniform neck and end bounds for spheres with moving input ends converging to a broken
configuration.** Let the discs `|w - c i| < |a i| / 2` of the input ends, of nonzero scales, be
pairwise disjoint and lie in the disc `|w| ≤ 2 exp (2π)`. Let the end data `(J_e, H_e)` and the
compact set `K` be as in
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`, with
the suspension of every `X_{H_e}` globally Lipschitz and every one-periodic orbit of every `H_e` in
`K` nondegenerate. Let `x`, `x₊` be one-periodic orbits of `H_{e₀}` in `K` and `y_e` one of `H_e`
in `K` for every end `e ≠ e₀`. Let `u` be a `C¹` map on the plane minus the centers whose readings
along the ends converge to `x` and to the `y_e` at `t = 0` and in action, and `v` a `C¹` map whose
loops have actions tending to `A_H(x)` as `s → -∞` and to `A_H(x₊)` as `s → ∞`, with
`v(s, 0) → x₊(0)`. Let `w_k` be maps `C³` on the plane minus the centers whose readings beyond the
height `R₁` lie in `K` and solve the Floer equations of the end data, with actions tending to
`A_H(x₊)` along `e₀` and to `A_H(y_e)` along every other end `e`, and `R_k → ∞`, such that
`w_k → u` in `C¹` locally uniformly and the translates `w_k(ψ_{e₀}(s + 2R_k, t))` converge to `v`
in `C¹` locally uniformly.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ` of `e₀`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for `s ≥ 2 R_k + ρ` on
`e₀`, and `C e^{-κ s}` to that over `y_e` for `s ≥ ρ` on every end `e ≠ e₀`. -/
theorem
    exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) {ι' : Type*} {l : Filter ι'}
    [l.IsCountablyGenerated] {H : Option ι → ℝ → V → ℝ}
    {J : Option ι → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ e, ContDiff ℝ 3 (uncurry (H e))) (hHper : ∀ e, Periodic (H e) 1) (hW : IsOpen W)
    (hJ : ∀ e, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ e, Periodic (J e) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ e t, ∀ y ∈ K, ω.Tames (J e t y)) {L : Option ι → ℝ≥0}
    (hL : ∀ e, LipschitzWith (L e) (ω.timeDependentHamiltonianSuspension (H e)))
    (hnd : ∀ e, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H e t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H e) (hL e) 0 1) (y 0))
    (e₀ : Option ι) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H e₀ t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H e₀ t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Option ι → ℝ → V}
    (hy : ∀ e ≠ e₀, ∀ t, HasDerivAt (y e) (ω.hamiltonianVectorField (H e t) (y e t)) t)
    (hyper : ∀ e ≠ e₀, Periodic (y e) 1) (hyK : ∀ e ≠ e₀, ∀ t, y e t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u (movingEndsDomain c)) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ (u ∘ movingEndChart c a e₀) (s, 0)) atTop (𝓝 (x 0)))
    (hAux : Tendsto
      (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ (u ∘ movingEndChart c a e₀) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) x)))
    (huy : ∀ e ≠ e₀, Tendsto (fun s ↦ (u ∘ movingEndChart c a e) (s, 0)) atTop (𝓝 (y e 0)))
    (hAuy : ∀ e ≠ e₀, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (u ∘ movingEndChart c a e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hAvx : Tendsto (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction (H e₀) x)))
    (hvxp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvxp : Tendsto (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) xp)))
    {w : ι' → ℝ × ℝ → V} {R : ι' → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (movingEndsDomain c))
    {R₁ : ℝ} (hwK : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ movingEndChart c a e) ζ ∈ K)
    (hwF : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J e ζ.2 ((w k ∘ movingEndChart c a e) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ movingEndChart c a e) ζ :
        ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ (w k ∘ movingEndChart c a e₀) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) xp)))
    (hAwy : ∀ e ≠ e₀, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (w k ∘ movingEndChart c a e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c))
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ movingEndChart c a e₀) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ movingEndChart c a e₀) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e₀) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e₀) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e₀ t) (x t))‖ ≤
            C * Real.exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e₀) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e₀) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e₀ t) (xp t))‖ ≤
            C * Real.exp (-(κ * (s - 2 * R k)))) ∧
      (∀ e ≠ e₀, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e) (s, t) - y e t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤ C * Real.exp (-(κ * s))) := by
  have hU := isOpen_movingEndsDomain c
  -- Beyond the height `1` every end chart lands in the plane minus the centers.
  have hψU (e : Option ι) (z : ℝ × ℝ) (hz : 1 < z.1) :
      movingEndChart c a e z ∈ movingEndsDomain c :=
    movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hz
  -- The neck of `e₀` and that end beyond it are thin.
  obtain ⟨hneck, hend⟩ := eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end hU
    (contDiff_movingEndChart c a e₀) (hψU e₀) (movingEndChart_add_one c a e₀) (hH e₀) (hHper e₀)
    hW (hJ e₀) (hJper e₀) hK hKW (hJt e₀) (hL e₀) (hnd e₀) hxper hx hxK hxpper hxp hxpK hu hv hux
    hAux hAvx hvxp hAvxp hR hw (hwK e₀) (hwF e₀) hAwxp hwu hdwu hwv hdwv
  -- The ends `e ≠ e₀`, which do not break, are thin; the return maps at the asymptotic orbits fix
  -- no nonzero vector.
  exact
    exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    ha hsep hout hH hHper hW hJ hJper hK hKW hJt e₀ hx (by simpa using hxper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e₀) ((hH e₀).of_le (by norm_num)) hx
      (hnd e₀ x hxper hx hxK))
    hxp (by simpa using hxpper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e₀) ((hH e₀).of_le (by norm_num)) hxp
      (hnd e₀ xp hxpper hxp hxpK))
    hy (fun e he ↦ by simpa using hyper e he 0)
    (fun e he _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e) ((hH e).of_le (by norm_num))
      (hy e he) (hnd e (y e) (hyper e he) (hy e he) (hyK e he)))
    (hR.eventually_ge_atTop 0) hw hwK hwF hneck hend fun e he ↦
      eventually_eventually_forall_norm_comp_sub_le_and_integral_le hU
        (contDiff_movingEndChart c a e) (hψU e) (movingEndChart_add_one c a e) (hH e) (hHper e) hW
        (hJ e) (hJper e) hK hKW (hJt e) (hL e) (hnd e) (hyper e he) (hy e he) (hyK e he) hu
        (huy e he) (hAuy e he) hw (hwK e) (hwF e) (hAwy e he) hwu hdwu

end TauCeti.SymplecticForm
