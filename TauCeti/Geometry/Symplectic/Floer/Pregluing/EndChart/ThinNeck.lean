/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck

/-!
# Uniform neck and end bounds near a broken configuration, read in end charts

Let `U` be an open set of the plane, in the real coordinates `ℝ × ℝ ≃ ℂ`, such as the pair of pants
`ℂ ∖ {0, 1}` or a sphere with moving input ends, and let `φ_e`, for the ends `e` of a finite type,
be `C³` charts that map a half-plane `s > a₀` into `U` and are of period one in `t`, such as the
positive end charts of the pair of pants (`TauCeti.Floer.positiveEndChart`) or the end charts of a
sphere with moving input ends (`TauCeti.Floer.movingEndChart`). Let maps `w_k`, `C³` on `U`, have
readings `w_k ∘ φ_e` that solve the Floer equation `∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` of the
end data beyond a height `R₁`, with values there in a compact set `K` on which every one-periodic
orbit of the end Hamiltonians is nondegenerate. Suppose that `w_k → u` in `C¹`, locally uniformly
on `U`, that along the end `e₀` the translates `w_k(φ_{e₀}(s + 2R_k, t))`, for gluing parameters
`R_k → ∞`, converge to a Floer cylinder `v` in `C¹`, locally uniformly, and that no energy is lost
at the ends.

This file proves that one choice of `C`, `κ > 0` and `ρ ≥ 0` then gives the uniform exponential
neck and end bounds behind the gluing theorem (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`). The end `e₀`
has a thin neck and a thin end beyond it
(`TauCeti.SymplecticForm.eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end`),
and every other end is thin
(`TauCeti.SymplecticForm.eventually_eventually_forall_norm_comp_sub_le_and_integral_le`), both in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck`; the bounds from thin necks and ends
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin` of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori` then apply. Its readings in the
positive end charts of the pair of pants and in the end charts of a sphere with moving input ends
are in the namespace `TauCeti.SymplecticForm`,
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
