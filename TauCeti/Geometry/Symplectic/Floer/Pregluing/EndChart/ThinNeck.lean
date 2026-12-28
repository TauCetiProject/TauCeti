/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck

/-!
# Uniform neck and end bounds along end charts of maps converging to a broken configuration

Let `w_k` be maps, `C³` on an open domain `U ⊆ ℝ × ℝ`, read along finitely many ends in `C³` charts
that map the half-plane `s > a₀` into `U` and are of period one in `t`, such as the positive end
charts of the pair of pants (`TauCeti.Floer.positiveEndChart`, `a₀ = 0`), the chart of the output
end of the pair of pants recentred along the input-exchange family, or the charts of the ends of a
sphere with moving input ends (`TauCeti.Floer.movingEndChart`, `a₀ = 1`). Suppose that the
readings of `w_k` solve the Floer equations `∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` of the end
data beyond a height `R₁`, with values there in a compact set `K` on which every one-periodic orbit
of the end Hamiltonians is nondegenerate, in a symplectic inner product space `(V, ω)`, that
`w_k → u` in `C¹`, locally uniformly on `U`, and that the maps break at one end `e₀`, read in its
own chart `ψ`: the translates `(w_k ∘ ψ)(s + 2R_k, t)` converge to a Floer cylinder `v` from `x` to
`x₊`. If no energy is lost at the ends, the uniform exponential neck and end bounds behind the
gluing theorem follow on `e₀` and on a finite set `E` of ends that do not break (in the namespace
`TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`).

These are the conclusions of
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin`, with its hypotheses
on the necks and ends derived from the convergence rather than assumed: an end that breaks has a
thin neck and a thin end beyond it
(`eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end`), and an end that does not
break is thin (`eventually_eventually_forall_norm_comp_sub_le_and_integral_le`), both in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck`. The instances for the pair of pants, for
the pair of pants broken at its recentred output end and for the spheres with moving input ends are
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.ThinNeck`,
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.ThinNeck` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.ThinNeck`.

An end that does not break is exponentially thin even when only all large `k` are regular and solve
the equation there
(`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end_of_tendsto`), as for
the ends of solutions on plumbed spheres, read in a fixed part of a pair of pants.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and on the
  associativity of the pair-of-pants product through spheres with moving input ends.
-/

public section

open Filter Set Function Topology
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-- **Uniform neck and end bounds for maps converging to a broken configuration, read in end
charts.** Let `w_k` be `C³` maps on an open domain `U ⊆ ℝ × ℝ`. Read the end `e₀` where the maps
break in a `C³` chart `ψ`, and the ends `e` of a finite set `E` of ends in `C³` charts `φ_e`, all
of which map the half-plane `s > a₀` into `U` and are of period one in `t`. For `e = e₀`
and every `e ∈ E` let the end data `(J_e, H_e)` and the compact set `K` be as in
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin`, with the suspension
of `X_{H_e}` globally Lipschitz and every one-periodic orbit of `H_e` in `K` nondegenerate. Let
`x`, `x₊` be one-periodic orbits of `H_{e₀}` in `K` and `y_e` one of `H_e` in `K` for every
`e ∈ E`. Let `u` be a `C¹` map on `U` whose readings in `ψ` and in the `φ_e`, `e ∈ E`, converge to
`x` and to the `y_e` at `t = 0` and in action, and `v` a `C¹` map whose loops have actions tending
to `A_H(x)` as `s → -∞` and to `A_H(x₊)` as `s → ∞`, with `v(s, 0) → x₊(0)`. Suppose that the
readings `w_k ∘ ψ` and `w_k ∘ φ_e`, `e ∈ E`, beyond the height `R₁` lie in `K` and solve the Floer
equations of the end data, with actions tending to `A_H(x₊)` along `e₀` and to `A_H(y_e)` along
every `e ∈ E`, and let `R_k → ∞`, such that `w_k → u` in `C¹` locally uniformly on `U` and the
translates `(w_k ∘ ψ)(s + 2R_k, t)` converge to `v` in `C¹` locally uniformly.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ` of `e₀`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for `s ≥ 2 R_k + ρ` on
`e₀`, and `C e^{-κ s}` to that over `y_e` for `s ≥ ρ` on every end `e ∈ E`. Nothing is assumed on
the ends outside `insert e₀ E`. -/
theorem exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    {α : Type*} {E : Set α} (hE : E.Finite) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a₀ : ℝ}
    {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiff ℝ 3 ψ) (hψU : ∀ z : ℝ × ℝ, a₀ < z.1 → ψ z ∈ U)
    (hψper : ∀ s t, ψ (s, t + 1) = ψ (s, t)) {φ : α → ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ e ∈ E, ContDiff ℝ 3 (φ e)) (hφU : ∀ e ∈ E, ∀ z : ℝ × ℝ, a₀ < z.1 → φ e z ∈ U)
    (hφper : ∀ e ∈ E, ∀ s t, φ e (s, t + 1) = φ e (s, t)) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {H : α → ℝ → V → ℝ} {J : α → ℝ → V → AlmostComplexStructure V}
    {e₀ : α}
    (hH : ∀ e ∈ insert e₀ E, ContDiff ℝ 3 (uncurry (H e)))
    (hHper : ∀ e ∈ insert e₀ E, Periodic (H e) 1) (hW : IsOpen W)
    (hJ : ∀ e ∈ insert e₀ E, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ e ∈ insert e₀ E, Periodic (J e) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ e ∈ insert e₀ E, ∀ t, ∀ y ∈ K, ω.Tames (J e t y)) {L : α → ℝ≥0}
    (hL : ∀ e ∈ insert e₀ E, LipschitzWith (L e) (ω.timeDependentHamiltonianSuspension (H e)))
    (hnd : ∀ e (he : e ∈ insert e₀ E), ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H e t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H e) (hL e he) 0 1) (y 0))
    {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H e₀ t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H e₀ t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : α → ℝ → V}
    (hy : ∀ e ∈ E, ∀ t, HasDerivAt (y e) (ω.hamiltonianVectorField (H e t) (y e t)) t)
    (hyper : ∀ e ∈ E, Periodic (y e) 1) (hyK : ∀ e ∈ E, ∀ t, y e t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ (u ∘ ψ) (s, 0)) atTop (𝓝 (x 0)))
    (hAux : Tendsto (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ (u ∘ ψ) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) x)))
    (huy : ∀ e ∈ E, Tendsto (fun s ↦ (u ∘ φ e) (s, 0)) atTop (𝓝 (y e 0)))
    (hAuy : ∀ e ∈ E, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (u ∘ φ e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hAvx : Tendsto (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction (H e₀) x)))
    (hvxp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvxp : Tendsto (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) U) {R₁ : ℝ}
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ ψ) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J e₀ ζ.2 ((w k ∘ ψ) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H e₀ z.2) (w k ∘ ψ) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hwKE : ∀ e ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ φ e) ζ ∈ K)
    (hwFE : ∀ e ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J e ζ.2 ((w k ∘ φ e) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ φ e) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e₀) (fun t ↦ (w k ∘ ψ) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e₀) xp)))
    (hAwy : ∀ e ∈ E, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (w k ∘ φ e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hwu : TendstoLocallyUniformlyOn w u l U)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l U)
    (hwv : TendstoLocallyUniformly (fun k z ↦ (w k ∘ ψ) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ ψ) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ ψ) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ ψ) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e₀ t) (x t))‖ ≤
            C * Real.exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ ψ) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ ψ) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e₀ t) (xp t))‖ ≤
            C * Real.exp (-(κ * (s - 2 * R k)))) ∧
      (∀ e ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ φ e) (s, t) - y e t‖ +
          ‖fderiv ℝ (w k ∘ φ e) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤ C * Real.exp (-(κ * s))) := by
  have h₀ := mem_insert e₀ E
  have h₀E {e : α} (he : e ∈ E) : e ∈ insert e₀ E := mem_insert_of_mem e₀ he
  -- The neck of `e₀` and that end beyond it are thin.
  obtain ⟨hneck, hend⟩ := eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end hU
    hψ hψU hψper (hH e₀ h₀) (hHper e₀ h₀) hW (hJ e₀ h₀) (hJper e₀ h₀) hK hKW (hJt e₀ h₀)
    (hL e₀ h₀) (hnd e₀ h₀) hxper hx hxK hxpper hxp hxpK hu hv hux hAux hAvx hvxp hAvxp hR hw hwK
    hwF hAwxp hwu hdwu hwv hdwv
  -- The ends of `E`, which do not break, are thin; the return maps at the asymptotic orbits fix
  -- no nonzero vector.
  exact exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_thin hE hψ hψU
    hψper hφ hφU hφper hH hHper hW hJ hJper hK hKW hJt hx (by simpa using hxper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e₀ h₀)
      ((hH e₀ h₀).of_le (by norm_num)) hx (hnd e₀ h₀ x hxper hx hxK))
    hxp (by simpa using hxpper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e₀ h₀)
      ((hH e₀ h₀).of_le (by norm_num)) hxp (hnd e₀ h₀ xp hxpper hxp hxpK))
    hy (fun e he ↦ by simpa using hyper e he 0)
    (fun e he _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e (h₀E he))
      ((hH e (h₀E he)).of_le (by norm_num)) (hy e he)
      (hnd e (h₀E he) (y e) (hyper e he) (hy e he) (hyK e he)))
    (hR.eventually_ge_atTop 0) hw hwK hwF hwKE hwFE hneck hend fun e he ↦
      eventually_eventually_forall_norm_comp_sub_le_and_integral_le hU (hφ e he) (hφU e he)
        (hφper e he) (hH e (h₀E he)) (hHper e (h₀E he)) hW (hJ e (h₀E he)) (hJper e (h₀E he)) hK
        hKW (hJt e (h₀E he)) (hL e (h₀E he)) (hnd e (h₀E he)) (hyper e he) (hy e he) (hyK e he)
        hu (huy e he) (hAuy e he) hw (hwKE e he) (hwFE e he) (hAwy e he) hwu hdwu

/-- **Exponential bounds on an end that does not break, for maps which are only eventually
regular.** Let the end data `(J, H)` and the compact set `K` be as in
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`, with the
suspension of `X_H` globally Lipschitz and every one-periodic orbit of `H` in `K` nondegenerate, and
let `y` be a one-periodic orbit of `H` in `K`. Let `φ` be a `C³` chart of period one in `t` which
maps the half-plane `s > a₀` into an open set `U`, and let `u` be a `C¹` map on `U` whose readings
`u ∘ φ` converge to `y` at `t = 0` and in action. Let `w_k → u` in `C¹`, locally uniformly on `U`,
where for all large `k` the map `w_k` is `C³` on `U`, and its readings `w_k ∘ φ` beyond the height
`R₁` lie in `K` and solve the Floer equation of `(J, H)`, with actions tending to `A_H(y)`.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bound
`C e^{-κ s}` on the distance of `w_k ∘ φ`, in values and derivatives, to the stationary cylinder
over `y` for `s ≥ ρ`. Unlike in
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`, the finitely many
maps that are not regular, or do not solve the equation, are allowed. -/
theorem exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end_of_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {H : ℝ → V → ℝ}
    {J : ℝ → V → AlmostComplexStructure V}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {y : ℝ → V} (hyper : Periodic y 1)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a₀ : ℝ} {φ : ℝ × ℝ → ℝ × ℝ}
    (hφ : ContDiff ℝ 3 φ) (hφU : ∀ z : ℝ × ℝ, a₀ < z.1 → φ z ∈ U)
    (hφper : ∀ s t, φ (s, t + 1) = φ (s, t)) {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u U)
    (huy : Tendsto (fun s ↦ (u ∘ φ) (s, 0)) atTop (𝓝 (y 0)))
    (hAuy : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ (u ∘ φ) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    {w : ι → ℝ × ℝ → V} (hw : ∀ᶠ k in l, ContDiffOn ℝ 3 (w k) U) {R₁ : ℝ}
    (hwK : ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ φ) ζ ∈ K)
    (hwF : ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ φ) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ φ) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hAwy : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction H (fun t ↦ (w k ∘ φ) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    (hwu : TendstoLocallyUniformlyOn w u l U)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l U) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ φ) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ φ) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
            C * Real.exp (-(κ * s)) := by
  classical
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨0, 1, one_pos, 0, le_rfl, eventually_bot⟩
  -- Replace the finitely many irregular maps by a regular one.
  have hgood := hw.and (hwK.and hwF)
  obtain ⟨k₀, hk₀⟩ := hgood.exists
  set G : (ℝ × ℝ → V) → Prop := fun f ↦ ContDiffOn ℝ 3 f U ∧
    (∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (f ∘ φ) ζ ∈ K) ∧
    ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((f ∘ φ) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (f ∘ φ) ζ : ℝ × ℝ →ₗ[ℝ] V)
  set w' : ι → ℝ × ℝ → V := fun k ↦ if G (w k) then w k else w k₀ with hw'def
  have hG (k : ι) : G (w' k) := by
    by_cases hk : G (w k)
    · simpa only [hw'def, ite_eq_left hk] using hk
    · simpa only [hw'def, ite_eq_right hk] using hk₀
  have hev : ∀ᶠ k in l, w' k = w k := hgood.mono fun k hk ↦ ite_eq_left hk
  have hthin := eventually_eventually_forall_norm_comp_sub_le_and_integral_le hU hφ hφU hφper hH
    hHper hW hJ hJper hK hKW hJt hL hnd hyper hy hyK hu huy hAuy (fun k ↦ (hG k).1)
    (fun k ↦ (hG k).2.1) (fun k ↦ (hG k).2.2) (by
      filter_upwards [hAwy, hev] with k hk hkw
      rwa [hkw])
    (hwu.congr_inseparable (hev.mono fun k hk z _ ↦ .of_eq (by rw [hk])))
    (hdwu.congr_inseparable (hev.mono fun k hk z _ ↦ .of_eq (by rw [hk])))
  obtain ⟨C, κ, hκ, ρ, hρ, hb⟩ :=
    exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end hH hHper hW hJ hJper
      hK hKW hJt hy (by simpa using hyper 0)
      (fun v ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL (hH.of_le (by norm_num)) hy
        (hnd y hyper hy hyK)) hφ hφU hφper (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl)
      (fun k ↦ (hG k).1) (fun k ↦ (hG k).2.1) (fun k ↦ (hG k).2.2)
      (by simpa only [zero_add] using hthin)
  refine ⟨C, κ, hκ, ρ, hρ, ?_⟩
  filter_upwards [hb, hev] with k hk hkw s hs t ht
  simpa only [hkw, sub_zero] using hk s (by simpa using hs) t ht

end TauCeti.SymplecticForm
