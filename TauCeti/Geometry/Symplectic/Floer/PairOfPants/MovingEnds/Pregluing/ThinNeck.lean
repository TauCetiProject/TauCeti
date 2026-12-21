/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.ThinNeck
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds

/-!
# Thin necks near a sphere with moving input ends broken at an end

A sphere with moving input ends has input ends at the centers `c i`, of nonzero scales `a i`, and
an output end at `∞`. In real coordinates it is the plane minus the centers,
`U = TauCeti.Floer.movingEndsDomain c`, and its end `e` is read in the chart
`ψ_e = TauCeti.Floer.movingEndChart c a e`: the positive end chart `φ'_∞` for the output end, and
`A_i ∘ φ'_0`, `A_i(w) = c i + a i w`, for the input end `i`. The members of the associativity
family of the pair-of-pants product live on such spheres, and their one-dimensional moduli spaces
break off Floer cylinders at the ends.

Let maps `w_k`, `C³` on `U`, converge to a configuration broken at the end `e₀`: `w_k → u` in `C¹`,
locally uniformly on `U`, and the translates `w_k(ψ_{e₀}(s + 2R_k, t))`, for gluing parameters
`R_k → ∞`, converge to a Floer cylinder `v` from `x` to `x₊` in `C¹`, locally uniformly. Suppose
that the readings `w_k ∘ ψ_e` solve the Floer equations of the end data `(J_e, H_e)` beyond a
height `R₁`, with values in a compact set `K` on which every one-periodic orbit of the end
Hamiltonians is nondegenerate, and that no energy is lost at the ends: the actions of the loops
converge to those of the asymptotic orbits. This file proves that one choice of constants `C`,
`κ > 0` and `ρ ≥ 0` then gives, for all large `k`, the distance of the readings to the stationary
cylinders over the asymptotic orbits, in `C¹`, at most

* `C e^{-κ (R_k - |s - R_k|)}` on the neck `|s - R_k| ≤ R_k - ρ` of the end `e₀`, near `x`;
* `C e^{-κ (s - 2 R_k)}` for `s ≥ 2 R_k + ρ` on the end `e₀`, near `x₊`;
* `C e^{-κ s}` for `s ≥ ρ` on every other end `e`, near its orbit `y_e`

(in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`).
These are the neck and end bounds that
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`
(for `e₀` the output end, where `ψ_{e₀} = φ'_∞` by `TauCeti.Floer.movingEndChart_none`) and its
counterpart at an input end assume, after rewriting `X_{H_t}(x(t))` as the derivative of the orbit.
They are the counterpart on a sphere with moving input ends of the bounds for pairs of pants,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`.

Beyond the height `1` every chart `ψ_e` lands in `U`, for disjoint input discs
`|w - c i| < |a i| / 2` inside the disc `|w| ≤ 2 exp (2π)`
(`TauCeti.Floer.movingEndChart_mem_of_one_lt`), as is the case along the associativity family
(`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`), and
`ψ_e` has period one in `t` (`TauCeti.Floer.movingEndChart_add_one`). So the neck and the end beyond
it of `e₀` are thin by `eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end`, and
the other ends by `eventually_eventually_forall_norm_comp_sub_le_and_integral_le`. The readings
are Floer half-cylinders beyond the height `max R₁ 1`, and the exponential decay of thin necks and
ends of half-cylinders
(`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck` and
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`) gives the
bounds, whose constants over the finitely many ends are merged by
`TauCeti.exists_pos_forall_mem_eventually_le_mul_exp` and
`TauCeti.exists_pos_eventually_le_mul_exp_of_neck_of_ends`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
-/

public section

open Filter Set Function Topology Real TauCeti.ThricePuncturedSphere
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

omit [FiniteDimensional ℝ V] in
/-- The readings `w_k ∘ ψ_e` of maps `C³` on a sphere with moving input ends, in the chart of an end
`e`, are `C³` beyond the height `max R₁ 1` and of period one in time, the hypotheses of the
half-cylinder bounds
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`. -/
private theorem contDiffOn_comp_movingEndChart_and_periodic {ι : Type*} {c a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * exp (2 * π)) (e : Option ι) {β : Type*}
    {w : β → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 3 (w k) (movingEndsDomain c)) (R₁ : ℝ) :
    (∀ k, ContDiffOn ℝ 3 (w k ∘ movingEndChart c a e) {ζ : ℝ × ℝ | max R₁ 1 < ζ.1}) ∧
      ∀ k s, max R₁ 1 < s → Periodic (fun t ↦ (w k ∘ movingEndChart c a e) (s, t)) 1 :=
  ⟨fun k ↦ (hw k).comp (contDiff_movingEndChart c a e).contDiffOn fun _ hζ ↦
    movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout ((le_max_right R₁ 1).trans_lt hζ),
    fun k s _ t ↦ by simp only [comp_apply, movingEndChart_add_one]⟩

/-- **Uniform bounds on an end of a sphere with moving input ends that does not break.** Let the
discs `|w - c i| < |a i| / 2` of the input ends, of nonzero scales, be pairwise disjoint and lie in
the disc `|w| ≤ 2 exp (2π)`, and let `e` be an end. Let `H`, `J`, `K` be as in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`
and `y` a one-periodic orbit of `H` in `K`. Let `u` be a `C¹` map on `U` whose readings in `ψ_e`
converge to `y` at `t = 0` and in action, and let `w_k` be maps `C³` on `U` whose readings in `ψ_e`
lie in `K` beyond the height `R₁` and solve the Floer equation of `(J, H)` there, with actions
tending to `A_H(y)`, such that `w_k → u` in `C¹` locally uniformly on `U`. Then there are `C`,
`κ > 0` and `ρ ≥ 0` such that, for all large `k`, `s ≥ ρ` and `t ∈ [0, 1]`, the distance
`‖w_k(ψ_e(s, t)) - y(t)‖ + ‖d(w_k ∘ ψ_e)(s, t) - dt ⊗ X_{H_t}(y(t))‖` is at most `C e^{-κ s}`. -/
private theorem
    exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_end
    {ι : Type*} [Finite ι] {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * exp (2 * π)) (e : Option ι)
    {β : Type*} {l : Filter β} [l.IsCountablyGenerated] {H : ℝ → V → ℝ}
    {J : ℝ → V → AlmostComplexStructure V} (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {y : ℝ → V} (hyper : Periodic y 1)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hyK : ∀ t, y t ∈ K)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u (movingEndsDomain c))
    (huy : Tendsto (fun s ↦ (u ∘ movingEndChart c a e) (s, 0)) atTop (𝓝 (y 0)))
    (hAuy : Tendsto
      (fun s ↦ ω.hamiltonianAction H (fun t ↦ (u ∘ movingEndChart c a e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    {w : β → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 3 (w k) (movingEndsDomain c)) {R₁ : ℝ}
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ movingEndChart c a e) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ movingEndChart c a e) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k ∘ movingEndChart c a e) ζ :
        ℝ × ℝ →ₗ[ℝ] V))
    (hAwy : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction H (fun t ↦ (w k ∘ movingEndChart c a e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c)) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ movingEndChart c a e) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
            C * exp (-(κ * s)) := by
  obtain ⟨hwC, hwper⟩ := contDiffOn_comp_movingEndChart_and_periodic ha hsep hout e hw R₁
  -- The end is thin beyond the height `T`.
  have hend := eventually_eventually_forall_norm_comp_sub_le_and_integral_le
    (isOpen_movingEndsDomain c) (contDiff_movingEndChart c a e)
    (fun _ hz ↦ movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hz)
    (movingEndChart_add_one c a e) hH hHper hW hJ hJper hK hKW hJt hL hnd hyper hy hyK hu huy hAuy
    hw hwK hwF hAwy hwu hdwu
  -- It decays exponentially, as the end of a Floer half-cylinder at the offsets `0`.
  simpa only [zero_add, sub_zero] using
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end hH hHper hW
      hJ hJper hK hKW hJt hy (by simpa using hyper 0)
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL (hH.of_le (by norm_num)) hy
        (hnd y hyper hy hyK))
      (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl) hwC hwper
      (fun k ζ hζ ↦ hwK k ζ ((le_max_left _ _).trans hζ.le))
      (fun k ζ hζ ↦ hwF k ζ ((le_max_left _ _).trans hζ.le))
      (by simpa only [zero_add] using hend)

/-- **Uniform neck and end bounds near a sphere with moving input ends broken at an end.** Let the
discs `|w - c i| < |a i| / 2` of the input ends, of nonzero scales, be pairwise disjoint and lie in
the disc `|w| ≤ 2 exp (2π)`, as along the associativity family, and read every end `e` of the
sphere with moving input ends in its chart `ψ_e`. Let the end data `(J_e, H_e)` and the compact set
`K` be as in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`,
with the suspension of every `X_{H_e}` globally Lipschitz and every one-periodic orbit of every
`H_e` in `K` nondegenerate. Let `e₀` be the end that breaks, `x`, `x₊` one-periodic orbits of
`H_{e₀}` in `K` and `y_e` one of `H_e` in `K` for every end `e ≠ e₀`. Let `u` be a `C¹` map on `U`
whose readings converge to `x` along `e₀` and to the `y_e` along the other ends, at `t = 0` and in
action, and `v` a `C¹` map whose loops have actions tending to `A_H(x)` as `s → -∞` and to
`A_H(x₊)` as `s → ∞`, with `v(s, 0) → x₊(0)`. Let `w_k` be maps `C³` on `U` whose readings beyond
the height `R₁` lie in `K` and solve the Floer equations of the end data, with actions tending to
`A_H(x₊)` along `e₀` and to `A_H(y_e)` along every other end `e`, and `R_k → ∞`, such that
`w_k → u` in `C¹` locally uniformly on `U` and the translates `w_k(ψ_{e₀}(s + 2R_k, t))` converge
to `v` in `C¹` locally uniformly.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ` of the end `e₀`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for
`s ≥ 2 R_k + ρ` on the end `e₀`, and `C e^{-κ s}` to that over `y_e` for `s ≥ ρ` on every end
`e ≠ e₀`. -/
theorem
    exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    {ι : Type*} [Finite ι] {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * exp (2 * π))
    {β : Type*} {l : Filter β} [l.IsCountablyGenerated] {H : Option ι → ℝ → V → ℝ}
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
    {w : β → ℝ × ℝ → V} {R : β → ℝ} (hR : Tendsto R l atTop)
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
            C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e₀) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e₀) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e₀ t) (xp t))‖ ≤
            C * exp (-(κ * (s - 2 * R k)))) ∧
      (∀ e ≠ e₀, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e) (s, t) - y e t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤ C * exp (-(κ * s))) := by
  -- The neck of the end `e₀` and that end beyond it are thin.
  obtain ⟨hneck, hendp⟩ := eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end
    (isOpen_movingEndsDomain c) (contDiff_movingEndChart c a e₀)
    (fun _ hz ↦ movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hz)
    (movingEndChart_add_one c a e₀) (hH e₀) (hHper e₀) hW (hJ e₀) (hJper e₀) hK hKW (hJt e₀)
    (hL e₀) (hnd e₀) hxper hx hxK hxpper hxp hxpK hu hv hux hAux hAvx hvxp hAvxp hR hw (hwK e₀)
    (hwF e₀) hAwxp hwu hdwu hwv hdwv
  obtain ⟨hwC, hwper⟩ := contDiffOn_comp_movingEndChart_and_periodic ha hsep hout e₀ hw R₁
  -- The neck and the end beyond it decay exponentially, as those of Floer half-cylinders; the
  -- return maps at `x` and `x₊` fix no nonzero vector.
  refine exists_pos_eventually_le_mul_exp_of_neck_of_ends
    (exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck
      (hH e₀) (hHper e₀) hW (hJ e₀) (hJper e₀) hK hKW (hJt e₀) hx (by simpa using hxper 0)
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e₀) ((hH e₀).of_le (by norm_num))
        hx (hnd e₀ x hxper hx hxK))
      hxp (by simpa using hxpper 0)
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e₀) ((hH e₀).of_le (by norm_num))
        hxp (hnd e₀ xp hxpper hxp hxpK))
      (hR.eventually_ge_atTop 0) hwC hwper
      (fun k ζ hζ ↦ hwK e₀ k ζ ((le_max_left _ _).trans hζ.le))
      (fun k ζ hζ ↦ hwF e₀ k ζ ((le_max_left _ _).trans hζ.le)) hneck hendp)
    (exists_pos_forall_mem_eventually_le_mul_exp (E := {e | e ≠ e₀}) fun e he ↦ ?_)
  -- The other ends, which do not break, decay exponentially.
  exact exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_end
    ha hsep hout e (hH e) (hHper e) hW (hJ e) (hJper e) hK hKW (hJt e) (hL e) (hnd e)
    (hyper e he) (hy e he) (hyK e he) hu (huy e he) (hAuy e he) hw (hwK e) (hwF e) (hAwy e he)
    hwu hdwu

end TauCeti.SymplecticForm
