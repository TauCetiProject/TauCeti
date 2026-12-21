/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori

/-!
# Thin necks near a sphere with moving input ends broken at an end

A sphere with moving input ends has input ends at the centers `c i`, of nonzero scales `a i`, and
an output end at `∞`. In real coordinates it is the plane minus the centers,
`U = TauCeti.Floer.movingEndsDomain c`, and its end `e : Option ι` is read in the chart
`TauCeti.Floer.movingEndChart c a e`: the positive end chart `φ'_∞` for the output end `none`, and
`ψ_i = A_i ∘ φ'_0`, `A_i(w) = c i + a i w`, for the input end `some i`. The members of the
associativity family of the pair-of-pants product live on these spheres, and their one-dimensional
moduli spaces break off Floer cylinders at the ends.

Let maps `w_k`, `C³` on `U`, converge to a configuration broken at one end `e₀` at an orbit `x`
into a Floer cylinder `v` from `x` to `x₊`, with gluing parameters `R_k → ∞`: `w_k → u` in `C¹`,
locally uniformly on `U`, and the translates `w_k(φ_{e₀}(s + 2R_k, t))` converge to `v` in `C¹`,
locally uniformly. Suppose that the readings of `w_k` in the end charts solve the Floer equations of
the end data beyond a height `R₁`, with values in a compact set `K` on which every one-periodic
orbit of the end Hamiltonians is nondegenerate, and that no energy is lost at the ends: the actions
of the loops converge to those of the asymptotic orbits.

This file proves that one choice of constants `C`, `κ > 0` and `ρ ≥ 0` then gives, for all large
`k`, the bounds `C e^{-κ (R_k - |s - R_k|)}` on the neck of the end `e₀`, `C e^{-κ (s - 2 R_k)}`
beyond it, and `C e^{-κ s}` on every other end (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`).
These are the exponential neck and end bounds assumed by the orthonormal jet estimates of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Convergence`
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`
at the output end, where `movingEndChart c a none = φ'_∞`, and
`TauCeti.Floer.`
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds`
at an input end), which in turn feed the surjectivity of gluing along the associativity family; the
two are combined in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Limit`. They
are the counterparts for spheres with moving input ends of the bounds for the pair of pants,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`,
and for the input-exchange family,
`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto`.

The proof has two steps.

* **Thin necks and ends give the bounds**
  (`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`).
  Beyond the height `1` every end chart lands in `U`, for disjoint input discs
  `|w - c i| < |a i| / 2` inside the disc `|w| ≤ 2 exp (2π)`
  (`TauCeti.Floer.movingEndChart_mem_of_one_lt`), so the readings of `w_k` are Floer
  half-cylinders beyond `max R₁ 1`, of period one in `t`
  (`TauCeti.Floer.movingEndChart_add_one`). The half-cylinder bounds of
  `TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori` apply at each end, and the
  constants of the finitely many ends are merged by
  `TauCeti.exists_pos_forall_eventually_le_mul_exp_of_finite` and
  `TauCeti.exists_pos_eventually_le_mul_exp_of_neck_of_ends`.
* **Convergence makes the necks and ends thin.** The end `e₀` has a thin neck and a thin end beyond
  it (`eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end`), and every other end
  is thin (`eventually_eventually_forall_norm_comp_sub_le_and_integral_le`), both read in the end
  charts on the domain `U` with the threshold `1`.

The target is a symplectic inner product space `(V, ω)`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
-/

public section

open Filter Set Function Topology Real
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V} {ι : Type*} [Finite ι] {c a : ι → ℂ}

/-- **Uniform bounds on the neck and the ends near a broken sphere with moving input ends.**
Consider a sphere with moving input ends with nonzero scales `a i`, pairwise disjoint input discs
`|w - c i| < |a i| / 2` and `|c i| + |a i| / 2 ≤ 2 exp (2π)`, on the plane `U` minus the centers.
For every end `e` let `H_e` be a `C³` Hamiltonian of period one in time and `J_e` a family of
almost complex structures of period one, `C²` on an open set `W ⊇ ℝ × K` and tamed by `ω` on a
compact set `K`. Let `e₀` be an end, `x` and `x₊` orbits of `H_{e₀}`, and for every end `e ≠ e₀`
let `y_e` be an orbit of `H_e`, all with `y(1) = y(0)` and linearized return maps without fixed
vectors. Let `w_k` be `C³` maps on `U` whose readings `w_k ∘ φ_e` in the end charts
`φ_e = movingEndChart c a e` take values in `K` and solve the Floer equations of `(J_e, H_e)` beyond
the height `R₁`, and let `R_k ≥ 0` be gluing parameters, such that for every `δ > 0` and every
large `T`, for all large `k`, the reading in `φ_{e₀}` is `δ`-close to `x` with energy at most `δ`
on the neck `[T, 2 R_k - T] × [0, 1]` and `δ`-close to `x₊` with energy at most `δ` on every window
`[2 R_k + T, b] × [0, 1]` beyond it, and the reading in `φ_e`, `e ≠ e₀`, is `δ`-close to `y_e` with
energy at most `δ` on every window `[T, b] × [0, 1]`.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck `|s - R_k| ≤ R_k - ρ`
of the end `e₀`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for `s ≥ 2 R_k + ρ` on that end, and
`C e^{-κ s}` to that over `y_e` for `s ≥ ρ` on every end `e ≠ e₀`. -/
theorem exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * exp (2 * π)) {ι' : Type*} {l : Filter ι'}
    {H : Option ι → ℝ → V → ℝ} {J : Option ι → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ e, ContDiff ℝ 3 (uncurry (H e))) (hHper : ∀ e, Periodic (H e) 1) (hW : IsOpen W)
    (hJ : ∀ e, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ e, Periodic (J e) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ e t, ∀ y ∈ K, ω.Tames (J e t y)) (e₀ : Option ι) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H e₀ t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H e₀ t)) (x t)) 1 v = v →
        v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H e₀ t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H e₀ t)) (xp t)) 1 v = v →
        v = 0)
    {y : Option ι → ℝ → V}
    (hy : ∀ e ≠ e₀, ∀ t, HasDerivAt (y e) (ω.hamiltonianVectorField (H e t) (y e t)) t)
    (hy1 : ∀ e ≠ e₀, y e 1 = y e 0)
    (hndy : ∀ e ≠ e₀, ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H e t)) (y e t)) 1 v = v →
        v = 0)
    {w : ι' → ℝ × ℝ → V} {R : ι' → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (movingEndsDomain c)) {R₁ : ℝ}
    (hwK : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ movingEndChart c a e) ζ ∈ K)
    (hwF : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J e ζ.2 ((w k ∘ movingEndChart c a e) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ movingEndChart c a e) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖(w k ∘ movingEndChart c a e₀) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H e₀ z.2) (w k ∘ movingEndChart c a e₀) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1, ‖(w k ∘ movingEndChart c a e₀) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H e₀ z.2) (w k ∘ movingEndChart c a e₀) z ≤ δ)
    (hend : ∀ e ≠ e₀, ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc T b ×ˢ Icc 0 1, ‖(w k ∘ movingEndChart c a e) z - y e z.2‖ ≤ δ) ∧
      ∫ z in Icc T b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ movingEndChart c a e) z ≤ δ) :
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
  -- Beyond the height `max R₁ 1` the readings in the end charts are `C³`, since every end chart
  -- lands in `U` beyond the height `1`, and of period one in `t`.
  have hread (e : Option ι) :
      (∀ k, ContDiffOn ℝ 3 (w k ∘ movingEndChart c a e) {ζ : ℝ × ℝ | max R₁ 1 < ζ.1}) ∧
        ∀ k s, max R₁ 1 < s → Periodic (fun t ↦ (w k ∘ movingEndChart c a e) (s, t)) 1 :=
    ⟨fun k ↦ (hw k).comp (contDiff_movingEndChart c a e).contDiffOn fun _ hζ ↦
      movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout ((le_max_right R₁ 1).trans_lt hζ),
      fun k s _ t ↦ by simp only [comp_apply, movingEndChart_add_one]⟩
  have hR₁ {ζ : ℝ × ℝ} (hζ : max R₁ 1 < ζ.1) : R₁ ≤ ζ.1 :=
    (le_max_left _ _).trans hζ.le
  -- The neck of the end `e₀` and that end beyond it.
  have hA := exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck
    (hH e₀) (hHper e₀) hW (hJ e₀) (hJper e₀) hK hKW (hJt e₀) hx hx1 hnd hxp hxp1 hndp hR
    (hread e₀).1 (hread e₀).2 (fun k ζ hζ ↦ hwK e₀ k ζ (hR₁ hζ))
    (fun k ζ hζ ↦ hwF e₀ k ζ (hR₁ hζ)) hneck hendp
  -- The finitely many ends `e ≠ e₀`, which do not break, with one choice of constants.
  have hB : ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ e ∈ {e | e ≠ e₀}, ∀ᶠ k in l, ∀ s, ρ ≤ s →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e) (s, t) - y e t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤ C * exp (-(κ * s)) :=
    exists_pos_forall_eventually_le_mul_exp_of_finite (toFinite _) fun e he ↦ by
      simpa only [zero_add, sub_zero] using
        exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end
          (hH e) (hHper e) hW (hJ e) (hJper e) hK hKW (hJt e) (hy e he) (hy1 e he) (hndy e he)
          (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl) (hread e).1 (hread e).2
          (fun k ζ hζ ↦ hwK e k ζ (hR₁ hζ))
          (fun k ζ hζ ↦ hwF e k ζ (hR₁ hζ))
          (by simpa only [zero_add] using hend e he)
  exact exists_pos_eventually_le_mul_exp_of_neck_of_ends hA hB

/-- **Uniform neck and end bounds for spheres with moving input ends converging to a broken
configuration.** Consider a sphere with moving input ends with nonzero scales `a i`, pairwise
disjoint input discs `|w - c i| < |a i| / 2` and `|c i| + |a i| / 2 ≤ 2 exp (2π)`, on the plane `U`
minus the centers. Let the end data `(J_e, H_e)` and the compact set `K` be as in
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`, with
the suspension of every `X_{H_e}` globally Lipschitz and every one-periodic orbit of every `H_e` in
`K` nondegenerate. Let `e₀` be an end, `x` and `x₊` one-periodic orbits of `H_{e₀}` in `K`, and
`y_e` one of `H_e` in `K` for every end `e ≠ e₀`. Let `u` be a `C¹` map on `U` whose readings in
the end charts `φ_e = movingEndChart c a e` converge to `x` (for `e = e₀`) and to the `y_e` at
`t = 0` and in action, and `v` a `C¹` map whose loops have actions tending to `A_H(x)` as
`s → -∞` and to `A_H(x₊)` as `s → ∞`, with `v(s, 0) → x₊(0)`. Let `w_k` be maps `C³` on `U` whose
readings beyond the height `R₁` lie in `K` and solve the Floer equations of the end data, with
actions tending to `A_H(x₊)` along `e₀` and to `A_H(y_e)` along every other end `e`, and
`R_k → ∞`, such that `w_k → u` in `C¹` locally uniformly on `U` and the translates
`w_k(φ_{e₀}(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck `|s - R_k| ≤ R_k - ρ`
of the end `e₀`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for `s ≥ 2 R_k + ρ` on that end, and
`C e^{-κ s}` to that over `y_e` for `s ≥ ρ` on every end `e ≠ e₀`. These are the exponential neck
and end hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`
(for `e₀ = none`) and of
`TauCeti.Floer.`
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds`
(for `e₀ = some i`). -/
theorem
    exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * exp (2 * π)) {ι' : Type*} {l : Filter ι'}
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
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (movingEndsDomain c)) {R₁ : ℝ}
    (hwK : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ movingEndChart c a e) ζ ∈ K)
    (hwF : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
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
  -- Beyond the height `1` every end chart lands in `U`.
  have hU := isOpen_movingEndsDomain c
  have hφU (e : Option ι) (z : ℝ × ℝ) (hz : 1 < z.1) :
      movingEndChart c a e z ∈ movingEndsDomain c :=
    movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hz
  -- The neck of the end `e₀` and that end beyond it are thin.
  obtain ⟨hneck, hend⟩ := eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end hU
    (contDiff_movingEndChart c a e₀) (hφU e₀) (movingEndChart_add_one c a e₀) (hH e₀) (hHper e₀)
    hW (hJ e₀) (hJper e₀) hK hKW (hJt e₀) (hL e₀) (hnd e₀) hxper hx hxK hxpper hxp hxpK hu hv hux
    hAux hAvx hvxp hAvxp hR hw (hwK e₀) (hwF e₀) hAwxp hwu hdwu hwv hdwv
  -- The ends `e ≠ e₀`, which do not break, are thin; the return maps at the asymptotic orbits fix
  -- no nonzero vector.
  exact exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin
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
        (contDiff_movingEndChart c a e) (hφU e) (movingEndChart_add_one c a e) (hH e) (hHper e) hW
        (hJ e) (hJper e) hK hKW (hJt e) (hL e) (hnd e) (hyper e he) (hy e he) (hyK e he) hu
        (huy e he) (hAuy e he) hw (hwK e) (hwF e) (hAwy e he) hwu hdwu

end TauCeti.SymplecticForm
