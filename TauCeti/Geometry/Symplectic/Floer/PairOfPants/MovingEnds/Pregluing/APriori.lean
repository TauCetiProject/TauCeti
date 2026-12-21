/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds

/-!
# Uniform neck and end bounds near a broken sphere with moving input ends

A sphere with moving input ends has input ends at the centers `c i`, of nonzero scales `a i`, and
an output end at `∞`; in real coordinates it is the plane minus the centers,
`U = TauCeti.Floer.movingEndsDomain c`, and its end `e` (an input end `some i`, or the output end
`none`) is read in the chart `ψ_e = TauCeti.Floer.movingEndChart c a e`. The members of the
associativity family of the pair-of-pants product live on such spheres. A Floer cylinder `v`
breaking off at the end `e₀` at a nondegenerate orbit `x`, with far orbit `x₊`, is pre-glued to a
map `u` on `U` by `TauCeti.Floer.preglueEnd` at the output end and by
`TauCeti.Floer.preglueAffineEnd` at an input end. To place a sequence of maps `w_k` converging to
the broken configuration `(u, v)` near these pre-glued maps, one needs uniform exponential bounds on
the neck of `w_k` along `e₀` and on its other ends. This file proves these bounds, for maps on `U`
whose readings `w_k ∘ ψ_e` solve the Floer equation `∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` of
the end data `(J_e, H_e)` beyond a height `R₁`, with values there in a compact set `K` on which the
structures are tame, in a symplectic inner product space `(V, ω)`.

The hypotheses say that the neck and the ends are thin: for every `δ > 0` and every large `T`, for
all large `k`, the reading is `δ`-close to an orbit and has energy at most `δ`

* on the neck `[T, 2 R_k - T] × [0, 1]` of the end `e₀`, near `x`;
* on every window `[2 R_k + T, b] × [0, 1]` of that end beyond the neck, near `x₊`;
* on every window `[T, b] × [0, 1]` of every other end `e`, near its orbit `y_e`.

Then, with constants `C`, `κ > 0` and `ρ ≥ 0` independent of `k`, for all large `k` the distance
`‖w_k(ψ_e(s, t)) - y(t)‖ + ‖d(w_k ∘ ψ_e)(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder
over the orbit `y` is at most `C e^{-κ (R_k - |s - R_k|)}` on the neck `|s - R_k| ≤ R_k - ρ` of
`e₀`, `C e^{-κ (s - 2 R_k)}` for `s ≥ 2 R_k + ρ` beyond it, and `C e^{-κ s}` for `s ≥ ρ` on the
other ends (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`).
These are, with `X_{H_t}(y(t)) = y'(t)`, the neck and end hypotheses of the convergence of the
orthonormal jets near a broken sphere with moving input ends,
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`
and `TauCeti.Floer.`
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds`.

When the discs `|w - c i| < |a i| / 2` of the input ends are pairwise disjoint and lie in the disc
`|w| ≤ 2 exp (2π)`, every chart `ψ_e` maps the half-plane `s > 1` into `U`
(`TauCeti.Floer.movingEndChart_mem_of_one_lt`) and is of period one in `t`
(`TauCeti.Floer.movingEndChart_add_one`), so the readings are `C³` there. The bounds along each end
are then the bounds along a cylindrical end of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori` (in the same namespace,
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck` and
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`), with the
constants of the finitely many ends merged by
`TauCeti.exists_pos_eventually_le_mul_exp_of_forall_mem` and
`TauCeti.exists_pos_eventually_le_mul_exp_of_neck_of_ends`. They are the counterparts of the
bounds for the pair of pants,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`.

That the neck and the ends of a sequence of maps converging to a broken sphere with moving input
ends are thin is proved in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.ThinNeck`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function Real

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V} {ι : Type*} {c a : ι → ℂ}

omit [FiniteDimensional ℝ V] in
/-- The readings `w_k ∘ ψ_e` of maps on a sphere with moving input ends in the chart of an end `e`
are `C³` beyond the height `max R₁ 1` and of period one in time, the hypotheses of the
half-cylinder bounds
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`. -/
private theorem contDiffOn_comp_movingEndChart_and_periodic (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * exp (2 * π)) {ι' : Type*} {w : ι' → ℝ × ℝ → V}
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (movingEndsDomain c)) (R₁ : ℝ) (e : Option ι) :
    (∀ k, ContDiffOn ℝ 3 (w k ∘ movingEndChart c a e) {ζ : ℝ × ℝ | max R₁ 1 < ζ.1}) ∧
      ∀ k s, max R₁ 1 < s → Periodic (fun t ↦ (w k ∘ movingEndChart c a e) (s, t)) 1 :=
  ⟨fun k ↦ (hw k).comp (contDiff_movingEndChart c a e).contDiffOn fun _ hζ ↦
      movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout ((le_max_right R₁ 1).trans_lt hζ),
    fun k s _ t ↦ by simp only [comp_apply, movingEndChart_add_one]⟩

/-- **Uniform bounds on the neck and the ends near a broken sphere with moving input ends.** Let
the discs `|w - c i| < |a i| / 2` of the input ends, of nonzero scales, be pairwise disjoint and lie
in the disc `|w| ≤ 2 exp (2π)`. For every end `e` let `H_e` be a `C³` Hamiltonian of period one in
time and `J_e` a family of almost complex structures of period one, `C²` on an open set
`W ⊇ ℝ × K` and tamed by `ω` on a compact set `K`. Let `x` and `x₊` be orbits of `H_{e₀}` and, for
every end `e ≠ e₀`, `y_e` an orbit of `H_e`, all with `y(1) = y(0)` and linearized return maps
without fixed vectors. Let `w_k` be `C³` maps on the plane minus the centers whose readings
`w_k ∘ ψ_e` in the end charts take values in `K` and solve the Floer equations of `(J_e, H_e)`
beyond the height `R₁`, and let `R_k ≥ 0` be gluing parameters, such that for every `δ > 0` and
every large `T`, for all large `k`:

* on the neck `[T, 2 R_k - T] × [0, 1]` of `e₀`, the reading is `δ`-close to `x` and has energy at
  most `δ`;
* on every window `[2 R_k + T, b] × [0, 1]` of `e₀` beyond the neck, the reading is `δ`-close to
  `x₊` and has energy at most `δ`;
* on every window `[T, b] × [0, 1]` of every end `e ≠ e₀`, the reading is `δ`-close to `y_e` and
  has energy at most `δ`.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck `|s - R_k| ≤ R_k - ρ`
of `e₀`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for `s ≥ 2 R_k + ρ` on `e₀`, and `C e^{-κ s}` to
that over `y_e` for `s ≥ ρ` on every end `e ≠ e₀`. -/
theorem exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    [Finite ι] (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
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
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ‖(w k ∘ movingEndChart c a e₀) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H e₀ z.2) (w k ∘ movingEndChart c a e₀) z ≤
          δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ‖(w k ∘ movingEndChart c a e₀) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H e₀ z.2) (w k ∘ movingEndChart c a e₀) z ≤
          δ)
    (hend : ∀ e ≠ e₀, ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc T b ×ˢ Icc 0 1, ‖(w k ∘ movingEndChart c a e) z - y e z.2‖ ≤ δ) ∧
      ∫ z in Icc T b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ movingEndChart c a e) z ≤
          δ) :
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
  have hreg := contDiffOn_comp_movingEndChart_and_periodic ha hsep hout hw R₁
  have hle {ζ : ℝ × ℝ} (hζ : max R₁ 1 < ζ.1) : R₁ ≤ ζ.1 := (le_max_left _ _).trans hζ.le
  obtain ⟨hwr, hwper⟩ := hreg e₀
  -- The neck of `e₀` and that end beyond it, and the other ends, read as Floer half-cylinders
  -- beyond the height `max R₁ 1`; the constants of the finitely many ends are merged.
  exact exists_pos_eventually_le_mul_exp_of_neck_of_ends
    (exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck (hH e₀)
      (hHper e₀) hW (hJ e₀) (hJper e₀) hK hKW (hJt e₀) hx hx1 hnd hxp hxp1 hndp hR hwr hwper
      (fun k ζ hζ ↦ hwK e₀ k ζ (hle hζ)) (fun k ζ hζ ↦ hwF e₀ k ζ (hle hζ)) hneck hendp)
    (exists_pos_eventually_le_mul_exp_of_forall_mem (E := {e | e ≠ e₀}) fun e he ↦ by
      obtain ⟨hwr, hwper⟩ := hreg e
      simpa only [zero_add, sub_zero] using
        exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end (hH e)
          (hHper e) hW (hJ e) (hJper e) hK hKW (hJt e) (hy e he) (hy1 e he) (hndy e he)
          (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl) hwr hwper
          (fun k ζ hζ ↦ hwK e k ζ (hle hζ)) (fun k ζ hζ ↦ hwF e k ζ (hle hζ))
          (by simpa only [zero_add] using hend e he))

end TauCeti.SymplecticForm
