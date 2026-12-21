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
# Uniform neck and end bounds near a broken sphere with moving input ends

The associativity of the pair-of-pants product counts the members of a family of spheres with
moving input ends: the plane `U` minus the centers `c i` of the input ends, of scales `a i`, with an
output end at `∞` (`TauCeti.Floer.movingEndsDomain c`), in the real coordinates `ℝ × ℝ ≃ ℂ`. The
end `e` is read in its chart `ψ_e = TauCeti.Floer.movingEndChart c a e`: the positive end chart
`φ'_∞` for the output end `e = none`, and `ψ_i = A_i ∘ φ'_0`, `A_i(w) = c i + a i w`, for the input
end `e = some i`. The one-dimensional moduli spaces of the family break off Floer cylinders at these
ends. To place a sequence of maps `w_k` converging to a configuration broken at the end `e₀` near
the maps pre-glued there, and so to apply the surjectivity of gluing along the associativity family
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_associativity`
and its counterpart at the input ends, through the convergence of the orthonormal jets
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`),
one needs uniform exponential bounds on the neck of `w_k` along `e₀` and on the other ends. This
file proves these bounds, for maps whose readings `w_k ∘ ψ_e` solve the Floer equation
`∂_s w + J_t(w) (∂_t w - X_{H_t}(w)) = 0` of the end data `(J_e, H_e)` beyond a height `R₁`, with
values there in a compact set `K` on which the structures are tame, in a symplectic inner product
space `(V, ω)`. The input discs `|w - c i| < |a i| / 2` are assumed pairwise disjoint and contained
in the disc `|w| ≤ 2 exp (2π)`, as for the members of the associativity family
(`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`); then
every end chart maps the half-plane `s > 1` into `U`
(`TauCeti.Floer.movingEndChart_mem_of_one_lt`), and the readings are Floer half-cylinders of period
one in `t` (`TauCeti.Floer.movingEndChart_add_one`) beyond the height `max R₁ 1`.

* **From thin necks and ends.** If for every `δ > 0` and every large `T`, for all large `k`, the
  reading along `e₀` is `δ`-close to an orbit `x` and of energy at most `δ` on the neck
  `[T, 2 R_k - T] × [0, 1]`, `δ`-close to an orbit `x₊` and of energy at most `δ` on every window
  `[2 R_k + T, b] × [0, 1]` beyond it, and the reading along every end `e` of a set `E` is
  `δ`-close to an orbit `y_e` and of energy at most `δ` on every window `[T, b] × [0, 1]`, then
  one choice of `C`, `κ > 0` and `ρ ≥ 0` bounds, for all large `k`, the distance to the stationary
  cylinders by `C e^{-κ (R_k - |s - R_k|)}` on the neck `|s - R_k| ≤ R_k - ρ`,
  `C e^{-κ (s - 2 R_k)}` for `s ≥ 2 R_k + ρ` along `e₀`, and `C e^{-κ s}` for `s ≥ ρ` along the
  ends of `E` (in the namespace `TauCeti.SymplecticForm`,
  `exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`).
  These are the bounds on half-cylinders of
  `TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori`, read in the end charts.
* **From convergence to the broken configuration.** If `w_k → u` in `C¹`, locally uniformly on
  `U`, the translates `w_k(ψ_{e₀}(s + 2R_k, t))` converge to a Floer cylinder `v` from `x` to `x₊`
  in `C¹`, locally uniformly, and no energy is lost at the ends, all one-periodic orbits of the end
  Hamiltonians in `K` being nondegenerate, then the necks and ends are thin, so the bounds hold
  with `E` the set of the other ends
  (`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`,
  in the same namespace). Thinness is proved end by end in the end charts, by
  `eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end` and
  `eventually_eventually_forall_norm_comp_sub_le_and_integral_le` (in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.ThinNeck`).

These are the counterparts on spheres with moving input ends of the bounds for the pair of pants,
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`
and
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
-/

public section

open Filter Set Function Topology Real
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V} {ι : Type*} [Finite ι] {c a : ι → ℂ}

omit [FiniteDimensional ℝ V] [Finite ι] in
/-- The readings `w_k ∘ ψ_e` of maps on a sphere with moving input ends in the chart of the end
`e`, for pairwise disjoint input discs in the disc `|w| ≤ 2 exp (2π)`, are `C³` beyond the height
`max R₁ 1` and of period one in time, the hypotheses of the half-cylinder bounds
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`. -/
private theorem contDiffOn_comp_movingEndChart_and_periodic (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * exp (2 * π)) (e : Option ι) {ι' : Type*}
    {w : ι' → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 3 (w k) (movingEndsDomain c)) (R₁ : ℝ) :
    (∀ k, ContDiffOn ℝ 3 (w k ∘ movingEndChart c a e) {ζ : ℝ × ℝ | max R₁ 1 < ζ.1}) ∧
      ∀ k s, max R₁ 1 < s → Periodic (fun t ↦ (w k ∘ movingEndChart c a e) (s, t)) 1 :=
  ⟨fun k ↦ (hw k).comp (contDiff_movingEndChart c a e).contDiffOn
    fun _ hζ ↦ movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout
      ((le_max_right R₁ 1).trans_lt hζ),
    fun k s _ t ↦ by simp only [comp_apply, movingEndChart_add_one]⟩

/-- **Uniform bounds on the neck and the ends near a broken sphere with moving input ends.** Let the
input ends of a sphere with moving input ends have nonzero scales `a i`, pairwise disjoint discs
`|w - c i| < |a i| / 2` and `|c i| + |a i| / 2 ≤ 2 exp (2π)`. Let `e₀` be an end and `E` a set of
ends, and for `e = e₀` and every `e ∈ E` let `H_e` be a `C³` Hamiltonian of period one in time and
`J_e` a family of almost complex structures of period one, `C²` on an open set `W ⊇ ℝ × K` and
tamed by `ω` on a compact set `K`. Let `x`, `x₊` be orbits of `H_{e₀}` and, for every `e ∈ E`,
`y_e` an orbit of `H_e`, all with `y(1) = y(0)` and linearized return maps without fixed vectors.
Let `w_k` be `C³` maps on the plane `U` minus the centers whose readings `w_k ∘ ψ_e` in the charts
of `e₀` and of the ends of `E` take values in `K` and solve the Floer equations of `(J_e, H_e)`
beyond the height `R₁`, and let `R_k ≥ 0` be gluing parameters such that for every `δ > 0` and
every large `T`, for all large `k`:

* on the neck `[T, 2 R_k - T] × [0, 1]` of `e₀`, the reading is `δ`-close to `x` and has energy at
  most `δ`;
* on every window `[2 R_k + T, b] × [0, 1]` of `e₀` beyond the neck, the reading is `δ`-close to
  `x₊` and has energy at most `δ`;
* on every window `[T, b] × [0, 1]` of every end `e ∈ E`, the reading is `δ`-close to `y_e` and has
  energy at most `δ`.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` on the distance
`‖w_k(ψ_{e₀}(s, t)) - x(t)‖ + ‖d(w_k ∘ ψ_{e₀})(s, t) - dt ⊗ X_{H_t}(x(t))‖` to the stationary
cylinder over `x` on the neck `|s - R_k| ≤ R_k - ρ`, `C e^{-κ (s - 2 R_k)}` on that to the
stationary cylinder over `x₊` for `s ≥ 2 R_k + ρ`, and `C e^{-κ s}` on that to the stationary
cylinder over `y_e` along every end `e ∈ E` for `s ≥ ρ`. Nothing is assumed on the ends outside
`insert e₀ E`. -/
theorem exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * exp (2 * π)) {ι' : Type*} {l : Filter ι'}
    {H : Option ι → ℝ → V → ℝ} {J : Option ι → ℝ → V → AlmostComplexStructure V} {e₀ : Option ι}
    {E : Set (Option ι)} (hH : ∀ e ∈ insert e₀ E, ContDiff ℝ 3 (uncurry (H e)))
    (hHper : ∀ e ∈ insert e₀ E, Periodic (H e) 1) (hW : IsOpen W)
    (hJ : ∀ e ∈ insert e₀ E, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ e ∈ insert e₀ E, Periodic (J e) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ e ∈ insert e₀ E, ∀ t, ∀ y ∈ K, ω.Tames (J e t y)) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H e₀ t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H e₀ t)) (x t)) 1 v = v →
        v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H e₀ t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H e₀ t)) (xp t)) 1 v = v →
        v = 0)
    {y : Option ι → ℝ → V}
    (hy : ∀ e ∈ E, ∀ t, HasDerivAt (y e) (ω.hamiltonianVectorField (H e t) (y e t)) t)
    (hy1 : ∀ e ∈ E, y e 1 = y e 0)
    (hndy : ∀ e ∈ E, ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H e t)) (y e t)) 1 v = v →
        v = 0)
    {w : ι' → ℝ × ℝ → V} {R : ι' → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (movingEndsDomain c)) {R₁ : ℝ}
    (hwK : ∀ e ∈ insert e₀ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ movingEndChart c a e) ζ ∈ K)
    (hwF : ∀ e ∈ insert e₀ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J e ζ.2 ((w k ∘ movingEndChart c a e) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ movingEndChart c a e) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖(w k ∘ movingEndChart c a e₀) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H e₀ z.2) (w k ∘ movingEndChart c a e₀) z ≤
          δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ‖(w k ∘ movingEndChart c a e₀) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H e₀ z.2) (w k ∘ movingEndChart c a e₀) z ≤
          δ)
    (hend : ∀ e ∈ E, ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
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
      (∀ e ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e) (s, t) - y e t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤ C * exp (-(κ * s))) := by
  have he₀ := mem_insert e₀ E
  have hE {e : Option ι} (he : e ∈ E) : e ∈ insert e₀ E := mem_insert_of_mem e₀ he
  -- Along `e₀`, the bounds on the neck and beyond it of the half-cylinder `w_k ∘ ψ_{e₀}`.
  obtain ⟨hC₀, hper₀⟩ := contDiffOn_comp_movingEndChart_and_periodic ha hsep hout e₀ hw R₁
  have hA := exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck
    (hH e₀ he₀) (hHper e₀ he₀) hW (hJ e₀ he₀) (hJper e₀ he₀) hK hKW (hJt e₀ he₀) hx hx1 hnd hxp
    hxp1 hndp hR hC₀ hper₀ (fun k ζ hζ ↦ hwK e₀ he₀ k ζ ((le_max_left _ _).trans hζ.le))
    (fun k ζ hζ ↦ hwF e₀ he₀ k ζ ((le_max_left _ _).trans hζ.le)) hneck hendp
  -- Along the ends of `E`, the bounds of the half-cylinders `w_k ∘ ψ_e` with offset `0`, with one
  -- choice of constants for the finitely many ends.
  refine exists_pos_eventually_le_mul_exp_of_neck_of_ends hA
    (exists_pos_eventually_le_mul_exp_of_ends fun e he ↦ ?_)
  obtain ⟨hC, hper⟩ := contDiffOn_comp_movingEndChart_and_periodic ha hsep hout e hw R₁
  simpa only [zero_add, sub_zero] using
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end
      (hH e (hE he)) (hHper e (hE he)) hW (hJ e (hE he)) (hJper e (hE he)) hK hKW (hJt e (hE he))
      (hy e he) (hy1 e he) (hndy e he) (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl) hC hper
      (fun k ζ hζ ↦ hwK e (hE he) k ζ ((le_max_left _ _).trans hζ.le))
      (fun k ζ hζ ↦ hwF e (hE he) k ζ ((le_max_left _ _).trans hζ.le))
      (by simpa only [zero_add] using hend e he)

/-- **Uniform neck and end bounds for maps converging to a broken sphere with moving input ends.**
Let the input ends of a sphere with moving input ends have nonzero scales `a i`, pairwise disjoint
discs `|w - c i| < |a i| / 2` and `|c i| + |a i| / 2 ≤ 2 exp (2π)`. Let the end data `(J_e, H_e)`
and the compact set `K` be as in
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin`, for
every end `e`, with the suspension of every `X_{H_e}` globally Lipschitz and every one-periodic
orbit of every `H_e` in `K` nondegenerate. Let `e₀` be an end, `x`, `x₊` one-periodic orbits of
`H_{e₀}` in `K` and `y_e` one of `H_e` in `K` for every end `e ≠ e₀`. Let `u` be a `C¹` map on the
plane `U` minus the centers whose readings `u ∘ ψ_e` in the end charts converge to `x` along `e₀`
and to the `y_e` along the other ends, at `t = 0` and in action, and `v` a `C¹` map whose loops have
actions tending to `A_H(x)` as `s → -∞` and to `A_H(x₊)` as `s → ∞`, with `v(s, 0) → x₊(0)`. Let
`w_k` be `C³` maps on `U` whose readings `w_k ∘ ψ_e` beyond the height `R₁` lie in `K` and solve
the Floer equations of the end data, with actions tending to `A_H(x₊)` along `e₀` and to `A_H(y_e)`
along every other end `e`, and `R_k → ∞`, such that `w_k → u` in `C¹` locally uniformly on `U` and
the translates `w_k(ψ_{e₀}(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly.

Then one choice of `C`, `κ > 0` and `ρ ≥ 0` gives, for all large `k` and `t ∈ [0, 1]`, the bounds
`C e^{-κ (R_k - |s - R_k|)}` to the stationary cylinder over `x` on the neck
`|s - R_k| ≤ R_k - ρ` of the end `e₀`, `C e^{-κ (s - 2 R_k)}` to that over `x₊` for
`s ≥ 2 R_k + ρ` along `e₀`, and `C e^{-κ s}` to that over `y_e` for `s ≥ ρ` along every end
`e ≠ e₀`. -/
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
  -- Every end chart maps the half-plane `s > 1` into the plane minus the centers.
  have hψU (e : Option ι) (z : ℝ × ℝ) (hz : 1 < z.1) :
      movingEndChart c a e z ∈ movingEndsDomain c :=
    movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hz
  -- The neck of the end `e₀` and the end `e₀` beyond it are thin.
  obtain ⟨hneck, hend⟩ := eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end
    (isOpen_movingEndsDomain c) (contDiff_movingEndChart c a e₀) (hψU e₀)
    (movingEndChart_add_one c a e₀) (hH e₀) (hHper e₀) hW (hJ e₀) (hJper e₀) hK hKW (hJt e₀)
    (hL e₀) (hnd e₀) hxper hx hxK hxpper hxp hxpK hu hv hux hAux hAvx hvxp hAvxp hR hw (hwK e₀)
    (hwF e₀) hAwxp hwu hdwu hwv hdwv
  -- The ends `e ≠ e₀`, which do not break, are thin; the return maps at the asymptotic orbits fix
  -- no nonzero vector.
  exact
    exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    ha hsep hout (E := {e | e ≠ e₀}) (fun e _ ↦ hH e) (fun e _ ↦ hHper e) hW (fun e _ ↦ hJ e)
    (fun e _ ↦ hJper e) hK hKW (fun e _ ↦ hJt e) hx (by simpa using hxper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e₀) ((hH e₀).of_le (by norm_num)) hx
      (hnd e₀ x hxper hx hxK))
    hxp (by simpa using hxpper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e₀) ((hH e₀).of_le (by norm_num)) hxp
      (hnd e₀ xp hxpper hxp hxpK))
    hy (fun e he ↦ by simpa using hyper e he 0)
    (fun e he _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL e) ((hH e).of_le (by norm_num))
      (hy e he) (hnd e (y e) (hyper e he) (hy e he) (hyK e he)))
    (hR.eventually_ge_atTop 0) hw (fun e _ ↦ hwK e) (fun e _ ↦ hwF e) hneck hend fun e he ↦
      eventually_eventually_forall_norm_comp_sub_le_and_integral_le (isOpen_movingEndsDomain c)
        (contDiff_movingEndChart c a e) (hψU e) (movingEndChart_add_one c a e) (hH e) (hHper e) hW
        (hJ e) (hJper e) hK hKW (hJt e) (hL e) (hnd e) (hyper e he) (hy e he) (hyK e he) hu
        (huy e he) (hAuy e he) hw (hwK e) (hwF e) (hAwy e he) hwu hdwu

end TauCeti.SymplecticForm
