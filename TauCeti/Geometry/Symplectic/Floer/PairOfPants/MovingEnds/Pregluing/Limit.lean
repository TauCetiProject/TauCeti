/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Convergence
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.ThinNeck
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Shift

/-!
# The a priori estimate near a sphere with moving input ends broken at an end

A sphere with moving input ends has input ends at the centers `c i`, of nonzero scales `a i`, and
an output end at `∞`; in real coordinates it is the plane minus the centers,
`U = TauCeti.Floer.movingEndsDomain c`, with the cylindrical weight
`ρ = TauCeti.Floer.movingEndsWeight c`, and its end `e` is read in the chart
`TauCeti.Floer.movingEndChart c a e`. The members of the associativity family of the pair-of-pants
product live on these spheres.

Let maps `w_k`, `C³` on `U`, whose readings in the end charts solve the Floer equations of the end
data beyond a height `R₁`, with values there in a compact set `K` on which every one-periodic orbit
of the end Hamiltonians is nondegenerate, converge to a configuration broken at one end at an orbit
`x` into a Floer cylinder `v` from `x` to `x₊`, with gluing parameters `R_k → ∞`: `w_k → u` in
`C¹` locally uniformly on `U`, the translates of the readings at the broken end by `2R_k` converge
to `v` in `C¹` locally uniformly, and no energy is lost at the ends. Suppose that `u` and `v`
converge exponentially in `C¹` to their asymptotic orbits, as Floer solutions with nondegenerate
asymptotic orbits do.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}`, for the maps `w_{R_k}` pre-glued at
the broken end, eventually lie in `Lᵖ(U, ρ ds dt)`, and their norms tend to zero (in the namespace
`TauCeti.SymplecticForm`): at the output end, for `w_R = preglueEnd ∞ x u v R`
(`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds_of_tendsto`),
and at the input end `i`, for `w_R = preglueAffineEnd (c i) (a i) 0 x u v R`
(`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds_of_tendsto`
).
This is the hypothesis (`hwj`, `hwlim`) of the surjectivity of gluing along the associativity family
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Surjectivity`, here
derived from the convergence alone. It is the counterpart for spheres with moving input ends of the
estimate for the pair of pants,
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto`, and combines three
steps.

* **The limits of `u` and `v`.** Exponential convergence in `C¹` gives the convergence of the loops
  of `u` along its ends and of `v` at its two ends, at the time `0` and in action
  (`TauCeti.SymplecticForm.`
  `tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le_of_contDiffOn`, applied
  to the readings `u ∘ φ_e`, which are `C¹` beyond the height `1`).
* **Thin necks and ends.** The necks and ends of `w_k` are then exponentially thin, with constants
  independent of `k`
  (`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`
  ).
* **Convergence of the jets.** With one constant and one rate for these bounds and for the
  convergence of `u` and `v`, the orthonormal jets tend to zero in `Lᵖ`
  (`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`
  and its input-end counterpart).

The target is a symplectic inner product space `(V, ω)`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function Topology MeasureTheory ContinuousLinearMap Real
open TauCeti.ConformalSobolev (orthonormalJet areaMeasure)
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V} {ι : Type*} {c a : ι → ℂ}

/-- If the reading of a map `u`, `C¹` on a sphere with moving input ends, in the chart of an end
`e` converges exponentially in `C¹` to an orbit `y`, then its loops converge to `y` at the time `0`
and in action. -/
private theorem tendsto_comp_movingEndChart_and_tendsto_hamiltonianAction_of_le
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * exp (2 * π)) (e : Option ι) {H : ℝ → V → ℝ}
    (hH : Continuous (uncurry H)) {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u (movingEndsDomain c))
    {y : ℝ → V} (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) {C₀ κ₀ : ℝ}
    (hκ₀ : 0 < κ₀)
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ movingEndChart c a e) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ movingEndChart c a e) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤ C₀ * exp (-(κ₀ * s))) :
    Tendsto (fun s ↦ (u ∘ movingEndChart c a e) (s, 0)) atTop (𝓝 (y 0)) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ (u ∘ movingEndChart c a e) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction H y)) :=
  -- The reading is `C¹` beyond the height `1`, where the chart lands in the domain.
  ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le_of_contDiffOn hH
    (isOpen_Ioi (a := (1 : ℝ)).prod isOpen_univ)
    (hu.comp (contDiff_movingEndChart c a e).contDiffOn fun _ hz ↦
      movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hz.1)
    ((eventually_gt_atTop 1).mono fun _ hs t _ ↦ ⟨hs, mem_univ t⟩) hy
    (tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) huy

/-- **One constant and one rate near a broken sphere with moving input ends.** Under the hypotheses
of `exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`,
with the convergence of the loops of `u` and `v` replaced by exponential convergence in `C¹` with
constant `C₀` and rate `κ₀`, the bounds on `u`, on `v` and on the necks and ends of the `w_k` hold
with one constant, one rate and one height, as the jet estimates of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Convergence` take them. -/
private theorem exists_le_mul_exp_of_tendsto_movingEnds [Finite ι] (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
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
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ movingEndChart c a e₀) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ movingEndChart c a e₀) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H e₀ t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ e ≠ e₀, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ movingEndChart c a e) (s, t) - y e t‖ +
        ‖fderiv ℝ (u ∘ movingEndChart c a e) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H e₀ t) (x t))‖ ≤
        C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H e₀ t) (xp t))‖ ≤
        C₀ * exp (-(κ₀ * s)))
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
    ∃ C, ∃ κ > 0, ∃ T₁,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ movingEndChart c a e₀) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ movingEndChart c a e₀) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * s))) ∧
      (∀ e ≠ e₀, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(u ∘ movingEndChart c a e) (s, t) - y e t‖ +
          ‖fderiv ℝ (u ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤
            C * exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
        ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s)) ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
        ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s))) ∧
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e₀) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e₀) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
            C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e₀) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e₀) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
            C * exp (-(κ * (s - 2 * R k)))) ∧
      (∀ e ≠ e₀, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e) (s, t) - y e t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) -
            (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤ C * exp (-(κ * s))) := by
  -- The exponential convergence of `u` and `v` gives the convergence of their loops at `t = 0`
  -- and of their actions.
  obtain ⟨hux₀, hAux⟩ :=
    tendsto_comp_movingEndChart_and_tendsto_hamiltonianAction_of_le ha hsep hout e₀
      (hH e₀).continuous hu hx hκ₀ hux
  have huy₀ (e : Option ι) (he : e ≠ e₀) :=
    tendsto_comp_movingEndChart_and_tendsto_hamiltonianAction_of_le ha hsep hout e
      (hH e).continuous hu (hy e he) hκ₀ (huy e he)
  obtain ⟨-, hAvx⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    (hH e₀).continuous hv hx (tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hvx
  obtain ⟨hvxp₀, hAvxp⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le (hH e₀).continuous
      hv hxp (tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hvxp
  -- The necks and ends of the `w_k` are exponentially thin.
  obtain ⟨C, κ, hκ, ρ, hρ, hwx, hwxp, hwy⟩ :=
    exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
      ha hsep hout hH hHper hW hJ hJper hK hKW hJt hL hnd e₀ hx hxper hxK hxp hxpper hxpK hy hyper
      hyK hu hv hux₀ hAux (fun e he ↦ (huy₀ e he).1) (fun e he ↦ (huy₀ e he).2) hAvx hvxp₀ hAvxp
      hR hw hwK hwF hAwxp hAwy hwu hdwu hwv hdwv
  -- One constant `C'` and one rate `min κ κ₀` for the neck, the ends and the levels.
  set C' := max (max C 0) (max C₀ 0)
  have hC : C ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have hC₀ : C₀ ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hC' : 0 ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C', min κ κ₀, lt_min hκ hκ₀, ρ, ?_, fun e he ↦ ?_, ?_, ?_, ?_, ?_, fun e he ↦ ?_⟩
  · filter_upwards [hux, eventually_ge_atTop 0] with s hs hs0 t ht
    simpa only [(hx t).deriv] using
      (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0)
  · filter_upwards [huy e he, eventually_ge_atTop 0] with s hs hs0 t ht
    simpa only [(hy e he t).deriv] using
      (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0)
  · filter_upwards [hvx, eventually_le_atBot 0] with s hs hs0 t ht
    simpa only [(hx t).deriv] using
      (hs t ht).trans (mul_exp_mul_le_mul_exp_mul hC₀ hC' (min_le_right _ _) hs0)
  · filter_upwards [hvxp, eventually_ge_atTop 0] with s hs hs0 t ht
    simpa only [(hxp t).deriv] using
      (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0)
  · filter_upwards [hwx] with k hk s hs t ht
    simpa only [(hx t).deriv] using (hk s hs t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith))
  · filter_upwards [hwxp] with k hk s hs t ht
    simpa only [(hxp t).deriv] using (hk s hs t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith))
  · filter_upwards [hwy e he] with k hk s hs t ht
    simpa only [(hy e he t).deriv] using (hk s hs t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith))

/-- **The a priori estimate near a sphere with moving input ends broken at its output end.**
Consider a sphere with moving input ends with nonzero scales `a i`, pairwise disjoint input discs
`|w - c i| < |a i| / 2` and `|c i| + |a i| / 2 ≤ 2 exp (2π)`, on the plane `U` minus the centers
with the cylindrical weight `ρ`. Let the end data `(J_e, H_e)`, the compact set `K`, the orbits `x`,
`x₊` of the output Hamiltonian `H_∞` and `y_e` of `H_e` for every input end `e`, and the maps `w_k`
and gluing parameters `R_k → ∞` be as in
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`
for the output end `e₀ = none`, whose chart is `φ'_∞`: the readings of `w_k` in the end charts solve
the Floer equations of the end data beyond a height `R₁`, with values there in `K`, their loops have
actions tending to `A_H(x₊)` along the output end and to `A_H(y_e)` along every input end `e`,
`w_k → u` in `C¹` locally uniformly on `U`, and the translates `w_k(φ'_∞(s + 2R_k, t))` converge
to `v` in `C¹` locally uniformly. Let `u`, `C¹` on `U`, converge exponentially in `C¹`, read in
`φ'_∞`, to `x` and, read in the chart of every input end `e`, to `y_e`, and let `v`, `C¹` and of
period one in `t`, converge exponentially in `C¹` to `x` as `s → -∞` and to `x₊` as `s → ∞`.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}`, for the maps
`w_{R_k} = preglueEnd ∞ x u v R_k` pre-glued at the output end, eventually lie in `Lᵖ(U, ρ ds dt)`,
and their `Lᵖ` norms tend to zero. Unlike
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`, no
bound on the necks and ends of `w_k` is assumed: it follows from the convergence and the actions at
the ends. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds_of_tendsto
    [Fintype ι]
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
    {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H none t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H none t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Option ι → ℝ → V}
    (hy : ∀ e ≠ none, ∀ t, HasDerivAt (y e) (ω.hamiltonianVectorField (H e t) (y e t)) t)
    (hyper : ∀ e ≠ none, Periodic (y e) 1) (hyK : ∀ e ≠ none, ∀ t, y e t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u (movingEndsDomain c)) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H none t) (x t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (huy : ∀ e ≠ none, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ movingEndChart c a e) (s, t) - y e t‖ +
        ‖fderiv ℝ (u ∘ movingEndChart c a e) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H none t) (x t))‖ ≤
        C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H none t) (xp t))‖ ≤
        C₀ * exp (-(κ₀ * s)))
    {w : ι' → ℝ × ℝ → V} {R : ι' → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (movingEndsDomain c)) {R₁ : ℝ}
    (hwK : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ movingEndChart c a e) ζ ∈ K)
    (hwF : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J e ζ.2 ((w k ∘ movingEndChart c a e) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ movingEndChart c a e) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H none) (fun t ↦ (w k ∘ positiveEndChart inf) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H none) xp)))
    (hAwy : ∀ e ≠ none, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (w k ∘ movingEndChart c a e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c))
    (hwv : TendstoLocallyUniformly (fun k z ↦ (w k ∘ positiveEndChart inf) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart inf) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    (∀ᶠ k in l, MemLp (orthonormalJet (movingEndsWeight c) (w k - preglueEnd inf x u v (R k))) p
        (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet (movingEndsWeight c) (w k - preglueEnd inf x u v (R k))) p
        (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0) := by
  -- The chart of the output end is `φ'_∞`.
  rw [← movingEndChart_none c a] at hux hAwxp hwv hdwv
  obtain ⟨C, κ, hκ, T₁, hux', huy', hvx', hvxp', hwx', hwxp', hwy'⟩ :=
    exists_le_mul_exp_of_tendsto_movingEnds ha hsep hout hH hHper hW hJ hJper hK hKW hJt hL hnd
      none hx hxper hxK hxp hxpper hxpK hy hyper hyK hu hv hκ₀ hux huy hvx hvxp hR hw hwK hwF hAwxp
      hAwy hwu hdwu hwv hdwv
  rw [movingEndChart_none] at hux' hwv hdwv hwx' hwxp'
  exact Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds ha
    hsep hout hpt hκ hR
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField ((hH none).of_le (by norm_num)) hx) hxper
    hu hv hvp (fun k ↦ (hw k).of_le (by norm_num)) hwu hdwu hwv hdwv hux'
    (fun j ↦ huy' (some j) (Option.some_ne_none j)) hvx' hvxp' hwx' hwxp'
    (fun j ↦ hwy' (some j) (Option.some_ne_none j))

/-- **The a priori estimate near a sphere with moving input ends broken at an input end.**
Consider a sphere with moving input ends with nonzero scales `a j`, pairwise disjoint input discs
`|w - c j| < |a j| / 2` and `|c j| + |a j| / 2 ≤ 2 exp (2π)`, on the plane `U` minus the centers
with the cylindrical weight `ρ`, and an input end `i`, read in its chart
`ψ_i = movingEndChart c a (some i)`. Let the end data `(J_e, H_e)`, the compact set `K`, the orbits
`x`, `x₊` of `H_i` and `y_e` of `H_e` for every other end `e`, and the maps `w_k` and gluing
parameters `R_k → ∞` be as in
`exists_pos_eventually_norm_comp_movingEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`
for the end `e₀ = some i`: the readings of `w_k` in the end charts solve the Floer equations of the
end data beyond a height `R₁`, with values there in `K`, their loops have actions tending to
`A_H(x₊)` along the end `i` and to `A_H(y_e)` along every other end `e`, `w_k → u` in `C¹` locally
uniformly on `U`, and the translates `w_k(ψ_i(s + 2R_k, t))` converge to `v` in `C¹` locally
uniformly. Let `u`, `C¹` on `U`, converge exponentially in `C¹`, read in `ψ_i`, to `x` and, read
in the chart of every other end `e`, to `y_e`, and let `v`, `C¹` and of period one in `t`, converge
exponentially in `C¹` to `x` as `s → -∞` and to `x₊` as `s → ∞`.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}`, for the maps
`w_{R_k} = preglueAffineEnd (c i) (a i) 0 x u v R_k` pre-glued at the input end `i`, eventually lie
in `Lᵖ(U, ρ ds dt)`, and their `Lᵖ` norms tend to zero. Unlike `TauCeti.Floer.`
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds`, no bound
on the necks and ends of `w_k` is assumed: it follows from the convergence and the actions at the
ends. -/
theorem
  eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds_of_tendsto
    [Fintype ι] (i : ι)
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
    {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H (some i) t) (x t)) t)
    (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H (some i) t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Option ι → ℝ → V}
    (hy : ∀ e ≠ (some i), ∀ t, HasDerivAt (y e) (ω.hamiltonianVectorField (H e t) (y e t)) t)
    (hyper : ∀ e ≠ (some i), Periodic (y e) 1) (hyK : ∀ e ≠ (some i), ∀ t, y e t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u (movingEndsDomain c)) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ movingEndChart c a (some i)) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H (some i) t) (x t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (huy : ∀ e ≠ (some i), ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ movingEndChart c a e) (s, t) - y e t‖ +
        ‖fderiv ℝ (u ∘ movingEndChart c a e) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H (some i) t) (x t))‖ ≤
        C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H (some i) t) (xp t))‖ ≤
        C₀ * exp (-(κ₀ * s)))
    {w : ι' → ℝ × ℝ → V} {R : ι' → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (movingEndsDomain c)) {R₁ : ℝ}
    (hwK : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ movingEndChart c a e) ζ ∈ K)
    (hwF : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J e ζ.2 ((w k ∘ movingEndChart c a e) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ movingEndChart c a e) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H (some i))
        (fun t ↦ (w k ∘ movingEndChart c a (some i)) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H (some i)) xp)))
    (hAwy : ∀ e ≠ (some i), ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (w k ∘ movingEndChart c a e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c))
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ movingEndChart c a (some i)) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ movingEndChart c a (some i)) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    (∀ᶠ k in l, MemLp
        (orthonormalJet (movingEndsWeight c) (w k - preglueAffineEnd (c i) (a i) zero x u v (R k)))
        p (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet (movingEndsWeight c) (w k - preglueAffineEnd (c i) (a i) zero x u v (R k)))
        p (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0) := by
  obtain ⟨C, κ, hκ, T₁, hux', huy', hvx', hvxp', hwx', hwxp', hwy'⟩ :=
    exists_le_mul_exp_of_tendsto_movingEnds ha hsep hout hH hHper hW hJ hJper hK hKW hJt hL hnd
      (some i) hx hxper hxK hxp hxpper hxpK hy hyper hyK hu hv hκ₀ hux huy hvx hvxp hR hw hwK hwF
      hAwxp hAwy hwu hdwu hwv hdwv
  exact Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds
    ha hsep hout i hpt hκ hR
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField ((hH (some i)).of_le (by norm_num)) hx)
    hxper hu hv hvp (fun k ↦ (hw k).of_le (by norm_num)) hwu hdwu hwv hdwv hux' huy' hvx' hvxp' hwx'
    hwxp' hwy'

end TauCeti.SymplecticForm
