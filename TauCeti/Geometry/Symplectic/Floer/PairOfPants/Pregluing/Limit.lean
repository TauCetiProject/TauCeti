/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Convergence
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Surjectivity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.ThinNeck
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator

/-!
# Pairs of pants converging to a broken pair of pants are glued solutions

Let `w_k` be Floer pairs of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
ends, read in the positive end charts `φ'_r` (`TauCeti.Floer.positiveEndChart`), solve the Floer
equation of the end data beyond a height `R₁`, with values there in a compact set `K` on which every
one-periodic orbit of the end Hamiltonians is nondegenerate. Suppose that the `w_k` converge to a
pair of pants `u` broken at its end `q` at an orbit `x` into a Floer cylinder `v` from `x` to `x₊`,
with gluing parameters `R_k → ∞`: `w_k → u` in `C¹` locally uniformly on `S`, the translates
`w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly, and no energy is lost at the
ends of the `w_k`, whose loops have actions tending to `A_H(x₊)` along `q` and to `A_H(y_r)` along
every other end `r`. Suppose finally that `u` and `v` converge exponentially in `C¹` to their
asymptotic orbits, as Floer solutions with nondegenerate asymptotic orbits do. This is how a
sequence of Floer pairs of pants converges to a pair of pants with a Floer cylinder broken off one
of its ends, the boundary points of the one-dimensional moduli spaces of pairs of pants.

**The a priori estimate.** For `1 ≤ p < ∞` the orthonormal jets of the differences
`w_k - w_{R_k}`, for the pre-glued pairs of pants `w_{R_k} = TauCeti.Floer.preglueEnd q x u v R_k`,
eventually lie in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, and their `Lᵖ` norms tend to
zero (in the namespace `TauCeti.SymplecticForm`,
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto`). This is the
counterpart for pairs of pants of the estimate for Floer cylinders (`TauCeti.SymplecticForm.`
`eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction`). It combines
three steps.

* **The limits of `u` and `v`.** Exponential convergence in `C¹` gives the convergence of the loops
  of `u` along its ends and of `v` at its two ends, at the time `0` and in action
  (`TauCeti.SymplecticForm.`
  `tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le_of_contDiffOn`, applied
  to the readings `u ∘ φ'_r`, which are only `C¹` beyond the height `0`).
* **Thin necks and ends.** These limits and the convergence of the `w_k` make the neck and the ends
  of `w_k` thin, so that `w_k` is exponentially close to the stationary cylinders over `x` on the
  neck, over `x₊` beyond it and over the `y_r` on the other ends, with constants independent of `k`
  (in the namespace `TauCeti.SymplecticForm`,
  `exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`
  ).
* **Convergence of the jets.** With one constant and one rate for these bounds and for the
  convergence of `u` and `v`, the orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ`
  (`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`).

**Surjectivity of gluing.** For Floer data `(J, K_s, K_t)` on `S` which far out on every end are the
structures `J_r(t)` and the pair-of-pants perturbation of Hamiltonians `H`, the ends of the Floer
pairs of pants `w_k` solve the Floer equation of the end data `(J_r, H'_r)`
(`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_zero_of_le`). So the a priori
estimate applies, and with right inverses of the linearized operators along `w_R` bounded uniformly
in `R`, the surjectivity of gluing for pairs of pants (`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd`) says that
the `w_k` are eventually the solutions that the gluing construction attaches to small kernel
elements (`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`).

**Regular pieces.** The uniformly bounded right inverses hold when `u` and `v` are regular: if the
linearized operators `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have
bounded right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R`
(in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`). So Floer pairs of
pants converging to a pair of pants with a Floer cylinder broken off one end, both regular, are
eventually glued solutions, with no hypothesis on the operators along the pre-glued pairs of pants
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_regular`).
Its counterpart for existence is that the gluing construction produces solutions near the
pre-glued pairs of pants of regular pieces
(`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`).

The target is a symplectic vector space.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto`: the
  orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ(S, ρ ds dt)`.
* `exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`:
  Floer pairs of pants converging to a broken pair of pants are eventually glued solutions.
* `exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_regular`:
  the same when `u` and `v` are regular, without a hypothesis on the operators along `w_R`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev ContinuousLinearMap
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Real

section EndLimit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}

/-- If the reading of a map `u`, `C¹` on `S`, along an end `r` converges exponentially in `C¹` to
an orbit `y`, then its loops converge to `y` at the time `0` and in action. -/
private theorem tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction_of_le
    {H : ℝ → V → ℝ} (hH : Continuous (uncurry H)) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (r : Puncture) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart r) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤ C₀ * exp (-(κ₀ * s))) :
    Tendsto (fun s ↦ (u ∘ positiveEndChart r) (s, 0)) atTop (𝓝 (y 0)) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction H y)) :=
  -- The reading is `C¹` beyond the height `0`, which eventually contains the loops.
  ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le_of_contDiffOn hH
    (isOpen_Ioi.prod isOpen_univ)
    (hu.comp (contDiff_positiveEndChart r 1).contDiffOn fun _ hz ↦
      positiveEndChart_mem_thricePuncturedSphereReal hz.1)
    ((eventually_gt_atTop 0).mono fun _ hs t _ ↦ ⟨hs, mem_univ t⟩) hy
    (tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) huy

end EndLimit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-- **The a priori estimate for pairs of pants converging to a broken pair of pants.** Let the end
data `(J_r, H_r)`, the compact set `K`, the orbits `x`, `x₊` of `H_q` and `y_r` of `H_r`, and the
maps `w_k` and gluing parameters `R_k → ∞` be as in
`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`:
the readings of `w_k` in the end charts solve the Floer equation of the end data beyond a height
`R₁`, with values there in `K`, their loops have actions tending to `A_H(x₊)` along `q` and to
`A_H(y_r)` along every other end `r`, `w_k → u` in `C¹` locally uniformly on `S`, and the translates
`w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly. Let `u`, `C¹` on `S`, converge
exponentially in `C¹` along the end `q`, read in `φ'_q`, to `x` and along every other end `r` to
`y_r`, and let `v`, `C¹` and of period one in `t`, converge exponentially in `C¹` to `x` as
`s → -∞` and to `x₊` as `s → ∞`.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}`, for the pre-glued pairs of pants
`w_{R_k} = preglueEnd q x u v R_k`, eventually lie in `Lᵖ(S, ρ ds dt)` for the cylindrical weight
`ρ`, and their `Lᵖ` norms tend to zero. Unlike
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`, no bound on the
necks and ends of `w_k` is assumed: it follows from the convergence and the actions at the ends. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto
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
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (x t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) -
          (snd ℝ ℝ ℝ).smulRight
            (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (x t))‖ ≤
          C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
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
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  -- The exponential convergence of `u` and `v` gives the convergence of their loops at `t = 0`
  -- and of their actions.
  obtain ⟨hux₀, hAux⟩ :=
    tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction_of_le (hH q).continuous hu q hx
      hκ₀ hux
  have huy₀ (r : Puncture) (hr : r ≠ q) :=
    tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction_of_le (hH r).continuous hu r
      (hy r hr) hκ₀ (huy r hr)
  obtain ⟨-, hAvx⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    (hH q).continuous hv hx (tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hvx
  obtain ⟨hvxp₀, hAvxp⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le (hH q).continuous
      hv hxp (tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hvxp
  -- The necks and ends of the `w_k` are exponentially thin.
  obtain ⟨C, κ, hκ, ρ, hρ, hwx, hwxp, hwy⟩ :=
    exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
      hH hHper hW hJ hJper hK hKW hJt hL hnd q hx hxper hxK hxp hxpper hxpK hy hyper hyK hu hv
      hux₀ hAux (fun r hr ↦ (huy₀ r hr).1) (fun r hr ↦ (huy₀ r hr).2) hAvx hvxp₀ hAvxp hR hw hwK
      hwF hAwxp hAwy hwu hdwu hwv hdwv
  -- One constant `C'` and one rate `κ' = min κ κ₀` for the neck, the ends and the levels.
  set C' := max (max C 0) (max C₀ 0)
  have hC : C ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have hC₀ : C₀ ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hC' : 0 ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
  exact Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd (xp := xp)
    (y := y) (T₁ := ρ) hpt (lt_min hκ hκ₀) hR
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField ((hH q).of_le (by norm_num)) hx) hxper
    hu hv hvp (fun k ↦ (hw k).of_le (by norm_num)) hwu hdwu hwv hdwv
    (by filter_upwards [hux, eventually_ge_atTop 0] with s hs hs0 t ht
        simpa only [(hx t).deriv] using
          (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0))
    (fun r hr ↦ by
      filter_upwards [huy r hr, eventually_ge_atTop 0] with s hs hs0 t ht
      simpa only [(hy r hr t).deriv] using
        (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0))
    (by filter_upwards [hvx, eventually_le_atBot 0] with s hs hs0 t ht
        simpa only [(hx t).deriv] using
          (hs t ht).trans (mul_exp_mul_le_mul_exp_mul hC₀ hC' (min_le_right _ _) hs0))
    (by filter_upwards [hvxp, eventually_ge_atTop 0] with s hs hs0 t ht
        simpa only [(hxp t).deriv] using
          (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0))
    (by filter_upwards [hwx] with k hk s hs t ht
        simpa only [(hx t).deriv] using
          (hk s hs t ht).trans
            (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith)))
    (by filter_upwards [hwxp] with k hk s hs t ht
        simpa only [(hxp t).deriv] using
          (hk s hs t ht).trans
            (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith)))
    (fun r hr ↦ by
      filter_upwards [hwy r hr] with k hk s hs t ht
      simpa only [(hy r hr t).deriv] using
        (hk s hs t ht).trans
          (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith)))

/-- **Floer pairs of pants converging to a broken pair of pants are glued solutions.** Let `H` be
period-one Hamiltonians with `H_r` jointly `C³`, and let `(J, K_s, K_t)` be Floer data on `S` which
beyond the height `R₁` of every end `r`, read in its positive end chart `φ'_r`, are the structures
`J_r(t)` and the pair-of-pants perturbation of `H`. Let the end data `(J_r, H'_r)`, for the end
Hamiltonians `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`), and the compact set `K` be as in
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto`, with every
one-periodic orbit of every `H'_r` in `K` nondegenerate. Let `u` be a Floer pair of pants and `v` a
Floer cylinder of the end `q` breaking off it at an orbit `x`, both `C²`, converging exponentially
in `C¹` to their asymptotic orbits `x`, `y_r` and `x`, `x₊` in `K`, and assume the further
hypotheses of
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd`,
among them right inverses of the linearized operators `D_{w_R}` along the pre-glued pairs of pants
`w_R = preglueEnd q x u v R`, of norm at most `C₁` for every large `R`.

Let `w_k` be Floer pairs of pants, `C³` on `S` with values in `K` beyond the height `R₁` of every
end, and `R_k → ∞` gluing parameters, such that the loops of `w_k` have actions tending to `A(x₊)`
along `q` and to `A(y_r)` along every other end `r`, `w_k → u` in `C¹` locally uniformly on `S`, and
the translates `w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly.

Then there is `r > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every
large `k` the following holds for some right inverse `Q` of `D_{w_{R_k}}` of norm at most `C₁`. The
class `ξ ∈ W^{1,p}_0(S)` of the orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel
component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation in
the orthonormal frame, and `ξ` is the only such solution of norm at most `r` with that kernel
component. For `ε ≤ r / 2`, `w_k` is thus the solution that the gluing construction attaches to a
kernel element of norm at most `r / 2`. -/
theorem
    exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto
    (q : Puncture) {H : Puncture → ℝ → V → ℝ} (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r, Periodic (H r) 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hW : IsOpen W)
    (hJe : ∀ r, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Je r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJec : Continuous (uncurry fun t y ↦ (Je q t y).toLinearMap.toContinuousLinearMap))
    (hJeper : ∀ r, Periodic (Je r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJet : ∀ r t, ∀ y ∈ K, ω.Tames (Je r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {R₁ : ℝ} (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKst : ∀ r, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord r z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V}
    (hy : ∀ r ≠ q, ∀ t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hyper : ∀ r ≠ q, Periodic (y r) 1) (hyK : ∀ r ≠ q, ∀ t, y r t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {KJ LG M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    (hwF : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w k) z = 0)
    (hwK : ∀ r k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H q)
      (fun t ↦ (w k ∘ positiveEndChart q) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H q) xp)))
    (hAwy : ∀ r ≠ q, ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueEnd q x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                (preglueEnd q x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (preglueEnd q x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                  (preglueEnd q x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v (R k)) ξ) →
            η = ξ := by
  -- Beyond the height `max R₁ 2`, the readings of the `w_k` in the end charts solve the Floer
  -- equation of the end data `(J_r, H'_r)`.
  have hwF' (r : Puncture) (k : ι) (ζ : ℝ × ℝ) (hζ : max R₁ 2 ≤ ζ.1) :=
    (ω.floerOperator_eq_zero_iff (fun p y ↦ Je r p.2 y) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H r p.2) (w k ∘ positiveEndChart r) ζ).1
      (floerOperator_comp_positiveEndChart_eq_zero_of_le ω (hHper r) ((hH r).of_le (by norm_num))
        (hJeq r) (hKst r) ((hw k).of_le (by norm_num)) (hwF k) hζ)
  -- So the orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ`.
  obtain ⟨hwj, hwlim⟩ :=
    eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto
      (fun r ↦ contDiff_uncurry_positiveEndHamiltonian (hH r))
      (fun r ↦ periodic_positiveEndHamiltonian (hHper r)) hW hJe hJeper hK hKW hJet hL hnd q hx
      hxper hxK hxp hxpper hxpK hy hyper hyK (hu.of_le one_le_two) (hv.of_le one_le_two) hvp hκ₀
      hux huy hvx hvxp hR hw (R₁ := max R₁ 2)
      (fun r k ζ hζ ↦ hwK r k ζ ((le_max_left _ _).trans hζ)) hwF' hAwxp hAwy hwu hdwu hwv hdwv
      p hpt
  -- The convergence of `u` and `v` splits into that of the values and of the derivatives.
  have hval {a b c : ℝ} (h : a + b ≤ c) (hb : 0 ≤ b) : a ≤ c := by linarith
  have hder {a b c : ℝ} (h : a + b ≤ c) (ha : 0 ≤ a) : b ≤ c := by linarith
  exact exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd ω
    (hHper q) ((hH q).of_le (by norm_num)) hJec (hJeq q) (hKst q) hx hxper hu huF hv hvp hvF hκ₀
    (hux.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
    (hux.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _))
    (hvx.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
    (hvx.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _))
    huB hvB hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ hR
    (fun k ↦ (hw k).of_le (by norm_num)) hwF hwj hwlim

/-- **Floer pairs of pants converging to a broken pair of pants are glued solutions, for regular
pieces.** Under the hypotheses of
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto`,
with the end structures `J_q(t)` of class `C¹`, the structures `J` of class `C¹` and the
Hamiltonians `K_s`, `K_t` of class `C²` on `S`, and essentially bounded coefficients of the
linearized operators along `u` and `v`, suppose instead of uniformly bounded right inverses along
the pre-glued pairs of pants `w_R = preglueEnd q x u v R` that `u` and `v` are regular: the
linearized operators `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses.

Let `w_k` be Floer pairs of pants and `R_k → ∞` gluing parameters converging to the broken
configuration `(u, v)` as in that theorem: `C¹` locally uniformly on `S` and, translated by `2R_k`
along the end `q`, on the cylinder, with the actions of their loops tending to those of the
asymptotic orbits along every end. Then there are `C₁` and `r > 0` such that for every `ε > 0` and
every large `k` the following holds for some right inverse `Q` of `D_{w_{R_k}}` of norm at most
`C₁`. The class `ξ ∈ W^{1,p}_0(S)` of the orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`,
its kernel component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer
equation in the orthonormal frame, and `ξ` is the only such solution of norm at most `r` with that
kernel component. For `ε ≤ r / 2`, `w_k` is thus the solution that the gluing construction attaches
to a kernel element of norm at most `r / 2`. The right inverses along `w_R` are those of
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`. -/
theorem
    exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_regular
    (q : Puncture) {H : Puncture → ℝ → V → ℝ} (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r, Periodic (H r) 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hW : IsOpen W)
    (hJe : ∀ r, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Je r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeper : ∀ r, Periodic (Je r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJet : ∀ r t, ∀ y ∈ K, ω.Tames (Je r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {R₁ : ℝ} (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKst : ∀ r, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord r z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V}
    (hy : ∀ r ≠ q, ∀ t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hyper : ∀ r ≠ q, Periodic (y r) 1) (hyK : ∀ r ≠ q, ∀ t, y r t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ₁ : ContDiffOn ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKs₂ : ContDiffOn ℝ 2 (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKt₂ : ContDiffOn ℝ 2 (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {KJ LG M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Qu : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    (hwF : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w k) z = 0)
    (hwK : ∀ r k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H q)
      (fun t ↦ (w k ∘ positiveEndChart q) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H q) xp)))
    (hAwy : ∀ r ≠ q, ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ C₁ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueEnd q x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                (preglueEnd q x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (preglueEnd q x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                  (preglueEnd q x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v (R k)) ξ) →
            η = ξ := by
  have hS (z) (hz : z ∈ thricePuncturedSphereReal) (y : V) :
      thricePuncturedSphereReal ×ˢ univ ∈ 𝓝 (z, y) :=
    prod_mem_nhds (isOpen_thricePuncturedSphereReal.mem_nhds hz) univ_mem
  -- Beyond the height `max R₁ 2` of the end `q`, the end chart stays in `S`, where the `w_k` and
  -- `u` solve the Floer equation and the data are the pair-of-pants data of the end.
  have hmem {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) :
      positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith [le_max_right R₁ 2])
  -- The convergence of `u` and `v` splits into that of the values and of the derivatives.
  have hval {a b c : ℝ} (h : a + b ≤ c) (hb : 0 ≤ b) : a ≤ c := by linarith
  have hder {a b c : ℝ} (h : a + b ≤ c) (ha : 0 ≤ a) : b ≤ c := by linarith
  -- The regular pieces give uniformly bounded right inverses along the pre-glued pairs of pants.
  obtain ⟨C₁, hQ⟩ := exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd ω
    hHper q ((hH q).of_le (by norm_num)) hJq (hJeper q) (fun z hz y ↦ hJ₁.contDiffAt (hS z hz y))
    (le_max_right R₁ 2) (fun ζ hζ ↦ hJeq q ζ ((le_max_left _ _).trans hζ))
    (fun z hz y ↦ hKs₂.contDiffAt (hS z hz y)) (fun z hz y ↦ hKt₂.contDiffAt (hS z hz y))
    (fun ζ hζ ↦ hKst q _ (hmem hζ) (by
      rw [fst_positiveEndCoord_positiveEndChart]
      exact (le_max_left _ _).trans hζ))
    hx hxper (hu.of_le one_le_two)
    (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J Ks Kt u _).1 (huF _ (hmem hζ)))
    (hv.of_le one_le_two) hvp hvF hvBv hκ₀
    (hux.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
    (hux.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _))
    (hvx.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
    (hvx.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _)) hM hp.le hpt hQu hQv
  exact ⟨C₁,
    exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_tendsto
      q hH hHper hW hJe hJq.continuous hJeper hK hKW hJet hL hnd hJeq hKst hx hxper hxK hxp hxpper
      hxpK hy hyper hyK hu huF hv hvp hvF hκ₀ hux huy hvx hvxp huB hvB hp hpt hJ₁.continuousOn
      (ω.continuousOn_floerConformalZerothOrder isWeight_cylindricalWeight.continuousOn
        isWeight_cylindricalWeight.pos
        (ω.contDiffOn_uncurry_floerZerothOrder isOpen_thricePuncturedSphereReal hJ₁ hKs₂
          hKt₂).continuousOn)
      hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ hR hw hwF hwK hAwxp hAwy hwu hdwu hwv
      hdwv⟩

end TauCeti.SymplecticForm
