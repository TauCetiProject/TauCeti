/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Convergence
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Surjectivity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.ThinNeck
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.NeckBounds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Domain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Linearization
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Solutions on plumbed spheres converging to two regular pairs of pants are glued solutions

Composing two pair-of-pants products counts the configurations at the ends of the one-dimensional
moduli spaces of Floer solutions on the plumbed four-punctured sphere: a pair of pants `u'` whose
output converges to an orbit `x`, plumbed into the input end `q` of a pair of pants `u` which
converges to the same orbit. The gluing theorem produces solutions near the pre-glued compositions
`w_R = TauCeti.Floer.preglueComposition q x u u' R` of regular `u` and `u'`
(`TauCeti.SymplecticForm.`
`exists_eventually_exists_floerOperator_eq_zero_preglueComposition_of_regular`). This file proves
its converse: solutions `w_k` on the plumbed spheres of neck lengths `2R_k → ∞` which converge to
the broken configuration without loss of energy are eventually among the glued solutions. So near
such a broken configuration the moduli space consists of glued solutions only. If `u` and `u'` are
also rigid, there is one glued solution `w_R + ξ_R` for each large `R`, and `w_k` is eventually
`w_{R_k} + ξ_{R_k}`.

The convergence is that of the compactness theory: with the plumbing maps `ψ_k`, `w_k → u` and
`w_k ∘ ψ_k → u'` in `C¹`, locally uniformly on `S = ℂ ∖ {0, 1}`, and the loops of `w_k` along the
four ends have actions tending to those of the end orbits of `u` and `u'`.

* **The a priori estimate.** The limits converge exponentially to their orbits, so their loops
  converge in action, and hence the necks and ends of `w_k` are exponentially thin, with constants
  independent of `k` (in the namespace `TauCeti.SymplecticForm`,
  `exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_plumbed`). With one
  constant and one rate for all bounds
  (`TauCeti.exists_pos_eventually_le_mul_exp_of_levels_of_neck_of_ends`), the orthonormal jets of
  `w_k - w_{R_k}` tend to zero in `Lᵖ(ρ_{R_k} ds dt)`
  (`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition`).
* **The equations on the ends.** On the neck and the ends of the receiving pair of pants, the
  plumbed Floer data are those of the receiving pair of pants, and `w_k` read in the end charts
  solves the Floer equations of its end data. The ends of the inserted pair of pants are read
  through `ψ_k`, which is holomorphic and pulls the plumbed data back to the inserted ones.
* **Regular pieces.** Right inverses of the linearized operators along `u` and `u'` give right
  inverses along `w_R`, bounded independently of `R` (in the same namespace,
  `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition`), and then
  gluing is locally onto, uniformly in `R`
  (`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueComposition`).

This is the counterpart for the composition of two pairs of pants of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Limit`, where a cylinder breaks off one end
of a pair of pants. The target is a symplectic vector space.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition_of_tendsto`: the
  orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ(ρ_{R_k} ds dt)`.
* `exists_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueComposition_of_regular`:
  solutions converging to two regular pairs of pants broken at an orbit are eventually glued.
* `eventually_eq_preglueComposition_add_continuousValue_of_tendsto`: if the solution near `w_R` is
  unique, as it is for rigid regular pieces, solutions converging to the broken configuration are
  eventually equal to it.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of the gluing map.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev ContinuousLinearMap
open TauCeti.Complex (realChart)
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-! ### The a priori estimate -/

/-- **The a priori estimate for maps converging to two pairs of pants broken at an orbit.** Let the
end data `(J_e, H_e)` and `(J'_e, H'_e)`, the compact set `K`, the orbits `x`, `y_e` and `y'_e`, and
the maps `w_k` on the plumbed spheres of neck lengths `2R_k → ∞` be as in
`exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_plumbed`: on the neck and
on the four ends the `w_k`, for large `k`, take values in `K` and solve the Floer equations of the
end data, their loops along the ends have actions tending to those of `y_e` and `y'_e`, and
`w_k → u` and `w_k ∘ ψ_k → u'` in `C¹`, locally uniformly on `S`, for the plumbing maps `ψ_k`. Let
`u`, `u'`, `C¹` on `S`, converge exponentially in `C¹` along their ends: `u` to `x` along `q` and to
`y_e` along `e ≠ q`, and `u'` to `x` along the end at `∞`, read in `φ_∞` as `s → -∞`, and to `y'_e`
along `e ≠ ∞`.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}`, for the pre-glued compositions
`w_{R_k} = preglueComposition q x u u' R_k`, eventually lie in `Lᵖ(ρ_{R_k} ds dt)` for the
cylindrical weights `ρ_{R_k}` of the plumbed spheres, and their `Lᵖ` norms tend to zero. Unlike in
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition`, no
bound on the necks and ends of `w_k` is assumed. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition_of_tendsto
    {q r : Puncture} (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {H H' : Puncture → ℝ → V → ℝ}
    {J J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hH : ∀ e, ContDiff ℝ 3 (uncurry (H e))) (hH' : ∀ e ≠ inf, ContDiff ℝ 3 (uncurry (H' e)))
    (hHper : ∀ e, Periodic (H e) 1) (hH'per : ∀ e ≠ inf, Periodic (H' e) 1) (hW : IsOpen W)
    (hJ : ∀ e, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ' : ∀ e ≠ inf, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ e, Periodic (J e) 1) (hJ'per : ∀ e ≠ inf, Periodic (J' e) 1) (hK : IsCompact K)
    (hKW : univ ×ˢ K ⊆ W) (hJt : ∀ e t, ∀ y ∈ K, ω.Tames (J e t y))
    (hJ't : ∀ e ≠ inf, ∀ t, ∀ y ∈ K, ω.Tames (J' e t y)) {L L' : Puncture → ℝ≥0}
    (hL : ∀ e, LipschitzWith (L e) (ω.timeDependentHamiltonianSuspension (H e)))
    (hL' : ∀ e ≠ inf, LipschitzWith (L' e) (ω.timeDependentHamiltonianSuspension (H' e)))
    (hnd : ∀ e, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H e t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H e) (hL e) 0 1) (y 0))
    (hnd' : ∀ e (he : e ≠ inf), ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H' e t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H' e) (hL' e he) 0 1)
        (y 0))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H q t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K) {y y' : Puncture → ℝ → V}
    (hy : ∀ e ≠ q, ∀ t, HasDerivAt (y e) (ω.hamiltonianVectorField (H e t) (y e t)) t)
    (hyper : ∀ e ≠ q, Periodic (y e) 1) (hyK : ∀ e ≠ q, ∀ t, y e t ∈ K)
    (hy' : ∀ e ≠ inf, ∀ t, HasDerivAt (y' e) (ω.hamiltonianVectorField (H' e t) (y' e t)) t)
    (hy'per : ∀ e ≠ inf, Periodic (y' e) 1) (hy'K : ∀ e ≠ inf, ∀ t, y' e t ∈ K)
    {u u' : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ e ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart e) (s, t) - y e t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart e) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H e t) (y e t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u' ∘ endChart inf) (s, t) - x t‖ +
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H q t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hu'y : ∀ e ≠ inf, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u' ∘ positiveEndChart e) (s, t) - y' e t‖ +
        ‖fderiv ℝ (u' ∘ positiveEndChart e) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H' e t) (y' e t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
    {R₁ : ℝ} (hwK : ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ζ.1 ≤ 2 * R k - R₁ →
      (w k ∘ positiveEndChart q) ζ ∈ K)
    (hwF : ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ζ.1 ≤ 2 * R k - R₁ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J q ζ.2 ((w k ∘ positiveEndChart q) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H q z.2) (w k ∘ positiveEndChart q) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hwKy : ∀ e ≠ q, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart e) ζ ∈ K)
    (hwFy : ∀ e ≠ q, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J e ζ.2 ((w k ∘ positiveEndChart e) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H e z.2) (w k ∘ positiveEndChart e) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hAwy : ∀ e ≠ q, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H e) (fun t ↦ (w k ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H e) (y e))))
    (hwKy' : ∀ e ≠ inf, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) ζ ∈ K)
    (hwFy' : ∀ e ≠ inf, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' e ζ.2 (((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H' e z.2)
          ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hAwy' : ∀ e ≠ inf, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H' e)
        (fun t ↦ ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H' e) (y' e))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwu' : TendstoLocallyUniformlyOn (fun k ↦ w k ∘ realChart (q.plumbingMap (2 * R k))) u' l
      thricePuncturedSphereReal)
    (hdwu' : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (w k ∘ realChart (q.plumbingMap (2 * R k)))) (fderiv ℝ u') l
      thricePuncturedSphereReal)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    (∀ᶠ k in l, MemLp
        (orthonormalJet (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (w k - preglueComposition q x u u' (R k))) p
        (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (w k - preglueComposition q x u u' (R k))) p
        (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))) l (𝓝 0) := by
  -- The exponential convergence of `u` and `u'` gives that of their loops, at `t = 0` and in
  -- action.
  obtain ⟨hux₀, hAux⟩ :=
    ω.tendsto_comp_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
      (hH q).continuous (contDiff_positiveEndChart q 1)
      (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ.1) hu hx hκ₀ hux
  have huy₀ (e : Puncture) (he : e ≠ q) :=
    ω.tendsto_comp_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
      (hH e).continuous (contDiff_positiveEndChart e 1)
      (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ.1) hu (hy e he) hκ₀ (huy e he)
  have hu'y₀ (e : Puncture) (he : e ≠ inf) :=
    ω.tendsto_comp_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
      (hH' e he).continuous (contDiff_positiveEndChart e 1)
      (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ.1) hu' (hy' e he) hκ₀
      (hu'y e he)
  obtain ⟨-, hAu'x⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le_of_contDiffOn
      (hH q).continuous (isOpen_Iio.prod isOpen_univ)
      (hu'.comp (contDiff_endChart inf 1).contDiffOn fun ζ (hζ : ζ ∈ Iio 0 ×ˢ univ) ↦
        endChart_inf_mem_thricePuncturedSphereReal_of_nonpos (le_of_lt hζ.1) ζ.2)
      ((eventually_lt_atBot 0).mono fun s hs t _ ↦ ⟨hs, mem_univ t⟩) hx
      (tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hu'x
  -- The necks and the ends of the `w_k` are exponentially thin.
  obtain ⟨C, κ, hκ, ρ, hρ, hb, hby, hby'⟩ :=
    exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_plumbed hq hrq hr hH hH'
      hHper hH'per hW hJ hJ' hJper hJ'per hK hKW hJt hJ't hL hL' hnd hnd' hx hxper hxK hy hyper hyK
      hy' hy'per hy'K hu hu' hux₀ hAux (fun e he ↦ (huy₀ e he).1) (fun e he ↦ (huy₀ e he).2) hAu'x
      (fun e he ↦ (hu'y₀ e he).1) (fun e he ↦ (hu'y₀ e he).2) hR (.of_forall hw) hwK hwF hwKy
      hwFy hAwy hwKy'
      hwFy' hAwy' hwu hdwu hwu' hdwu'
  have hC {D : ℝ} : C * exp D ≤ max C 0 * exp D :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  -- These bounds and those on `u` and `u'` hold with one constant and one rate.
  obtain ⟨C', κ', hκ', ρ', -, hux', huy', hu'x', -, hb', -, hbe⟩ :=
    exists_pos_eventually_le_mul_exp_of_levels_of_neck_of_ends (l := l) (R := R)
      (E := {e : Puncture ⊕ Puncture | Sum.elim (· ≠ q) (· ≠ inf) e})
      (b := Sum.elim
        (fun e s t ↦ ‖(u ∘ positiveEndChart e) (s, t) - y e t‖ +
          ‖fderiv ℝ (u ∘ positiveEndChart e) (s, t) -
            (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H e t) (y e t))‖)
        (fun e s t ↦ ‖(u' ∘ positiveEndChart e) (s, t) - y' e t‖ +
          ‖fderiv ℝ (u' ∘ positiveEndChart e) (s, t) -
            (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H' e t) (y' e t))‖))
      (g := fun _ _ _ ↦ 0)
      (h := Sum.elim
        (fun e k s t ↦ ‖(w k ∘ positiveEndChart e) (s, t) - y e t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart e) (s, t) -
            (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H e t) (y e t))‖)
        (fun e k s t ↦
          ‖((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t) - y' e t‖ +
            ‖fderiv ℝ ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t) -
              (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H' e t) (y' e t))‖))
      hκ₀ hux (by rintro (e | e) he; exacts [huy e he, hu'y e he]) hu'x hux
      ⟨max C 0, κ, hκ, ρ, hρ, hb.mono fun k hk s hs t ht ↦ (hk s hs t ht).trans hC,
        .of_forall fun k s _ t _ ↦ mul_nonneg (le_max_right _ _) (exp_pos _).le, by
        rintro (e | e) he
        exacts [(hby e he).mono fun k hk s hs t ht ↦ (hk s hs t ht).trans hC,
          (hby' e he).mono fun k hk s hs t ht ↦ (hk s hs t ht).trans hC]⟩
  exact Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition (y := y)
    (y' := y') (T₁ := ρ') hq hrq hr hpt hκ' hR
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField ((hH q).of_le (by norm_num)) hx) hxper
    hu hu' (fun k ↦ (hw k).of_le (by norm_num)) hwu hdwu hwu' hdwu'
    (by simpa only [(hx _).deriv] using hux')
    (fun e he ↦ by simpa only [(hy e he _).deriv, Sum.elim_inl] using huy' (.inl e) he)
    (by simpa only [(hx _).deriv] using hu'x')
    (fun e he ↦ by simpa only [(hy' e he _).deriv, Sum.elim_inr] using huy' (.inr e) he)
    (by simpa only [(hx _).deriv] using hb')
    (fun e he ↦ by simpa only [(hy e he _).deriv, Sum.elim_inl] using hbe (.inl e) he)
    (fun e he ↦ by simpa only [(hy' e he _).deriv, Sum.elim_inr] using hbe (.inr e) he)

/-! ### Bounded derivatives in the cylindrical metric -/

section Bounds

/-- **Two pairs of pants broken at an orbit have bounded derivatives in the cylindrical metric.** If
`u` and `u'` are `C¹` on the pair of pants and converge exponentially in `C¹` along all of their
ends to orbits of the end Hamiltonians, the end at `∞` of `u'` being read in `φ_∞` as `s → -∞`, then
`ρ^(-1/2) ‖du‖` and `ρ^(-1/2) ‖du'‖` are bounded for the cylindrical weight `ρ`. -/
private theorem exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_tendsto
    {q : Puncture} {Ha Hb : Puncture → ℝ → V → ℝ} (hHa : ∀ e, ContDiff ℝ 1 (uncurry (Ha e)))
    (hHb : ∀ e, ContDiff ℝ 1 (uncurry (Hb e))) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) {y y' : Puncture → ℝ → V}
    (hy : ∀ e ≠ q, ∀ t,
      HasDerivAt (y e) (ω.hamiltonianVectorField (positiveEndHamiltonian Hb e t) (y e t)) t)
    (hy' : ∀ e ≠ inf, ∀ t,
      HasDerivAt (y' e) (ω.hamiltonianVectorField (positiveEndHamiltonian Ha e t) (y' e t)) t)
    {u u' : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ e ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart e) (s, t) - y e t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart e) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian Hb e t) (y e t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u' ∘ endChart inf) (s, t) - x t‖ +
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hu'y : ∀ e ≠ inf, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u' ∘ positiveEndChart e) (s, t) - y' e t‖ +
        ‖fderiv ℝ (u' ∘ positiveEndChart e) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian Ha e t) (y' e t))‖ ≤
            C₀ * exp (-(κ₀ * s))) :
    ∃ B, (∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B) ∧
      ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u' z‖ ≤ B := by
  have hX {H : ℝ → V → ℝ} (hH : ContDiff ℝ 1 (uncurry H)) {y : ℝ → V}
      (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) :
      Continuous fun t ↦ ω.hamiltonianVectorField (H t) (y t) := by
    simpa only [funext fun t ↦ (hy t).deriv] using
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField hH hy).continuous_deriv le_rfl
  have hA {X : ℝ → V} (hX : Continuous X) :
      ContinuousOn (fun t ↦ (snd ℝ ℝ ℝ).smulRight (X t)) (Icc 0 1) :=
    ((smulRightL ℝ ℝ ℝ (ℝ × ℝ) V (snd ℝ ℝ ℝ)).continuous.comp hX).continuousOn
  have hend {v : ℝ × ℝ → V} {e : Puncture} {X y : ℝ → V} (hX : Continuous X)
      (h : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(v ∘ positiveEndChart e) (s, t) - y t‖ +
        ‖fderiv ℝ (v ∘ positiveEndChart e) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
          C₀ * exp (-(κ₀ * s))) :
      ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ‖fderiv ℝ (v ∘ positiveEndChart e) ζ‖ ≤ C := by
    obtain ⟨C, hC⟩ := exists_eventually_forall_norm_fderiv_le one_pos
      (fun s t ↦ by simp only [comp_apply, positiveEndChart_add_one]) (hA hX)
      (tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀)
      (h.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
    obtain ⟨b, hb⟩ := eventually_atTop.1 hC
    exact ⟨b, C, fun ζ hζ ↦ hb ζ.1 hζ ζ.2⟩
  obtain ⟨B, hB⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le hu fun e ↦ by
    rcases eq_or_ne e q with rfl | he
    · exact hend (hX (hHb e) hx) hux
    · exact hend (hX (contDiff_uncurry_positiveEndHamiltonian (hHb e)) (hy e he)) (huy e he)
  obtain ⟨B', hB'⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le hu' fun e ↦ by
    rcases eq_or_ne e inf with rfl | he
    · -- The positive end chart at `∞` is `φ_∞` after a reflection, which preserves norms.
      obtain ⟨C, hC⟩ := exists_eventually_forall_norm_fderiv_le one_pos
        (periodic_comp_endChart inf u') (hA (hX (hHb q) hx))
        (tendsto_const_mul_exp_mul_atBot C₀ hκ₀)
        (hu'x.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
      obtain ⟨b, hb⟩ := eventually_atBot.1 hC
      refine ⟨-b, C, fun ζ hζ ↦ ?_⟩
      have h : u' ∘ positiveEndChart inf = fun z ↦ (u' ∘ endChart inf) ((-1 : ℝ) • z) :=
        funext fun z ↦ by rw [comp_apply, positiveEndChart_apply, endSign_inf, comp_apply]
      rw [h, fderiv_comp_smul, neg_one_smul, neg_one_smul, norm_neg]
      exact hb (-ζ.1) (by linarith) (-ζ.2)
    · exact hend (hX (contDiff_uncurry_positiveEndHamiltonian (hHa e)) (hy' e he)) (hu'y e he)
  exact ⟨max B B', fun z hz ↦ (hB z hz).trans (le_max_left _ _),
    fun z hz ↦ (hB' z hz).trans (le_max_right _ _)⟩

end Bounds

/-! ### The Floer data on the plumbed spheres -/

section Data

variable {q r : Puncture} (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {Ha Hb : Puncture → ℝ → V → ℝ}
  (hab : Hb q = Ha inf) (hHa : ∀ e, ContDiff ℝ 2 (uncurry (Ha e)))
  (hHb : ∀ e, ContDiff ℝ 2 (uncurry (Hb e))) (hHaper : ∀ e, Periodic (Ha e) 1)
  (hHbper : ∀ e, Periodic (Hb e) 1) {R T : ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
include hq hrq hr hab hHa hHb hHaper hHbper

variable {w : ℝ × ℝ → V} (hw : DifferentiableOn ℝ w
    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]))
  (hwF : ∀ z ∈ movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter],
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I) w z = 0)
include hw hwF

omit hHa hHaper in
/-- Below the height `2R - 2` of the end `q`, the ends of a solution on the plumbed sphere solve the
Floer equations of the end data of the receiving pair of pants. -/
private theorem isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_plumbed
    {Jb : ℝ × ℝ → V → AlmostComplexStructure V} {e : Puncture}
    {Jbe : ℝ → V → AlmostComplexStructure V}
    (hJb : ∀ z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J z = Jb z)
    (hJbT : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart e ζ) = Jbe ζ.2) {ζ : ℝ × ℝ}
    (hζ : max T 2 ≤ ζ.1) (h : (positiveEndCoord q (positiveEndChart e ζ)).1 ≤ 2 * R - 2) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jbe ζ.2 ((w ∘ positiveEndChart e) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian Hb e z.2)
        (w ∘ positiveEndChart e) ζ : ℝ × ℝ →ₗ[ℝ] V) := by
  have hdom := mem_movingEndsDomain_plumbingMap_of_fst_positiveEndCoord_le (L := 2 * R) hq hrq hr
    (positiveEndChart_mem_thricePuncturedSphereReal (zero_lt_two.trans_le (le_of_max_le_right hζ)))
    (h.trans (by linarith))
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h
  refine (ω.floerOperator_eq_zero_iff (fun p y ↦ Jbe p.2 y) _ _ _ ζ).1
    (ω.floerOperator_comp_positiveEndChart_eq_zero_of_two_le (J := J) (hHbper e)
      (fun t ↦ (hHb e).comp (contDiff_const.prodMk contDiff_id)) ((le_max_right _ _).trans hζ)
      ((hJb _ h).trans (hJbT ζ ((le_max_left _ _).trans hζ)))
      (funext fun y ↦ by rw [plumbedPerturbation_of_re_endCoord_le hq hab h])
      (funext fun y ↦ by rw [plumbedPerturbation_of_re_endCoord_le hq hab h])
      (hw.differentiableAt ((isOpen_movingEndsDomain _).mem_nhds hdom))
      ((ω.floerOperator_eq_zero_iff _ _ _ _ _).1 (hwF _ hdom)))

/-- The input ends of a solution on the plumbed sphere, read through the plumbing map, solve the
Floer equations of the end data of the inserted pair of pants. -/
private theorem isComplexLinearMap_perturbedFDeriv_comp_comp_positiveEndChart_of_plumbed
    (hR : 2 < R) {Ja : ℝ × ℝ → V → AlmostComplexStructure V} {e : Puncture} (he : e ≠ inf)
    {Jae : ℝ → V → AlmostComplexStructure V}
    (hJa : ∀ w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    (hJaT : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Ja (positiveEndChart e ζ) = Jae ζ.2) {ζ : ℝ × ℝ}
    (hζ : max T 2 ≤ ζ.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jae ζ.2 (((w ∘ realChart (q.plumbingMap (2 * R))) ∘ positiveEndChart e) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian Ha e z.2)
        ((w ∘ realChart (q.plumbingMap (2 * R))) ∘ positiveEndChart e) ζ : ℝ × ℝ →ₗ[ℝ] V) := by
  have hζ₀ : 0 < ζ.1 := by linarith [le_max_right T 2]
  obtain ⟨hS, hh⟩ := positiveEndChart_mem_and_fst_positiveEndCoord_nonpos he hζ₀
  have hS' := mem_thricePuncturedSphereReal_iff.1 hS
  have hdom := realChart_plumbingMap_mem_movingEndsDomain (L := 2 * R) hq hrq hr hS (by linarith)
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul] at hh
  have hdw := hw.differentiableAt ((isOpen_movingEndsDomain _).mem_nhds hdom)
  have h := ω.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap hq hHaper hHbper
    (fun e ↦ (hHa e).of_le one_le_two) (fun e ↦ (hHb e).of_le one_le_two) hab (by linarith)
    ⟨hS', by linarith⟩ hdw ((ω.floerOperator_eq_zero_iff _ _ _ _ _).1 (hwF _ hdom))
  rw [hJa _ hS'.1 (by linarith)] at h
  exact (ω.floerOperator_eq_zero_iff (fun p y ↦ Jae p.2 y) _ _ _ ζ).1
    (ω.floerOperator_comp_positiveEndChart_eq_zero_of_two_le (J := Ja) (hHaper e)
      (fun t ↦ (hHa e).comp (contDiff_const.prodMk contDiff_id)) ((le_max_right _ _).trans hζ)
      (hJaT ζ ((le_max_left _ _).trans hζ)) rfl rfl
      (hdw.comp _ ((contDiff_realChart_plumbingMap q _ (n := 1)).differentiable one_ne_zero _)) h)

end Data

/-! ### Solutions near two regular pairs of pants are glued -/

section Regular

variable
  {q r : Puncture} (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {Ha Hb : Puncture → ℝ → V → ℝ}
  (hab : Hb q = Ha inf) (hHa : ∀ e, ContDiff ℝ 3 (uncurry (Ha e)))
  (hHb : ∀ e, ContDiff ℝ 3 (uncurry (Hb e))) (hHaper : ∀ e, Periodic (Ha e) 1)
  (hHbper : ∀ e, Periodic (Hb e) 1) {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
  {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V}
  {Jae Jbe : Puncture → ℝ → V → AlmostComplexStructure V}
  (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
  (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
    2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
      J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
  {T : ℝ} (hJbT : ∀ e, ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart e ζ) = Jbe e ζ.2)
  (hJaT : ∀ e ≠ inf, ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Ja (positiveEndChart e ζ) = Jae e ζ.2)
  (hJainf : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Jbe q ζ.2)
  (hW : IsOpen W)
  (hJbe : ∀ e, ContDiffOn ℝ 2
    (fun p : ℝ × V ↦ (Jbe e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
  (hJae : ∀ e ≠ inf, ContDiffOn ℝ 2
    (fun p : ℝ × V ↦ (Jae e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
  (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W) (hJbt : ∀ e t, ∀ y ∈ K, ω.Tames (Jbe e t y))
  (hJat : ∀ e ≠ inf, ∀ t, ∀ y ∈ K, ω.Tames (Jae e t y)) {La Lb : Puncture → ℝ≥0}
  (hLb : ∀ e, LipschitzWith (Lb e)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian Hb e)))
  (hLa : ∀ e ≠ inf, LipschitzWith (La e)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian Ha e)))
  (hndb : ∀ e, ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian Hb e t) (y t)) t) →
    (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian Hb e) (hLb e) 0 1) (y 0))
  (hnda : ∀ e (he : e ≠ inf), ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian Ha e t) (y t)) t) →
    (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian Ha e) (hLa e he) 0 1) (y 0))
  {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t)
  (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K) {y y' : Puncture → ℝ → V}
  (hy : ∀ e ≠ q, ∀ t,
    HasDerivAt (y e) (ω.hamiltonianVectorField (positiveEndHamiltonian Hb e t) (y e t)) t)
  (hyper : ∀ e ≠ q, Periodic (y e) 1) (hyK : ∀ e ≠ q, ∀ t, y e t ∈ K)
  (hy' : ∀ e ≠ inf, ∀ t,
    HasDerivAt (y' e) (ω.hamiltonianVectorField (positiveEndHamiltonian Ha e t) (y' e t)) t)
  (hy'per : ∀ e ≠ inf, Periodic (y' e) 1) (hy'K : ∀ e ≠ inf, ∀ t, y' e t ∈ K)
  {u u' : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
  (hu' : ContDiffOn ℝ 2 u' thricePuncturedSphereReal)
  (huF : ∀ z ∈ thricePuncturedSphereReal,
    ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
      u z = 0)
  (hu'F : ∀ z ∈ thricePuncturedSphereReal,
    ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
      u' z = 0)
  {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
  (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
    ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
      (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
  (huy : ∀ e ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(u ∘ positiveEndChart e) (s, t) - y e t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart e) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian Hb e t) (y e t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
  (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u' ∘ endChart inf) (s, t) - x t‖ +
    ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
      (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
  (hu'y : ∀ e ≠ inf, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(u' ∘ positiveEndChart e) (s, t) - y' e t‖ +
      ‖fderiv ℝ (u' ∘ positiveEndChart e) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian Ha e t) (y' e t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
  {J' : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
  (hJ₁ : ∀ᶠ R in atTop,
    ContDiffOn ℝ 1 (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] ×ˢ univ))
  (hJ'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (J' R))
    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] ×ˢ univ))
  (hG'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (G' R))
    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] ×ˢ univ))
  {CJ : ℝ} {KJ LG M N : ℝ≥0}
  (hJC : ∀ᶠ R in atTop, ∀ z y, ‖(J R z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
  (hJ : ∀ᶠ R in atTop, ∀ z y,
    HasFDerivAt (fun y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (J' R z y) y)
  (hJ'K : ∀ᶠ R in atTop, ∀ z y, ‖J' R z y‖ ≤ KJ)
  (hJ'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith M (J' R z))
  (hG : ∀ᶠ R in atTop, ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
    (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
      Complex.I) z) (G' R z y) y)
  (hG'K : ∀ᶠ R in atTop, ∀ z y, ‖G' R z y‖ ≤ LG)
  (hG'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith N (G' R z))
  (hKs : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)) y)
  (hKt : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
      Complex.I)) y)
  {Qu Qu' : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
    W1p V thricePuncturedSphereReal cylindricalWeight p}
  (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
    (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
    u).comp Qu = ContinuousLinearMap.id ℝ _)
  (hQu' : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
    (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
    u').comp Qu' = ContinuousLinearMap.id ℝ _)
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
  (hR : Tendsto R l atTop)
  (hw : ∀ k, ContDiffOn ℝ 3 (w k)
    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
  (hwF : ∀ k, ∀ z ∈ movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter],
    ω.floerOperator (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k) (Complex.equivRealProdCLM.symm z) x
        Complex.I) (w k) z = 0)
include hq hrq hr hab hHa hHb hHaper hHbper hJb hJa hJbT hx hxper hu hu' hκ₀ hux hu'x hJ₁ hQu
  hQu' in
/-- Right inverses of the linearized operators along `u` and `u'` give right inverses along the
pre-glued compositions, bounded independently of the neck length. The end structure at the glued end
is `C¹` as the structures `J_R` are. -/
private theorem exists_eventually_exists_rightInverse_preglueComposition_of_exp :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure
          (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) →L[ℝ]
        W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
      (ω.floerConformalW1pOperator
          (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
          (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          (preglueComposition q x u u' R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  have hval {a b c : ℝ} (h : a + b ≤ c) (hb : 0 ≤ b) : a ≤ c := by linarith
  have hder {a b c : ℝ} (h : a + b ≤ c) (ha : 0 ≤ a) : b ≤ c := by linarith
  have h₀ := tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀
  have h₀' := tendsto_const_mul_exp_mul_atBot C₀ hκ₀
  refine ω.exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition hq hrq
    hr hab hHaper hHbper (fun e ↦ (hHa e).of_le (by norm_num)) (fun e ↦ (hHb e).of_le (by norm_num))
    (contDiff_toContinuousLinearMap_of_eventually_contDiffOn_plumbed hq hrq hr hJ₁ hJb (hJbT q))
    (hJ₁.mono fun _ h z hz ↦ h.contDiffAt
      (prod_mem_nhds ((isOpen_movingEndsDomain _).mem_nhds hz) univ_mem)) hJb hJa (hJbT q)
    hx hxper (hu.of_le one_le_two) (hu'.of_le one_le_two)
    (tendstoUniformlyOn_of_dist_le h₀ (hux.mono fun s hs t ht ↦ ?_))
    (tendstoUniformlyOn_of_dist_le h₀ (hux.mono fun s hs t ht ↦ ?_))
    (tendstoUniformlyOn_of_dist_le h₀' (hu'x.mono fun s hs t ht ↦ ?_))
    (tendstoUniformlyOn_of_dist_le h₀' (hu'x.mono fun s hs t ht ↦ ?_)) hQu hQu'
  · simpa only [dist_eq_norm, comp_apply] using hval (hs t ht) (norm_nonneg _)
  · simpa only [dist_eq_norm] using hder (hs t ht) (norm_nonneg _)
  · simpa only [dist_eq_norm, comp_apply] using hval (hs t ht) (norm_nonneg _)
  · simpa only [dist_eq_norm] using hder (hs t ht) (norm_nonneg _)

include hq hrq hr hab hHa hHb hHaper hHbper hJb hJa hJbT hJaT hW hJbe hJae hK hKW hJbt hJat hLb hLa
  hndb hnda hx hxper hxK hy hyper hyK hy' hy'per hy'K hu hu' hκ₀ hux huy hu'x hu'y hpt hR hw hwF in
/-- The a priori estimate for solutions `w_k` of the plumbed Floer equations which converge to `u`
and `u'`: the orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ`. The Floer equations on the
neck and on the ends, which
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition_of_tendsto` needs, are
those of the plumbed data. -/
private theorem eventually_memLp_and_tendsto_eLpNorm_of_plumbed_solutions
    {R₁ : ℝ} (hwK : ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ζ.1 ≤ 2 * R k - R₁ →
      (w k ∘ positiveEndChart q) ζ ∈ K)
    (hwKy : ∀ e ≠ q, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart e) ζ ∈ K)
    (hAwy : ∀ e ≠ q, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian Hb e)
        (fun t ↦ (w k ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian Hb e) (y e))))
    (hwKy' : ∀ e ≠ inf, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) ζ ∈ K)
    (hAwy' : ∀ e ≠ inf, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian Ha e)
        (fun t ↦ ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian Ha e) (y' e))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwu' : TendstoLocallyUniformlyOn (fun k ↦ w k ∘ realChart (q.plumbingMap (2 * R k))) u' l
      thricePuncturedSphereReal)
    (hdwu' : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (w k ∘ realChart (q.plumbingMap (2 * R k)))) (fderiv ℝ u') l
      thricePuncturedSphereReal) :
    (∀ᶠ k in l, MemLp
        (orthonormalJet (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (w k - preglueComposition q x u u' (R k))) p
        (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (w k - preglueComposition q x u u' (R k))) p
        (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))) l (𝓝 0) := by
  have hHq : positiveEndHamiltonian Hb q = Hb q :=
    positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq)
  have hHa₂ (e : Puncture) : ContDiff ℝ 2 (uncurry (Ha e)) := (hHa e).of_le (by norm_num)
  have hHb₂ (e : Puncture) : ContDiff ℝ 2 (uncurry (Hb e)) := (hHb e).of_le (by norm_num)
  have hwd (k : ι) := (hw k).differentiableOn (by norm_num)
  have hR₁ := le_max_left R₁ (max T 2)
  have hT₁ := le_max_right R₁ (max T 2)
  have h₂ := le_max_right T 2
  exact
    eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition_of_tendsto (p := p)
      (H := positiveEndHamiltonian Hb) (H' := positiveEndHamiltonian Ha) (R₁ := max R₁ (max T 2))
      hq hrq hr (fun e ↦ contDiff_uncurry_positiveEndHamiltonian (hHb e))
      (fun e _ ↦ contDiff_uncurry_positiveEndHamiltonian (hHa e))
      (fun e ↦ periodic_positiveEndHamiltonian (hHbper e))
      (fun e _ ↦ periodic_positiveEndHamiltonian (hHaper e)) hW hJbe hJae
      (fun e ↦ periodic_of_forall_positiveEndChart_eq e (hJbT e))
      (fun e he ↦ periodic_of_forall_positiveEndChart_eq e (hJaT e he)) hK hKW hJbt hJat
      hLb hLa hndb hnda (by simpa only [hHq] using hx) hxper hxK hy hyper hyK hy' hy'per hy'K
      (hu.of_le one_le_two) (hu'.of_le one_le_two) hκ₀ (by simpa only [hHq] using hux) huy
      (by simpa only [hHq] using hu'x) hu'y hR hw
      (hwK.mono fun k hk ζ h h' ↦ hk ζ (hR₁.trans h) (h'.trans (by linarith)))
      (.of_forall fun k ζ h h' ↦
        isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_plumbed hq hrq hr hab hHb₂
          hHbper (hwd k) (hwF k) (hJb _) (hJbT q) (hT₁.trans h) (by
            rw [fst_positiveEndCoord_positiveEndChart]; linarith))
      (fun e he ↦ (hwKy e he).mono fun k hk ζ h ↦ hk ζ (hR₁.trans h))
      (fun e he ↦ (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ζ h ↦
        isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_plumbed hq hrq hr hab hHb₂
          hHbper (hwd k) (hwF k) (hJb _) (hJbT e) (hT₁.trans h)
          ((positiveEndChart_mem_and_fst_positiveEndCoord_nonpos he (ζ := ζ)
            (by linarith)).2.trans (by linarith))) hAwy
      (fun e he ↦ (hwKy' e he).mono fun k hk ζ h ↦ hk ζ (hR₁.trans h))
      (fun e he ↦ (hR.eventually (eventually_gt_atTop 2)).mono fun k hk ζ h ↦
        isComplexLinearMap_perturbedFDeriv_comp_comp_positiveEndChart_of_plumbed hq hrq hr hab hHa₂
          hHb₂ hHaper hHbper (hwd k) (hwF k) hk he (hJa _) (hJaT e he) (hT₁.trans h)) hAwy'
      hwu hdwu hwu' hdwu' hpt

include hq hrq hr hab hHa hHb hHaper hHbper hJb hJa hJbT hJaT hW hJbe hJae hK hKW hJbt hJat hLb hLa
  hndb hnda hx hxper hxK hy hyper hyK hy' hy'per hy'K hu hu' hκ₀ hux huy hu'x hu'y hp hpt hR hw
  hwF in
/-- **Floer solutions converging to a broken pair of pants are the unique solutions near it.** Let
the plumbed Floer data, the compact set `K`, the orbits, the Floer solutions `w_k` on the plumbed
spheres of neck lengths `2R_k → ∞` and their limits `u` and `u'` be as in `TauCeti.SymplecticForm.`
`exists_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueComposition_of_regular`,
so that `w_k → u` and `w_k ∘ ψ_k → u'` in `C¹`, locally uniformly on `S`, without loss of energy.
Let `r₀ > 0` and let `ξ_R ∈ W^{1,p}_0` be such that for every large `R` each `η` with `‖η‖ ≤ r₀`
for which `w_R + η`, with `w_R = preglueComposition q x u u' R`, solves the Floer equation in the
orthonormal frame almost everywhere is `ξ_R`. Then `w_k = w_{R_k} + ξ_{R_k}` at every point of the
plumbed sphere, for every large `k`.

The family `ξ_R` does not depend on the sequence. For rigid regular `u` and `u'` it is provided by
`exists_pos_eventually_floerOperator_eq_zero_and_unique_preglueComposition_of_ker_eq_bot`: then the
solutions near the broken configuration are exactly the glued ones, one for each neck length.
Neither the Floer equations of `u` and `u'` nor their regularity is assumed here, as they enter
through the uniqueness of `ξ_R`. -/
theorem eventually_eq_preglueComposition_add_continuousValue_of_tendsto {r₀ : ℝ} (hr₀ : 0 < r₀)
    {ξ : (R : ℝ) → W1p V
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p}
    (hξ : ∀ᶠ R in atTop, ∀ η : W1p V
        (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p, ‖η‖ ≤ r₀ →
      (∀ᵐ z ∂areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]),
        (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
              fderiv ℝ (preglueComposition q x u u' R) z (1, 0) +
            ((η : Lp (V × V × V) p (areaMeasure
                (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
              z).2.1 +
          (J R z (preglueComposition q x u u' R z + continuousValue p
              (hasBoundedGeometry_movingEndsWeight
                ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) η z)).toLinearMap
            ((√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                fderiv ℝ (preglueComposition q x u u' R) z (0, 1) +
              ((η : Lp (V × V × V) p (areaMeasure
                  (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                  (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
                z).2.2) +
          ω.floerConformalZerothOrder
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
            (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
              (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
              Complex.I) z
            (preglueComposition q x u u' R z + continuousValue p
              (hasBoundedGeometry_movingEndsWeight
                ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) η z) = 0) →
      η = ξ R)
    {R₁ : ℝ} (hwK : ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ζ.1 ≤ 2 * R k - R₁ →
      (w k ∘ positiveEndChart q) ζ ∈ K)
    (hwKy : ∀ e ≠ q, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart e) ζ ∈ K)
    (hAwy : ∀ e ≠ q, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian Hb e)
        (fun t ↦ (w k ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian Hb e) (y e))))
    (hwKy' : ∀ e ≠ inf, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) ζ ∈ K)
    (hAwy' : ∀ e ≠ inf, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian Ha e)
        (fun t ↦ ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian Ha e) (y' e))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwu' : TendstoLocallyUniformlyOn (fun k ↦ w k ∘ realChart (q.plumbingMap (2 * R k))) u' l
      thricePuncturedSphereReal)
    (hdwu' : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (w k ∘ realChart (q.plumbingMap (2 * R k)))) (fderiv ℝ u') l
      thricePuncturedSphereReal) :
    ∀ᶠ k in l, ∀ z ∈ movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter],
      w k z = preglueComposition q x u u' (R k) z + continuousValue p
        (hasBoundedGeometry_movingEndsWeight
          ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) (ξ (R k)) z := by
  obtain ⟨hwj, hwlim⟩ := eventually_memLp_and_tendsto_eLpNorm_of_plumbed_solutions
      hq hrq hr hab hHa hHb hHaper hHbper hJb hJa hJbT hJaT hW hJbe hJae hK hKW hJbt hJat hLb hLa
      hndb hnda hx hxper hxK hy hyper hyK hy' hy'per hy'K hu hu' hκ₀ hux huy hu'x hu'y hpt hR hw hwF
      hwK hwKy hAwy hwKy' hAwy' hwu hdwu hwu' hdwu'
  have hx₂ : ContDiff ℝ 2 x :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) ((hHb q).of_le (by norm_num)) hx
  filter_upwards [hwj, hwlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hr₀)), hR.eventually hξ,
    hR.eventually (eventually_contDiffOn_preglueComposition hq hrq hr hx₂ hxper hu hu')]
    with k hj hjr hξk hgk z hz
  have hU := isOpen_movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]
  have hρ := hasBoundedGeometry_movingEndsWeight
    ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]
  -- The jet of `w_k - w_{R_k}` is a small section, a weak solution, hence `ξ_{R_k}`.
  set η : W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p :=
    ⟨hj.toLp _, toLp_orthonormalJet_mem_W1p_movingEnds hpt
      (((hw k).of_le (by norm_num)).sub hgk) hj⟩
  have hηj := hj.coeFn_toLp
  have hηr : ‖η‖ ≤ r₀ := by
    rw [← Submodule.norm_coe, Submodule.coe_mk, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hr₀.le hjr.le
  have hweak := ω.ae_floerConformal_add_of_floerOperator_eq_zero hρ hp hpt
    (fun z hz ↦ (hgk.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero)
    (fun z hz ↦ ((hw k).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)) (hwF k)
    (x := η) hηj
  have h := eqOn_continuousValue_of_ae_eq hρ hp hpt (x := η)
    ((hw k).continuousOn.sub hgk.continuousOn)
    (by filter_upwards [hηj] with z hz; rw [hz, orthonormalJet_apply])
  rw [← hξk η hηr hweak, h hz, Pi.sub_apply, add_sub_cancel]

include hq hrq hr hab hHa hHb hHaper hHbper hJb hJa hJbT hJaT hJainf hW hJbe hJae hK hKW hJbt hJat
  hLb hLa hndb hnda hx hxper hxK hy hyper hyK hy' hy'per hy'K hu hu' huF hu'F hκ₀ hux huy hu'x hu'y
  hp hpt hJ₁ hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQu hQu' hR hw hwF

/-- **Floer solutions on plumbed spheres converging to two regular pairs of pants broken at an orbit
are glued solutions.** Let `H_a`, `H_b` be `C³` Hamiltonians of period one with `H_b(q) = H_a(∞)`,
`q ≠ ∞`, and let `J_R` be almost complex structures on the plumbed spheres of neck lengths `2R`
which are `J_b` on the receiving and `J_a` on the inserted pair of pants, up to the last collar of
the neck, and which far out on the ends depend only on the time. For large `R` let `J_R` be `C¹` on
the plumbed sphere, jointly with the point of `V`. Let the resulting end data and the compact set
`K` be as in
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition_of_tendsto`,
with every one-periodic orbit in `K` nondegenerate. Let `u` and `u'` be `C²` Floer pairs of pants
for `(J_b, H_b)` and `(J_a, H_a)`, which converge exponentially in `C¹` to their asymptotic orbits
in `K`, the end `q` of `u` and the output end of `u'` to the same orbit `x`. Assume that both are
regular, that is, their linearized operators `W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`, `2 < p < ∞`, have
bounded right inverses `Q_u` and `Q_{u'}`, and assume the
remaining bounds on the data of
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueComposition`.

Let `R_k → ∞` and let `w_k` be `C³` solutions of the Floer equation of `J_{R_k}` and of the plumbed
perturbation on the plumbed spheres of neck lengths `2R_k`, for large `k` with values in `K` on the
neck and far out on the ends, whose loops along the four ends have actions tending to those of the
end orbits of `u` and `u'`, and such that `w_k → u` and `w_k ∘ ψ_k → u'` in `C¹`, locally uniformly
on `S`, for the plumbing maps `ψ_k`.

Then there are `C₁` and `r₀ > 0` such that for every `ε > 0` and every large `k` the following holds
for some right inverse `Q` of norm at most `C₁` of the linearized operator `D` along the pre-glued
composition `w_{R_k} = preglueComposition q x u u' R_k`. The class `ξ ∈ W^{1,p}_0` of the
orthonormal jet of `w_k - w_{R_k}` and its kernel component `ξ - Q (D ξ)` have norm at most `ε`,
`w_{R_k} + ξ` solves the Floer equation in the orthonormal frame, and `ξ` is the only such solution
of norm at most `r₀` with that kernel component. For `ε ≤ r₀ / 2`, `w_k` is thus the solution that
the gluing construction attaches to a kernel element of norm at most `r₀ / 2`. Neither the
convergence of the jets of `w_k - w_{R_k}` nor right inverses along `w_{R_k}` are assumed. -/
theorem
exists_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueComposition_of_regular
    {R₁ : ℝ} (hwK : ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ζ.1 ≤ 2 * R k - R₁ →
      (w k ∘ positiveEndChart q) ζ ∈ K)
    (hwKy : ∀ e ≠ q, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart e) ζ ∈ K)
    (hAwy : ∀ e ≠ q, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian Hb e)
        (fun t ↦ (w k ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian Hb e) (y e))))
    (hwKy' : ∀ e ≠ inf, ∀ᶠ k in l, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) ζ ∈ K)
    (hAwy' : ∀ e ≠ inf, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian Ha e)
        (fun t ↦ ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian Ha e) (y' e))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwu' : TendstoLocallyUniformlyOn (fun k ↦ w k ∘ realChart (q.plumbingMap (2 * R k))) u' l
      thricePuncturedSphereReal)
    (hdwu' : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (w k ∘ realChart (q.plumbingMap (2 * R k)))) (fderiv ℝ u') l
      thricePuncturedSphereReal) :
    ∃ C₁, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure
            (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])) →L[ℝ]
          W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p,
        (ω.floerConformalW1pOperator
            (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p
            (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
              (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
              (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueComposition q x u u' (R k))).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p,
          (ξ : Lp (V × V × V) p (areaMeasure
              (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])))
              =ᵐ[areaMeasure
                  (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                  (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])]
            orthonormalJet
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
              (w k - preglueComposition q x u u' (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator
                (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p
                (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                  (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                  (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueComposition q x u u' (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure
              (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])),
            (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter] z))⁻¹ •
                  fderiv ℝ (preglueComposition q x u u' (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure
                    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])))
                  z).2.1 +
              (J (R k) z (preglueComposition q x u u' (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight
                      ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) ξ z)).toLinearMap
                ((√(movingEndsWeight
                    ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter] z))⁻¹ •
                    fderiv ℝ (preglueComposition q x u u' (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure
                      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])))
                    z).2.2) +
              ω.floerConformalZerothOrder (movingEndsWeight
                  ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                  (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                  (Complex.equivRealProdCLM.symm z) x Complex.I) z
                (preglueComposition q x u u' (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight
                      ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) ξ z) = 0) ∧
          ∀ η : W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p,
            ‖η‖ ≤ r₀ →
            (∀ᵐ z ∂(areaMeasure
                (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])),
              (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter] z))⁻¹ •
                    fderiv ℝ (preglueComposition q x u u' (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p (areaMeasure
                      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])))
                    z).2.1 +
                (J (R k) z (preglueComposition q x u u' (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight
                        ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) η z)).toLinearMap
                  ((√(movingEndsWeight
                      ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter] z))⁻¹ •
                      fderiv ℝ (preglueComposition q x u u' (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p (areaMeasure
                        (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])))
                      z).2.2) +
                ω.floerConformalZerothOrder (movingEndsWeight
                    ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                  (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                    (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                    (Complex.equivRealProdCLM.symm z) x Complex.I) z
                  (preglueComposition q x u u' (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight
                        ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) η z) = 0) →
            η - Q (ω.floerConformalW1pOperator
                    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p
                    (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
                    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                      (Complex.equivRealProdCLM.symm z) x 1)
                    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                      (Complex.equivRealProdCLM.symm z) x Complex.I)
                    (preglueComposition q x u u' (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator
                    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p
                    (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
                    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                      (Complex.equivRealProdCLM.symm z) x 1)
                    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                      (Complex.equivRealProdCLM.symm z) x Complex.I)
                    (preglueComposition q x u u' (R k)) ξ) →
            η = ξ := by
  have hval {a b c : ℝ} (h : a + b ≤ c) (hb : 0 ≤ b) : a ≤ c := by linarith
  have hder {a b c : ℝ} (h : a + b ≤ c) (ha : 0 ≤ a) : b ≤ c := by linarith
  have hHa₂ (e : Puncture) : ContDiff ℝ 2 (uncurry (Ha e)) := (hHa e).of_le (by norm_num)
  have hHb₂ (e : Puncture) : ContDiff ℝ 2 (uncurry (Hb e)) := (hHb e).of_le (by norm_num)
  have hux₀ := hux.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _)
  have hdux₀ := hux.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _)
  have hu'x₀ := hu'x.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _)
  have hdu'x₀ := hu'x.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _)
  -- The derivatives of `u` and `u'` are bounded in the cylindrical metric.
  obtain ⟨B, huB, hu'B⟩ :=
    exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_tendsto
      (fun e ↦ (hHa e).of_le (by norm_num)) (fun e ↦ (hHb e).of_le (by norm_num)) hx hy hy'
      (hu.of_le one_le_two) (hu'.of_le one_le_two) hκ₀ hux huy hu'x hu'y
  -- The regular pieces give uniformly bounded right inverses along the pre-glued compositions.
  obtain ⟨C₁, hQ⟩ := exists_eventually_exists_rightInverse_preglueComposition_of_exp hq hrq hr hab
    hHa hHb hHaper hHbper hJb hJa hJbT hx hxper hu hu' hκ₀ hux hu'x hJ₁ hQu hQu'
  -- The a priori estimate: the jets of `w_k - w_{R_k}` tend to zero.
  obtain ⟨hwj, hwlim⟩ := eventually_memLp_and_tendsto_eLpNorm_of_plumbed_solutions
      hq hrq hr hab hHa hHb hHaper hHbper hJb hJa hJbT hJaT hW hJbe hJae hK hKW hJbt hJat hLb hLa
      hndb hnda hx hxper hxK hy hyper hyK hy' hy'per hy'K hu hu' hκ₀ hux huy hu'x hu'y hpt hR hw hwF
      hwK hwKy hAwy hwKy' hAwy' hwu hdwu hwu' hdwu'
  exact ⟨C₁,
    ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueComposition
      hq hrq hr hab hHaper (fun e ↦ (hHa e).of_le (by norm_num)) (hHb₂ q)
      (contDiff_toContinuousLinearMap_of_eventually_contDiffOn_plumbed hq hrq hr hJ₁ hJb
        (hJbT q)).continuous hJb hJa (hJbT q) hJainf hx hxper huF hu'F hκ₀ hux₀ hdux₀ hu'x₀
        hdu'x₀ huB hu'B hp hpt (hJ₁.mono fun _ h ↦ h.continuousOn)
      ((hJ₁.and (eventually_gt_atTop 2)).mono fun _ h ↦
        ω.continuousOn_floerConformalZerothOrder_plumbedPerturbation hq hrq hr hab hHaper hHbper
          hHa₂ hHb₂ h.2 h.1) hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt
      hQ hu hu' hR (fun k ↦ (hw k).of_le (by norm_num)) hwF hwj hwlim⟩

end Regular

end TauCeti.SymplecticForm
