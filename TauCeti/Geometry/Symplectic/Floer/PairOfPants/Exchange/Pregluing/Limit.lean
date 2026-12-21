/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Convergence
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Surjectivity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.ThinNeck
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error

/-!
# Members of the input-exchange family converging to a broken configuration are glued solutions

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Its one-dimensional moduli spaces break off Floer cylinders at the output
end recentred at `c`, read in the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)`. Let `w_k` be solutions of the
Floer equation of `K_c` on `S` converging to a configuration broken there at an orbit `x` into a
Floer cylinder `v` from `x` to `x₊`, with gluing parameters `R_k → ∞`: `w_k → u` in `C¹` locally
uniformly on `S`, the translates `w_k(ψ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly,
and no energy is lost at the ends of the `w_k`, whose loops have actions tending to `A_H(x₊)` along
the recentred output end and to `A_H(y_r)` along every input end `r`. Suppose finally that `u` and
`v` converge exponentially in `C¹` to their asymptotic orbits, as Floer solutions with
nondegenerate asymptotic orbits do. This is how a sequence in a one-dimensional moduli space of the
family approaches one of its boundary points.

**The a priori estimate.** For `1 ≤ p < ∞` the orthonormal jets of the differences
`w_k - w_{R_k}`, for the maps `w_{R_k} = preglueAffineEnd c 1 ∞ x u v R_k` pre-glued at the
recentred output end, eventually lie in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, and their
`Lᵖ` norms tend to zero (in the namespace `TauCeti.SymplecticForm`,
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_tendsto`). Only the end
data enter. The exponential convergence of `u` and `v` gives the convergence of their loops at the
time `0` and in action
(`TauCeti.SymplecticForm.tendsto_comp_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le`
for the readings of `u`, and for `v`
`TauCeti.SymplecticForm.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le`).
With the convergence of the `w_k` this makes the neck and the ends of `w_k` exponentially thin,
with constants independent of `k` (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto`, for the
two input ends), and the jets then tend to zero
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd`). It is
the counterpart at the recentred output end of the estimate at a fixed end of the pair of pants,
`TauCeti.SymplecticForm.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_tendsto`.

**Surjectivity of gluing.** For Floer data `(J, K_c)` on `S` whose structures far out on the
recentred output end and on the input ends are families `J_r(t)`, the ends of the solutions `w_k`
solve the Floer equations of the end data `(J_r, H'_r)`: the member `K_c` is `H_∞(t) dt` far out
on the recentred output end
(`TauCeti.Floer.exchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm`, read through the
moved end chart by
`TauCeti.SymplecticForm.floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero_of_le`)
and the pair-of-pants datum on the input ends
(`TauCeti.Floer.exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord`, read in the end
chart by `TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_zero_of_le`). So the a
priori estimate applies, and with right inverses of the linearized operators along `w_R` bounded
uniformly in `R`, the surjectivity of gluing for the family (in the namespace
`TauCeti.SymplecticForm`,
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_exchange`)
says that the `w_k` are eventually the solutions that the gluing construction attaches to small
kernel elements.

**Regular pieces.** The uniformly bounded right inverses hold when `u` and `v` are regular: if
`D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right
inverses, then so do the linearized operators along `w_R`, with a bound independent of `R` (in the
namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd`). So members of
the input-exchange family converging to a configuration of regular pieces broken at the recentred
output end are eventually glued solutions, with no hypothesis on the operators along the pre-glued
maps (in the same namespace,
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_regular`).
Its counterpart for existence is `TauCeti.SymplecticForm.`
`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange_of_regular`.

The target is a symplectic vector space.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_tendsto`: the
  orthonormal jets of `w_k - w_{R_k}` at the recentred output end tend to zero in
  `Lᵖ(S, ρ ds dt)`.
* `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_tendsto`:
  members of the input-exchange family converging to a configuration broken at the
  recentred output end are eventually glued solutions.
* `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_regular`:
  the same for regular `u` and `v`, with the right inverses along the pre-glued maps constructed
  instead of assumed.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.ConformalSobolev ContinuousLinearMap
open TauCeti.Complex (realChart_ofReal_add_one_mul)
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Real

section EndEquation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The recentred output end of a solution of the input-exchange family solves the Floer
equation of the end data.** Let `0 ≤ c ≤ 1`, and let `H_∞` be of period one and jointly `C²`. If
the structures `J` read in the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)` of the output end recentred at `c`
are a family `J_∞(t)` beyond the height `R₁`, and `u`, `C¹` on `S = ℂ ∖ {0, 1}`, solves the Floer
equation of the member `K_c` of the family there, then beyond the height `max R₁ 2` the reading
`u ∘ ψ` solves the Floer equation of the end data `(J_∞, 0, H'_∞)`. This instantiates
`floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero_of_le` for the translation
`w ↦ c + w`, through which `K_c` is `H_∞(t) dt` there. -/
private theorem floerOperator_comp_positiveEndChart_inf_add_eq_zero_of_exchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : Periodic (H inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H inf p.2) (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0)))
      ζ = 0 := by
  -- The chart `ψ` is the positive end chart of `∞` followed by the translation `w ↦ c + 1 w`.
  have h := floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero_of_le ω
    isOpen_thricePuncturedSphereReal (c := c) one_ne_zero (T₀ := max R₁ 2)
    (fun w x hw ↦ exchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hc₀ hc₁ w x
      (le_of_max_le_right hw)) hH hHs
    (fun ζ hζ ↦ (congrArg J (realChart_ofReal_add_one_mul c _)).trans
      (hJeq ζ (le_of_max_le_left hζ)))
    hu huF hζ (mem_of_eq_of_mem (realChart_ofReal_add_one_mul c _)
      (positiveEndChart_inf_add_mem_thricePuncturedSphereReal ((abs_of_nonneg hc₀).trans_le hc₁)
        (two_pos.trans_le (le_of_max_le_right hζ))))
  rwa [Function.comp_assoc, realChart_ofReal_add_one_mul_comp_positiveEndChart] at h

end EndEquation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-- **The a priori estimate near a broken member of the input-exchange family.** Let `0 ≤ c ≤ 1`
and read the output end recentred at `c` in the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)`. Let the end data
`(J_r, H_r)`, the compact set `K`, the orbits `x`, `x₊` of `H_∞` and `y_r` of `H_r` for the input
ends `r`, and the maps `w_k` and gluing parameters `R_k → ∞` be as in
`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto` for the
two input ends: the readings of `w_k` in `ψ` and in the end charts `φ'_r` of the input ends solve
the Floer equations of the end data beyond a height `R₁`, with values there in `K`, their loops have
actions tending to `A_H(x₊)` along the recentred output end and to `A_H(y_r)` along every input end
`r`, `w_k → u` in `C¹` locally uniformly on `S`, and the translates `w_k(ψ(s + 2R_k, t))` converge
to `v` in `C¹` locally uniformly. Let `u`, `C¹` on `S`, converge exponentially in `C¹`, read in
`ψ`, to `x` and, read in `φ'_r`, to `y_r` along every input end `r`, and let `v`, `C¹` and of
period one in `t`, converge exponentially in `C¹` to `x` as `s → -∞` and to `x₊` as `s → ∞`.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}`, for the maps
`w_{R_k} = preglueAffineEnd c 1 ∞ x u v R_k` pre-glued at the recentred output end, eventually lie
in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, and their `Lᵖ` norms tend to zero. Unlike
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd`, no bound
on the necks and ends of `w_k` is assumed: it follows from the convergence and the actions at the
ends. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_tendsto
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
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H inf t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H inf t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V}
    (hy : ∀ r ≠ inf, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hyper : ∀ r ≠ inf, Periodic (y r) 1) (hyK : ∀ r ≠ inf, ∀ t, y r t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H inf t) (x t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (huy : ∀ r ≠ inf, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) -
          (snd ℝ ℝ ℝ).smulRight
            (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H inf t) (x t))‖ ≤
          C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H inf t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal) {R₁ : ℝ}
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → w k (positiveEndChart inf ζ + (c, 0)) ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J inf ζ.2 (w k (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H inf z.2)
        (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hwKE : ∀ r ≠ inf, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hwFE : ∀ r ≠ inf, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J r ζ.2 ((w k ∘ positiveEndChart r) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ positiveEndChart r) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (H inf)
      (fun t ↦ w k (positiveEndChart inf (s, t) + (c, 0)))) atTop
      (𝓝 (ω.hamiltonianAction (H inf) xp)))
    (hAwy : ∀ r ≠ inf, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H r) (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H r) (y r))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    (∀ᶠ k in l, MemLp
        (orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  -- The exponential convergence of `u` and `v` gives the convergence of their loops at `t = 0`
  -- and of their actions, along the recentred output end and along the input ends.
  have ⟨hux₀, hAux⟩ := tendsto_comp_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    ω (hH inf).continuous (φ := fun ζ ↦ positiveEndChart inf ζ + (c, 0))
    ((contDiff_positiveEndChart inf 1).add contDiff_const)
    (fun _ hζ ↦ positiveEndChart_inf_add_mem_thricePuncturedSphereReal hc hζ.1) hu hx hκ₀ hux
  have huy₀ (r : Puncture) (hr : r ≠ inf) :=
    ω.tendsto_comp_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
      (hH r).continuous (contDiff_positiveEndChart r 1)
      (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ.1) hu (hy r hr) hκ₀ (huy r hr)
  obtain ⟨-, hAvx⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    (hH inf).continuous hv hx (tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hvx
  obtain ⟨hvxp₀, hAvxp⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le (hH inf).continuous
      hv hxp (tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hvxp
  -- The neck and the ends of the `w_k` are exponentially thin; the input ends do not break.
  obtain ⟨C, κ, hκ, ρ, hρ, hwx, hwxp, hwy⟩ :=
    exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto
      (E := {r | r ≠ inf}) (fun r _ ↦ hH r) (fun r _ ↦ hHper r) hW (fun r _ ↦ hJ r)
      (fun r _ ↦ hJper r) hK hKW (fun r _ ↦ hJt r) (fun r _ ↦ hL r) (fun r _ ↦ hnd r) hx hxper
      hxK hxp hxpper hxpK hy hyper hyK hc hu hv hux₀ hAux (fun r hr ↦ (huy₀ r hr).1)
      (fun r hr ↦ (huy₀ r hr).2) hAvx hvxp₀ hAvxp hR hw hwK hwF hwKE hwFE hAwxp hAwy hwu hdwu hwv
      hdwv
  -- One constant `C'` and one rate `κ' = min κ κ₀` for the neck, the ends and the levels.
  obtain ⟨C', hC, hC₀, hC'⟩ : ∃ C', C ≤ C' ∧ C₀ ≤ C' ∧ 0 ≤ C' :=
    ⟨max (max C C₀) 0, by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  exact Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd (xp := xp)
    (y := y) (T₁ := ρ) hc₀ hc₁ hpt (lt_min hκ hκ₀) hR
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField ((hH inf).of_le (by norm_num)) hx) hxper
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
        simpa only [(hx t).deriv] using (hk s hs t ht).trans
          (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith)))
    (by filter_upwards [hwxp] with k hk s hs t ht
        simpa only [(hxp t).deriv] using (hk s hs t ht).trans
          (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith)))
    (fun r hr ↦ by
      filter_upwards [hwy r hr] with k hk s hs t ht
      simpa only [(hy r hr t).deriv] using (hk s hs t ht).trans
        (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith)))

/-- **Members of the input-exchange family converging to a broken configuration are glued
solutions.** Let `H` be period-one Hamiltonians with `H_r` jointly `C³`, let `0 ≤ c ≤ 1`, and read
the output end recentred at `c` in the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)`. Let `J` be structures on
`S` which beyond the height `R₁` are the structures `J_∞(t)` read in `ψ` and `J_r(t)` read in the
positive end chart `φ'_r` of every input end `r`. Let the end data `(J_r, H'_r)`, for the end
Hamiltonians `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`), and the compact set `K` be as in
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_tendsto`, with every
one-periodic orbit of every `H'_r` in `K` nondegenerate. Let `u` solve the Floer equation of the
member `K_c` of the input-exchange family on `S` and `v` be a Floer cylinder of the end data
`(J_∞, H'_∞)` breaking off it at the recentred output end at an orbit `x`, both `C²`, converging
exponentially in `C¹` to their asymptotic orbits `x`, `y_r` and `x`, `x₊` in `K`, and assume the
further hypotheses of
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_exchange`,
among them right inverses of the linearized operators `D_{w_R}` of `K_c` along the pre-glued maps
`w_R = preglueAffineEnd c 1 ∞ x u v R`, of norm at most `C₁` for every large `R`.

Let `w_k` be solutions of the Floer equation of `K_c` on `S`, `C³` there with values in `K` beyond
the height `R₁` of the recentred output end and of every input end, and `R_k → ∞` gluing
parameters, such that the loops of `w_k` have actions tending to `A(x₊)` along the recentred output
end and to `A(y_r)` along every input end `r`, `w_k → u` in `C¹` locally uniformly on `S`, and the
translates `w_k(ψ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly.

Then there is `r > 0`, the radius of the local surjectivity of gluing, such that for every `ε > 0`
and every large `k` the following holds for some right inverse `Q` of `D_{w_{R_k}}` of norm at most
`C₁`. The class `ξ ∈ W^{1,p}_0(S)` of the orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`,
its kernel component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer
equation of `K_c` in the orthonormal frame, and `ξ` is the only such solution of norm at most `r`
with that kernel component. For `ε ≤ r / 2`, `w_k` is thus the solution that the gluing
construction attaches to a kernel element of norm at most `r / 2`. -/
theorem
    exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_tendsto
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r, Periodic (H r) 1) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hW : IsOpen W)
    (hJe : ∀ r, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Je r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJec : Continuous (uncurry fun t y ↦ (Je inf t y).toLinearMap.toContinuousLinearMap))
    (hJeper : ∀ r, Periodic (Je r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJet : ∀ r t, ∀ y ∈ K, ω.Tames (Je r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {R₁ : ℝ} (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJeqE : ∀ r ≠ inf, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t,
      HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V}
    (hy : ∀ r ≠ inf, ∀ t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hyper : ∀ r ≠ inf, Periodic (y r) 1) (hyK : ∀ r ≠ inf, ∀ t, y r t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ r ≠ inf, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ)) {CJ : ℝ}
    {KJ LG M N : ℝ≥0} (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    (hwF : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) (w k) z =
          0)
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → w k (positiveEndChart inf ζ + (c, 0)) ∈ K)
    (hwKE : ∀ r ≠ inf, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H inf)
      (fun t ↦ w k (positiveEndChart inf (s, t) + (c, 0)))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H inf) xp)))
    (hAwy : ∀ r ≠ inf, ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction
      (positiveEndHamiltonian H r) (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v (R k))).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueAffineEnd c 1 inf x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k))
                  z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z
                (preglueAffineEnd c 1 inf x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k))
                z (1, 0) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (preglueAffineEnd c 1 inf x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k))
                    z (0, 1) +
                    ((η : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
                    z
                  (preglueAffineEnd c 1 inf x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueAffineEnd c 1 inf x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueAffineEnd c 1 inf x u v (R k)) ξ) →
            η = ξ := by
  -- Beyond the height `max R₁ 2` of the recentred output end and of the input ends, the readings
  -- of the `w_k` solve the Floer equations of the end data `(J_r, H'_r)`.
  -- On the recentred output end, `K_c` read through the translation `w ↦ c + w` is `H_∞(t) dt`.
  have hwF' (k : ι) (ζ : ℝ × ℝ) (hζ : max R₁ 2 ≤ ζ.1) :=
    (ω.floerOperator_eq_zero_iff _ _ _ _ ζ).1
      (floerOperator_comp_positiveEndChart_inf_add_eq_zero_of_exchange ω (hHper inf)
        ((hH inf).of_le (by norm_num)) hc₀ hc₁ hJeq ((hw k).of_le (by norm_num)) (hwF k) hζ)
  -- On the input ends, `K_c` is the pair-of-pants datum.
  have hwFE (r : Puncture) (hr : r ≠ inf) (k : ι) (ζ : ℝ × ℝ) (hζ : max R₁ 2 ≤ ζ.1) :=
    (ω.floerOperator_eq_zero_iff _ _ _ _ ζ).1 (floerOperator_comp_positiveEndChart_eq_zero_of_le ω
      (hHper r) ((hH r).of_le (by norm_num)) (R₁ := max R₁ 2) (fun ζ hζ ↦
        hJeqE r hr ζ (le_of_max_le_left hζ)) (fun _ _ hz ↦
        exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hr
          (two_pos.trans_le (le_of_max_le_right hz))) ((hw k).of_le (by norm_num)) (hwF k)
      (max_le hζ (le_of_max_le_right hζ)))
  -- So the orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ`.
  obtain ⟨hwj, hwlim⟩ :=
    eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_tendsto
      (fun r ↦ contDiff_uncurry_positiveEndHamiltonian (hH r))
      (fun r ↦ periodic_positiveEndHamiltonian (hHper r)) hW hJe hJeper hK hKW hJet hL hnd hc₀ hc₁
      hx hxper hxK hxp hxpper hxpK hy hyper hyK (hu.of_le one_le_two) (hv.of_le one_le_two) hvp
      hκ₀ hux huy hvx hvxp hR hw (R₁ := max R₁ 2) (fun k ζ hζ ↦ hwK k ζ (le_of_max_le_left hζ))
      hwF' (fun r hr k ζ hζ ↦ hwKE r hr k ζ (le_of_max_le_left hζ)) hwFE hAwxp hAwy hwu hdwu hwv
      hdwv p hpt
  -- The convergence of `u` and `v` splits into that of the values and of the derivatives.
  exact
   exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_exchange
    ω (hHper inf) ((hH inf).of_le (by norm_num)) hc₀ hc₁ hJec hJeq hx hxper hu huF hv hvp hvF hκ₀
    (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
    (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
    (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
    (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
    huB hvB hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ hR
    (fun k ↦ (hw k).of_le (by norm_num)) hwF hwj hwlim

/-- **Members of the input-exchange family converging to a broken configuration are glued
solutions, for regular pieces.** Under the hypotheses of
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_tendsto`,
with the structures `J` of class `C¹` on `S` and essentially bounded coefficients of the
linearized operators along `u` and `v`, suppose instead of uniformly bounded right inverses along
the pre-glued maps `w_R = preglueAffineEnd c 1 ∞ x u v R` that `u` and `v` are regular: the
linearized operators `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of `K_c` in the cylindrical metric and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` of the end data `(J_∞, H'_∞)` have bounded right inverses.

Let `w_k` be solutions of the Floer equation of `K_c` and `R_k → ∞` gluing parameters converging
to the broken configuration `(u, v)` as in that theorem. Then there are `C₁` and `r > 0` such that
for every `ε > 0` and every large `k` the following holds for some right inverse `Q` of
`D_{w_{R_k}}` of norm at most `C₁`. The class `ξ ∈ W^{1,p}_0(S)` of the orthonormal jet of
`w_k - w_{R_k}` has norm at most `ε`, its kernel component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most
`ε`, `w_{R_k} + ξ` solves the Floer equation of `K_c` in the orthonormal frame, and `ξ` is the only
such solution of norm at most `r` with that kernel component. For `ε ≤ r / 2`, `w_k` is thus the
solution that the gluing construction attaches to a kernel element of norm at most `r / 2`.

The right inverses along `w_R` are those of
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_exchange`. The
input-exchange datum is `C³` on `S` because the Hamiltonians are, so the continuity of the
zeroth-order term of the linearized operators and of the derivatives `J'` and `G'` of the data in
the target point is derived rather than assumed
(`continuousOn_fderiv_structure_and_floerConformalZerothOrder`); so is the regularity of the end
structures `J_∞(t)`, which are `J` far out on the recentred output end
(`TauCeti.Floer.contDiff_uncurry_of_eq_positiveEndChart_inf_add`). This is the
surjectivity counterpart of
`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange_of_regular`. -/
theorem
    exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_regular
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r, Periodic (H r) 1) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hW : IsOpen W)
    (hJe : ∀ r, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Je r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJeper : ∀ r, Periodic (Je r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJet : ∀ r t, ∀ y ∈ K, ω.Tames (Je r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {R₁ : ℝ} (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJeqE : ∀ r ≠ inf, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K) (hxp : ∀ t,
      HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V} (hy : ∀ r ≠ inf, ∀ t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hyper : ∀ r ≠ inf, Periodic (y r) 1) (hyK : ∀ r ≠ inf, ∀ t, y r t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ r ≠ inf, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (xp t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ₁ : ContDiffOn ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ)) {CJ : ℝ} {KJ LG M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {Qu : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je inf p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal)
    (hwF : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) (w k) z =
          0)
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → w k (positiveEndChart inf ζ + (c, 0)) ∈ K)
    (hwKE : ∀ r ≠ inf, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H inf)
      (fun t ↦ w k (positiveEndChart inf (s, t) + (c, 0)))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H inf) xp)))
    (hAwy : ∀ r ≠ inf, ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction
      (positiveEndHamiltonian H r) (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ C₁ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v (R k))).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueAffineEnd c 1 inf x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k))
                  z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z
                (preglueAffineEnd c 1 inf x u v (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k))
                z (1, 0) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (preglueAffineEnd c 1 inf x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v (R k))
                    z (0, 1) +
                    ((η : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
                    z
                  (preglueAffineEnd c 1 inf x u v (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueAffineEnd c 1 inf x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueAffineEnd c 1 inf x u v (R k)) ξ) →
            η = ξ := by
  have hH₂ (r : Puncture) : ContDiff ℝ 2 (uncurry (H r)) := (hH r).of_le (by norm_num)
  -- The regular pieces give uniformly bounded right inverses along the pre-glued maps.
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_exchange ω
      hHper hH₂ hc₀ hc₁ (hJeper inf) hJ₁ hJeq hx hxper (hu.of_le one_le_two) huF
      (hv.of_le one_le_two) hvp hvF hvBv hκ₀
      (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
      (hux.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
      (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
      (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
      hM hp.le hpt hQu hQv
  -- The input-exchange datum is `C²` on `S`, so the derivatives of the data in the target point
  -- are continuous there.
  have hK₂ (w : ℂ) := contDiffOn_uncurry_exchangePerturbation (n := 2) hHper hH₂ c w
  obtain ⟨hJ'c, hG'c⟩ := ω.continuousOn_fderiv_structure_and_floerConformalZerothOrder
    isOpen_thricePuncturedSphereReal isWeight_cylindricalWeight.continuousOn
    isWeight_cylindricalWeight.pos hJ₁ (hK₂ 1) (hK₂ Complex.I) (fun z _ ↦ hJ z) (fun z _ ↦ hG z)
  -- The end structures of the recentred output end are `J` far out, so they are `C¹` as `J` is.
  have hJinf := contDiff_uncurry_of_eq_positiveEndChart_inf_add (R₁ := max R₁ 1)
    (g := fun t y ↦ (Je inf t y).toLinearMap.toContinuousLinearMap) hJ₁ (fun _ _ ↦
      positiveEndChart_inf_add_mem_thricePuncturedSphereReal (abs_le.2 ⟨by linarith, hc₁⟩)
        (by linarith [le_max_right R₁ 1])) fun ζ hζ ↦ congrArg
    (fun A y ↦ (A y).toLinearMap.toContinuousLinearMap) (hJeq ζ ((le_max_left _ _).trans hζ))
  exact ⟨C₁,
    exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_tendsto
      ω hH hHper hc₀ hc₁ hW hJe hJinf.continuous hJeper hK hKW hJet hL hnd hJeq hJeqE hx hxper hxK
      hxp hxpper hxpK hy hyper hyK hu huF hv hvp hvF hκ₀ hux huy hvx hvxp huB hvB hp hpt
      hJ₁.continuousOn
      (ω.continuousOn_floerConformalZerothOrder isWeight_cylindricalWeight.continuousOn
        isWeight_cylindricalWeight.pos (ω.contDiffOn_uncurry_floerZerothOrder
          isOpen_thricePuncturedSphereReal hJ₁ (hK₂ 1) (hK₂ Complex.I)).continuousOn)
      hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ hR hw hwF hwK hwKE hAwxp hAwy hwu hdwu
      hwv hdwv⟩

end TauCeti.SymplecticForm
