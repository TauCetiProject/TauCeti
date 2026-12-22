/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.InputEnd
import TauCeti.Analysis.Complex.EquivRealProd

/-!
# Members of the associativity family converging to a broken configuration are glued solutions

Associativity of the pair-of-pants product counts the members of the associativity family
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, which live on spheres with three
input ends at the moving punctures `c_i = associativityCenter f τ i`, of complex scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`, on the plane `U` minus the centers with the cylindrical weight
`ρ = TauCeti.Floer.movingEndsWeight c`. Its one-dimensional moduli spaces break off Floer
cylinders at the output end and at the three input ends. Let `u` solve the Floer equation of
`K_τ` on `U`, let `v` be a Floer cylinder breaking off at one of these ends, and let `w_R` be the
map pre-glued at that end:

* at the output end, `w_R = preglueEnd ∞ x u v R`, as in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Gluing`;
* at the input end `i`, `w_R = preglueAffineEnd c_i a_i 0 x u v R`, as in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.InputEnd`.

Given right inverses of the linearized operators `D_{w_R} : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)`,
`2 < p < ∞`, of norm bounded independently of `R`, the solutions of the Floer equation of `K_τ`
near `w_R` form a graph over the kernel of `D_{w_R}`, uniformly in `R`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.GluedSolution`). This
file proves, at each of the four ends, that a sequence of solutions of `K_τ` converging to the
broken configuration in `W^{1,p}` enters that graph: it is eventually in the image of the gluing
construction.

Let `w_k` be maps of class `C²` on `U` solving the Floer equation of `K_τ` there, and `R_k → ∞`
gluing parameters such that the orthonormal jets of the differences `w_k - w_{R_k}` eventually lie
in `Lᵖ(U, ρ ds dt)`, with `Lᵖ` norms tending to zero. Then for every `ε > 0` and every large `k`,
the class `ξ_k ∈ W^{1,p}_0(U)` of the jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel
component has norm at most `ε`, and `ξ_k` is the only solution of the Floer equation of `K_τ`
around `w_{R_k}` in the ball of the local surjectivity theorem with that kernel component. So, for
`ε` at most half that radius, `w_k` is the solution which the gluing construction attaches to a
small kernel element.

This is the statement for families of approximate solutions on an open set with finite complement
(`TauCeti.SymplecticForm.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub`)
applied on `U` (`TauCeti.finite_compl_setOf_forall_equivRealProdCLM_symm_ne`), whose cylindrical
weight has bounded geometry (`TauCeti.Floer.hasBoundedGeometry_movingEndsWeight`) and on which
every `C²` map with an `Lᵖ` orthonormal jet has the class of that jet in `W^{1,p}_0(U)`
(`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_movingEnds`), to the maps `w_R`. These are of class
`C²` on `U` for `R ≥ 1` (`TauCeti.Floer.contDiffOn_preglueEnd_inf`,
`TauCeti.Floer.contDiffOn_preglueAffineEnd`), and their `t`-derivatives in the cylindrical metric
and their defects for `K_τ` are bounded as the Newton iteration needs, uniformly in `R` (in the
namespace `TauCeti.SymplecticForm`,
`eventually_continuousOn_and_exists_le_preglueEnd_of_associativity` and
`eventually_continuousOn_and_exists_le_preglueAffineEnd_of_associativity`). They are the
counterparts for the associativity family of the statement at the recentred output end of the
input-exchange family in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Surjectivity`.

The convergence of the jets of `w_k - w_{R_k}` in `Lᵖ(U, ρ ds dt)` is a hypothesis; it does not
involve the Floer data. The uniformly bounded right inverses on `W^{1,p}_0(U)` are a hypothesis as
well; at the output end, for regular pieces `u` and `v`, they are
`TauCeti.SymplecticForm.`
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_associativity`.
The target is a symplectic vector space.

## Main results

* `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_associativity`:
  members of the associativity family converging in `W^{1,p}` to a configuration broken at the
  output end are eventually glued solutions.
* `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_`
  `associativity`: the same at an input end.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of the gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jout Ji : ℝ → V → AlmostComplexStructure V}
  {R₁ : ℝ}

/-! ### The output end -/

section OutputEnd

variable (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (hHout : Periodic Hout 1)
  (hHouts : ContDiff ℝ 2 (uncurry Hout))
  (hJout : Continuous (uncurry fun t y ↦ (Jout t y).toLinearMap.toContinuousLinearMap))
  (hJoutq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
  {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
  (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
  (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
  (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u z = 0)
  (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
  (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
  {C κ : ℝ} (hκ : 0 < κ)
  (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
  (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (-(κ * s)))
  (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
  (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (κ * s))
  {B : ℝ} (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
    ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
      fderiv ℝ u z‖ ≤ B)
  (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)

include hL hHout hHouts hJout hJoutq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V}
  (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
  (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder
    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)))
    ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
  (hJ'c : ContinuousOn (uncurry J') ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
  (hG'c : ContinuousOn (uncurry G'') ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
  {CJ : ℝ} {K M N P : ℝ≥0}
  (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
  (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
  (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith N (J' z))
  (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I) z)
    (G'' z y) y)
  (hG'K : ∀ z y, ‖G'' z y‖ ≤ M) (hG'L : ∀ z, LipschitzWith P (G'' z))
  (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)) y)
  (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
      Complex.I)) y)
  {C₁ : ℝ}
  (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ i,
        Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
      W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
    (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      (preglueEnd inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)

include hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

/-- **Members of the associativity family converging to a configuration broken at the output end
are glued solutions.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_preglueEnd_add_sub_apply_eq_of_associativity`, with
`u` and `v` of class `C²`, let `w_k` be maps of class `C²` on the plane `U` minus the centers
solving the Floer equation of the member `τ` of the associativity family there, and `R_k → ∞`
gluing parameters such that the orthonormal jets of `w_k - w_{R_k}`, for the maps
`w_{R_k} = preglueEnd ∞ x u v R_k` pre-glued at the output end, eventually lie in
`Lᵖ(U, ρ ds dt)` for the cylindrical weight `ρ`, with `Lᵖ` norms tending to zero.

Then there is `r > 0`, the radius of the local surjectivity of gluing, such that for every `ε > 0`
and every large `k` the following holds for some right inverse `Q` of the linearized operator
`D_{w_{R_k}}` of the member `τ`, of norm at most `C₁`. The class `ξ ∈ W^{1,p}_0(U)` of the
orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation of the member
`τ` in the orthonormal frame, and `ξ` is the only such solution of norm at most `r` with that kernel
component. For `ε ≤ r / 2`, `w_k` is thus the solution that the gluing construction attaches to a
kernel element of norm at most `r / 2`. -/
theorem
exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_associativity
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 2 (w k) {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hwF : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (w k) z = 0)
    (hwj : ∀ᶠ k in l, MemLp
      (orthonormalJet (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (w k - preglueEnd inf x u v (R k))) p
      (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
    (hwlim : Tendsto (fun k ↦ eLpNorm
      (orthonormalJet (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (w k - preglueEnd inf x u v (R k))) p
      (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) l (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
          W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
        (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              y Complex.I)
            (preglueEnd inf x u v (R k))).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
          (ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
              Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
              =ᵐ[areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))]
            orthonormalJet
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (w k - preglueEnd inf x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i,
                Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd inf x u v (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
            (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                  fderiv ℝ (preglueEnd inf x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                  (movingEndsWeight
                    (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1 +
              (J z (preglueEnd inf x u v (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z)).toLinearMap
                ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
                    z))⁻¹ • fderiv ℝ (preglueEnd inf x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                    (movingEndsWeight
                      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.2) +
              ω.floerConformalZerothOrder
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd inf x u v (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z) = 0) ∧
          ∀ η : W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
            ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
              (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                    fderiv ℝ (preglueEnd inf x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                    (movingEndsWeight
                      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1 +
                (J z (preglueEnd inf x u v (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z)).toLinearMap
                  ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
                      z))⁻¹ • fderiv ℝ (preglueEnd inf x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                      Complex.equivRealProdCLM.symm z ≠
                        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                      (movingEndsWeight
                        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.2) +
                ω.floerConformalZerothOrder
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z) y Complex.I) z
                  (preglueEnd inf x u v (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z) = 0) →
            η - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueEnd inf x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueEnd inf x u v (R k)) ξ) →
            η = ξ := by
  -- The uniform inputs of the Newton iteration along `w_R`.
  obtain ⟨-, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueEnd_of_associativity ω hL τ hHout hHouts hJout
      hJoutq hx hxp (hu.of_le one_le_two) huF (hv.of_le one_le_two) hvp hvF hκ hux hdux hvx hdvx
      huB hvB p
  -- The orbit `x` and hence the maps `w_R` are of class `C²`.
  have hx₂ : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
    (H := fun t y ↦ -Hout (-t) y) ((hHouts.comp (contDiff_fst.neg.prodMk contDiff_snd)).neg) hx
  exact ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub
    (Ks := fun _ z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (Kt := fun _ z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
    (G' := fun _ ↦ G'') (w := preglueEnd inf x u v)
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hp hpt (fun _ ↦ toLp_orthonormalJet_mem_W1p_movingEnds hpt) hκ
    ((eventually_ge_atTop 1).mono fun _ hR1 ↦ contDiffOn_preglueEnd_inf hx₂ hxp hv hvp hR1
      (isWeight_movingEndsWeight _).isOpen hu)
    hB' hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ hR hw hwF hwj hwlim

end OutputEnd

/-! ### The input ends -/

section InputEnd

variable (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (i : Fin 3) (hH : Periodic (H i) 1)
  (hHs : ContDiff ℝ 2 (uncurry (H i)))
  (hJi : Continuous (uncurry fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap))
  (hJiq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
    J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) = Ji ζ.2)
  {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
  (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
  (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
  (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u z = 0)
  (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
  (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
  {C κ : ℝ} (hκ : 0 < κ)
  (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) (s, t)) - x t‖ ≤
        C * exp (-(κ * s)))
  (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) -
      (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤ C * exp (-(κ * s)))
  (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
  (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
      C * exp (κ * s))
  {B : ℝ} (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
    ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
      fderiv ℝ u z‖ ≤ B)
  (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)

include hL hH hHs hJi hJiq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V}
  (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
  (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder
    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)))
    ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
  (hJ'c : ContinuousOn (uncurry J') ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
  (hG'c : ContinuousOn (uncurry G'') ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
  {CJ : ℝ} {K M N P : ℝ≥0}
  (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
  (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
  (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith N (J' z))
  (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I) z)
    (G'' z y) y)
  (hG'K : ∀ z y, ‖G'' z y‖ ≤ M) (hG'L : ∀ z, LipschitzWith P (G'' z))
  (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)) y)
  (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
      Complex.I)) y)
  {C₁ : ℝ}
  (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ j,
        Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
      W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
    (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)

include hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

/-- **Members of the associativity family converging to a configuration broken at an input end
are glued solutions.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_preglueAffineEnd_add_sub_apply_eq_of_associativity`,
with `u` and `v` of class `C²`, let `w_k` be maps of class `C²` on the plane `U` minus the centers
solving the Floer equation of the member `τ` of the associativity family there, and `R_k → ∞`
gluing parameters such that the orthonormal jets of `w_k - w_{R_k}`, for the maps
`w_{R_k} = preglueAffineEnd c_i a_i 0 x u v R_k` pre-glued at the input end `i`, eventually lie in
`Lᵖ(U, ρ ds dt)` for the cylindrical weight `ρ`, with `Lᵖ` norms tending to zero.

Then there is `r > 0`, the radius of the local surjectivity of gluing, such that for every `ε > 0`
and every large `k` the following holds for some right inverse `Q` of the linearized operator
`D_{w_{R_k}}` of the member `τ`, of norm at most `C₁`. The class `ξ ∈ W^{1,p}_0(U)` of the
orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation of the member
`τ` in the orthonormal frame, and `ξ` is the only such solution of norm at most `r` with that kernel
component. For `ε ≤ r / 2`, `w_k` is thus the solution that the gluing construction attaches to a
kernel element of norm at most `r / 2`. -/
theorem
exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_associativity
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 2 (w k) {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hwF : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (w k) z = 0)
    (hwj : ∀ᶠ k in l, MemLp
      (orthonormalJet (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (w k - preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k))) p
      (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
    (hwlim : Tendsto (fun k ↦ eLpNorm
      (orthonormalJet (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (w k - preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k))) p
      (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) l (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
          W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
        (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              y Complex.I)
            (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k))).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
          (ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
              Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
              =ᵐ[areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))]
            orthonormalJet
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (w k - preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j,
                Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) ξ)‖ ≤
            ε ∧
          (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
            (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                  fderiv ℝ (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                      zero x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                  (movingEndsWeight
                    (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1 +
              (J z (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z)).toLinearMap
                ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
                    z))⁻¹ •
                      fderiv ℝ
                        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                          zero x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                    (movingEndsWeight
                      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.2) +
              ω.floerConformalZerothOrder
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z) = 0) ∧
          ∀ η : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
            ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
              (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                    fderiv ℝ
                      (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                        zero x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                    (movingEndsWeight
                      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1 +
                (J z (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z)).toLinearMap
                  ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
                      z))⁻¹ •
                        fderiv ℝ
                          (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                            zero x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                      Complex.equivRealProdCLM.symm z ≠
                        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                      (movingEndsWeight
                        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.2) +
                ω.floerConformalZerothOrder
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z) y Complex.I) z
                  (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z) = 0) →
            η - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) ξ) →
            η = ξ := by
  -- The uniform inputs of the Newton iteration along `w_R`.
  obtain ⟨-, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueAffineEnd_of_associativity ω hL τ i hH hHs hJi
      hJiq hx hxp (hu.of_le one_le_two) huF (hv.of_le one_le_two) hvp hvF hκ hux hdux hvx hdvx
      huB hvB p
  -- The orbit `x` and hence the maps `w_R` are of class `C²`.
  obtain ⟨ha, -, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hx₂ : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hHs hx
  exact ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub
    (Ks := fun _ z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (Kt := fun _ z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
    (G' := fun _ ↦ G'')
    (w := preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v)
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hp hpt (fun _ ↦ toLp_orthonormalJet_mem_W1p_movingEnds hpt) hκ
    ((eventually_ge_atTop 1).mono fun _ hR1 ↦ contDiffOn_preglueAffineEnd (ha i) hx₂ hxp hv hvp
      hR1 (isWeight_movingEndsWeight _).isOpen
      (fun _ hz ↦ by simpa only [endCenter_zero, mul_zero, add_zero] using hz i) hu)
    hB' hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ hR hw hwF hwj hwlim

end InputEnd

end TauCeti.SymplecticForm
