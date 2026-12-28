/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Index
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.CauchyRiemann

/-!
# The index along the associativity family

The associativity of the pair-of-pants product compares the two compositions `(x₁ x₂) x₃` and
`x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, on spheres with three
moving input ends, with centers `c_τ = TauCeti.Floer.associativityCenter` and scales
`TauCeti.Floer.associativityScale` of plumbing factor `e^{-2πL} / 4`. The index of the linearized
Floer operator along a member of the family depends only on the end data
(`index_floerConformalSobolevOperator_associativityPerturbation_eq_of_movingEnds_data`, in the
namespace `TauCeti.SymplecticForm`, like the results below). This file computes it, first for the
quadratic model ends and then for general nondegenerate end orbits in terms of their
Conley–Zehnder indices.

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`), and put on the input end `i` the Hamiltonian
`(b_i / 2) ‖y‖²` and on the output end `(b_∞ / 2) ‖y‖²`, with every slope in `(-2π, 0)`. Beyond
`s = 2` on every end `K_τ` is the datum `TauCeti.Floer.puncturedSpherePerturbation` of the moving
input ends (`TauCeti.Floer.associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq`,
`TauCeti.Floer.associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq`), and
`K_τ` is `C²` off the centers, for `C²` neck Hamiltonians. So along a map `u` vanishing near the
ends, with almost complex structures equal to `i` there, the realization `D_u : W^{1,2}_0 → L²` of
the linearized operator of `K_τ` has index `0`, for every member `τ` and neck length `L > 4`
(`index_floerConformalSobolevOperator_associativityPerturbation_eq_zero_of_div_two_mul_norm_sq`):
this is the index of the quadratic model on spheres with moving input ends
(`index_floerConformalSobolevOperator_eq_zero_of_movingEnds_div_two_mul_norm_sq`).

For general end data, let `y i` be nondegenerate one-periodic orbits of the input Hamiltonians
`H i` and `y_∞` one of the end Hamiltonian `t ↦ -Hout(-t)` of the output end. Along a map `u` whose
ends are these orbits beyond some height, with the complex structure `i`, the operator of every
member of the family is Fredholm of index

`ind D_u = CZ(H 0, y 0) + CZ(H 1, y 1) + CZ(H 2, y 2) + CZ(-Hout(-·), y_∞) - 2n`

(`isFredholm_floerConformalSobolevOperator_associativityPerturbation_and_index_eq_sum`), the index
formula on spheres with moving input ends
(`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds`)
for three input ends. In particular the index does not depend on the member `τ`, and it vanishes
exactly when `CZ(y 0) + CZ(y 1) + CZ(y 2) + CZ(y_∞) = 2n`. The same formula holds along maps that
solve the Floer equation of the family far out on the ends and converge there to the orbits, with
slice defects tending to zero, as solutions of the family do
(`isFredholm_floerConformalSobolevOperator_associativityPerturbation_and_index_eq_sum_of_tendsto`,
from `isFredholm_floerConformalSobolevOperator_and_index_eq_sum_of_movingEnds_of_tendsto`). In
particular it holds along maps converging to the orbits in `C¹` at an exponential rate, as Floer
solutions at nondegenerate orbits do
(`isFredholm_floerConformalSobolevOperator_associativityPerturbation_and_index_eq_sum_of_exp`).

The equations of transversality and gluing along the family are solved on `W^{1,p}` with `p > 2`,
whose sections are continuous. There, for `2 ≤ p < ∞`, the operator is Fredholm with the same index
(`isFredholm_floerConformalW1pOperator_associativityPerturbation_and_index_eq_sum_of_tendsto`),
since the index does not depend on the exponent
(`isFredholm_floerConformalW1pOperator_and_index_eq_of_movingEnds`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and the associativity of
  the product through families of four-punctured spheres.
-/

public section

noncomputable section

open Complex Real Function Set Filter
open scoped Topology NNReal ENNReal Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The index along the associativity family with the quadratic model ends is zero.** Let `F` be
a finite-dimensional complex inner product space with the symplectic form `ω = Im ⟪·, ·⟫`, and let
the associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` have the
input Hamiltonians `H i = (b_i / 2) ‖y‖²` and the output Hamiltonian `Hout = (b_∞ / 2) ‖y‖²`, with
`-2π < b_i < 0` and `-2π < b_∞ < 0`, jointly `C²` period-one neck Hamiltonians `G`, `G'` and neck
length `L > 4`. Let `J` be `ω`-tame almost complex structures on the plane, `C¹` along a map `u`
and `ω`-compatible along it off the centers `c_τ`, equal to the complex structure `i` beyond `s = 2`
on every end, and let `u` be `C¹` off the centers and vanish near every point beyond `s = 2` of
every end. Then the realization `D_u : W^{1,2}_0 → L²` of the linearized Floer operator of `K_τ`
with `J` along `u`, for the weight `TauCeti.Floer.movingEndsWeight c_τ`, has index `0`. -/
theorem index_floerConformalSobolevOperator_associativityPerturbation_eq_zero_of_div_two_mul_norm_sq
    {b : Fin 3 → ℝ} {bout : ℝ} (hb₀ : ∀ i, -(2 * π) < b i) (hb : ∀ i, b i < 0)
    (hbout₀ : -(2 * π) < bout) (hbout : bout < 0) {G G' : ℝ → F → ℝ} (hG : Periodic G 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {L : ℝ} (hL : 4 < L) (τ : ℝ) {J : ℝ × ℝ → F → AlmostComplexStructure F} {u : ℝ × ℝ → F}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJc : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J (positiveEndChart inf ζ) = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hu : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 1 u z)
    (hur : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      u =ᶠ[𝓝 (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)]
        fun _ ↦ 0)
    (hurout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → u =ᶠ[𝓝 (positiveEndChart inf ζ)] fun _ ↦ 0) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) G G' L τ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) G G' L τ (equivRealProdCLM.symm z) x I) u).index = 0 := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  have hHs (k : ℝ) : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ k / 2 * ‖y‖ ^ 2) :=
    contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun _ : ℝ ↦ k) contDiff_const
  have hK (v : ℂ) {z : ℝ × ℝ} (hz : ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) :=
    contDiffAt_uncurry_associativityPerturbation (n := 2) (H := fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
      (Hout := fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (fun _ _ ↦ rfl) (fun i ↦ hHs (b i)) (fun _ ↦ rfl)
      (hHs bout) hG hGs hG' hG's hL hz (u z) v
  -- Beyond `s = 2` on every end the family is the datum of the moving input ends.
  exact index_floerConformalSobolevOperator_eq_zero_of_movingEnds_div_two_mul_norm_sq ha hsep hout
    hb₀ hb hbout₀ hbout hJ hJt hJc hJeq hJout hu hur hurout (fun _ hz ↦ hK 1 hz)
    (fun _ hz ↦ hK I hz)
    (fun i _ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith)
      (fun _ _ ↦ rfl) i (by linarith))
    (fun _ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) (fun _ ↦ rfl) (by linarith))

/-- **The index along the associativity family.** Let `F` be a finite-dimensional complex inner
product space of complex dimension `n`, with the symplectic form `ω = Im ⟪·, ·⟫`, and let the
associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` have `C³`
period-one input Hamiltonians `H i` and output Hamiltonian `Hout`, jointly `C²` period-one neck
Hamiltonians `G`, `G'` and neck length `L > 4`. Let `y i` be a nondegenerate one-periodic orbit of
`H i` and `y_∞` one of the end Hamiltonian `t ↦ -Hout(-t)` of the output end, with globally
Lipschitz vector fields. Let `u` be `C¹` off the centers `c_τ` and, beyond a height `R` on every
end, equal to its orbit. Then the realization `D_u : W^{1,2}_0 → L²` of the linearized Floer
operator of `K_τ` with the complex structure `i` along `u`, for the weight
`TauCeti.Floer.movingEndsWeight c_τ`, is Fredholm of index
`CZ(H 0, y 0) + CZ(H 1, y 1) + CZ(H 2, y 2) + CZ(-Hout(-·), y_∞) - 2n`. -/
theorem isFredholm_floerConformalSobolevOperator_associativityPerturbation_and_index_eq_sum
    {H : Fin 3 → ℝ → F → ℝ} (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i)))
    {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : Fin 3 → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hyp : ∀ i, Periodic (y i) 1)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    {G G' : ℝ → F → ℝ} (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G')) {L : ℝ} (hL : 4 < L) (τ : ℝ)
    {u : ℝ × ℝ → F}
    (hu : ContDiffOn ℝ 1 u
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {R : ℝ}
    (hur : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        y i ζ.2)
    (hurout : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = yout ζ.2) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I)
      u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I)
      u).index : ℝ) =
      ∑ i, (imInnerSymplecticForm F).orbitConleyZehnderIndex ((hHs i).of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
          (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) -
        2 * Module.finrank ℂ F := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  have hHs₂ (i : Fin 3) : ContDiff ℝ 2 (uncurry (H i)) := (hHs i).of_le (by norm_num)
  have hK (v : ℂ) {z : ℝ × ℝ} (hz : ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) :=
    contDiffAt_uncurry_associativityPerturbation (n := 2) hH hHs₂ hHout (hHouts.of_le (by norm_num))
      hG hGs hG' hG's hL hz (u z) v
  -- Beyond the height `max R 1` on every end the family is the datum of the moving input ends.
  have h :=
    isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds
    ha hsep hout hH hHs hX hy hyp hnd hHout hHouts hXout hyout hyoutp hndout hu (R := max R 1)
    (fun i ζ hζ ↦ hur i ζ ((le_max_left R 1).trans_lt hζ))
    (fun ζ hζ ↦ hurout ζ ((le_max_left R 1).trans_lt hζ)) (fun _ hz ↦ hK 1 hz)
    (fun _ hz ↦ hK I hz)
    (fun i _ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      i (by linarith [le_max_right R 1]))
    (fun _ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith [le_max_right R 1]))
  rw [Fintype.card_fin] at h
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- **The index along the associativity family, for ends converging to the orbits.** Let `F`,
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `y i` and `y_∞` be as in
`isFredholm_floerConformalSobolevOperator_associativityPerturbation_and_index_eq_sum`. Let `u` be
`C¹` off the centers `c_τ`, solve the Floer equation of `K_τ` with the complex structure `i`
beyond a height `R` on every end, read in the chart `ψ_i = realChart (z ↦ c_τ i + a_τ i φ₀(z))` of
the input end `i` and in the positive end chart `φ'_∞` of the output end, and have loops converging
uniformly to the orbits, with slice defects tending uniformly to zero. Then the realization
`D_u : W^{1,2}_0 → L²` of the linearized Floer operator of `K_τ` with the complex structure `i`
along `u` is Fredholm of index
`CZ(H 0, y 0) + CZ(H 1, y 1) + CZ(H 2, y 2) + CZ(-Hout(-·), y_∞) - 2n`. -/
theorem
    isFredholm_floerConformalSobolevOperator_associativityPerturbation_and_index_eq_sum_of_tendsto
    {H : Fin 3 → ℝ → F → ℝ} (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i)))
    {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : Fin 3 → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hyp : ∀ i, Periodic (y i) 1)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    {G G' : ℝ → F → ℝ} (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G')) {L : ℝ} (hL : 4 < L) (τ : ℝ)
    {u : ℝ × ℝ → F}
    (hu : ContDiffOn ℝ 1 u
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {R : ℝ}
    (hF : ∀ i (ζ : ℝ × ℝ), R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I) u
        (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
        ℝ × ℝ →ₗ[ℝ] F))
    (hFout : ∀ ζ : ℝ × ℝ, R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I) u
        (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t)))
      (y i) atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
      0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) yout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ -Hout (-t) y)
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I)
      u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I)
      u).index : ℝ) =
      ∑ i, (imInnerSymplecticForm F).orbitConleyZehnderIndex ((hHs i).of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
          (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) -
        2 * Module.finrank ℂ F := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  have hHs₂ (i : Fin 3) : ContDiff ℝ 2 (uncurry (H i)) := (hHs i).of_le (by norm_num)
  have hK (v : ℂ) {z : ℝ × ℝ} (hz : ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) :=
    contDiffAt_uncurry_associativityPerturbation (n := 2) hH hHs₂ hHout (hHouts.of_le (by norm_num))
      hG hGs hG' hG's hL hz (u z) v
  -- Beyond the height `max R 1` on every end the family is the datum of the moving input ends.
  have h := isFredholm_floerConformalSobolevOperator_and_index_eq_sum_of_movingEnds_of_tendsto
    ha hsep hout hH hHs hX hy hyp hnd hHout hHouts hXout hyout hyoutp hndout hu (R := max R 1)
    (fun _ hz ↦ hK 1 hz) (fun _ hz ↦ hK I hz)
    (fun i _ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      i (by linarith [le_max_right R 1]))
    (fun _ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith [le_max_right R 1]))
    (fun i ζ hζ ↦ hF i ζ ((le_max_left R 1).trans_lt hζ))
    (fun ζ hζ ↦ hFout ζ ((le_max_left R 1).trans_lt hζ)) hux hδ huxout hδout
  rw [Fintype.card_fin] at h
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- **The index along the associativity family, for ends converging exponentially.** Let `F`,
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `y i`, `y_∞` and `u` be as in
`isFredholm_floerConformalSobolevOperator_associativityPerturbation_and_index_eq_sum_of_tendsto`,
except that instead of the uniform convergence of the loops and slice defects, `u` converges to the
orbits in `C¹` at an exponential rate: `‖u(ψ_i(s, t)) - y_i(t)‖` and the distance from
`d(u ∘ ψ_i)(s, t)` to `(σ, τ') ↦ τ' X_{H i t}(y_i(t))` are at most `C_i e^{-κ_i s}` on
`t ∈ [0, 1]` for all large `s`, in the chart `ψ_i = realChart (z ↦ c_τ i + a_τ i φ₀(z))` of the
input end `i`, and likewise on the output end, read in the positive end chart `φ'_∞`, with the end
Hamiltonian `t ↦ -Hout(-t)`. Then the realization `D_u : W^{1,2}_0 → L²` of the linearized Floer
operator of `K_τ` with the complex structure `i` along `u` is Fredholm of index
`CZ(H 0, y 0) + CZ(H 1, y 1) + CZ(H 2, y 2) + CZ(-Hout(-·), y_∞) - 2n`. -/
theorem
    isFredholm_floerConformalSobolevOperator_associativityPerturbation_and_index_eq_sum_of_exp
    {H : Fin 3 → ℝ → F → ℝ} (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i)))
    {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : Fin 3 → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hyp : ∀ i, Periodic (y i) 1)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    {G G' : ℝ → F → ℝ} (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G')) {L : ℝ} (hL : 4 < L) (τ : ℝ)
    {u : ℝ × ℝ → F}
    (hu : ContDiffOn ℝ 1 u
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {R : ℝ}
    (hF : ∀ i (ζ : ℝ × ℝ), R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I) u
        (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
        ℝ × ℝ →ₗ[ℝ] F))
    (hFout : ∀ ζ : ℝ × ℝ, R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I) u
        (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] F))
    {C κ : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hux : ∀ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t) - y i t‖ ≤ C i * Real.exp (-(κ i * s)))
    (hdux : ∀ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          ((imInnerSymplecticForm F).hamiltonianVectorField (H i t) (y i t))‖ ≤
        C i * Real.exp (-(κ i * s)))
    {Cout κout : ℝ} (hκout : 0 < κout)
    (huxout : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - yout t‖ ≤ Cout * Real.exp (-(κout * s)))
    (hduxout : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t))‖ ≤
        Cout * Real.exp (-(κout * s))) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I)
      u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I)
      u).index : ℝ) =
      ∑ i, (imInnerSymplecticForm F).orbitConleyZehnderIndex ((hHs i).of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
          (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) -
        2 * Module.finrank ℂ F := by
  -- Exponential convergence makes the loops converge uniformly, with slice defects tending to
  -- zero, on every end.
  have hend (i : Fin 3) := tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le
    ((imInnerSymplecticForm F).contDiff_hamiltonianVectorField_uncurry (n := 1)
      ((hHs i).of_le (by norm_num))).continuous
    (hy i) (tendsto_const_mul_exp_neg_mul_atTop (C i) (hκ i)) (hux i) (hdux i)
  have hendout := tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le
    ((imInnerSymplecticForm F).contDiff_hamiltonianVectorField_uncurry (n := 1)
      (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))).continuous
    hyout (tendsto_const_mul_exp_neg_mul_atTop Cout hκout) huxout hduxout
  exact
    isFredholm_floerConformalSobolevOperator_associativityPerturbation_and_index_eq_sum_of_tendsto
      hH hHs hX hy hyp hnd hHout hHouts hXout hyout hyoutp hndout hG hGs hG' hG's hL τ hu hF hFout
      (fun i ↦ (hend i).1) (fun i ↦ (hend i).2) hendout.1 hendout.2

/-- **The index along the associativity family on `W^{1,p}`.** Let `F`,
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `y i`, `y_∞` and `u` be as in
`isFredholm_floerConformalSobolevOperator_associativityPerturbation_and_index_eq_sum_of_tendsto`:
`u` solves the Floer equation of `K_τ` with the complex structure `i` far out on every end, and its
loops converge uniformly to the orbits, with slice defects tending uniformly to zero. Then for
`2 ≤ p < ∞` the realization `D_u : W^{1,p}_0 → Lᵖ` of the linearized Floer operator of `K_τ` with
the complex structure `i` along `u`, for the norms of the cylindrical metric of the member `τ`, is
Fredholm of index `CZ(H 0, y 0) + CZ(H 1, y 1) + CZ(H 2, y 2) + CZ(-Hout(-·), y_∞) - 2n`. -/
theorem isFredholm_floerConformalW1pOperator_associativityPerturbation_and_index_eq_sum_of_tendsto
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {H : Fin 3 → ℝ → F → ℝ} (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i)))
    {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : Fin 3 → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hyp : ∀ i, Periodic (y i) 1)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    {Hout : ℝ → F → ℝ} (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    {G G' : ℝ → F → ℝ} (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G')) {L : ℝ} (hL : 4 < L) (τ : ℝ)
    {u : ℝ × ℝ → F}
    (hu : ContDiffOn ℝ 1 u
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {R : ℝ}
    (hF : ∀ i (ζ : ℝ × ℝ), R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I) u
        (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
        ℝ × ℝ →ₗ[ℝ] F))
    (hFout : ∀ ζ : ℝ × ℝ, R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I) u
        (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t)))
      (y i) atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
      0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) yout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ -Hout (-t) y)
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) :
    ((imInnerSymplecticForm F).floerConformalW1pOperator
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I)
      u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalW1pOperator
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x I)
      u).index : ℝ) =
      ∑ i, (imInnerSymplecticForm F).orbitConleyZehnderIndex ((hHs i).of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
          (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) -
        2 * Module.finrank ℂ F := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  have hHs₂ (i : Fin 3) : ContDiff ℝ 2 (uncurry (H i)) := (hHs i).of_le (by norm_num)
  have hHouts₂ : ContDiff ℝ 2 (uncurry Hout) := hHouts.of_le (by norm_num)
  have hyc (i : Fin 3) : Continuous (y i) :=
    continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt
  have hyoutc : Continuous yout := continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt
  have hK (v : ℂ) {z : ℝ × ℝ} (hz : ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) :=
    contDiffAt_uncurry_associativityPerturbation (n := 2) hH hHs₂ hHout hHouts₂ hG hGs hG' hG's hL
      hz (u z) v
  -- Beyond the height `max R 1` on every end the family is the datum of the moving input ends, so
  -- the coefficient field is a Cauchy–Riemann field of the constant structure `i`.
  have hM := (imInnerSymplecticForm F).isCauchyRiemannField_floerConformalJetCoeff_of_movingEnds hH
    hHs₂ hHout hHouts₂ ha hsep hout (fun i ↦ (hyc i).continuousOn)
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    hyoutc.continuousOn (Jout := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    contDiff_const (R₁ := max R 1) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun i _ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      i (by linarith [le_max_right R 1]))
    (fun _ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith [le_max_right R 1]))
    (fun _ _ ↦ contDiffAt_const) (fun _ hz ↦ hK 1 hz) (fun _ hz ↦ hK I hz)
    (fun _ hz ↦ hu.contDiffAt ((isOpen_movingEndsDomain _).mem_nhds hz))
    (fun i ζ hζ ↦ hF i ζ ((le_max_left R 1).trans_lt hζ))
    (fun ζ hζ ↦ hFout ζ ((le_max_left R 1).trans_lt hζ)) hux hδ huxout hδout
  obtain ⟨hD, hind⟩ :=
    isFredholm_floerConformalSobolevOperator_associativityPerturbation_and_index_eq_sum_of_tendsto
      hH hHs hX hy hyp hnd hHout hHouts hXout hyout hyoutp hndout hG hGs hG' hG's hL τ hu hF hFout
      hux hδ huxout hδout
  obtain ⟨hDp, hindp⟩ :=
    (imInnerSymplecticForm F).isFredholm_floerConformalW1pOperator_and_index_eq_of_movingEnds hM hp
      hpt hD
  exact ⟨hDp, by rw [hindp, hind]⟩

end TauCeti.SymplecticForm
