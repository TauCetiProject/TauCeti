/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.InputContinuation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.OutputContinuation
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.LocalPerturbation
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Asymptotic

/-!
# The index on spheres with moving input ends in terms of the Conley–Zehnder indices of its ends

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`). A sphere with moving input ends
has input ends with centers `c i` and nonzero scales `a i`, indexed by a finite type `ι`, and an
output end at `∞`; it is the plane minus the centers, `U = ℂ ∖ {c i}`, with the Hamiltonian
perturbation `TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. The members of the
associativity family of the pair-of-pants product are Floer data on such spheres, with three input
ends. As for the Fredholm theory of these spheres, the input discs `‖w - c i‖ < ‖a i‖ / 2` are
taken pairwise disjoint and inside the disc `‖w‖ ≤ 2 exp (2π)`.

Let `y i` be nondegenerate one-periodic orbits of the input Hamiltonians `H i`, and `y_∞` a
nondegenerate one-periodic orbit of the end Hamiltonian `t ↦ -Hout(-t)` of the output end, read in
its positive end chart `φ'_∞`. This file proves that the realization
`D_u : W^{1,2}_0(U, F) → L²(U, F)` (`TauCeti.SymplecticForm.floerConformalSobolevOperator`, for the
weight `TauCeti.Floer.movingEndsWeight c`) of the linearized Floer operator along a map `u` whose
ends are the orbits, with the complex structure `i` and a perturbation that is
`puncturedSpherePerturbation c a H Hout` beyond some height `R` on every end, is Fredholm of index

`ind D_u = ∑ i, CZ(H i, y i) + CZ(-Hout(-·), y_∞) - (|ι| - 1) n`

(`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds`,
in the namespace `TauCeti.SymplecticForm`), for the Conley–Zehnder indices
`TauCeti.SymplecticForm.orbitConleyZehnderIndex` of the end orbits. Here `|ι| - 1` is minus the
Euler characteristic of the sphere with `|ι| + 1` punctures; for the two inputs of the pair of
pants this is the formula
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub` of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder`, and for the three inputs of the
associativity family the correction is `-2n`.

**Changing the ends one at a time.** Start from the quadratic model, the Hamiltonians
`(-π / 2) ‖y‖²` on every end, along the constant map `0`: its operator is Fredholm of index `0`
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq`), and
the origin has Conley–Zehnder index `n` as an orbit of an input Hamiltonian and `-n` as an orbit of
the output end Hamiltonian `(π / 2) ‖y‖²`
(`TauCeti.orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo`). Changing the output Hamiltonian to
`Hout`, and then the input Hamiltonians to `H i` one at a time, adds at each step the difference
of the Conley–Zehnder indices of the new and the old end orbit
(`exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_inf_eq`,
`exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_some_eq`, in the
namespace `TauCeti.SymplecticForm`). Each step only changes the map on its own end, beyond the
height `1`, and beyond that height the ends are disjoint
(`TauCeti.Floer.movingEndCoord_le_one_of_ne`), so the ends treated before are kept. The result is
a map `w` whose ends are exactly the orbits beyond a height, along which the index is the formula.

**Any map with these ends.** A map `u` whose ends are the orbits beyond some height agrees with
`w` off a truncation `Σ_T` of the sphere (`TauCeti.Floer.puncturedSphereTruncation`), which is
compact, so the two operators differ by a compact operator and have the same index
(`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_and_isFredholm_and_index_eq_of_eqOn_map`).
A perturbation agreeing with `puncturedSpherePerturbation c a H Hout` beyond a height `R` on every
end differs from it only on the compact truncation `Σ_{max R 0}`, which again changes the operator
by a compact operator
(`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_and_isFredholm_and_index_eq_of_eqOn`).

**Maps whose ends converge to the orbits.** Let `u` instead solve the Floer equation with the
structure `i` far out on the ends, with loops converging uniformly to the orbits and slice defects
`∂t (u ∘ ψ) - X(u ∘ ψ)` tending uniformly to zero, as a Floer solution does. Its coefficient field
is essentially bounded
(`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_movingEnds`). Far out on an end, the
coefficient fields along `u` and along `w` are read in the chart of the end, where the datum is the
cylinder datum `H_e(t) dt` and, the structure being constant, the coefficient field on conformal
jets is controlled by that of the cylinder datum along `u ∘ ψ`; along both maps the latter is close
to the stationary model at the orbit
(`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_sub_stationaryJetCoeff_lt`). So the
two coefficient fields are within any `ε > 0` of each other off a truncation, the two operators
differ by a compact operator, and `D_u` is Fredholm with the index of `D_w`
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_tendsto_zero`,
`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_tendsto_zero`).

## Main results

* `isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds`
  (in the namespace `TauCeti.SymplecticForm`): the index formula on spheres with moving input ends,
  with the complex structure `i`, along maps whose ends are the orbits.
* `isFredholm_floerConformalSobolevOperator_and_index_eq_sum_of_movingEnds_of_tendsto` (in the same
  namespace): the same formula along maps that solve the Floer equation far out on the ends and
  converge there to the orbits.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the operators of punctured spheres in terms of the
  Conley–Zehnder indices of their ends, and the associativity of the pair-of-pants product through
  families of four-punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Chapter 10, on the index of glued Cauchy–Riemann operators.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)`, which depends
  only on the asymptotic operators.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Manifold
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart)

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ι : Type*} {c a : ι → ℂ}

/-! ### The model ends -/

omit [FiniteDimensional ℂ F] in
/-- The model Hamiltonian `(-π / 2) ‖y‖²` is jointly smooth. -/
private theorem contDiff_uncurry_model {n : WithTop ℕ∞} :
    ContDiff ℝ n (uncurry fun (_ : ℝ) (y : F) ↦ -π / 2 * ‖y‖ ^ 2) :=
  contDiff_uncurry_mul_norm_sq ℂ _

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The output end Hamiltonian `t ↦ -(-π / 2) ‖y‖²` of the model is `(π / 2) ‖y‖²`. -/
private theorem neg_model_output :
    (fun (t : ℝ) (y : F) ↦ -(fun (_ : ℝ) (y : F) ↦ -π / 2 * ‖y‖ ^ 2) (-t) y) =
      fun _ y ↦ π / 2 * ‖y‖ ^ 2 := by
  funext t y
  ring

/-- The origin, as an orbit of the input model Hamiltonian `(-π / 2) ‖y‖²`, has Conley–Zehnder
index `n`. -/
private theorem orbitConleyZehnderIndex_model_input
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ -π / 2 * ‖y‖ ^ 2)) :
    (imInnerSymplecticForm F).orbitConleyZehnderIndex hH
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : F)) = Module.finrank ℂ F := by
  rw [orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (k := -1)
    ⟨by push_cast; linarith [pi_pos], by push_cast; linarith [pi_pos]⟩]
  push_cast
  ring

/-- The origin, as an orbit of the output end Hamiltonian `t ↦ -(-π / 2) ‖y‖²` of the model, has
Conley–Zehnder index `-n`. -/
private theorem orbitConleyZehnderIndex_model_output
    (hH : ContDiff ℝ 2 (uncurry fun (t : ℝ) (y : F) ↦
      -(fun (_ : ℝ) (y : F) ↦ -π / 2 * ‖y‖ ^ 2) (-t) y)) :
    (imInnerSymplecticForm F).orbitConleyZehnderIndex hH
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : F)) = -(Module.finrank ℂ F : ℝ) := by
  rw [orbitConleyZehnderIndex_congr _ hH continuous_const (contDiff_uncurry_mul_norm_sq ℂ (π / 2))
    continuous_const neg_model_output rfl, orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (k := 0)
    ⟨by push_cast; linarith [pi_pos], by push_cast; linarith [pi_pos]⟩]
  push_cast
  ring

/-- Beyond the height `1` of an end, a point lies below the height `T ≥ 1` of every other end. -/
private theorem movingEndCoord_movingEndChart_le_of_ne (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {e e' : Option ι} (hee' : e ≠ e')
    {T : ℝ} (hT : 1 ≤ T) {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) :
    movingEndCoord c a e' (movingEndChart c a e ζ) ≤ T :=
  (movingEndCoord_le_one_of_ne hsep hout hee'
    (by rwa [movingEndCoord_movingEndChart fun i _ ↦ ha i])).trans hT

/-! ### Changing the ends one at a time -/

variable [Fintype ι]

/-- The coefficient field on conformal jets of the linearized Floer operator along `u` of the
perturbation `puncturedSpherePerturbation c a H Hout` with the complex structure `i`. -/
private abbrev movingEndsCoeff (c a : ι → ℂ) (H : ι → ℝ → F → ℝ) (Hout : ℝ → F → ℝ)
    (u : ℝ × ℝ → F) :=
  (imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
    (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm z) y 1)
    (fun z y ↦ puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm z) y I) u

/-- The realization along `u` of the linearized Floer operator of the perturbation
`puncturedSpherePerturbation c a H Hout` with the complex structure `i`. -/
private abbrev movingEndsOperator (c a : ι → ℂ) (H : ι → ℝ → F → ℝ) (Hout : ℝ → F → ℝ)
    (u : ℝ × ℝ → F) :=
  (imInnerSymplecticForm F).floerConformalSobolevOperator
    {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
    (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm z) y 1)
    (fun z y ↦ puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm z) y I) u

/-- **Changing the output end of the model.** Starting from the quadratic model with the
Hamiltonians `(-π / 2) ‖y‖²` along the constant map `0`, change the output Hamiltonian to `Hout`.
There is a map `w`, `C³` on `U`, whose input ends are `0` and whose output end is the orbit `y_∞`
beyond a height, along which the operator of the new data with the structure `i` is Fredholm, of
index `CZ(-Hout(-·), y_∞) + n`. -/
private theorem exists_isFredholm_and_index_model_update_output (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {Hout : ℝ → F → ℝ}
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout)) {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0)) :
    ∃ w : ℝ × ℝ → F, ContDiffOn ℝ 3 w {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠ c j} ∧
      ∃ T ≥ 2, (∀ i (ζ : ℝ × ℝ), T ≤ ζ.1 → w (movingEndChart c a (some i) ζ) = 0) ∧
      (∀ ζ : ℝ × ℝ, T ≤ ζ.1 → w (positiveEndChart inf ζ) = yout ζ.2) ∧
      MemLp (movingEndsCoeff c a (fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) Hout w) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠ c j}) ∧
      (movingEndsOperator c a (fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) Hout w).IsFredholm ∧
      ((movingEndsOperator c a (fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) Hout w).index : ℝ) =
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
            (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
            (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) +
          Module.finrank ℂ F := by
  have hb' : ∀ k : ℤ, -π ≠ 2 * π * k := ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1)
    ⟨by push_cast; linarith [pi_pos], by push_cast; linarith [pi_pos]⟩
  obtain ⟨-, ⟨_, hXG, hndG⟩, hxG⟩ :=
    exists_endData_movingEnds_div_two_mul_norm_sq (F := F) (b := fun _ : ι ↦ -π) (bout := -π)
      (fun _ ↦ hb') hb'
  obtain ⟨w, hw, hwu, T, hT, hwy, hM, hF, hind⟩ :=
    exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_inf_eq ha hsep hout
      (H := fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) (G := fun _ y ↦ -π / 2 * ‖y‖ ^ 2)
      (fun _ _ ↦ rfl) (fun _ ↦ contDiff_uncurry_model) (fun _ ↦ rfl) contDiff_uncurry_model hHout
      hHouts hXG hXout hxG (fun _ ↦ rfl) hndG hyout hyoutp hndout contDiffOn_const le_rfl
      (fun _ _ ↦ rfl)
      (memLp_floerConformalJetCoeff_movingEnds_div_two_mul_norm_sq ha hsep hout
        (fun _ ↦ -π) (-π))
      (isFredholm_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq ha hsep hout
        (fun _ ↦ hb') hb')
  refine ⟨w, hw, T, hT, fun i ζ hζ ↦ ?_, hwy, hM, hF, ?_⟩
  · -- The input ends lie below the height `2` of the output end, where `w` is the map `0`.
    have hζi := movingEndCoord_movingEndChart_le_of_ne ha hsep hout (e := some i) (e' := none)
      (by simp) one_le_two (show 1 < ζ.1 by linarith)
    rw [movingEndCoord_none] at hζi
    exact hwu _ hζi
  · rw [hind, index_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq ha hsep hout
      (b := fun _ ↦ -π) (bout := -π) (fun _ ↦ by linarith [pi_pos]) (fun _ ↦ by linarith [pi_pos])
      (by linarith [pi_pos]) (by linarith [pi_pos]), orbitConleyZehnderIndex_model_output]
    push_cast
    ring

omit [FiniteDimensional ℂ F] [Fintype ι] in
variable [DecidableEq ι] in
/-- The Hamiltonians `H i` on the ends in `s` and the model `(-π / 2) ‖y‖²` on the others are of
period one and jointly `C³` when the `H i` are. -/
private theorem periodic_and_contDiff_piecewise_model {H : ι → ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i))) (s : Finset ι)
    (j : ι) :
    Periodic (s.piecewise H (fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) j) 1 ∧
      ContDiff ℝ 3 (uncurry (s.piecewise H (fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) j)) := by
  by_cases hj : j ∈ s
  · rw [Finset.piecewise_eq_of_mem _ _ _ hj]
    exact ⟨hH j, hHs j⟩
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
    exact ⟨fun _ ↦ rfl, contDiff_uncurry_model⟩

variable [DecidableEq ι] in
/-- **Changing the input ends one at a time.** Starting from the output end changed to `Hout`,
change the input Hamiltonians on the ends in `s` to `H i`. There is a map `w`, `C³` on `U`, whose
ends are the orbits `y i` on the input ends in `s`, `0` on the other input ends and `y_∞` on the
output end, beyond a height, along which the operator of the new data with the structure `i` is
Fredholm, of index `∑_{i ∈ s} (CZ(H i, y i) - n) + CZ(-Hout(-·), y_∞) + n`. -/
private theorem exists_isFredholm_and_index_piecewise_movingEnds (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {H : ι → ℝ → F → ℝ}
    (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i))) {Λ : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : ι → ℝ → F}
    (hy : ∀ i t, HasDerivAt (y i) ((imInnerSymplecticForm F).hamiltonianVectorField (H i t)
      (y i t)) t)
    (hyp : ∀ i, Periodic (y i) 1)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y i 0))
    (hH : ∀ i, Periodic (H i) 1) {Hout : ℝ → F → ℝ}
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout)) {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {yout : ℝ → F}
    (hyout : ∀ t, HasDerivAt yout
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutp : Periodic yout 1)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1)
        (yout 0))
    (s : Finset ι) :
    ∃ w : ℝ × ℝ → F, ContDiffOn ℝ 3 w {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠ c j} ∧
      ∃ T ≥ 2, (∀ i (ζ : ℝ × ℝ), T ≤ ζ.1 →
        w (movingEndChart c a (some i) ζ) = s.piecewise y (fun _ _ ↦ 0) i ζ.2) ∧
      (∀ ζ : ℝ × ℝ, T ≤ ζ.1 → w (positiveEndChart inf ζ) = yout ζ.2) ∧
      MemLp (movingEndsCoeff c a (s.piecewise H fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) Hout w) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠ c j}) ∧
      (movingEndsOperator c a (s.piecewise H fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) Hout w).IsFredholm ∧
      ((movingEndsOperator c a (s.piecewise H fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) Hout w).index : ℝ) =
        ∑ i ∈ s, ((imInnerSymplecticForm F).orbitConleyZehnderIndex
            ((hHs i).of_le (by norm_num))
            (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) -
          Module.finrank ℂ F) +
        ((imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
            (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
            (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) +
          Module.finrank ℂ F) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨w, hw, T, hT, hwx, hwy, hM, hF, hind⟩ :=
      exists_isFredholm_and_index_model_update_output ha hsep hout hHout hHouts hXout hyout hyoutp
        hndout
    simp only [Finset.piecewise_empty, Finset.sum_empty, zero_add]
    exact ⟨w, hw, T, hT, hwx, hwy, hM, hF, hind⟩
  | insert i s hi ih =>
    obtain ⟨w, hw, T, hT, hwx, hwy, hM, hF, hind⟩ := ih
    -- At the end `i` the current Hamiltonian is the model, with the orbit `0`.
    have hGi : s.piecewise H (fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) i = fun _ y ↦ -π / 2 * ‖y‖ ^ 2 :=
      Finset.piecewise_eq_of_notMem _ _ _ hi
    have hb' : ∀ k : ℤ, -π ≠ 2 * π * k := ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1)
      ⟨by push_cast; linarith [pi_pos], by push_cast; linarith [pi_pos]⟩
    obtain ⟨⟨Λm, hXm, hndm⟩, -, -⟩ :=
      exists_endData_movingEnds_div_two_mul_norm_sq (F := F) (b := fun _ : ι ↦ -π) (bout := -π)
        (fun _ ↦ hb') hb'
    have hXG : LipschitzWith (Λm i)
        ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
          (s.piecewise H (fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) i)) := by
      rw [hGi]
      exact hXm i
    have hGs (j : ι) := (periodic_and_contDiff_piecewise_model hH hHs s j).2
    have hGp (j : ι) := (periodic_and_contDiff_piecewise_model hH hHs s j).1
    obtain ⟨w', hw', hw'w, T', hT', hw'y, hM', hF', hind'⟩ :=
      exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_some_eq ha hsep
        hout hGp (fun j ↦ (hGs j).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) i
        (hGs i) (hH i) (hHs i) hXG (hX i) (x := fun _ ↦ 0)
        (fun t ↦ by rw [hGi]; exact hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq _ t)
        (fun _ ↦ rfl)
        (by rw [timeDependentHamiltonianFlow_congr _ hGi hXG (hXm i)]; exact hndm i)
        (hy i) (hyp i) (hnd i) hw hT
        (fun ζ hζ ↦ by rw [hwx i ζ hζ, Finset.piecewise_eq_of_notMem _ _ _ hi]) hM hF
    rw [← Finset.piecewise_insert] at hM' hF' hind'
    refine ⟨w', hw', T', hT.trans hT', fun j ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, hM', hF', ?_⟩
    · by_cases hji : j = i
      · subst hji
        rw [hw'y ζ hζ, Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_self j s)]
      · -- The other input ends lie below the height `T` of the input end `i`.
        rw [hw'w _ (movingEndCoord_movingEndChart_le_of_ne ha hsep hout
          (fun h ↦ hji (Option.some_injective _ h)) (by linarith) (by linarith)),
          hwx j ζ (hT'.trans hζ), Finset.piecewise_insert, update_of_ne hji]
    · have hζi := movingEndCoord_movingEndChart_le_of_ne ha hsep hout (e := none) (e' := some i)
        (T := T) (by simp) (by linarith) (show 1 < ζ.1 by linarith)
      rw [movingEndChart_none] at hζi
      rw [hw'w _ hζi, hwy ζ (hT'.trans hζ)]
    · rw [hind', hind, Finset.sum_insert hi,
        orbitConleyZehnderIndex_congr _ _ _ (contDiff_uncurry_model (F := F)) continuous_const hGi
          rfl, orbitConleyZehnderIndex_model_input]
      ring

/-! ### The index formula -/

/-- **The index formula on spheres with moving input ends.** Let `F` be a finite-dimensional
complex inner product space of complex dimension `n`, with the symplectic form `ω = Im ⟪·, ·⟫`.
Let the input ends, indexed by a finite type `ι`, have nonzero scales `a i`, with pairwise
disjoint discs `‖w - c i‖ < ‖a i‖ / 2` inside the disc `‖w‖ ≤ 2 exp (2π)`. Let `y i` be a
nondegenerate one-periodic orbit of the period-one input Hamiltonian `H i`, and `y_∞` one of the
end Hamiltonian `t ↦ -Hout(-t)` of the period-one output Hamiltonian `Hout`, all `C³` with globally
Lipschitz vector fields. Let `u` be `C¹` on `U = ℂ ∖ {c i}`, and beyond a height `R` on every end
equal to its orbit, read in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of the input end `i`
and in the positive end chart `φ'_∞` of the output end, and let `(K_s, K_t)` be `C²` along `u` and
equal there to the perturbation `TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. Then the
realization `D_u : W^{1,2}_0(U, F) → L²(U, F)` of the linearized Floer operator of `(K_s, K_t)`
with the complex structure `i` along `u` is Fredholm, of index
`∑ i, CZ(H i, y i) + CZ(-Hout(-·), y_∞) - (|ι| - 1) n`. -/
theorem
    isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {H : ι → ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i))) {Λ : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : ι → ℝ → F}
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
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    {R : ℝ}
    (hur : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = y i ζ.2)
    (hurout : ∀ ζ : ℝ × ℝ, R < ζ.1 → u (positiveEndChart inf ζ) = yout ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      Ks Kt u).index : ℝ) =
      ∑ i, (imInnerSymplecticForm F).orbitConleyZehnderIndex ((hHs i).of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
          (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) -
        (Fintype.card ι - 1 : ℝ) * Module.finrank ℂ F := by
  classical
  -- The map `w` whose ends are exactly the orbits, along which the index is the formula.
  obtain ⟨w, -, T, -, hwx, hwy, hM, hF, hind⟩ :=
    exists_isFredholm_and_index_piecewise_movingEnds ha hsep hout hHs hX hy hyp hnd hH hHout
      hHouts hXout hyout hyoutp hndout Finset.univ
  rw [Finset.piecewise_univ] at hM hF hind
  have hρ := isWeight_movingEndsWeight (ι := ι) c
  have hdata (k : ℝ) := isCompact_preimage_puncturedSphereTruncation c a k
  have hdataU (k : ℝ) := preimage_puncturedSphereTruncation_subset (c := c) ha k
  -- Along `u`, with the perturbation `puncturedSpherePerturbation c a H Hout`, the index is the
  -- index along `w`: the two maps agree off a truncation.
  have hHs₂ (i : ι) : ContDiff ℝ 2 (uncurry (H i)) := (hHs i).of_le (by norm_num)
  have hHouts₂ : ContDiff ℝ 2 (uncurry Hout) := hHouts.of_le (by norm_num)
  have hRk : R ≤ max (max R T) 0 := (le_max_left R T).trans (le_max_left _ 0)
  have hTk : T ≤ max (max R T) 0 := (le_max_right R T).trans (le_max_left _ 0)
  have hwu : EqOn w u ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \
      equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (max (max R T) 0)) :=
    fun z hz ↦ eq_of_notMem_preimage_puncturedSphereTruncation ha
      (fun i ζ hζ ↦ by
        rw [← movingEndChart_some, hwx i ζ (by linarith), movingEndChart_some,
          hur i ζ (by linarith), Finset.piecewise_univ])
      (fun ζ hζ ↦ by rw [hwy ζ (by linarith), hurout ζ (by linarith)]) hz.1 hz.2
  obtain ⟨hMu, hFu, hindu⟩ :=
    (imInnerSymplecticForm F).memLp_floerConformalJetCoeff_and_isFredholm_and_index_eq_of_eqOn_map
      hρ hM
      ((imInnerSymplecticForm F).continuousOn_floerConformalJetCoeff hρ
        (fun _ _ ↦ contDiffAt_const)
        (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation hH hHs₂ hHout hHouts₂ ha hz
          (u z) 1)
        (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation hH hHs₂ hHout hHouts₂ ha hz
          (u z) I) hu)
      (hdata _) (hdataU _) hwu (fun _ _ ↦ rfl) hF
  -- Changing the perturbation over a truncation does not change the index.
  obtain ⟨-, hFK, hindK⟩ :=
    (imInnerSymplecticForm F).memLp_floerConformalJetCoeff_and_isFredholm_and_index_eq_of_eqOn hρ
      hMu ((imInnerSymplecticForm F).continuousOn_floerConformalJetCoeff hρ
        (fun _ _ ↦ contDiffAt_const) hKs hKt hu)
      (hdata (max R 0)) (hdataU _)
      (fun z hz ↦ eq_of_notMem_preimage_puncturedSphereTruncation ha
        (f := fun z y ↦ puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm z) y 1)
        (f' := Ks) (fun i ζ hζ ↦ (hK i ζ ((le_max_left R 0).trans_lt hζ)).1.symm)
        (fun ζ hζ ↦ (hKout ζ ((le_max_left R 0).trans_lt hζ)).1.symm) hz.1 hz.2)
      (fun z hz ↦ eq_of_notMem_preimage_puncturedSphereTruncation ha
        (f := fun z y ↦ puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm z) y I)
        (f' := Kt) (fun i ζ hζ ↦ (hK i ζ ((le_max_left R 0).trans_lt hζ)).2.symm)
        (fun ζ hζ ↦ (hKout ζ ((le_max_left R 0).trans_lt hζ)).2.symm) hz.1 hz.2) hFu
  refine ⟨hFK, ?_⟩
  rw [hindK, hindu, hind, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### Spheres with moving input ends whose ends converge to the orbits -/

/-- The coefficient field on jets of the linearized Floer operator along `v` of the cylinder datum
`H_e(t) dt` with the complex structure `i`. -/
private abbrev endCoeff (He : ℝ → F → ℝ) (v : ℝ × ℝ → F) :=
  (imInnerSymplecticForm F).floerJetCoeff
    (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun w ↦ He w.2) v

omit [Fintype ι] in
/-- **Two maps in a holomorphic chart of an end, for the structure `i`.** Let `ψ` be holomorphic
at `ζ` with Jacobian `r²`, `r > 0`, and let the pulled-back perturbation `ψ^*K` at `ζ` be the
cylindrical datum `H_e(t) dt`, with `K_s` and `K_t` of class `C²` at `ψ ζ`. For two maps `u` and
`w` differentiable at `ψ ζ`, if `ρ(ψ ζ)^(-1/2) ≤ κ r`, then the coefficient fields on conformal
jets along `u` and `w` of the data `(i, K_s, K_t)` differ at `ψ ζ` by at most `κ (1 + ‖i‖)` times
the difference of the coefficient fields on jets of the end datum `(i, 0, H_e(t))` along `u ∘ ψ`
and `w ∘ ψ` at `ζ`. Since the structure is constant, no Floer equation is needed. -/
private theorem norm_floerConformalJetCoeff_sub_le_of_perturbationPullback {ρ : ℝ × ℝ → ℝ}
    {Ks Kt : ℝ × ℝ → F → ℝ} {He : ℝ → F → ℝ} {u w : ℝ × ℝ → F} {ψ : ℝ × ℝ → ℝ × ℝ}
    {ζ : ℝ × ℝ} {r κ : ℝ} (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hdet : (fderiv ℝ ψ ζ).det = r ^ 2) (hr : 0 < r)
    (hKs : ContDiff ℝ 2 (Ks (ψ ζ))) (hKt : ContDiff ℝ 2 (Kt (ψ ζ)))
    (hKs₀ : perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKtH : perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    (hu : DifferentiableAt ℝ u (ψ ζ)) (hw : DifferentiableAt ℝ w (ψ ζ))
    (hρ : (√(ρ (ψ ζ)))⁻¹ ≤ κ * r) (hκ : 0 ≤ κ) :
    ‖(imInnerSymplecticForm F).floerConformalJetCoeff ρ
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        Ks Kt u (ψ ζ) -
      (imInnerSymplecticForm F).floerConformalJetCoeff ρ
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        Ks Kt w (ψ ζ)‖ ≤
      κ * ((1 + ‖(AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap‖) *
        ‖endCoeff He (u ∘ ψ) ζ - endCoeff He (w ∘ ψ) ζ‖) := by
  set ω := imInnerSymplecticForm F
  set J₀ := AlmostComplexStructure.ofComplexModule F
  set C := fun v ↦ ω.floerLinearizationCoeff (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap)
    Ks Kt v (ψ ζ)
  set Ce := fun v ↦ ω.floerLinearizationCoeff (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun w ↦ He w.2) (v ∘ ψ) ζ
  -- The zeroth-order part of the pulled-back data is `a C - b J₀ C`: the target derivative of the
  -- constant structure vanishes.
  have hcoef (v : ℝ × ℝ → F) (hv : DifferentiableAt ℝ v (ψ ζ)) : ∀ x, Ce v x =
      (fderiv ℝ ψ ζ stdComplexLineReal).1 • C v x -
        (fderiv ℝ ψ ζ stdComplexLineReal).2 • J₀ (C v x) := fun x ↦ by
    have h := ω.floerLinearizationCoeff_perturbationPullback_eq_sub (J := fun _ _ ↦ J₀) hψ hψJ hv
      (.of_forall fun y ↦ hKs.differentiable two_ne_zero y)
      (.of_forall fun y ↦ hKt.differentiable two_ne_zero y)
      (((ω.contDiff_hamiltonianVectorField (n := 1) hKs).differentiable one_ne_zero) _)
      (((ω.contDiff_hamiltonianVectorField (n := 1) hKt).differentiable one_ne_zero) _)
    rw [ω.floerLinearizationCoeff_congr_data (v ∘ ψ) (Ks' := fun _ _ ↦ 0)
      (Kt' := fun w ↦ He w.2) rfl hKs₀ hKtH] at h
    simpa [Ce, C] using congrArg (fun L : F →L[ℝ] F ↦ L x) h
  have hab : (fderiv ℝ ψ ζ stdComplexLineReal).1 ^ 2 + (fderiv ℝ ψ ζ stdComplexLineReal).2 ^ 2 =
      r ^ 2 := by
    rw [← hdet, ContinuousLinearMap.det, hψJ.det_eq_sq_add_sq, ContinuousLinearMap.coe_coe]
  -- So `r ‖C u - C w‖ ≤ (1 + ‖J₀‖) ‖Ce u - Ce w‖`.
  have hr' := J₀.mul_opNorm_le_of_eq_smul_sub_smul (A := C u - C w) (B := Ce u - Ce w)
    (fun x ↦ by simp only [sub_apply, hcoef u hu, hcoef w hw, map_sub,
      smul_sub]; abel) hab hr
  -- The zeroth-order parts are components of the coefficient fields on jets.
  have hCe : ‖Ce u - Ce w‖ ≤ ‖endCoeff He (u ∘ ψ) ζ - endCoeff He (w ∘ ψ) ζ‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      simpa [Prod.norm_def, floerJetCoeff_def, firstOrderJetCoeff_apply, Ce] using
        (endCoeff He (u ∘ ψ) ζ - endCoeff He (w ∘ ψ) ζ).le_opNorm (x, 0, 0)
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def]
  refine (norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le _ _ _).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc (√(ρ (ψ ζ)))⁻¹ * ‖C u - C w‖ ≤ κ * (r * ‖C u - C w‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hr'.trans (mul_le_mul_of_nonneg_left hCe
        (by positivity))) hκ

/-- **Two maps on an input end.** On the part `s ≥ 2` of the input end `i`, read in the chart
`ψ_i = realChart (z ↦ c i + a i φ₀(z))`, where the datum of a sphere with moving input ends is
`H_i(t) dt`, the coefficient fields on conformal jets along two maps `u` and `w` of the datum with
the structure `i` differ at `ψ_i ζ` by at most `(1 + ‖i‖) / 2π` times the difference of the
coefficient fields on jets of the end datum along `u ∘ ψ_i` and `w ∘ ψ_i` at `ζ`. -/
private theorem norm_movingEndsCoeff_realChart_sub_le {H : ι → ℝ → F → ℝ} {Hout : ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {i : ι} {u w : ℝ × ℝ → F}
    {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hu : DifferentiableAt ℝ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ))
    (hw : DifferentiableAt ℝ w (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) :
    ‖movingEndsCoeff c a H Hout u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) -
      movingEndsCoeff c a H Hout w (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)‖ ≤
      (2 * π)⁻¹ *
        ((1 + ‖(AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap‖) *
          ‖endCoeff (H i) (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ -
            endCoeff (H i) (w ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ‖) := by
  set ψ := realChart fun z ↦ c i + a i * zero.cylindricalEndLift z
  have hf := hasDerivAt_add_mul_cylindricalEndLift (c i) (a i) (equivRealProdCLM.symm ζ)
  set d := ‖equivRealProdCLM.symm (ψ ζ) - c i‖
  have hd : d = ‖a i‖ * Real.exp (-(2 * π * ζ.1)) / 2 :=
    norm_equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_sub (c i) (a i) ζ
  have hd0 : 0 < d := by
    have := norm_pos_iff.2 (ha i)
    rw [hd]
    positivity
  have hne : ∀ j, equivRealProdCLM.symm (ψ ζ) ≠ c j := by
    rw [equivRealProdCLM_symm_realChart]
    exact add_mul_cylindricalEndLift_ne hsep (ha i) (by simp; linarith)
  have hK (v : ℂ) : ContDiff ℝ 2 fun x ↦
      puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm (ψ ζ)) x v :=
    contDiff_iff_contDiffAt.2 fun x ↦
      (contDiffAt_uncurry_puncturedSpherePerturbation hH hHs hHout hHouts ha hne x v).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
  have hpb := perturbationPullback_realChart_puncturedSpherePerturbation_of_two_le (Hout := Hout)
    hH ha hsep hout i hζ
  refine norm_floerConformalJetCoeff_sub_le_of_perturbationPullback (r := 2 * π * d) (He := H i)
    (TauCeti.Complex.hasFDerivAt_realChart hf).differentiableAt
    (isComplexLinearMap_fderiv_realChart hf)
    (by rw [det_fderiv_realChart_add_mul_cylindricalEndLift]; ring) (by positivity) (hK 1) (hK I)
    (by rw [hpb]; funext x; simp [stdComplexLineReal_eq])
    (by rw [hpb]; funext x; simp [stdComplexLineImag_eq]) hu hw ?_ (by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact inv_sqrt_movingEndsWeight_le_norm_sub i (hne i)

/-- **Two maps on the output end.** On the part `s ≥ 2` of the output end, read in the positive end
chart `φ'_∞`, where the datum of a sphere with moving input ends is `H'(t) dt` for
`H'(t, y) = -Hout(-t, y)`, the coefficient fields on conformal jets along two maps `u` and `w` of
the datum with the structure `i` differ at `φ'_∞ ζ` by at most `(1 + ‖i‖) / π` times the
difference of the coefficient fields on jets of the end datum along `u ∘ φ'_∞` and `w ∘ φ'_∞` at
`ζ`. -/
private theorem norm_movingEndsCoeff_positiveEndChart_inf_sub_le {H : ι → ℝ → F → ℝ}
    {Hout : ℝ → F → ℝ} (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {u w : ℝ × ℝ → F} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart inf ζ))
    (hw : DifferentiableAt ℝ w (positiveEndChart inf ζ)) :
    ‖movingEndsCoeff c a H Hout u (positiveEndChart inf ζ) -
      movingEndsCoeff c a H Hout w (positiveEndChart inf ζ)‖ ≤
      π⁻¹ * ((1 + ‖(AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap‖) *
        ‖endCoeff (fun t y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) ζ -
          endCoeff (fun t y ↦ -Hout (-t) y) (w ∘ positiveEndChart inf) ζ‖) := by
  set p := equivRealProdCLM.symm (positiveEndChart inf ζ)
  have hnorm : ‖p‖ = 2 * Real.exp (2 * π * ζ.1) := by
    simpa using norm_equivRealProdCLM_symm_positiveEndChart_inf ζ.1 ζ.2
  have hp1 : 1 ≤ ‖p‖ := by
    rw [hnorm]
    nlinarith [Real.one_le_exp (by nlinarith [pi_pos] : 0 ≤ 2 * π * ζ.1)]
  have hne : ∀ j, p ≠ c j := equivRealProdCLM_symm_positiveEndChart_inf_ne
    (fun i ↦ by linarith [hout i, norm_nonneg (a i)]) (by linarith)
  have hK (v : ℂ) : ContDiff ℝ 2 fun x ↦ puncturedSpherePerturbation c a H Hout p x v :=
    contDiff_iff_contDiffAt.2 fun x ↦
      (contDiffAt_uncurry_puncturedSpherePerturbation hH hHs hHout hHouts ha hne x v).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
  have hpb (v : ℝ × ℝ) := perturbationPullback_positiveEndChart_inf_puncturedSpherePerturbation
    (H := H) (c := c) (a := a) hHout hout hζ v
  refine norm_floerConformalJetCoeff_sub_le_of_perturbationPullback (r := 2 * π * ‖p‖)
    (He := fun t y ↦ -Hout (-t) y) ((contDiff_positiveEndChart inf 1).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_positiveEndChart inf ζ)
    (by rw [det_fderiv_positiveEndChart, endCenter_inf, sub_zero]; ring) (by positivity) (hK 1)
    (hK I) (funext fun x ↦ by rw [hpb]; simp [stdComplexLineReal_eq])
    (funext fun x ↦ by rw [hpb]; simp [stdComplexLineImag_eq]) hu hw ?_ (by positivity)
  have h2 : π⁻¹ * (2 * π * ‖p‖) = 2 * ‖p‖ := by field_simp
  rw [h2]
  exact (inv_sqrt_movingEndsWeight_le c _).trans (by linarith)

omit [Fintype ι] in
/-- **Two maps converging to the same orbit along an end.** If the loops of `v₁` and of `v₂`
converge uniformly on `[0, 1]` to a loop `x` continuous there, with slice defects for the `C²`
cylinder datum `H_e(t) dt` tending uniformly to zero, then for every `ε > 0`, eventually, at every
`t ∈ [0, 1]`, the coefficient fields on jets of that datum with the structure `i` along `v₁` and
along `v₂` are within `ε` of each other: both are close to the stationary model at `x`
(`eventually_forall_norm_floerJetCoeff_sub_stationaryJetCoeff_lt`). -/
private theorem eventually_forall_norm_endCoeff_sub_lt {He : ℝ → F → ℝ}
    (hHe : ContDiff ℝ 2 (uncurry He)) {x : ℝ → F} (hx : ContinuousOn x (Icc 0 1))
    {v₁ v₂ : ℝ × ℝ → F} (hv₁ : TendstoUniformlyOn (fun s t ↦ v₁ (s, t)) x atTop (Icc 0 1))
    (hδ₁ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (He t)) v₁ (s, t)) 0 atTop
      (Icc 0 1))
    (hv₂ : TendstoUniformlyOn (fun s t ↦ v₂ (s, t)) x atTop (Icc 0 1))
    (hδ₂ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (He t)) v₂ (s, t)) 0 atTop
      (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖endCoeff He v₁ (s, t) - endCoeff He v₂ (s, t)‖ < ε := by
  filter_upwards [
    (imInnerSymplecticForm F).eventually_forall_norm_floerJetCoeff_sub_stationaryJetCoeff_lt
      (Je := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const hHe isCompact_Icc
      hx hv₁ hδ₁ (half_pos hε),
    (imInnerSymplecticForm F).eventually_forall_norm_floerJetCoeff_sub_stationaryJetCoeff_lt
      (Je := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const hHe isCompact_Icc
      hx hv₂ hδ₂ (half_pos hε)] with s h₁ h₂ t ht
  have h := norm_sub_le_norm_sub_add_norm_sub (endCoeff He v₁ (s, t))
    (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun t ↦ fderiv ℝ ((imInnerSymplecticForm F).hamiltonianVectorField (He t)) (x t)) (s, t))
    (endCoeff He v₂ (s, t))
  rw [norm_sub_rev (Floer.stationaryJetCoeff _ _ _)] at h
  linarith [h₁ t ht, h₂ t ht]

/-- **Two maps converging to the same orbits have close coefficients far out.** Let `u` and `w` be
`C¹` on the plane minus the centers, with loops converging uniformly to the same loops on every
end, `y i` along `ψ_i = realChart (z ↦ c i + a i φ₀(z))` and `y_∞` along `φ'_∞`, continuous on
`[0, 1]`, with slice defects for the end data tending uniformly to zero. Let `(K_s, K_t)` agree
with `puncturedSpherePerturbation c a H Hout` beyond a height `R` on every end. Then for every
`ε > 0` the coefficient field on conformal jets of `(i, K_s, K_t)` along `u` is within `ε` of that
of `(i, puncturedSpherePerturbation c a H Hout)` along `w` off a compact subset of the plane minus
the centers, a truncation `Σ_S`. Far out on each end both are compared in the end chart
(`norm_movingEndsCoeff_realChart_sub_le`, `norm_movingEndsCoeff_positiveEndChart_inf_sub_le`),
where the coefficient fields of the end datum along `u` and `w` are close
(`eventually_forall_norm_endCoeff_sub_lt`). -/
private theorem exists_isCompact_forall_norm_floerConformalJetCoeff_sub_movingEndsCoeff_le
    {H : ι → ℝ → F → ℝ} {Hout : ℝ → F → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {y : ι → ℝ → F}
    (hy : ∀ i, ContinuousOn (y i) (Icc 0 1)) {yout : ℝ → F} (hyout : ContinuousOn yout (Icc 0 1))
    {u w : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) {R : ℝ}
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (y i) atTop
      (Icc 0 1))
    (hδu : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (hwx : ∀ i, TendstoUniformlyOn
      (fun s t ↦ w (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (y i) atTop
      (Icc 0 1))
    (hδw : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (H i t))
      (w ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) yout atTop
      (Icc 0 1))
    (hδuout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ -Hout (-t) y)
      (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1))
    (hwxout : TendstoUniformlyOn (fun s t ↦ w (positiveEndChart inf (s, t))) yout atTop
      (Icc 0 1))
    (hδwout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ -Hout (-t) y)
      (w ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ K ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} ∧
      ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, z ∉ K →
        ‖(imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
            (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
            Ks Kt u z - movingEndsCoeff c a H Hout w z‖ ≤ ε := by
  have hU : IsOpen {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} :=
    (isWeight_movingEndsWeight (ι := ι) c).isOpen
  set A := 1 + ‖(AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap‖
  have hA : 0 < A := by positivity
  -- Far out on every end, the coefficient fields of the end data along `u` and `w` are close.
  obtain ⟨S, hS⟩ := eventually_atTop.1 (((eventually_all.2 fun i ↦
    eventually_forall_norm_endCoeff_sub_lt (hHs i) (hy i) (hux i) (hδu i) (hwx i) (hδw i)
      (div_pos hε hA)).and
    (eventually_forall_norm_endCoeff_sub_lt hHouts.uncurry_neg_comp_neg hyout huxout hδuout
      hwxout hδwout (div_pos hε hA))).and (eventually_ge_atTop (max R 2)))
  have hSR := (hS S le_rfl).2
  refine ⟨equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a S,
    isCompact_preimage_puncturedSphereTruncation c a S,
    preimage_puncturedSphereTruncation_subset ha S, fun z hz hzK ↦ ?_⟩
  have hu' := (hu.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
  have hw' := (hw.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
  rcases subset_preimage_puncturedSphereTruncation_union ha S hz with
    hzT | hzT | ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
  · exact absurd hzT hzK
  · -- On the input end `i`, `(K_s, K_t)` is the datum of the moving input ends.
    obtain ⟨i, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := mem_iUnion.1 hzT
    have hsR : R < s := ((le_max_left R 2).trans hSR).trans_lt hs
    rw [(imInnerSymplecticForm F).floerConformalJetCoeff_congr_data _ u rfl (hK i _ hsR).1
      (hK i _ hsR).2
      (Ks' := fun z y ↦ puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm z) y 1)
      (Kt' := fun z y ↦ puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm z) y I)]
    refine (norm_movingEndsCoeff_realChart_sub_le hH hHs hHout hHouts ha hsep hout
      ((le_max_right R 2).trans hSR |>.trans hs.le) hu' hw').trans ?_
    have hb := ((hS s hs.le).1.1 i t (Ico_subset_Icc_self ht)).le
    have hπ : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    calc (2 * π)⁻¹ * (A * _) ≤ 1 * (A * (ε / A)) := by gcongr
      _ = ε := by field_simp
  · -- On the output end, likewise.
    have hsR : R < s := ((le_max_left R 2).trans hSR).trans_lt hs
    rw [(imInnerSymplecticForm F).floerConformalJetCoeff_congr_data _ u rfl (hKout _ hsR).1
      (hKout _ hsR).2
      (Ks' := fun z y ↦ puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm z) y 1)
      (Kt' := fun z y ↦ puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm z) y I)]
    refine (norm_movingEndsCoeff_positiveEndChart_inf_sub_le hH hHs hHout hHouts ha hout
      ((le_max_right R 2).trans hSR |>.trans hs.le) hu' hw').trans ?_
    have hb := ((hS s hs.le).1.2 t (Ico_subset_Icc_self ht)).le
    have hπ : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    calc π⁻¹ * (A * _) ≤ 1 * (A * (ε / A)) := by gcongr
      _ = ε := by field_simp

/-- **The index formula on spheres with moving input ends, for ends converging to the orbits.**
Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫`. Let the input ends, indexed by a finite type `ι`, have nonzero
scales `a i`, with pairwise disjoint discs `‖w - c i‖ < ‖a i‖ / 2` inside the disc
`‖w‖ ≤ 2 exp (2π)`. Let `y i` be a nondegenerate one-periodic orbit of the period-one input
Hamiltonian `H i`, and `y_∞` one of the end Hamiltonian `t ↦ -Hout(-t)` of the period-one output
Hamiltonian `Hout`, all `C³` with globally Lipschitz vector fields. Let `(K_s, K_t)` be `C²` along
`u` and equal beyond a height `R`, in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of every
input end and in the positive end chart `φ'_∞` of the output end, to the perturbation
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. Let `u` be `C¹` on `U = ℂ ∖ {c i}`, solve
the Floer equation of `(i, K_s, K_t)` beyond the height `R` of every end, and have loops
converging uniformly to the orbits, `u ∘ ψ_i` to `y i` and `u ∘ φ'_∞` to `y_∞`, with slice defects
`∂t (u ∘ ψ) - X(u ∘ ψ)` tending uniformly to zero. Then the realization
`D_u : W^{1,2}_0(U, F) → L²(U, F)` of the linearized Floer operator of `(K_s, K_t)` with the
complex structure `i` along `u` is Fredholm, of index
`∑ i, CZ(H i, y i) + CZ(-Hout(-·), y_∞) - (|ι| - 1) n`.

This extends
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds`
from maps whose ends are exactly the orbits beyond a height to maps whose ends only converge to
them. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_sum_of_movingEnds_of_tendsto
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {H : ι → ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i))) {Λ : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (H i)))
    {y : ι → ℝ → F}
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
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    {R : ℝ} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ i (ζ : ℝ × ℝ), R < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y I)
    (hKout : ∀ ζ : ℝ × ℝ, R < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (equivRealProdCLM.symm (positiveEndChart inf ζ)) y I)
    (hF : ∀ i (ζ : ℝ × ℝ), R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] F))
    (hFout : ∀ ζ : ℝ × ℝ, R < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) :
        ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (y i) atTop
      (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0
      atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) yout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField fun y ↦ -Hout (-t) y)
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      Ks Kt u).index : ℝ) =
      ∑ i, (imInnerSymplecticForm F).orbitConleyZehnderIndex ((hHs i).of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt) +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -Hout (-t) y)
          (hHouts.uncurry_neg_comp_neg.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt) -
        (Fintype.card ι - 1 : ℝ) * Module.finrank ℂ F := by
  classical
  -- The map `w` whose ends are exactly the orbits, along which the index is the formula.
  obtain ⟨w, hw, T, -, hwx, hwy, hM, hFw, hind⟩ :=
    exists_isFredholm_and_index_piecewise_movingEnds ha hsep hout hHs hX hy hyp hnd hH hHout
      hHouts hXout hyout hyoutp hndout Finset.univ
  simp only [Finset.piecewise_univ] at hwx hM hFw hind
  have hρ := isWeight_movingEndsWeight (ι := ι) c
  have hHs₂ (i : ι) : ContDiff ℝ 2 (uncurry (H i)) := (hHs i).of_le (by norm_num)
  have hHouts₂ : ContDiff ℝ 2 (uncurry Hout) := hHouts.of_le (by norm_num)
  have hyc (i : ι) : Continuous (y i) := continuous_iff_continuousAt.2 fun t ↦ (hy i t).continuousAt
  have hyoutc : Continuous yout := continuous_iff_continuousAt.2 fun t ↦ (hyout t).continuousAt
  -- The coefficient field of `D_u` is essentially bounded.
  have hMu := (imInnerSymplecticForm F).memLp_floerConformalJetCoeff_of_movingEnds hH hHs₂ hHout
    hHouts₂ ha hsep hout (fun i ↦ (hyc i).continuousOn)
    (Je := fun _ _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ contDiff_const)
    hyoutc.continuousOn (Jout := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    contDiff_const (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hK hKout (fun _ _ ↦ contDiffAt_const) hKs hKt
    (fun z hz ↦ hu.contDiffAt (hρ.isOpen.mem_nhds hz)) hF hFout hux hδ huxout hδout
  -- The ends of `w` are the orbits beyond `T`, so its loops converge with vanishing defects.
  have hwi (i : ι) := tendstoUniformly_and_sliceDefect_of_forall_le_eq (hy i)
    (u := w ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) fun ζ hζ ↦ by
      rw [Function.comp_apply, ← movingEndChart_some, hwx i ζ hζ]
  have hwo := tendstoUniformly_and_sliceDefect_of_forall_le_eq hyout
    (u := w ∘ positiveEndChart inf) hwy
  -- Far out the coefficient fields along `u` and `w` are close, so `D_u - D_w` is compact.
  have hlim (ε : ℝ) (hε : 0 < ε) :=
    exists_isCompact_forall_norm_floerConformalJetCoeff_sub_movingEndsCoeff_le hH hHs₂ hHout
      hHouts₂ ha hsep hout (fun i ↦ (hyc i).continuousOn) hyoutc.continuousOn hu
      (hw.of_le (by norm_num)) hK hKout hux hδ (fun i ↦ (hwi i).1.tendstoUniformlyOn)
      (fun i ↦ (hwi i).2.tendstoUniformlyOn) huxout hδout hwo.1.tendstoUniformlyOn
      hwo.2.tendstoUniformlyOn hε
  refine ⟨((imInnerSymplecticForm F).isFredholm_floerConformalSobolevOperator_iff_of_tendsto_zero
    hρ hMu hM (fun _ _ ↦ rfl) hlim).2 hFw, ?_⟩
  rw [(imInnerSymplecticForm F).index_floerConformalSobolevOperator_eq_of_tendsto_zero hρ hMu hM
    (fun _ _ ↦ rfl) hlim hFw, hind, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

end TauCeti.SymplecticForm
