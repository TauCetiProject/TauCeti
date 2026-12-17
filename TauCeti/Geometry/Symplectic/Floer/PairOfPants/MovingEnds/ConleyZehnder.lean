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
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian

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
`(π / 2) ‖y‖²` on every end, that is `-(b / 2) ‖y‖²` for the slope `b = -π`, along the constant
map `0`: its operator is Fredholm of index `0`
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq`), and
the origin has Conley–Zehnder index `n` as an orbit of an input Hamiltonian and `-n` as an orbit of
the output end Hamiltonian `(-π / 2) ‖y‖²`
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

## Main results

* `isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_of_movingEnds`
  (in the namespace `TauCeti.SymplecticForm`): the index formula on spheres with moving input ends,
  with the complex structure `i`, along maps whose ends are the orbits.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the operators of punctured spheres in terms of the
  Conley–Zehnder indices of their ends, and the associativity of the pair-of-pants product through
  families of four-punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Chapter 10, on the index of glued Cauchy–Riemann operators.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ι : Type*} {c a : ι → ℂ}

/-! ### The model ends -/

omit [FiniteDimensional ℂ F] in
/-- The model Hamiltonian `-(-π / 2) ‖y‖² = (π / 2) ‖y‖²`, of slope `-π`, is jointly smooth. -/
private theorem contDiff_uncurry_model {n : WithTop ℕ∞} :
    ContDiff ℝ n (uncurry fun (_ : ℝ) (y : F) ↦ -(-π) / 2 * ‖y‖ ^ 2) :=
  contDiff_uncurry_mul_norm_sq ℂ _

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The output end Hamiltonian `t ↦ -(π / 2) ‖y‖²` of the model is `(-π / 2) ‖y‖²`. -/
private theorem neg_model_output :
    (fun (t : ℝ) (y : F) ↦ -(fun (_ : ℝ) (y : F) ↦ -(-π) / 2 * ‖y‖ ^ 2) (-t) y) =
      fun _ y ↦ -π / 2 * ‖y‖ ^ 2 := by
  funext t y
  ring

/-- The origin, as an orbit of the input model Hamiltonian `(π / 2) ‖y‖²`, has Conley–Zehnder
index `n`. -/
private theorem orbitConleyZehnderIndex_model_input
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ -(-π) / 2 * ‖y‖ ^ 2)) :
    (imInnerSymplecticForm F).orbitConleyZehnderIndex hH
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : F)) = Module.finrank ℂ F := by
  rw [orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (k := 0)
    ⟨by push_cast; linarith [pi_pos], by push_cast; linarith [pi_pos]⟩]
  push_cast
  ring

/-- The origin, as an orbit of the output end Hamiltonian `t ↦ -(π / 2) ‖y‖²` of the model, has
Conley–Zehnder index `-n`. -/
private theorem orbitConleyZehnderIndex_model_output
    (hH : ContDiff ℝ 2 (uncurry fun (t : ℝ) (y : F) ↦
      -(fun (_ : ℝ) (y : F) ↦ -(-π) / 2 * ‖y‖ ^ 2) (-t) y)) :
    (imInnerSymplecticForm F).orbitConleyZehnderIndex hH
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : F)) = -(Module.finrank ℂ F : ℝ) := by
  rw [orbitConleyZehnderIndex_congr _ hH continuous_const (contDiff_uncurry_mul_norm_sq ℂ (-π / 2))
    continuous_const neg_model_output rfl, orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (k := -1)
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
Hamiltonians `(π / 2) ‖y‖²` along the constant map `0`, change the output Hamiltonian to `Hout`.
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
      MemLp (movingEndsCoeff c a (fun _ _ y ↦ -(-π) / 2 * ‖y‖ ^ 2) Hout w) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠ c j}) ∧
      (movingEndsOperator c a (fun _ _ y ↦ -(-π) / 2 * ‖y‖ ^ 2) Hout w).IsFredholm ∧
      ((movingEndsOperator c a (fun _ _ y ↦ -(-π) / 2 * ‖y‖ ^ 2) Hout w).index : ℝ) =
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
      (H := fun _ _ y ↦ -(-π) / 2 * ‖y‖ ^ 2) (G := fun _ y ↦ -(-π) / 2 * ‖y‖ ^ 2)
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
/-- The Hamiltonians `H i` on the ends in `s` and the model `(π / 2) ‖y‖²` on the others are of
period one and jointly `C³` when the `H i` are. -/
private theorem periodic_and_contDiff_piecewise_model {H : ι → ℝ → F → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i))) (s : Finset ι)
    (j : ι) :
    Periodic (s.piecewise H (fun _ _ y ↦ -(-π) / 2 * ‖y‖ ^ 2) j) 1 ∧
      ContDiff ℝ 3 (uncurry (s.piecewise H (fun _ _ y ↦ -(-π) / 2 * ‖y‖ ^ 2) j)) := by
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
      MemLp (movingEndsCoeff c a (s.piecewise H fun _ _ y ↦ -(-π) / 2 * ‖y‖ ^ 2) Hout w) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠ c j}) ∧
      (movingEndsOperator c a (s.piecewise H fun _ _ y ↦ -(-π) / 2 * ‖y‖ ^ 2) Hout w).IsFredholm ∧
      ((movingEndsOperator c a (s.piecewise H fun _ _ y ↦ -(-π) / 2 * ‖y‖ ^ 2) Hout w).index : ℝ) =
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
    have hGi : s.piecewise H (fun _ _ y ↦ -(-π) / 2 * ‖y‖ ^ 2) i = fun _ y ↦ -(-π) / 2 * ‖y‖ ^ 2 :=
      Finset.piecewise_eq_of_notMem _ _ _ hi
    have hb' : ∀ k : ℤ, -π ≠ 2 * π * k := ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1)
      ⟨by push_cast; linarith [pi_pos], by push_cast; linarith [pi_pos]⟩
    obtain ⟨⟨Λm, hXm, hndm⟩, -, -⟩ :=
      exists_endData_movingEnds_div_two_mul_norm_sq (F := F) (b := fun _ : ι ↦ -π) (bout := -π)
        (fun _ ↦ hb') hb'
    have hXG : LipschitzWith (Λm i)
        ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
          (s.piecewise H (fun _ _ y ↦ -(-π) / 2 * ‖y‖ ^ 2) i)) := by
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

end TauCeti.SymplecticForm
