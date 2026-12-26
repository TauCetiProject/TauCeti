/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev

/-!
# The ends of a solution of the associativity family solve the end equations

Associativity of the pair-of-pants product counts the members of the associativity family
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` on spheres with three input ends
at the moving punctures `c_i = associativityCenter f τ i`, of complex scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`, the end `e` being read in the chart `TauCeti.Floer.movingEndChart c a e`. Beyond the height
`2` of every end the member `K_τ` is `H_e(t) dt` in the chart of the end: the input Hamiltonian
`H_i` at the input end `i`
(`TauCeti.Floer.associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm`) and `Hout` at
the output end
(`TauCeti.Floer.associativityPerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_inf`).
So the readings of a solution in the end charts solve the Floer equations of the end data, the end
Hamiltonian of the output end in its chart being `H'_∞(t, y) = -Hout(-t, y)`. The a priori
estimates near configurations broken at the output end
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Limit`) and at an input
end (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.InputEnd.Limit`) take
this as their end equations. The target is a symplectic vector space.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `isComplexLinearMap_perturbedFDeriv_comp_movingEndChart_of_associativity`: beyond the height
  `max R₁ 2` of every end, where `J` is the end family `J_e(t)`, the reading of a solution of
  `K_τ` in the chart of the end solves the Floer equation of the end data.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends.
-/

public section

open Set Function TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.SymplecticForm

open Floer Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- **The ends of a solution of the associativity family solve the Floer equations of the end
data.** Let `L > 2`, let the input Hamiltonians `H i` and the output Hamiltonian `Hout` be of
period one and jointly `C²`, and let the structures `J`, read in the chart of an end `e` of the
sphere with moving input ends of the member `τ`, be a family `J_e(t)` beyond the height `R₁`. If
`w`, `C¹` on the plane `U` minus the centers, solves the Floer equation of the member `K_τ` there,
then beyond the height `max R₁ 2` its reading in the chart of the end `e` solves the Floer equation
of the end data: `(J_i, 0, H_i)` on the input end `i` and `(J_∞, 0, H'_∞)`,
`H'_∞(t, y) = -Hout(-t, y)`, on the output end. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_movingEndChart_of_associativity
    (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (e : Option (Fin 3)) {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) e ζ) = Je ζ.2)
    {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hwF : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        w z = 0)
    {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Je ζ.2 ((w ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) e) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ e.elim (fun t y ↦ -Hout (-t) y) H z.2)
        (w ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) e) ζ : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hU := (isWeight_movingEndsWeight
    (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)).isOpen
  have hmem := movingEndChart_mem_of_one_lt (e := e) (fun i _ ↦ ha i) hsep hout
    (one_lt_two.trans_le (le_of_max_le_right hζ))
  refine (ω.floerOperator_eq_zero_iff (fun p y ↦ Je p.2 y) _ _ _ ζ).1 ?_
  cases e with
  | none =>
    -- On the output end the member reads as `Hout(t) dt` through the identity `w ↦ 0 + 1 w`.
    have h := floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero_of_le ω hU
      (q := inf) (c := 0) one_ne_zero (H := fun _ ↦ Hout) (T₀ := max R₁ 2)
      (fun w y hw ↦ associativityPerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_inf
        (H := H) (G := G) (G' := G') hL τ hHout (le_of_max_le_right hw) y)
      hHout hHouts (fun ζ hζ ↦ by
        rw [TauCeti.Complex.realChart_zero_add_one_mul, ← movingEndChart_none]
        exact hJeq ζ (le_of_max_le_left hζ)) hw hwF hζ
      (by rwa [TauCeti.Complex.realChart_zero_add_one_mul, ← movingEndChart_none])
    rwa [TauCeti.Complex.realChart_zero_add_one_mul_eq_id, Function.comp_id, ← movingEndChart_none,
      positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf] at h
  | some i =>
    -- On the input end `i` the member reads as `H_i(t) dt` through `w ↦ c_i + a_i w`.
    have h := floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero_of_le ω hU
      (q := zero) (ha i) (H := fun _ ↦ H i) (T₀ := max R₁ 2)
      (fun w y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm
        (Hout := Hout) (G := G) (G' := G') hL τ (hH i) (le_of_max_le_right hw) y)
      (hH i) (hHs i) (fun ζ hζ ↦ by
        rw [realChart_add_mul_positiveEndChart_zero, ← movingEndChart_some]
        exact hJeq ζ (le_of_max_le_left hζ)) hw hwF hζ
      (by rwa [realChart_add_mul_positiveEndChart_zero, ← movingEndChart_some])
    rwa [Function.comp_assoc, realChart_add_mul_comp_positiveEndChart_zero, ← movingEndChart_some,
      positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero] at h

end TauCeti.SymplecticForm
