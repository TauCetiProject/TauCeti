/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology

/-!
# The linearized Floer operator on the ends of the pair of pants

Let `K` be the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation` of period-one
Hamiltonians `H_q` on the three ends of `S = ℂ ∖ {0, 1}`, with values in a symplectic vector
space `(V, ω)`, and let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on `S` for structures
`J(z, x)`. The linearized operator `D_u` along `u` (`TauCeti.SymplecticForm.floerLinearization`)
is written in the global coordinate `z = s + i t` of `ℂ`. Its Fredholm theory is governed by the
ends, where `u` converges to the asymptotic orbits and `D_u` to the translation-invariant operator
of the orbit (`TauCeti.Geometry.Symplectic.Floer.EndLinearization`); there the natural coordinates
are those of the positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`), in which every end
is a positive half-cylinder.

This file identifies the operator `D_u` read on the far part `s ≥ 2` of an end with the
linearized operator of a Floer half-cylinder. In the positive end chart the datum `K` is
`H'_q(t) dt` for the end Hamiltonian `H'_q(t, x) = ±H_q(±t, x)`
(`TauCeti.Floer.positiveEndHamiltonian`), so the linearized operator along `u ∘ φ'_q` in the
direction `ξ ∘ φ'_q` is that of the cylindrical datum `K_s = 0`, `K_t = H'_q(t)` with the
structures `J(φ'_q(s, t), ·)`. It is `a D_u ξ - b J D_u ξ` at `φ'_q(s, t)`, where `a + i b` is
the complex derivative of `φ'_q`
(`TauCeti.SymplecticForm.floerLinearization_comp_positiveEndChart`). Away from solutions the
Floer operators correspond in the same way
(`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart`), so that the end of a solution
solves the Floer equation of the end datum
(`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_zero_of_two_le`), and the
zeroth-order parts of the linearized operators differ from this correspondence by the term
`-b (dJ(·)) F(u)` in the Floer operator `F(u)`
(`TauCeti.SymplecticForm.floerLinearizationCoeff_comp_positiveEndChart_eq_sub`); the Floer
operator `F(u)` times the conformal scale of the chart is bounded by `1 + ‖J‖` times that of the
end datum (`TauCeti.SymplecticForm.positiveEndChartScale_mul_norm_floerOperator_le`). Only the
regularity of the end Hamiltonian `H_q` in the target point is used: when it is `C²`, the
Hamiltonian vector fields of the components of `K` on the end are differentiable
(`TauCeti.SymplecticForm.differentiableAt_hamiltonianVectorField_perturbation_positiveEndChart`).
Since `a - b J` multiplies the form
`g(v, v) = ω(v, J v)` by `a² + b² = det dφ'_q`, the `L²` norms of the two operators, measured by
`g`, correspond under the change of variables `φ'_q`
(`TauCeti.SymplecticForm.integral_associatedBilinForm_floerLinearization_image`). This is the form
in which the estimates of the linearized operator on a cylindrical end apply to the pair of
pants.

The same holds for the energy density of a covector field: if `‖J(z, u z)‖ ≤ B` at `z = φ'_q ζ`,
then `|det dφ'_q(ζ)| ‖g(φ'_q ζ)‖²` is at most `(1 + B)²` times the energy density at `ζ` of the
pulled-back form (`TauCeti.Floer.abs_det_mul_norm_sq_le_mul_sobolevDensity_positiveEndChart`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  and Section 8.1.
-/

public section

open Filter Function TauCeti.ThricePuncturedSphere
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ}

/-- Where `K = H_q(t) dt` on the end `q` and the Hamiltonians `H_q(t)` are `C²`, the Hamiltonian
vector fields of the components of `K` at the point `φ'_q(ζ)` of the end are differentiable. -/
theorem differentiableAt_hamiltonianVectorField_perturbation_positiveEndChart
    (ω : SymplecticForm V) {K : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hHs : ∀ t, ContDiff ℝ 2 (H q t)) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (v : ℂ)
    (y : V) :
    DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v)) y := by
  simp only [perturbation_positiveEndChart_eq_mul_of_le hKH hζ]
  rw [funext (ω.hamiltonianVectorField_const_mul _ _)]
  exact ((ω.contDiff_hamiltonianVectorField (n := 1) (hHs _)).differentiable
    (by norm_num) _).const_smul _

/-- On the far part `s ≥ 2` of the end `q`, where the Hamiltonians `H_q(t)` are `C²`, the
components of the pair-of-pants perturbation at `φ'_q(ζ)` and their Hamiltonian vector fields are
differentiable near the point `y`, as the transformation laws under `φ'_q` require, and the
pullback of the perturbation along `φ'_q` at `ζ` is the cylindrical datum `H'_q(t) dt` of the end
Hamiltonian. -/
private theorem pairOfPantsPerturbation_positiveEndChart_of_two_le (ω : SymplecticForm V)
    {q : Puncture} (hH : Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H q t)) {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (y : V) :
    (∀ v : ℂ, ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ (fun x ↦
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v) x) ∧
    (∀ v : ℂ, DifferentiableAt ℝ (ω.hamiltonianVectorField fun x ↦
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v) y) ∧
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineReal ζ = (fun _ ↦ 0) ∧
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineImag ζ = positiveEndHamiltonian H q ζ.2 := by
  -- Beyond the height `2` the perturbation is `H_q(t) dt` on the end `q`.
  have hKH (w : ℂ) (x : V) (hw : 2 ≤ q.endSign * (q.endCoord w).re) :
      pairOfPantsPerturbation H w x = H q (q.endCoord w).im x • q.endAngularForm w :=
    pairOfPantsPerturbation_eq_smul_endAngularForm hw x
  exact ⟨fun v ↦ .of_forall (differentiableAt_perturbation_positiveEndChart hKH
      (fun t ↦ (hHs t).differentiable (by norm_num)) hζ v),
    fun v ↦ ω.differentiableAt_hamiltonianVectorField_perturbation_positiveEndChart hKH hHs hζ v y,
    funext (perturbationPullback_positiveEndChart_stdComplexLineReal_of_le hKH hζ),
    funext (perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH hH hζ)⟩

/-- **The linearized operator of the pair of pants on its ends.** Let `u` solve the Floer
equation for the pair-of-pants perturbation of period-one Hamiltonians `H_q` at the point
`φ'_q(ζ)` of the end `q`, with `ζ = (s, t)` and `s ≥ 2`, where `φ'_q` is the positive end chart,
and let each `H_q(t)` be `C²` on `V`.
Read in this chart, the linearized operator along `u ∘ φ'_q` in the direction `ξ ∘ φ'_q`, for the
cylindrical datum `H'_q(t) dt` of the end Hamiltonian and the structures `J(φ'_q(·), ·)`, is
`a D_u ξ - b J D_u ξ`, where `D_u ξ` is the linearized operator in the global coordinate at
`φ'_q(ζ)` and `(a, b) = dφ'_q (1, 0)`. -/
theorem floerLinearization_comp_positiveEndChart (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) {q : Puncture} (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u ξ : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hξ : DifferentiableAt ℝ ξ (positiveEndChart q ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerLinearization
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q)
        (ξ ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • ω.floerLinearization
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u ξ (positiveEndChart q ζ) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 •
          J (positiveEndChart q ζ) (u (positiveEndChart q ζ)) (ω.floerLinearization
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            u ξ (positiveEndChart q ζ)) := by
  obtain ⟨hK, hX, h₀, hH'⟩ :=
    ω.pairOfPantsPerturbation_positiveEndChart_of_two_le (hH q) hHs hζ (u (positiveEndChart q ζ))
  -- The pullback along the positive end chart is the cylindrical datum `H'_q(t) dt` of the end
  -- Hamiltonian, and the linearized operator at `ζ` sees the datum only at `ζ`.
  refine Eq.trans ?_ (ω.floerLinearization_perturbationPullback
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_positiveEndChart q ζ) hu hξ (hK 1) (hK Complex.I) (hX 1)
    (hX Complex.I) ((floerOperator_eq_zero_iff ω J _ _ u _).2 hfl))
  rw [floerLinearization_def, floerLinearization_def, h₀, hH']

/-- **The zeroth-order part of the linearized operator on an end, off solutions.** Let `u` be
differentiable at the point `φ'_q(ζ)` of the end `q`, with `ζ = (s, t)` and `s ≥ 2`, where the
perturbation is the pair-of-pants perturbation of period-one Hamiltonians `H_q` with each `H_q(t)`
of class `C²`. Read in the positive end chart, the zeroth-order part of the linearized operator of
the end datum `H'_q(t) dt` along `u ∘ φ'_q` is `a C - b J C - b (dJ(·)) F(u)`, where `C` is the
zeroth-order part in the coordinate of `ℂ`, `J = J(φ'_q ζ, u (φ'_q ζ))`, `dJ` is the target
derivative of `J(φ'_q ζ, ·)`, `F(u)` is the Floer operator at `φ'_q ζ` and
`(a, b) = dφ'_q (1, 0)`. The last term vanishes where `u` solves the Floer equation. -/
theorem floerLinearizationCoeff_comp_positiveEndChart_eq_sub (ω : SymplecticForm V)
    {q : Puncture} (hH : Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ)) :
    ω.floerLinearizationCoeff
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • ω.floerLinearizationCoeff
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart q ζ) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 •
          ((J (positiveEndChart q ζ)
              (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap.comp
            (ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
              u (positiveEndChart q ζ))) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 •
          (fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
            (u (positiveEndChart q ζ))).flip
            (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
              u (positiveEndChart q ζ)) := by
  obtain ⟨hK, hX, h₀, hH'⟩ :=
    ω.pairOfPantsPerturbation_positiveEndChart_of_two_le hH hHs hζ (u (positiveEndChart q ζ))
  -- The pullback along the positive end chart is the cylindrical datum `H'_q(t) dt`, and the
  -- zeroth-order part at `ζ` sees the datum only at `ζ`.
  refine Eq.trans ?_ (ω.floerLinearizationCoeff_perturbationPullback_eq_sub
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_positiveEndChart q ζ) hu (hK 1) (hK Complex.I) (hX 1)
    (hX Complex.I))
  exact ω.floerLinearizationCoeff_congr_data _ rfl h₀.symm hH'.symm

/-- **The Floer operator on an end.** Let `u` be differentiable at the point `φ'_q(ζ)` of the
end `q`, with `ζ = (s, t)` and `s ≥ 2`, where the perturbation is the pair-of-pants perturbation of
period-one Hamiltonians `H_q` with each `H_q(t)` of class `C²`. Read in the positive end chart, the
Floer operator of the end datum `H'_q(t) dt` along `u ∘ φ'_q` is `a F - b J F`, where `F` is the
Floer operator in the coordinate of `ℂ` at `φ'_q ζ`, `J = J(φ'_q ζ, u (φ'_q ζ))` and
`(a, b) = dφ'_q (1, 0)`. -/
theorem floerOperator_comp_positiveEndChart (ω : SymplecticForm V)
    {q : Puncture} (hH : Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ)) :
    ω.floerOperator
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • ω.floerOperator
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart q ζ) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 • J (positiveEndChart q ζ)
          (u (positiveEndChart q ζ)) (ω.floerOperator
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            u (positiveEndChart q ζ)) := by
  obtain ⟨hK, -, h₀, hH'⟩ :=
    ω.pairOfPantsPerturbation_positiveEndChart_of_two_le hH hHs hζ (u (positiveEndChart q ζ))
  refine Eq.trans ?_ (ω.floerOperator_perturbationPullback
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_positiveEndChart q ζ) hu (hK 1).self_of_nhds
    (hK Complex.I).self_of_nhds)
  rw [floerOperator_def, floerOperator_def, h₀, hH']

/-- **The end of a Floer pair of pants solves the Floer equation of the end datum.** At the
point `φ'_q(ζ)` of the end `q` with `ζ = (s, t)` and `s ≥ 2`, let the structures be `J_q(t)` and
the perturbation be the pair-of-pants perturbation of a period-one Hamiltonian `H_q` with each
`H_q(t)` of class `C²`. If `u` is differentiable at `φ'_q(ζ)` and solves the Floer equation there,
then `u ∘ φ'_q` solves the Floer equation of the end datum `H'_q(t) dt` at `ζ`. Only the
Hamiltonian `H_q` of this end enters, whereas
`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_zero`, for perturbations equal to
`H_q(t) dt` far out on every end, asks every `H_q` to be periodic and differentiable. -/
theorem floerOperator_comp_positiveEndChart_eq_zero_of_two_le (ω : SymplecticForm V)
    {q : Puncture} (hH : Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {Jq : ℝ → V → AlmostComplexStructure V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hJ : J (positiveEndChart q ζ) = Jq ζ.2)
    (hKs : Ks (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
      (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1)
    (hKt : Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
      (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) (u ∘ positiveEndChart q) ζ = 0 := by
  rw [ω.perturbedFDeriv_congr u
    (Ks' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    hKs hKt] at hF
  have h := ω.floerOperator_comp_positiveEndChart (J := J) hH hHs hζ hu
  rw [(floerOperator_eq_zero_iff ω J _ _ u _).2 hF, smul_zero, map_zero, smul_zero,
    sub_zero] at h
  rw [← h]
  simp only [floerOperator_def, hJ]

/-- **The Floer operator on an end, scaled by the chart.** Under the hypotheses of
`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart`, the Floer operator `F` in the
coordinate of `ℂ` at `φ'_q ζ`, times the conformal scale `r` of the chart, has norm at most
`(1 + ‖J‖) ‖F_end‖`, where `F_end` is the Floer operator of the end datum along `u ∘ φ'_q` at `ζ`
and `J = J(φ'_q ζ, u (φ'_q ζ))`: `r² F = a F_end + b J F_end` with `|a|, |b| ≤ r`. -/
theorem positiveEndChartScale_mul_norm_floerOperator_le (ω : SymplecticForm V)
    {q : Puncture} (hH : Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ)) :
    positiveEndChartScale q ζ * ‖ω.floerOperator
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (positiveEndChart q ζ)‖ ≤
      (1 + ‖(J (positiveEndChart q ζ)
          (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) *
        ‖ω.floerOperator
          (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q)
          ζ‖ := by
  have hFe := ω.floerOperator_comp_positiveEndChart (J := J) hH hHs hζ hu
  rw [stdComplexLineReal] at hFe
  rw [hFe]
  exact (J _ _).mul_norm_le_mul_norm_smul_sub_smul
    (sq_positiveEndChartScale_eq_sq_add_sq q ζ).symm (positiveEndChartScale_pos q ζ) _

end TauCeti.SymplecticForm

namespace TauCeti.Floer

/-- **The `L²` density on the band of an end.** If `‖J(z, u z)‖ ≤ B` at the point `z = φ'_q ζ`,
then `|det dφ'_q(ζ)| ‖g(φ'_q ζ)‖²` is at most `(1 + B)²` times the energy density at `ζ` of the
pulled-back form: the positive end chart `φ'_q` is the real chart of a holomorphic map. -/
theorem abs_det_mul_norm_sq_le_mul_sobolevDensity_positiveEndChart {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (u : ℝ × ℝ → V) (g : ℝ × ℝ → V →L[ℝ] ℝ)
    (q : Puncture) {ζ : ℝ × ℝ} {B : ℝ}
    (hB : ‖(J (positiveEndChart q ζ)
      (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B) :
    |(fderiv ℝ (positiveEndChart q) ζ).det| * ‖g (positiveEndChart q ζ)‖ ^ 2 ≤
      (1 + B) ^ 2 * sobolevDensity (covectorPullback (positiveEndChart q)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ := by
  have hφ := positiveEndChart_eq_realChart q
  have hf : HasDerivAt (fun w ↦ q.cylindricalEndLift ((q.endSign : ℂ) * w)) _
      (Complex.equivRealProdCLM.symm ζ) :=
    (q.hasDerivAt_cylindricalEndLift _).comp _
      ((hasDerivAt_id (Complex.equivRealProdCLM.symm ζ)).const_mul (q.endSign : ℂ))
  have h := abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart hf
    (by rw [← hφ]; exact det_fderiv_positiveEndChart_pos q ζ) J u g (B := B) (by rwa [← hφ])
  rwa [← hφ] at h

end TauCeti.Floer
