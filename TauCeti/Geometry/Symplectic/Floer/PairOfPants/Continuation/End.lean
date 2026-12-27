/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator

/-!
# The linearized operator of a pair of pants with continuation necks on its ends

Let `K = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L` be the pair-of-pants
perturbation with continuation necks at the positions `L_q`, from inner Hamiltonians `G_q` to outer
Hamiltonians `H_q`, on `S = ℂ ∖ {0, 1}` with values in a symplectic vector space `(V, ω)`. On the
end `q`, beyond the collar `σ ≤ 2` of its signed longitudinal coordinate `σ`, it is
`C_q(σ - L_q, t) dt` for the continuation homotopy `C_q` from `G_q` to `H_q`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_two_le`). So, read in
the positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`), it is the cylindrical datum
`C'_q(s - L_q, t) dt` of the continuation homotopy `C'_q` from `G'_q` to `H'_q`, the end
Hamiltonians of the positive end (`TauCeti.Floer.positiveEndHamiltonian`)
(`perturbationPullback_positiveEndChart_pairOfPantsContinuationPerturbation_stdComplexLineReal` and
`perturbationPullback_positiveEndChart_pairOfPantsContinuationPerturbation_stdComplexLineImag`, in
the namespace `TauCeti.Floer`).
This is the datum of a continuation cylinder from `G'_q` to `H'_q` translated by `L_q`: as the neck
position `L_q` tends to infinity, the pair of pants with continuation necks breaks into a pair of
pants with end Hamiltonians `G` and continuation cylinders on its ends.

This file identifies the linearized operator `D_u` along a map `u` of `S`, read on the far part
`s ≥ 2` of the end `q`, with the linearized operator of this translated continuation datum along
`u ∘ φ'_q`, as `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Linearization` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model` do for the pair-of-pants
perturbation, whose end data do not depend on `s`:

* the chart turns the Floer operator `F(u)` into the Floer operator `a F(u) - b J F(u)` of the
  continuation datum along `u ∘ φ'_q`, where `a + i b` is the complex derivative of `φ'_q`
  (`floerOperator_pairOfPantsContinuationPerturbation_comp_positiveEndChart`, in the namespace
  `TauCeti.SymplecticForm`);
* at solutions of the Floer equation the chart turns the linearized operator of the continuation
  datum into `a D_u ξ - b J D_u ξ`, where `a + i b` is the complex derivative of `φ'_q`
  (`floerLinearization_pairOfPantsContinuationPerturbation_comp_positiveEndChart`, in the
  namespace `TauCeti.SymplecticForm`),
  and its zeroth-order part into `(a - b J) C`
  (`floerLinearizationCoeff_pairOfPantsContinuationPerturbation_comp_positiveEndChart_apply`, in the
  namespace `TauCeti.SymplecticForm`); off solutions the zeroth-order parts differ by the term
  `-b (dJ(·)) F(u)` in the Floer operator `F(u)`
  (`floerLinearizationCoeff_pairOfPantsContinuationPerturbation_comp_positiveEndChart_eq_sub`, in
  the namespace `TauCeti.SymplecticForm`);
* at solutions of the Floer equation the coefficient field on conformal jets of the cylindrical
  weight, composed with the jet coefficient of the transfer along `φ'_q`, is `r⁻¹ (a + b J)`
  composed with the coefficient field on jets of the linearized operator of the continuation datum
  along `u ∘ φ'_q`
  (`floerConformalJetCoeff_pairOfPantsContinuationPerturbation_comp_transferCoeff`,
  in the namespace `TauCeti.SymplecticForm`), and off solutions they differ by at most
  `(1 + ‖J‖)² ‖dJ‖ ‖F_end‖`
  (`norm_floerConformalJetCoeff_pairOfPantsContinuationPerturbation_comp_transferCoeff_sub_le`,
  in the namespace `TauCeti.SymplecticForm`);
* if `u` solves the Floer equation at `φ'_q(ζ)`, near `ζ` the map `u ∘ φ'_q` is the translate
  `v(s - L_q, t)` of a map `v` of the cylinder, and the structure at `φ'_q(ζ)` is `J_q(t)`, the
  coefficient field on jets above is that of the continuation cylinder from `G'_q` to `H'_q`
  along `v`, at `(s - L_q, t)`
  (`floerConformalJetCoeff_pairOfPantsContinuationPerturbation_comp_transferCoeff_eq_comp`, in the
  namespace `TauCeti.SymplecticForm`).

Read in the end chart, the coefficient field of the pair of pants with continuation necks along a
solution of the Floer equation is thus, beyond the collar, that of the continuation cylinder
translated by `L_q`, up to the invertible rotation `r⁻¹ (a + b J)` of the chart; along any other
map it is so up to the error bound above. This is the comparison beyond the neck that the additivity
of the index under gluing a cylinder operator into an end of the pair-of-pants operator
(`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`) asks for, with
the neck position `L_q` as twice the gluing length.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and its compatibility with
  continuation maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on the linearized operator of continuation cylinders.
-/

public section

noncomputable section

open Function TauCeti.ThricePuncturedSphere
open scoped Topology

namespace TauCeti.Floer

variable {M : Type*} {G H : Puncture → ℝ → M → ℝ} {L : Puncture → ℝ}

/- The operators at a point `ζ` see the data only at `ζ`. At the point `φ'_q(ζ)` of the end `q`,
with `ζ.1 ≥ 2`, the datum with continuation necks agrees with the pair-of-pants perturbation of the
Hamiltonians frozen at the height `ζ.1`, which are `t ↦ C_q(ζ.1 - L_q, t)` on the end `q`; and the
end Hamiltonian of these frozen Hamiltonians is the continuation datum `C'_q(ζ.1 - L_q, ·)` at `ζ`.
So the statements below are the corresponding statements for the pair-of-pants perturbation of the
frozen Hamiltonians (`TauCeti.SymplecticForm.floerLinearization_comp_positiveEndChart`,
`TauCeti.SymplecticForm.floerLinearizationCoeff_comp_positiveEndChart_eq_sub`,
`TauCeti.SymplecticForm.floerLinearizationCoeff_comp_positiveEndChart_apply`,
`TauCeti.SymplecticForm.floerConformalJetCoeff_positiveEndChart_comp_transferCoeff`,
`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_positiveEndChart_comp_transferCoeff_sub_le`).
-/

/-- The Hamiltonians of the end `q` frozen at the longitudinal coordinate `σ`: the continuation
homotopy `t ↦ C_q(σ - L_q, t)` from `G_q` to `H_q` on the end `q`, and zero on the other ends. -/
private def frozenNeckHamiltonian (G H : Puncture → ℝ → M → ℝ) (L : Puncture → ℝ) (q : Puncture)
    (σ : ℝ) : Puncture → ℝ → M → ℝ :=
  update (fun _ _ _ ↦ 0) q fun t x ↦ continuationHomotopy (G q) (H q) (σ - L q, t) x

private theorem frozenNeckHamiltonian_self (q : Puncture) (σ : ℝ) :
    frozenNeckHamiltonian G H L q σ q = fun t x ↦ continuationHomotopy (G q) (H q) (σ - L q, t) x :=
  update_self ..

private theorem periodic_frozenNeckHamiltonian {q : Puncture} (hG : Periodic (G q) 1)
    (hH : Periodic (H q) 1) (σ : ℝ) (r : Puncture) :
    Periodic (frozenNeckHamiltonian G H L q σ r) 1 := by
  obtain rfl | hr := eq_or_ne r q
  · rw [frozenNeckHamiltonian_self]
    exact fun t ↦ funext fun x ↦ congrFun (continuationHomotopy_add_one hG hH (σ - L r) t) x
  · rw [frozenNeckHamiltonian, update_of_ne hr]
    exact fun _ ↦ rfl

/-- The end Hamiltonian of the frozen Hamiltonians in the positive end chart of `q` is the
continuation homotopy from `G'_q` to `H'_q` at `(σ - L_q, t)`. -/
private theorem positiveEndHamiltonian_frozenNeckHamiltonian (q : Puncture) (σ t : ℝ) :
    positiveEndHamiltonian (frozenNeckHamiltonian G H L q σ) q t =
      continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
        (σ - L q, t) := by
  funext x
  simp only [positiveEndHamiltonian_apply, frozenNeckHamiltonian_self, continuationHomotopy_def]
  ring

/-- At a point `φ'_q(ζ)` of the end `q` beyond the collar, the datum with continuation necks is
the pair-of-pants perturbation of the Hamiltonians frozen at the height `ζ.1`. -/
private theorem pairOfPantsContinuationPerturbation_positiveEndChart {q : Puncture} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (x : M) :
    pairOfPantsContinuationPerturbation G H L
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x =
      pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x := by
  have hσ := endSign_mul_re_endCoord_positiveEndChart q ζ
  rw [pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_two_le (by rwa [hσ]),
    pairOfPantsPerturbation_eq_smul_endAngularForm (by rwa [hσ]), frozenNeckHamiltonian_self, hσ]

/-- Beyond the collar, the pullback of the datum with continuation necks along the positive end
chart at `ζ` is that of the pair-of-pants perturbation of the Hamiltonians frozen at `ζ.1`. -/
private theorem perturbationPullback_positiveEndChart_pairOfPantsContinuationPerturbation_eq
    {q : Puncture} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) (v : ℝ × ℝ) (x : M) :
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) v ζ x =
      perturbationPullback (positiveEndChart q)
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x Complex.I) v ζ x := by
  simp only [perturbationPullback_apply, pairOfPantsContinuationPerturbation_positiveEndChart hζ]

/-- The components of the datum with continuation necks at a point `φ'_q(ζ)` beyond the collar are
those of the pair-of-pants perturbation of the frozen Hamiltonians. -/
private theorem pairOfPantsContinuationPerturbation_components_positiveEndChart {q : Puncture}
    {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) (v : ℂ) :
    (fun x ↦ pairOfPantsContinuationPerturbation G H L
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v) =
      fun x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v :=
  funext fun x ↦ by rw [pairOfPantsContinuationPerturbation_positiveEndChart hζ]

/-- **The datum with continuation necks in an end chart sends `∂_s` to `0`.** Beyond the collar of
the end `q`, the pullback of the pair-of-pants perturbation with continuation necks along the
positive end chart sends `∂_s` to `0`. -/
theorem perturbationPullback_positiveEndChart_pairOfPantsContinuationPerturbation_stdComplexLineReal
    {q : Puncture} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) (x : M) :
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) stdComplexLineReal ζ x = 0 := by
  rw [perturbationPullback_positiveEndChart_pairOfPantsContinuationPerturbation_eq hζ]
  exact perturbationPullback_positiveEndChart_stdComplexLineReal_of_le
    (fun _ _ hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw _) hζ x

/-- **The datum with continuation necks in an end chart sends `∂_t` to the translated continuation
homotopy.** Beyond the collar of the end `q`, for Hamiltonians `G_q`, `H_q` of period one, the
pullback of the pair-of-pants perturbation with continuation necks along the positive end chart
sends `∂_t` at `ζ = (s, t)` to the continuation homotopy `C'_q(s - L_q, t)` from the end
Hamiltonian `G'_q` to `H'_q` of the positive end. -/
theorem perturbationPullback_positiveEndChart_pairOfPantsContinuationPerturbation_stdComplexLineImag
    {q : Puncture} (hG : Periodic (G q) 1) (hH : Periodic (H q) 1) {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (x : M) :
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) stdComplexLineImag ζ x =
      continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
        (ζ.1 - L q, ζ.2) x := by
  rw [perturbationPullback_positiveEndChart_pairOfPantsContinuationPerturbation_eq hζ,
    perturbationPullback_positiveEndChart_stdComplexLineImag_of_le
      (fun _ _ hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw _)
      (periodic_frozenNeckHamiltonian hG hH ζ.1 q) hζ x,
    positiveEndHamiltonian_frozenNeckHamiltonian]

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G H : Puncture → ℝ → V → ℝ} {L : Puncture → ℝ}

omit [FiniteDimensional ℝ V] in
private theorem contDiff_frozenNeckHamiltonian {q : Puncture} (hGs : ∀ t, ContDiff ℝ 2 (G q t))
    (hHs : ∀ t, ContDiff ℝ 2 (H q t)) (σ t : ℝ) :
    ContDiff ℝ 2 (frozenNeckHamiltonian G H L q σ q t) := by
  rw [frozenNeckHamiltonian_self]
  simp only [continuationHomotopy_def]
  exact (hGs t).add (contDiff_const.mul ((hHs t).sub (hGs t)))

/-- At a point `φ'_q(ζ)` beyond the collar, the Floer equation of the datum with continuation
necks is that of the pair-of-pants perturbation of the frozen Hamiltonians. -/
private theorem perturbedFDeriv_pairOfPantsContinuationPerturbation_positiveEndChart
    (ω : SymplecticForm V) {q : Puncture} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) :
    ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart q ζ) =
      ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x Complex.I) u (positiveEndChart q ζ) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [perturbedFDeriv_apply, pairOfPantsContinuationPerturbation_positiveEndChart hζ]

/-- At a point `φ'_q(ζ)` beyond the collar, the Floer operator of the datum with continuation
necks is that of the pair-of-pants perturbation of the frozen Hamiltonians. -/
private theorem floerOperator_pairOfPantsContinuationPerturbation_positiveEndChart
    (ω : SymplecticForm V) {q : Puncture} (J : ℝ × ℝ → V → V →L[ℝ] V) {u : ℝ × ℝ → V}
    {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) :
    ω.floerOperator J
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart q ζ) =
      ω.floerOperator J
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x Complex.I) u (positiveEndChart q ζ) := by
  simp only [floerOperator_def, pairOfPantsContinuationPerturbation_positiveEndChart hζ]

/-- At a point `φ'_q(ζ)` beyond the collar, the linearized operator of the datum with continuation
necks is that of the pair-of-pants perturbation of the frozen Hamiltonians. -/
private theorem floerLinearization_pairOfPantsContinuationPerturbation_positiveEndChart
    (ω : SymplecticForm V) {q : Puncture} (J : ℝ × ℝ → V → V →L[ℝ] V) (u ξ : ℝ × ℝ → V)
    {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) :
    ω.floerLinearization J
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) u ξ (positiveEndChart q ζ) =
      ω.floerLinearization J
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x Complex.I) u ξ (positiveEndChart q ζ) :=
  ω.floerLinearization_congr_data u ξ rfl
    (pairOfPantsContinuationPerturbation_components_positiveEndChart hζ 1)
    (pairOfPantsContinuationPerturbation_components_positiveEndChart hζ Complex.I)

/-- At a point `φ'_q(ζ)` beyond the collar, the zeroth-order part of the linearized operator of the
datum with continuation necks is that of the pair-of-pants perturbation of the frozen
Hamiltonians. -/
private theorem floerLinearizationCoeff_pairOfPantsContinuationPerturbation_positiveEndChart
    (ω : SymplecticForm V) {q : Puncture} (J : ℝ × ℝ → V → V →L[ℝ] V) (u : ℝ × ℝ → V)
    {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) :
    ω.floerLinearizationCoeff J
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart q ζ) =
      ω.floerLinearizationCoeff J
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x Complex.I) u (positiveEndChart q ζ) :=
  ω.floerLinearizationCoeff_congr_data u rfl
    (pairOfPantsContinuationPerturbation_components_positiveEndChart hζ 1)
    (pairOfPantsContinuationPerturbation_components_positiveEndChart hζ Complex.I)

/-- At a point `φ'_q(ζ)` beyond the collar, the coefficient field on conformal jets of the datum
with continuation necks is that of the pair-of-pants perturbation of the frozen Hamiltonians. -/
private theorem floerConformalJetCoeff_pairOfPantsContinuationPerturbation_positiveEndChart
    (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ) {q : Puncture} (J : ℝ × ℝ → V → V →L[ℝ] V)
    (u : ℝ × ℝ → V) {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) :
    ω.floerConformalJetCoeff ρ J
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart q ζ) =
      ω.floerConformalJetCoeff ρ J
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation (frozenNeckHamiltonian G H L q ζ.1)
          (Complex.equivRealProdCLM.symm z) x Complex.I) u (positiveEndChart q ζ) :=
  ω.floerConformalJetCoeff_congr_data ρ u rfl
    (pairOfPantsContinuationPerturbation_components_positiveEndChart hζ 1)
    (pairOfPantsContinuationPerturbation_components_positiveEndChart hζ Complex.I)

/-- At `ζ`, the linearized operator of the translated continuation datum `C'_q(s - L_q, t) dt` is
that of the end Hamiltonian of the Hamiltonians frozen at `ζ.1`. -/
private theorem floerLinearization_continuationEnd_eq_frozen (ω : SymplecticForm V) (q : Puncture)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (u ξ : ℝ × ℝ → V) (ζ : ℝ × ℝ) :
    ω.floerLinearization J (fun _ _ ↦ 0)
        (fun ζ' ↦ continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
          (ζ'.1 - L q, ζ'.2)) u ξ ζ =
      ω.floerLinearization J (fun _ _ ↦ 0)
        (fun ζ' ↦ positiveEndHamiltonian (frozenNeckHamiltonian G H L q ζ.1) q ζ'.2) u ξ ζ :=
  ω.floerLinearization_congr_data u ξ rfl rfl
    (positiveEndHamiltonian_frozenNeckHamiltonian q ζ.1 ζ.2).symm

/-- At `ζ`, the zeroth-order part of the linearized operator of the translated continuation datum
`C'_q(s - L_q, t) dt` is that of the end Hamiltonian of the Hamiltonians frozen at `ζ.1`. -/
private theorem floerLinearizationCoeff_continuationEnd_eq_frozen (ω : SymplecticForm V)
    (q : Puncture) (J : ℝ × ℝ → V → V →L[ℝ] V) (u : ℝ × ℝ → V) (ζ : ℝ × ℝ) :
    ω.floerLinearizationCoeff J (fun _ _ ↦ 0)
        (fun ζ' ↦ continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
          (ζ'.1 - L q, ζ'.2)) u ζ =
      ω.floerLinearizationCoeff J (fun _ _ ↦ 0)
        (fun ζ' ↦ positiveEndHamiltonian (frozenNeckHamiltonian G H L q ζ.1) q ζ'.2) u ζ :=
  ω.floerLinearizationCoeff_congr_data u rfl rfl
    (positiveEndHamiltonian_frozenNeckHamiltonian q ζ.1 ζ.2).symm

/-- At `ζ`, the coefficient field on jets of the translated continuation datum
`C'_q(s - L_q, t) dt` is that of the end Hamiltonian of the Hamiltonians frozen at `ζ.1`. -/
private theorem floerJetCoeff_continuationEnd_eq_frozen (ω : SymplecticForm V) (q : Puncture)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (u : ℝ × ℝ → V) (ζ : ℝ × ℝ) :
    ω.floerJetCoeff J (fun _ _ ↦ 0)
        (fun ζ' ↦ continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
          (ζ'.1 - L q, ζ'.2)) u ζ =
      ω.floerJetCoeff J (fun _ _ ↦ 0)
        (fun ζ' ↦ positiveEndHamiltonian (frozenNeckHamiltonian G H L q ζ.1) q ζ'.2) u ζ :=
  ω.floerJetCoeff_congr_data u rfl rfl
    (positiveEndHamiltonian_frozenNeckHamiltonian q ζ.1 ζ.2).symm

/-- At `ζ`, the Floer operator of the translated continuation datum `C'_q(s - L_q, t) dt` is that
of the end Hamiltonian of the Hamiltonians frozen at `ζ.1`. -/
private theorem floerOperator_continuationEnd_eq_frozen (ω : SymplecticForm V) (q : Puncture)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (u : ℝ × ℝ → V) (ζ : ℝ × ℝ) :
    ω.floerOperator J (fun _ _ ↦ 0)
        (fun ζ' ↦ continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
          (ζ'.1 - L q, ζ'.2)) u ζ =
      ω.floerOperator J (fun _ _ ↦ 0)
        (fun ζ' ↦ positiveEndHamiltonian (frozenNeckHamiltonian G H L q ζ.1) q ζ'.2) u ζ := by
  simp only [floerOperator_def, positiveEndHamiltonian_frozenNeckHamiltonian]

/-- **The Floer operator with continuation necks on an end.** Let `u` be differentiable at the
point `φ'_q(ζ)` of the end `q`, with `ζ = (s, t)` and `s ≥ 2`, where the perturbation is the
pair-of-pants perturbation with continuation necks from period-one Hamiltonians `G_q` to `H_q`
with each `G_q(t)`, `H_q(t)` of class `C²`. Read in the positive end chart, the Floer operator of
the translated continuation datum `C'_q(s - L_q, t) dt` along `u ∘ φ'_q` is `a F - b J F`, where
`F` is the Floer operator in the coordinate of `ℂ` at `φ'_q ζ`, `J = J(φ'_q ζ, u (φ'_q ζ))` and
`(a, b) = dφ'_q (1, 0)`. This is the counterpart of
`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart` for data that depend on `s`. -/
theorem floerOperator_pairOfPantsContinuationPerturbation_comp_positiveEndChart
    (ω : SymplecticForm V) {q : Puncture} (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ∀ t, ContDiff ℝ 2 (G q t)) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hu : DifferentiableAt ℝ u (positiveEndChart q ζ)) :
    ω.floerOperator
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0)
        (fun ζ' ↦ continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
          (ζ'.1 - L q, ζ'.2)) (u ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • ω.floerOperator
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart q ζ) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 •
          J (positiveEndChart q ζ) (u (positiveEndChart q ζ)) (ω.floerOperator
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (Complex.equivRealProdCLM.symm z) x Complex.I)
            u (positiveEndChart q ζ)) := by
  rw [floerOperator_continuationEnd_eq_frozen,
    floerOperator_pairOfPantsContinuationPerturbation_positiveEndChart ω _ hζ]
  exact ω.floerOperator_comp_positiveEndChart
    (periodic_frozenNeckHamiltonian (L := L) hG hH ζ.1 q)
    (contDiff_frozenNeckHamiltonian hGs hHs ζ.1) hζ hu

/-- **The linearized operator of a pair of pants with continuation necks on its ends.** Let `u`
solve the Floer equation for the pair-of-pants perturbation with continuation necks at the
positions `L_r`, from Hamiltonians `G_r` to `H_r`, at the point `φ'_q(ζ)` of the end `q`, with
`ζ = (s, t)` and `s ≥ 2`, where `φ'_q` is the positive end chart, and let `G_q`, `H_q` have period
one with each `G_q(t)`, `H_q(t)` of class `C²` on `V`. Read in this chart, the linearized operator
along `u ∘ φ'_q` in the direction `ξ ∘ φ'_q`, for the translated continuation datum
`C'_q(s - L_q, t) dt` from `G'_q` to `H'_q` and the structures `J(φ'_q(·), ·)`, is
`a D_u ξ - b J D_u ξ`, where `D_u ξ` is the linearized operator in the global coordinate at
`φ'_q(ζ)` and `(a, b) = dφ'_q (1, 0)`. -/
theorem floerLinearization_pairOfPantsContinuationPerturbation_comp_positiveEndChart
    (ω : SymplecticForm V) {q : Puncture} (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ∀ t, ContDiff ℝ 2 (G q t)) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u ξ : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hξ : DifferentiableAt ℝ ξ (positiveEndChart q ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerLinearization
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0)
        (fun ζ' ↦ continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
          (ζ'.1 - L q, ζ'.2)) (u ∘ positiveEndChart q) (ξ ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • ω.floerLinearization
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (Complex.equivRealProdCLM.symm z) x Complex.I)
          u ξ (positiveEndChart q ζ) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 •
          J (positiveEndChart q ζ) (u (positiveEndChart q ζ)) (ω.floerLinearization
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (Complex.equivRealProdCLM.symm z) x Complex.I)
            u ξ (positiveEndChart q ζ)) := by
  rw [floerLinearization_continuationEnd_eq_frozen,
    floerLinearization_pairOfPantsContinuationPerturbation_positiveEndChart ω _ _ _ hζ]
  rw [perturbedFDeriv_pairOfPantsContinuationPerturbation_positiveEndChart ω hζ] at hfl
  exact ω.floerLinearization_comp_positiveEndChart (periodic_frozenNeckHamiltonian hG hH ζ.1)
    (contDiff_frozenNeckHamiltonian hGs hHs ζ.1) hζ hu hξ hfl

/-- **The zeroth-order part of the linearized operator with continuation necks on an end, off
solutions.** Let `u` be differentiable at the point `φ'_q(ζ)` of the end `q`, with `ζ = (s, t)`
and `s ≥ 2`, where the perturbation is the pair-of-pants perturbation with continuation necks from
period-one Hamiltonians `G_q` to `H_q` with each `G_q(t)`, `H_q(t)` of class `C²`. Read in the
positive end chart, the zeroth-order part of the linearized operator of the translated continuation
datum `C'_q(s - L_q, t) dt` along `u ∘ φ'_q` is `a C - b J C - b (dJ(·)) F(u)`, where `C` is the
zeroth-order part in the coordinate of `ℂ`, `J = J(φ'_q ζ, u (φ'_q ζ))`, `dJ` is the target
derivative of `J(φ'_q ζ, ·)`, `F(u)` is the Floer operator at `φ'_q ζ` and
`(a, b) = dφ'_q (1, 0)`. -/
theorem floerLinearizationCoeff_pairOfPantsContinuationPerturbation_comp_positiveEndChart_eq_sub
    (ω : SymplecticForm V) {q : Puncture} (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ∀ t, ContDiff ℝ 2 (G q t)) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ)) :
    ω.floerLinearizationCoeff
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0)
        (fun ζ' ↦ continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
          (ζ'.1 - L q, ζ'.2)) (u ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • ω.floerLinearizationCoeff
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart q ζ) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 •
          ((J (positiveEndChart q ζ)
              (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap.comp
            (ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H L
                (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H L
                (Complex.equivRealProdCLM.symm z) x Complex.I)
              u (positiveEndChart q ζ))) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 •
          (fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
            (u (positiveEndChart q ζ))).flip
            (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H L
                (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H L
                (Complex.equivRealProdCLM.symm z) x Complex.I)
              u (positiveEndChart q ζ)) := by
  rw [floerLinearizationCoeff_continuationEnd_eq_frozen,
    floerLinearizationCoeff_pairOfPantsContinuationPerturbation_positiveEndChart ω _ _ hζ,
    floerOperator_pairOfPantsContinuationPerturbation_positiveEndChart ω _ hζ]
  exact ω.floerLinearizationCoeff_comp_positiveEndChart_eq_sub
    (periodic_frozenNeckHamiltonian hG hH ζ.1 q) (contDiff_frozenNeckHamiltonian hGs hHs ζ.1)
    hζ hu

/-- **The zeroth-order part of the linearized operator with continuation necks in an end chart.**
Let `u` solve the Floer equation for the pair-of-pants perturbation with continuation necks from
period-one Hamiltonians `G_q` to `H_q`, with each `G_q(t)`, `H_q(t)` of class `C²`, at the point
`w = φ'_q(ζ)` of the end `q`, with `ζ = (s, t)` and `s ≥ 2`, where `φ'_q` is the positive end
chart. Then the zeroth-order part `C_end(ζ)` of the linearized operator of the translated
continuation datum `C'_q(s - L_q, t) dt` along `u ∘ φ'_q` is `(a - b J) C(w)`, where `C(w)` is the
zeroth-order part of the linearized operator in the coordinate of `ℂ`, `J = J(w, u w)` and
`(a, b) = dφ'_q (1, 0)`. -/
theorem floerLinearizationCoeff_pairOfPantsContinuationPerturbation_comp_positiveEndChart_apply
    (ω : SymplecticForm V) {q : Puncture} (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ∀ t, ContDiff ℝ 2 (G q t)) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V)) (v : V) :
    ω.floerLinearizationCoeff
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0)
        (fun ζ' ↦ continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
          (ζ'.1 - L q, ζ'.2)) (u ∘ positiveEndChart q) ζ v =
      (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • ω.floerLinearizationCoeff
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart q ζ) v -
        (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • J (positiveEndChart q ζ)
          (u (positiveEndChart q ζ)) (ω.floerLinearizationCoeff
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (Complex.equivRealProdCLM.symm z) x Complex.I)
            u (positiveEndChart q ζ) v) := by
  rw [floerLinearizationCoeff_continuationEnd_eq_frozen,
    floerLinearizationCoeff_pairOfPantsContinuationPerturbation_positiveEndChart ω _ _ hζ]
  rw [perturbedFDeriv_pairOfPantsContinuationPerturbation_positiveEndChart ω hζ] at hfl
  exact ω.floerLinearizationCoeff_comp_positiveEndChart_apply
    (periodic_frozenNeckHamiltonian hG hH ζ.1) (contDiff_frozenNeckHamiltonian hGs hHs ζ.1) hζ hu
    hfl v

/-- **The linearized operator of a pair of pants with continuation necks along an end chart.** Let
`u` solve the Floer equation for the pair-of-pants perturbation with continuation necks from
period-one Hamiltonians `G_q` to `H_q`, with each `G_q(t)`, `H_q(t)` of class `C²`, at the point
`w = φ'_q(ζ)` of the end `q`, with `ζ = (s, t)` and `s ≥ 2`, and let the cutoff `β` be `1` with
vanishing derivative at `w`. Then the coefficient field on conformal jets at `w`, composed with the
jet coefficient of the transfer along `φ'_q`, is `r⁻¹ (a + b J)` composed with the coefficient field
on jets at `ζ` of the linearized operator along `u ∘ φ'_q` of the translated continuation datum
`C'_q(s - L_q, t) dt` from `G'_q` to `H'_q`, where `J = J(w, u w)`, `(a, b) = dφ'_q (1, 0)` and `r`
is the conformal scale of the chart. -/
theorem floerConformalJetCoeff_pairOfPantsContinuationPerturbation_comp_transferCoeff
    (ω : SymplecticForm V) {q : Puncture} (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ∀ t, ContDiff ℝ 2 (G q t)) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {β : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hβ : β (positiveEndChart q ζ) = 1) (hdβ : fderiv ℝ β (positiveEndChart q ζ) = 0) :
    (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight β ζ) =
      ((positiveEndChartScale q ζ)⁻¹ •
          ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
            (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • (J (positiveEndChart q ζ)
              (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap)).comp
        (ω.floerJetCoeff
          (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0)
          (fun ζ' ↦ continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
            (ζ'.1 - L q, ζ'.2)) (u ∘ positiveEndChart q) ζ) := by
  rw [floerJetCoeff_continuationEnd_eq_frozen,
    floerConformalJetCoeff_pairOfPantsContinuationPerturbation_positiveEndChart ω _ _ _ hζ]
  rw [perturbedFDeriv_pairOfPantsContinuationPerturbation_positiveEndChart ω hζ] at hfl
  exact ω.floerConformalJetCoeff_positiveEndChart_comp_transferCoeff
    (periodic_frozenNeckHamiltonian hG hH ζ.1) (contDiff_frozenNeckHamiltonian hGs hHs ζ.1) hζ hu
    hfl hβ hdβ

/-- **The linearized operator of a pair of pants with continuation necks along an end chart, off
solutions.** Let `u` be differentiable at the point `w = φ'_q(ζ)` of the end `q`, with
`ζ = (s, t)` and `s ≥ 2`, where the perturbation is the pair-of-pants perturbation with
continuation necks from period-one Hamiltonians `G_q` to `H_q` with each `G_q(t)`, `H_q(t)` of
class `C²`, and let the cutoff `β` be `1` with vanishing derivative at `w`. The coefficient field on
conformal jets at `w`, composed with the jet coefficient of the transfer along `φ'_q`, differs from
`r⁻¹ (a + b J)` composed with the coefficient field on jets at `ζ` of the linearized operator along
`u ∘ φ'_q` of the translated continuation datum `C'_q(s - L_q, t) dt` by at most
`(1 + ‖J‖)² ‖dJ‖ ‖F_end‖`, where `J = J(w, u w)`, `dJ` is the target derivative of `J(w, ·)` at
`u w`, `F_end` is the Floer operator of the translated continuation datum along `u ∘ φ'_q` at `ζ`,
`(a, b) = dφ'_q (1, 0)` and `r` is the conformal scale of the chart. -/
theorem norm_floerConformalJetCoeff_pairOfPantsContinuationPerturbation_comp_transferCoeff_sub_le
    (ω : SymplecticForm V) {q : Puncture} (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ∀ t, ContDiff ℝ 2 (G q t)) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {β : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hβ : β (positiveEndChart q ζ) = 1) (hdβ : fderiv ℝ β (positiveEndChart q ζ) = 0) :
    ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight β ζ) -
        ((positiveEndChartScale q ζ)⁻¹ •
            ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
              (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • (J (positiveEndChart q ζ)
                (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap)).comp
          (ω.floerJetCoeff
            (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0)
            (fun ζ' ↦ continuationHomotopy (positiveEndHamiltonian G q)
              (positiveEndHamiltonian H q) (ζ'.1 - L q, ζ'.2)) (u ∘ positiveEndChart q) ζ)‖ ≤
      (1 + ‖(J (positiveEndChart q ζ)
          (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
          (u (positiveEndChart q ζ))‖ *
        ‖ω.floerOperator
          (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0)
          (fun ζ' ↦ continuationHomotopy (positiveEndHamiltonian G q)
            (positiveEndHamiltonian H q) (ζ'.1 - L q, ζ'.2)) (u ∘ positiveEndChart q) ζ‖ := by
  rw [floerOperator_continuationEnd_eq_frozen, floerJetCoeff_continuationEnd_eq_frozen,
    floerConformalJetCoeff_pairOfPantsContinuationPerturbation_positiveEndChart ω _ _ _ hζ]
  exact ω.norm_floerConformalJetCoeff_positiveEndChart_comp_transferCoeff_sub_le
    (periodic_frozenNeckHamiltonian hG hH ζ.1 q) (contDiff_frozenNeckHamiltonian hGs hHs ζ.1) hζ
    (Real.sqrt_pos.1 (sqrt_cylindricalWeight_positiveEndChart_pos q ζ)) hu hβ hdβ

/-- **The pair of pants with continuation necks along an end chart is the translated continuation
cylinder.** Let `u` solve the Floer equation for the pair-of-pants perturbation with continuation
necks from period-one Hamiltonians `G_q` to `H_q`, with each `G_q(t)`, `H_q(t)` of class `C²`, at
the point `w = φ'_q(ζ)` of the end `q`, with `ζ = (s, t)` and `s ≥ 2`, and let the cutoff `β` be `1`
with vanishing derivative at `w`. Suppose that near `ζ` the map `u ∘ φ'_q` is the translate
`v(s - L_q, t)` of a map `v` of the cylinder, and that the almost complex structure at `w` is
`J_q(t)`. Then the coefficient field on conformal jets at `w`, composed with the jet coefficient of
the transfer along `φ'_q`, is `r⁻¹ (a + b J)` composed with the coefficient field on jets, at
`(s - L_q, t)`, of the linearized operator along `v` of the continuation datum `C'_q(s, t) dt` from
`G'_q` to `H'_q` with the structures `J_q(t)`, where `J = J(w, u w)`, `(a, b) = dφ'_q (1, 0)` and
`r` is the conformal scale of the chart. -/
theorem floerConformalJetCoeff_pairOfPantsContinuationPerturbation_comp_transferCoeff_eq_comp
    (ω : SymplecticForm V) {q : Puncture} (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    (hGs : ∀ t, ContDiff ℝ 2 (G q t)) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {u v : ℝ × ℝ → V} {β : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hβ : β (positiveEndChart q ζ) = 1) (hdβ : fderiv ℝ β (positiveEndChart q ζ) = 0)
    (hJ : J (positiveEndChart q ζ) = Jq ζ.2)
    (hv : u ∘ positiveEndChart q =ᶠ[𝓝 ζ] fun ζ' ↦ v (ζ'.1 - L q, ζ'.2)) :
    (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight β ζ) =
      ((positiveEndChartScale q ζ)⁻¹ •
          ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
            (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • (J (positiveEndChart q ζ)
              (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap)).comp
        (ω.floerJetCoeff (fun ζ' y ↦ (Jq ζ'.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v
          (ζ.1 - L q, ζ.2)) := by
  rw [ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_comp_transferCoeff hG hH hGs hHs
    hζ hu hfl hβ hdβ]
  congr 1
  -- Translating by `(-L_q, 0)`, the coefficient field of the translated continuation datum along
  -- the translate of `v` at `ζ` is that of the continuation datum along `v` at `(s - L_q, t)`.
  have hadd (w : ℝ × ℝ) : w + (-L q, 0) = (w.1 - L q, w.2) :=
    Prod.ext (by simp [sub_eq_add_neg]) (by simp)
  rw [← hadd, ← ω.floerJetCoeff_comp_add_right, floerJetCoeff_def, floerJetCoeff_def,
    ω.floerLinearizationCoeff_congr_of_eventuallyEq _ _ _ hv, hv.eq_of_nhds]
  simp only [hadd, hJ]
  rw [ω.floerLinearizationCoeff_congr_data _
    (J' := fun w y ↦ (Jq w.2 y).toLinearMap.toContinuousLinearMap) (by simp only [hJ]) rfl rfl]

end TauCeti.SymplecticForm
