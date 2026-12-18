/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.AdicCompletion
public import TauCeti.RingTheory.MvPowerSeries.LinearMap.AdicCompletion

/-!
# Homology of finite free polynomial complexes read over power series

Let `R` be a Noetherian commutative ring, `σ` a finite set of variables, and `d` a square-zero
endomorphism of a finite free module `ι →₀ R[X_i]`, such as the differential of a Heegaard Floer
complex over `𝔽₂[U_i]`. Its matrix read over power series gives the square-zero endomorphism
`d.toMvPowerSeries` of `ι → R⟦X_i⟧`, the completed complex. This file shows that the homology of
the completed complex is the adic completion of the homology of `d` along the ideal of the
variables (`LinearMap.toMvPowerSeriesHomologyEquiv`): completing does not change homology beyond
completing it. The isomorphism is semilinear over the ring isomorphism between `R⟦X_i⟧` and the
completion of `R[X_i]`, and on the class of a polynomial cycle it is the canonical map to the
completion (`LinearMap.toMvPowerSeriesHomologyEquiv_mk_coe`).

The completed complex is the adic completion of the polynomial one
(`MvPolynomial.adicCompletionFinsuppEquiv_map`), and adic completion is exact on finite modules
over a Noetherian ring (`LinearMap.homologyAdicCompletionEquiv`). Finite generation is essential:
the comparison is not asserted for complexes with infinitely many generators.

## Main definitions

* `LinearMap.toMvPowerSeriesHomologyEquiv`: the homology of `d.toMvPowerSeries` is the adic
  completion of the homology of `d`.

## Main results

* `LinearMap.toMvPowerSeriesHomologyEquiv_mk_coe`: on the class of a polynomial cycle it is
  the canonical map to the completion.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*, Addison-Wesley, 1969,
  Proposition 10.12 (exactness of completion on finite modules over a Noetherian ring).
-/

public section

open MvPolynomial MvPowerSeries

namespace LinearMap

variable {σ R : Type*} [Finite σ] [CommRing R] [IsNoetherianRing R] {ι : Type*} [Fintype ι]
  {d : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] ι →₀ MvPolynomial σ R}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

omit [IsNoetherianRing R] in
/-- The identification of the completed chains with the adic completion of the polynomial chains
intertwines the differentials. -/
private theorem adicCompletionFinsuppEquiv_symm_comp_toMvPowerSeries :
    (adicCompletionFinsuppEquiv σ R ι).symm.toLinearMap ∘ₛₗ d.toMvPowerSeries =
      AdicCompletion.map (idealOfVars σ R) d ∘ₛₗ
        (adicCompletionFinsuppEquiv σ R ι).symm.toLinearMap := by
  ext c : 1
  apply (adicCompletionFinsuppEquiv σ R ι).injective
  rw [comp_apply, comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, adicCompletionFinsuppEquiv_map, LinearEquiv.apply_symm_apply]

/-- **The homology of the completed complex is the completed homology.** For a square-zero
endomorphism `d` of a finite free module over `R[X_i]`, with `R` Noetherian and finitely many
variables, the homology of `d.toMvPowerSeries` over `R⟦X_i⟧` is the adic completion of the homology
of `d` along the ideal of the variables, semilinearly over the isomorphism
`MvPowerSeries.toAdicCompletionAlgEquiv`. -/
noncomputable def toMvPowerSeriesHomologyEquiv (hd : d ∘ₗ d = 0) :
    d.toMvPowerSeries.homology (toMvPowerSeries_comp_self_eq_zero hd) ≃ₛₗ[
      ((toAdicCompletionAlgEquiv σ R).symm.toRingEquiv.symm :
        MvPowerSeries σ R →+* AdicCompletion (idealOfVars σ R) (MvPolynomial σ R))]
      AdicCompletion (idealOfVars σ R) (d.homology hd) :=
  ((adicCompletionFinsuppEquiv σ R ι).symm.homologyEquiv _
      (AdicCompletion.map_comp_map_eq_zero _ hd)
      adicCompletionFinsuppEquiv_symm_comp_toMvPowerSeries).trans
    (homologyAdicCompletionEquiv (idealOfVars σ R) hd)

/-- On the class of a polynomial cycle `z`, read as a function to power series, the isomorphism
`LinearMap.toMvPowerSeriesHomologyEquiv` is the canonical map to the completion of the class of
`z`. -/
@[simp]
theorem toMvPowerSeriesHomologyEquiv_mk_coe (hd : d ∘ₗ d = 0) {z : ι →₀ MvPolynomial σ R}
    (hz : z ∈ ker d) (hz' : (fun x => (z x : MvPowerSeries σ R)) ∈ ker d.toMvPowerSeries) :
    toMvPowerSeriesHomologyEquiv hd
        (Submodule.Quotient.mk ⟨fun x => (z x : MvPowerSeries σ R), hz'⟩) =
      AdicCompletion.of (idealOfVars σ R) (d.homology hd) (Submodule.Quotient.mk ⟨z, hz⟩) := by
  have he : (adicCompletionFinsuppEquiv σ R ι).symm (fun x => (z x : MvPowerSeries σ R)) =
      AdicCompletion.of _ _ z := by
    rw [LinearEquiv.symm_apply_eq, adicCompletionFinsuppEquiv_of]
  rw [toMvPowerSeriesHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.homologyEquiv_mk]
  simp_rw [he]
  exact homologyAdicCompletionEquiv_mk_of _ hd hz _

end LinearMap
