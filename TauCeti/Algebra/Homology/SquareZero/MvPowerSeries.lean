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
* `LinearMap.bijective_homologyMap_toMvPowerSeries`: a polynomial chain map inducing a bijection on
  homology still does over power series.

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
      (adicCompletionFinsuppEquiv_symm_comp_toMvPowerSeries d)).trans
    (homologyAdicCompletionEquiv (idealOfVars σ R) hd)

/-- On the class of a polynomial cycle `z`, read as a function to power series, the isomorphism
`LinearMap.toMvPowerSeriesHomologyEquiv` is the canonical map to the completion of the class of
`z`. -/
@[simp]
theorem toMvPowerSeriesHomologyEquiv_mk_coe (hd : d ∘ₗ d = 0) {z : ι →₀ MvPolynomial σ R}
    (hz : (fun x => (z x : MvPowerSeries σ R)) ∈ ker d.toMvPowerSeries) :
    toMvPowerSeriesHomologyEquiv hd
        (Submodule.Quotient.mk ⟨fun x => (z x : MvPowerSeries σ R), hz⟩) =
      AdicCompletion.of (idealOfVars σ R) (d.homology hd)
        (Submodule.Quotient.mk ⟨z, (coe_mem_ker_toMvPowerSeries_iff d).mp hz⟩) := by
  rw [toMvPowerSeriesHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.homologyEquiv_mk]
  simp_rw [adicCompletionFinsuppEquiv_symm_coe]
  exact homologyAdicCompletionEquiv_mk_of _ hd _ _

/-- **Completion preserves quasi-isomorphisms of finite free polynomial complexes.** If a chain map
`f` between square-zero endomorphisms `d` and `e` of finite free modules over `R[X_i]`, with `R`
Noetherian and finitely many variables, induces a bijection on homology, so does its reading
`f.toMvPowerSeries` over power series. -/
theorem bijective_homologyMap_toMvPowerSeries {κ : Type*} [Fintype κ]
    {e : (κ →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] κ →₀ MvPolynomial σ R}
    (f : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] κ →₀ MvPolynomial σ R) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f)
    (hbij : Function.Bijective (homologyMap f hd he hf)) :
    Function.Bijective (homologyMap f.toMvPowerSeries (toMvPowerSeries_comp_self_eq_zero hd)
      (toMvPowerSeries_comp_self_eq_zero he)
      (toMvPowerSeries_comp_eq_comp_toMvPowerSeries hf)) := by
  -- Identify the completed complexes with the adic completions of the polynomial ones, where
  -- completion is known to preserve quasi-isomorphisms.
  let Eι := (adicCompletionFinsuppEquiv σ R ι).symm.homologyEquiv
    (toMvPowerSeries_comp_self_eq_zero hd) (AdicCompletion.map_comp_map_eq_zero _ hd)
    (adicCompletionFinsuppEquiv_symm_comp_toMvPowerSeries d)
  let Eκ := (adicCompletionFinsuppEquiv σ R κ).symm.homologyEquiv
    (toMvPowerSeries_comp_self_eq_zero he) (AdicCompletion.map_comp_map_eq_zero _ he)
    (adicCompletionFinsuppEquiv_symm_comp_toMvPowerSeries e)
  have hsq : ⇑Eκ ∘ homologyMap f.toMvPowerSeries (toMvPowerSeries_comp_self_eq_zero hd)
        (toMvPowerSeries_comp_self_eq_zero he) (toMvPowerSeries_comp_eq_comp_toMvPowerSeries hf) =
      homologyMap (AdicCompletion.map (idealOfVars σ R) f)
          (AdicCompletion.map_comp_map_eq_zero _ hd) (AdicCompletion.map_comp_map_eq_zero _ he)
          (AdicCompletion.map_comp_eq_comp_map _ hf) ∘ ⇑Eι := by
    funext c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    simp only [Function.comp_apply, homologyMap_mk, Eι, Eκ, LinearEquiv.homologyEquiv_mk]
    congr 2
    exact congr($(adicCompletionFinsuppEquiv_symm_comp_toMvPowerSeries f) z)
  rw [← Eκ.bijective.of_comp_iff', hsq]
  exact (bijective_homologyMap_adicCompletionMap _ f hd he hf hbij).comp Eι.bijective

end LinearMap
