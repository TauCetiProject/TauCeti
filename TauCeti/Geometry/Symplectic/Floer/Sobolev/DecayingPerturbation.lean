/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Sobolev.Conformal.Compact
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal

/-!
# Changing the linearized operator by a perturbation vanishing at infinity

Let `U ⊆ ℝ × ℝ` be open with a conformal weight `ρ`, and let `D_u : W^{1,2}_0(U, V) → L²(U, V)` be
the realization (`TauCeti.SymplecticForm.floerConformalSobolevOperator`) of the linearized Floer
operator

`D_u ξ = ∂s ξ + J(z, u z) ∂t ξ + C(z) ξ`

along a map `u`, for the Floer data `(J, K_s, K_t)`. Let `D'_{u'}` be the realization for other data
`(J', K'_s, K'_t)` along another map `u'`, with the same principal part, `J(z, u z) = J'(z, u' z)`
on `U`. Then `D_u - D'_{u'}` is the multiplication operator `ξ ↦ ρ^(-1/2) (C - C') ξ` on weighted
values. If the coefficient fields on conformal jets of the two operators come together at the ideal
boundary of `U`, that is, for every `ε > 0` they are within `ε` of each other off a compact subset
of `U`, this difference is compact
(`TauCeti.SymplecticForm.isCompactOperator_floerConformalSobolevOperator_sub_of_tendsto_zero`, from
`TauCeti.ConformalSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero`). So `D_u`
is Fredholm exactly when `D'_{u'}` is
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_tendsto_zero`), and then
the two have the same index
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_tendsto_zero`).

On a surface with cylindrical ends, such as the pair of pants with its cylindrical weight, this
applies to two maps that converge to the same orbits along the ends, with the same Floer data
there: far out on each end both coefficient fields are close to that of the stationary cylinder
operator at the orbit. The index of a Floer pair of pants, which only converges to its orbits, is
thereby the index along a map whose ends are exactly the orbits beyond some height. Data which
agree off a compact set are the special case treated in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.LocalPerturbation`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendix C, on the linearized operator and
  the Fredholm theory of real Cauchy–Riemann operators on surfaces with cylindrical ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)`, which depends
  only on the asymptotic operators.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.ConformalSobolev
open scoped ENNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- **A perturbation of the linearized operator vanishing at infinity is compact.** Let `ρ` be a
conformal weight on `U`, and let `(J, K_s, K_t)` along `u` and `(J', K'_s, K'_t)` along `u'` have
essentially bounded coefficient fields on conformal jets and the same principal part,
`J(z, u z) = J'(z, u' z)` on `U`. If for every `ε > 0` the two coefficient fields are within `ε`
of each other off a compact subset of `U`, then the difference of the realizations
`D_u - D'_{u'} : W^{1,2}_0(U, V) → L²(U, V)` of the linearized Floer operators is compact. -/
theorem isCompactOperator_floerConformalSobolevOperator_sub_of_tendsto_zero
    (ω : SymplecticForm V) (hρ : IsWeight U ρ) {J J' : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {u u' : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hM' : MemLp (ω.floerConformalJetCoeff ρ J' Ks' Kt' u') ∞ (volume.restrict U))
    (hJ : ∀ z ∈ U, J z (u z) = J' z (u' z))
    (hlim : ∀ ε > 0, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ U, z ∉ K →
      ‖ω.floerConformalJetCoeff ρ J Ks Kt u z - ω.floerConformalJetCoeff ρ J' Ks' Kt' u' z‖ ≤ ε) :
    IsCompactOperator (ω.floerConformalSobolevOperator U ρ J Ks Kt u -
      ω.floerConformalSobolevOperator U ρ J' Ks' Kt' u') := by
  -- The difference of the realizations is the realization of the difference of the fields.
  have hsub : ω.floerConformalSobolevOperator U ρ J Ks Kt u -
      ω.floerConformalSobolevOperator U ρ J' Ks' Kt' u' =
        (jetOperator 2 (volume.restrict U) (ω.floerConformalJetCoeff ρ J Ks Kt u -
          ω.floerConformalJetCoeff ρ J' Ks' Kt' u')).comp (H1 V U ρ).subtypeL := by
    have hadd := jetOperator_add (p := 2) hM' (hM.sub hM')
    rw [add_sub_cancel] at hadd
    rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, hadd,
      ContinuousLinearMap.add_comp]
    abel
  rw [hsub]
  refine isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero hρ (hM.sub hM') ?_
    fun ε hε ↦ ?_
  -- With the same principal part, the difference acts on weighted values only.
  · filter_upwards [ae_restrict_mem hρ.isOpen.measurableSet] with z hz a b
    simp [floerConformalJetCoeff_apply, hJ z hz]
  · obtain ⟨K, hK, hKU, hKε⟩ := hlim ε hε
    exact ⟨K, hK, hKU, by
      filter_upwards [ae_restrict_mem hρ.isOpen.measurableSet] with z hz hzK
      exact hKε z hz hzK⟩

/-- **The Fredholm property does not see a perturbation vanishing at infinity.** For Floer data
`(J, K_s, K_t)` along `u` and `(J', K'_s, K'_t)` along `u'` with essentially bounded coefficient
fields on conformal jets and the same principal part, `J(z, u z) = J'(z, u' z)` on `U`, whose
coefficient fields are within any `ε > 0` of each other off a compact subset of `U`, the
realization of the first linearized Floer operator is Fredholm exactly when that of the second
is. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_tendsto_zero (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u u' : ℝ × ℝ → V} (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hM' : MemLp (ω.floerConformalJetCoeff ρ J' Ks' Kt' u') ∞ (volume.restrict U))
    (hJ : ∀ z ∈ U, J z (u z) = J' z (u' z))
    (hlim : ∀ ε > 0, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ U, z ∉ K →
      ‖ω.floerConformalJetCoeff ρ J Ks Kt u z - ω.floerConformalJetCoeff ρ J' Ks' Kt' u' z‖ ≤ ε) :
    (ω.floerConformalSobolevOperator U ρ J Ks Kt u).IsFredholm ↔
      (ω.floerConformalSobolevOperator U ρ J' Ks' Kt' u').IsFredholm := by
  have hlim' : ∀ ε > 0, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ U, z ∉ K →
      ‖ω.floerConformalJetCoeff ρ J' Ks' Kt' u' z - ω.floerConformalJetCoeff ρ J Ks Kt u z‖ ≤ ε :=
    fun ε hε ↦ (hlim ε hε).imp fun _ ⟨hK, hKU, h⟩ ↦
      ⟨hK, hKU, fun z hz hzK ↦ by rw [norm_sub_rev]; exact h z hz hzK⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.add_of_isCompactOperator
      (ω.isCompactOperator_floerConformalSobolevOperator_sub_of_tendsto_zero hρ hM' hM
        (fun z hz ↦ (hJ z hz).symm) hlim')
  · simpa using h.add_of_isCompactOperator
      (ω.isCompactOperator_floerConformalSobolevOperator_sub_of_tendsto_zero hρ hM hM' hJ hlim)

/-- **The index does not see a perturbation vanishing at infinity.** For Floer data
`(J, K_s, K_t)` along `u` and `(J', K'_s, K'_t)` along `u'` with essentially bounded coefficient
fields on conformal jets and the same principal part, `J(z, u z) = J'(z, u' z)` on `U`, whose
coefficient fields are within any `ε > 0` of each other off a compact subset of `U`, if the
realization of the second linearized Floer operator is Fredholm, then that of the first has the
same index. -/
theorem index_floerConformalSobolevOperator_eq_of_tendsto_zero (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u u' : ℝ × ℝ → V} (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hM' : MemLp (ω.floerConformalJetCoeff ρ J' Ks' Kt' u') ∞ (volume.restrict U))
    (hJ : ∀ z ∈ U, J z (u z) = J' z (u' z))
    (hlim : ∀ ε > 0, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ U, z ∉ K →
      ‖ω.floerConformalJetCoeff ρ J Ks Kt u z - ω.floerConformalJetCoeff ρ J' Ks' Kt' u' z‖ ≤ ε)
    (hD : (ω.floerConformalSobolevOperator U ρ J' Ks' Kt' u').IsFredholm) :
    (ω.floerConformalSobolevOperator U ρ J Ks Kt u).index =
      (ω.floerConformalSobolevOperator U ρ J' Ks' Kt' u').index := by
  simpa using ContinuousLinearMap.index_add_of_isCompactOperator hD
    (ω.isCompactOperator_floerConformalSobolevOperator_sub_of_tendsto_zero hρ hM hM' hJ hlim)

end TauCeti.SymplecticForm
