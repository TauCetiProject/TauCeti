/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.DecayingPerturbation

/-!
# Changing the Hamiltonian perturbation over a compact set

Let `U ⊆ ℝ × ℝ` be open with a conformal weight `ρ`, and let
`D_u : W^{1,2}_0(U, V) → L²(U, V)` be the realization
(`TauCeti.SymplecticForm.floerConformalSobolevOperator`) of the linearized Floer operator

`D_u ξ = ∂s ξ + J(z, u z) ∂t ξ + C(z) ξ`

along a map `u`, for the Floer data `(J, K_s, K_t)`. The Hamiltonian perturbation `(K_s, K_t)` only
enters the zeroth-order part `C` (`TauCeti.SymplecticForm.floerLinearizationCoeff`). So if
`(K_s', K_t')` agrees with `(K_s, K_t)` off a compact set `K ⊆ U`, then `D_u' - D_u`, for the same
`J` and `u`, is the multiplication operator `ξ ↦ (C' - C) ξ` with coefficient supported in `K`,
and it is compact by Rellich's theorem
(`TauCeti.SymplecticForm.isCompactOperator_floerConformalSobolevOperator_sub`). This is the special
case of coefficient fields that agree off a compact set of the results for fields that come
together at the ideal boundary of `U`, in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.DecayingPerturbation`. Consequently
`D_u'` is Fredholm exactly when `D_u` is
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_eqOn`), and then the two
have the same index (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_eqOn`).
`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_and_isFredholm_and_index_eq_of_eqOn` draws
these consequences together from a continuous new coefficient field.

No hypothesis on the perturbations over `K` is needed beyond the essential boundedness of the two
coefficient fields on conformal jets, which is what makes the realizations represent the
operators. When the first field is essentially bounded, the second is as soon as it is continuous
on `U` (`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_eqOn`), for instance when the new
perturbation is `C²` along `u` (`TauCeti.SymplecticForm.continuousOn_floerConformalJetCoeff`).

The same holds for a change of the map over `K`. If `u'` agrees with `u` on `U \ K`, which is
open, then the coefficient fields of the same data along `u` and `u'` agree off `K`, since the
field at a point only depends on the germ of the map there
(`TauCeti.SymplecticForm.floerConformalJetCoeff_congr_of_eventuallyEq`). When the principal parts
`J(z, u z)` and `J(z, u' z)` also agree, for instance for structures `J` not depending on the
target point, the realization along `u'` is Fredholm of the index of the realization along `u`
(`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_and_isFredholm_and_index_eq_of_eqOn_map`).

In particular the index of a Floer operator on a surface with cylindrical ends does not depend on
the Hamiltonian perturbation over a compact part of the surface, such as the disc of a PSS plane
(`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation`, in the
namespace `TauCeti.SymplecticForm`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendix C, on the linearized operator and
  the Fredholm theory and Riemann–Roch theorem for real Cauchy–Riemann operators on compact
  Riemann surfaces.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)` on the cylinder,
  which depends only on the asymptotic operators.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.ConformalSobolev
open scoped ENNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- Coefficient fields that agree off a compact set `K ⊆ U`, for any data along any maps, are
within any `ε > 0` of each other off a compact subset of `U`: off `K` they are equal. -/
private theorem forall_exists_norm_floerConformalJetCoeff_sub_le_of_eqOn (ω : SymplecticForm V)
    {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {u u' : ℝ × ℝ → V}
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (h : EqOn (ω.floerConformalJetCoeff ρ J Ks Kt u) (ω.floerConformalJetCoeff ρ J' Ks' Kt' u')
      (U \ K)) :
    ∀ ε > 0, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ U, z ∉ K →
      ‖ω.floerConformalJetCoeff ρ J' Ks' Kt' u' z - ω.floerConformalJetCoeff ρ J Ks Kt u z‖ ≤ ε :=
  fun _ hε ↦ ⟨K, hK, hKU, fun z hzU hzK ↦ by
    rw [h ⟨hzU, hzK⟩, sub_self, norm_zero]
    exact hε.le⟩

/-- A coefficient field that is continuous on `U` and agrees off a compact set `K ⊆ U` with an
essentially bounded one, for any data along any maps, is essentially bounded on `U`: it is bounded
on `K` by continuity. -/
private theorem memLp_floerConformalJetCoeff_of_eqOn_coeff (ω : SymplecticForm V)
    (hU : MeasurableSet U) {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u u' : ℝ × ℝ → V} (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hc : ContinuousOn (ω.floerConformalJetCoeff ρ J' Ks' Kt' u') U) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (h : EqOn (ω.floerConformalJetCoeff ρ J Ks Kt u) (ω.floerConformalJetCoeff ρ J' Ks' Kt' u')
      (U \ K)) :
    MemLp (ω.floerConformalJetCoeff ρ J' Ks' Kt' u') ∞ (volume.restrict U) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  refine memLp_top_of_bound (hc.aestronglyMeasurable hU)
    (max B (lpNorm (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))) ?_
  filter_upwards [ae_le_lpNorm_exponent_top hM, ae_restrict_mem hU] with z hz hzU
  by_cases hzK : z ∈ K
  · exact (hB z hzK).trans (le_max_left _ _)
  · rw [← h ⟨hzU, hzK⟩]
    exact hz.trans (le_max_right _ _)

/-- **Changing the Hamiltonian perturbation over a compact set is a compact perturbation.** Let
`ρ` be a conformal weight on `U`, and let `(K_s, K_t)` and `(K_s', K_t')` be Hamiltonian
perturbations that agree off a compact set `K ⊆ U`, with essentially bounded coefficient fields on
conformal jets for the same `J` along the same `u`. Then the difference of the realizations
`D_u' - D_u : W^{1,2}_0(U, V) → L²(U, V)` of the linearized Floer operators is compact. -/
theorem isCompactOperator_floerConformalSobolevOperator_sub (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hM' : MemLp (ω.floerConformalJetCoeff ρ J Ks' Kt' u) ∞ (volume.restrict U))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (hKs : EqOn Ks Ks' (U \ K))
    (hKt : EqOn Kt Kt' (U \ K)) :
    IsCompactOperator (ω.floerConformalSobolevOperator U ρ J Ks' Kt' u -
      ω.floerConformalSobolevOperator U ρ J Ks Kt u) :=
  ω.isCompactOperator_floerConformalSobolevOperator_sub_of_tendsto_zero hρ hM' hM (fun _ _ ↦ rfl)
    (ω.forall_exists_norm_floerConformalJetCoeff_sub_le_of_eqOn hK hKU
      (fun _ hz ↦ floerConformalJetCoeff_congr_data ω ρ u rfl (hKs hz) (hKt hz)))

/-- **Changing the Hamiltonian perturbation over a compact set keeps the coefficient field
bounded.** Let `(K_s, K_t)` and `(K_s', K_t')` agree off a compact set `K ⊆ U`, where `U` is
measurable. If the coefficient field on conformal jets of `(J, K_s, K_t)` along `u` is essentially
bounded on `U` and that of `(J, K_s', K_t')` is continuous on `U`, then the latter is essentially
bounded on `U` too: it is bounded on `K` by continuity and agrees with the former off `K`. -/
theorem memLp_floerConformalJetCoeff_of_eqOn (ω : SymplecticForm V) (hU : MeasurableSet U)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hc : ContinuousOn (ω.floerConformalJetCoeff ρ J Ks' Kt' u) U) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hKs : EqOn Ks Ks' (U \ K)) (hKt : EqOn Kt Kt' (U \ K)) :
    MemLp (ω.floerConformalJetCoeff ρ J Ks' Kt' u) ∞ (volume.restrict U) :=
  ω.memLp_floerConformalJetCoeff_of_eqOn_coeff hU hM hc hK hKU
    (fun _ hz ↦ floerConformalJetCoeff_congr_data ω ρ u rfl (hKs hz) (hKt hz))

/-- **The Fredholm property does not see the Hamiltonian perturbation over a compact set.** For
Hamiltonian perturbations `(K_s, K_t)` and `(K_s', K_t')` that agree off a compact set `K ⊆ U`,
with essentially bounded coefficient fields on conformal jets for the same `J` along the same `u`,
the realization of the linearized Floer operator of `(J, K_s', K_t')` is Fredholm exactly when that
of `(J, K_s, K_t)` is. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_eqOn (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hM' : MemLp (ω.floerConformalJetCoeff ρ J Ks' Kt' u) ∞ (volume.restrict U))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (hKs : EqOn Ks Ks' (U \ K))
    (hKt : EqOn Kt Kt' (U \ K)) :
    (ω.floerConformalSobolevOperator U ρ J Ks' Kt' u).IsFredholm ↔
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u).IsFredholm :=
  ω.isFredholm_floerConformalSobolevOperator_iff_of_tendsto_zero hρ hM' hM (fun _ _ ↦ rfl)
    (ω.forall_exists_norm_floerConformalJetCoeff_sub_le_of_eqOn hK hKU
      (fun _ hz ↦ floerConformalJetCoeff_congr_data ω ρ u rfl (hKs hz) (hKt hz)))

/-- **The index does not see the Hamiltonian perturbation over a compact set.** For Hamiltonian
perturbations `(K_s, K_t)` and `(K_s', K_t')` that agree off a compact set `K ⊆ U`, with
essentially bounded coefficient fields on conformal jets for the same `J` along the same `u`, if the
realization of the linearized Floer operator of `(J, K_s, K_t)` is Fredholm, then that of
`(J, K_s', K_t')` has the same index. -/
theorem index_floerConformalSobolevOperator_eq_of_eqOn (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hM' : MemLp (ω.floerConformalJetCoeff ρ J Ks' Kt' u) ∞ (volume.restrict U))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (hKs : EqOn Ks Ks' (U \ K))
    (hKt : EqOn Kt Kt' (U \ K))
    (hD : (ω.floerConformalSobolevOperator U ρ J Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator U ρ J Ks' Kt' u).index =
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u).index :=
  ω.index_floerConformalSobolevOperator_eq_of_tendsto_zero hρ hM' hM (fun _ _ ↦ rfl)
    (ω.forall_exists_norm_floerConformalJetCoeff_sub_le_of_eqOn hK hKU
      (fun _ hz ↦ floerConformalJetCoeff_congr_data ω ρ u rfl (hKs hz) (hKt hz))) hD

/-- **Changing the Hamiltonian perturbation over a compact set, all at once.** Let `(K_s, K_t)`
and `(K_s', K_t')` agree off a compact set `K ⊆ U`, for a conformal weight `ρ` on `U`. If the
coefficient field on conformal jets of `(J, K_s, K_t)` along `u` is essentially bounded on `U`,
that of `(J, K_s', K_t')` is continuous on `U`, and the realization of the linearized Floer operator
of `(J, K_s, K_t)` is Fredholm, then the coefficient field of `(J, K_s', K_t')` is essentially
bounded too, and the realization of its linearized Floer operator is Fredholm of the same index. -/
theorem memLp_floerConformalJetCoeff_and_isFredholm_and_index_eq_of_eqOn (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hc : ContinuousOn (ω.floerConformalJetCoeff ρ J Ks' Kt' u) U) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hKs : EqOn Ks Ks' (U \ K)) (hKt : EqOn Kt Kt' (U \ K))
    (hD : (ω.floerConformalSobolevOperator U ρ J Ks Kt u).IsFredholm) :
    MemLp (ω.floerConformalJetCoeff ρ J Ks' Kt' u) ∞ (volume.restrict U) ∧
      (ω.floerConformalSobolevOperator U ρ J Ks' Kt' u).IsFredholm ∧
      (ω.floerConformalSobolevOperator U ρ J Ks' Kt' u).index =
        (ω.floerConformalSobolevOperator U ρ J Ks Kt u).index := by
  have hM' := ω.memLp_floerConformalJetCoeff_of_eqOn hρ.isOpen.measurableSet hM hc hK hKU hKs hKt
  exact ⟨hM',
    (ω.isFredholm_floerConformalSobolevOperator_iff_of_eqOn hρ hM hM' hK hKU hKs hKt).2 hD,
    ω.index_floerConformalSobolevOperator_eq_of_eqOn hρ hM hM' hK hKU hKs hKt hD⟩

/-- **Changing the map over a compact set, all at once.** Let `u` and `u'` agree off a compact set
`K ⊆ U`, for a conformal weight `ρ` on `U`, and let the principal parts `J(z, u z)` and
`J(z, u' z)` agree on `U`. If the coefficient field on conformal jets of `(J, K_s, K_t)` along `u`
is essentially bounded on `U`, that along `u'` is continuous on `U`, and the realization of the
linearized Floer operator along `u` is Fredholm, then the coefficient field along `u'` is
essentially bounded too, and the realization along `u'` is Fredholm of the same index. -/
theorem memLp_floerConformalJetCoeff_and_isFredholm_and_index_eq_of_eqOn_map
    (ω : SymplecticForm V) (hρ : IsWeight U ρ) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u u' : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hc : ContinuousOn (ω.floerConformalJetCoeff ρ J Ks Kt u') U) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hu : EqOn u u' (U \ K))
    (hJ : ∀ z ∈ U, J z (u z) = J z (u' z))
    (hD : (ω.floerConformalSobolevOperator U ρ J Ks Kt u).IsFredholm) :
    MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u') ∞ (volume.restrict U) ∧
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u').IsFredholm ∧
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u').index =
        (ω.floerConformalSobolevOperator U ρ J Ks Kt u).index := by
  -- Off `K` the two maps agree near every point, hence so do their coefficient fields.
  have hcoeff : EqOn (ω.floerConformalJetCoeff ρ J Ks Kt u) (ω.floerConformalJetCoeff ρ J Ks Kt u')
      (U \ K) := fun _ hz ↦ ω.floerConformalJetCoeff_congr_of_eventuallyEq ρ J Ks Kt
    (Filter.eventuallyEq_of_mem ((hρ.isOpen.sdiff hK.isClosed).mem_nhds hz) hu)
  have hM' := ω.memLp_floerConformalJetCoeff_of_eqOn_coeff hρ.isOpen.measurableSet hM hc hK hKU
    hcoeff
  have hlim := ω.forall_exists_norm_floerConformalJetCoeff_sub_le_of_eqOn hK hKU hcoeff
  have hJ' (z : ℝ × ℝ) (hz : z ∈ U) : J z (u' z) = J z (u z) := (hJ z hz).symm
  exact ⟨hM', (ω.isFredholm_floerConformalSobolevOperator_iff_of_tendsto_zero hρ hM' hM hJ'
    hlim).2 hD, ω.index_floerConformalSobolevOperator_eq_of_tendsto_zero hρ hM' hM hJ' hlim hD⟩

end TauCeti.SymplecticForm
