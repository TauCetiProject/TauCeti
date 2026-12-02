/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal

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
(`TauCeti.SymplecticForm.isCompactOperator_floerConformalSobolevOperator_sub`, from
`TauCeti.ConformalSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero`). Consequently
`D_u'` is Fredholm exactly when `D_u` is
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_eqOn`), and then the two
have the same index (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_eqOn`).

No hypothesis on the perturbations over `K` is needed beyond the essential boundedness of the two
coefficient fields on conformal jets, which is what makes the realizations represent the
operators. When the first field is essentially bounded, the second is as soon as it is continuous
on `U` (`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_eqOn`), for instance when the new
perturbation is `C²` along `u` (`TauCeti.SymplecticForm.continuousOn_floerConformalJetCoeff`).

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
      ω.floerConformalSobolevOperator U ρ J Ks Kt u) := by
  set M := ω.floerConformalJetCoeff ρ J Ks Kt u
  set M' := ω.floerConformalJetCoeff ρ J Ks' Kt' u
  -- The difference of the realizations is the realization of the difference of the fields.
  have hsub : ω.floerConformalSobolevOperator U ρ J Ks' Kt' u -
      ω.floerConformalSobolevOperator U ρ J Ks Kt u =
        (jetOperator 2 (volume.restrict U) (M' - M)).comp (H1 V U ρ).subtypeL := by
    have hadd := jetOperator_add (p := 2) hM (hM'.sub hM)
    rw [add_sub_cancel] at hadd
    rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, hadd,
      ContinuousLinearMap.add_comp]
    abel
  rw [hsub]
  refine isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero hρ (hM'.sub hM)
    (Filter.Eventually.of_forall fun z a b ↦ ?_) hK hKU ?_
  -- The perturbation only enters the coefficient of the weighted value.
  · simp [M, M', floerConformalJetCoeff_apply]
  -- Off `K` the two fields agree.
  · filter_upwards [ae_restrict_mem hρ.isOpen.measurableSet] with z hzU hzK
    rw [Pi.sub_apply, sub_eq_zero]
    exact floerConformalJetCoeff_congr_data ω ρ u rfl (hKs ⟨hzU, hzK⟩).symm
      (hKt ⟨hzU, hzK⟩).symm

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
    MemLp (ω.floerConformalJetCoeff ρ J Ks' Kt' u) ∞ (volume.restrict U) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  refine memLp_top_of_bound (hc.aestronglyMeasurable hU)
    (max B (lpNorm (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))) ?_
  filter_upwards [ae_le_lpNorm_exponent_top hM, ae_restrict_mem hU] with z hz hzU
  by_cases hzK : z ∈ K
  · exact (hB z hzK).trans (le_max_left _ _)
  · rw [← floerConformalJetCoeff_congr_data ω ρ u rfl (hKs ⟨hzU, hzK⟩) (hKt ⟨hzU, hzK⟩)]
    exact hz.trans (le_max_right _ _)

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
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u).IsFredholm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.add_of_isCompactOperator
      (ω.isCompactOperator_floerConformalSobolevOperator_sub hρ hM' hM hK hKU hKs.symm hKt.symm)
  · simpa using h.add_of_isCompactOperator
      (ω.isCompactOperator_floerConformalSobolevOperator_sub hρ hM hM' hK hKU hKs hKt)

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
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u).index := by
  simpa using ContinuousLinearMap.index_add_of_isCompactOperator hD
    (ω.isCompactOperator_floerConformalSobolevOperator_sub hρ hM hM' hK hKU hKs hKt)

end TauCeti.SymplecticForm
