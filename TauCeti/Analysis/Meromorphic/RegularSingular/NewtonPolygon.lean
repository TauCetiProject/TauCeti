/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.NewtonPolygon.Splitting
public import TauCeti.Analysis.Meromorphic.RegularSingular
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Operations
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Valuation.Rescale

/-!
# Slope-zero characterization of regular singularity for meromorphic germs

The order of a meromorphic germ defines a shift-invariant real additive valuation.
If the Newton face at zero has full width, the cyclic basis spans a full invariant
lattice over the holomorphic stalk. Conversely, passing to formal Laurent series via
`meromorphicGerms.laurentSeries 0` and applying threshold slope splitting shows
that every regular singular module has all nonzero slope multiplicities equal to zero.

Together these give the equivalence between regular singularity and having all slopes
equal to zero (`isRegularSingular_iff_slopeMultiplicity_zero_eq_finrank` and
`isRegularSingular_iff_forall_slopeMultiplicity_eq_zero`), without any restriction on
the absolute value of the dilation factor.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang,
  [Local analytic classification of q-difference equations](https://arxiv.org/abs/0903.0853),
  §2.2.2 (slope zero and Fuchsian modules).
* M. van der Put and M. Reversat,
  [Galois theory of q-difference equations](https://arxiv.org/abs/math/0507098),
  §1.2 (the invariant lattice characterization).
-/

public noncomputable section

open CategoryTheory Module
open scoped ChangeOfRings LaurentSeries Manifold ModuleCat.Algebra PowerSeries

namespace TauCeti

local notation "K" => meromorphicGerms ℂ 0

namespace FrobeniusModuleCat

open holomorphicStructureSheaf

/-- Full multiplicity at slope zero implies regular singularity for a cyclic
meromorphic difference module. -/
theorem isRegularSingular_of_slopeMultiplicity_zero_eq (q : ℂˣ) :
    letI := meromorphicGerms.rescaleAction q
    ∀ {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom}
      {n : ℕ} {x : M.carrier} (h : IsCyclicVector K M.frobenius.toAddMonoidHom n x),
      M.slopeMultiplicity (meromorphicGerms.orderValuation q)
        (hasCyclicPresentation_of_isCyclicVector h) 0 = n → M.IsRegularSingular := by
  let _ := meromorphicGerms.rescaleAction q
  intro M n x h hm
  let O := (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)
  have hr (z : K) (hz : 0 ≤ (meromorphicGerms.orderValuation q).val z) :
      z ∈ (algebraMap O K).range := by
    rw [algebraMap_meromorphicGerms]
    apply mem_range_toMeromorphicGerms_iff_order_nonneg.mpr
    exact (meromorphicGerms.orderValuation_nonneg_iff q z).mp hz
  obtain ⟨hf, hi⟩ := invariant_span_of_slopeMultiplicity_zero_eq
    (meromorphicGerms.orderValuation q) (M := M) h hr hm
  refine hasInvariantLattice_iff.mpr ⟨Submodule.span O (Set.range h.basis), inferInstance, hf, ?_⟩
  -- The action of the generator and rescaling give the same Frobenius, hence the same inverse.
  convert! hi using 1
  exact Function.LeftInverse.eq_rightInverse
    (frobeniusEquiv_symm_frobenius (σ := (meromorphicGerms.rescale q).toRingEquiv) M)
    (frobenius_frobeniusEquiv_symm (σ := MulSemiringAction.toRingEquiv (Multiplicative ℤ) K
      (Multiplicative.ofAdd 1)) M)

private def powerSeriesRescaleEquiv (q : ℂˣ) : ℂ⟦X⟧ ≃+* ℂ⟦X⟧ :=
  { PowerSeries.rescale (q : ℂ) with
    invFun := PowerSeries.rescale ((q⁻¹ : ℂˣ) : ℂ)
    left_inv := fun f ↦ by simp [PowerSeries.rescale_rescale]
    right_inv := fun f ↦ by simp [PowerSeries.rescale_rescale] }

private theorem semiconj_algebraMap_powerSeriesRescaleEquiv (q : ℂˣ) :
    letI := TauCeti.LaurentSeries.zpowersRescaleAction q
    Function.Semiconj (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) (powerSeriesRescaleEquiv q)
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) ℂ⸨X⸩ (Multiplicative.ofAdd 1)) := by
  let _ := TauCeti.LaurentSeries.zpowersRescaleAction q
  intro f
  rw [MulSemiringAction.toRingEquiv_apply_apply,
    TauCeti.LaurentSeries.zpowersRescaleAction_smul,
    toAdd_ofAdd, zpow_one, _root_.LaurentSeries.coe_algebraMap,
    TauCeti.LaurentSeries.rescale_coe]
  rfl

private theorem comp_laurentSeries_rescale (q : ℂˣ) :
    letI := meromorphicGerms.rescaleAction q
    letI := TauCeti.LaurentSeries.zpowersRescaleAction q
    (meromorphicGerms.laurentSeries (𝕜 := ℂ) 0).toRingHom.comp
        (MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (Multiplicative.ofAdd 1) : K →+* K) =
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) ℂ⸨X⸩ (Multiplicative.ofAdd 1) :
        ℂ⸨X⸩ →+* ℂ⸨X⸩).comp (meromorphicGerms.laurentSeries (𝕜 := ℂ) 0).toRingHom := by
  let _ := meromorphicGerms.rescaleAction q
  let _ := TauCeti.LaurentSeries.zpowersRescaleAction q
  refine RingHom.ext fun φ ↦ ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MulSemiringAction.toRingEquiv_apply_apply]
  rw [meromorphicGerms.rescaleAction_smul, TauCeti.LaurentSeries.zpowersRescaleAction_smul,
    toAdd_ofAdd, zpow_one]
  exact meromorphicGerms.laurentSeries_rescale q φ

private theorem hasInvariantLattice_extendScalars_laurentSeries (q : ℂˣ) :
    letI := meromorphicGerms.rescaleAction q
    letI := TauCeti.LaurentSeries.zpowersRescaleAction q
    ∀ {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom},
      M.IsRegularSingular →
        ((extendScalars (meromorphicGerms.laurentSeries (𝕜 := ℂ) 0).toRingHom
          (comp_laurentSeries_rescale q)).obj M).HasInvariantLattice ℂ⟦X⟧ := by
  let _ := meromorphicGerms.rescaleAction q
  let _ := TauCeti.LaurentSeries.zpowersRescaleAction q
  intro M hM
  let O := (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)
  have hρO : Function.Semiconj (algebraMap O K) (holomorphicStructureSheaf.rescale q).toRingEquiv
      (meromorphicGerms.rescale q).toRingEquiv := fun s ↦ by
    rw [algebraMap_meromorphicGerms, AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv]
    exact toMeromorphicGerms_rescale q s
  obtain ⟨b, A, hA⟩ := HasInvariantLattice.exists_systemMatrix_eq_map hρO hM
  let f := (meromorphicGerms.laurentSeries (𝕜 := ℂ) 0).toRingHom
  let h := comp_laurentSeries_rescale q
  have hmem (x : O) : ∃ g : ℂ⟦X⟧, algebraMap ℂ⟦X⟧ ℂ⸨X⸩ g = f (algebraMap O K x) := by
    have hr : f (algebraMap O K x) ∈ Set.range (HahnSeries.ofPowerSeries ℤ ℂ) := by
      rw [TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff]
      simp only [f, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      intro k hk
      exact (meromorphicGerms.mem_orderGE_iff_coeff (0 : ℂ) 0 _).mp
        ((meromorphicGerms.mem_orderGE _ 0).mpr (mem_range_toMeromorphicGerms_iff_order_nonneg.mp
          ⟨x, by rw [← algebraMap_meromorphicGerms]⟩)) k hk
    exact hr
  let e := RingEquiv.ofBijective (algebraMap ℂ⟦X⟧ ℂ⸨X⸩).rangeRestrict
    ⟨fun x y hxy ↦ HahnSeries.ofPowerSeries_injective (congrArg Subtype.val hxy),
      (algebraMap ℂ⟦X⟧ ℂ⸨X⸩).rangeRestrict_surjective⟩
  let ψ : O →+* ℂ⟦X⟧ := e.symm.toRingHom.comp ((f.comp (algebraMap O K)).codRestrict _ hmem)
  have hψ (x : O) : algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (ψ x) = f (algebraMap O K x) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨f (algebraMap O K x), hmem x⟩)
  let : Algebra K ℂ⸨X⸩ := f.toAlgebra
  refine hasInvariantLattice_of_systemMatrix_eq_map
    (semiconj_algebraMap_powerSeriesRescaleEquiv q) (b.baseChange ℂ⸨X⸩)
    (Matrix.GeneralLinearGroup.map ψ A) ?_
  calc ((extendScalars f h).obj M).systemMatrix (b.baseChange ℂ⸨X⸩)
      = Matrix.GeneralLinearGroup.map f (M.systemMatrix b) :=
        systemMatrix_extendScalars (M := M) b f h
    _ = Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.map (algebraMap O K) A) :=
        congrArg (Matrix.GeneralLinearGroup.map f) hA
    _ = Matrix.GeneralLinearGroup.map (f.comp (algebraMap O K)) A :=
        (MonoidHom.comp_apply _ _ _).symm.trans (by rw [← Matrix.GeneralLinearGroup.map_comp])
    _ = Matrix.GeneralLinearGroup.map ((algebraMap ℂ⟦X⟧ ℂ⸨X⸩).comp ψ) A :=
        congrArg (fun g : O →+* ℂ⸨X⸩ ↦ Matrix.GeneralLinearGroup.map g A)
          (RingHom.ext fun x ↦ (hψ x).symm)
    _ = Matrix.GeneralLinearGroup.map (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)
          (Matrix.GeneralLinearGroup.map ψ A) := by
        rw [Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply]

/-- Every regular singular meromorphic `q`-difference module has zero multiplicity at every
nonzero slope. -/
theorem slopeMultiplicity_eq_zero_of_isRegularSingular (q : ℂˣ) :
    letI := meromorphicGerms.rescaleAction q
    ∀ {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom}
      (hM : M.HasCyclicPresentation),
      M.IsRegularSingular → ∀ {μ : ℝ}, μ ≠ 0 →
        M.slopeMultiplicity (meromorphicGerms.orderValuation q) hM μ = 0 := by
  let _ := meromorphicGerms.rescaleAction q
  let _ := TauCeti.LaurentSeries.zpowersRescaleAction q
  intro M hM hreg μ hμ
  let vL : ShiftInvariantValuation ℂ⸨X⸩ :=
    ⟨_root_.LaurentSeries.realAddVal ℂ, _root_.LaurentSeries.realAddVal_zpowersRescaleAction_smul q⟩
  let f := (meromorphicGerms.laurentSeries (𝕜 := ℂ) 0).toRingHom
  have hval (x : K) : vL.val (f x) = ((meromorphicGerms.orderValuation q).val x).map (1 * ·) := by
    simp only [vL, f, _root_.LaurentSeries.realAddVal_apply, meromorphicGerms.orderValuation_apply,
      meromorphicGerms.orderTop_laurentSeries, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      WithTop.map_map, one_mul]
    rfl
  have heq := slopeMultiplicity_extendScalars_of_hasCyclicPresentation f
    (comp_laurentSeries_rescale q) vL one_pos hval hM μ
  rw [one_mul] at heq
  rw [← heq]
  exact slopeMultiplicity_eq_zero_of_hasInvariantLattice vL
    (_root_.LaurentSeries.isSeqComplete_realAddVal ℂ)
    (semiconj_algebraMap_powerSeriesRescaleEquiv q)
    (fun g ↦ by
      rw [_root_.LaurentSeries.realAddVal_apply, _root_.LaurentSeries.coe_algebraMap]
      have hg : 0 ≤ (HahnSeries.ofPowerSeries ℤ ℂ g).orderTop :=
        HahnSeries.le_orderTop_iff_forall.mpr fun k hk ↦
          TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨g, rfl⟩ k
            (WithTop.coe_lt_zero.mp hk)
      cases ho : (HahnSeries.ofPowerSeries ℤ ℂ g).orderTop with
      | top => simp
      | coe k =>
        rw [ho] at hg
        simpa using (WithTop.coe_le_coe.mp hg : (0 : ℤ) ≤ k))
    (hM.extendScalars f (comp_laurentSeries_rescale q))
    (hasInvariantLattice_extendScalars_laurentSeries q hreg) hμ

/-- Every regular singular meromorphic `q`-difference module has slope-zero multiplicity equal
to its rank. -/
theorem slopeMultiplicity_zero_eq_finrank_of_isRegularSingular (q : ℂˣ) :
    letI := meromorphicGerms.rescaleAction q
    ∀ {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom}
      (hM : M.HasCyclicPresentation),
      M.IsRegularSingular →
        M.slopeMultiplicity (meromorphicGerms.orderValuation q) hM 0 =
          Module.finrank K M.carrier := by
  let _ := meromorphicGerms.rescaleAction q
  intro M hM hreg
  rw [← finsum_slopeMultiplicity_eq_finrank (meromorphicGerms.orderValuation q) M hM,
    finsum_eq_single _ 0]
  intro μ hμ
  exact slopeMultiplicity_eq_zero_of_isRegularSingular q hM hreg hμ

/-- A cyclically presented meromorphic `q`-difference module is regular singular if and only
if its slope-zero multiplicity equals its rank. -/
theorem isRegularSingular_iff_slopeMultiplicity_zero_eq_finrank (q : ℂˣ) :
    letI := meromorphicGerms.rescaleAction q
    ∀ {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom}
      (hM : M.HasCyclicPresentation),
      M.IsRegularSingular ↔
        M.slopeMultiplicity (meromorphicGerms.orderValuation q) hM 0 =
          Module.finrank K M.carrier := by
  let _ := meromorphicGerms.rescaleAction q
  intro M hM
  refine ⟨slopeMultiplicity_zero_eq_finrank_of_isRegularSingular q hM, fun hm ↦ ?_⟩
  obtain ⟨n, x, h⟩ := hM.exists_isCyclicVector
  have hn : n = Module.finrank K M.carrier := by
    rw [Module.finrank_eq_card_basis h.basis, Fintype.card_fin]
  exact isRegularSingular_of_slopeMultiplicity_zero_eq q h (hm.trans hn.symm)

/-- A cyclically presented meromorphic `q`-difference module is regular singular if and only
if every nonzero slope has multiplicity zero. -/
theorem isRegularSingular_iff_forall_slopeMultiplicity_eq_zero (q : ℂˣ) :
    letI := meromorphicGerms.rescaleAction q
    ∀ {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom}
      (hM : M.HasCyclicPresentation),
      M.IsRegularSingular ↔
        ∀ μ : ℝ, μ ≠ 0 → M.slopeMultiplicity (meromorphicGerms.orderValuation q) hM μ = 0 := by
  let _ := meromorphicGerms.rescaleAction q
  intro M hM
  refine ⟨fun hreg μ hμ ↦ slopeMultiplicity_eq_zero_of_isRegularSingular q hM hreg hμ,
    fun hz ↦ (isRegularSingular_iff_slopeMultiplicity_zero_eq_finrank q hM).mpr ?_⟩
  rw [← finsum_slopeMultiplicity_eq_finrank (meromorphicGerms.orderValuation q) M hM,
    finsum_eq_single _ 0 hz]

/-- For an infinite-order dilation factor, a finite-dimensional meromorphic `q`-difference
module is regular singular if and only if its slope-zero multiplicity equals its rank. -/
theorem isRegularSingular_iff_slopeMultiplicity_zero_eq_finrank_of_not_isOfFinOrder
    {q : ℂˣ} (hq : ¬ IsOfFinOrder q) :
    letI := meromorphicGerms.rescaleAction q
    ∀ (M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom)
      [FiniteDimensional K M.carrier],
      M.IsRegularSingular ↔
        M.slopeMultiplicity (meromorphicGerms.orderValuation q)
          (hasCyclicPresentation_of_not_isOfFinOrder M
            (meromorphicGerms.not_isOfFinOrder_rescaleAction_one hq)) 0 =
          Module.finrank K M.carrier := by
  let _ := meromorphicGerms.rescaleAction q
  intro M _
  exact isRegularSingular_iff_slopeMultiplicity_zero_eq_finrank q _

end FrobeniusModuleCat
end TauCeti
