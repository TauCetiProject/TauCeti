/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.NewtonPolygon.CyclicBasis
public import TauCeti.Analysis.Meromorphic.RegularSingular
public import TauCeti.RingTheory.LaurentSeries.Valuation.Basic

/-!
# From slope zero to regular singularity for meromorphic germs

For a character `χ : Multiplicative ℤ →* ℂˣ`, the generator acts by dilation
by `χ (ofAdd 1)`. Use `zpowersHom ℂˣ q` for the powers of a given `q`.
The order of a meromorphic germ defines a shift-invariant real additive valuation.
If the Newton face at zero has full width, the cyclic basis spans a full invariant
lattice over the holomorphic stalk. This proves regular singularity without a
restriction on the absolute value of the dilation factor.
-/

public noncomputable section

open CategoryTheory Module Multiplicative
open scoped ChangeOfRings ModuleCat.Algebra Manifold

namespace TauCeti

local notation "K" => meromorphicGerms ℂ 0

namespace meromorphicGerms

/-- Dilation of germs by a multiplicative character of the integers. -/
abbrev rescaleAction (χ : Multiplicative ℤ →* ℂˣ) : MulSemiringAction (Multiplicative ℤ) K :=
  MulSemiringAction.compHom K (show Multiplicative ℤ →* RingAut K from {
    toFun a := (rescale (χ a)).toRingEquiv
    map_one' := by ext f : 1; simp
    map_mul' a b := by ext f : 1; simp })

/-- Order of a germ, viewed as a real additive valuation invariant under dilation. -/
def orderValuation (χ : Multiplicative ℤ →* ℂˣ) :
    letI := rescaleAction χ
    ShiftInvariantValuation K := by
  letI := rescaleAction χ
  refine ⟨(LaurentSeries.realAddVal ℂ).comap (laurentSeries 0).toRingHom, ?_⟩
  intro a z
  change LaurentSeries.realAddVal ℂ (laurentSeries 0 (rescale (χ a) z)) =
    LaurentSeries.realAddVal ℂ (laurentSeries 0 z)
  rw [LaurentSeries.realAddVal_apply, LaurentSeries.realAddVal_apply,
    orderTop_laurentSeries, orderTop_laurentSeries, order_rescale]

@[simp] theorem orderValuation_apply (χ : Multiplicative ℤ →* ℂˣ) (z : K) :
    (orderValuation χ).val z = (order z).map (fun k : ℤ ↦ (k : ℝ)) := by
  change LaurentSeries.realAddVal ℂ (laurentSeries 0 z) = _
  rw [LaurentSeries.realAddVal_apply, orderTop_laurentSeries]

end meromorphicGerms

namespace FrobeniusModuleCat

open holomorphicStructureSheaf

/-- Full multiplicity at slope zero implies regular singularity for a cyclic
meromorphic difference module. -/
theorem isRegularSingular_of_slopeMultiplicity_zero_eq (χ : Multiplicative ℤ →* ℂˣ) :
    letI := meromorphicGerms.rescaleAction χ
    ∀ {M : FrobeniusModuleCat (meromorphicGerms.rescale (χ (ofAdd 1))).toRingEquiv.toRingHom}
      {n : ℕ} {x : M.carrier} (h : IsCyclicVector K M.frobenius.toAddMonoidHom n x),
      M.slopeMultiplicity (meromorphicGerms.orderValuation χ)
        (hasCyclicPresentation_of_isCyclicVector h) 0 = n → M.IsRegularSingular := by
  let _ := meromorphicGerms.rescaleAction χ
  intro M n x h hm
  let O := (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)
  have hr (z : K) (hz : 0 ≤ (meromorphicGerms.orderValuation χ).val z) :
      z ∈ (algebraMap O K).range := by
    apply mem_range_toMeromorphicGerms_iff_order_nonneg.mpr
    rw [meromorphicGerms.orderValuation_apply] at hz
    cases he : meromorphicGerms.order z with
    | top => exact le_top
    | coe k => simpa [he] using hz
  refine hasInvariantLattice_iff.mpr ⟨Submodule.span O (Set.range h.basis), inferInstance, ?_⟩
  have hi := invariant_span_of_slopeMultiplicity_zero_eq (meromorphicGerms.orderValuation χ)
    (M := M) h (ρ := (holomorphicStructureSheaf.rescale (χ (ofAdd 1))).toRingEquiv)
    (toMeromorphicGerms_rescale _) hr hm
  -- Both presentations of the dilation have the same forward map. Compare their
  -- inverses on images of Frobenius, which exhaust the module.
  refine ⟨hi.1, fun z hz ↦ ?_⟩
  obtain ⟨y, hy⟩ :=
    (frobeniusEquiv (σ := (meromorphicGerms.rescale (χ (ofAdd 1))).toRingEquiv) M).surjective z
  let τ := (meromorphicGerms.rescale (χ (ofAdd 1))).toRingEquiv
  rw [frobeniusEquiv_apply (σ := τ) M y] at hy
  subst z
  rw [frobeniusEquiv_symm_frobenius (σ := τ) M y]
  let σ := MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
  exact Set.mem_of_eq_of_mem (frobeniusEquiv_symm_frobenius (σ := σ) M y).symm (hi.2 hz)

end FrobeniusModuleCat
end TauCeti
