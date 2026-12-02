/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Inclusion
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Kummer
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Norm.Basic

/-!
# Restriction and norms in the limit Kummer isomorphism

For an extension `L/K` embedded in a separable closure of `K`, restriction on the inverse
limit of Kummer cohomology corresponds to inclusion on the completed multiplicative groups.
For finite extensions, corestriction corresponds to the completed field norm.

The cohomology maps are induced coordinatewise by `kummerRes` and `kummerCor`, rather than
being defined by conjugation through the limit Kummer isomorphism. Compatibility with the
power transitions follows from the finite-level Kummer squares and Hilbert 90. The resulting
maps are linear for the intrinsic p-adic scalar actions. The restriction square needs no
finiteness assumption on the extension.

The norm after inclusion, and corestriction after restriction, are multiplication by the
extension degree. All statements use algebraic inverse limits; no finiteness of the
power-class groups or local-field topology is assumed.

## References

* K. Rubin, *Euler Systems*, Appendix B, §4, Proposition 4.2 and Corollary 4.4.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (6.2.1)
  and the restriction and norm squares following it.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

variable (p : ℕ) (K L : Type*)

variable [Field K] [Field L] [Algebra K L]
variable (σ : L →ₐ[K] SeparableClosure K)

/-- Restriction of Kummer cohomology commutes with the power transitions. -/
theorem kummerH1Transition_res (hp : IsUnit (p : K)) (m : ℕ)
    (x : H1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ (m + 1)))) :
    (kummerRes K (p ^ m) L σ (Multiplicative.ofAdd (kummerH1Transition p K m x))).toAdd =
      kummerH1Transition p L m
        (kummerRes K (p ^ (m + 1)) L σ (Multiplicative.ofAdd x)).toAdd := by
  obtain ⟨a, ha⟩ := kummerMap_surjective (hp.natCast_pow (m + 1)) (Multiplicative.ofAdd x)
  have hpL : IsUnit (p : L) := by simpa using hp.map (algebraMap K L)
  have hx := congrArg Multiplicative.toAdd ha
  simp only [toAdd_ofAdd] at hx
  rw [← hx]
  simp only [ofAdd_toAdd, kummerH1Transition_kummerMap hp, kummerRes_kummerMap,
    kummerH1Transition_kummerMap hpL]

/-- Restriction on the inverse limit of the Kummer cohomology groups, induced by restriction
at every finite coefficient level. -/
def kummerH1LimitRes (hp : IsUnit (p : K)) :
    kummerH1Limit p K →+ kummerH1Limit p L :=
  (kummerH1Tower p L).limLift
    (fun m ↦ (AddMonoidHom.toMultiplicative.symm (kummerRes K (p ^ m) L σ)).comp
      ((Pi.evalAddMonoidHom _ m).comp (kummerH1Limit p K).subtype))
    (fun m x ↦ by
      simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply,
        AddSubgroup.subtype_apply, AddMonoidHom.toMultiplicative_symm_apply_apply]
      rw [← kummerH1Transition_res p K L σ hp,
        (kummerH1Tower p K).mem_lim.mp x.property m])

/-- Restriction of a limit class is restriction in every coordinate. -/
@[simp]
theorem kummerH1LimitRes_apply (hp : IsUnit (p : K)) (x : kummerH1Limit p K) (m : ℕ) :
    (kummerH1LimitRes p K L σ hp x).val m =
      (kummerRes K (p ^ m) L σ (Multiplicative.ofAdd (x.val m))).toAdd := by
  simp [kummerH1LimitRes, CompactCoefficients.Tower.coe_limLift_apply]

/-- The limit Kummer map intertwines completed inclusion and restriction. -/
theorem padicKummerMap_res (hp : IsUnit (p : K)) (x : Additive ↑(padicCompletionUnits p K)) :
    padicKummerMap p L (by simpa using hp.map (algebraMap K L))
        (Additive.ofMul (padicCompletionUnitsInclusion p K L x.toMul)) =
      kummerH1LimitRes p K L σ hp (padicKummerMap p K hp x) := by
  ext m
  obtain ⟨a, ha⟩ := _root_.QuotientGroup.mk'_surjective
    ((powMonoidHom (p ^ m) : Kˣ →* Kˣ).range) (x.toMul.val m)
  have hi : (Additive.ofMul (padicCompletionUnitsInclusion p K L x.toMul)).toMul.val m =
      (Units.map (algebraMap K L).toMonoidHom a :
        Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) :=
    padicCompletionUnitsInclusion_apply_of_eq p K L ha.symm
  rw [padicKummerMap_apply_of_eq _ hi,
    kummerH1LimitRes_apply, padicKummerMap_apply_of_eq hp ha.symm, ofAdd_toAdd,
    kummerRes_kummerMap]

section PadicRestriction

variable [Fact p.Prime]

/-- Restriction on the Kummer cohomology limit is p-adic linear. -/
def kummerH1LimitResLinear (hp : IsUnit (p : K)) :
    kummerH1Limit p K →ₗ[ℤ_[p]] kummerH1Limit p L where
  toFun := kummerH1LimitRes p K L σ hp
  map_add' := map_add _
  map_smul' a x := by
    ext m
    simp only [kummerH1LimitRes_apply, kummerH1Limit_smul_apply]
    exact map_nsmul (AddMonoidHom.toMultiplicative.symm (kummerRes K (p ^ m) L σ))
      (a.appr m) (x.val m)

/-- The linear restriction is the coordinatewise restriction homomorphism. -/
@[simp]
theorem kummerH1LimitResLinear_apply (hp : IsUnit (p : K)) (x : kummerH1Limit p K) :
    kummerH1LimitResLinear p K L σ hp x = kummerH1LimitRes p K L σ hp x :=
  (rfl)

/-- The inverse limit Kummer isomorphism carries restriction to completed inclusion. -/
@[simp]
theorem padicKummerEquiv_symm_res (hp : IsUnit (p : K)) (y : kummerH1Limit p K) :
    (padicKummerEquiv p L (by simpa using hp.map (algebraMap K L))).symm
        (kummerH1LimitRes p K L σ hp y) =
      padicCompletionUnitsInclusionLinear p K L ((padicKummerEquiv p K hp).symm y) := by
  rw [LinearEquiv.symm_apply_eq, padicKummerEquiv_apply,
    padicCompletionUnitsInclusionLinear_apply, padicKummerMap_res,
    ← padicKummerEquiv_apply, LinearEquiv.apply_symm_apply]

end PadicRestriction

section Finite

variable [FiniteDimensional K L]

/-- Corestriction of Kummer cohomology commutes with the power transitions. -/
theorem kummerH1Transition_cor (hp : IsUnit (p : K)) (m : ℕ)
    (x : H1 (AbsoluteGaloisGroup L) (KummerCoeff L (p ^ (m + 1)))) :
    (kummerCor K (p ^ m) L σ (Multiplicative.ofAdd (kummerH1Transition p L m x))).toAdd =
      kummerH1Transition p K m
        (kummerCor K (p ^ (m + 1)) L σ (Multiplicative.ofAdd x)).toAdd := by
  have hpL : IsUnit (p : L) := by simpa using hp.map (algebraMap K L)
  obtain ⟨a, ha⟩ := kummerMap_surjective (hpL.natCast_pow (m + 1)) (Multiplicative.ofAdd x)
  have hx := congrArg Multiplicative.toAdd ha
  simp only [toAdd_ofAdd] at hx
  rw [← hx]
  simp only [ofAdd_toAdd, kummerH1Transition_kummerMap hpL, kummerCor_kummerMap,
    kummerH1Transition_kummerMap hp]

/-- Corestriction on the inverse limit of Kummer cohomology, induced by corestriction at
every finite coefficient level. -/
def kummerH1LimitCor (hp : IsUnit (p : K)) :
    kummerH1Limit p L →+ kummerH1Limit p K :=
  (kummerH1Tower p K).limLift
    (fun m ↦ (AddMonoidHom.toMultiplicative.symm (kummerCor K (p ^ m) L σ)).comp
      ((Pi.evalAddMonoidHom _ m).comp (kummerH1Limit p L).subtype))
    (fun m x ↦ by
      simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply,
        AddSubgroup.subtype_apply, AddMonoidHom.toMultiplicative_symm_apply_apply]
      rw [← kummerH1Transition_cor p K L σ hp,
        (kummerH1Tower p L).mem_lim.mp x.property m])

/-- Corestriction of a limit class is corestriction in every coordinate. -/
@[simp]
theorem kummerH1LimitCor_apply (hp : IsUnit (p : K)) (x : kummerH1Limit p L) (m : ℕ) :
    (kummerH1LimitCor p K L σ hp x).val m =
      (kummerCor K (p ^ m) L σ (Multiplicative.ofAdd (x.val m))).toAdd := by
  simp [kummerH1LimitCor, CompactCoefficients.Tower.coe_limLift_apply]

variable [Fact p.Prime]

/-- The limit Kummer map intertwines the completed norm and corestriction. -/
theorem padicKummerMap_norm (hp : IsUnit (p : K)) (x : Additive ↑(padicCompletionUnits p L)) :
    padicKummerMap p K hp (padicCompletionUnitsNorm p K L x) =
      kummerH1LimitCor p K L σ hp
        (padicKummerMap p L (by simpa using hp.map (algebraMap K L)) x) := by
  ext m
  obtain ⟨a, ha⟩ := _root_.QuotientGroup.mk'_surjective
    ((powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) (x.toMul.val m)
  have hn : (padicCompletionUnitsNorm p K L x).toMul.val m = Algebra.normUnits K a := by
    rw [padicCompletionUnitsNorm_apply, ← ha, QuotientGroup.mk'_apply,
      padicCompletionPowerClassNorm_mk]
  rw [padicKummerMap_apply_of_eq hp hn, kummerH1LimitCor_apply,
    padicKummerMap_apply_of_eq _ ha.symm, ofAdd_toAdd, kummerCor_kummerMap]

/-- Corestriction on the Kummer cohomology limit is p-adic linear. -/
def kummerH1LimitCorLinear (hp : IsUnit (p : K)) :
    kummerH1Limit p L →ₗ[ℤ_[p]] kummerH1Limit p K where
  toFun := kummerH1LimitCor p K L σ hp
  map_add' := map_add _
  map_smul' a x := by
    ext m
    simp only [kummerH1LimitCor_apply, kummerH1Limit_smul_apply]
    exact map_nsmul (AddMonoidHom.toMultiplicative.symm (kummerCor K (p ^ m) L σ))
      (a.appr m) (x.val m)

/-- The linear corestriction is the coordinatewise corestriction homomorphism. -/
@[simp]
theorem kummerH1LimitCorLinear_apply (hp : IsUnit (p : K)) (x : kummerH1Limit p L) :
    kummerH1LimitCorLinear p K L σ hp x = kummerH1LimitCor p K L σ hp x :=
  (rfl)

/-- The inverse limit Kummer isomorphism carries corestriction to the completed norm. -/
@[simp]
theorem padicKummerEquiv_symm_cor (hp : IsUnit (p : K)) (y : kummerH1Limit p L) :
    (padicKummerEquiv p K hp).symm (kummerH1LimitCor p K L σ hp y) =
      padicCompletionUnitsNorm p K L
        ((padicKummerEquiv p L (by simpa using hp.map (algebraMap K L))).symm y) := by
  rw [LinearEquiv.symm_apply_eq, padicKummerEquiv_apply, padicKummerMap_norm,
    ← padicKummerEquiv_apply, LinearEquiv.apply_symm_apply]

omit σ in
/-- The norm after inclusion on completions is multiplication by the extension degree. -/
@[simp]
theorem padicCompletionUnitsNorm_inclusion (x : Additive ↑(padicCompletionUnits p K)) :
    padicCompletionUnitsNorm p K L
        (Additive.ofMul (padicCompletionUnitsInclusion p K L x.toMul)) =
      Module.finrank K L • x := by
  apply Additive.toMul.injective
  ext m
  obtain ⟨a, ha⟩ := _root_.QuotientGroup.mk'_surjective
    ((powMonoidHom (p ^ m) : Kˣ →* Kˣ).range) (x.toMul.val m)
  simp only [padicCompletionUnitsNorm_apply,
    toMul_ofMul, padicCompletionUnitsInclusion_apply_of_eq p K L ha.symm,
    padicCompletionPowerClassNorm_mk,
    toMul_nsmul, Subgroup.coe_pow, Pi.pow_apply, ← ha, QuotientGroup.mk'_apply]
  simpa only [RingHom.toMonoidHom_eq_coe, ← QuotientGroup.mk_pow] using
    congrArg (fun b : Kˣ ↦ (b : Kˣ ⧸ (powMonoidHom (p ^ m) : Kˣ →* Kˣ).range))
      (Algebra.normUnits_unitsMap_algebraMap K (S := L) a)

/-- Corestriction after restriction on the Kummer limit is multiplication by the degree. -/
@[simp]
theorem kummerH1LimitCor_res (hp : IsUnit (p : K)) (y : kummerH1Limit p K) :
    kummerH1LimitCor p K L σ hp (kummerH1LimitRes p K L σ hp y) =
      Module.finrank K L • y := by
  obtain ⟨x, rfl⟩ := padicKummerMap_surjective hp y
  rw [← padicKummerMap_res, ← padicKummerMap_norm, padicCompletionUnitsNorm_inclusion,
    map_nsmul]

end Finite

end TauCeti
