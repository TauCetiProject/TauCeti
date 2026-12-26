/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Kummer.Basic
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Norm.Basic

/-!
# Restriction and norms in the limit Kummer isomorphism

For an extension `L/K` embedded in a separable closure of `K`, restriction on the inverse
limit of Kummer cohomology corresponds to inclusion on the completed multiplicative groups.
For finite extensions, corestriction corresponds to the completed field norm.

The cohomology maps are induced coordinatewise by `kummerRes` and `kummerCor`, transported to
the `DiscreteH1` coordinates of the tower through `discreteH1Equiv`, rather than being defined
by conjugation through the limit Kummer isomorphism. Compatibility with the
power transitions follows from naturality in the coefficients, in every characteristic.
The resulting
maps are linear for the intrinsic p-adic scalar actions. The restriction square needs no
finiteness assumption on the extension.

Corestriction after restriction is multiplication by the extension degree, in every
characteristic. The corresponding norm-after-inclusion identity
`padicCompletionUnitsNorm_map_algebraMap` is proved in
`TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Norm.Basic`.
All statements use algebraic inverse limits; no finiteness of the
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
theorem kummerRes_kummerH1Transition (m : ℕ)
    (x : DiscreteH1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ (m + 1)))) :
    (kummerRes K (p ^ m) L σ
        (Multiplicative.ofAdd (discreteH1Equiv _ _ (kummerH1Transition p K m x)))).toAdd =
      discreteH1Equiv _ _ (kummerH1Transition p L m ((discreteH1Equiv _ _).symm
        (kummerRes K (p ^ (m + 1)) L σ
          (Multiplicative.ofAdd (discreteH1Equiv _ _ x))).toAdd)) := by
  simp only [discreteH1Equiv_kummerH1Transition, AddEquiv.apply_symm_apply]
  generalize discreteH1Equiv _ _ x = y
  induction y using QuotientAddGroup.induction_on with
  | _ c =>
    simp only [toAdd_kummerRes, toAdd_ofAdd,
      explicitCoeff1_mk, explicitRes1_mk, explicitMap1_mk]
    apply congrArg (fun z : Z1 (AbsoluteGaloisGroup L) (KummerCoeff L (p ^ m)) ↦
      (z : H1 (AbsoluteGaloisGroup L) (KummerCoeff L (p ^ m))))
    apply Subtype.ext
    funext g
    -- The equivariance proofs use different coercions of the bundled coefficient power map.
    erw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply,
      cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
    apply Additive.toMul.injective
    apply Subtype.ext
    simp

/-- Restriction on the inverse limit of the Kummer cohomology groups, induced by restriction
at every finite coefficient level. -/
def kummerH1LimitRes :
    kummerH1Limit p K →+ kummerH1Limit p L :=
  (kummerH1Tower p L).limLift
    (fun m ↦ (discreteH1Equiv _ _).symm.toAddMonoidHom.comp
      ((AddMonoidHom.toMultiplicative.symm (kummerRes K (p ^ m) L σ)).comp
        ((discreteH1Equiv _ _).toAddMonoidHom.comp
          ((Pi.evalAddMonoidHom _ m).comp (kummerH1Limit p K).subtype))))
    (fun m x ↦ by
      simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply,
        AddSubgroup.subtype_apply, AddMonoidHom.toMultiplicative_symm_apply_apply,
        AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
      rw [← (kummerH1Tower p K).mem_lim.mp x.property m, kummerRes_kummerH1Transition p K L σ,
        AddEquiv.symm_apply_apply])

/-- Restriction of a limit class is restriction in every coordinate. -/
@[simp]
theorem kummerH1LimitRes_apply (x : kummerH1Limit p K) (m : ℕ) :
    (kummerH1LimitRes p K L σ x).val m =
      (discreteH1Equiv _ _).symm
        (kummerRes K (p ^ m) L σ (Multiplicative.ofAdd (discreteH1Equiv _ _ (x.val m)))).toAdd := by
  simp [kummerH1LimitRes, CompactCoefficients.Tower.coe_limLift_apply]

/-- The limit Kummer map intertwines completed inclusion and restriction. -/
@[simp]
theorem kummerH1LimitRes_padicKummerMap (hp : (p : K) ≠ 0)
    (x : Additive ↑(padicCompletionUnits p K)) :
    kummerH1LimitRes p K L σ (padicKummerMap p K (isUnit_iff_ne_zero.mpr hp) x) =
      padicKummerMap p L (by simpa using (isUnit_iff_ne_zero.mpr hp).map (algebraMap K L))
        (Additive.ofMul (padicCompletionUnitsMap p ((algebraMap K L) : K →* L) x.toMul)) := by
  symm
  ext m
  obtain ⟨a, ha⟩ := _root_.QuotientGroup.mk'_surjective
    ((powMonoidHom (p ^ m) : Kˣ →* Kˣ).range) (x.toMul.val m)
  have hi : (padicCompletionUnitsMap p ((algebraMap K L) : K →* L) x.toMul).val m =
      (Units.map ((algebraMap K L) : K →* L) a :
        Lˣ ⧸ (powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) :=
    padicCompletionUnitsMap_apply_of_eq p ((algebraMap K L) : K →* L) ha.symm
  rw [padicKummerMap_apply_of_eq _ (x := Additive.ofMul
      (padicCompletionUnitsMap p ((algebraMap K L) : K →* L) x.toMul)) hi,
    kummerH1LimitRes_apply, padicKummerMap_apply_of_eq (isUnit_iff_ne_zero.mpr hp) ha.symm,
    AddEquiv.apply_symm_apply, ofAdd_toAdd, kummerRes_kummerMap]
  simp only [RingHom.toMonoidHom_eq_coe]

section PadicRestriction

variable [Fact p.Prime]

/-- Restriction on the Kummer cohomology limit is p-adic linear. -/
def kummerH1LimitResLinear :
    kummerH1Limit p K →ₗ[ℤ_[p]] kummerH1Limit p L where
  toFun := kummerH1LimitRes p K L σ
  map_add' := map_add _
  map_smul' a x := by
    ext m
    simp only [kummerH1LimitRes_apply, kummerH1Limit_smul_apply, map_nsmul, ofAdd_nsmul,
      map_pow, toAdd_pow, RingHom.id_apply]

/-- The linear restriction is the coordinatewise restriction homomorphism. -/
@[simp]
theorem kummerH1LimitResLinear_apply (x : kummerH1Limit p K) :
    kummerH1LimitResLinear p K L σ x = kummerH1LimitRes p K L σ x :=
  (rfl)

/-- The inverse limit Kummer isomorphism carries restriction to completed inclusion. -/
@[simp]
theorem padicKummerEquiv_symm_kummerH1LimitRes (hp : (p : K) ≠ 0) (y : kummerH1Limit p K) :
    (padicKummerEquiv p L (by simpa using (isUnit_iff_ne_zero.mpr hp).map (algebraMap K L))).symm
        (kummerH1LimitRes p K L σ y) =
      padicCompletionUnitsMapLinear p ((algebraMap K L) : K →* L)
        ((padicKummerEquiv p K (isUnit_iff_ne_zero.mpr hp)).symm y) := by
  rw [LinearEquiv.symm_apply_eq, padicKummerEquiv_apply,
    padicCompletionUnitsMapLinear_apply, ← kummerH1LimitRes_padicKummerMap p K L σ hp,
    ← padicKummerEquiv_apply, LinearEquiv.apply_symm_apply]

end PadicRestriction

section Finite

variable [FiniteDimensional K L]

/-- Corestriction of Kummer cohomology commutes with the power transitions. -/
theorem kummerCor_kummerH1Transition (m : ℕ)
    (x : DiscreteH1 (AbsoluteGaloisGroup L) (KummerCoeff L (p ^ (m + 1)))) :
    (kummerCor K (p ^ m) L σ
        (Multiplicative.ofAdd (discreteH1Equiv _ _ (kummerH1Transition p L m x)))).toAdd =
      discreteH1Equiv _ _ (kummerH1Transition p K m ((discreteH1Equiv _ _).symm
        (kummerCor K (p ^ (m + 1)) L σ
          (Multiplicative.ofAdd (discreteH1Equiv _ _ x))).toAdd)) := by
  simp only [discreteH1Equiv_kummerH1Transition, AddEquiv.apply_symm_apply, toAdd_kummerCor,
    toAdd_ofAdd, explicitCoeff1_eq_explicitMap1]
  rw [← explicitCor1_explicitMap1_id _ _ _ _ _ continuous_of_discreteTopology
    (fun g z ↦ (kummerCoeffPow K _).map_smul g z)]
  apply congrArg (explicitCor1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m))
    σ.fieldRange.fixingSubgroup (isOpen_fixingSubgroup_fieldRange K L σ))
  exact explicitMap1_explicitMap1_of_comp_eq
    (hφ := by ext g; rfl)
    (hqf := by
      apply AddMonoidHom.ext
      intro z
      simp only [AddMonoidHom.comp_apply]
      apply Additive.toMul.injective
      apply Subtype.ext
      simp) ..

/-- Corestriction on the inverse limit of Kummer cohomology, induced by corestriction at
every finite coefficient level. -/
def kummerH1LimitCor :
    kummerH1Limit p L →+ kummerH1Limit p K :=
  (kummerH1Tower p K).limLift
    (fun m ↦ (discreteH1Equiv _ _).symm.toAddMonoidHom.comp
      ((AddMonoidHom.toMultiplicative.symm (kummerCor K (p ^ m) L σ)).comp
        ((discreteH1Equiv _ _).toAddMonoidHom.comp
          ((Pi.evalAddMonoidHom _ m).comp (kummerH1Limit p L).subtype))))
    (fun m x ↦ by
      simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply,
        AddSubgroup.subtype_apply, AddMonoidHom.toMultiplicative_symm_apply_apply,
        AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
      rw [← (kummerH1Tower p L).mem_lim.mp x.property m, kummerCor_kummerH1Transition p K L σ,
        AddEquiv.symm_apply_apply])

/-- Corestriction of a limit class is corestriction in every coordinate. -/
@[simp]
theorem kummerH1LimitCor_apply (x : kummerH1Limit p L) (m : ℕ) :
    (kummerH1LimitCor p K L σ x).val m =
      (discreteH1Equiv _ _).symm
        (kummerCor K (p ^ m) L σ (Multiplicative.ofAdd (discreteH1Equiv _ _ (x.val m)))).toAdd := by
  simp [kummerH1LimitCor, CompactCoefficients.Tower.coe_limLift_apply]

variable [Fact p.Prime]

/-- The limit Kummer map intertwines the completed norm and corestriction. -/
@[simp]
theorem kummerH1LimitCor_padicKummerMap (hp : (p : K) ≠ 0)
    (x : Additive ↑(padicCompletionUnits p L)) :
    kummerH1LimitCor p K L σ
        (padicKummerMap p L (by simpa using (isUnit_iff_ne_zero.mpr hp).map (algebraMap K L)) x) =
      padicKummerMap p K (isUnit_iff_ne_zero.mpr hp)
        (padicCompletionUnitsNorm p K L x) := by
  symm
  ext m
  obtain ⟨a, ha⟩ := _root_.QuotientGroup.mk'_surjective
    ((powMonoidHom (p ^ m) : Lˣ →* Lˣ).range) (x.toMul.val m)
  have hn : (padicCompletionUnitsNorm p K L x).toMul.val m = Algebra.normUnits K a := by
    rw [padicCompletionUnitsNorm_apply, ← ha, QuotientGroup.mk'_apply,
      padicCompletionPowerClassNorm_mk]
  rw [padicKummerMap_apply_of_eq (isUnit_iff_ne_zero.mpr hp) hn, kummerH1LimitCor_apply,
    padicKummerMap_apply_of_eq _ ha.symm, AddEquiv.apply_symm_apply, ofAdd_toAdd,
    kummerCor_kummerMap]

/-- The limit Kummer isomorphism carries the completed norm to corestriction. -/
theorem kummerH1LimitCor_padicKummerEquiv (hp : (p : K) ≠ 0)
    (x : Additive ↑(padicCompletionUnits p L)) :
    kummerH1LimitCor p K L σ
        (padicKummerEquiv p L (by simpa using (isUnit_iff_ne_zero.mpr hp).map (algebraMap K L)) x) =
      padicKummerEquiv p K (isUnit_iff_ne_zero.mpr hp) (padicCompletionUnitsNorm p K L x) := by
  rw [padicKummerEquiv_apply, padicKummerEquiv_apply, kummerH1LimitCor_padicKummerMap p K L σ hp]

/-- Corestriction on the Kummer cohomology limit is p-adic linear. -/
def kummerH1LimitCorLinear :
    kummerH1Limit p L →ₗ[ℤ_[p]] kummerH1Limit p K where
  toFun := kummerH1LimitCor p K L σ
  map_add' := map_add _
  map_smul' a x := by
    ext m
    simp only [kummerH1LimitCor_apply, kummerH1Limit_smul_apply, map_nsmul, ofAdd_nsmul,
      map_pow, toAdd_pow, RingHom.id_apply]

/-- The linear corestriction is the coordinatewise corestriction homomorphism. -/
@[simp]
theorem kummerH1LimitCorLinear_apply (x : kummerH1Limit p L) :
    kummerH1LimitCorLinear p K L σ x = kummerH1LimitCor p K L σ x :=
  (rfl)

/-- The inverse limit Kummer isomorphism carries corestriction to the completed norm. -/
@[simp]
theorem padicKummerEquiv_symm_kummerH1LimitCor (hp : (p : K) ≠ 0) (y : kummerH1Limit p L) :
    (padicKummerEquiv p K (isUnit_iff_ne_zero.mpr hp)).symm (kummerH1LimitCor p K L σ y) =
      padicCompletionUnitsNorm p K L
        ((padicKummerEquiv p L
          (by simpa using (isUnit_iff_ne_zero.mpr hp).map (algebraMap K L))).symm y) := by
  rw [LinearEquiv.symm_apply_eq, ← kummerH1LimitCor_padicKummerEquiv p K L σ hp,
    LinearEquiv.apply_symm_apply]

omit [Fact p.Prime] in
/-- Corestriction after restriction on the Kummer limit is multiplication by the degree,
in every characteristic and for any natural number `p`. -/
@[simp]
theorem kummerH1LimitCor_kummerH1LimitRes (y : kummerH1Limit p K) :
    kummerH1LimitCor p K L σ (kummerH1LimitRes p K L σ y) =
      Module.finrank K L • y := by
  ext m
  apply (discreteH1Equiv _ _).injective
  simp only [kummerH1LimitCor_apply, kummerH1LimitRes_apply, AddEquiv.apply_symm_apply,
    toAdd_kummerCor, toAdd_kummerRes, toAdd_ofAdd, AddSubgroup.coe_nsmul, Pi.smul_apply,
    map_nsmul]
  generalize discreteH1Equiv _ _ (y.val m) = z
  rw [← galoisSubgroup_index K L σ, galoisSubgroup_toSubgroup,
    ← explicitCor1_comp_res1 _ _ _ (isOpen_fixingSubgroup_fieldRange K L σ)]
  apply congrArg (explicitCor1 (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m))
    σ.fieldRange.fixingSubgroup (isOpen_fixingSubgroup_fieldRange K L σ))
  rw [← AddMonoidHom.comp_apply,
    ← explicitMap1_comp (G := ↥σ.fieldRange.fixingSubgroup) (M := KummerCoeff K (p ^ m))
      (H := AbsoluteGaloisGroup L) (N := KummerCoeff L (p ^ m))
      (K := ↥σ.fieldRange.fixingSubgroup) (P := KummerCoeff K (p ^ m))]
  have hφ : (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom.comp
        (absoluteGaloisGroupEquivFixingSubgroup K L σ).symm.toContinuousMonoidHom =
      ContinuousMonoidHom.id _ := by ext g; simp
  have hf : (kummerCoeffMapSymm K (p ^ m) L σ).comp (kummerCoeffMap K (p ^ m) L σ) =
      AddMonoidHom.id _ := by ext z; simp
  rw [explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ hφ hf
    (hq := continuous_id) (hψ := fun _ _ ↦ rfl),
    explicitMap1_id ↥σ.fieldRange.fixingSubgroup (KummerCoeff K (p ^ m)),
    AddMonoidHom.id_apply]

end Finite

end TauCeti
