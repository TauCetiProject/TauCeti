/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
public import TauCeti.RingTheory.Localization.TotalQuotient
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.Algebra.MonoidAlgebra.CosetBasis

/-!
# Regular exchange in a Laurent chart

For a Laurent polynomial `E` in the variables other than `i`, the substitution
`X i ↦ E * (X i)⁻¹` fixes `E` and is its own inverse after inverting `E`. If `E`
is regular, this gives an involution of the total quotient semiring of the Laurent
ring. The commutative exchange substitution is used in Berenstein, Fomin and
Zelevinsky, *Cluster algebras III: Upper bounds and double Bruhat cells*, §4.
-/

public section

namespace TauCeti.LaurentRing

variable {R I J : Type*} [CommSemiring R]

/-- Renaming variables along an injection preserves and reflects regularity. -/
theorem isRegular_rename_iff {f : I → J} (hf : Function.Injective f) {p : LaurentRing R I} :
    IsRegular (rename f p) ↔ IsRegular p := by
  let g : (I →₀ ℤ) →+ (J →₀ ℤ) := Finsupp.mapDomain.addMonoidHom f
  have hg : Function.Injective g := fun a b hab ↦ Finsupp.mapDomain_injective hf (by
    simpa only [g, Finsupp.mapDomain.addMonoidHom_apply] using hab)
  have heq : rename f p = _root_.AddMonoidAlgebra.mapDomainRingHom R g p := by
    simp only [rename_apply, _root_.AddMonoidAlgebra.mapDomainRingHom_apply, g]
    rfl
  rw [heq]
  exact AddMonoidAlgebra.isRegular_mapDomainRingHom_iff g hg

variable (i : I) (E : LaurentRing R {j : I // j ≠ i})

local notation "E₀" => rename Subtype.val E
local notation "A" => Localization.Away (E₀ : LaurentRing R I)

private noncomputable def exchangeAwayEval : LaurentRing R I →ₐ[R] A := by
  classical
  let f := Units.map (algebraMap (LaurentRing R I) A).toMonoidHom
  exact aeval (Function.update (fun j ↦ f (unitX j)) i
    ((IsLocalization.Away.algebraMap_isUnit (S := A) E₀).unit * (f (unitX i))⁻¹))

private theorem exchangeAwayEval_X_self :
    exchangeAwayEval i E (X i) = algebraMap (LaurentRing R I) A
      (E₀ * (↑((unitX i : (LaurentRing R I)ˣ)⁻¹))) := by
  classical
  simp [exchangeAwayEval, map_mul]

private theorem exchangeAwayEval_X_of_ne {j : I} (hj : j ≠ i) :
    exchangeAwayEval i E (X j) = algebraMap (LaurentRing R I) A (X j) := by
  classical
  simp [exchangeAwayEval, Function.update_of_ne hj]

private theorem exchangeAwayEval_rename (p : LaurentRing R {j : I // j ≠ i}) :
    exchangeAwayEval i E (rename Subtype.val p) = algebraMap (LaurentRing R I) A
      (rename Subtype.val p) := by
  have h : (exchangeAwayEval i E).comp (rename (K := {j : I // j ≠ i}) Subtype.val) =
      (Algebra.algHom R (LaurentRing R I) A).comp (rename Subtype.val) := by
    apply algHom_ext
    intro j
    simpa only [AlgHom.comp_apply, rename_X, Algebra.algHom, IsScalarTower.toAlgHom_apply]
      using exchangeAwayEval_X_of_ne i E j.property
  exact DFunLike.congr_fun h p

private noncomputable def exchangeAwayHom : A →ₐ[R] A :=
  IsLocalization.Away.liftAlgHom E₀ (f := exchangeAwayEval i E)
    (by rw [exchangeAwayEval_rename]; exact IsLocalization.Away.algebraMap_isUnit (S := A) E₀)

private theorem exchangeAwayHom_algebraMap (p : LaurentRing R I) :
    exchangeAwayHom i E (algebraMap (LaurentRing R I) A p) = exchangeAwayEval i E p := by
  rw [exchangeAwayHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

private theorem exchangeAwayHom_comp :
    (exchangeAwayHom i E).comp (exchangeAwayHom i E) = AlgHom.id R A := by
  apply IsLocalization.algHom_ext (Submonoid.powers E₀)
  apply algHom_ext
  intro j
  simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.algHom, IsScalarTower.toAlgHom_apply]
  by_cases hj : j = i
  · subst j
    let x := algebraMap (LaurentRing R I) A (X i)
    let f := exchangeAwayHom i E
    have hx : IsUnit x := (isUnit_X (R := R) i).map (algebraMap _ _)
    have hfx : f x * x = algebraMap (LaurentRing R I) A E₀ := by
      dsimp only [f, x]
      rw [exchangeAwayHom_algebraMap, exchangeAwayEval_X_self, ← map_mul, ← val_unitX,
        mul_assoc, Units.inv_mul, mul_one]
    have hffx : f (f x) * f x = algebraMap (LaurentRing R I) A E₀ := by
      rw [← map_mul, hfx, exchangeAwayHom_algebraMap, exchangeAwayEval_rename]
    exact (hx.map f).mul_left_inj.mp (hffx.trans ((mul_comm x (f x)).trans hfx).symm)
  · rw [exchangeAwayHom_algebraMap, exchangeAwayEval_X_of_ne i E hj,
      exchangeAwayHom_algebraMap, exchangeAwayEval_X_of_ne i E hj]

/-- In the Laurent ring with `E` inverted, exchanging `X i` with `E * (X i)⁻¹` is an
involutive algebra automorphism. -/
noncomputable def exchangeAwayEquiv : A ≃ₐ[R] A :=
  AlgEquiv.ofAlgHom (exchangeAwayHom i E) (exchangeAwayHom i E)
    (exchangeAwayHom_comp i E) (exchangeAwayHom_comp i E)

/-- The selected coordinate is sent to the exchange numerator times its inverse. -/
@[simp] theorem exchangeAwayEquiv_X_self :
    exchangeAwayEquiv i E (algebraMap (LaurentRing R I) A (X i)) =
      algebraMap (LaurentRing R I) A (E₀ * (↑((unitX i : (LaurentRing R I)ˣ)⁻¹))) :=
  (exchangeAwayHom_algebraMap i E (X i)).trans (exchangeAwayEval_X_self i E)

/-- All other coordinates are fixed by the localized exchange. -/
theorem exchangeAwayEquiv_X_of_ne {j : I} (hj : j ≠ i) :
    exchangeAwayEquiv i E (algebraMap (LaurentRing R I) A (X j)) =
      algebraMap (LaurentRing R I) A (X j) :=
  (exchangeAwayHom_algebraMap i E (X j)).trans (exchangeAwayEval_X_of_ne i E hj)

/-- Exchange fixes the full Laurent ring on the remaining coordinates. -/
theorem exchangeAwayEquiv_rename (p : LaurentRing R {j : I // j ≠ i}) :
    exchangeAwayEquiv i E (algebraMap (LaurentRing R I) A (rename Subtype.val p)) =
      algebraMap (LaurentRing R I) A (rename Subtype.val p) :=
  (exchangeAwayHom_algebraMap i E _).trans (exchangeAwayEval_rename i E p)

/-- The localized exchange is its own inverse. -/
@[simp] theorem exchangeAwayEquiv_symm : (exchangeAwayEquiv i E).symm = exchangeAwayEquiv i E :=
  (rfl)

variable (hE : IsRegular E)

include hE in
private theorem powers_rename_le_regulars :
    Submonoid.powers E₀ ≤ regulars (LaurentRing R I) := by
  rintro _ ⟨n, rfl⟩
  exact mem_regulars.mpr (((isRegular_rename_iff Subtype.val_injective).mpr hE).pow n)

local notation "Q" => TotalQuotient (LaurentRing R I)

private noncomputable def exchangeTotalQuotientData :
    {f : Q ≃ₐ[R] Q // f.symm = f ∧ ∀ p : LaurentRing R I,
      f (algebraMap (LaurentRing R I) Q p) =
        IsLocalization.Away.lift E₀
          (TotalQuotient.isUnit_algebraMap_iff.mpr ((isRegular_rename_iff
            Subtype.val_injective).mpr hE)) (exchangeAwayEquiv i E (algebraMap _ A p))} := by
  let h := powers_rename_le_regulars i E hE
  letI : Algebra A Q := IsLocalization.localizationAlgebraOfSubmonoidLe A Q _ _ h
  letI : IsScalarTower (LaurentRing R I) A Q :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A Q _ _ h
  letI : IsScalarTower R A Q := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R (LaurentRing R I) A,
      IsScalarTower.algebraMap_apply R (LaurentRing R I) Q,
      IsScalarTower.algebraMap_apply (LaurentRing R I) A Q]
  let _ := TotalQuotient.isLocalization_of_isLocalization (S := A) (T := Q) _ h
  let g := exchangeAwayEquiv i E
  have hreg : Submonoid.map g (regulars A) = regulars A := by
    ext x
    obtain ⟨y, rfl⟩ := g.surjective x
    rw [Submonoid.mem_map, mem_regulars]
    have hy : IsRegular y ↔ IsRegular (g y) := by
      simp only [Commute.isRegular_iff (Commute.all _), isLeftRegular_iff]
      exact Equiv.isSMulRegular_congr (e := g.toEquiv) (map_mul g y)
    exact ⟨fun ⟨z, hz, hz'⟩ ↦ hy.mp (g.injective hz' ▸ mem_regulars.mp hz),
      fun hx ↦ ⟨y, mem_regulars.mpr (hy.mpr hx), rfl⟩⟩
  refine ⟨IsLocalization.algEquivOfAlgEquiv Q Q g hreg, ?_, fun p ↦ ?_⟩
  · simp only [IsLocalization.algEquivOfAlgEquiv_symm, g, exchangeAwayEquiv_symm]
  · rw [IsScalarTower.algebraMap_apply (LaurentRing R I) A Q]
    exact IsLocalization.algEquivOfAlgEquiv_eq (h := g) (H := hreg) _

/-- A regular exchange induces an algebra automorphism of the total quotient semiring. -/
noncomputable def exchangeEquiv : Q ≃ₐ[R] Q :=
  (exchangeTotalQuotientData i E hE).val

/-- Regular exchange is its own inverse. -/
@[simp] theorem exchangeEquiv_symm : (exchangeEquiv i E hE).symm = exchangeEquiv i E hE :=
  (exchangeTotalQuotientData i E hE).property.1

/-- In the total quotient semiring the selected coordinate is replaced by the exchange numerator
times its inverse. -/
@[simp] theorem exchangeEquiv_X_self :
    exchangeEquiv i E hE (algebraMap (LaurentRing R I) Q (X i)) =
      algebraMap (LaurentRing R I) Q (E₀ * (↑((unitX i : (LaurentRing R I)ˣ)⁻¹))) := by
  rw [exchangeEquiv, (exchangeTotalQuotientData i E hE).property.2,
    exchangeAwayEquiv_X_self, IsLocalization.Away.lift_eq]

/-- Regular exchange fixes the other coordinates in the total quotient semiring. -/
theorem exchangeEquiv_X_of_ne {j : I} (hj : j ≠ i) :
    exchangeEquiv i E hE (algebraMap (LaurentRing R I) Q (X j)) =
      algebraMap (LaurentRing R I) Q (X j) := by
  rw [exchangeEquiv, (exchangeTotalQuotientData i E hE).property.2,
    exchangeAwayEquiv_X_of_ne i E hj, IsLocalization.Away.lift_eq]

/-- In the total quotient semiring, regular exchange fixes the Laurent ring of the untouched
coordinates. -/
theorem exchangeEquiv_rename (p : LaurentRing R {j : I // j ≠ i}) :
    exchangeEquiv i E hE (algebraMap (LaurentRing R I) Q (rename Subtype.val p)) =
      algebraMap (LaurentRing R I) Q (rename Subtype.val p) := by
  rw [exchangeEquiv, (exchangeTotalQuotientData i E hE).property.2,
    exchangeAwayEquiv_rename, IsLocalization.Away.lift_eq]

end TauCeti.LaurentRing
