/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Translation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.FieldPoints
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Integrality
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# The Iwasawa decomposition after a large extension of the base

Let `R` be a noetherian domain with fraction field `K`, let `λ` be a cocharacter of a smooth affine
group `G` over `R` with a parabolic semi-invariant function `f`, and let `g ∈ G(K)`. For a nonzero
`ϖ ∈ R`, think of a uniformizer, the function `x ↦ f(x g)` is `c F` for a constant `c ∈ Kˣ` and a
function `F` on `G` that is not divisible by `ϖ`.

Let `V` be a valuation ring over `R` with algebraically closed fraction field `L`, and let
`x ∈ G(V)` be a generic point of `G` such that `F(x)` is a unit for all such `F`; in other words,
`x` reduces to the generic point of the special fibre. Then `g = h p` with `h ∈ G(V)` and
`p ∈ P(λ)(L)` (`TauCeti.Cocharacter.IsParabolicSemiInvariant.exists_mapValue_mul_eq_mapValue`).

Indeed, `x g` is a generic point, so it lies in the big cell, `x g = u p` with `u ∈ U(-λ)(L)` and
`p ∈ P(λ)(L)`. For `y ∈ G(V)` the quotient `f(y u) = f(y x g) / f(x g) = F(y x) / F(x)` is integral.
By the integrality criterion `u ∈ G(V)`, and `h = x⁻¹ u`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §4.4.
-/

public section

open scoped TensorProduct
open WithConv TauCeti TauCeti.Cocharacter TauCeti.HopfAlgebra

universe u

namespace TauCeti.Cocharacter.IsParabolicSemiInvariant

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Every element of `K ⊗ H` is of the form `h / r` with `h ∈ H` and `0 ≠ r ∈ R`. -/
private theorem exists_smul_eq_one_tmul [Algebra R H] (T : K ⊗[R] H) :
    ∃ r : R, algebraMap R K r ≠ 0 ∧ ∃ h : H, algebraMap R K r • T = 1 ⊗ₜ h := by
  have := (algebraMap R K).domain_nontrivial
  obtain ⟨⟨h, r, hr⟩, hrh⟩ :=
    IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R K H 1) T
  exact ⟨r, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr, h,
    (algebraMap_smul K r T).trans hrh⟩

variable [HopfAlgebra R H] {l : H →ₐc[R] LaurentPolynomial R} {f : H}

/-- For `g ∈ G(K)`, the function `x ↦ f(x g)` is a nonzero constant times a function `F` on `G` that
is not divisible by `ϖ`. -/
private theorem exists_primitive_translate [IsDomain H] [IsNoetherianRing H]
    (hf : IsParabolicSemiInvariant l f) {ϖ : R} (hϖ0 : ϖ ≠ 0) (hϖ : ¬ IsUnit (algebraMap R H ϖ))
    (g : WithConv (H →ₐ[R] K)) :
    ∃ F : H, ¬ algebraMap R H ϖ ∣ F ∧ ∃ c : K, c ≠ 0 ∧
      ∀ {A : Type u} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
        (x : WithConv (H →ₐ[R] A)),
        (x * AlgHom.mapValue (IsScalarTower.toAlgHom R K A) g).ofConv f =
          algebraMap K A c * x.ofConv F := by
  let T := rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := K) g) (1 ⊗ₜ f)
  obtain ⟨r, hr', h, hrh⟩ := exists_smul_eq_one_tmul (R := R) T
  have key {A : Type u} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
      (x : WithConv (H →ₐ[R] A)) :
      (x * AlgHom.mapValue (IsScalarTower.toAlgHom R K A) g).ofConv f =
        algebraMap K A (algebraMap R K r)⁻¹ * x.ofConv h := by
    rw [ofConv_mul_mapValue_apply, ← inv_smul_smul₀ hr' (rightTranslationAlgHom _ _), hrh,
      map_smul, Algebra.smul_def, AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul]
  have h0 : h ≠ 0 := by
    rintro rfl
    have := key g⁻¹
    rw [show IsScalarTower.toAlgHom R K K = AlgHom.id R K from rfl, AlgHom.mapValue_id,
      MonoidHom.id_apply, inv_mul_cancel, AlgHom.convOne_apply, hf.counit_eq_one, map_one,
      map_zero, mul_zero] at this
    exact one_ne_zero this
  obtain ⟨F, hF, hF'⟩ :=
    (FiniteMultiplicity.of_not_isUnit hϖ h0).exists_eq_pow_mul_and_not_dvd
  set n := multiplicity (algebraMap R H ϖ) h
  refine ⟨F, hF', (algebraMap R K r)⁻¹ * algebraMap R K ϖ ^ n, ?_, fun x ↦ ?_⟩
  · refine mul_ne_zero (inv_ne_zero hr') (pow_ne_zero _ ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hϖ0
  · rw [key, hF, map_mul, map_mul, map_pow, map_pow, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply, mul_assoc]

variable {V L : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [Field L] [IsAlgClosed L]
  [Algebra V L] [IsFractionRing V L] [Algebra R V] [Algebra R L] [IsScalarTower R V L]
  [Algebra K L] [IsScalarTower R K L]

/-- **Iwasawa decomposition after a large extension.** Let `V` be a valuation ring with
algebraically closed fraction field `L`, and let `x ∈ G(V)` be injective on functions and take unit
values on the functions that are not divisible by `ϖ`. Every `g ∈ G(K)` is a product `h p` with
`h ∈ G(V)` and `p ∈ P(λ)(L)`. Moreover there are a function `F` on `G` over `R` and a unit `e` of
`V` with `F(y) = e f(y h)` for all `y ∈ G(V)`; so the class of `h` in `G/P(λ)` is defined over `R`
modulo the maximal ideal. -/
theorem exists_mapValue_mul_eq_mapValue [IsNoetherianRing R] [Algebra.Smooth R H]
    (hf : IsParabolicSemiInvariant l f) {ϖ : R} (hϖ0 : ϖ ≠ 0) (hϖ : ¬ IsUnit (algebraMap R H ϖ))
    {x : WithConv (H →ₐ[R] V)} (hx : Function.Injective x.ofConv)
    (hxu : ∀ F, ¬ algebraMap R H ϖ ∣ F → IsUnit (x.ofConv F)) (g : WithConv (H →ₐ[R] K)) :
    ∃ h : WithConv (H →ₐ[R] V), ∃ p ∈ parabolic L l,
      AlgHom.mapValue (IsScalarTower.toAlgHom R V L) h * p =
        AlgHom.mapValue (IsScalarTower.toAlgHom R K L) g ∧
      ∃ F : H, ∃ e : V, IsUnit e ∧
        ∀ y : WithConv (H →ₐ[R] V), y.ofConv F = e * (y * h).ofConv f := by
  have : IsDomain H := hx.isDomain x.ofConv
  have := Algebra.FiniteType.isNoetherianRing R H
  obtain ⟨F, hF, c, hc, key⟩ := hf.exists_primitive_translate hϖ0 hϖ g
  let ι : V →ₐ[R] L := IsScalarTower.toAlgHom R V L
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective V L
  have hinj : Function.Injective
      (AlgHom.baseChangePointsMulEquiv (K := K) (AlgHom.mapValue ι x)).ofConv := by
    refine (injective_iff_map_eq_zero _).mpr fun T hT ↦ ?_
    obtain ⟨r, hr, h, hrh⟩ := exists_smul_eq_one_tmul (R := R) T
    have h0 := congrArg (AlgHom.baseChangePointsMulEquiv (K := K) (AlgHom.mapValue ι x)).ofConv hrh
    rw [map_smul, hT, smul_zero, AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul,
      AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, eq_comm, map_eq_zero_iff _ hι,
      map_eq_zero_iff _ hx] at h0
    rwa [h0, TensorProduct.tmul_zero, smul_eq_zero_iff_right hr] at hrh
  obtain ⟨u, hu, p, hp, hup⟩ :=
    l.oppositeCocharacter.exists_unipotent_mul_parabolic_eq_mul_mapValue hinj g
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hp
  have h1 (y : WithConv (H →ₐ[R] V)) : (AlgHom.mapValue ι y * u).ofConv f * p.ofConv f =
      algebraMap K L c * ι ((y * x).ofConv F) := by
    rw [← hf.apply_mul_of_mem_parabolic _ hp, mul_assoc, hup, ← mul_assoc, ← map_mul, key,
      AlgHom.mapValue_apply]
    rfl
  have h2 : p.ofConv f = algebraMap K L c * ι (x.ofConv F) := by
    have := h1 1
    rwa [map_one, one_mul, one_mul, hf.apply_eq_one_of_mem_unipotent hu, one_mul] at this
  have h3 (y : WithConv (H →ₐ[R] V)) :
      (AlgHom.mapValue ι y * u).ofConv f * ι (x.ofConv F) = ι ((y * x).ofConv F) := by
    refine mul_left_cancel₀ (by simpa using hc : algebraMap K L c ≠ 0) ?_
    rw [← h1, h2]
    ring
  obtain ⟨w, hw⟩ := hxu F hF
  obtain ⟨u', rfl⟩ := hf.exists_mapValue_eq hu fun y ↦ ⟨(y * x).ofConv F * ((w⁻¹ : Vˣ) : V), by
    refine mul_right_cancel₀ (b := ι w) (by simp [ι]) ?_
    exact (map_mul ι _ _).symm.trans (by rw [Units.inv_mul_cancel_right, hw, h3])⟩
  refine ⟨x⁻¹ * u', p, hp, ?_, F, x.ofConv F, ⟨w, hw⟩, fun y ↦ hι ?_⟩
  · rw [map_mul, mul_assoc, hup, map_inv, inv_mul_cancel_left]
  · have := h3 (y * x⁻¹)
    rw [inv_mul_cancel_right, ← map_mul, mul_assoc] at this
    rw [← this, map_mul ι, mul_comm, AlgHom.mapValue_apply ι (y * _)]
    rfl

end TauCeti.Cocharacter.IsParabolicSemiInvariant
