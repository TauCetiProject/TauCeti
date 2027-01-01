/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Translation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.FieldPoints
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Integrality
import TauCeti.RingTheory.Henselian.IntegrallyClosed

/-!
# The Iwasawa decomposition after a large extension of the base

Let `R` be a noetherian domain with fraction field `K`, let `λ` be a cocharacter of a smooth affine
group `G` over `R` with a separating parabolic semi-invariant function `f`, and let `g ∈ G(K)`.
Suppose that the coordinate ring of `G` is a domain; this is so if `G` has a generic point as below.
Let `ϖ ∈ R` be an element that is not invertible on `G`, for example a uniformizer when the special
fibre is nonempty. Then the function `x ↦ f(x g)` is `c F` for a constant `c ∈ Kˣ` and a function
`F` on `G` that is not divisible by `ϖ`.

Let `V` be a valuation ring over `R` with algebraically closed fraction field `L`, and let
`x ∈ G(V)` be a generic point of `G` such that `F(x)` is a unit for all such `F`; in other words,
`x` reduces to the generic point of the special fibre. Then `g = h p` with `h ∈ G(V)` and
`p ∈ P(λ)(L)`
(`TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant.exists_mapValue_mul_eq_mapValue`).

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

namespace TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K]
  [HopfAlgebra R H] {l : H →ₐc[R] LaurentPolynomial R} {f : H}

/-- Suppose that the coordinate ring of `G` is a noetherian domain, and let `ϖ` be an element of `R`
whose image in it is not a unit. For `g ∈ G(K)`, the function `x ↦ f(x g)` is a nonzero constant
times a function `F` on `G` that is not divisible by `ϖ`. -/
private theorem exists_primitive_translate [IsDomain H] [IsNoetherianRing H]
    (hf : IsSeparatingParabolicSemiInvariant l f) {ϖ : R}
    (hϖ : ¬ IsUnit (algebraMap R H ϖ)) (g : WithConv (H →ₐ[R] K)) :
    ∃ F : H, ¬ algebraMap R H ϖ ∣ F ∧ ∃ c : K, c ≠ 0 ∧
      ∀ {A : Type u} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
        (x : WithConv (H →ₐ[R] A)),
        (x * AlgHom.mapValue (IsScalarTower.toAlgHom R K A) g).ofConv f =
          algebraMap K A c * x.ofConv F := by
  let T := rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := K) g) (1 ⊗ₜ f)
  obtain ⟨⟨h, r⟩, hrh⟩ :=
    IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R K H 1) T
  have hr' : algebraMap R K r ≠ 0 := (IsLocalization.map_units K r).ne_zero
  rw [Submonoid.smul_def, TensorProduct.mk_apply, ← algebraMap_smul K] at hrh
  have key {A : Type u} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
      (x : WithConv (H →ₐ[R] A)) :
      (x * AlgHom.mapValue (IsScalarTower.toAlgHom R K A) g).ofConv f =
        algebraMap K A (algebraMap R K r)⁻¹ * x.ofConv h := by
    rw [ofConv_mul_mapValue_apply, ← inv_smul_smul₀ hr' (rightTranslationAlgHom _ _), hrh,
      map_smul, Algebra.smul_def, AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul]
  have h0 : h ≠ 0 := by
    rintro rfl
    have := key g⁻¹
    rw [IsScalarTower.toAlgHom_self, AlgHom.mapValue_id, MonoidHom.id_apply, inv_mul_cancel,
      hf.apply_one] at this
    simp at this
  obtain ⟨F, hF, hF'⟩ :=
    (FiniteMultiplicity.of_not_isUnit hϖ h0).exists_eq_pow_mul_and_not_dvd
  set n := multiplicity (algebraMap R H ϖ) h
  refine ⟨F, hF', (algebraMap R K r)⁻¹ * algebraMap R K ϖ ^ n, ?_, fun x ↦ ?_⟩
  · refine mul_ne_zero (inv_ne_zero hr') fun h1 ↦ h0 ?_
    rw [← map_pow, map_eq_zero_iff _ (IsFractionRing.injective R K)] at h1
    rw [hF, ← map_pow, h1, map_zero, zero_mul]
  · rw [key, hF, map_mul, map_mul, map_pow, map_pow, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply, mul_assoc]

variable {V L : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [Field L] [IsAlgClosed L]
  [Algebra V L] [IsFractionRing V L] [Algebra R V] [Algebra R L] [IsScalarTower R V L]
  [Algebra K L] [IsScalarTower R K L]

/-- **Iwasawa decomposition after a large extension.** Let `V` be a valuation ring with
algebraically closed fraction field `L`, and let `ϖ` be an element of `R` whose image in the
coordinate ring of `G` is not a unit. Let `x ∈ G(V)` be injective on functions and take unit values
on the functions that are not divisible by `ϖ`. Every `g ∈ G(K)` is a product `h p` with
`h ∈ G(V)` and `p ∈ P(λ)(L)`. Moreover there are a function `F` on `G` over `R` and a unit `e` of
`V` with `F(y) = e f(y h)` for all `y ∈ G(V)`. The proof of
`TauCeti.Cocharacter.exists_mapValue_ofId_mul_eq` uses this property to find a rational point in the
reduction of the coset `h P(λ)`. -/
theorem exists_mapValue_mul_eq_mapValue [IsNoetherianRing R] [Algebra.Smooth R H]
    (hf : IsSeparatingParabolicSemiInvariant l f) {ϖ : R}
    (hϖ : ¬ IsUnit (algebraMap R H ϖ))
    {x : WithConv (H →ₐ[R] V)} (hx : Function.Injective x.ofConv)
    (hxu : ∀ F, ¬ algebraMap R H ϖ ∣ F → IsUnit (x.ofConv F)) (g : WithConv (H →ₐ[R] K)) :
    ∃ h : WithConv (H →ₐ[R] V), ∃ p ∈ parabolic L l,
      AlgHom.mapValue (IsScalarTower.toAlgHom R V L) h * p =
        AlgHom.mapValue (IsScalarTower.toAlgHom R K L) g ∧
      ∃ F : H, ∃ e : V, IsUnit e ∧
        ∀ y : WithConv (H →ₐ[R] V), y.ofConv F = e * (y * h).ofConv f := by
  have : IsDomain H := hx.isDomain x.ofConv
  have := Algebra.FiniteType.isNoetherianRing R H
  obtain ⟨F, hF, c, hc, key⟩ := hf.exists_primitive_translate hϖ g
  let ι : V →ₐ[R] L := IsScalarTower.toAlgHom R V L
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective V L
  have hinj : Function.Injective
      (AlgHom.baseChangePointsMulEquiv (K := K) (AlgHom.mapValue ι x)).ofConv := by
    refine IsLocalizedModule.injective_of_map_zero (nonZeroDivisors R) (TensorProduct.mk R K H 1)
      (g := (AlgHom.baseChangePointsMulEquiv (K := K)
        (AlgHom.mapValue ι x)).ofConv.toLinearMap.restrictScalars R) fun h h0 ↦ ?_
    have : h = 0 := by simpa [map_eq_zero_iff _ hι, map_eq_zero_iff _ hx] using h0
    rw [this, map_zero]
  obtain ⟨u, hu, p, hp, hup⟩ :=
    l.oppositeCocharacter.exists_unipotent_mul_parabolic_eq_mul_mapValue hinj g
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hp
  have h1 (y : WithConv (H →ₐ[R] V)) : (AlgHom.mapValue ι y * u).ofConv f * p.ofConv f =
      algebraMap K L c * ι ((y * x).ofConv F) := by
    rw [← hf.apply_mul_of_mem_parabolic _ hp, mul_assoc, hup, ← mul_assoc, ← map_mul, key,
      AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  have h2 : p.ofConv f = algebraMap K L c * ι (x.ofConv F) := by
    have := h1 1
    rwa [map_one, one_mul, one_mul, hf.apply_eq_one_of_mem_unipotent hu, one_mul] at this
  have h3 (y : WithConv (H →ₐ[R] V)) :
      (AlgHom.mapValue ι y * u).ofConv f * ι (x.ofConv F) = ι ((y * x).ofConv F) := by
    refine mul_left_cancel₀ (by simpa using hc : algebraMap K L c ≠ 0) ?_
    rw [← h1, h2]
    ring
  obtain ⟨w, hw⟩ := hxu F hF
  have : IsAbsolutelyIntegrallyClosed V := .of_isIntegrallyClosed_of_isAlgClosed (K := L)
  obtain ⟨u', rfl⟩ := hf.toIsParabolicSemiInvariant.exists_mapValue_eq (hf.isSeparatingOver _) hu
    fun y ↦ ⟨(y * x).ofConv F * ((w⁻¹ : Vˣ) : V), by
      refine mul_right_cancel₀ (b := ι w) (by simp [ι]) ?_
      exact (map_mul ι _ _).symm.trans (by rw [Units.inv_mul_cancel_right, hw, h3])⟩
  refine ⟨x⁻¹ * u', p, hp, ?_, F, x.ofConv F, ⟨w, hw⟩, fun y ↦ hι ?_⟩
  · rw [map_mul, mul_assoc, hup, map_inv, inv_mul_cancel_left]
  · have := h3 (y * x⁻¹)
    rw [inv_mul_cancel_right, ← map_mul, mul_assoc] at this
    rw [← this, map_mul ι, mul_comm, AlgHom.mapValue_apply ι (y * _), ofConv_toConv,
      AlgHom.comp_apply]

end TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant
