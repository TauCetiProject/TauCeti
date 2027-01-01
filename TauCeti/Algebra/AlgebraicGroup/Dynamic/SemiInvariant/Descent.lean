/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Integrality
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
import TauCeti.RingTheory.Valuation.Dominates

/-!
# Integrality criteria for unipotent points over the base

Let `R` be a valuation ring with fraction field `K`, let `λ` be a cocharacter of a smooth affine
group `G` over `R`, and let `f` be a separating parabolic semi-invariant function for `λ`. The
criterion of `TauCeti/Algebra/AlgebraicGroup/Dynamic/SemiInvariant/Integrality.lean` for the
integrality of a point `v` of `U(-λ)` asks that `f(x v)` is integral for all integral points `x`,
over a valuation ring with algebraically closed fraction field. Over `R` itself there may be too few
integral points `x`, for instance when the residue field is finite. This file shows that the points
of `G(R)` suffice when the points in question have an Iwasawa decomposition.

* If `v ∈ U(-λ)(K)` lies in `G(R) P(λ)(K)` and `f(x v) ∈ R` for all `x ∈ G(R)`, then `v ∈ G(R)`.
  For if `v = w q`, then `f(w) f(q) = f(v) = 1`, and `f(q) = f(w⁻¹ v)` is in `R`. So for
  every valuation ring `V` above `R` and every `x ∈ G(V)` the value `f(x v) = f(x w) f(q)` is in
  `V`, and the criterion over `V` applies.
* There is a similar criterion for points `u` of `U(λ)(K)` and right translates `f(u x)`.

## Main results

In the namespace `TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant`:

* `exists_mapValue_ofId_eq_of_mem_unipotent_oppositeCocharacter`: the criterion for `U(-λ)`.
* `exists_mapValue_ofId_eq_of_mem_unipotent`: the criterion for `U(λ)`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §4.4.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter

universe u

namespace TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra R H]
  [Algebra.Smooth R H] {l : H →ₐc[R] LaurentPolynomial R} {f : H}

/-- The map `G(R) → G(K)`. -/
local notation "ι" => AlgHom.mapValue (Algebra.ofId R K)

/-- **Integrality criterion for `U(-λ)`.** Let `f` be a separating parabolic semi-invariant function
for `λ`, and let `v ∈ U(-λ)(K)` lie in `G(R) P(λ)(K)`. If `f(x v) ∈ R` for all `x ∈ G(R)`, then `v`
comes from `G(R)`. -/
theorem exists_mapValue_ofId_eq_of_mem_unipotent_oppositeCocharacter
    (hf : IsSeparatingParabolicSemiInvariant l f) {v : WithConv (H →ₐ[R] K)}
    (hv : v ∈ unipotent K l.oppositeCocharacter)
    (hI : ∃ w : WithConv (H →ₐ[R] R), ∃ q ∈ parabolic K l, ι w * q = v)
    (h : ∀ x : WithConv (H →ₐ[R] R), (ι x * v).ofConv f ∈ (algebraMap R K).range) :
    ∃ v₀ : WithConv (H →ₐ[R] R), ι v₀ = v := by
  obtain ⟨w, q, hq, hwq⟩ := hI
  obtain ⟨e, he⟩ : q.ofConv f ∈ (algebraMap R K).range := by
    have := h w⁻¹
    rwa [← hwq, map_inv, inv_mul_cancel_left] at this
  -- Choose a valuation ring `V` of an algebraic closure of `K` that dominates `R`.
  obtain ⟨V, hV⟩ := ValuationSubring.exists_dominates (AlgebraicClosure K) R
  let : Algebra R V :=
    ((algebraMap R (AlgebraicClosure K)).codRestrict V hV.isCenteredAt.algebraMap_mem).toAlgebra
  -- The map `R → V` is by definition the corestriction of `R → AlgebraicClosure K`.
  have : IsScalarTower R V (AlgebraicClosure K) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalHom (algebraMap R V) := ValuationSubring.dominates_iff_isLocalHom.mp hV
  let ιV : V →ₐ[R] AlgebraicClosure K := IsScalarTower.toAlgHom R V _
  let ιK : K →ₐ[R] AlgebraicClosure K := IsScalarTower.toAlgHom R K _
  obtain ⟨y, hy⟩ := hf.exists_mapValue_eq (V := V) (unipotent_le_comap ιK hv) fun x ↦ by
    have hx : AlgHom.mapValue ιV x * AlgHom.mapValue ιK v =
        AlgHom.mapValue ιV (x * AlgHom.mapValue (Algebra.ofId R V) w) * AlgHom.mapValue ιK q := by
      rw [← hwq, map_mul, map_mul, mul_assoc]
      simp only [AlgHom.mapValue_mapValue_ofId]
    rw [hx, hf.apply_mul_of_mem_parabolic _ (parabolic_le_comap ιK hq)]
    refine ⟨(x * AlgHom.mapValue (Algebra.ofId R V) w).ofConv f * algebraMap R V e, ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K, he]
    simp [ιV, ιK]
  exact IntegralModel.exists_mapValue_ofId_eq_of_mapValue_eq hy

/-- **Integrality criterion for `U(λ)`.** Let `f` be a separating parabolic semi-invariant function
for `λ`, let `u ∈ U(λ)(K)`, and suppose that `u⁻¹ ∈ G(R) P(-λ)(K)` and
`U(-λ)(K) ⊆ G(R) P(λ)(K)`. If `f(u x) ∈ R` for all `x ∈ G(R)` with `u x ∈ P(-λ)(K)`, then `u` comes
from `G(R)`. -/
theorem exists_mapValue_ofId_eq_of_mem_unipotent (hf : IsSeparatingParabolicSemiInvariant l f)
    (hI : ∀ v ∈ unipotent K l.oppositeCocharacter,
      ∃ w : WithConv (H →ₐ[R] R), ∃ q ∈ parabolic K l, ι w * q = v)
    {u : WithConv (H →ₐ[R] K)} (hu : u ∈ unipotent K l)
    (hI' : ∃ w : WithConv (H →ₐ[R] R), ∃ q ∈ parabolic K l.oppositeCocharacter, ι w * q = u⁻¹)
    (h : ∀ x : WithConv (H →ₐ[R] R), u * ι x ∈ parabolic K l.oppositeCocharacter →
      (u * ι x).ofConv f ∈ (algebraMap R K).range) :
    ∃ u₀ : WithConv (H →ₐ[R] R), ι u₀ = u := by
  obtain ⟨w, q, hq, hwq⟩ := hI'
  have huw : u * ι w = q⁻¹ := by rw [← inv_inj, mul_inv_rev, ← hwq]; group
  have hw : q * u = ι w⁻¹ := by rw [map_inv, ← inv_eq_iff_eq_inv, mul_inv_rev, ← hwq]; group
  have hqf := h w (huw ▸ inv_mem hq)
  rw [huw] at hqf
  -- Write `q = v z` with `v ∈ U(-λ)(K)` and `z ∈ Z(λ)(K)`, so that `v z u = w⁻¹`.
  obtain ⟨v, hv, z, hz, rfl⟩ := exists_mem_unipotent_mem_levi hq
  rw [levi_oppositeCocharacter] at hz
  have hzu : z * u ∈ parabolic K l := mul_mem (levi_le_parabolic hz) (unipotent_le_parabolic hu)
  have hfz : (v * z)⁻¹.ofConv f = z⁻¹.ofConv f := by
    rw [mul_inv_rev, hf.apply_mul_of_mem_parabolic_oppositeCocharacter
      (levi_le_parabolic (by simpa using hz)) (unipotent_le_parabolic (inv_mem hv)),
      hf.apply_eq_one_of_mem_unipotent_oppositeCocharacter (inv_mem hv), mul_one]
  -- The criterion for `U(-λ)` shows that `v` is integral.
  obtain ⟨v, rfl⟩ := hf.exists_mapValue_ofId_eq_of_mem_unipotent_oppositeCocharacter hv (hI _ hv)
    fun x ↦ by
      have hx : ι x * v = ι (x * w⁻¹) * (u⁻¹ * z⁻¹) := by rw [map_mul, ← hw]; group
      rw [hx, hf.apply_mul_of_mem_parabolic _ (by simpa using inv_mem hzu),
        hf.apply_mul_of_mem_parabolic _ (levi_le_parabolic (inv_mem hz)),
        hf.apply_eq_one_of_mem_unipotent (inv_mem hu), one_mul, ← hfz]
      exact mul_mem ⟨(x * w⁻¹).ofConv f, by simp⟩ hqf
  -- So `z u` is an integral point of `P(λ)`, and its component in `U(λ)` is integral.
  have hx : ι (v⁻¹ * w⁻¹) = z * u := by rw [map_mul, map_inv ι v, ← hw]; group
  have hxP : v⁻¹ * w⁻¹ ∈ parabolic R l :=
    (TauCeti.Cocharacter.mapValue_mem_parabolic_iff (φ := Algebra.ofId R K)
      (IsFractionRing.injective R K)).mp (hx ▸ hzu)
  obtain ⟨z₀, hz₀, u₀, hu₀, h₀⟩ : ∃ z₀ ∈ levi R l, ∃ u₀ ∈ unipotent R l, z₀ * u₀ = v⁻¹ * w⁻¹ :=
    ⟨_, limit_mem_levi ⟨_, hxP⟩, _, limit_inv_mul_mem_unipotent hxP, mul_inv_cancel_left _ _⟩
  have hu₀' : ι u₀ ∈ unipotent K l := unipotent_le_comap _ hu₀
  have hz₀' : ι z₀ ∈ levi K l := levi_le_comap _ hz₀
  rw [← h₀, map_mul] at hx
  have huz : ι u₀ * u⁻¹ = (ι z₀)⁻¹ * z := by
    rw [← inv_mul_cancel_left (ι z₀) (ι u₀), hx]
    group
  exact ⟨u₀, mul_inv_eq_one.mp <| eq_one_of_mem_unipotent_of_mem_levi
    (mul_mem hu₀' (inv_mem hu)) (huz ▸ mul_mem (inv_mem hz₀') hz)⟩

end TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant
