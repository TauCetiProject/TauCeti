/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.FieldTheory.Galois.Abelian.Restriction

/-!
# Uniqueness of the local Artin map

Let `K` be a nonarchimedean local field, in either characteristic. The absolute local Artin map
`artinMap K : Kˣ →* G_K^ab` has two properties:

* (Frobenius) every lift to `G_K` of the Artin symbol of a uniformizer is an arithmetic Frobenius
  lift (`isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer`);
* (norms) for every finite abelian extension `L/K` inside `AlgebraicClosure K`, an element of `Kˣ`
  whose Artin symbol is trivial on `L` is a norm from `L`
  (`mem_normGroup_of_mk_eq_artinMap_of_fixes`).

This file proves that these two properties characterize it: a homomorphism `r : Kˣ →* G_K^ab`
with both properties is `artinMap K` (`eq_artinMap_of_isArithFrobeniusLift_of_normGroup`). Only
the stated direction of the norm condition is used, and no existence theorem, so the result holds
in either characteristic.

Along the way, the abelian norm criterion is recorded in the form used for subfields of the
algebraic closure: for a finite abelian `M/K` inside `AlgebraicClosure K`, an element is a norm
from `M` exactly when a lift of its Artin symbol fixes `M`
(`mem_normGroup_iff_mem_fixingSubgroup_of_mk_eq_artinMap`).

## Main results

* `TauCeti.ClassFieldTheory.mem_normGroup_iff_mem_fixingSubgroup_of_mk_eq_artinMap`: for a finite
  abelian extension `M` of `K` inside the algebraic closure, `x` is a norm from `M` exactly when a
  lift of `artinMap K x` fixes `M` pointwise.
* `TauCeti.ClassFieldTheory.eq_artinMap_of_isArithFrobeniusLift_of_normGroup`: **uniqueness of the
  local Artin map**: a homomorphism `Kˣ →* G_K^ab` sending uniformizers to classes of arithmetic
  Frobenius lifts, and trivial on a finite abelian `L/K` only at norms from `L`, is `artinMap K`.

## Implementation notes

The uniformizers generate `Kˣ`, and an element of `G_K^ab` is determined by its restrictions to
finite abelian extensions
(`TopologicalAbelianization.eq_iff_forall_abelianizationRestrictNormal_eq`), so it suffices that
lifts `σ` of `r(π)` and `τ` of `artinMap K π` agree on every finite abelian `L/K`, for a
uniformizer `π`. Let `d = [L : K]`, let `K_d` be the unramified extension of degree `d`, and let
`M` be the subfield of `E = L K_d` fixed by `σ`. The norm condition for `M` makes `π` a norm from
`M`, so `τ` fixes `M` and acts on `E` as a power `σ ^ k`. Both are Frobenius lifts, so they agree
on `K_d`, where `σ` has order `d`; hence `d ∣ k - 1`, and since `σ ^ d` is trivial on `E`, `τ`
agrees with `σ` on `E`, in particular on `L`.

## References

* J. S. Milne, *Class Field Theory*, Chapter I, Theorem 1.1, for the uniqueness statement.
-/

public section

noncomputable section

open IntermediateField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The abelian norm criterion inside the algebraic closure.** Let `M` be a finite abelian
extension of `K` inside `AlgebraicClosure K`, and let `σ` represent the absolute Artin symbol of
`x ∈ Kˣ`. Then `x` is a norm from `M` exactly when `σ` fixes `M` pointwise. -/
theorem mem_normGroup_iff_mem_fixingSubgroup_of_mk_eq_artinMap {x : Kˣ}
    (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x)
    (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M]
    [IsAbelianGalois K M] :
    x ∈ normGroup K M ↔ σ ∈ M.fixingSubgroup := by
  -- `M` is separable over `K`, so it embeds in the separable closure.
  let ι : M →ₐ[K] SeparableClosure K :=
    M.val.codRestrict (separableClosure K (AlgebraicClosure K)).toSubalgebra
      fun z ↦ mem_separableClosure_iff.2 ((Algebra.IsSeparable.isSeparable K z).map M.val
        M.val.injective)
  have hιcoe (y : M) : ((ι y : SeparableClosure K) : AlgebraicClosure K) = y :=
    AlgHom.coe_codRestrict _ _ _ y
  -- Restricting through `ι` is ordinary restriction to `M`.
  let σ₀ : Gal(AlgebraicClosure K/K) := σ
  have hres : ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ) =
      AlgEquiv.restrictNormalHom M σ₀ := by
    refine AlgEquiv.ext fun y ↦ ι.injective <|
      (ι.restrictNormalHom_commutes _ y).trans (Subtype.ext ?_)
    rw [coe_absoluteGaloisGroupRestrictEquiv_apply K σ (ι y), hιcoe, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, hιcoe, AlgEquiv.restrictNormalHom_apply]
  rw [mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap K M ι σ hσ, hres,
    ← MonoidHom.mem_ker, restrictNormalHom_ker]
  exact Iff.rfl

/-- **The key step of uniqueness.** Let `σ` and `τ` be arithmetic Frobenius lifts such that `τ`
fixes every finite abelian extension of `K` inside `AlgebraicClosure K` that `σ` fixes. Then `σ`
and `τ` agree on every finite abelian extension `L` of `K` inside `AlgebraicClosure K`. -/
private theorem inv_mul_mem_fixingSubgroup_of_isArithFrobeniusLift
    {σ τ : Gal(AlgebraicClosure K/K)} (hσF : IsArithFrobeniusLift K σ)
    (hτF : IsArithFrobeniusLift K τ)
    (hfix : ∀ (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M]
      [IsAbelianGalois K M], σ ∈ M.fixingSubgroup → τ ∈ M.fixingSubgroup)
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [IsAbelianGalois K L] :
    σ⁻¹ * τ ∈ L.fixingSubgroup := by
  set d := Module.finrank K L
  set F := unramifiedExtension K (AlgebraicClosure K) d
  -- `Gal(K_d/K)` is cyclic of order `d`, generated by the restriction of `σ`.
  have hgen : Subgroup.zpowers (AlgEquiv.restrictNormalHom F σ) = ⊤ :=
    hσF.zpowers_restrictNormalHom_unramifiedExtension
  have horder : orderOf (AlgEquiv.restrictNormalHom F σ) = d := by
    rw [orderOf_eq_card_of_zpowers_eq_top hgen, IsGalois.card_aut_eq_finrank,
      finrank_unramifiedExtension Module.finrank_pos.ne']
  have : IsAbelianGalois K F :=
    haveI : IsCyclic Gal(F/K) := ⟨_, (Subgroup.eq_top_iff' _).1 hgen⟩
    .of_isCyclic K F
  set E := L ⊔ F
  -- `σ ^ d` is trivial on `L` and on `K_d`, hence on `E`.
  have hσd : σ ^ d ∈ E.fixingSubgroup := by
    rw [fixingSubgroup_sup, Subgroup.mem_inf]
    refine ⟨?_, ?_⟩ <;> rw [← restrictNormalHom_ker, MonoidHom.mem_ker, map_pow]
    · have hcard : Nat.card Gal(L/K) = d := IsGalois.card_aut_eq_finrank K L
      exact hcard ▸ pow_card_eq_one'
    · have h := pow_orderOf_eq_one (AlgEquiv.restrictNormalHom F σ)
      rwa [horder] at h
  -- A power `σ ^ n` is trivial on `K_d` only if `d ∣ n`.
  have hdvd (n : ℤ) (hn : σ ^ n ∈ F.fixingSubgroup) : (d : ℤ) ∣ n := by
    rw [← restrictNormalHom_ker, MonoidHom.mem_ker, map_zpow] at hn
    exact horder ▸ orderOf_dvd_iff_zpow_eq_one.2 hn
  -- Two Frobenius lifts agree on `K_d`.
  have hστF : σ⁻¹ * τ ∈ F.fixingSubgroup := by
    refine fixingSubgroup_antitone (unramifiedExtension_le_maximalUnramifiedExtension K _ d) ?_
    rw [← inertiaSubgroup_def]
    exact hσF.isArithFrobeniusLift_iff_inv_mul_mem.1 hτF
  -- `τ` fixes the subfield `M` of `E` fixed by `σ`, so on `E` it is a power `σ ^ k`.
  set H := Subgroup.zpowers (AlgEquiv.restrictNormalHom E σ)
  set M := lift (fixedField H)
  have : FiniteDimensional K M := (liftAlgEquiv _).toLinearEquiv.finiteDimensional
  have : IsAbelianGalois K M := .of_algHom (liftAlgEquiv _).symm.toAlgHom
  have hM : M.fixingSubgroup = H.comap (AlgEquiv.restrictNormalHom E) := by
    rw [fixingSubgroup_lift, IntermediateField.fixingSubgroup_fixedField]
  obtain ⟨k, hk⟩ : AlgEquiv.restrictNormalHom E τ ∈ H :=
    Subgroup.mem_comap.1 (hM ▸ hfix M (hM ▸ Subgroup.mem_comap.2 (Subgroup.mem_zpowers _)))
  -- So `σ ^ (k - 1)` agrees with `σ⁻¹ τ` on `E`; both fix `K_d`, so `d ∣ k - 1`, and therefore
  -- `σ ^ (k - 1)`, hence `σ⁻¹ τ`, is trivial on `E ⊇ L`.
  have h1 : σ ^ (k - 1) * (σ⁻¹ * τ)⁻¹ ∈ E.fixingSubgroup := by
    rw [← restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, ← hk,
      map_zpow, zpow_sub_one]
    group
  have h2 : σ ^ (k - 1) ∈ F.fixingSubgroup := by
    simpa using mul_mem (fixingSubgroup_antitone le_sup_right h1) hστF
  obtain ⟨m, hm⟩ := hdvd _ h2
  have h3 : σ ^ (k - 1) ∈ E.fixingSubgroup := by
    rw [hm, zpow_mul, zpow_natCast]
    exact zpow_mem hσd m
  exact fixingSubgroup_antitone le_sup_left (by simpa using mul_mem (inv_mem h1) h3)

open scoped IsMulCommutative in
/-- **Uniqueness of the local Artin map.** Let `r : Kˣ →* G_K^ab` be a homomorphism such that

* for every uniformizer `π`, every lift `σ ∈ G_K` of `r(π)` is an arithmetic Frobenius lift, and
* for every finite abelian extension `L/K` inside `AlgebraicClosure K`, every `x ∈ Kˣ` and every
  lift `σ` of `r(x)`, if `σ` restricts trivially to `L` then `x` is a norm from `L`.

Then `r` is the absolute local Artin map `artinMap K`. Both conditions hold for `artinMap K`
(`isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer` and
`mem_normGroup_of_mk_eq_artinMap_of_fixes`), so they characterize it. The result holds in either
characteristic. -/
theorem eq_artinMap_of_isArithFrobeniusLift_of_normGroup
    (r : Kˣ →* Field.absoluteGaloisGroupAbelianization K)
    (hfrob : ∀ π : Kˣ, IsUniformizer K π → ∀ σ : Field.absoluteGaloisGroup K,
      (QuotientGroup.mk σ : Field.absoluteGaloisGroupAbelianization K) = r π →
        IsArithFrobeniusLift K σ)
    (hnorm : ∀ (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
      [IsGalois K L], (∀ g h : L ≃ₐ[K] L, g * h = h * g) →
      ∀ (x : Kˣ) (σ : Field.absoluteGaloisGroup K),
        (QuotientGroup.mk σ : Field.absoluteGaloisGroupAbelianization K) = r x →
          (AlgEquiv.restrictNormalHom L σ = 1 → x ∈ normGroup K L)) :
    r = artinMap K := by
  -- `r` and `artinMap K` agree at uniformizers, on every finite abelian extension.
  have hunif (π : Kˣ) (hπ : IsUniformizer K π) : r π = artinMap K π := by
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (r π)
    obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap K π)
    -- View the lifts in `Gal(K^{alg}/K)`, where restriction to subextensions is stated.
    let σ₀ : Gal(AlgebraicClosure K/K) := σ
    let τ₀ : Gal(AlgebraicClosure K/K) := τ
    -- By the norm conditions for `r` and for `artinMap K`, `τ` fixes every finite abelian
    -- extension that `σ` fixes.
    have hfix (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M]
        [IsAbelianGalois K M] (hσM : σ₀ ∈ M.fixingSubgroup) : τ₀ ∈ M.fixingSubgroup := by
      refine (mem_normGroup_iff_mem_fixingSubgroup_of_mk_eq_artinMap τ hτ M).1 <|
        hnorm M (fun g h ↦ mul_comm g h) π σ hσ ?_
      rw [← restrictNormalHom_ker] at hσM
      exact hσM
    rw [← hσ, ← hτ]
    refine (TopologicalAbelianization.eq_iff_forall_abelianizationRestrictNormal_eq
      (Ω := AlgebraicClosure K) _ _).2 fun L _ _ ↦ ?_
    have h := inv_mul_mem_fixingSubgroup_of_isArithFrobeniusLift (σ := σ₀) (τ := τ₀)
      (hfrob π hπ σ hσ)
      (isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer K hπ τ hτ) hfix L
    rw [← restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
    exact (abelianizationRestrictNormal_mk L σ₀).trans
      (h.trans (abelianizationRestrictNormal_mk L τ₀).symm)
  -- The uniformizers generate `Kˣ`: `x = (x π ^ (1 - n)) · π ^ (n - 1)` with `n = v(x)`.
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  ext x
  set n := (normalizedValuation K x).toAdd
  have hxπ : IsUniformizer K (x * π ^ (1 - n)) := by
    rw [isUniformizer_def, map_mul, map_zpow, (isUniformizer_def π).1 hπ, ← ofAdd_zsmul,
      ← ofAdd_toAdd (normalizedValuation K x), ← ofAdd_add, smul_eq_mul, mul_one]
    congr 1
    omega
  have hx : x = x * π ^ (1 - n) * π ^ (n - 1) := by
    rw [mul_assoc, ← zpow_add, show 1 - n + (n - 1) = 0 by omega, zpow_zero, mul_one]
  calc r x = r (x * π ^ (1 - n) * π ^ (n - 1)) := by rw [← hx]
    _ = artinMap K (x * π ^ (1 - n) * π ^ (n - 1)) := by
      rw [map_mul r, map_mul (artinMap K), map_zpow r, map_zpow (artinMap K), hunif _ hxπ,
        hunif _ hπ]
    _ = artinMap K x := by rw [← hx]

end TauCeti.ClassFieldTheory
