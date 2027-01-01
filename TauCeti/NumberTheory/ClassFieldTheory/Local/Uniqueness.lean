/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Local.LubinTate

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

Neither property can be dropped. The geometric local Artin map satisfies the norm condition but
differs from `artinMap K`. For a unit `ε ≠ 1`, the map `x ↦ artinMap K (x · ε ^ v_K(x))`
satisfies the Frobenius condition but differs from `artinMap K`. The trivial homomorphism
satisfies neither. The Frobenius condition says exactly that `r` and `artinMap K` have the same
unramified coordinate.

## Main results

* `TauCeti.ClassFieldTheory.eq_artinMap_of_isArithFrobeniusLift_of_normGroup`: **uniqueness of the
  local Artin map**: a homomorphism `Kˣ →* G_K^ab` sending uniformizers to classes of arithmetic
  Frobenius lifts, and trivial on a finite abelian `L/K` only at norms from `L`, is `artinMap K`.
* `TauCeti.ClassFieldTheory.forall_isArithFrobeniusLift_iff_unramifiedCoordinate_eq`: the Frobenius
  condition holds exactly when the unramified coordinate of `r x` is the image of `v_K(x)` in `ℤ̂`.
* `TauCeti.ClassFieldTheory.exists_ne_artinMap_forall_mem_normGroup` and
  `TauCeti.ClassFieldTheory.exists_ne_artinMap_forall_isArithFrobeniusLift`: each condition alone
  is satisfied by a homomorphism other than `artinMap K`.
* `TauCeti.ClassFieldTheory.not_forall_isArithFrobeniusLift_of_mk_eq_one` and
  `TauCeti.ClassFieldTheory.not_forall_mem_normGroup_of_mk_eq_one`: the trivial homomorphism fails
  both conditions, the norm condition at the unramified quadratic extension.

## Implementation notes

The uniformizers generate `Kˣ` (`TauCeti.monoidHom_ext_of_isUniformizer`), and an element of
`G_K^ab` is determined by its restrictions to finite abelian extensions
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
  -- On `K_d`, `σ` has order `d`.
  have hF := hσF.zpow_mem_fixingSubgroup_unramifiedExtension_iff (Module.finrank_pos.ne' : d ≠ 0)
  set E := L ⊔ F
  -- `σ ^ d` is trivial on `L` and on `K_d`, hence on `E`.
  have hσd : σ ^ d ∈ E.fixingSubgroup := by
    rw [fixingSubgroup_sup, Subgroup.mem_inf]
    refine ⟨?_, by rw [← zpow_natCast]; exact (hF d).2 dvd_rfl⟩
    rw [← restrictNormalHom_ker, MonoidHom.mem_ker, map_pow]
    have hcard : Nat.card Gal(L/K) = d := IsGalois.card_aut_eq_finrank K L
    exact hcard ▸ pow_card_eq_one'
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
  have hσM : σ ∈ M.fixingSubgroup := by
    rw [hM]
    exact Subgroup.mem_comap.2 (Subgroup.mem_zpowers _)
  have hτM := hfix M hσM
  rw [hM] at hτM
  obtain ⟨k, hk⟩ : AlgEquiv.restrictNormalHom E τ ∈ H := Subgroup.mem_comap.1 hτM
  -- So `σ ^ (k - 1)` agrees with `σ⁻¹ τ` on `E`; both fix `K_d`, so `d ∣ k - 1`, and therefore
  -- `σ ^ (k - 1)`, hence `σ⁻¹ τ`, is trivial on `E ⊇ L`.
  have h1 : σ ^ (k - 1) * (σ⁻¹ * τ)⁻¹ ∈ E.fixingSubgroup := by
    rw [← restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, ← hk,
      map_zpow, zpow_sub_one]
    group
  have h2 : σ ^ (k - 1) ∈ F.fixingSubgroup := by
    simpa using mul_mem (fixingSubgroup_antitone le_sup_right h1) hστF
  obtain ⟨m, hm⟩ := (hF _).1 h2
  have h3 : σ ^ (k - 1) ∈ E.fixingSubgroup := by
    rw [hm, zpow_mul, zpow_natCast]
    exact zpow_mem hσd m
  exact fixingSubgroup_antitone le_sup_left (by simpa using mul_mem (inv_mem h1) h3)

variable (K) in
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
      refine (mem_normGroup_iff_mem_fixingSubgroup_of_mk_eq_artinMap K τ hτ M).1 <|
        hnorm M (fun g h ↦ mul_comm g h) π σ hσ ?_
      rwa [← restrictNormalHom_ker, MonoidHom.mem_ker] at hσM
    rw [← hσ, ← hτ]
    refine (TopologicalAbelianization.eq_iff_forall_abelianizationRestrictNormal_eq
      (Ω := AlgebraicClosure K) _ _).2 fun L _ _ ↦ ?_
    have h := inv_mul_mem_fixingSubgroup_of_isArithFrobeniusLift (σ := σ₀) (τ := τ₀)
      (hfrob π hπ σ hσ)
      (isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer K hπ τ hτ) hfix L
    rw [← restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
    exact (abelianizationRestrictNormal_mk L σ₀).trans
      (h.trans (abelianizationRestrictNormal_mk L τ₀).symm)
  -- The uniformizers generate `Kˣ`.
  exact monoidHom_ext_of_isUniformizer hunif

/-! ### Necessity of the two conditions -/

variable (K) in
/-- **The Frobenius condition through the unramified coordinate.** A homomorphism
`r : Kˣ →* G_K^ab` sends every uniformizer to the class of an arithmetic Frobenius lift, in the
sense that every lift of `r π` to `G_K` is one, exactly when the unramified coordinate of `r x` is
the image of `v_K(x)` in `ℤ̂` for every `x ∈ Kˣ`, as it is for `artinMap K`
(`unramifiedCoordinate_artinMap`). -/
theorem forall_isArithFrobeniusLift_iff_unramifiedCoordinate_eq
    (r : Kˣ →* Field.absoluteGaloisGroupAbelianization K) :
    (∀ π : Kˣ, IsUniformizer K π → ∀ σ : Field.absoluteGaloisGroup K,
      (QuotientGroup.mk σ : Field.absoluteGaloisGroupAbelianization K) = r π →
        IsArithFrobeniusLift K σ) ↔
      ∀ x : Kˣ, unramifiedCoordinate K (r x) = zHat.ofInt (normalizedValuation K x) := by
  refine ⟨fun h ↦ DFunLike.congr_fun (monoidHom_ext_of_isUniformizer
    (f := (unramifiedCoordinate K : _ →* zHat).comp r)
    (g := zHat.ofInt.comp (normalizedValuation K)) fun π hπ ↦ ?_), fun h π hπ σ hσ ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (r π)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass, ← hσ,
      (unramifiedCoordinate_mk_eq_gen_iff σ).2 (h π hπ σ hσ), (isUniformizer_def π).1 hπ,
      zHat.ofInt_ofAdd_one]
  · rw [← unramifiedCoordinate_mk_eq_gen_iff, hσ, h, (isUniformizer_def π).1 hπ,
      zHat.ofInt_ofAdd_one]

variable (K) in
/-- **The Frobenius condition cannot be dropped from the uniqueness of the local Artin map.** Some
homomorphism `Kˣ →* G_K^ab` other than `artinMap K` satisfies the norm condition of
`eq_artinMap_of_isArithFrobeniusLift_of_normGroup`, even for every finite Galois extension rather
than only the abelian ones: the geometric local Artin map `geometricArtinMap K`
(`geometricArtinMap_ne_artinMap`). -/
theorem exists_ne_artinMap_forall_mem_normGroup :
    ∃ r : Kˣ →* Field.absoluteGaloisGroupAbelianization K, r ≠ artinMap K ∧
      ∀ (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [IsGalois K L]
        (x : Kˣ) (σ : Field.absoluteGaloisGroup K),
          (QuotientGroup.mk σ : Field.absoluteGaloisGroupAbelianization K) = r x →
            (AlgEquiv.restrictNormalHom L σ = 1 → x ∈ normGroup K L) :=
  ⟨geometricArtinMap K, geometricArtinMap_ne_artinMap K, fun L _ _ x σ hσ h ↦
    mem_normGroup_of_mk_eq_geometricArtinMap_of_fixes K σ hσ L fun z ↦
      (AlgEquiv.restrictNormalHom_apply L σ z).symm.trans (by rw [h, AlgEquiv.one_apply])⟩

variable (K) in
/-- **The norm condition cannot be dropped from the uniqueness of the local Artin map.** Some
homomorphism `Kˣ →* G_K^ab` other than `artinMap K` sends every uniformizer to the class of an
arithmetic Frobenius lift. For a unit `ε ≠ 1` of `𝒪[K]`, the map `x ↦ artinMap K (x · ε ^ v_K(x))`
is one: it sends a uniformizer `π` to the Artin symbol of the uniformizer `π ε`, and differs from
`artinMap K` at `π` because `artinMap K` is injective (`injective_artinMap`). By
`eq_artinMap_of_isArithFrobeniusLift_of_normGroup` it fails the norm condition. -/
theorem exists_ne_artinMap_forall_isArithFrobeniusLift :
    ∃ r : Kˣ →* Field.absoluteGaloisGroupAbelianization K, r ≠ artinMap K ∧
      ∀ π : Kˣ, IsUniformizer K π → ∀ σ : Field.absoluteGaloisGroup K,
        (QuotientGroup.mk σ : Field.absoluteGaloisGroupAbelianization K) = r π →
          IsArithFrobeniusLift K σ := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  have hπv : normalizedValuation K π = .ofAdd 1 := (isUniformizer_def π).1 hπ
  -- The unit `ε = 1 + π`, of valuation one, is not `1`.
  have hlt : ValuativeRel.valuation K (π : K) < 1 := by
    simpa [hπv] using toAdd_normalizedValuation_le_iff_valuation_le π 1
  have hv1 : ValuativeRel.valuation K (1 + (π : K)) = 1 := Valuation.map_one_add_of_lt _ hlt
  set ε : Kˣ := Units.mk0 (1 + (π : K)) fun h ↦ by simp [h] at hv1
  have hε : normalizedValuation K ε = 1 := (normalizedValuation_eq_one_iff ε).2 hv1
  have hε1 : ε ≠ 1 := fun h ↦ by simp [ε, Units.ext_iff] at h
  set s : Kˣ →* Kˣ := MonoidHom.id Kˣ * (zpowersHom Kˣ ε).comp (normalizedValuation K)
  refine ⟨(artinMap K).comp s, fun h ↦ hε1 ?_,
    (forall_isArithFrobeniusLift_iff_unramifiedCoordinate_eq K _).2 fun x ↦ ?_⟩
  · -- `s π = π ε`, so equality at `π` and injectivity of `artinMap K` force `ε = 1`.
    have := injective_artinMap K (DFunLike.congr_fun h π)
    simpa [s, hπv] using this
  · simp [s, hε]

variable (K) in
/-- **The trivial homomorphism fails the Frobenius condition.** It is not true that for every
uniformizer `π` every lift to `G_K` of the trivial class is an arithmetic Frobenius lift: the
unramified coordinate of the trivial class is trivial, not `zHat.gen`. -/
theorem not_forall_isArithFrobeniusLift_of_mk_eq_one :
    ¬ ∀ π : Kˣ, IsUniformizer K π → ∀ σ : Field.absoluteGaloisGroup K,
      (QuotientGroup.mk σ : Field.absoluteGaloisGroupAbelianization K) = 1 →
        IsArithFrobeniusLift K σ := fun h ↦ by
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  have := (forall_isArithFrobeniusLift_iff_unramifiedCoordinate_eq K 1).1 h π
  rw [one_apply, map_one, (isUniformizer_def π).1 hπ, zHat.ofInt_ofAdd_one] at this
  exact zHat.gen_ne_one this.symm

variable (K) in
open scoped IsMulCommutative in
/-- **The trivial homomorphism fails the norm condition**, at the unramified quadratic extension
`K_2` of `K`: the trivial class restricts trivially to `K_2`, but a uniformizer is not a norm from
`K_2`, since its Artin symbol restricts to the Frobenius of `K_2`, of order two. -/
theorem not_forall_mem_normGroup_of_mk_eq_one :
    ¬ ∀ (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [IsGalois K L],
        (∀ g h : L ≃ₐ[K] L, g * h = h * g) →
        ∀ (x : Kˣ) (σ : Field.absoluteGaloisGroup K),
          (QuotientGroup.mk σ : Field.absoluteGaloisGroupAbelianization K) = 1 →
            (AlgEquiv.restrictNormalHom L σ = 1 → x ∈ normGroup K L) := fun h ↦ by
  set F := unramifiedExtension K (AlgebraicClosure K) 2
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap K π)
  have hτF := isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer K hπ τ hτ
  have hπF := h F (fun g h ↦ mul_comm g h) π 1 (QuotientGroup.mk_one _) (map_one _)
  rw [mem_normGroup_iff_mem_fixingSubgroup_of_mk_eq_artinMap K τ hτ F] at hπF
  have h2 := (hτF.zpow_mem_fixingSubgroup_unramifiedExtension_iff (d := 2) two_ne_zero 1).1
    (F.fixingSubgroup.zpow_mem hπF 1)
  exact absurd h2 (by decide)

end TauCeti.ClassFieldTheory
