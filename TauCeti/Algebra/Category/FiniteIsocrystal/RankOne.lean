/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Simple
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.RingTheory.Valuation.Discrete.AddVal

/-!
# Finite isocrystals of rank one

Let `D` be a finite isocrystal of rank one over `(L, σ)`. The Frobenius of `D` multiplies a nonzero
vector `x` by some `a ∈ L`, and another nonzero vector `c • x` by `σ(c) a / c`. If `σ` preserves a
valuation of `L`, then the valuation of `a` does not depend on `x`.

Over the completion `Breve E` of the maximal unramified extension of a nonarchimedean local field
`E`, with its arithmetic Frobenius, this valuation is the only invariant: `D` is isomorphic to the
standard block `D(m, 1)` for exactly one integer `m`. For Witt vectors the corresponding statement
is `WittVector.existsUnique_nonempty_standardOneDimIsocrystal_equiv`.

## Main results

* `TauCeti.FiniteIsocrystal.nonempty_standardBlock_one_iso_iff`: `D(m, 1)` is isomorphic to `D` if
  and only if some nonzero `w ∈ D` satisfies `Φ w = π ^ m • w`.
* `TauCeti.FiniteIsocrystal.valuation_eq_of_frobenius_eq_smul`: the valuation of the scalar by
  which the Frobenius acts on a nonzero vector does not depend on the vector.
* `TauCeti.FiniteIsocrystal.existsUnique_nonempty_standardBlock_one_iso`: if `σ` preserves a
  discrete valuation and every unit `u` has the form `σ(z) / z`, then a finite isocrystal of rank
  one is isomorphic to `D(m, 1)` for a unique `m`.
* `TauCeti.FiniteIsocrystal.existsUnique_nonempty_standardBlock_one_iso_breve`: this holds over
  `Breve E` with the arithmetic Frobenius.

## References

* J. Lurie, *Lecture 26: Isocrystals*, Math 205 notes.
-/

public section

open CategoryTheory Module ValuativeRel TauCeti.MaxUnramifiedCompletion

universe u

namespace TauCeti.FiniteIsocrystal

section General

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  {D : FiniteIsocrystal.{u} σ}

/-- A finite isocrystal `D` of rank one is isomorphic to the standard block `D(m, 1)` if and only if
its Frobenius multiplies some nonzero vector by `π ^ m`. -/
theorem nonempty_standardBlock_one_iso_iff (hD : finrank L D = 1) {π : L} {hπ : π ≠ 0} {m : ℤ} :
    Nonempty (standardBlock σ hπ m 1 ≅ D) ↔ ∃ w : D, w ≠ 0 ∧ D.frobenius w = π ^ m • w := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.hom.hom (Pi.single 0 1), ?_, ?_⟩, fun ⟨w, hw0, hw⟩ ↦ ?_⟩
  · have h1 : (Pi.single 0 1 : Fin 1 → L) ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
    exact (map_ne_zero_iff _ ((isIso_iff_bijective e.hom).1 inferInstance).injective).2 h1
  · simpa only [Function.iterate_one] using
      standardBlock_frobenius_iterate_rank_hom_single_zero e.hom
  · have hw' : D.frobenius^[1] w = π ^ m • w := by rwa [Function.iterate_one]
    have hf : standardBlockLift (hπ := hπ) w hw' ≠ 0 := fun h ↦ hw0 <| by
      rw [← standardBlockLift_hom_single_zero (hπ := hπ) w hw', h, hom_zero, LinearMap.zero_apply]
    -- Both sides have rank one, so they are simple, and Schur's lemma applies.
    have := simple_of_finrank_eq_one hD
    have := simple_of_finrank_eq_one (finrank_standardBlock σ hπ m 1)
    have := isIso_of_hom_simple hf
    exact ⟨asIso (standardBlockLift (hπ := hπ) w hw')⟩

/-- Let `D` be a finite isocrystal of rank one, and let `σ` preserve the valuation `v`. If the
Frobenius of `D` multiplies nonzero vectors `x` and `y` by `a` and `b`, then `v a = v b`. -/
theorem valuation_eq_of_frobenius_eq_smul (hD : finrank L D = 1) {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x)
    {a b : L} {x y : D} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : D.frobenius x = a • x)
    (hy : D.frobenius y = b • y) : v a = v b := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hD hx0 y
  rw [map_smulₛₗ, hx, smul_smul, smul_smul] at hy
  have h : σ c * a = b * c := smul_left_injective L hx0 hy
  have hvc := congrArg v h
  rw [map_mul, map_mul, hv, mul_comm] at hvc
  exact mul_right_cancel₀ (v.ne_zero_iff.2 (left_ne_zero_of_smul hy0)) hvc

/-- **Finite isocrystals of rank one.** Let `σ` preserve the discrete valuation `v` of rank one, and
let `π` be a uniformizer. Suppose that for every `u ∈ L` with `v u = 1` the equation `σ z = u z` has
a nonzero solution. Then a finite isocrystal of rank one is isomorphic to the standard block
`D(m, 1)` for exactly one integer `m`. -/
theorem existsUnique_nonempty_standardBlock_one_iso (hD : finrank L D = 1) {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} [v.IsRankOneDiscrete]
    (hv : ∀ x, v (σ x) = v x) (hu : ∀ u : L, v u = 1 → ∃ z : L, z ≠ 0 ∧ σ z = u * z)
    {π : L} (hπ : v.IsUniformizer π) :
    ∃! m : ℤ, Nonempty (standardBlock σ hπ.ne_zero m 1 ≅ D) := by
  simp only [nonempty_standardBlock_one_iso_iff hD]
  obtain ⟨x, hx0, hx⟩ := finrank_eq_one_iff'.1 hD
  obtain ⟨a, ha⟩ := hx (D.frobenius x)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hx0 (D.frobenius_injective
      (ha.symm.trans ((zero_smul L x).trans (map_zero D.frobenius).symm)))
  obtain ⟨m, hm⟩ := v.exists_int_intAddVal (v.ne_zero_iff.2 ha0)
  rw [Valuation.intAddVal_eq_coe_iff, ← hπ.val] at hm
  -- Rescale `x` by a solution `z` of `σ(z) = (π ^ m / a) z`.
  obtain ⟨z, hz0, hσz⟩ := hu (π ^ m * a⁻¹)
    (by rw [map_mul, map_zpow₀, map_inv₀, hm, mul_inv_cancel₀ (zpow_ne_zero _ hπ.val_ne_zero)])
  have hzx0 : z • x ≠ 0 := smul_ne_zero hz0 hx0
  have hzx : D.frobenius (z • x) = π ^ m • z • x := by
    rw [map_smulₛₗ, ← ha, smul_smul, smul_smul, RingHom.coe_coe, hσz, mul_right_comm,
      inv_mul_cancel_right₀ ha0]
  refine ⟨m, ⟨z • x, hzx0, hzx⟩, fun m' ⟨y, hy0, hy⟩ ↦ ?_⟩
  have h := valuation_eq_of_frobenius_eq_smul hD hv hy0 hzx0 hy hzx
  rw [map_zpow₀, map_zpow₀] at h
  exact zpow_right_injective₀ hπ.val_pos hπ.val_lt_one.ne h

end General

section Breve

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **Finite isocrystals of rank one over `Breve E`.** Let `ϖ` be a uniformizer of `Breve E`. A
finite isocrystal of rank one over `Breve E`, with the arithmetic Frobenius, is isomorphic to the
standard block `D(m, 1)` for exactly one integer `m`. -/
theorem existsUnique_nonempty_standardBlock_one_iso_breve
    {D : FiniteIsocrystal.{u} (MaxUnramifiedCompletion.frobenius E)}
    (hD : finrank (Breve E) D = 1) {ϖ : Breve E}
    (hϖ : (valuation (Breve E)).IsUniformizer ϖ) :
    ∃! m : ℤ, Nonempty
      (standardBlock (MaxUnramifiedCompletion.frobenius E) hϖ.ne_zero m 1 ≅ D) := by
  refine existsUnique_nonempty_standardBlock_one_iso hD frobenius_valuation_eq (fun u hu ↦ ?_) hϖ
  obtain ⟨z, hz, hσz⟩ := exists_frobenius_pow_eq_mul one_ne_zero hu
  rw [pow_one] at hσz
  exact ⟨z, (valuation (Breve E)).ne_zero_iff.1 (hz ▸ one_ne_zero), hσz⟩

end Breve

end TauCeti.FiniteIsocrystal
