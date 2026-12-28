/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Place
public import TauCeti.NumberTheory.NumberField.PlacesOver.InfinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.PlacesOver.Relative
public import TauCeti.NumberTheory.NumberField.Global.Places.Rat

import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Places as normalised absolute values, compared with infinite and finite places

A place of a field `L` of characteristic zero is a `ℚ`-normalised absolute value
(`AbsoluteValue.Place L`). This file compares the places with Mathlib's two types of places.

* **Infinite places.** For any field `L` of characteristic zero, the infinite places of `L`
  (`¬ IsNonarchimedean w`) are exactly the underlying absolute values of Mathlib's
  `NumberField.InfinitePlace L`: every infinite place of `L` restricts to the real absolute value
  on `ℚ` (`NumberField.InfinitePlace.under_rat`), and an absolute value of `L` lying over the real
  absolute value of `ℚ` is an infinite place of `L` (Tau Ceti's
  `NumberField.isInfinitePlace_iff_of_liesOver`). This gives the bijection
  `AbsoluteValue.Place.infinitePlaceEquiv`, and every infinite place of `L` is `x ↦ ‖φ x‖` for an
  embedding `φ : L →+* ℂ` (`AbsoluteValue.Place.exists_forall_apply_eq_norm`).
* **Finite places.** For a number field `K`, Mathlib's `NumberField.FinitePlace K` is normalised by
  the absolute norm of its prime, not on `ℚ`. Its local-degree root over `ℚ`
  (`NumberField.FinitePlace.relativeAbsValue`) is a place (`NumberField.FinitePlace.toPlace`), and
  every finite place of `K` arises in this way from exactly one finite place of `K`
  (`AbsoluteValue.Place.finitePlaceEquiv`), by the classification of the absolute values over a
  finite place of `ℚ` (`NumberField.existsUnique_finitePlace_rpow_inv_eq_of_liesOver`).

## Main definitions

* `NumberField.InfinitePlace.toPlace`, `NumberField.FinitePlace.toPlace`: the place attached to an
  infinite or a finite place.
* `AbsoluteValue.Place.infinitePlaceEquiv`: the infinite places of a field `L` of characteristic
  zero correspond to `NumberField.InfinitePlace L`.
* `AbsoluteValue.Place.finitePlaceEquiv`: the finite places of a number field `K` correspond to
  `NumberField.FinitePlace K`.

## References

* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Ch. II, §§3 and 8.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  §1.3.
-/

public section

open AbsoluteValue IsDedekindDomain Rat.HeightOneSpectrum

open scoped NumberField

namespace NumberField

/-! ### Infinite places -/

namespace InfinitePlace

variable {L : Type*} [Field L] [CharZero L]

/-- The place underlying an infinite place. -/
def toPlace (v : InfinitePlace L) : Place L :=
  ⟨v.val, by rw [under_rat]; exact .real⟩

@[simp]
theorem val_toPlace (v : InfinitePlace L) : v.toPlace.val = v.val := (rfl)

theorem toPlace_injective : Function.Injective (toPlace : InfinitePlace L → Place L) :=
  fun _ _ h ↦ Subtype.ext <| by rw [← Place.val_inj, val_toPlace, val_toPlace] at h; exact h

/-- The place underlying an infinite place is archimedean. -/
theorem not_isNonarchimedean_toPlace (v : InfinitePlace L) : ¬ IsNonarchimedean v.toPlace.val :=
  v.not_isNonarchimedean

end InfinitePlace

end NumberField

namespace AbsoluteValue.Place

open NumberField

variable {L : Type*} [Field L] [CharZero L]

/-- A place of `L` is an infinite place of `L` exactly when it is archimedean. -/
theorem isInfinitePlace_iff (w : Place L) : IsInfinitePlace w.val ↔ ¬ IsNonarchimedean w.val := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, hv⟩ := (NumberField.isInfinitePlace_iff w.val).mp h
    exact hv ▸ v.not_isNonarchimedean
  · have hreal : Rat.infinitePlace.val = Rat.AbsoluteValue.real := by
      ext q
      rw [← InfinitePlace.coe_apply, Rat.infinitePlace_apply, Rat.AbsoluteValue.real_eq_abs,
        Rat.cast_abs]
    rw [isInfinitePlace_iff_of_liesOver (w.val.under ℚ) w.val, w.not_isNonarchimedean_iff.mp h,
      ← hreal]
    exact Rat.infinitePlace.isInfinitePlace

variable (L) in
/-- **Infinite places.** The archimedean places of a field `L` of characteristic zero correspond
to Mathlib's infinite places of `L`, with the same underlying absolute values. -/
noncomputable def infinitePlaceEquiv :
    {w : Place L // ¬ IsNonarchimedean w.val} ≃ InfinitePlace L where
  toFun w := ⟨w.val.val, (isInfinitePlace_iff w.val).mpr w.property⟩
  invFun v := ⟨v.toPlace, v.not_isNonarchimedean_toPlace⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem val_infinitePlaceEquiv_apply (w : {w : Place L // ¬ IsNonarchimedean w.val}) :
    (infinitePlaceEquiv L w).val = w.val.val := (rfl)

@[simp]
theorem infinitePlaceEquiv_symm_apply (v : InfinitePlace L) :
    ((infinitePlaceEquiv L).symm v).val = v.toPlace := (rfl)

/-- An infinite place is the place underlying the Mathlib infinite place it corresponds to. -/
@[simp]
theorem toPlace_infinitePlaceEquiv (w : {w : Place L // ¬ IsNonarchimedean w.val}) :
    (infinitePlaceEquiv L w).toPlace = w.val := (rfl)

/-- The infinite place corresponding to an infinite place `w` has the values of `w`. -/
@[simp]
theorem infinitePlaceEquiv_apply (w : {w : Place L // ¬ IsNonarchimedean w.val}) (x : L) :
    infinitePlaceEquiv L w x = w.val x := by
  rw [InfinitePlace.coe_apply, val_infinitePlaceEquiv_apply, coe_apply]

/-- An infinite place `w` with `w x = ‖φ x‖` for all `x` is the place underlying
`NumberField.InfinitePlace.mk φ`. -/
theorem eq_toPlace_mk {w : Place L} {φ : L →+* ℂ} (hφ : ∀ x, w x = ‖φ x‖) :
    w = (InfinitePlace.mk φ).toPlace :=
  Place.ext fun x ↦ by
    rw [hφ, coe_apply, InfinitePlace.val_toPlace, ← InfinitePlace.coe_apply, InfinitePlace.apply]

/-- An infinite place `w` with `w x = ‖φ x‖` for all `x` corresponds to
`NumberField.InfinitePlace.mk φ`. -/
theorem infinitePlaceEquiv_eq_mk {w : Place L} (hw : ¬ IsNonarchimedean w.val) {φ : L →+* ℂ}
    (hφ : ∀ x, w x = ‖φ x‖) : infinitePlaceEquiv L ⟨w, hw⟩ = InfinitePlace.mk φ :=
  InfinitePlace.ext _ _ fun x ↦ by rw [infinitePlaceEquiv_apply, InfinitePlace.apply, hφ]

/-- **Infinite places are given by complex embeddings.** Every infinite place `w` of `L` is
`x ↦ ‖φ x‖` for an embedding `φ : L →+* ℂ`, unique up to complex conjugation
(`NumberField.InfinitePlace.mk_eq_iff`). -/
theorem exists_forall_apply_eq_norm (w : Place L) (hw : ¬ IsNonarchimedean w.val) :
    ∃ φ : L →+* ℂ, ∀ x, w x = ‖φ x‖ :=
  ⟨(infinitePlaceEquiv L ⟨w, hw⟩).embedding, fun x ↦ by
    rw [InfinitePlace.norm_embedding_eq, infinitePlaceEquiv_apply]⟩

/-- The infinite place of `K` below the infinite place of `L` corresponding to `w` corresponds to
the restriction of `w` to `K`. -/
theorem comap_infinitePlaceEquiv {K : Type*} [Field K] [CharZero K] [Algebra K L] (w : Place L)
    (hw : ¬ IsNonarchimedean w.val) :
    (infinitePlaceEquiv L ⟨w, hw⟩).comap (algebraMap K L) =
      infinitePlaceEquiv K ⟨w.under K, not_isNonarchimedean_under K hw⟩ :=
  InfinitePlace.ext _ _ fun x ↦ by
    rw [InfinitePlace.comap_apply, infinitePlaceEquiv_apply, infinitePlaceEquiv_apply, under_apply]

end AbsoluteValue.Place

namespace NumberField

/-- Mathlib's action of the Galois group on the infinite places agrees with the action on
places. -/
@[simp]
theorem InfinitePlace.toPlace_smul {k L : Type*} [Field k] [Field L] [CharZero L] [Algebra k L]
    (σ : L ≃ₐ[k] L) (v : InfinitePlace L) : (σ • v).toPlace = σ • v.toPlace :=
  Place.val_injective <| AbsoluteValue.ext fun x ↦ by
    simp [← coe_apply, AlgEquiv.smul_def, AlgEquiv.aut_inv]

/-! ### Finite places -/

namespace FinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-- The local-degree root over `ℚ` of a finite place restricts to a `p`-adic absolute value on
`ℚ`. -/
theorem isStandard_under_relativeAbsValue (v : FinitePlace K) :
    Rat.AbsoluteValue.IsStandard ((v.relativeAbsValue ℚ).under ℚ) := by
  have : Fact (primesEquiv (v.under ℚ).maximalIdeal : ℕ).Prime :=
    ⟨(primesEquiv (v.under ℚ).maximalIdeal).property⟩
  rw [LiesOver.under_eq (v.relativeAbsValue ℚ) (v.under ℚ).val, val_eq_padic]
  exact .padic _

/-- The place attached to a finite place `v` of a number field: its local-degree root over `ℚ`,
`x ↦ v x ^ (e * f)⁻¹`, which restricts to a `p`-adic absolute value on `ℚ`. -/
noncomputable def toPlace (v : FinitePlace K) : Place K :=
  ⟨v.relativeAbsValue ℚ, v.isStandard_under_relativeAbsValue⟩

@[simp]
theorem val_toPlace (v : FinitePlace K) : v.toPlace.val = v.relativeAbsValue ℚ := (rfl)

/-- The place attached to a finite place is equivalent to it. -/
theorem isEquiv_toPlace (v : FinitePlace K) : v.val.IsEquiv v.toPlace.val :=
  v.isEquiv_relativeAbsValue

/-- The place attached to a finite place is nonarchimedean. -/
theorem isNonarchimedean_toPlace (v : FinitePlace K) : IsNonarchimedean v.toPlace.val :=
  (isNonarchimedean_iff_of_liesOver (v.relativeAbsValue ℚ) (v.under ℚ).val).mpr (v.under ℚ).add_le

theorem toPlace_injective : Function.Injective (toPlace : FinitePlace K → Place K) :=
  fun _ _ h ↦ relativeAbsValue_injective (congrArg Subtype.val h)

/-- Passage to the normalised place commutes with restriction to a number field. -/
@[simp]
theorem toPlace_under {L : Type*} [Field L] [NumberField L] (K : Type*) [Field K]
    [NumberField K] [Algebra K L] (w : FinitePlace L) :
    (w.under K).toPlace = w.toPlace.under K := by
  have h := (w.isEquiv_relativeAbsValue (K := K)).symm.trans w.isEquiv_toPlace
  have ht := (isNontrivial_iff_of_liesOver (w.relativeAbsValue K)
    ((w.relativeAbsValue K).under ℚ)).mp (h.symm.isNontrivial w.toPlace.isNontrivial)
  rw [← (AbsoluteValue.toPlace_eq_iff ht).mpr h, AbsoluteValue.under_toPlace]
  apply Eq.symm
  rw [AbsoluteValue.toPlace_eq_iff, AbsoluteValue.LiesOver.under_eq _ (w.under K).val]
  exact (w.under K).isEquiv_toPlace

/-- A finite place lies over another precisely when its normalised place restricts
to the normalised place of the base. -/
theorem liesOver_iff_toPlace_under_eq {L : Type*} [Field L] [NumberField L] [Algebra K L]
    (w : FinitePlace L) (v : FinitePlace K) :
    w.LiesOver v ↔ w.toPlace.under K = v.toPlace := by
  rw [← toPlace_under, toPlace_injective.eq_iff, FinitePlace.LiesOver,
    ← HeightOneSpectrum.under_eq_iff_liesOver, ← maximalIdeal_under, maximalIdeal_inj]

/-- Every nonarchimedean place of a number field is the place attached to a finite place. -/
theorem exists_toPlace_eq {w : Place K} (hw : IsNonarchimedean w.val) :
    ∃ v : FinitePlace K, v.toPlace = w := by
  obtain ⟨p, _, hp⟩ := w.isNonarchimedean_iff.mp hw
  let 𝔭 := (primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩
  have : w.val.LiesOver (FinitePlace.mk 𝔭).val :=
    ⟨hp.trans (Nat.Primes.finitePlace_mk_val_eq_padic ⟨p, Fact.out⟩).symm⟩
  obtain ⟨𝔓, -, h𝔓⟩ :=
    (existsUnique_finitePlace_rpow_inv_eq_of_liesOver (𝔭 := 𝔭) (w := w.val)).exists
  refine ⟨FinitePlace.mk 𝔓, Place.val_injective <| AbsoluteValue.ext fun y ↦ ?_⟩
  simp only [val_toPlace, relativeAbsValue_apply, localDegree_def, maximalIdeal_mk, Nat.cast_mul,
    h𝔓]

end FinitePlace

end NumberField

namespace AbsoluteValue.Place

open NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- **Finite places.** The nonarchimedean places of a number field `K` correspond to Mathlib's
finite places of `K`. A finite place `v` corresponds to its local-degree root over `ℚ`,
`NumberField.FinitePlace.toPlace v`, which differs from `v` unless `v` has local degree one over
`ℚ`. -/
noncomputable def finitePlaceEquiv : {w : Place K // IsNonarchimedean w.val} ≃ FinitePlace K :=
  .symm <| .ofBijective (fun v ↦ ⟨v.toPlace, v.isNonarchimedean_toPlace⟩)
    ⟨fun _ _ h ↦ FinitePlace.toPlace_injective (congrArg Subtype.val h),
      fun w ↦ (FinitePlace.exists_toPlace_eq w.property).imp fun _ h ↦ Subtype.ext h⟩

@[simp]
theorem toPlace_finitePlaceEquiv (w : {w : Place K // IsNonarchimedean w.val}) :
    (finitePlaceEquiv K w).toPlace = w.val :=
  congrArg Subtype.val ((finitePlaceEquiv K).symm_apply_apply w)

@[simp]
theorem finitePlaceEquiv_symm_apply (v : FinitePlace K) :
    ((finitePlaceEquiv K).symm v).val = v.toPlace := (rfl)

/-- Restricting a finite place and passing to its norm-normalised representative commute. -/
@[simp]
theorem under_finitePlaceEquiv {F : Type*} [Field F] [NumberField F]
    (K : Type*) [Field K] [NumberField K] [Algebra K F]
    (v : {v : Place F // IsNonarchimedean v.val}) :
    (finitePlaceEquiv F v).under K =
      finitePlaceEquiv K ⟨v.val.under K, isNonarchimedean_under_of_liesOver _ v.property⟩ := by
  apply FinitePlace.toPlace_injective
  simp

variable {K}

/-- The ideal of a finite place lies over the prime of ℚ at `p` exactly when the normalised
absolute value restricts to the `p`-adic absolute value. -/
theorem maximalIdeal_liesOver_iff_under_eq_padic (v : Place K) (hv : IsNonarchimedean v.val)
    {p : ℕ} [Fact p.Prime] :
    (finitePlaceEquiv K ⟨v, hv⟩).maximalIdeal.asIdeal.LiesOver
      ((primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal ↔
        v.val.under ℚ = Rat.AbsoluteValue.padic p := by
  let u := FinitePlace.mk ((primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩)
  have hu : u.toPlace.val = u.val := by
    ext x
    simp [FinitePlace.relativeAbsValue_apply, FinitePlace.coe_apply]
  rw [← FinitePlace.maximalIdeal_mk ((primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩)]
  refine (FinitePlace.liesOver_iff_toPlace_under_eq _ u).trans ?_
  rw [toPlace_finitePlaceEquiv, ← val_inj, val_under, hu,
    ← Nat.Primes.finitePlace_mk_val_eq_padic ⟨p, Fact.out⟩]

variable {L : Type*} [Field L] [CharZero L] (w : Place L)

/-- Absolute local degrees of number fields increase for divisibility in towers. -/
theorem localDegree_finitePlaceEquiv_under_dvd (K F : Type*) [Field K] [Field F]
    [NumberField K] [NumberField F] [Algebra K F] [Algebra K L] [Algebra F L]
    [IsScalarTower K F L] (hw : IsNonarchimedean w.val) :
    (finitePlaceEquiv K ⟨w.under K, isNonarchimedean_under_of_liesOver _ hw⟩).localDegree ℚ ∣
      (finitePlaceEquiv F ⟨w.under F, isNonarchimedean_under_of_liesOver _ hw⟩).localDegree ℚ := by
  rw [FinitePlace.localDegree_tower ℚ K (F := F), under_finitePlaceEquiv]
  simp only [under_under]
  exact dvd_mul_right _ _

end AbsoluteValue.Place
