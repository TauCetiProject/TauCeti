/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.Analysis.AbsoluteValue.Rpow
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import Mathlib.Analysis.Normed.Field.Ultra
import TauCeti.Analysis.AbsoluteValue.Completion
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.PlacesOver.Place

/-!
# Archimedean absolute values as powers of infinite places

Let `v` be an archimedean real absolute value on a field `K`, that is, one with
`¬ IsNonarchimedean v`. By Ostrowski's theorem it is a power `v = v₀ ^ t` of an infinite place `v₀`
of `K` (`AbsoluteValue.exists_infinitePlace_rpow_eq`). The place `v₀` is unique
(`AbsoluteValue.infinitePlace`, characterized by `AbsoluteValue.infinitePlace_eq_iff`), and since
every infinite place takes the value `2` at `2`, the exponent is `t = log₂ (v 2)`
(`AbsoluteValue.apply_eq_infinitePlace_rpow`). The triangle inequality at `1 + 1` forces
`0 < t ≤ 1`.

For a field extension `L / K`, raising an infinite place `w` of `L` above `v₀` to the same power
`t` gives an absolute value `AbsoluteValue.archExtension hv w` of `L` above `v`. These are all the
absolute values of `L` above `v` (`AbsoluteValue.exists_archExtension_eq`), each obtained from
exactly one `w` (`AbsoluteValue.archExtension_injective`). When `L / K` is finite, raising the
norm formula at the infinite place `v₀`
(`NumberField.InfinitePlace.prod_placesOver_pow_mult_eq_apply_norm`) to the power `t` gives the
norm formula at `v`:

`∏_{w ∣ v₀} (archExtension hv w y) ^ m_w = v (N_{L/K} y) ^ m_{v₀}`

(`AbsoluteValue.prod_archExtension_pow_mult`), where `m` is the multiplicity of an infinite place.
This is the archimedean counterpart of `AbsoluteValue.prod_extension_pow_finrank`, for families of
absolute values such as those of a generalized global field, whose archimedean members are only
required to be archimedean absolute values, not infinite places.

## Main definitions

* `AbsoluteValue.infinitePlace hv`: the infinite place of which `v` is a power.
* `AbsoluteValue.archExtension hv w`: the power `w ^ log₂ (v 2)` of an infinite place `w` of an
  extension field.

## Main results

* `AbsoluteValue.exists_infinitePlace_rpow_eq`, `AbsoluteValue.apply_eq_infinitePlace_rpow`: `v` is
  a power of an infinite place, with exponent `log₂ (v 2) ∈ (0, 1]`.
* `AbsoluteValue.mult_infinitePlace_eq_ite`: the infinite place of `v` has multiplicity `2` if the
  completion at `v` is `ℂ`, and `1` otherwise.
* `AbsoluteValue.liesOver_infinitePlace`: if `u` lies over `v`, then the infinite place of `u` lies
  over that of `v`.
* `AbsoluteValue.exists_archExtension_eq`, `AbsoluteValue.archExtension_injective`: the absolute
  values of `L` above `v` are the `archExtension hv w` with `w` above `v.infinitePlace hv`, each
  obtained once.
* `AbsoluteValue.infinitePlace_archExtension`: the infinite place of `archExtension hv w` is `w`.
* `AbsoluteValue.prod_archExtension_pow_mult`: the norm formula at `v`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  §1.2 (Theorem 1.2.4, Ostrowski's theorem) and §1.3.
* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §8, pp. 28–29.
-/

public section

open NumberField

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

/-- **Ostrowski's theorem for archimedean absolute values.** An archimedean real absolute value of
a field is a positive real power of an infinite place. -/
theorem exists_infinitePlace_rpow_eq (hv : ¬ IsNonarchimedean v) :
    ∃ (v₀ : InfinitePlace K) (t : ℝ), 0 < t ∧ ∀ x, v x = v₀ x ^ t := by
  have : CharZero K := charZero_of_not_isNonarchimedean hv
  -- `v` is bounded on the integers unless its restriction to `ℚ` is nontrivial.
  have hnt : (v.under ℚ).IsNontrivial := by
    by_contra h
    refine hv (AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one.mpr fun n ↦ ?_)
    rcases eq_or_ne (n : ℚ) 0 with hn | hn
    · simp [show (n : K) = 0 by exact_mod_cast hn]
    · have := (v.under ℚ).not_isNontrivial_iff.mp h _ hn
      rw [under_apply, map_natCast] at this
      exact this.le
  have hp : ¬ IsNonarchimedean (v.toPlace hnt).val :=
    fun h ↦ hv ((isEquiv_toPlace hnt).isNonarchimedean_iff.mpr h)
  obtain ⟨t, ht, h⟩ := isEquiv_iff_exists_rpow_eq.mp (isEquiv_toPlace hnt).symm
  exact ⟨Place.infinitePlaceEquiv K ⟨_, hp⟩, t, ht, fun x ↦ by
    rw [← congrFun h x, Place.infinitePlaceEquiv_apply, Place.coe_apply]⟩

/-- The infinite place of which an archimedean absolute value `v` is a positive real power. -/
noncomputable def infinitePlace (hv : ¬ IsNonarchimedean v) : InfinitePlace K :=
  (exists_infinitePlace_rpow_eq hv).choose

/-- An archimedean absolute value `v` is the power `v₀ ^ log₂ (v 2)` of its infinite place `v₀`. -/
theorem apply_eq_infinitePlace_rpow (hv : ¬ IsNonarchimedean v) (x : K) :
    v x = v.infinitePlace hv x ^ Real.logb 2 (v 2) := by
  obtain ⟨t, -, ht⟩ := (exists_infinitePlace_rpow_eq hv).choose_spec
  rw [ht 2, InfinitePlace.map_ofNat, Real.logb_rpow two_pos (by norm_num)]
  exact ht x

/-- The exponent `log₂ (v 2)` of an archimedean absolute value `v` is positive. -/
theorem logb_two_apply_two_pos (hv : ¬ IsNonarchimedean v) : 0 < Real.logb 2 (v 2) := by
  obtain ⟨t, ht, h⟩ := (exists_infinitePlace_rpow_eq hv).choose_spec
  rwa [h 2, InfinitePlace.map_ofNat, Real.logb_rpow two_pos (by norm_num)]

/-- An archimedean absolute value is equivalent to its infinite place. -/
theorem isEquiv_infinitePlace (hv : ¬ IsNonarchimedean v) : v.IsEquiv (v.infinitePlace hv).val :=
  (isEquiv_iff_exists_rpow_eq.mpr ⟨Real.logb 2 (v 2), logb_two_apply_two_pos hv,
    funext fun x ↦ (apply_eq_infinitePlace_rpow hv x).symm⟩).symm

/-- The infinite place of an archimedean absolute value `v` is the unique infinite place
equivalent to `v`. -/
theorem infinitePlace_eq_iff (hv : ¬ IsNonarchimedean v) {w : InfinitePlace K} :
    v.infinitePlace hv = w ↔ v.IsEquiv w.val := by
  refine ⟨fun h ↦ h ▸ isEquiv_infinitePlace hv, fun h ↦ ?_⟩
  exact InfinitePlace.eq_iff_isEquiv.mpr ((isEquiv_infinitePlace hv).symm.trans h)

/-- The infinite place of an infinite place, seen as an archimedean absolute value, is itself. -/
@[simp]
theorem infinitePlace_val (w : InfinitePlace K) : w.val.infinitePlace w.not_isNonarchimedean = w :=
  (infinitePlace_eq_iff _).mpr .rfl

/-- The multiplicity of the infinite place of an archimedean absolute value `v` is `2` if the
completion at `v` is isomorphic to `ℂ`, and `1` otherwise. -/
theorem mult_infinitePlace_eq_ite (hv : ¬ IsNonarchimedean v)
    [Decidable (Nonempty (v.Completion ≃+* ℂ))] :
    (v.infinitePlace hv).mult = if Nonempty (v.Completion ≃+* ℂ) then 2 else 1 := by
  let e := (isEquiv_infinitePlace hv).completionEquiv.toAlgEquiv.toRingEquiv
  rcases (v.infinitePlace hv).isReal_or_isComplex with h | h
  · rw [h.mult_eq_one, ite_eq_right]
    exact fun ⟨f⟩ ↦ h.not_nonempty_ringEquiv_complex ⟨e.symm.trans f⟩
  · rw [h.mult_eq_two, ite_eq_left
      ⟨e.trans (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex h)⟩]

/-! ### Extensions to a field extension -/

variable {L : Type*} [Field L]

/-- For an archimedean absolute value `v` of `K` and an infinite place `w` of a field `L`, the
absolute value `w ^ log₂ (v 2)` of `L`. When `w` lies over `v.infinitePlace hv` it lies over `v`
(`AbsoluteValue.liesOver_archExtension`), and every absolute value of `L` over `v` is of this form
(`AbsoluteValue.exists_archExtension_eq`). -/
noncomputable def archExtension (hv : ¬ IsNonarchimedean v) (w : InfinitePlace L) :
    AbsoluteValue L ℝ :=
  w.val.rpow (logb_two_apply_two_pos hv)
    (w.val.rpow_add_le_of_le_one (logb_two_apply_two_pos hv).le logb_two_apply_two_le_one)

@[simp]
theorem archExtension_apply (hv : ¬ IsNonarchimedean v) (w : InfinitePlace L) (y : L) :
    archExtension hv w y = w y ^ Real.logb 2 (v 2) :=
  w.val.rpow_apply _ _ y

/-- Different infinite places give different absolute values `archExtension hv w`. -/
theorem archExtension_injective (hv : ¬ IsNonarchimedean v) :
    Function.Injective (archExtension (L := L) hv) := fun w w' h ↦
  InfinitePlace.ext _ _ fun y ↦ Real.rpow_left_injOn (logb_two_apply_two_pos hv).ne'
    (w.val.nonneg y) (w'.val.nonneg y) (by
      have := congrArg (· y) h
      simp only [archExtension_apply] at this
      exact this)

@[simp]
theorem archExtension_inj (hv : ¬ IsNonarchimedean v) {w w' : InfinitePlace L} :
    archExtension hv w = archExtension hv w' ↔ w = w' :=
  (archExtension_injective hv).eq_iff

/-- `AbsoluteValue.archExtension hv w` is a power of `w`, hence equivalent to it. -/
theorem isEquiv_archExtension (hv : ¬ IsNonarchimedean v) (w : InfinitePlace L) :
    (archExtension hv w).IsEquiv w.val :=
  (w.val.isEquiv_rpow _ _).symm

/-- The infinite place of `AbsoluteValue.archExtension hv w` is `w`. -/
@[simp]
theorem infinitePlace_archExtension {hv : ¬ IsNonarchimedean v} {w : InfinitePlace L}
    (h : ¬ IsNonarchimedean (archExtension hv w)) : (archExtension hv w).infinitePlace h = w :=
  (infinitePlace_eq_iff h).mpr (isEquiv_archExtension hv w)

variable [Algebra K L]

/-- `AbsoluteValue.archExtension hv w` lies over `v` when `w` lies over the infinite place of
`v`. -/
instance liesOver_archExtension (hv : ¬ IsNonarchimedean v) (w : InfinitePlace L)
    [w.LiesOver (v.infinitePlace hv)] : (archExtension hv w).LiesOver v :=
  ⟨AbsoluteValue.ext fun a ↦ by
    rw [under_apply, archExtension_apply, InfinitePlace.coe_apply,
      LiesOver.apply_algebraMap (v.infinitePlace hv).val, ← InfinitePlace.coe_apply,
      ← apply_eq_infinitePlace_rpow]⟩

/-- If an absolute value `u` of `L` lies over an archimedean absolute value `v` of `K`, then the
infinite place of `u` lies over the infinite place of `v`. -/
instance liesOver_infinitePlace (hv : ¬ IsNonarchimedean v) {u : AbsoluteValue L ℝ}
    (hu : ¬ IsNonarchimedean u) [u.LiesOver v] :
    (u.infinitePlace hu).LiesOver (v.infinitePlace hv) := by
  -- The restriction of the infinite place of `u` is an infinite place equivalent to `v`.
  have h : v.infinitePlace hv = (u.infinitePlace hu).comap (algebraMap K L) :=
    (infinitePlace_eq_iff hv).mpr fun a b ↦ by
      simpa only [LiesOver.apply_algebraMap v, ← InfinitePlace.coe_apply,
        InfinitePlace.comap_apply] using
        isEquiv_infinitePlace hu (algebraMap K L a) (algebraMap K L b)
  exact ⟨AbsoluteValue.ext fun a ↦ by
    rw [h, under_apply, ← InfinitePlace.coe_apply, ← InfinitePlace.coe_apply,
      InfinitePlace.comap_apply]⟩

/-- Every absolute value `u` of `L` lying over an archimedean absolute value `v` of `K` is
`AbsoluteValue.archExtension hv w` for an infinite place `w` of `L` over the infinite place
of `v`. -/
theorem exists_archExtension_eq (hv : ¬ IsNonarchimedean v) (u : AbsoluteValue L ℝ)
    [u.LiesOver v] :
    ∃ w : InfinitePlace L, w.LiesOver (v.infinitePlace hv) ∧ archExtension hv w = u := by
  have hu : ¬ IsNonarchimedean u := (isNonarchimedean_iff_of_liesOver u v).not.mpr hv
  -- `u` and `v` agree at `2`, so they have the same exponent.
  have h2 : u 2 = v 2 := by
    rw [← map_ofNat (algebraMap K L) 2]
    exact LiesOver.apply_algebraMap v 2
  refine ⟨u.infinitePlace hu, liesOver_infinitePlace hv hu, AbsoluteValue.ext fun y ↦ ?_⟩
  rw [archExtension_apply, ← h2, ← apply_eq_infinitePlace_rpow]

variable [FiniteDimensional K L]

/-- **The norm formula at an archimedean absolute value.** For a finite extension `L / K`, an
archimedean absolute value `v` of `K` with infinite place `v₀` and `y ∈ L`, the product over the
infinite places `w ∣ v₀` of `L` of `(archExtension hv w y) ^ m_w` is `v (N_{L/K} y) ^ m_{v₀}`,
where `m` denotes the multiplicity of an infinite place. -/
theorem prod_archExtension_pow_mult (hv : ¬ IsNonarchimedean v)
    [Fintype ((v.infinitePlace hv).placesOver L)] (y : L) :
    ∏ w ∈ ((v.infinitePlace hv).placesOver L).toFinset, archExtension hv w y ^ w.mult =
      v (Algebra.norm K y) ^ (v.infinitePlace hv).mult := by
  have h : ∀ w ∈ ((v.infinitePlace hv).placesOver L).toFinset,
      archExtension hv w y ^ w.mult = (w y ^ w.mult) ^ Real.logb 2 (v 2) := fun w _ ↦ by
    rw [archExtension_apply]
    exact Real.rpow_pow_comm (w.val.nonneg y) _ _
  rw [Finset.prod_congr rfl h, Real.finsetProd_rpow _ _ fun w _ ↦ pow_nonneg (w.val.nonneg y) _,
    InfinitePlace.prod_placesOver_pow_mult_eq_apply_norm,
    apply_eq_infinitePlace_rpow hv (Algebra.norm K y)]
  exact (Real.rpow_pow_comm ((v.infinitePlace hv).val.nonneg _) _ _).symm

end AbsoluteValue
