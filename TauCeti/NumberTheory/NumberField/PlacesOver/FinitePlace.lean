/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.Normed.Ring.WithAbs
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.NumberTheory.NumberField.PlacesOver.Relative

import TauCeti.Analysis.AbsoluteValue.Equivalence
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Absolute values of a finite extension lying over a finite place

Let `F / K` be a finite extension of number fields and `𝔭` a nonzero prime of `𝓞 K`. This file
classifies the absolute values `w : AbsoluteValue F ℝ` lying over the finite place
`FinitePlace.mk 𝔭` of `K`, in the sense of Mathlib's `AbsoluteValue.LiesOver`, that is, whose
restriction to `K` is that place on the nose. They are exactly the functions
`y ↦ FinitePlace.mk 𝔓 y ^ (e * f)⁻¹` for the primes `𝔓` of `𝓞 F` over `𝔭`, where `e` and `f` are
the ramification index and the inertia degree of `𝔓` over `𝔭`, and the prime `𝔓` is determined
by `w`.

Such a `w` is in general **not** the absolute value of a finite place of `F`: restricted to `K`,
the finite place `FinitePlace.mk 𝔓` is the `e * f`-th power of `FinitePlace.mk 𝔭`
(Mathlib's `FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap`), so its root is what lies
over `𝔭`. This is what lets statements about a finite extension take an absolute value lying over
a place of the base without passing to a completion.

## Main definitions

* `NumberField.primeOfLiesOver 𝔭 w`: the prime of `𝓞 F` attached to an absolute value `w` lying
  over `FinitePlace.mk 𝔭`, the integers at which `w` is less than `1`.

## Main results

* `NumberField.mem_primeOfLiesOver`, `NumberField.liesOver_primeOfLiesOver`: the prime attached to
  `w` consists of the integers at which `w` is less than `1`, and it lies over `𝔭`.
* `NumberField.relativeAbsValue_primeOfLiesOver`, `NumberField.isEquiv_primeOfLiesOver`: `w` is the
  local-degree root of the finite place of its prime, in particular equivalent to it.
* `NumberField.existsUnique_finitePlace_rpow_inv_eq_of_liesOver`: an absolute value of `F` lying
  over `FinitePlace.mk 𝔭` is `FinitePlace.mk 𝔓 ^ (e * f)⁻¹` for a unique prime `𝔓` of `𝓞 F` over
  `𝔭`.
* `NumberField.exists_finitePlace_rpow_inv_eq_of_liesOver`: the same for an arbitrary finite place
  `v` of `K`, with the exponent recorded as some `0 < t ≤ 1`.
* `NumberField.liesOver_finitePlace_mk_iff`: conversely, every such root lies over
  `FinitePlace.mk 𝔭`, so the classification is an equivalence.
* `NumberField.exists_liesOver_forall_mem_iff_apply_lt_one` and
  `NumberField.eq_of_liesOver_of_forall_apply_lt_one_iff`: the integers at which an absolute value
  `w` lying over `FinitePlace.mk 𝔭` is less than `1` form a prime over `𝔭`, and this prime
  determines `w`.
* `NumberField.finite_setOf_liesOver_finitePlace_mk`,
  `NumberField.nonempty_setOf_liesOver_finitePlace_mk`,
  `NumberField.finite_setOf_liesOver_finitePlace`, and
  `NumberField.nonempty_setOf_liesOver_finitePlace`: the absolute values of `F` over a finite
  place of `K` form a finite nonempty set.

## Implementation notes

The prime attached to `w` is `{y ∈ 𝓞 F | w y < 1}`. That it is an ideal uses that `w` is
nonarchimedean, `AbsoluteValue.isNonarchimedean_of_liesOver`, and hence bounded by `1` on `𝓞 F`,
which is integral over `ℤ`. The absolute value `w` is then equivalent to the finite place of this
prime by `AbsoluteValue.isEquiv_of_lt_one_imp`, after writing an element of `F` as a quotient of
integers with denominator outside the prime, and the exponent is read off on a nonzero element of
`𝔭` through `AbsoluteValue.IsEquiv.eq_of_apply_eq`. The prime is unique because equivalent finite
places are equal, `NumberField.FinitePlace.eq_iff_isEquiv`.

The same classification, along the same route through the prime `{y ∈ 𝓞 F | w y < 1}` and
`AbsoluteValue.isEquiv_of_lt_one_imp`, is formalized in Ralf Stephan's `rwst/Subspace-Theorems`
at `09835cb23557ae5ae0cf55a9c4ab9055f5d60338`, file `DiophantineApproximation/PlacesOverFinite.lean`
(Apache 2.0).

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  §1.3.
-/

public section

open IsDedekindDomain AbsoluteValue

namespace NumberField

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
  {𝔭 : HeightOneSpectrum (𝓞 K)} {w : AbsoluteValue F ℝ}

/-- An absolute value of a finite extension lying over a finite place is at most `1` on the ring
of integers. -/
private theorem apply_le_one_of_liesOver (v : FinitePlace K) [w.LiesOver v.val] (y : 𝓞 F) :
    w (y : F) ≤ 1 :=
  w.apply_le_one_of_isIntegral_int (isNonarchimedean_of_liesOver (u := v.val) v.add_le)
    (RingOfIntegers.isIntegral_coe y)

/-- An element of the ring of integers of `K` lies in `𝔭` if and only if an absolute value lying
over `FinitePlace.mk 𝔭` is less than `1` on it. -/
private theorem apply_algebraMap_lt_one_iff [w.LiesOver (FinitePlace.mk 𝔭).val] (a : 𝓞 K) :
    w (algebraMap (𝓞 K) (𝓞 F) a : F) < 1 ↔ a ∈ 𝔭.asIdeal := by
  rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 K) K F, LiesOver.apply_algebraMap (FinitePlace.mk 𝔭).val,
    ← FinitePlace.coe_apply, FinitePlace.mk_apply, FinitePlace.norm_lt_one_iff_mem]

variable (𝔭 w) in
/-- The prime of `𝓞 F` attached to an absolute value `w` lying over `FinitePlace.mk 𝔭`: the
integers at which `w` is less than `1` (`NumberField.mem_primeOfLiesOver`). It lies over `𝔭`, and
`w` is the local-degree root of its finite place (`NumberField.relativeAbsValue_primeOfLiesOver`).
-/
noncomputable def primeOfLiesOver [w.LiesOver (FinitePlace.mk 𝔭).val] :
    HeightOneSpectrum (𝓞 F) where
  asIdeal :=
    { carrier := {y | w (y : F) < 1}
      add_mem' {a b} ha hb := by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact (isNonarchimedean_of_liesOver (FinitePlace.mk 𝔭).add_le _ _).trans_lt
          (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' c y hy := by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hy ⊢
        exact (mul_le_of_le_one_left (w.nonneg _)
          (apply_le_one_of_liesOver (FinitePlace.mk 𝔭) c)).trans_lt hy }
  isPrime :=
    { ne_top' h := by simpa using (Ideal.eq_top_iff_one _).mp h
      mem_or_mem' {a b} hab := by
        simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, map_mul] at hab ⊢
        by_contra! h
        have ha := le_antisymm (apply_le_one_of_liesOver (FinitePlace.mk 𝔭) a) h.1
        have hb := le_antisymm (apply_le_one_of_liesOver (FinitePlace.mk 𝔭) b) h.2
        simp [ha, hb] at hab }
  ne_bot h := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔭.ne_bot
    have : algebraMap (𝓞 K) (𝓞 F) a ∈ (⊥ : Ideal (𝓞 F)) := by
      rw [← h]
      exact (apply_algebraMap_lt_one_iff a).mpr ha
    simp_all

/-- The prime attached to an absolute value lying over `FinitePlace.mk 𝔭` consists of the integers
at which it is less than `1`. -/
@[simp]
theorem mem_primeOfLiesOver [w.LiesOver (FinitePlace.mk 𝔭).val] {y : 𝓞 F} :
    y ∈ (primeOfLiesOver 𝔭 w).asIdeal ↔ w (y : F) < 1 :=
  Iff.rfl

/-- The prime attached to an absolute value lying over `FinitePlace.mk 𝔭` lies over `𝔭`. -/
instance liesOver_primeOfLiesOver [w.LiesOver (FinitePlace.mk 𝔭).val] :
    (primeOfLiesOver 𝔭 w).asIdeal.LiesOver 𝔭.asIdeal :=
  ⟨Ideal.ext fun a ↦ by
    rw [Ideal.under_def, Ideal.mem_comap, mem_primeOfLiesOver,
      apply_algebraMap_lt_one_iff (𝔭 := 𝔭)]⟩

/-- An absolute value lying over `FinitePlace.mk 𝔭` is equivalent to the finite place of its
prime. -/
theorem isEquiv_primeOfLiesOver [w.LiesOver (FinitePlace.mk 𝔭).val] :
    (FinitePlace.mk (primeOfLiesOver 𝔭 w)).val.IsEquiv w := by
  set 𝔓 := primeOfLiesOver 𝔭 w
  have hle := apply_le_one_of_liesOver (w := w) (FinitePlace.mk 𝔭)
  refine isEquiv_of_lt_one_imp ?_ fun x hx ↦ ?_
  · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔓.ne_bot
    refine ⟨y, RingOfIntegers.coe_ne_zero_iff.mpr hy0, (FinitePlace.norm_lt_one_iff_mem F 𝔓 y).mpr
      hy |>.ne⟩
  -- Write `x = n / d` with `n, d` integers and `d` outside `𝔓`.
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer 𝔓 x
    ((FinitePlace.mk_apply_le_one_iff 𝔓 x).mp hx.le)
  have hd := (FinitePlace.norm_eq_one_iff_notMem F 𝔓 d).mpr d.prop
  have hn : n ∈ 𝔓.asIdeal := by
    rwa [← FinitePlace.norm_lt_one_iff_mem F, ← hnd, map_mul, norm_mul, hd, mul_one,
      ← FinitePlace.mk_apply, FinitePlace.coe_apply]
  have hwd : w (d : 𝓞 F) = 1 :=
    le_antisymm (hle d) (not_lt.mp fun h ↦ d.prop (mem_primeOfLiesOver.mpr h))
  calc w x = w (x * algebraMap (𝓞 F) F d) := by
        rw [map_mul, ← RingOfIntegers.coe_eq_algebraMap, hwd, mul_one]
    _ < 1 := by rw [hnd]; exact mem_primeOfLiesOver.mp hn

section RootOfFinitePlace

variable (K) (𝔓 : HeightOneSpectrum (𝓞 F))

/-- The product `e * f` of the ramification index and the inertia degree of `𝔓` over its
contraction to `𝓞 K` is positive. -/
private theorem ramificationIdx_mul_inertiaDeg_pos :
    0 < 𝔓.asIdeal.ramificationIdx (𝓞 K) * 𝔓.asIdeal.inertiaDeg (𝓞 K) :=
  mul_pos (𝔓.asIdeal.ramificationIdx_pos (𝓞 K)) (𝔓.asIdeal.inertiaDeg_pos (𝓞 K))

end RootOfFinitePlace

/-- An absolute value lying over `FinitePlace.mk 𝔭` is the root `FinitePlace.mk 𝔓 ^ (e * f)⁻¹` of
the finite place of its prime `𝔓`. -/
theorem relativeAbsValue_primeOfLiesOver [w.LiesOver (FinitePlace.mk 𝔭).val] :
    (FinitePlace.mk (primeOfLiesOver 𝔭 w)).relativeAbsValue K = w := by
  have : (FinitePlace.mk (primeOfLiesOver 𝔭 w)).LiesOver (FinitePlace.mk 𝔭) :=
    (FinitePlace.mk_liesOver_mk_iff _ _).mpr liesOver_primeOfLiesOver
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔭.ne_bot
  -- Both sides are equivalent, and they agree at the image of a nonzero element of `𝔭`.
  refine ((FinitePlace.isEquiv_relativeAbsValue _).symm.trans
    isEquiv_primeOfLiesOver).eq_of_apply_eq
    (x := algebraMap K F a) (by simpa using ha0) ?_ ?_
  · rw [FinitePlace.relativeAbsValue_algebraMap (FinitePlace.mk (primeOfLiesOver 𝔭 w))
      (FinitePlace.mk 𝔭), FinitePlace.mk_apply]
    exact ((FinitePlace.norm_lt_one_iff_mem K 𝔭 a).mpr ha).ne
  · rw [FinitePlace.relativeAbsValue_algebraMap (FinitePlace.mk (primeOfLiesOver 𝔭 w))
      (FinitePlace.mk 𝔭),
      LiesOver.apply_algebraMap (FinitePlace.mk 𝔭).val,
      FinitePlace.coe_apply]

/-- **Absolute values over a finite place.** Let `F / K` be a finite extension of number fields.
An absolute value `w` of `F` lying over the finite place `FinitePlace.mk 𝔭` of `K` is
`y ↦ FinitePlace.mk 𝔓 y ^ (e * f)⁻¹` for a unique prime `𝔓` of `𝓞 F` over `𝔭`, where `e` and `f`
are the ramification index and the inertia degree of `𝔓` over `𝔭`. -/
theorem existsUnique_finitePlace_rpow_inv_eq_of_liesOver [w.LiesOver (FinitePlace.mk 𝔭).val] :
    ∃! 𝔓 : HeightOneSpectrum (𝓞 F), 𝔓.asIdeal.LiesOver 𝔭.asIdeal ∧ ∀ y, w y =
      FinitePlace.mk 𝔓 y ^
        ((𝔓.asIdeal.ramificationIdx (𝓞 K) : ℝ) * 𝔓.asIdeal.inertiaDeg (𝓞 K))⁻¹ := by
  refine ⟨primeOfLiesOver 𝔭 w, ⟨liesOver_primeOfLiesOver, fun y ↦ ?_⟩, ?_⟩
  · simpa only [FinitePlace.relativeAbsValue_apply, FinitePlace.localDegree_def,
      FinitePlace.maximalIdeal_mk, Nat.cast_mul] using
      congrArg (fun f : AbsoluteValue F ℝ ↦ f y)
        (relativeAbsValue_primeOfLiesOver (𝔭 := 𝔭) (w := w)).symm
  rintro 𝔔 ⟨-, h𝔔⟩
  have hw : (FinitePlace.mk 𝔔).relativeAbsValue K = w := by
    ext y
    simpa only [FinitePlace.relativeAbsValue_apply, FinitePlace.localDegree_def,
      FinitePlace.maximalIdeal_mk, Nat.cast_mul] using (h𝔔 y).symm
  apply FinitePlace.mk_eq_iff.mp
  exact FinitePlace.relativeAbsValue_injective
    (hw.trans relativeAbsValue_primeOfLiesOver.symm)

/-- **Absolute values over a finite place.** Let `F / K` be a finite extension of number fields.
An absolute value `w` of `F` lies over the finite place `FinitePlace.mk 𝔭` of `K` if and only if it
is `y ↦ FinitePlace.mk 𝔓 y ^ (e * f)⁻¹` for a prime `𝔓` of `𝓞 F` over `𝔭`, where `e` and `f` are
the ramification index and the inertia degree of `𝔓` over `𝔭`. -/
theorem liesOver_finitePlace_mk_iff :
    w.LiesOver (FinitePlace.mk 𝔭).val ↔ ∃ 𝔓 : HeightOneSpectrum (𝓞 F),
      𝔓.asIdeal.LiesOver 𝔭.asIdeal ∧ ∀ y, w y = FinitePlace.mk 𝔓 y ^
        ((𝔓.asIdeal.ramificationIdx (𝓞 K) : ℝ) * 𝔓.asIdeal.inertiaDeg (𝓞 K))⁻¹ := by
  refine ⟨fun _ ↦ existsUnique_finitePlace_rpow_inv_eq_of_liesOver.exists, ?_⟩
  rintro ⟨𝔓, h𝔓, hw⟩
  obtain rfl : (FinitePlace.mk 𝔓).relativeAbsValue K = w := by
    ext y
    simpa only [FinitePlace.relativeAbsValue_apply, FinitePlace.localDegree_def,
      FinitePlace.maximalIdeal_mk, Nat.cast_mul] using (hw y).symm
  have : (FinitePlace.mk 𝔓).LiesOver (FinitePlace.mk 𝔭) :=
    (FinitePlace.mk_liesOver_mk_iff _ _).mpr h𝔓
  infer_instance

/-- The integers at which an absolute value lying over `FinitePlace.mk 𝔭` is less than `1` form a
prime of `𝓞 F` lying over `𝔭`. -/
theorem exists_liesOver_forall_mem_iff_apply_lt_one [w.LiesOver (FinitePlace.mk 𝔭).val] :
    ∃ 𝔓 : HeightOneSpectrum (𝓞 F), 𝔓.asIdeal.LiesOver 𝔭.asIdeal ∧
      ∀ y : 𝓞 F, y ∈ 𝔓.asIdeal ↔ w y < 1 :=
  ⟨primeOfLiesOver 𝔭 w, liesOver_primeOfLiesOver, fun _ ↦ mem_primeOfLiesOver⟩

/-- An absolute value lying over `FinitePlace.mk 𝔭` is determined by the integers at which it is
less than `1`. -/
theorem eq_of_liesOver_of_forall_apply_lt_one_iff {w' : AbsoluteValue F ℝ}
    [w.LiesOver (FinitePlace.mk 𝔭).val] [w'.LiesOver (FinitePlace.mk 𝔭).val]
    (h : ∀ y : 𝓞 F, w y < 1 ↔ w' y < 1) : w = w' := by
  have : primeOfLiesOver 𝔭 w = primeOfLiesOver 𝔭 w' :=
    HeightOneSpectrum.ext (Ideal.ext fun y ↦ by rw [mem_primeOfLiesOver, mem_primeOfLiesOver, h])
  rw [← relativeAbsValue_primeOfLiesOver (𝔭 := 𝔭) (w := w),
    ← relativeAbsValue_primeOfLiesOver (𝔭 := 𝔭) (w := w'), this]

variable (w) in
/-- **Absolute values over a finite place.** Let `F / K` be a finite extension of number fields.
An absolute value `w` of `F` lying over a finite place `v` of `K` is `y ↦ FinitePlace.mk 𝔓 y ^ t`
for a prime `𝔓` of `𝓞 F` and an exponent `0 < t ≤ 1`, namely `t = (e * f)⁻¹` as in
`NumberField.existsUnique_finitePlace_rpow_inv_eq_of_liesOver`. -/
theorem exists_finitePlace_rpow_inv_eq_of_liesOver (v : FinitePlace K) [w.LiesOver v.val] :
    ∃ (𝔓 : HeightOneSpectrum (𝓞 F)) (t : ℝ), 0 < t ∧ t ≤ 1 ∧
      ∀ y, w y = FinitePlace.mk 𝔓 y ^ t := by
  obtain ⟨𝔭, rfl⟩ : ∃ 𝔭, FinitePlace.mk 𝔭 = v := ⟨_, v.mk_maximalIdeal⟩
  obtain ⟨𝔓, -, hw⟩ := (existsUnique_finitePlace_rpow_inv_eq_of_liesOver (𝔭 := 𝔭) (w := w)).exists
  have h : (1 : ℝ) ≤ 𝔓.asIdeal.ramificationIdx (𝓞 K) * 𝔓.asIdeal.inertiaDeg (𝓞 K) := by
    exact_mod_cast ramificationIdx_mul_inertiaDeg_pos K 𝔓
  exact ⟨𝔓, _, inv_pos.mpr (one_pos.trans_le h), inv_le_one_of_one_le₀ h, hw⟩

/-- Absolute values over distinct finite places are roots of distinct finite places of the
extension. The exponents are positive and at most `1`. This permits comparing products of local
factors without counting an extension place twice. -/
theorem exists_injective_finitePlace_rpow_eq_of_liesOver
    (S : Set (FinitePlace K)) (w : S → AbsoluteValue F ℝ)
    (hw : ∀ v, (w v).LiesOver v.val.val) :
    ∃ (V : S → FinitePlace F) (t : S → ℝ), Function.Injective V ∧
      ∀ v, 0 < t v ∧ t v ≤ 1 ∧ ∀ x, w v x = V v x ^ t v := by
  classical
  have hclass (v : S) := by
    have hmk : (FinitePlace.mk v.val.maximalIdeal).val = v.val.val :=
      congrArg Subtype.val v.val.mk_maximalIdeal
    let : (w v).LiesOver (FinitePlace.mk v.val.maximalIdeal).val := hmk ▸ hw v
    exact (existsUnique_finitePlace_rpow_inv_eq_of_liesOver
      (𝔭 := v.val.maximalIdeal) (w := w v)).exists
  choose P hP hroot using hclass
  have hinj : Function.Injective (fun v ↦ FinitePlace.mk (P v)) := by
    intro v u h
    apply Subtype.ext
    apply FinitePlace.maximalIdeal_injective
    apply HeightOneSpectrum.ext
    let := hP v
    let := hP u
    have hprime : P v = P u := FinitePlace.mk_eq_iff.mp h
    rw [Ideal.over_def (P v).asIdeal v.val.maximalIdeal.asIdeal,
      Ideal.over_def (P u).asIdeal u.val.maximalIdeal.asIdeal, hprime]
  have ht (v : S) : (1 : ℝ) ≤
      (P v).asIdeal.ramificationIdx (𝓞 K) * (P v).asIdeal.inertiaDeg (𝓞 K) := by
    exact_mod_cast ramificationIdx_mul_inertiaDeg_pos K (P v)
  exact ⟨fun v ↦ FinitePlace.mk (P v), _, hinj, fun v ↦
    ⟨inv_pos.mpr (one_pos.trans_le (ht v)), inv_le_one_of_one_le₀ (ht v), hroot v⟩⟩

variable (F 𝔭)

/-- A finite extension of number fields has only finitely many absolute values lying over a given
finite place of the base. -/
theorem finite_setOf_liesOver_finitePlace_mk :
    {w : AbsoluteValue F ℝ | w.LiesOver (FinitePlace.mk 𝔭).val}.Finite := by
  refine (Set.finite_range fun 𝔓 : {𝔓 : HeightOneSpectrum (𝓞 F) // 𝔓.asIdeal.LiesOver 𝔭.asIdeal} ↦
    (FinitePlace.mk 𝔓.val).relativeAbsValue K).subset fun w (hw : w.LiesOver _) ↦ ?_
  obtain ⟨𝔓, h𝔓, hw⟩ := liesOver_finitePlace_mk_iff.mp hw
  exact ⟨⟨𝔓, h𝔓⟩, ext fun y ↦ by
    simpa only [FinitePlace.relativeAbsValue_apply, FinitePlace.localDegree_def,
      FinitePlace.maximalIdeal_mk, Nat.cast_mul] using (hw y).symm⟩

/-- Every finite place of the base has an absolute value of a finite extension of number fields
lying over it. -/
theorem nonempty_setOf_liesOver_finitePlace_mk :
    {w : AbsoluteValue F ℝ | w.LiesOver (FinitePlace.mk 𝔭).val}.Nonempty := by
  obtain ⟨𝔓, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 F) 𝔭
  have : (FinitePlace.mk 𝔓).LiesOver (FinitePlace.mk (𝔓.under (𝓞 K))) :=
    (FinitePlace.mk_liesOver_mk_iff _ _).mpr inferInstance
  exact ⟨(FinitePlace.mk 𝔓).relativeAbsValue K, inferInstance⟩

/-- A finite extension of number fields `F / K` has only finitely many absolute values lying over a
given finite place `v` of `K`. -/
theorem finite_setOf_liesOver_finitePlace (v : FinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.val}.Finite := by
  have hv : (FinitePlace.mk v.maximalIdeal).val = v.val :=
    congrArg Subtype.val v.mk_maximalIdeal
  simpa only [hv] using finite_setOf_liesOver_finitePlace_mk F v.maximalIdeal

/-- Every finite place `v` of `K` has an absolute value of a finite extension of number fields
`F / K` lying over it. -/
theorem nonempty_setOf_liesOver_finitePlace (v : FinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.val}.Nonempty := by
  have hv : (FinitePlace.mk v.maximalIdeal).val = v.val :=
    congrArg Subtype.val v.mk_maximalIdeal
  simpa only [hv] using nonempty_setOf_liesOver_finitePlace_mk F v.maximalIdeal

end NumberField
