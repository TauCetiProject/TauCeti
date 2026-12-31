/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.FieldTheory.FunctionField.Place.Basic
import Mathlib.RingTheory.HahnSeries.Valuation
import TauCeti.FieldTheory.FunctionField.Place.OfAddValuation
import TauCeti.RingTheory.HahnSeries.Inverse

/-!
# Places from embeddings into Laurent series

A `k`-embedding `φ : F → k⸨X⸩` of an extension field `F / k` restricts the order of a Laurent
series to `F`. When some element of `F` has a Laurent series of order one, the restricted order is
onto `ℤ`, and it is the order function of a place of `F / k`: the centre of the expansion. Its
residue field is `k`, since an integral function agrees to first order with the constant
coefficient of its Laurent series.

More generally, an algebra map `φ : A → k⸨X⸩` from a commutative `k`-algebra, for instance a formal
branch of an affine variety, embeds the fraction field of `A ⧸ ker φ` into `k⸨X⸩`, and so gives a
place of this field.

## Main definitions

* `TauCeti.Place.ofLaurentSeries φ hφ`: the place of `F / k` whose order function is the order of
  the Laurent series `φ f`.

## Main results

* `TauCeti.Place.ord_ofLaurentSeries`: the order of `f` is the order of `φ f`.
* `TauCeti.Place.mem_integers_ofLaurentSeries_iff`: `f` is integral exactly when `φ f` has
  nonnegative order.
* `TauCeti.Place.degree_ofLaurentSeries`: the place has degree one.
* `TauCeti.Place.exists_ord_algebraMap_eq_order`: for an algebra map `φ : A → k⸨X⸩`, the order of
  `φ a` is the order of `a` at a place of the fraction field of `A ⧸ ker φ`.
-/

public section

open scoped LaurentSeries

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The order of the Laurent series `φ f`, as an additive valuation of `f`. -/
private noncomputable def laurentAddVal (φ : F →ₐ[k] k⸨X⸩) : AddValuation F (WithTop ℤ) :=
  (HahnSeries.addVal ℤ k).comap φ.toRingHom

private theorem laurentAddVal_apply (φ : F →ₐ[k] k⸨X⸩) (f : F) :
    laurentAddVal φ f = (φ f).orderTop :=
  HahnSeries.addVal_apply

private theorem laurentAddVal_surjective {φ : F →ₐ[k] k⸨X⸩} (hφ : ∃ t, (φ t).order = 1) :
    Function.Surjective (laurentAddVal φ) := by
  obtain ⟨t, ht⟩ := hφ
  have ht0 : φ t ≠ 0 := by rintro h; simp [h] at ht
  intro n
  induction n with
  | top => exact ⟨0, AddValuation.map_zero _⟩
  | coe n =>
    refine ⟨t ^ n, ?_⟩
    rw [laurentAddVal_apply, map_zpow₀,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (zpow_ne_zero n ht0), HahnSeries.order_zpow, ht,
      smul_eq_mul, mul_one]

private theorem laurentAddVal_algebraMap (φ : F →ₐ[k] k⸨X⸩) (c : k) (hc : c ≠ 0) :
    laurentAddVal φ (algebraMap k F c) = 0 := by
  rw [laurentAddVal_apply, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.orderTop_single hc, WithTop.coe_zero]

/-- **The place of a Laurent expansion.** Let `φ : F → k⸨X⸩` be a `k`-embedding for which some
element of `F` has a Laurent series of order one. The order of the Laurent series `φ f` is the
order function of a place of `F / k` (`TauCeti.Place.ord_ofLaurentSeries`). -/
noncomputable def ofLaurentSeries (φ : F →ₐ[k] k⸨X⸩) (hφ : ∃ t, (φ t).order = 1) : Place k F :=
  ofAddValuation (laurentAddVal φ) (laurentAddVal_surjective hφ) (laurentAddVal_algebraMap φ)

variable (φ : F →ₐ[k] k⸨X⸩) (hφ : ∃ t, (φ t).order = 1)

/-- The order of `f` at the place of a Laurent expansion is the order of its Laurent series. -/
@[simp]
theorem ord_ofLaurentSeries (f : F) : (ofLaurentSeries φ hφ).ord f = (φ f).order := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [← WithTop.coe_inj, ofLaurentSeries, coe_ord_ofAddValuation hf, laurentAddVal_apply,
    HahnSeries.order_eq_orderTop_of_ne_zero ((map_ne_zero φ).mpr hf)]

/-- A function is integral at the place of a Laurent expansion exactly when its Laurent series
has nonnegative order. -/
theorem mem_integers_ofLaurentSeries_iff {f : F} :
    f ∈ (ofLaurentSeries φ hφ).integers ↔ 0 ≤ (φ f).order := by
  rw [mem_integers_iff_ord_nonneg, ord_ofLaurentSeries]

/-- An integral function agrees to first order with the constant coefficient of its Laurent
series. -/
theorem valuation_ofLaurentSeries_sub_lt_one {f : F} (hf : 0 ≤ (φ f).order) :
    (ofLaurentSeries φ hφ).valuation (f - algebraMap k F ((φ f).coeff 0)) < 1 := by
  rcases eq_or_ne (f - algebraMap k F ((φ f).coeff 0)) 0 with h | h
  · simp [h]
  rw [valuation_lt_one_iff_ord_pos _ h, ord_ofLaurentSeries, ← Int.add_one_le_iff,
    HahnSeries.le_order_iff_forall ((map_ne_zero φ).mpr h)]
  intro i hi
  rw [map_sub, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.coeff_sub]
  rcases (Int.lt_add_one_iff.mp hi).lt_or_eq with hi | rfl
  · simp [HahnSeries.coeff_eq_zero_of_lt_order (hi.trans_le hf), hi.ne]
  · simp

/-- **The place of a Laurent expansion over `k` has degree one.** -/
@[simp]
theorem degree_ofLaurentSeries : (ofLaurentSeries φ hφ).degree = 1 :=
  (degree_eq_one_iff_forall_exists_valuation_sub_lt_one _).mpr fun f hf ↦
    ⟨(φ f).coeff 0, valuation_ofLaurentSeries_sub_lt_one φ hφ
      ((mem_integers_ofLaurentSeries_iff φ hφ).mp hf)⟩

/-- **The place of a branch.** Let `φ : A → k⸨X⸩` be an algebra map from a commutative `k`-algebra,
with kernel `I`, for which some element of `A` has a Laurent series of order one. The order of the
Laurent series `φ a` is the order of `a` at a place of the fraction field of `A ⧸ I`. -/
theorem exists_ord_algebraMap_eq_order {A : Type*} [CommRing A] [Algebra k A] [Algebra A F]
    [IsScalarTower k A F] (φ : A →ₐ[k] k⸨X⸩) (hφ : ∃ t, (φ t).order = 1) {I : Ideal A}
    [Algebra (A ⧸ I) F] [IsScalarTower A (A ⧸ I) F] [IsFractionRing (A ⧸ I) F]
    (hI : I = RingHom.ker (φ : A →+* k⸨X⸩)) :
    ∃ P : Place k F, ∀ a, P.ord (algebraMap A F a) = (φ a).order := by
  have : IsScalarTower k (A ⧸ I) F := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k A F, IsScalarTower.algebraMap_apply A (A ⧸ I) F,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ I)]
  let j : (A ⧸ I) →ₐ[k] k⸨X⸩ := Ideal.Quotient.liftₐ I φ fun a ha ↦ by
    rwa [hI, RingHom.mem_ker] at ha
  have hjmk (a : A) : j (Ideal.Quotient.mk I a) = φ a :=
    (Ideal.Quotient.liftₐ_apply I φ _ _).trans (Ideal.Quotient.lift_mk I (φ : A →+* k⸨X⸩) _)
  have hj : Function.Injective j :=
    RingHom.lift_injective_of_ker_le_ideal I (f := (φ : A →+* k⸨X⸩)) _ hI.ge
  let Φ : F →ₐ[k] k⸨X⸩ := IsFractionRing.liftAlgHom hj
  have hΦ (a : A) : Φ (algebraMap A F a) = φ a := by
    simp [Φ, IsScalarTower.algebraMap_apply A (A ⧸ I) F, hjmk]
  obtain ⟨t, ht⟩ := hφ
  exact ⟨ofLaurentSeries Φ ⟨algebraMap A F t, by rw [hΦ, ht]⟩, fun a ↦ by
    rw [ord_ofLaurentSeries, hΦ]⟩

end TauCeti.Place
