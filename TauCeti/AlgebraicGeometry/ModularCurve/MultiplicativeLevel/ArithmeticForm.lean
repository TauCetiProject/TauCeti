/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.TateCurve
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.WeakArithmeticForm

/-!
# Arithmetic modular forms and cusp forms on `Γ₁(N)`

Let `K` be a field in which `N ≥ 1` is invertible. A weak arithmetic modular form
(`TauCeti.IsWeakArithmeticForm`) has a value at each of the marked Tate curves
`TauCeti.tateMarkedCurve`. For the Tate curve with parameter `q = X ^ N` over `L⸨X⸩`, where `L` is
a field containing `K`, these values are the **Tate expansions** of the form: Laurent series in
`X = q ^ (1 / N)`, one for each level structure `ζ ↦ u`, where `ζ` is a primitive `N`-th root of
unity and `u ∈ 𝔾_m / q^ℤ` has order `N`. Every cusp occurs among them.

* An **arithmetic modular form** (`TauCeti.IsArithmeticForm`) is a weak form whose Tate expansions
  have no negative powers of `X`.
* An **arithmetic cusp form** (`TauCeti.IsArithmeticCuspForm`) is one whose Tate expansions have
  only positive powers of `X`.

They form the `K`-modules `TauCeti.arithmeticForms K N k` and `TauCeti.arithmeticCuspForms K N k`.
A product of arithmetic modular forms is one, and it is a cusp form if one of the factors is.
Integral modular forms are arithmetic modular forms, and `Δ` is an arithmetic cusp form.

If `K` contains a primitive `N`-th root of unity `ζ`, it is enough to test the condition over
`K⸨X⸩` and at the parameters `ζ ^ d X ^ c`, for the bottom rows `(c, d)` of matrices in `SL₂(ℤ)`
(`TauCeti.IsWeakArithmeticForm.isArithmeticForm_iff`,
`TauCeti.IsWeakArithmeticForm.isArithmeticCuspForm_iff`).

The definitions assume that `N` is not zero in `K`. Otherwise no field over `K` contains a primitive
`N`-th root of unity, there are no Tate expansions of the above form, and the conditions at the
cusps would hold for every weak form.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry WeierstrassCurve
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme TauCeti.LaurentSeries TauCeti.WeierstrassCurve
open scoped LaurentSeries PowerSeries MatrixGroups

universe u

namespace TauCeti

variable {K : Type u} [Field K] {N : ℕ} [NeZero N] {k l : ℤ}

/-- A weak arithmetic modular form is an **arithmetic modular form** if its Tate expansions, the
values at the Tate curve with parameter `q = X ^ N` over `L⸨X⸩` and all its markings by units `u`
of order `N` modulo `q^ℤ`, have no negative powers of `X`, for every field `L` over `K`. The level
`N` is assumed to be nonzero in `K`, since otherwise there are no such markings. -/
structure IsArithmeticForm [NeZero (N : K)] (k : ℤ)
    (f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) : Prop
    extends IsWeakArithmeticForm k f where
  /-- The Tate expansions have no negative powers. -/
  zero_le_orderTop : ∀ (L : Type u) [Field L] [Algebra K L]
    {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ : IsPrimitiveSection ξ)
    (u : L⸨X⸩ˣ) (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N),
    0 ≤ HahnSeries.orderTop (f (.of K L⸨X⸩) (tateMarkedCurve hξ N u hu))

/-- A weak arithmetic modular form is an **arithmetic cusp form** if its Tate expansions, the
values at the Tate curve with parameter `q = X ^ N` over `L⸨X⸩` and all its markings by units `u`
of order `N` modulo `q^ℤ`, have only positive powers of `X`, for every field `L` over `K`. The level
`N` is assumed to be nonzero in `K`, since otherwise there are no such markings. -/
structure IsArithmeticCuspForm [NeZero (N : K)] (k : ℤ)
    (f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) : Prop
    extends IsWeakArithmeticForm k f where
  /-- The Tate expansions have only positive powers. -/
  zero_lt_orderTop : ∀ (L : Type u) [Field L] [Algebra K L]
    {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ : IsPrimitiveSection ξ)
    (u : L⸨X⸩ˣ) (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N),
    0 < HahnSeries.orderTop (f (.of K L⸨X⸩) (tateMarkedCurve hξ N u hu))

variable [NeZero (N : K)] {f g : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}

/-- Arithmetic cusp forms are arithmetic modular forms. -/
theorem IsArithmeticCuspForm.isArithmeticForm (hf : IsArithmeticCuspForm k f) :
    IsArithmeticForm k f where
  toIsWeakArithmeticForm := hf.toIsWeakArithmeticForm
  zero_le_orderTop L _ _ _ hξ u hu := (hf.zero_lt_orderTop L hξ u hu).le

/-- The constant rule `1` is an arithmetic modular form of weight `0`. -/
theorem IsArithmeticForm.one : IsArithmeticForm (K := K) (N := N) 0 1 where
  toIsWeakArithmeticForm := .one
  zero_le_orderTop _ _ _ _ _ _ _ := HahnSeries.zero_le_orderTop_one

/-- The product of arithmetic modular forms. -/
theorem IsArithmeticForm.mul (hf : IsArithmeticForm k f) (hg : IsArithmeticForm l g) :
    IsArithmeticForm (k + l) (f * g) where
  toIsWeakArithmeticForm := hf.toIsWeakArithmeticForm.mul hg.toIsWeakArithmeticForm
  zero_le_orderTop L _ _ _ hξ u hu :=
    (add_nonneg (hf.zero_le_orderTop L hξ u hu) (hg.zero_le_orderTop L hξ u hu)).trans
      HahnSeries.orderTop_add_le_mul

/-- The product of an arithmetic cusp form and an arithmetic modular form is a cusp form. -/
theorem IsArithmeticCuspForm.mul (hf : IsArithmeticCuspForm k f) (hg : IsArithmeticForm l g) :
    IsArithmeticCuspForm (k + l) (f * g) where
  toIsWeakArithmeticForm := hf.toIsWeakArithmeticForm.mul hg.toIsWeakArithmeticForm
  zero_lt_orderTop L _ _ _ hξ u hu :=
    (add_pos_of_pos_of_nonneg (hf.zero_lt_orderTop L hξ u hu)
      (hg.zero_le_orderTop L hξ u hu)).trans_le HahnSeries.orderTop_add_le_mul

omit [NeZero (N : K)] in
/-- Scalars do not lower the order of a Laurent series. -/
private theorem orderTop_apply_le_orderTop_smul_apply {L : Type u} [Field L] [Algebra K L] (a : K)
    (f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A)
    (X : MuMarkedWeierstrassCurve L⸨X⸩ N) :
    HahnSeries.orderTop (f (.of K L⸨X⸩) X) ≤ HahnSeries.orderTop ((a • f) (.of K L⸨X⸩) X) := by
  have h (A : CommAlgCat.{u} K) (Y : MuMarkedWeierstrassCurve A N) :
      (a • f) A Y = algebraMap K A a * f A Y := by
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def]
  rw [h, laurentSeries_algebraMap_mul_eq_smul]
  exact HahnSeries.orderTop_le_orderTop_smul a _

variable (K N) in
/-- The `K`-module of arithmetic modular forms of weight `k`. -/
def arithmeticForms (k : ℤ) :
    Submodule K (∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) where
  carrier := {f | IsArithmeticForm k f}
  add_mem' hf hg := ⟨hf.toIsWeakArithmeticForm.add hg.toIsWeakArithmeticForm,
    fun L _ _ _ hξ u hu ↦ (le_min (hf.zero_le_orderTop L hξ u hu)
      (hg.zero_le_orderTop L hξ u hu)).trans HahnSeries.min_orderTop_le_orderTop_add⟩
  zero_mem' := ⟨.zero, fun _ _ _ _ _ _ _ ↦ by simp⟩
  smul_mem' a f hf := ⟨hf.toIsWeakArithmeticForm.smul a, fun L _ _ _ hξ u hu ↦
    (hf.zero_le_orderTop L hξ u hu).trans (orderTop_apply_le_orderTop_smul_apply a f _)⟩

@[simp]
theorem mem_arithmeticForms : f ∈ arithmeticForms K N k ↔ IsArithmeticForm k f := Iff.rfl

instance : SetLike.GradedMonoid (arithmeticForms K N) where
  one_mem := .one
  mul_mem _ _ _ _ := .mul

/-- Arithmetic modular forms form a submodule of the weak arithmetic modular forms. -/
theorem arithmeticForms_le_weakArithmeticForms :
    arithmeticForms K N k ≤ weakArithmeticForms K N k := fun _ hf ↦
  mem_weakArithmeticForms.mpr hf.toIsWeakArithmeticForm

variable (K N) in
/-- The `K`-module of arithmetic cusp forms of weight `k`. -/
def arithmeticCuspForms (k : ℤ) :
    Submodule K (∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) where
  carrier := {f | IsArithmeticCuspForm k f}
  add_mem' hf hg := ⟨hf.toIsWeakArithmeticForm.add hg.toIsWeakArithmeticForm,
    fun L _ _ _ hξ u hu ↦ (lt_min (hf.zero_lt_orderTop L hξ u hu)
      (hg.zero_lt_orderTop L hξ u hu)).trans_le HahnSeries.min_orderTop_le_orderTop_add⟩
  zero_mem' := ⟨.zero, fun _ _ _ _ _ _ _ ↦ by simp⟩
  smul_mem' a f hf := ⟨hf.toIsWeakArithmeticForm.smul a, fun L _ _ _ hξ u hu ↦
    (hf.zero_lt_orderTop L hξ u hu).trans_le (orderTop_apply_le_orderTop_smul_apply a f _)⟩

@[simp]
theorem mem_arithmeticCuspForms : f ∈ arithmeticCuspForms K N k ↔ IsArithmeticCuspForm k f :=
  Iff.rfl

/-- Arithmetic cusp forms form a submodule of the arithmetic modular forms. -/
theorem arithmeticCuspForms_le_arithmeticForms :
    arithmeticCuspForms K N k ≤ arithmeticForms K N k := fun _ hf ↦ hf.isArithmeticForm

/-! ### The criterion at the cusps -/

omit [NeZero (N : K)] in
/-- If `K` contains a primitive `N`-th root of unity `ζ`, every Tate expansion of a weak form is
obtained by extending the coefficients of one over `K` with parameter `ζ ^ d X ^ c`, for the bottom
row `(c, d)` of some matrix in `SL₂(ℤ)`. -/
theorem IsWeakArithmeticForm.exists_apply_tateMarkedCurve_eq_mapRingHom
    (hf : IsWeakArithmeticForm k f) {ζ : K} (hζ : IsPrimitiveRoot ζ N) (L : Type u) [Field L]
    [Algebra K L] {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X}
    (hξ : IsPrimitiveSection ξ) {u : L⸨X⸩ˣ}
    (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N) :
    ∃ γ : SL(2, ℤ), f (.of K L⸨X⸩) (tateMarkedCurve hξ N u hu) =
      HahnSeries.mapRingHom (algebraMap K L) (f (.of K K⸨X⸩) (tateMarkedCurve
        (hζ.isPrimitiveSection.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K⸨X⸩)))) N
        _ (orderOf_mk_tateCuspParameter_row hζ γ))) := by
  obtain ⟨γ, he⟩ := exists_tateMarkedCurve_eq_map (algebraMap K L) hζ hξ hu
  let φ : K⸨X⸩ →ₐ[K] L⸨X⸩ :=
    { toRingHom := HahnSeries.mapRingHom (algebraMap K L)
      commutes' := fun a ↦ by simp [algebraMap_eq_C_comp] }
  exact ⟨γ, he ▸ hf.apply_map (A := .of K K⸨X⸩) (B := .of K L⸨X⸩) φ _⟩

/-- **The criterion at the cusps for modular forms.** If `K` contains a primitive `N`-th root of
unity `ζ`, a weak form is an arithmetic modular form exactly when its Tate expansions over `K` with
parameters `ζ ^ d X ^ c`, for the bottom rows `(c, d)` of matrices in `SL₂(ℤ)`, have no negative
powers of `X`. -/
theorem IsWeakArithmeticForm.isArithmeticForm_iff (hf : IsWeakArithmeticForm k f) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) : IsArithmeticForm k f ↔
      ∀ γ : SL(2, ℤ), 0 ≤ HahnSeries.orderTop (f (.of K K⸨X⸩) (tateMarkedCurve
        (hζ.isPrimitiveSection.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K⸨X⸩)))) N
        _ (orderOf_mk_tateCuspParameter_row hζ γ))) := by
  refine ⟨fun h γ ↦ h.zero_le_orderTop K _ _ _, fun h ↦ ⟨hf, fun L _ _ _ hξ u hu ↦ ?_⟩⟩
  obtain ⟨γ, he⟩ := hf.exists_apply_tateMarkedCurve_eq_mapRingHom hζ L hξ hu
  rw [he, HahnSeries.orderTop_mapRingHom_of_injective _ (algebraMap K L).injective]
  exact h γ

/-- **The criterion at the cusps for cusp forms.** If `K` contains a primitive `N`-th root of unity
`ζ`, a weak form is an arithmetic cusp form exactly when its Tate expansions over `K` with
parameters `ζ ^ d X ^ c`, for the bottom rows `(c, d)` of matrices in `SL₂(ℤ)`, have only positive
powers of `X`. -/
theorem IsWeakArithmeticForm.isArithmeticCuspForm_iff (hf : IsWeakArithmeticForm k f) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) : IsArithmeticCuspForm k f ↔
      ∀ γ : SL(2, ℤ), 0 < HahnSeries.orderTop (f (.of K K⸨X⸩) (tateMarkedCurve
        (hζ.isPrimitiveSection.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K⸨X⸩)))) N
        _ (orderOf_mk_tateCuspParameter_row hζ γ))) := by
  refine ⟨fun h γ ↦ h.zero_lt_orderTop K _ _ _, fun h ↦ ⟨hf, fun L _ _ _ hξ u hu ↦ ?_⟩⟩
  obtain ⟨γ, he⟩ := hf.exists_apply_tateMarkedCurve_eq_mapRingHom hζ L hξ hu
  rw [he, HahnSeries.orderTop_mapRingHom_of_injective _ (algebraMap K L).injective]
  exact h γ

/-! ### Forms of level one -/

/-- A polynomial with integral coefficients in the coefficients of the curve has the value
`p(Tate(q))` at the marked Tate curve with `q = X ^ N`. -/
private theorem specialize_tateMarkedCurve_curve {L : Type u} [Field L]
    {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ : IsPrimitiveSection ξ)
    (u : L⸨X⸩ˣ) (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N)
    (p : MvPolynomial Coeff ℤ) : (tateMarkedCurve hξ N u hu).curve.specialize p =
      _root_.LaurentSeries.expand L N.toPNat'
        ((PowerSeries.map (Int.castRingHom L) (tateCurve.specialize p) : L⟦X⟧) : L⸨X⸩) := by
  rw [tateMarkedCurve_curve, tateCurveLaurent_eq_map]
  simp only [specialize_map, RingHom.comp_apply, RingHom.coe_coe]

/-- **Integral modular forms are arithmetic modular forms** of the same weight and of every level
`N`. -/
theorem _root_.WeierstrassCurve.IsIntegralModularForm.isArithmeticForm {m : ℕ}
    {p : MvPolynomial Coeff ℤ} (hp : IsIntegralModularForm m p) :
    IsArithmeticForm (K := K) (N := N) m fun _ X ↦ X.curve.specialize p where
  toIsWeakArithmeticForm := hp.isWeakArithmeticForm
  zero_le_orderTop L _ _ _ hξ u hu := by
    rw [specialize_tateMarkedCurve_curve, _root_.LaurentSeries.orderTop_expand]
    refine nsmul_nonneg (HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ ?_) _
    rw [PowerSeries.coeff_coe, ite_eq_left (by exact_mod_cast hn)]

/-- The discriminant is an arithmetic cusp form of weight `12`. -/
theorem isArithmeticCuspForm_Δ :
    IsArithmeticCuspForm (K := K) (N := N) 12 fun _ X ↦ X.curve.Δ where
  toIsWeakArithmeticForm := isWeakArithmeticForm_Δ
  zero_lt_orderTop L _ _ _ hξ u hu := by
    rw [← specialize_Δ, specialize_tateMarkedCurve_curve, specialize_Δ,
      _root_.LaurentSeries.orderTop_expand, PNat.toPNat'_coe (NeZero.pos N)]
    refine nsmul_pos (lt_of_lt_of_le (b := ((1 : ℤ) : WithTop ℤ)) (by exact_mod_cast one_pos)
      (HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ ?_)) (NeZero.ne N)
    have hn' : n < 1 := by exact_mod_cast hn
    rw [PowerSeries.coeff_coe]
    split_ifs with h0
    · rfl
    · obtain rfl : n = 0 := by omega
      simp

end TauCeti
