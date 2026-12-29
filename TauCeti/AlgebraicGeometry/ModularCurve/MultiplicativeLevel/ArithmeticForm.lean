/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.TateCurve
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.WeakArithmeticForm
import TauCeti.Algebra.TensorProduct.CommonOverfield
import TauCeti.RingTheory.PowerSeries.Basic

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
Integral modular forms are arithmetic modular forms, and those without constant term in their
`q`-expansion, such as `Δ`, are arithmetic cusp forms.

If a field `L` over `K` contains a primitive `N`-th root of unity `ζ`, it is enough to test the
condition over `L⸨X⸩` and at the parameters `ζ ^ d X ^ c`, for the bottom rows `(c, d)` of matrices
in `SL₂(ℤ)` (`TauCeti.IsWeakArithmeticForm.isArithmeticForm_iff`,
`TauCeti.IsWeakArithmeticForm.isArithmeticCuspForm_iff`).

The condition also bounds the expansion at the Tate curve with parameter `q` itself and the
canonical marking `μ_N ⊆ 𝔾_m`, over fields which contain a primitive `N`-th root of unity
(`TauCeti.IsArithmeticForm.zero_le_orderTop_canonicalTateMarkedCurveOfRoot`,
`TauCeti.IsArithmeticCuspForm.zero_lt_orderTop_canonicalTateMarkedCurveOfRoot`): under `q = X ^ N`
it becomes the one at the cusp of the identity matrix.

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

section LaurentSeries

variable {R L L' : Type u} [CommRing R] [CommRing L] [Algebra R L] [CommRing L'] [Algebra R L']
  {N : ℕ} [NeZero N] {k : ℤ} {f : ∀ A : CommAlgCat.{u} R, MuMarkedWeierstrassCurve A N → A}

/-- The values of `a • f` over `L⸨X⸩` are those of `f`, with all coefficients multiplied by `a`. The
scalar action on the left is given by the algebra structure of `L⸨X⸩`, the one on the right is
coefficientwise. -/
theorem smul_apply_laurentSeries (a : R) (X : MuMarkedWeierstrassCurve L⸨X⸩ N) :
    (a • f) (.of R L⸨X⸩) X = a • (f (.of R L⸨X⸩) X : L⸨X⸩) := by
  have h (A : CommAlgCat.{u} R) (Y : MuMarkedWeierstrassCurve A N) :
      (a • f) A Y = algebraMap R A a * f A Y := by
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def]
  rw [h, laurentSeries_algebraMap_mul_eq_smul]

/-- **Extension of the coefficients.** A homomorphism `σ : L → L'` of `R`-algebras carries the value
of a weak form at a marked curve over `L⸨X⸩` to its value at the base change of the curve to
`L'⸨X⸩`. -/
theorem IsWeakArithmeticForm.apply_map_mapRingHom (hf : IsWeakArithmeticForm k f) (σ : L →ₐ[R] L')
    (X : MuMarkedWeierstrassCurve L⸨X⸩ N) :
    f (.of R L'⸨X⸩) (X.map (HahnSeries.mapRingHom (σ : L →+* L'))) =
      HahnSeries.mapRingHom (σ : L →+* L') (f (.of R L⸨X⸩) X) :=
  hf.apply_map_of_comp_algebraMap _ (RingHom.ext fun a ↦ by simp [algebraMap_eq_C_comp]) X

end LaurentSeries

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

omit [NeZero (N : K)] in
/-- Scalars do not lower the order of a Laurent series. -/
private theorem orderTop_apply_le_orderTop_smul_apply {L : Type u} [Field L] [Algebra K L] (a : K)
    (f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A)
    (X : MuMarkedWeierstrassCurve L⸨X⸩ N) :
    HahnSeries.orderTop (f (.of K L⸨X⸩) X) ≤ HahnSeries.orderTop ((a • f) (.of K L⸨X⸩) X) := by
  rw [smul_apply_laurentSeries]
  exact HahnSeries.orderTop_le_orderTop_smul a _

/-- The zero rule is an arithmetic modular form of every weight. -/
theorem IsArithmeticForm.zero : IsArithmeticForm (K := K) (N := N) k 0 where
  toIsWeakArithmeticForm := .zero
  zero_le_orderTop _ _ _ _ _ _ _ := by simp

/-- The sum of arithmetic modular forms of the same weight. -/
theorem IsArithmeticForm.add (hf : IsArithmeticForm k f) (hg : IsArithmeticForm k g) :
    IsArithmeticForm k (f + g) where
  toIsWeakArithmeticForm := hf.toIsWeakArithmeticForm.add hg.toIsWeakArithmeticForm
  zero_le_orderTop L _ _ _ hξ u hu :=
    (le_min (hf.zero_le_orderTop L hξ u hu) (hg.zero_le_orderTop L hξ u hu)).trans
      HahnSeries.min_orderTop_le_orderTop_add

/-- A scalar multiple of an arithmetic modular form. -/
theorem IsArithmeticForm.smul (hf : IsArithmeticForm k f) (a : K) : IsArithmeticForm k (a • f) where
  toIsWeakArithmeticForm := hf.toIsWeakArithmeticForm.smul a
  zero_le_orderTop L _ _ _ hξ u hu :=
    (hf.zero_le_orderTop L hξ u hu).trans (orderTop_apply_le_orderTop_smul_apply a f _)

/-- The zero rule is an arithmetic cusp form of every weight. -/
theorem IsArithmeticCuspForm.zero : IsArithmeticCuspForm (K := K) (N := N) k 0 where
  toIsWeakArithmeticForm := .zero
  zero_lt_orderTop _ _ _ _ _ _ _ := by simp

/-- The sum of arithmetic cusp forms of the same weight. -/
theorem IsArithmeticCuspForm.add (hf : IsArithmeticCuspForm k f) (hg : IsArithmeticCuspForm k g) :
    IsArithmeticCuspForm k (f + g) where
  toIsWeakArithmeticForm := hf.toIsWeakArithmeticForm.add hg.toIsWeakArithmeticForm
  zero_lt_orderTop L _ _ _ hξ u hu :=
    (lt_min (hf.zero_lt_orderTop L hξ u hu) (hg.zero_lt_orderTop L hξ u hu)).trans_le
      HahnSeries.min_orderTop_le_orderTop_add

/-- A scalar multiple of an arithmetic cusp form. -/
theorem IsArithmeticCuspForm.smul (hf : IsArithmeticCuspForm k f) (a : K) :
    IsArithmeticCuspForm k (a • f) where
  toIsWeakArithmeticForm := hf.toIsWeakArithmeticForm.smul a
  zero_lt_orderTop L _ _ _ hξ u hu :=
    (hf.zero_lt_orderTop L hξ u hu).trans_le (orderTop_apply_le_orderTop_smul_apply a f _)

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

variable (K N) in
/-- The `K`-module of arithmetic modular forms of weight `k`. -/
def arithmeticForms (k : ℤ) :
    Submodule K (∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) where
  carrier := {f | IsArithmeticForm k f}
  add_mem' hf hg := hf.add hg
  zero_mem' := .zero
  smul_mem' a _ hf := hf.smul a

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
  add_mem' hf hg := hf.add hg
  zero_mem' := .zero
  smul_mem' a _ hf := hf.smul a

@[simp]
theorem mem_arithmeticCuspForms : f ∈ arithmeticCuspForms K N k ↔ IsArithmeticCuspForm k f :=
  Iff.rfl

/-- Arithmetic cusp forms form a submodule of the arithmetic modular forms. -/
theorem arithmeticCuspForms_le_arithmeticForms :
    arithmeticCuspForms K N k ≤ arithmeticForms K N k := fun _ hf ↦ hf.isArithmeticForm

/-! ### The criterion at the cusps -/

omit [NeZero (N : K)] in
/-- If a field `E` over `K` contains a primitive `N`-th root of unity `ζ`, every Tate expansion of a
weak form over an extension `L` of `E` is obtained by extending the coefficients of one over `E`
with parameter `ζ ^ d X ^ c`, for the bottom row `(c, d)` of some matrix in `SL₂(ℤ)`. -/
theorem IsWeakArithmeticForm.exists_apply_tateMarkedCurve_eq_mapRingHom
    (hf : IsWeakArithmeticForm k f) {E L : Type u} [Field E] [Algebra K E] [Field L] [Algebra K L]
    (σ : E →ₐ[K] L) {ζ : E} (hζ : IsPrimitiveRoot ζ N)
    {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X}
    (hξ : IsPrimitiveSection ξ) {u : L⸨X⸩ˣ}
    (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N) :
    ∃ γ : SL(2, ℤ), f (.of K L⸨X⸩) (tateMarkedCurve hξ N u hu) =
      HahnSeries.mapRingHom (σ : E →+* L) (f (.of K E⸨X⸩) (cuspTateMarkedCurve hζ γ)) := by
  obtain ⟨γ, he⟩ := exists_tateMarkedCurve_eq_map (σ : E →+* L) hζ hξ hu
  exact ⟨γ, he ▸ hf.apply_map_mapRingHom σ _⟩

omit [NeZero (N : K)] in
/-- **Comparison of splitting fields.** Let `E` be a field over `K`
which contains a primitive `N`-th root of unity `ζ`. Over every field `L` over `K`, the order of a
Tate expansion of a weak form is that of one over `E` with parameter `ζ ^ d X ^ c`, for the bottom
row `(c, d)` of some matrix in `SL₂(ℤ)`. -/
theorem IsWeakArithmeticForm.exists_orderTop_apply_tateMarkedCurve_eq
    (hf : IsWeakArithmeticForm k f) {E : Type u} [Field E] [Algebra K E] {ζ : E}
    (hζ : IsPrimitiveRoot ζ N) (L : Type u) [Field L] [Algebra K L]
    {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X}
    (hξ : IsPrimitiveSection ξ) {u : L⸨X⸩ˣ}
    (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N) :
    ∃ γ : SL(2, ℤ), HahnSeries.orderTop (f (.of K L⸨X⸩) (tateMarkedCurve hξ N u hu)) =
      HahnSeries.orderTop (f (.of K E⸨X⸩) (cuspTateMarkedCurve hζ γ)) := by
  -- compare both expansions over a common extension `Ω` of `E` and `L`
  let Ω := Algebra.TensorProduct.commonOverfield K E L
  let φ := HahnSeries.mapRingHom (Γ := ℤ) (Ω.right : L →+* Ω.Ω)
  obtain ⟨γ, he⟩ := hf.exists_apply_tateMarkedCurve_eq_mapRingHom (IsScalarTower.toAlgHom K E Ω.Ω)
    hζ (hξ.pullback (Spec.map (CommRingCat.ofHom φ)))
    ((orderOf_mk_tateParameter_map φ φ.injective (by simp [φ]) u).trans hu)
  refine ⟨γ, ?_⟩
  rw [← map_tateMarkedCurve hξ N hu _ _ rfl, hf.apply_map_mapRingHom] at he
  simpa only [HahnSeries.orderTop_mapRingHom_of_injective _ (RingHom.injective _)] using
    congrArg HahnSeries.orderTop he

/-- **The criterion at the cusps for modular forms.** Let `L` be a field over `K` which contains a
primitive `N`-th root of unity `ζ`. A weak form is an arithmetic modular form exactly when its Tate
expansions over `L` with parameters `ζ ^ d X ^ c`, for the bottom rows `(c, d)` of matrices in
`SL₂(ℤ)`, have no negative powers of `X`. -/
theorem IsWeakArithmeticForm.isArithmeticForm_iff (hf : IsWeakArithmeticForm k f) {L : Type u}
    [Field L] [Algebra K L] {ζ : L} (hζ : IsPrimitiveRoot ζ N) : IsArithmeticForm k f ↔
      ∀ γ : SL(2, ℤ), 0 ≤ HahnSeries.orderTop (f (.of K L⸨X⸩) (cuspTateMarkedCurve hζ γ)) := by
  refine ⟨fun h γ ↦ cuspTateMarkedCurve_def hζ γ ▸ h.zero_le_orderTop L _ _ _,
    fun h ↦ ⟨hf, fun E _ _ _ hξ u hu ↦ ?_⟩⟩
  obtain ⟨γ, he⟩ := hf.exists_orderTop_apply_tateMarkedCurve_eq hζ E hξ hu
  exact he ▸ h γ

/-- **The criterion at the cusps for cusp forms.** Let `L` be a field over `K` which contains a
primitive `N`-th root of unity `ζ`. A weak form is an arithmetic cusp form exactly when its Tate
expansions over `L` with parameters `ζ ^ d X ^ c`, for the bottom rows `(c, d)` of matrices in
`SL₂(ℤ)`, have only positive powers of `X`. -/
theorem IsWeakArithmeticForm.isArithmeticCuspForm_iff (hf : IsWeakArithmeticForm k f) {L : Type u}
    [Field L] [Algebra K L] {ζ : L} (hζ : IsPrimitiveRoot ζ N) : IsArithmeticCuspForm k f ↔
      ∀ γ : SL(2, ℤ), 0 < HahnSeries.orderTop (f (.of K L⸨X⸩) (cuspTateMarkedCurve hζ γ)) := by
  refine ⟨fun h γ ↦ cuspTateMarkedCurve_def hζ γ ▸ h.zero_lt_orderTop L _ _ _,
    fun h ↦ ⟨hf, fun E _ _ _ hξ u hu ↦ ?_⟩⟩
  obtain ⟨γ, he⟩ := hf.exists_orderTop_apply_tateMarkedCurve_eq hζ E hξ hu
  exact he ▸ h γ

/-! ### The canonical Tate expansion -/

omit [NeZero (N : K)] in
/-- The value of a weak form at the Tate curve with the canonical marking becomes, under
`X ↦ X ^ N`, its value at the cusp of the identity matrix. -/
theorem IsWeakArithmeticForm.expand_apply_canonicalTateMarkedCurveOfRoot
    (hf : IsWeakArithmeticForm k f) (L : Type u) [Field L] [Algebra K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) :
    _root_.LaurentSeries.expand L N.toPNat' (f (.of K L⸨X⸩) (canonicalTateMarkedCurveOfRoot hζ)) =
      f (.of K L⸨X⸩) (cuspTateMarkedCurve hζ 1) := by
  rw [← map_expand_canonicalTateMarkedCurveOfRoot]
  exact (hf.apply_map (A := .of K L⸨X⸩) (B := .of K L⸨X⸩)
    ((_root_.LaurentSeries.expand L N.toPNat').restrictScalars K) _).symm

/-- The canonical Tate expansion of an arithmetic modular form, its value at the Tate curve with
parameter `q` and the marking `μ_N ⊆ 𝔾_m`, has no negative powers of `q`. -/
theorem IsArithmeticForm.zero_le_orderTop_canonicalTateMarkedCurveOfRoot
    (hf : IsArithmeticForm k f) (L : Type u) [Field L] [Algebra K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) :
    0 ≤ HahnSeries.orderTop (f (.of K L⸨X⸩) (canonicalTateMarkedCurveOfRoot hζ)) := by
  have h := cuspTateMarkedCurve_def hζ 1 ▸ hf.zero_le_orderTop L _ _ _
  rwa [← hf.expand_apply_canonicalTateMarkedCurveOfRoot, _root_.LaurentSeries.orderTop_expand,
    nsmul_nonneg_iff (PNat.ne_zero _)] at h

/-- The canonical Tate expansion of an arithmetic cusp form, its value at the Tate curve with
parameter `q` and the marking `μ_N ⊆ 𝔾_m`, has only positive powers of `q`. -/
theorem IsArithmeticCuspForm.zero_lt_orderTop_canonicalTateMarkedCurveOfRoot
    (hf : IsArithmeticCuspForm k f) (L : Type u) [Field L] [Algebra K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) :
    0 < HahnSeries.orderTop (f (.of K L⸨X⸩) (canonicalTateMarkedCurveOfRoot hζ)) := by
  have h := cuspTateMarkedCurve_def hζ 1 ▸ hf.zero_lt_orderTop L _ _ _
  rwa [← hf.expand_apply_canonicalTateMarkedCurveOfRoot, _root_.LaurentSeries.orderTop_expand,
    nsmul_pos_iff (PNat.ne_zero _)] at h

/-! ### Forms of level one -/

/-- **Integral modular forms are arithmetic modular forms** of the same weight and of every level
`N`. -/
theorem _root_.WeierstrassCurve.IsIntegralModularForm.isArithmeticForm {m : ℕ}
    {p : MvPolynomial Coeff ℤ} (hp : IsIntegralModularForm m p) :
    IsArithmeticForm (K := K) (N := N) m fun _ X ↦ X.curve.specialize p where
  toIsWeakArithmeticForm := hp.isWeakArithmeticForm
  zero_le_orderTop L _ _ _ hξ u hu := by
    rw [specialize_tateMarkedCurve_curve, _root_.LaurentSeries.orderTop_expand]
    exact nsmul_nonneg (PowerSeries.zero_le_orderTop_coe _) _

/-- **Integral modular forms whose `q`-expansion has no constant term in `K` are arithmetic cusp
forms** of the same weight and of every level `N`. -/
theorem _root_.WeierstrassCurve.IsIntegralModularForm.isArithmeticCuspForm {m : ℕ}
    {p : MvPolynomial Coeff ℤ} (hp : IsIntegralModularForm m p)
    (h0 : ((PowerSeries.constantCoeff (tateCurve.specialize p) : ℤ) : K) = 0) :
    IsArithmeticCuspForm (K := K) (N := N) m fun _ X ↦ X.curve.specialize p where
  toIsWeakArithmeticForm := hp.isWeakArithmeticForm
  zero_lt_orderTop L _ _ _ hξ u hu := by
    rw [specialize_tateMarkedCurve_curve, _root_.LaurentSeries.orderTop_expand,
      PNat.toPNat'_coe (NeZero.pos N)]
    refine nsmul_pos (PowerSeries.zero_lt_orderTop_coe_iff.mpr ?_) (NeZero.ne N)
    simpa using congrArg (algebraMap K L) h0

/-- The discriminant is an arithmetic cusp form of weight `12`. -/
theorem isArithmeticCuspForm_Δ :
    IsArithmeticCuspForm (K := K) (N := N) 12 fun _ X ↦ X.curve.Δ := by
  simpa using isIntegralModularForm_Δ.isArithmeticCuspForm (K := K) (N := N) (by simp)

end TauCeti
