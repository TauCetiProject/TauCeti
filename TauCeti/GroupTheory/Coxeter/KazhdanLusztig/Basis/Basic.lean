/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Inversion
import TauCeti.Algebra.Polynomial.Laurent.NegativePart
import TauCeti.LinearAlgebra.Basis.BarInvariant

/-!
# The Kazhdan–Lusztig basis of an Iwahori–Hecke algebra

Let `cs : CoxeterSystem M W` be a Coxeter system and let `H` be its Hecke algebra over
`ℤ[v, v⁻¹]` with the normalized quadratic relation `T_s ^ 2 = (v - v⁻¹) T_s + 1`, with standard
basis `T_w` (`CoxeterMatrix.HeckeAlgebra.basisTw`) and bar involution
`CoxeterMatrix.HeckeAlgebra.bar` over `v ↦ v⁻¹`. In the normalization of Kazhdan and Lusztig,
`T_w` is `q ^ (-ℓ(w) / 2)` times their standard basis element, with `q = v ^ 2`.

The bar map is unitriangular in the basis `T_w`: its coefficients are supported on Bruhat order,
and the coordinate of `bar x` at `y` is the inversion of the coordinate of `x` at `y` as soon as
the coordinates of `x` vanish at all elements strictly above `y` in Bruhat order
(`CoxeterSystem.basisTw_repr_bar_eq_invert`).

**Theorem (Kazhdan–Lusztig).** For every `w : W` there is a unique element `C_w` of `H` which is
fixed by the bar involution and satisfies
`C_w ∈ T_w + Σ_(x < w) v⁻¹ ℤ[v⁻¹] T_x`. This is the element `C'_w` of Kazhdan and Lusztig, who
write its coordinates as `v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2)` with the Kazhdan–Lusztig polynomials
`P(x, w)`; those polynomials are not defined in this file.

Existence, uniqueness, and the fact that the elements `C_w` form a basis of `H`
(`CoxeterSystem.kazhdanLusztigBasis`) are the general statements on bases fixed by a unitriangular
semilinear map (`Module.Basis.barInvariant`), for the Bruhat order. The scalars enter through the
fact that every Laurent polynomial `s` with `invert s = -s` is `p - invert p` for a unique `p` with
only negative exponents (`TauCeti.existsUnique_mem_negativePart_sub_invert_eq`). For example
`C_1 = 1` and `C_s = T_s + v⁻¹` for a simple reflection `s`.

## Main definitions

* `CoxeterSystem.IsKazhdanLusztigElement`: the conditions characterizing `C_w`.
* `CoxeterSystem.kazhdanLusztigBasis`: the Kazhdan–Lusztig basis `C_w`.

## Main results

* `CoxeterSystem.basisTw_repr_bar_eq_invert` and
  `CoxeterSystem.basisTw_repr_bar_eq_zero_of_not_bruhatLE`: unitriangularity of the bar map.
* `CoxeterSystem.IsKazhdanLusztigElement.eq`: the conditions determine at most one element.
* `CoxeterSystem.existsUnique_isKazhdanLusztigElement`: **existence and uniqueness of the
  Kazhdan–Lusztig basis elements.**
* `CoxeterSystem.isKazhdanLusztigElement_kazhdanLusztigBasis`: the basis elements satisfy the
  conditions, and `CoxeterSystem.IsKazhdanLusztigElement.eq_kazhdanLusztigBasis`: any element
  satisfying them is a basis element.
* `CoxeterSystem.kazhdanLusztigBasis_one` and `CoxeterSystem.kazhdanLusztigBasis_simple`: the
  basis elements of the identity and of the simple reflections.
* `CoxeterSystem.basisTw_repr_mul_kazhdanLusztigBasis_simple`: the coordinates of a product
  `x C_s`.

## References

* D. Kazhdan and G. Lusztig, *Representations of Coxeter groups and Hecke algebras*,
  Invent. Math. 53 (1979), 165–184, Theorem 1.1.
* G. Lusztig, *Hecke algebras with unequal parameters*, CRM Monograph Series 18, AMS (2003),
  §5, for the triangular existence argument and for the normalization used here: Theorem 5.2
  gives `c_w ∈ T_w + Σ v⁻¹ ℤ[v⁻¹] T_x` for the relation `(T_s - v)(T_s + v⁻¹) = 0`.
* W. Soergel, *Kazhdan–Lusztig-Polynome und eine Kombinatorik für Kipp-Moduln*,
  Represent. Theory 1 (1997), 37–68, §2, whose normalization `H_x + Σ v ℤ[v] H_y` matches the one
  used here after exchanging `v` and `v⁻¹`.
-/

public section

open LaurentPolynomial CoxeterMatrix.HeckeAlgebra

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The basis `T_w` of the Hecke algebra over `ℤ[v, v⁻¹]` with parameter `v - v⁻¹`. -/
local notation "𝒯" => basisTw (T 1 - T (-1) : ℤ[T;T⁻¹])

/-- The bar involution of the Hecke algebra over `ℤ[v, v⁻¹]` with parameter `v - v⁻¹`, over the
inversion `v ↦ v⁻¹`. -/
local notation "barKL" =>
  bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one

/-! ### Unitriangularity of the bar involution -/

/-- **Top coordinates of the bar map.** If the coordinates of `x` in the basis `T_z` vanish at
every `z` strictly above `y` in Bruhat order, then the coordinate of `bar x` at `y` is the
inversion `v ↦ v⁻¹` of the coordinate of `x` at `y`. -/
theorem basisTw_repr_bar_eq_invert {x : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])} {y : W}
    (hx : ∀ z, cs.BruhatLE y z → z ≠ y → (𝒯 cs).repr x z = 0) :
    (𝒯 cs).repr (barKL x) y = invert ((𝒯 cs).repr x y) := by
  rw [basisTw_repr_bar, Finsupp.sum, Finset.sum_eq_single y]
  · simp [rPolynomial_self, ← two_mul, pow_mul]
  · intro a ha hay
    have hya : ¬cs.BruhatLE y a := fun h ↦ Finsupp.mem_support_iff.mp ha (hx a h hay)
    simp [rPolynomial_eq_zero_iff.mpr hya]
  · intro hy
    simp [Finsupp.notMem_support_iff.mp hy]

/-- **Bruhat support of the bar map.** If the coordinates of `x` in the basis `T_z` vanish
outside the Bruhat interval below `w`, then so do those of `bar x`. -/
theorem basisTw_repr_bar_eq_zero_of_not_bruhatLE {x : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])}
    {w y : W} (hx : ∀ z, ¬cs.BruhatLE z w → (𝒯 cs).repr x z = 0) (hy : ¬cs.BruhatLE y w) :
    (𝒯 cs).repr (barKL x) y = 0 := by
  rw [basisTw_repr_bar, Finsupp.sum]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have haw : cs.BruhatLE a w := by
    by_contra h
    exact Finsupp.mem_support_iff.mp ha (hx a h)
  have hya : ¬cs.BruhatLE y a := fun h ↦ hy (h.trans haw)
  simp [rPolynomial_eq_zero_iff.mpr hya]

/-! ### The defining conditions and uniqueness -/

variable (cs) in
/-- The conditions characterizing the Kazhdan–Lusztig basis element `C_w` of the Hecke algebra
over `ℤ[v, v⁻¹]` with parameter `v - v⁻¹`: the element `C` is fixed by the bar involution, its
coordinate at `T_w` is one, its coordinates vanish outside the Bruhat interval below `w`, and
every other coordinate lies in `v⁻¹ ℤ[v⁻¹]`. -/
structure IsKazhdanLusztigElement (w : W) (C : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) :
    Prop where
  /-- The element is fixed by the bar involution. -/
  bar_eq : barKL C = C
  /-- The coordinate at `T_w` is one. -/
  repr_self : (𝒯 cs).repr C w = 1
  /-- The coordinates vanish outside the Bruhat interval below `w`. -/
  repr_eq_zero_of_not_bruhatLE : ∀ x, ¬cs.BruhatLE x w → (𝒯 cs).repr C x = 0
  /-- Every coordinate other than that at `T_w` lies in `v⁻¹ ℤ[v⁻¹]`. -/
  coeff_repr_eq_zero : ∀ x, x ≠ w → ∀ n : ℤ, 0 ≤ n → ((𝒯 cs).repr C x).coeff n = 0

/-! ### The bar involution as a unitriangular semilinear map -/

/-- The bar involution as a semilinear map over `v ↦ v⁻¹`. -/
private noncomputable def barₛₗ : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])
    →ₛₗ[(invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])] M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹]) where
  toFun := barKL
  map_add' := map_add _
  map_smul' := bar_smul _

@[simp]
private theorem barₛₗ_apply (x : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) :
    barₛₗ x = barKL x := rfl

/-- The bar involution is unitriangular in the basis `T_w`, for the Bruhat order. -/
private theorem barₛₗ_basisTw_sub_mem_span (w : W) :
    letI := cs.bruhatPartialOrder
    barₛₗ (𝒯 cs w) - 𝒯 cs w ∈ Submodule.span ℤ[T;T⁻¹] (𝒯 cs '' {x | id x < id w}) := by
  classical
  -- The rank function is `id`, so `id x < id w` is by definition `x < w` in the Bruhat order.
  refine (𝒯 cs).mem_span_image.2 fun x hx ↦
    cs.bruhatPartialOrder_lt.2 (?_ : cs.BruhatLE x w ∧ x ≠ w)
  have hx' : (𝒯 cs).repr (barKL (𝒯 cs w)) x - Finsupp.single w 1 x ≠ 0 := by
    simpa using hx
  have hxw : x ≠ w := by
    rintro rfl
    refine hx' ?_
    rw [basisTw_repr_bar_eq_invert fun z _ hz ↦ by
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hz], Module.Basis.repr_self]
    simp
  refine ⟨by_contra fun h ↦ hx' ?_, hxw⟩
  rw [basisTw_repr_bar_eq_zero_of_not_bruhatLE (fun z hz ↦ ?_) h, Finsupp.single_eq_of_ne hxw,
    sub_zero]
  rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
  rintro rfl
  exact hz (cs.bruhatLE_refl _)

/-- **Uniqueness of the Kazhdan–Lusztig basis elements**: at most one element satisfies the
defining conditions. -/
theorem IsKazhdanLusztigElement.eq {w : W} {C C' : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])}
    (hC : cs.IsKazhdanLusztigElement w C) (hC' : cs.IsKazhdanLusztigElement w C') : C = C' := by
  let := cs.bruhatPartialOrder
  refine sub_eq_zero.1 <| (𝒯 cs).eq_zero_of_map_eq_self_of_forall_repr_mem id
    (N := (TauCeti.negativePart ℤ : Set ℤ[T;T⁻¹])) barₛₗ_basisTw_sub_mem_span
    (fun p hp h ↦ TauCeti.eq_zero_of_mem_negativePart_of_invert_eq hp (by simpa using h))
    (by rw [map_sub, barₛₗ_apply, barₛₗ_apply, hC.bar_eq, hC'.bar_eq]) fun x ↦ ?_
  rw [map_sub, sub_apply]
  rcases eq_or_ne x w with rfl | hx
  · rw [hC.repr_self, hC'.repr_self, sub_self]
    exact zero_mem _
  · exact sub_mem (TauCeti.mem_negativePart.2 (hC.coeff_repr_eq_zero x hx))
      (TauCeti.mem_negativePart.2 (hC'.coeff_repr_eq_zero x hx))

/-! ### The Kazhdan–Lusztig basis -/

variable (cs) in
/-- **The Kazhdan–Lusztig basis** `C_w` of the Hecke algebra over `ℤ[v, v⁻¹]` with parameter
`v - v⁻¹`: `C_w` is the unique element fixed by the bar involution and lying in
`T_w + Σ_(x < w) v⁻¹ ℤ[v⁻¹] T_x` (`CoxeterSystem.isKazhdanLusztigElement_kazhdanLusztigBasis`,
`CoxeterSystem.IsKazhdanLusztigElement.eq_kazhdanLusztigBasis`). -/
noncomputable def kazhdanLusztigBasis :
    Module.Basis W ℤ[T;T⁻¹] (M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) :=
  letI := cs.bruhatPartialOrder
  haveI := cs.bruhatPartialOrder_wellFoundedLT
  (𝒯 cs).barInvariant id (β := barₛₗ) (N := TauCeti.negativePart ℤ) barₛₗ_basisTw_sub_mem_span
    (fun _ ↦ by rw [barₛₗ_apply, barₛₗ_apply, bar_bar _ involutive_invert]) fun _ hs ↦ by
      simpa using (TauCeti.existsUnique_mem_negativePart_sub_invert_eq
        (.of_ne_zero two_ne_zero) (by simpa using hs)).exists

variable (cs) in
/-- The Kazhdan–Lusztig basis element `C_w` satisfies the Kazhdan–Lusztig conditions. -/
theorem isKazhdanLusztigElement_kazhdanLusztigBasis (w : W) :
    cs.IsKazhdanLusztigElement w (cs.kazhdanLusztigBasis w) := by
  classical
  let := cs.bruhatPartialOrder
  have := cs.bruhatPartialOrder_wellFoundedLT
  have hrepr (x : W) : (𝒯 cs).repr (cs.kazhdanLusztigBasis w) x =
      (𝒯 cs).repr (cs.kazhdanLusztigBasis w - 𝒯 cs w) x + Finsupp.single w 1 x := by simp
  have hlt (x : W) (hx : ¬ (cs.BruhatLE x w ∧ x ≠ w)) :
      (𝒯 cs).repr (cs.kazhdanLusztigBasis w - 𝒯 cs w) x = 0 := by
    by_contra h
    -- `barInvariant_sub_mem_span` gives `id x < id w`, by definition `x < w`.
    exact hx <| cs.bruhatPartialOrder_lt.1 <| (𝒯 cs).mem_span_image.1
      ((𝒯 cs).barInvariant_sub_mem_span id _ _ _ w) (Finsupp.mem_support_iff.2 h)
  refine ⟨(barₛₗ_apply _).symm.trans ((𝒯 cs).map_barInvariant id (β := barₛₗ) _ _ _ w), ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hrepr, hlt w (by simp), Finsupp.single_eq_same, zero_add]
  · rw [hrepr, hlt x fun h ↦ hx h.1, Finsupp.single_eq_of_ne, zero_add]
    rintro rfl
    exact hx (cs.bruhatLE_refl _)
  · rw [hrepr, Finsupp.single_eq_of_ne hx, add_zero]
    exact TauCeti.mem_negativePart.1 ((𝒯 cs).repr_barInvariant_sub_mem id _ _ _ w x)

/-- **Existence of the Kazhdan–Lusztig basis elements.** -/
theorem exists_isKazhdanLusztigElement (w : W) :
    ∃ C, cs.IsKazhdanLusztigElement w C :=
  ⟨_, cs.isKazhdanLusztigElement_kazhdanLusztigBasis w⟩

/-- **Theorem of Kazhdan and Lusztig**: for every `w`, exactly one element of the Hecke algebra
is fixed by the bar involution and lies in `T_w + Σ_(x < w) v⁻¹ ℤ[v⁻¹] T_x`. -/
theorem existsUnique_isKazhdanLusztigElement (w : W) :
    ∃! C, cs.IsKazhdanLusztigElement w C :=
  (exists_isKazhdanLusztigElement w).elim fun C hC ↦ ⟨C, hC, fun _ hC' ↦ hC'.eq hC⟩

/-- An element satisfying the Kazhdan–Lusztig conditions for `w` is the basis element `C_w`. -/
theorem IsKazhdanLusztigElement.eq_kazhdanLusztigBasis {w : W}
    {C : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])} (hC : cs.IsKazhdanLusztigElement w C) :
    C = cs.kazhdanLusztigBasis w :=
  hC.eq (cs.isKazhdanLusztigElement_kazhdanLusztigBasis w)

/-- An element is the Kazhdan–Lusztig basis element `C_w` exactly when it satisfies the
Kazhdan–Lusztig conditions for `w`. -/
theorem isKazhdanLusztigElement_iff_eq_kazhdanLusztigBasis {w : W}
    {C : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])} :
    cs.IsKazhdanLusztigElement w C ↔ C = cs.kazhdanLusztigBasis w :=
  ⟨IsKazhdanLusztigElement.eq_kazhdanLusztigBasis,
    fun h ↦ h ▸ cs.isKazhdanLusztigElement_kazhdanLusztigBasis w⟩

/-- The Kazhdan–Lusztig basis elements are fixed by the bar involution. -/
@[simp]
theorem bar_kazhdanLusztigBasis (w : W) :
    barKL (cs.kazhdanLusztigBasis w) = cs.kazhdanLusztigBasis w :=
  (cs.isKazhdanLusztigElement_kazhdanLusztigBasis w).bar_eq

/-- The coordinate of `C_w` at `T_w` is one. -/
@[simp]
theorem basisTw_repr_kazhdanLusztigBasis_self (w : W) :
    (𝒯 cs).repr (cs.kazhdanLusztigBasis w) w = 1 :=
  (cs.isKazhdanLusztigElement_kazhdanLusztigBasis w).repr_self

/-- The coordinates of `C_w` vanish outside the Bruhat interval below `w`. -/
theorem basisTw_repr_kazhdanLusztigBasis_eq_zero_of_not_bruhatLE {w x : W} (h : ¬cs.BruhatLE x w) :
    (𝒯 cs).repr (cs.kazhdanLusztigBasis w) x = 0 :=
  (cs.isKazhdanLusztigElement_kazhdanLusztigBasis w).repr_eq_zero_of_not_bruhatLE x h

/-- The coordinates of `C_w` at `T_x` with `x ≠ w` lie in `v⁻¹ ℤ[v⁻¹]`. -/
theorem coeff_basisTw_repr_kazhdanLusztigBasis_eq_zero_of_ne {w x : W} (h : x ≠ w) {n : ℤ}
    (hn : 0 ≤ n) :
    ((𝒯 cs).repr (cs.kazhdanLusztigBasis w) x).coeff n = 0 :=
  (cs.isKazhdanLusztigElement_kazhdanLusztigBasis w).coeff_repr_eq_zero x h n hn

/-! ### Examples -/

variable (cs) in
/-- The Kazhdan–Lusztig basis element of the identity is `C_1 = 1`. -/
@[simp]
theorem kazhdanLusztigBasis_one : cs.kazhdanLusztigBasis 1 = 1 := by
  classical
  refine (IsKazhdanLusztigElement.eq_kazhdanLusztigBasis ⟨map_one _, by simp,
    fun x hx ↦ ?_, fun x hx n _ ↦ ?_⟩).symm
  · rw [basisTw_repr_one, Finsupp.single_eq_of_ne fun h ↦ hx (by subst h; exact cs.bruhatLE_refl _)]
  · simp [Finsupp.single_eq_of_ne hx]

/-- The Kazhdan–Lusztig basis element of a simple reflection `s` is `C_s = T_s + v⁻¹`. -/
theorem kazhdanLusztigBasis_simple (i : B) :
    cs.kazhdanLusztigBasis (cs.simple i) = T M (T 1 - T (-1) : ℤ[T;T⁻¹]) i +
      algebraMap ℤ[T;T⁻¹] (M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) (T (-1)) := by
  classical
  have hne : (1 : W) ≠ cs.simple i := fun h ↦ by
    simpa [cs.length_simple] using congrArg cs.length h
  have hrepr (x : W) : (𝒯 cs).repr
      (T M (T 1 - T (-1) : ℤ[T;T⁻¹]) i +
        algebraMap ℤ[T;T⁻¹] (M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) (T (-1))) x =
        Finsupp.single (cs.simple i) 1 x + Finsupp.single 1 (T (-1)) x := by
    simp [Algebra.algebraMap_eq_smul_one]
  refine (IsKazhdanLusztigElement.eq_kazhdanLusztigBasis ⟨?_, ?_, fun x hx ↦ ?_,
    fun x hx n hn ↦ ?_⟩).symm
  · rw [map_add, bar_T, bar_algebraMap]
    simp only [map_sub, RingHom.coe_coe, invert_T, neg_neg]
    abel
  · rw [hrepr, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, add_zero]
  · have hx1 : x ≠ 1 := fun h ↦ hx (h ▸ cs.one_bruhatLE _)
    have hxs : x ≠ cs.simple i := fun h ↦ hx (h ▸ cs.bruhatLE_refl _)
    rw [hrepr, Finsupp.single_eq_of_ne hx1, Finsupp.single_eq_of_ne hxs, add_zero]
  · rw [hrepr, Finsupp.single_eq_of_ne hx, zero_add]
    by_cases hx1 : x = 1
    · subst hx1
      rw [Finsupp.single_eq_same, T_apply, ite_eq_right_iff]
      exact fun h ↦ by omega
    · simp [Finsupp.single_eq_of_ne hx1]


open scoped Classical in
/-- The coordinates of a product `x C_s` with `C_s = T_s + v⁻¹`: the coordinate at `T_u` is
`v` or `v⁻¹` times that of `x` at `T_u`, according as `s` is or is not a right descent of `u`,
plus the coordinate of `x` at `T_(us)`. -/
theorem basisTw_repr_mul_kazhdanLusztigBasis_simple
    (x : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) (i : B) (u : W) :
    (𝒯 cs).repr (x * cs.kazhdanLusztigBasis (cs.simple i)) u =
      (if cs.IsRightDescent u i then T 1 else T (-1)) * (𝒯 cs).repr x u +
        (𝒯 cs).repr x (u * cs.simple i) := by
  rw [kazhdanLusztigBasis_simple, mul_add, ← Algebra.commutes, ← Algebra.smul_def, map_add,
    add_apply, basisTw_repr_mul_T, map_smul, smul_apply, smul_eq_mul]
  split_ifs <;> ring

end CoxeterSystem
