/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Inversion
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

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

Uniqueness holds because a bar-invariant element whose coordinates all lie in `v⁻¹ ℤ[v⁻¹]` has
a coordinate of maximal length fixed by `v ↦ v⁻¹`, hence zero. Existence is Lusztig's
triangular construction: starting from `T_w`, the coordinates of the defect `bar C - C` are
removed one length at a time, from the top down. At each step the defect is anti-invariant, so
its top coordinates are antisymmetric Laurent polynomials, and each is cancelled by adding the
negated inversion of its polynomial part
(`LaurentPolynomial.toLaurent_trunc_sub_invert_of_invert_eq_neg`).

Since `C_w` is unitriangular with respect to `T_w` in Bruhat order, the elements `C_w` form a
basis of `H` (`CoxeterSystem.kazhdanLusztigBasis`). For example `C_1 = 1` and
`C_s = T_s + v⁻¹` for a simple reflection `s`.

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

## References

* D. Kazhdan and G. Lusztig, *Representations of Coxeter groups and Hecke algebras*,
  Invent. Math. 53 (1979), 165–184, Theorem 1.1.
* G. Lusztig, *Hecke algebras with unequal parameters*, CRM Monograph Series 18, AMS (2003),
  §5, for the triangular existence argument.
* W. Soergel, *Kazhdan–Lusztig-Polynome und eine Kombinatorik für Kipp-Moduln*,
  Represent. Theory 1 (1997), 37–68, §2, for the normalization `T_w + Σ v⁻¹ ℤ[v⁻¹] T_x`.
-/

public section

open LaurentPolynomial CoxeterMatrix.HeckeAlgebra

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-! ### Unitriangularity of the bar involution -/

/-- **Top coordinates of the bar map.** If the coordinates of `x` in the basis `T_z` vanish at
every `z` strictly above `y` in Bruhat order, then the coordinate of `bar x` at `y` is the
inversion `v ↦ v⁻¹` of the coordinate of `x` at `y`. -/
theorem basisTw_repr_bar_eq_invert {x : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])} {y : W}
    (hx : ∀ z, cs.BruhatLE y z → z ≠ y → (basisTw (T 1 - T (-1)) cs).repr x z = 0) :
    (basisTw (T 1 - T (-1)) cs).repr
        (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one x) y =
      invert ((basisTw (T 1 - T (-1)) cs).repr x y) := by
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
    {w y : W} (hx : ∀ z, ¬cs.BruhatLE z w → (basisTw (T 1 - T (-1)) cs).repr x z = 0)
    (hy : ¬cs.BruhatLE y w) :
    (basisTw (T 1 - T (-1)) cs).repr
        (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one x) y = 0 := by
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
  bar_eq : bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one C = C
  /-- The coordinate at `T_w` is one. -/
  repr_self : (basisTw (T 1 - T (-1)) cs).repr C w = 1
  /-- The coordinates vanish outside the Bruhat interval below `w`. -/
  repr_eq_zero_of_not_bruhatLE : ∀ x, ¬cs.BruhatLE x w → (basisTw (T 1 - T (-1)) cs).repr C x = 0
  /-- Every coordinate other than that at `T_w` lies in `v⁻¹ ℤ[v⁻¹]`. -/
  coeff_repr_eq_zero : ∀ x, x ≠ w → ∀ n : ℤ, 0 ≤ n →
    ((basisTw (T 1 - T (-1)) cs).repr C x).coeff n = 0

namespace IsKazhdanLusztigElement

/-- **Uniqueness of the Kazhdan–Lusztig basis elements**: at most one element satisfies the
defining conditions. -/
theorem eq {w : W} {C C' : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])}
    (hC : cs.IsKazhdanLusztigElement w C) (hC' : cs.IsKazhdanLusztigElement w C') : C = C' := by
  classical
  rw [← sub_eq_zero, ← (basisTw (T 1 - T (-1)) cs).repr.map_eq_zero_iff]
  set f := (basisTw (T 1 - T (-1)) cs).repr (C - C')
  by_contra hf
  -- A coordinate of `C - C'` of maximal length is fixed by `v ↦ v⁻¹`.
  obtain ⟨y, hy, hymax⟩ := f.support.exists_max_image cs.length
    (Finsupp.support_nonempty_iff.mpr hf)
  have hfix : invert (f y) = f y := by
    have h := basisTw_repr_bar_eq_invert (x := C - C') (y := y) fun z hyz hzy ↦
      Finsupp.notMem_support_iff.mp fun hz ↦
        (hymax z hz).not_gt (hyz.length_lt_of_ne (Ne.symm hzy))
    rw [map_sub, hC.bar_eq, hC'.bar_eq] at h
    exact h.symm
  -- It also lies in `v⁻¹ ℤ[v⁻¹]`, so it vanishes.
  have hneg : ∀ n : ℤ, 0 ≤ n → (f y).coeff n = 0 := fun n hn ↦ by
    by_cases hyw : y = w
    · simp [f, hyw, hC.repr_self, hC'.repr_self]
    · simp [f, hC.coeff_repr_eq_zero y hyw n hn, hC'.coeff_repr_eq_zero y hyw n hn]
  refine Finsupp.mem_support_iff.mp hy (LaurentPolynomial.ext fun n ↦ ?_)
  rcases le_or_gt 0 n with hn | hn
  · simpa using hneg n hn
  · rw [← hfix, invert_apply, hneg (-n) (by omega), AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply]

end IsKazhdanLusztigElement

/-! ### Existence -/

/-- The coordinates of the defect `bar C - C` are antisymmetric under `v ↦ v⁻¹` at every `y` above
which they vanish, since `bar (bar C - C) = -(bar C - C)`. -/
private theorem invert_basisTw_repr_bar_sub_self {C : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])}
    {y : W} (h : ∀ z, cs.length y < cs.length z → (basisTw (T 1 - T (-1)) cs).repr
      (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one C - C) z = 0) :
    invert ((basisTw (T 1 - T (-1)) cs).repr
        (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one C - C) y) =
      -(basisTw (T 1 - T (-1)) cs).repr
        (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one C - C) y := by
  rw [← basisTw_repr_bar_eq_invert fun z hyz hzy ↦ h z (hyz.length_lt_of_ne (Ne.symm hzy)),
    map_sub, bar_bar _ involutive_invert, ← Finsupp.neg_apply, ← map_neg, neg_sub]

/-- Adding to `C` an element whose coordinates vanish above `y` changes the coordinate of the
defect `bar C - C` at `y` by the inversion of its coordinate at `y` minus that coordinate. -/
private theorem basisTw_repr_bar_add_sub_add (C : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹]))
    {g : W →₀ ℤ[T;T⁻¹]} {y : W} (hg : ∀ z, cs.length y < cs.length z → g z = 0) :
    (basisTw (T 1 - T (-1)) cs).repr
        (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one
          (C + (basisTw (T 1 - T (-1)) cs).repr.symm g) -
          (C + (basisTw (T 1 - T (-1)) cs).repr.symm g)) y =
      (basisTw (T 1 - T (-1)) cs).repr
          (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one C - C) y +
        (invert (g y) - g y) := by
  have hbar := basisTw_repr_bar_eq_invert (cs := cs)
    (x := (basisTw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs).repr.symm g) (y := y) fun z hyz hzy ↦ by
      rw [LinearEquiv.apply_symm_apply, hg z (hyz.length_lt_of_ne (Ne.symm hzy))]
  rw [LinearEquiv.apply_symm_apply] at hbar
  rw [map_add, add_sub_add_comm, map_add, Finsupp.add_apply]
  congr 1
  rw [map_sub, Finsupp.sub_apply, hbar, LinearEquiv.apply_symm_apply]

variable (cs) in
/-- **Stage `k` of the triangular construction** of the Kazhdan–Lusztig basis element `C_w`: the
element `C` satisfies every defining condition except bar invariance, and its defect `bar C - C`
has vanishing coordinates at every `y` with `ℓ(w) ≤ ℓ(y) + k`. -/
private structure IsStage (w : W) (k : ℕ) (C : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) :
    Prop where
  repr_self : (basisTw (T 1 - T (-1)) cs).repr C w = 1
  repr_eq_zero_of_not_bruhatLE : ∀ x, ¬cs.BruhatLE x w → (basisTw (T 1 - T (-1)) cs).repr C x = 0
  coeff_repr_eq_zero : ∀ x, x ≠ w → ∀ n : ℤ, 0 ≤ n →
    ((basisTw (T 1 - T (-1)) cs).repr C x).coeff n = 0
  repr_bar_sub_self : ∀ y, cs.length w ≤ cs.length y + k →
    (basisTw (T 1 - T (-1)) cs).repr
      (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one C - C) y = 0

/-- The construction starts from `T_w`. -/
private theorem isStage_Tw (w : W) : cs.IsStage w 0 (Tw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs w) := by
  classical
  have hrepr (x : W) : (basisTw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs).repr (Tw (T 1 - T (-1)) cs w) x =
      Finsupp.single w 1 x := by
    rw [← coe_basisTw, Module.Basis.repr_self]
  refine ⟨by simp [hrepr], fun x hx ↦ ?_, fun x hx n _ ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hrepr, Finsupp.single_eq_of_ne fun h ↦ hx (by subst h; exact cs.bruhatLE_refl _)]
  · rw [hrepr, Finsupp.single_eq_of_ne hx]
    simp
  · rw [map_sub, Finsupp.sub_apply, basisTw_repr_bar_eq_invert fun z hyz hzy ↦ ?_, hrepr]
    · by_cases hyw : w = y <;> simp [hyw]
    · rw [hrepr, Finsupp.single_eq_of_ne]
      rintro rfl
      have := hyz.length_lt_of_ne (Ne.symm hzy)
      omega

/-- **The step of the triangular construction**: the coordinates of the defect of length
`ℓ(w) - k - 1` are antisymmetric, and adding the negated inversion of the polynomial part of each
of them to the corresponding coordinate cancels them. -/
private theorem IsStage.exists_succ {w : W} {k : ℕ}
    {C : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])} (hC : cs.IsStage w k C) :
    ∃ C', cs.IsStage w (k + 1) C' := by
  classical
  obtain ⟨hCw, hCsupp, hCcoeff, hCdef⟩ := hC
  set b := basisTw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs with hb
  set D := bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one C - C with hD
  have hanti (y : W) (hy : cs.length y + (k + 1) = cs.length w) :
      invert (b.repr D y) = -b.repr D y :=
    invert_basisTw_repr_bar_sub_self fun z hz ↦ hCdef z (by omega)
  have hanti0 (y : W) (hy : cs.length y + (k + 1) = cs.length w) : (b.repr D y).coeff 0 = 0 :=
    CharZero.eq_neg_self_iff.mp <| by
      simpa using congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff 0) (hanti y hy)
  let g : W →₀ ℤ[T;T⁻¹] :=
    ((b.repr D).filter fun y ↦ cs.length y + (k + 1) = cs.length w).mapRange
      (fun f ↦ -invert (trunc f).toLaurent) (by simp)
  have hg (y : W) : g y = if cs.length y + (k + 1) = cs.length w then
      -invert (trunc (b.repr D y)).toLaurent else 0 := by
    simp only [g, Finsupp.mapRange_apply, Finsupp.filter_apply]
    split_ifs <;> simp
  have hrepr (x : W) : b.repr (C + b.repr.symm g) x = b.repr C x + g x := by
    simp
  refine ⟨C + b.repr.symm g, ⟨?_, fun x hx ↦ ?_, fun x hx n hn ↦ ?_, fun y hy ↦ ?_⟩⟩ <;>
    rw [← hb]
  · simp [hCw, hg]
  · have hDx : b.repr D x = 0 := by
      rw [hD, map_sub, Finsupp.sub_apply, hCsupp x hx, sub_zero, hb,
        basisTw_repr_bar_eq_zero_of_not_bruhatLE hCsupp hx]
    rw [hrepr, hCsupp x hx, hg, hDx]
    simp
  · rw [hrepr, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hCcoeff x hx n hn, zero_add, hg]
    split_ifs with hx'
    · -- The negated inversion of a polynomial has no coefficients of positive degree, and its
      -- constant coefficient is that of the polynomial part.
      rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, invert_apply, neg_eq_zero]
      rcases hn.lt_or_eq with hn | rfl
      · exact coeff_toLaurent_eq_zero_of_neg _ (by omega)
      · simpa [coeff_trunc, hanti0 x hx'] using coeff_toLaurent_natCast (trunc (b.repr D x)) 0
    · simp
  · -- The correction only has coordinates of length `ℓ(w) - k - 1`, so it cancels the top layer
    -- of the defect and changes nothing above it.
    rw [hb, basisTw_repr_bar_add_sub_add C fun z hz ↦ by rw [hg, ite_eq_right_iff]; omega, ← hb,
      ← hD, hg]
    split_ifs with hy'
    · rw [map_neg, involutive_invert]
      nth_rw 1 [← toLaurent_trunc_sub_invert_of_invert_eq_neg (hanti y hy') (hanti0 y hy')]
      ring
    · rw [hCdef y (by omega)]
      simp

/-- **Existence of the Kazhdan–Lusztig basis elements.** -/
theorem exists_isKazhdanLusztigElement (w : W) :
    ∃ C, cs.IsKazhdanLusztigElement w C := by
  have hstage (k : ℕ) : ∃ C, cs.IsStage w k C := by
    induction k with
    | zero => exact ⟨_, isStage_Tw w⟩
    | succ k ih => exact ih.elim fun C hC ↦ hC.exists_succ
  obtain ⟨C, hw, hsupp, hcoeff, hdef⟩ := hstage (cs.length w)
  refine ⟨C, ⟨?_, hw, hsupp, hcoeff⟩⟩
  rw [← sub_eq_zero, ← (basisTw (T 1 - T (-1)) cs).repr.map_eq_zero_iff]
  exact Finsupp.ext fun y ↦ hdef y (Nat.le_add_left _ _)

/-- **Theorem of Kazhdan and Lusztig**: for every `w`, exactly one element of the Hecke algebra
is fixed by the bar involution and lies in `T_w + Σ_(x < w) v⁻¹ ℤ[v⁻¹] T_x`. -/
theorem existsUnique_isKazhdanLusztigElement (w : W) :
    ∃! C, cs.IsKazhdanLusztigElement w C :=
  (exists_isKazhdanLusztigElement w).elim fun C hC ↦ ⟨C, hC, fun _ hC' ↦ hC'.eq hC⟩

/-! ### The Kazhdan–Lusztig basis -/

/-- A family of elements satisfying the Kazhdan–Lusztig conditions is linearly independent: the
coordinate at an index of maximal length of a vanishing combination is its coefficient. -/
private theorem linearIndependent_of_isKazhdanLusztigElement
    {C : W → M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])}
    (hC : ∀ w, cs.IsKazhdanLusztigElement w (C w)) : LinearIndependent ℤ[T;T⁻¹] C := by
  classical
  refine linearIndependent_iff.mpr fun l hl ↦ ?_
  by_contra hne
  obtain ⟨y, hy, hymax⟩ := l.support.exists_max_image cs.length
    (Finsupp.support_nonempty_iff.mpr hne)
  have h := congrArg (fun x ↦ (basisTw (T 1 - T (-1)) cs).repr x y) hl
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, map_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Finset.sum_eq_single y (fun u hu huy ↦ ?_) (fun hy' ↦ (hy' hy).elim), (hC y).repr_self,
    mul_one] at h
  · exact Finsupp.mem_support_iff.mp hy h
  · -- A coordinate of `C u` at `y ≠ u` vanishes unless `y < u`, which `ℓ(u) ≤ ℓ(y)` excludes.
    rw [(hC u).repr_eq_zero_of_not_bruhatLE y fun h ↦
      (hymax u hu).not_gt (h.length_lt_of_ne (Ne.symm huy)), mul_zero]

/-- A family of elements satisfying the Kazhdan–Lusztig conditions spans the Hecke algebra: by
induction on the length, `T_w` is `C_w` minus a combination of `T_x` with `x < w`. -/
private theorem top_le_span_of_isKazhdanLusztigElement
    {C : W → M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])}
    (hC : ∀ w, cs.IsKazhdanLusztigElement w (C w)) :
    ⊤ ≤ Submodule.span ℤ[T;T⁻¹] (Set.range C) := by
  classical
  rw [← span_range_Tw (T 1 - T (-1)) cs, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  induction h : cs.length w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    have hw : w ∈ ((basisTw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs).repr (C w)).support := by
      rw [Finsupp.mem_support_iff, (hC w).repr_self]
      exact one_ne_zero
    have hsum : ∑ x ∈ ((basisTw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs).repr (C w)).support,
        (basisTw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs).repr (C w) x • Tw (T 1 - T (-1)) cs x = C w := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, coe_basisTw] using
        (basisTw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs).linearCombination_repr (C w)
    rw [← Finset.add_sum_erase _ _ hw, (hC w).repr_self, one_smul] at hsum
    rw [SetLike.mem_coe, ← add_sub_cancel_right (Tw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs w), hsum]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨w, rfl⟩) (Submodule.sum_mem _ fun x hx ↦ ?_)
    obtain ⟨hxw, hx⟩ := Finset.mem_erase.mp hx
    have hle : cs.BruhatLE x w := by
      by_contra hle
      exact Finsupp.mem_support_iff.mp hx ((hC w).repr_eq_zero_of_not_bruhatLE x hle)
    exact Submodule.smul_mem _ _ (ih _ (h ▸ hle.length_lt_of_ne hxw) x rfl)

variable (cs) in
/-- **The Kazhdan–Lusztig basis** `C_w` of the Hecke algebra over `ℤ[v, v⁻¹]` with parameter
`v - v⁻¹`: `C_w` is the unique element fixed by the bar involution and lying in
`T_w + Σ_(x < w) v⁻¹ ℤ[v⁻¹] T_x` (`CoxeterSystem.isKazhdanLusztigElement_kazhdanLusztigBasis`,
`CoxeterSystem.IsKazhdanLusztigElement.eq_kazhdanLusztigBasis`). -/
noncomputable def kazhdanLusztigBasis :
    Module.Basis W ℤ[T;T⁻¹] (M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) :=
  .mk (linearIndependent_of_isKazhdanLusztigElement fun w ↦
      (exists_isKazhdanLusztigElement (cs := cs) w).choose_spec)
    (top_le_span_of_isKazhdanLusztigElement fun w ↦
      (exists_isKazhdanLusztigElement (cs := cs) w).choose_spec)

variable (cs) in
/-- The Kazhdan–Lusztig basis element `C_w` satisfies the Kazhdan–Lusztig conditions. -/
theorem isKazhdanLusztigElement_kazhdanLusztigBasis (w : W) :
    cs.IsKazhdanLusztigElement w (cs.kazhdanLusztigBasis w) := by
  rw [kazhdanLusztigBasis, Module.Basis.mk_apply]
  exact (exists_isKazhdanLusztigElement w).choose_spec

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
    bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one
      (cs.kazhdanLusztigBasis w) = cs.kazhdanLusztigBasis w :=
  (cs.isKazhdanLusztigElement_kazhdanLusztigBasis w).bar_eq

/-- The coordinate of `C_w` at `T_w` is one. -/
@[simp]
theorem basisTw_repr_kazhdanLusztigBasis_self (w : W) :
    (basisTw (T 1 - T (-1)) cs).repr (cs.kazhdanLusztigBasis w) w = 1 :=
  (cs.isKazhdanLusztigElement_kazhdanLusztigBasis w).repr_self

/-- The coordinates of `C_w` vanish outside the Bruhat interval below `w`. -/
theorem basisTw_repr_kazhdanLusztigBasis_of_not_bruhatLE {w x : W} (h : ¬cs.BruhatLE x w) :
    (basisTw (T 1 - T (-1)) cs).repr (cs.kazhdanLusztigBasis w) x = 0 :=
  (cs.isKazhdanLusztigElement_kazhdanLusztigBasis w).repr_eq_zero_of_not_bruhatLE x h

/-- The coordinates of `C_w` at `T_x` with `x ≠ w` lie in `v⁻¹ ℤ[v⁻¹]`. -/
theorem coeff_basisTw_repr_kazhdanLusztigBasis {w x : W} (h : x ≠ w) {n : ℤ} (hn : 0 ≤ n) :
    ((basisTw (T 1 - T (-1)) cs).repr (cs.kazhdanLusztigBasis w) x).coeff n = 0 :=
  (cs.isKazhdanLusztigElement_kazhdanLusztigBasis w).coeff_repr_eq_zero x h n hn

/-! ### Examples -/

variable (cs) in
/-- The Kazhdan–Lusztig basis element of the identity is `C_1 = 1`. -/
@[simp]
theorem kazhdanLusztigBasis_one : cs.kazhdanLusztigBasis 1 = 1 := by
  classical
  have hrepr (x : W) : (basisTw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs).repr 1 x = Finsupp.single 1 1 x := by
    rw [← Tw_one (T 1 - T (-1) : ℤ[T;T⁻¹]) cs, ← coe_basisTw, Module.Basis.repr_self]
  refine (IsKazhdanLusztigElement.eq_kazhdanLusztigBasis ⟨map_one _, by simp [hrepr],
    fun x hx ↦ ?_, fun x hx n _ ↦ ?_⟩).symm
  · rw [hrepr, Finsupp.single_eq_of_ne fun h ↦ hx (by subst h; exact cs.bruhatLE_refl _)]
  · simp [hrepr, Finsupp.single_eq_of_ne hx]

/-- The Kazhdan–Lusztig basis element of a simple reflection `s` is `C_s = T_s + v⁻¹`. -/
theorem kazhdanLusztigBasis_simple (i : B) :
    cs.kazhdanLusztigBasis (cs.simple i) = T M (T 1 - T (-1) : ℤ[T;T⁻¹]) i +
      algebraMap ℤ[T;T⁻¹] (M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) (T (-1)) := by
  classical
  have hne : (1 : W) ≠ cs.simple i := fun h ↦ by
    simpa [cs.length_simple] using congrArg cs.length h
  have hrepr (x : W) : (basisTw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs).repr
      (T M (T 1 - T (-1) : ℤ[T;T⁻¹]) i +
        algebraMap ℤ[T;T⁻¹] (M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) (T (-1))) x =
        Finsupp.single (cs.simple i) 1 x + Finsupp.single 1 (T (-1)) x := by
    rw [Algebra.algebraMap_eq_smul_one, ← Tw_one (T 1 - T (-1) : ℤ[T;T⁻¹]) cs,
      ← Tw_simple (T 1 - T (-1) : ℤ[T;T⁻¹]) cs, ← coe_basisTw, map_add, map_smul,
      Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.add_apply]
  refine (IsKazhdanLusztigElement.eq_kazhdanLusztigBasis ⟨?_, ?_, fun x hx ↦ ?_,
    fun x hx n hn ↦ ?_⟩).symm
  · rw [map_add, bar_T, bar_algebraMap]
    simp
    abel
  · rw [hrepr, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, add_zero]
  · have hx1 : x ≠ 1 := fun h ↦ hx (h ▸ cs.one_bruhatLE _)
    have hxs : x ≠ cs.simple i := fun h ↦ hx (h ▸ cs.bruhatLE_refl _)
    rw [hrepr, Finsupp.single_eq_of_ne hx1, Finsupp.single_eq_of_ne hxs, add_zero]
  · rw [hrepr, Finsupp.single_eq_of_ne hx, zero_add]
    by_cases hx1 : x = 1
    · subst hx1
      simp only [Finsupp.single_eq_same, T_apply]
      split_ifs <;> first | rfl | omega
    · simp [Finsupp.single_eq_of_ne hx1]

end CoxeterSystem
