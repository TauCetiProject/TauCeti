/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.Finsupp.Single
public import TauCeti.Algebra.SkewMonoidAlgebra.Basic
public import TauCeti.Algebra.SkewMonoidAlgebra.NoZeroDivisors
public import TauCeti.RingTheory.GradedAlgebra.Degree.Width
public import Mathlib.Algebra.Group.Int.TypeTags

/-!
# Support bounds and width of skew Laurent operators

The coefficients at sums of upper or lower support bounds are twisted products.
Without zero divisors, a nonzero extreme coefficient lets a product bound descend to a factor.

The support width `SkewMonoidAlgebra.degWidth P` of a skew Laurent operator `P` is the
difference between the greatest and least exponents of its support in `ℤ`; it vanishes on zero
and on monomials. An operator supported in `[0, n)` is the sum of its monomials in that range
(`SkewMonoidAlgebra.sum_single_coeff_of_window`).

For skew Laurent operators over a semiring without zero divisors, the least and greatest
exponents of a product of two nonzero operators are the sums of those of the factors
by the grading `SkewMonoidAlgebra.laurentGrade`, so support
width is additive on products of two nonzero operators (`SkewMonoidAlgebra.degWidth_mul`),
and units have support width zero (`SkewMonoidAlgebra.degWidth_eq_zero_of_isUnit`).
Over a division semiring the units are exactly the nonzero operators of support width zero
(`SkewMonoidAlgebra.isUnit_iff_ne_zero_and_degWidth_eq_zero`).

The integer-indexed coefficient formulas for multiplication by a monomial are
`SkewMonoidAlgebra.coeff_single_mul_ofAdd` and `SkewMonoidAlgebra.coeff_mul_single_ofAdd`.
The support bound for a product of operators supported in given intervals is
`SkewMonoidAlgebra.coeff_mul_eq_zero_outside`.

## References

* J. Sauloy, *La filtration canonique par les pentes d'un module aux q-différences et le gradué
  associé*, Ann. Inst. Fourier (Grenoble) **54** (2004), no. 1, 181–210, p. 185: the absolute
  degree of a q-difference operator, which is its support width.
-/

public noncomputable section

open Multiplicative

namespace SkewMonoidAlgebra

section Grading

open DirectSum

variable (R : Type*) [AddCommMonoid R]

/-- The additive submonoid of Laurent operators concentrated in exponent `i`. -/
def laurentGrade (i : ℤ) : AddSubmonoid (SkewMonoidAlgebra R (Multiplicative ℤ)) where
  carrier := Set.range (single (ofAdd i))
  zero_mem' := ⟨0, single_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, single_add _ _ _⟩

@[simp] theorem mem_laurentGrade_iff {i : ℤ} {P : SkewMonoidAlgebra R (Multiplicative ℤ)} :
    P ∈ laurentGrade R i ↔ ∃ c, single (ofAdd i) c = P := Iff.rfl

/-- Splitting a Laurent operator into its monomials gives a direct sum decomposition. -/
instance : Decomposition (laurentGrade R) := by
  let mono (i : ℤ) : R →+ laurentGrade R i :=
    { toFun := fun c ↦ ⟨single (ofAdd i) c, (mem_laurentGrade_iff R).mpr ⟨c, rfl⟩⟩
      map_zero' := Subtype.ext (single_zero _)
      map_add' := fun a b ↦ Subtype.ext (single_add _ a b) }
  let f (g : Multiplicative ℤ) :=
    (DirectSum.of (fun i ↦ ↥(laurentGrade R i)) g.toAdd).comp (mono g.toAdd)
  let d := (Finsupp.liftAddHom f).comp
    (coeffAddEquiv (k := R) (G := Multiplicative ℤ)).toAddMonoidHom
  have hd (g : Multiplicative ℤ) (c : R) : d (single g c) = f g c :=
    Finsupp.liftAddHom_apply_single f g c
  refine Decomposition.ofAddHom _ d (SkewMonoidAlgebra.addHom_ext ?_) (DirectSum.addHom_ext ?_)
  · intro g c
    rw [AddMonoidHom.comp_apply, hd, AddMonoidHom.id_apply]
    exact DirectSum.coeAddMonoidHom_of (laurentGrade R) g.toAdd (mono g.toAdd c)
  · rintro i ⟨P, hP⟩
    obtain ⟨c, rfl⟩ := (mem_laurentGrade_iff R).mp hP
    rw [AddMonoidHom.comp_apply, coeAddMonoidHom_of, AddMonoidHom.id_apply]
    exact hd (ofAdd i) c

@[simp] theorem coe_decompose_laurentGrade (P : SkewMonoidAlgebra R (Multiplicative ℤ)) (i : ℤ) :
    (decompose (laurentGrade R) P i : SkewMonoidAlgebra R (Multiplicative ℤ)) =
      single (ofAdd i) (P.coeff (ofAdd i)) := by
  induction P using induction_on with
  | zero => simp
  | add P Q hp hq => simp [hp, hq, single_add]
  | single g c =>
    have hg : single g c ∈ laurentGrade R g.toAdd := ⟨c, rfl⟩
    by_cases h : g.toAdd = i
    · subst i
      rw [decompose_of_mem_same _ hg]
      simp
    · rw [decompose_of_mem_ne _ hg h]
      have hne : g ≠ ofAdd i := fun e ↦ h (congrArg toAdd e)
      simp [Ne.symm hne]

instance {S : Type*} [Semiring S] [MulSemiringAction (Multiplicative ℤ) S] :
    GradedRing (laurentGrade S) where
  one_mem := (mem_laurentGrade_iff S).mpr ⟨1, single_one_one⟩
  mul_mem i j x y hx hy := by
    obtain ⟨a, rfl⟩ := (mem_laurentGrade_iff S).mp hx
    obtain ⟨b, rfl⟩ := (mem_laurentGrade_iff S).mp hy
    exact (mem_laurentGrade_iff S).mpr ⟨_, single_mul_single.symm⟩

end Grading


section MonomialProducts

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℤ) R]

/-- The integer-indexed coefficient of a left monomial product `single a c * P`. -/
theorem coeff_single_mul_ofAdd (a : Multiplicative ℤ) (c : R)
    (P : SkewMonoidAlgebra R (Multiplicative ℤ)) (i : ℤ) :
    (single a c * P).coeff (ofAdd i) = c * (a • P.coeff (ofAdd (i - a.toAdd))) := by
  rw [coeff_single_mul, inv_mul_eq_div, ofAdd_sub, ofAdd_toAdd]

/-- The integer-indexed coefficient of a right monomial product `P * single a c`. -/
theorem coeff_mul_single_ofAdd (P : SkewMonoidAlgebra R (Multiplicative ℤ))
    (a : Multiplicative ℤ) (c : R) (i : ℤ) :
    (P * single a c).coeff (ofAdd i) =
      P.coeff (ofAdd (i - a.toAdd)) * (ofAdd (i - a.toAdd) • c) := by
  rw [coeff_mul_single, ← div_eq_mul_inv, ofAdd_sub, ofAdd_toAdd]

/-- If `f` vanishes outside `[a₁, b₁]` and `g` vanishes outside `[a₂, b₂]`, then `f * g`
vanishes outside `[a₁ + a₂, b₁ + b₂]`. -/
theorem coeff_mul_eq_zero_outside
    {f g : SkewMonoidAlgebra R (Multiplicative ℤ)} {a₁ b₁ a₂ b₂ : ℤ}
    (hf : ∀ i : ℤ, i < a₁ ∨ b₁ < i → f.coeff (ofAdd i) = 0)
    (hg : ∀ i : ℤ, i < a₂ ∨ b₂ < i → g.coeff (ofAdd i) = 0)
    {i : ℤ} (hi : i < a₁ + a₂ ∨ b₁ + b₂ < i) : (f * g).coeff (ofAdd i) = 0 := by
  classical
  by_contra h0
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_mul.mp (support_mul f g (mem_support_iff.mpr h0))
  have hx' : a₁ ≤ x.toAdd ∧ x.toAdd ≤ b₁ :=
    by_contra fun h ↦ mem_support_iff.mp hx (hf x.toAdd (by omega))
  have hy' : a₂ ≤ y.toAdd ∧ y.toAdd ≤ b₂ :=
    by_contra fun h ↦ mem_support_iff.mp hy (hg y.toAdd (by omega))
  have hsum : x.toAdd + y.toAdd = i := by
    simpa [toAdd_mul] using congrArg toAdd hxy
  omega

end MonomialProducts

section AddCommMonoid

open DirectSum

variable {R : Type*} [AddCommMonoid R]

/-- The lowest exponent of the operator, with value zero for the zero operator. -/
def laurentInfDegree (P : SkewMonoidAlgebra R (Multiplicative ℤ)) : ℤ :=
  TauCeti.GradedAlgebra.minDeg (laurentGrade R) P

/-- The highest exponent of the operator, with value zero for the zero operator. -/
def laurentSupDegree (P : SkewMonoidAlgebra R (Multiplicative ℤ)) : ℤ :=
  TauCeti.GradedAlgebra.maxDeg (laurentGrade R) P

theorem laurentInfDegree_def (P : SkewMonoidAlgebra R (Multiplicative ℤ)) :
    P.laurentInfDegree = TauCeti.GradedAlgebra.minDeg (laurentGrade R) P := (rfl)

@[simp] theorem laurentInfDegree_zero :
    (0 : SkewMonoidAlgebra R (Multiplicative ℤ)).laurentInfDegree = 0 :=
  TauCeti.GradedAlgebra.minDeg_zero _

@[simp] theorem laurentInfDegree_single (a : Multiplicative ℤ) {c : R} (hc : c ≠ 0) :
    (single a c).laurentInfDegree = a.toAdd :=
  TauCeti.GradedAlgebra.minDeg_of_mem_ne_zero (laurentGrade R)
    ((mem_laurentGrade_iff R).mpr ⟨c, rfl⟩) (by simpa only [ne_eq, single_eq_zero] using hc)

theorem laurentSupDegree_def (P : SkewMonoidAlgebra R (Multiplicative ℤ)) :
    P.laurentSupDegree = TauCeti.GradedAlgebra.maxDeg (laurentGrade R) P := (rfl)

@[simp] theorem laurentSupDegree_zero :
    (0 : SkewMonoidAlgebra R (Multiplicative ℤ)).laurentSupDegree = 0 :=
  TauCeti.GradedAlgebra.maxDeg_zero _

@[simp] theorem laurentSupDegree_single (a : Multiplicative ℤ) {c : R} (hc : c ≠ 0) :
    (single a c).laurentSupDegree = a.toAdd :=
  TauCeti.GradedAlgebra.maxDeg_of_mem_ne_zero (laurentGrade R)
    ((mem_laurentGrade_iff R).mpr ⟨c, rfl⟩) (by simpa only [ne_eq, single_eq_zero] using hc)

theorem laurentInfDegree_eq_iff {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : P ≠ 0) {d : ℤ} :
    P.laurentInfDegree = d ↔ P.coeff (ofAdd d) ≠ 0 ∧ ∀ i, i < d → P.coeff (ofAdd i) = 0 := by
  simp only [laurentInfDegree, TauCeti.GradedAlgebra.minDeg_eq_iff _ hP,
    coe_decompose_laurentGrade, ne_eq, single_eq_zero]

@[simp] theorem laurentInfDegree_one {S : Type*} [AddCommMonoidWithOne S] :
    (1 : SkewMonoidAlgebra S (Multiplicative ℤ)).laurentInfDegree = 0 := by
  rw [one_def]
  by_cases h : (1 : S) = 0
  · simp [h]
  exact laurentInfDegree_single _ h

theorem laurentSupDegree_eq_iff {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : P ≠ 0) {d : ℤ} :
    P.laurentSupDegree = d ↔ P.coeff (ofAdd d) ≠ 0 ∧ ∀ i, d < i → P.coeff (ofAdd i) = 0 := by
  simp only [laurentSupDegree, TauCeti.GradedAlgebra.maxDeg_eq_iff _ hP,
    coe_decompose_laurentGrade, ne_eq, single_eq_zero]

@[simp] theorem laurentSupDegree_one {S : Type*} [AddCommMonoidWithOne S] :
    (1 : SkewMonoidAlgebra S (Multiplicative ℤ)).laurentSupDegree = 0 := by
  rw [one_def]
  by_cases h : (1 : S) = 0
  · simp [h]
  exact laurentSupDegree_single _ h

/-- The least exponent is bounded by the greatest, including for the zero operator. -/
theorem laurentInfDegree_le_laurentSupDegree (P : SkewMonoidAlgebra R (Multiplicative ℤ)) :
    P.laurentInfDegree ≤ P.laurentSupDegree :=
  TauCeti.GradedAlgebra.minDeg_le_maxDeg (laurentGrade R) P

/-- The horizontal span `max supp - min supp` of the support of a skew Laurent operator in `ℤ`.
For zero or a nonzero monomial, this width is zero. -/
def degWidth (P : SkewMonoidAlgebra R (Multiplicative ℤ)) : ℕ :=
  (P.laurentSupDegree -
    P.laurentInfDegree).toNat

/-- The support width is the difference between the supremum and infimum of the support
exponents, converted to a natural number. -/
theorem degWidth_eq_toNat_sub (P : SkewMonoidAlgebra R (Multiplicative ℤ)) :
    P.degWidth = (P.laurentSupDegree -
      P.laurentInfDegree).toNat := (rfl)

/-- The zero operator has support width zero. -/
@[simp]
theorem degWidth_zero : (0 : SkewMonoidAlgebra R (Multiplicative ℤ)).degWidth = 0 := by
  simp [degWidth_eq_toNat_sub]

/-- A Laurent monomial has support width zero. -/
@[simp]
theorem degWidth_single (a : Multiplicative ℤ) (c : R) :
    (single a c : SkewMonoidAlgebra R (Multiplicative ℤ)).degWidth = 0 := by
  have hm : single a c ∈ laurentGrade R a.toAdd := (mem_laurentGrade_iff R).mpr ⟨c, rfl⟩
  rw [degWidth, laurentInfDegree, laurentSupDegree, ← TauCeti.GradedAlgebra.degWidth_def,
    TauCeti.GradedAlgebra.degWidth_of_mem _ hm]
  rfl

/-- The identity operator has support width zero. -/
@[simp]
theorem degWidth_one {S : Type*} [AddCommMonoidWithOne S] :
    (1 : SkewMonoidAlgebra S (Multiplicative ℤ)).degWidth = 0 := by
  rw [one_def, degWidth_single]

/-- The coefficient at the least exponent of a nonzero operator is nonzero. -/
theorem coeff_laurentInfDegree_ne_zero {P : SkewMonoidAlgebra R (Multiplicative ℤ)} (hP : P ≠ 0) :
    P.coeff (ofAdd P.laurentInfDegree) ≠ 0 := by
  simpa only [laurentInfDegree, TauCeti.GradedAlgebra.minHomogPart_def, coe_decompose_laurentGrade,
    ne_eq, single_eq_zero] using TauCeti.GradedAlgebra.minHomogPart_ne_zero (laurentGrade R) hP

/-- The coefficient at the greatest exponent of a nonzero operator is nonzero. -/
theorem coeff_laurentSupDegree_ne_zero {P : SkewMonoidAlgebra R (Multiplicative ℤ)} (hP : P ≠ 0) :
    P.coeff (ofAdd P.laurentSupDegree) ≠ 0 := by
  simpa only [laurentSupDegree, TauCeti.GradedAlgebra.maxHomogPart_def, coe_decompose_laurentGrade,
    ne_eq, single_eq_zero] using TauCeti.GradedAlgebra.maxHomogPart_ne_zero (laurentGrade R) hP

/-- A nonzero operator with no terms below `d` has least exponent at least `d`. -/
theorem le_laurentInfDegree_of_forall_lt_coeff_eq_zero {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : P ≠ 0) {d : ℤ} (h : ∀ i, i < d → P.coeff (ofAdd i) = 0) : d ≤ P.laurentInfDegree := by
  by_contra! hlt
  exact coeff_laurentInfDegree_ne_zero hP (h _ hlt)

/-- The exponent of a nonzero coefficient lies between the infimum and supremum of the
support exponents. -/
theorem laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero
    {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {n : ℤ} (hn : P.coeff (ofAdd n) ≠ 0) :
    P.laurentInfDegree ≤ n ∧
      n ≤ P.laurentSupDegree := by
  have h : (decompose (laurentGrade R) P n : SkewMonoidAlgebra R (Multiplicative ℤ)) ≠ 0 := by
    rwa [coe_decompose_laurentGrade, ne_eq, single_eq_zero]
  exact ⟨TauCeti.GradedAlgebra.minDeg_le_of_decompose_ne_zero _ h,
    TauCeti.GradedAlgebra.le_maxDeg_of_decompose_ne_zero _ h⟩

/-- Any coefficient of a skew Laurent operator at an exponent outside the degree interval
vanishes. -/
theorem coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt
    {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {n : ℤ}
    (hn : n < P.laurentInfDegree ∨
      P.laurentSupDegree < n) :
    P.coeff (ofAdd n) = 0 := by
  by_contra hne
  obtain ⟨hl, hu⟩ := laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero hne
  omega

/-- Two nonzero coefficients at exponents `a` and `b` bound the support width below by
`(b - a).toNat`. -/
theorem toNat_sub_le_degWidth {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {a b : ℤ}
    (ha : P.coeff (ofAdd a) ≠ 0) (hb : P.coeff (ofAdd b) ≠ 0) :
    (b - a).toNat ≤ P.degWidth := by
  rw [degWidth_eq_toNat_sub]
  have hl := (laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero ha).1
  have hu := (laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero hb).2
  omega

/-- An operator supported in `[l, u]` has support width at most `(u - l).toNat`. -/
theorem degWidth_le_of_window {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {l u : ℤ}
    (hP : ∀ i : ℤ, i < l ∨ u < i → P.coeff (ofAdd i) = 0) :
    P.degWidth ≤ (u - l).toNat := by
  by_cases h0 : P = 0
  · simp [h0]
  have hl : l ≤ P.laurentInfDegree := le_of_not_gt fun h ↦
    coeff_laurentInfDegree_ne_zero h0 (hP _ (.inl h))
  have hu : P.laurentSupDegree ≤ u := le_of_not_gt fun h ↦
    coeff_laurentSupDegree_ne_zero h0 (hP _ (.inr h))
  rw [degWidth_eq_toNat_sub]
  omega

/-- For `0 < n`, any operator supported in `[0, n)` has support width less than `n`. -/
theorem degWidth_lt_of_window_zero {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {n : ℕ}
    (hn : 0 < n) (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → P.coeff (ofAdd i) = 0) :
    P.degWidth < n := by
  have hle := degWidth_le_of_window (P := P) (l := 0) (u := n - 1)
    (fun i hi ↦ hP i (by omega))
  omega

/-- An operator supported in `[0, n)` is either zero or has support width less than `n`. -/
theorem eq_zero_or_degWidth_lt_of_window_zero {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {n : ℕ} (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → P.coeff (ofAdd i) = 0) :
    P = 0 ∨ P.degWidth < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    ext a
    simpa using hP a.toAdd (lt_or_ge a.toAdd 0)
  · exact .inr (degWidth_lt_of_window_zero hn hP)

/-- Laurent support width is the natural-valued width of the exponent grading. -/
theorem degWidth_eq_graded (P : SkewMonoidAlgebra R (Multiplicative ℤ)) :
    P.degWidth = (TauCeti.GradedAlgebra.degWidth (laurentGrade R) P).toNat := by
  rw [degWidth, laurentInfDegree, laurentSupDegree, TauCeti.GradedAlgebra.degWidth_def]

/-- A nonzero operator has support width zero exactly when it is a nonzero monomial. -/
theorem degWidth_eq_zero_iff_exists_single {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : P ≠ 0) : P.degWidth = 0 ↔ ∃ a c, c ≠ 0 ∧ P = single a c := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · rw [degWidth_eq_graded, Int.toNat_eq_zero] at hw
    have he := le_antisymm hw (TauCeti.GradedAlgebra.degWidth_nonneg _ _)
    obtain ⟨i, hi⟩ := (TauCeti.GradedAlgebra.degWidth_eq_zero_iff _).mp he
    obtain ⟨c, rfl⟩ := (mem_laurentGrade_iff R).mp hi
    exact ⟨ofAdd i, c, mt single_eq_zero.mpr hP, rfl⟩
  · rintro ⟨a, c, _, rfl⟩
    exact degWidth_single a c

/-- Coefficients of a finite Laurent window, extended by zero outside the window. -/
@[simp]
theorem coeff_sum_single_window {n : ℕ} (c : Fin n → R) (i : ℤ) :
    (∑ j : Fin n, single (ofAdd (j.val : ℤ)) (c j)).coeff (ofAdd i) =
      if h : 0 ≤ i ∧ i < n then c ⟨i.toNat, by omega⟩ else 0 := by
  rw [← coeffAddEquiv_apply, _root_.map_sum]
  simp only [coeffAddEquiv_apply, coeff_single]
  let a (j : Fin n) := ofAdd (j.val : ℤ)
  split
  · next h =>
      let k : Fin n := ⟨i.toNat, by omega⟩
      have ha : Function.Injective a := fun x y hxy ↦ Fin.ext (by simpa [a] using hxy)
      have hk : a k = ofAdd i := by simp [a, k, h.1]
      exact hk ▸ Finsupp.finsetSum_single_apply_of_injOn ha.injOn c (Finset.mem_univ k)
  · apply Finsupp.finsetSum_single_apply_of_forall_ne
    intro j _ he
    have := ofAdd.injective he
    omega

/-- A Laurent operator supported in `[0, n)` is the sum of its monomials in that range. -/
theorem sum_single_coeff_of_window {n : ℕ} (r : SkewMonoidAlgebra R (Multiplicative ℤ))
    (hr : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0) :
    (∑ i : Fin n, single (ofAdd (i.val : ℤ)) (r.coeff (ofAdd (i.val : ℤ)))) = r := by
  classical
  let e : Fin n ↪ Multiplicative ℤ :=
    ⟨fun i ↦ ofAdd (i.val : ℤ), fun _ _ h ↦ Fin.ext (by exact_mod_cast ofAdd.injective h)⟩
  have hs : r.coeff.support ⊆ Finset.univ.map e := by
    intro j hj
    obtain ⟨j, rfl⟩ := ofAdd.surjective j
    have hj' : ¬ (j < 0 ∨ (n : ℤ) ≤ j) := fun h ↦ Finsupp.mem_support_iff.mp hj (hr j h)
    exact Finset.mem_map.mpr ⟨⟨j.toNat, by omega⟩, Finset.mem_univ _,
      congrArg ofAdd (Int.toNat_of_nonneg (by omega))⟩
  calc
    _ = ∑ j ∈ Finset.univ.map e, single j (r.coeff j) := (Finset.sum_map _ _ _).symm
    _ = r.coeff.sum single := (Finsupp.sum_of_support_subset _ hs _ (fun j _ ↦ single_zero j)).symm
    _ = r := sum_coeff_single r

end AddCommMonoid

section Semiring

variable {R : Type*} [Semiring R] [SMulZeroClass (Multiplicative ℤ) R]

/-- If `l₁ + l₂` is attained uniquely among sums of support exponents of `P` and `Q` by
`(l₁, l₂)`, then the `(l₁ + l₂)`-coefficient of `P * Q` is the twisted product of the
`l₁`-coefficient of `P` and the `l₂`-coefficient of `Q`. -/
theorem coeff_mul_ofAdd_add_of_unique {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {l₁ l₂ : ℤ}
    (huniq : ∀ k : ℤ, P.coeff (ofAdd k) ≠ 0 →
      ∀ m : ℤ, Q.coeff (ofAdd m) ≠ 0 → k + m = l₁ + l₂ → k = l₁) :
    (P * Q).coeff (ofAdd (l₁ + l₂)) = P.coeff (ofAdd l₁) * ofAdd l₁ • Q.coeff (ofAdd l₂) := by
  have h : UniqueMul P.support Q.support (ofAdd l₁) (ofAdd l₂) := by
    intro a b ha hb hab
    have hsum : a.toAdd + b.toAdd = l₁ + l₂ := by
      simpa [toAdd_mul] using congrArg toAdd hab
    have ha' : a.toAdd = l₁ := huniq _ (mem_support_iff.mp ha) _ (mem_support_iff.mp hb) hsum
    have hb' : b.toAdd = l₂ := by omega
    exact ⟨toAdd.injective (ha'.trans (toAdd_ofAdd l₁).symm),
      toAdd.injective (hb'.trans (toAdd_ofAdd l₂).symm)⟩
  rw [ofAdd_add, coeff_mul_mul_of_uniqueMul h]

/-- The coefficient at the sum of two upper support bounds is a twisted product. -/
theorem coeff_mul_add_of_upper_bounds {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)} {a b : ℤ}
    (hP : ∀ i : ℤ, a < i → P.coeff (ofAdd i) = 0)
    (hQ : ∀ i : ℤ, b < i → Q.coeff (ofAdd i) = 0) :
    (P * Q).coeff (ofAdd (a + b)) = P.coeff (ofAdd a) * (ofAdd a • Q.coeff (ofAdd b)) :=
  coeff_mul_ofAdd_add_of_unique fun k hk m hm hsum ↦ by
    have hk' : k ≤ a := by_contra fun h ↦ hk (hP _ (by omega))
    have hm' : m ≤ b := by_contra fun h ↦ hm (hQ _ (by omega))
    omega

/-- The coefficient at the sum of two lower support bounds is a twisted product. -/
theorem coeff_mul_add_of_lower_bounds {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)} {a b : ℤ}
    (hP : ∀ i : ℤ, i < a → P.coeff (ofAdd i) = 0) (hQ : ∀ i : ℤ, i < b → Q.coeff (ofAdd i) = 0) :
    (P * Q).coeff (ofAdd (a + b)) = P.coeff (ofAdd a) * (ofAdd a • Q.coeff (ofAdd b)) :=
  coeff_mul_ofAdd_add_of_unique fun k hk m hm hsum ↦ by
    have hk' : k ≥ a := by_contra fun h ↦ hk (hP _ (by omega))
    have hm' : m ≥ b := by_contra fun h ↦ hm (hQ _ (by omega))
    omega

/-- The two extreme coefficients of a product with a factor supported in `[l,u]`.
The formula permits zero divisors and vanishing coefficients at either boundary. -/
theorem coeff_mul_extremes_of_window {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {l u : ℤ} (hP : ∀ i : ℤ, i < l ∨ u < i → P.coeff (ofAdd i) = 0) :
    (Q * P).coeff (ofAdd (Q.laurentInfDegree + l)) =
      Q.coeff (ofAdd Q.laurentInfDegree) * ofAdd Q.laurentInfDegree • P.coeff (ofAdd l) ∧
    (Q * P).coeff (ofAdd (Q.laurentSupDegree + u)) =
      Q.coeff (ofAdd Q.laurentSupDegree) * ofAdd Q.laurentSupDegree • P.coeff (ofAdd u) := by
  exact ⟨coeff_mul_add_of_lower_bounds
    (fun _ hi ↦ coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (.inl hi))
    (fun _ hi ↦ hP _ (.inl hi)), coeff_mul_add_of_upper_bounds
    (fun _ hi ↦ coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (.inr hi))
    (fun _ hi ↦ hP _ (.inr hi))⟩

end Semiring

section NoZeroDivisors

variable {R : Type*} [Semiring R] [NoZeroDivisors R] [MulSemiringAction (Multiplicative ℤ) R]

local notation "D" => SkewMonoidAlgebra R (Multiplicative ℤ)

/-- The least exponent is additive on products of nonzero skew Laurent operators. -/
theorem laurentInfDegree_mul {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).laurentInfDegree = P.laurentInfDegree + Q.laurentInfDegree :=
  TauCeti.GradedAlgebra.minDeg_mul (laurentGrade R) hP hQ

/-- The greatest exponent is additive on products of nonzero skew Laurent operators. -/
theorem laurentSupDegree_mul {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).laurentSupDegree = P.laurentSupDegree + Q.laurentSupDegree :=
  TauCeti.GradedAlgebra.maxDeg_mul (laurentGrade R) hP hQ

/-- Products preserve monic support windows with a nonzero constant coefficient. -/
theorem isMonicWin_mul {P Q : D} {m n : ℕ}
    (hPm : P.coeff (ofAdd (m : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hPs : ∀ i : ℤ, i < 0 ∨ (m : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hQn : Q.coeff (ofAdd (n : ℤ)) = 1) (hQ0 : Q.coeff 1 ≠ 0)
    (hQs : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → Q.coeff (ofAdd i) = 0) :
    (P * Q).coeff (ofAdd ((m + n : ℕ) : ℤ)) = 1 ∧ (P * Q).coeff 1 ≠ 0 ∧
      ∀ i : ℤ, i < 0 ∨ ((m + n : ℕ) : ℤ) < i → (P * Q).coeff (ofAdd i) = 0 := by
  refine ⟨?_, ?_, fun i hi ↦ coeff_mul_eq_zero_outside hPs hQs (by omega)⟩
  · rw [Nat.cast_add, coeff_mul_add_of_upper_bounds (fun _ hi ↦ hPs _ (.inr hi))
      (fun _ hi ↦ hQs _ (.inr hi)),
      hPm, hQn, smul_one, mul_one]
  · rw [← ofAdd_zero, ← add_zero (0 : ℤ), coeff_mul_add_of_lower_bounds (fun _ hi ↦ hPs _ (.inl hi))
      (fun _ hi ↦ hQs _ (.inl hi)), ofAdd_zero, one_smul]; exact mul_ne_zero hP0 hQ0

/-- A lower support bound of a nonzero product bounds the sum of the least exponents. -/
theorem le_laurentInfDegree_add_of_mul_eq {A B P : D} {m : ℤ} (hAB : A * B = P)
    (ha : A ≠ 0) (hb : B ≠ 0) (hp : ∀ i < m, P.coeff (ofAdd i) = 0) :
    m ≤ A.laurentInfDegree + B.laurentInfDegree := by
  have hn := coeff_laurentInfDegree_ne_zero (mul_ne_zero ha hb)
  rw [laurentInfDegree_mul ha hb, hAB] at hn
  exact le_of_not_gt fun h ↦ hn (hp _ h)

/-- An upper support bound of a nonzero product bounds the sum of the greatest exponents. -/
theorem laurentSupDegree_add_le_of_mul_eq {A B P : D} {m : ℤ} (hAB : A * B = P)
    (ha : A ≠ 0) (hb : B ≠ 0) (hp : ∀ i, m < i → P.coeff (ofAdd i) = 0) :
    A.laurentSupDegree + B.laurentSupDegree ≤ m := by
  have hn := coeff_laurentSupDegree_ne_zero (mul_ne_zero ha hb)
  rw [laurentSupDegree_mul ha hb, hAB] at hn
  exact le_of_not_gt fun h ↦ hn (hp _ h)

omit [NoZeroDivisors R] [MulSemiringAction (Multiplicative ℤ) R] in
private theorem coeff_zero_below_of_sum_bound {A B : D} {d m i : ℤ}
    (hlo : ∀ j < d, A.coeff (ofAdd j) = 0) (hd : A.coeff (ofAdd d) ≠ 0)
    (hs : A ≠ 0 → B ≠ 0 → m + d ≤ A.laurentInfDegree + B.laurentInfDegree)
    (hi : i < m) : B.coeff (ofAdd i) = 0 := by
  by_contra h0
  have ha : A ≠ 0 := fun h ↦ hd (by simp [h])
  have hb : B ≠ 0 := fun h ↦ h0 (by simp [h])
  have he : A.laurentInfDegree = d :=
    (laurentInfDegree_eq_iff ha).mpr ⟨hd, hlo⟩
  have hi' := laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero h0
  have := hs ha hb
  omega

omit [NoZeroDivisors R] [MulSemiringAction (Multiplicative ℤ) R] in
private theorem coeff_zero_above_of_sum_bound {A B : D} {d m i : ℤ}
    (hhi : ∀ j, d < j → A.coeff (ofAdd j) = 0) (hd : A.coeff (ofAdd d) ≠ 0)
    (hs : A ≠ 0 → B ≠ 0 → A.laurentSupDegree + B.laurentSupDegree ≤ m + d)
    (hi : m < i) : B.coeff (ofAdd i) = 0 := by
  by_contra h0
  have ha : A ≠ 0 := fun h ↦ hd (by simp [h])
  have hb : B ≠ 0 := fun h ↦ h0 (by simp [h])
  have he : A.laurentSupDegree = d :=
    (laurentSupDegree_eq_iff ha).mpr ⟨hd, hhi⟩
  have hi' := laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero h0
  have := hs ha hb
  omega

/-- An exact lower bound on the left factor turns a lower bound on the product
into a lower bound on the right factor. -/
theorem coeff_eq_zero_of_mul_eq_of_left_lowest_ne_zero {A B P : D} {d m : ℤ} (hAB : A * B = P)
    (hAlo : ∀ i < d, A.coeff (ofAdd i) = 0) (hA0 : A.coeff (ofAdd d) ≠ 0)
    (hPlo : ∀ i < m + d, P.coeff (ofAdd i) = 0) {i : ℤ} (hi : i < m) : B.coeff (ofAdd i) = 0 := by
  exact coeff_zero_below_of_sum_bound hAlo hA0
    (fun ha hb ↦ le_laurentInfDegree_add_of_mul_eq hAB ha hb hPlo) hi

/-- An exact lower bound on the right factor turns a lower bound on the product
into a lower bound on the left factor. -/
theorem coeff_eq_zero_of_mul_eq_of_right_lowest_ne_zero {A B P : D} {d m : ℤ} (hAB : A * B = P)
    (hBlo : ∀ i < d, B.coeff (ofAdd i) = 0) (hB0 : B.coeff (ofAdd d) ≠ 0)
    (hPlo : ∀ i < m + d, P.coeff (ofAdd i) = 0) {i : ℤ} (hi : i < m) : A.coeff (ofAdd i) = 0 := by
  exact coeff_zero_below_of_sum_bound hBlo hB0 (fun hb ha ↦ by
    rw [add_comm B.laurentInfDegree]
    exact le_laurentInfDegree_add_of_mul_eq hAB ha hb hPlo) hi

/-- An exact upper bound on the right factor turns an upper bound on the product
into an upper bound on the left factor. -/
theorem coeff_eq_zero_of_mul_eq_of_right_leading_ne_zero {A B P : D} {d m : ℤ} (hAB : A * B = P)
    (hBhi : ∀ i, d < i → B.coeff (ofAdd i) = 0) (hBd : B.coeff (ofAdd d) ≠ 0)
    (hPhi : ∀ i, m + d < i → P.coeff (ofAdd i) = 0) {i : ℤ} (hi : m < i) :
    A.coeff (ofAdd i) = 0 := by
  exact coeff_zero_above_of_sum_bound hBhi hBd (fun hb ha ↦ by
    rw [add_comm B.laurentSupDegree]
    exact laurentSupDegree_add_le_of_mul_eq hAB ha hb hPhi) hi

/-- An exact upper bound on the left factor turns an upper bound on the product
into an upper bound on the right factor. -/
theorem coeff_eq_zero_of_mul_eq_of_left_leading_ne_zero {A B P : D} {d m : ℤ} (hAB : A * B = P)
    (hAhi : ∀ i, d < i → A.coeff (ofAdd i) = 0) (hAd : A.coeff (ofAdd d) ≠ 0)
    (hPhi : ∀ i, d + m < i → P.coeff (ofAdd i) = 0) {i : ℤ} (hi : m < i) :
    B.coeff (ofAdd i) = 0 := by
  exact coeff_zero_above_of_sum_bound hAhi hAd (fun ha hb ↦ by
    rw [add_comm m]
    exact laurentSupDegree_add_le_of_mul_eq hAB ha hb hPhi) hi

/-- Support width is additive under multiplication of nonzero skew Laurent operators. -/
theorem degWidth_mul {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).degWidth = P.degWidth + Q.degWidth := by
  rw [degWidth_eq_graded, degWidth_eq_graded, degWidth_eq_graded,
    TauCeti.GradedAlgebra.degWidth_mul _ hP hQ]
  exact Int.toNat_add (TauCeti.GradedAlgebra.degWidth_nonneg _ _)
    (TauCeti.GradedAlgebra.degWidth_nonneg _ _)

/-- A unit of a skew Laurent operator ring over a semiring without zero divisors has support
width zero. -/
theorem degWidth_eq_zero_of_isUnit {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : IsUnit P) : P.degWidth = 0 := by
  rw [degWidth_eq_graded, TauCeti.GradedAlgebra.degWidth_of_isUnit _ hP]
  rfl

end NoZeroDivisors

section DivisionSemiring

variable {L : Type*} [DivisionSemiring L] [MulSemiringAction (Multiplicative ℤ) L]

/-- A skew Laurent operator over a division semiring is a unit exactly when it is nonzero of
support width zero. -/
theorem isUnit_iff_ne_zero_and_degWidth_eq_zero {P : SkewMonoidAlgebra L (Multiplicative ℤ)} :
    IsUnit P ↔ P ≠ 0 ∧ P.degWidth = 0 := by
  refine ⟨fun hP ↦ ⟨hP.ne_zero, degWidth_eq_zero_of_isUnit hP⟩, fun ⟨hP, hw⟩ ↦ ?_⟩
  obtain ⟨a, c, hc, rfl⟩ := (degWidth_eq_zero_iff_exists_single hP).mp hw
  exact isUnit_single (Group.isUnit a) hc.isUnit

end DivisionSemiring

end SkewMonoidAlgebra
