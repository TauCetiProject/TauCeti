/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.NumberTheory.Markoff.Rotation

import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.RingTheory.QuadraticAlgebra
import TauCeti.Algebra.QuadraticAlgebra.Split
import TauCeti.Data.Fin.Basic
import TauCeti.FieldTheory.Finite.NormOne

/-!
# Parametrizing Markoff–Hurwitz conic sections

Fix the coordinate `x i = a` of a point on the Markoff–Hurwitz surface
`x₀² + x₁² + x₂² = c x₀ x₁ x₂ + k`, and put `s = c a`. The two other coordinates `(b, y)` then
satisfy `b² - s b y + y² = k - a²`, whose left side is the norm of `b - y ω` in the quadratic
algebra `A = QuadraticAlgebra R (-1) s`, where `ω² = s ω - 1`. So the conic section
`markoffHurwitzConic c k i a` is the set of elements of `A` of norm `k - a²`, unless
`a = k = 0`, where the origin is excluded from the conic
(`TauCeti.markoffHurwitzConicEquivNorm`). Under this identification the rotation about `i`, which
acts on `(b, y)` by the matrix `!![0, 1; -1, s]` of characteristic polynomial `X² - s X + 1`,
becomes multiplication by `ω`.

Over a field `K` the shape of `A` decides the shape of the conic. If `X² - s X + 1` has two
distinct roots `λ` and `λ⁻¹` in `K`, then `A ≃ K × K` with the norm becoming the product of the
two coordinates, so for `a² ≠ k` the conic is a copy of `Kˣ` on which the rotation acts by
multiplication by `λ` (`TauCeti.markoffHurwitzConicEquivUnits`). If instead the polynomial has
no root in `K`, then `A` is a quadratic field extension of `K`, and the conic is a level set of
its norm. Over a finite field with `q` elements this gives the slice sizes `q - 1` in the split
case (`TauCeti.natCard_markoffHurwitzConic_of_root`) and `q + 1` in the nonsplit case
(`TauCeti.natCard_markoffHurwitzConic_of_forall_ne_zero`), the inputs for counting rotation
orbits on the Markoff surface over `𝔽_p`.

## Main definitions

* `TauCeti.markoffHurwitzConicEquivNorm`: the conic section `x i = a` at level `k` as the elements
  of norm `k - a²` of `QuadraticAlgebra R (-1) (c * a)`.
* `TauCeti.markoffHurwitzConicEquivUnits`: over a field, the split conic section as `Kˣ`.

## Main results

* `TauCeti.markoffHurwitzConicEquivNorm_markoffHurwitzConicRotation`: the rotation is
  multiplication by `ω`.
* `TauCeti.markoffHurwitzConicEquivUnits_markoffHurwitzConicRotation`: on a split conic section
  the rotation is multiplication by the eigenvalue `λ`.
* `TauCeti.natCard_markoffHurwitzConic_of_root` and
  `TauCeti.natCard_markoffHurwitzConic_of_forall_ne_zero`: over `𝔽_q`, a split conic section has
  `q - 1` points and a nonsplit one `q + 1`.

## References

* J. Bourgain, A. Gamburd and P. Sarnak, *Markoff surfaces and strong approximation: 1*,
  arXiv:1607.01530, §2.
* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. 199 (2024), 301–443, §5.3.
-/

public section

namespace TauCeti

open QuadraticAlgebra

section CommRing

variable {R : Type*}

/-- The triple with coordinate `a` at `i` and the next two coordinates `b` and `y`. -/
private def tripleAt (i : Fin 3) (a b y : R) : Fin 3 → R :=
  fun j ↦ ![a, b, y] (j - i)

@[simp] private theorem tripleAt_self (i : Fin 3) (a b y : R) : tripleAt i a b y i = a := by
  simp [tripleAt]

@[simp] private theorem tripleAt_add_one (i : Fin 3) (a b y : R) :
    tripleAt i a b y (i + 1) = b := by
  simp [tripleAt]

@[simp] private theorem tripleAt_add_two (i : Fin 3) (a b y : R) :
    tripleAt i a b y (i + 2) = y := by
  simp [tripleAt]

variable [CommRing R]

/-- A triple whose coordinate `i` is `a` lies on the Markoff–Hurwitz surface of coefficient `c`
and level `k` exactly when its two other coordinates `b = x (i + 1)` and `y = x (i + 2)` give an
element `b - y ω` of norm `k - a²` in `QuadraticAlgebra R (-1) (c * a)`. -/
theorem mem_markoffHurwitzSet_three_iff_norm_eq {c k a : R} {i : Fin 3} {x : Fin 3 → R}
    (hx : x i = a) :
    x ∈ markoffHurwitzSet 3 c k ↔
      norm (⟨x (i + 1), -x (i + 2)⟩ : QuadraticAlgebra R (-1) (c * a)) = k - a ^ 2 := by
  subst hx
  rw [mem_markoffHurwitzSet, norm_def]
  fin_cases i <;>
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] <;>
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- **The conic section as a norm level set.** The nonzero points of the Markoff–Hurwitz surface
of coefficient `c` and level `k` with `x i = a` correspond to the elements of norm `k - a²` of
`QuadraticAlgebra R (-1) (c * a)`, by sending `x` to `x (i + 1) - x (i + 2) ω`. The hypothesis
excludes only `a = k = 0`, where the origin would correspond to `0`. -/
def markoffHurwitzConicEquivNorm (c k : R) (i : Fin 3) (a : R) (ha : a ≠ 0 ∨ k ≠ 0) :
    markoffHurwitzConic c k i a ≃
      {z : QuadraticAlgebra R (-1) (c * a) // norm z = k - a ^ 2} where
  toFun x := ⟨⟨x.val (i + 1), -x.val (i + 2)⟩,
    (mem_markoffHurwitzSet_three_iff_norm_eq (mem_markoffHurwitzConic_iff.1 x.property).2.2).1
      (mem_markoffHurwitzConic_iff.1 x.property).1⟩
  invFun z := ⟨tripleAt i a z.val.re (-z.val.im), by
    refine mem_markoffHurwitzConic_iff.2
      ⟨(mem_markoffHurwitzSet_three_iff_norm_eq (tripleAt_self i a _ _)).2 ?_, fun h ↦ ?_,
        tripleAt_self i a _ _⟩
    · simpa using z.property
    · have h₀ := congrFun h i
      have h₁ := congrFun h (i + 1)
      have h₂ := congrFun h (i + 2)
      simp only [tripleAt_self, tripleAt_add_one, tripleAt_add_two, Pi.zero_apply,
        neg_eq_zero] at h₀ h₁ h₂
      have hz : z.val = 0 := QuadraticAlgebra.ext h₁ h₂
      have := z.property
      rw [hz, QuadraticAlgebra.norm_zero, h₀] at this
      exact ha.elim (· h₀) fun hk ↦ hk (by linear_combination -this)⟩
  left_inv x := Subtype.ext <| funext_fin_three i
    (by simp [(mem_markoffHurwitzConic_iff.1 x.property).2.2]) (by simp) (by simp)
  right_inv z := Subtype.ext <| QuadraticAlgebra.ext (by simp) (by simp)

variable {c k : R} {i : Fin 3} {a : R} {ha : a ≠ 0 ∨ k ≠ 0}

/-- The real part of the norm coordinate of a point is its coordinate `i + 1`. -/
@[simp] theorem re_markoffHurwitzConicEquivNorm (x : markoffHurwitzConic c k i a) :
    (markoffHurwitzConicEquivNorm c k i a ha x : QuadraticAlgebra R (-1) (c * a)).re =
      (x : Fin 3 → R) (i + 1) := (rfl)

/-- The imaginary part of the norm coordinate of a point is minus its coordinate `i + 2`. -/
@[simp] theorem im_markoffHurwitzConicEquivNorm (x : markoffHurwitzConic c k i a) :
    (markoffHurwitzConicEquivNorm c k i a ha x : QuadraticAlgebra R (-1) (c * a)).im =
      -(x : Fin 3 → R) (i + 2) := (rfl)

/-- The point attached to an element of norm `k - a²` has coordinate `a` at `i`. -/
@[simp] theorem markoffHurwitzConicEquivNorm_symm_apply_self
    (z : {z : QuadraticAlgebra R (-1) (c * a) // norm z = k - a ^ 2}) :
    ((markoffHurwitzConicEquivNorm c k i a ha).symm z : Fin 3 → R) i = a :=
  tripleAt_self i a _ _

/-- The point attached to `z` has coordinate `z.re` at `i + 1`. -/
@[simp] theorem markoffHurwitzConicEquivNorm_symm_apply_add_one
    (z : {z : QuadraticAlgebra R (-1) (c * a) // norm z = k - a ^ 2}) :
    ((markoffHurwitzConicEquivNorm c k i a ha).symm z : Fin 3 → R) (i + 1) =
      (z : QuadraticAlgebra R (-1) (c * a)).re :=
  tripleAt_add_one i a _ _

/-- The point attached to `z` has coordinate `-z.im` at `i + 2`. -/
@[simp] theorem markoffHurwitzConicEquivNorm_symm_apply_add_two
    (z : {z : QuadraticAlgebra R (-1) (c * a) // norm z = k - a ^ 2}) :
    ((markoffHurwitzConicEquivNorm c k i a ha).symm z : Fin 3 → R) (i + 2) =
      -(z : QuadraticAlgebra R (-1) (c * a)).im :=
  tripleAt_add_two i a _ _

/-- **The rotation is multiplication by `ω`.** Under `markoffHurwitzConicEquivNorm`, the
rotation about `i` acts on `QuadraticAlgebra R (-1) (c * a)` as multiplication by `ω`. -/
theorem markoffHurwitzConicEquivNorm_markoffHurwitzConicRotation
    (x : markoffHurwitzConic c k i a) :
    (markoffHurwitzConicEquivNorm c k i a ha (markoffHurwitzConicRotation c k i a x) :
        QuadraticAlgebra R (-1) (c * a)) =
      ω * (markoffHurwitzConicEquivNorm c k i a ha x : QuadraticAlgebra R (-1) (c * a)) := by
  have hx : (x : Fin 3 → R) i = a := (mem_markoffHurwitzConic_iff.1 x.property).2.2
  ext <;> simp [hx, sub_eq_add_neg]

/-- The `n`-th power of the rotation is multiplication by `ω ^ n`. -/
theorem markoffHurwitzConicEquivNorm_markoffHurwitzConicRotation_pow (n : ℕ)
    (x : markoffHurwitzConic c k i a) :
    (markoffHurwitzConicEquivNorm c k i a ha ((markoffHurwitzConicRotation c k i a ^ n) x) :
        QuadraticAlgebra R (-1) (c * a)) =
      ω ^ n * (markoffHurwitzConicEquivNorm c k i a ha x : QuadraticAlgebra R (-1) (c * a)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (markoffHurwitzConicRotation c k i a), Equiv.Perm.mul_apply,
      markoffHurwitzConicEquivNorm_markoffHurwitzConicRotation, ih, ← mul_assoc, ← pow_succ']

end CommRing

section Field

variable {K : Type*} [Field K] {c k a l : K}

/-- If `a² ≠ k`, the coordinate `a` and the level `k` are not both zero. -/
private theorem ne_zero_or_ne_zero_of_sq_ne (hk : a ^ 2 ≠ k) : a ≠ 0 ∨ k ≠ 0 := by
  by_contra! h
  exact hk (by rw [h.1, h.2]; ring)

/-- A root `l` of `X² - s X + 1` with `s² ≠ 4` differs from the other root `s - l` by a unit. -/
private theorem isUnit_sub_sub (hl : l ^ 2 - c * a * l + 1 = 0) (hs : (c * a) ^ 2 ≠ 4) :
    IsUnit (l - (c * a - l)) :=
  isUnit_iff_ne_zero.2 fun h ↦ hs (by linear_combination (2 * l - c * a) * h - 4 * hl)

/-- The splitting of `QuadraticAlgebra K (-1) (c * a)` by evaluation at the roots `l` and
`c * a - l` of `X² - c a X + 1`. -/
private noncomputable def splitByRoot (hl : l ^ 2 - c * a * l + 1 = 0)
    (hs : (c * a) ^ 2 ≠ 4) : QuadraticAlgebra K (-1) (c * a) ≃ₐ[K] K × K :=
  algEquivProdOfRoots l (c * a - l) (isUnit_sub_sub hl hs).unit (isUnit_sub_sub hl hs).unit_spec
    (by linear_combination -hl) (by ring)

private theorem splitByRoot_apply (hl : l ^ 2 - c * a * l + 1 = 0) (hs : (c * a) ^ 2 ≠ 4)
    (z : QuadraticAlgebra K (-1) (c * a)) :
    splitByRoot hl hs z = (z.re + l * z.im, z.re + (c * a - l) * z.im) :=
  algEquivProdOfRoots_apply ..

private theorem norm_eq_splitByRoot (hl : l ^ 2 - c * a * l + 1 = 0) (hs : (c * a) ^ 2 ≠ 4)
    (z : QuadraticAlgebra K (-1) (c * a)) :
    norm z = (splitByRoot hl hs z).1 * (splitByRoot hl hs z).2 :=
  norm_eq_fst_mul_snd_of_algHom_prod (splitByRoot hl hs) (splitByRoot hl hs).injective z

/-- **The split conic section as `Kˣ`.** If `l` is a root of `X² - c a X + 1` with `(c a)² ≠ 4`,
so that the rotation about `i` has the two distinct eigenvalues `l` and `l⁻¹` in `K`, and
`a² ≠ k`, then the conic section `x i = a` at level `k` is a copy of `Kˣ`, through the
eigencoordinate `x ↦ x (i + 1) - l * x (i + 2)`. -/
noncomputable def markoffHurwitzConicEquivUnits (i : Fin 3) (hl : l ^ 2 - c * a * l + 1 = 0)
    (hs : (c * a) ^ 2 ≠ 4) (hk : a ^ 2 ≠ k) : markoffHurwitzConic c k i a ≃ Kˣ :=
  have hk' : k - a ^ 2 ≠ 0 := sub_ne_zero.2 hk.symm
  (markoffHurwitzConicEquivNorm c k i a (ne_zero_or_ne_zero_of_sq_ne hk)).trans
    { toFun z := Units.mk0 (splitByRoot hl hs z).1 fun h ↦ hk' <| by
        rw [← z.property, norm_eq_splitByRoot hl hs, h, zero_mul]
      invFun t := ⟨(splitByRoot hl hs).symm (t, (k - a ^ 2) / t), by
        rw [norm_eq_splitByRoot hl hs, AlgEquiv.apply_symm_apply]
        field_simp⟩
      left_inv z := by
        refine Subtype.ext <| (splitByRoot hl hs).symm_apply_eq.2 <| Prod.ext rfl ?_
        have hz := z.property
        rw [norm_eq_splitByRoot hl hs] at hz
        have h₁ : (splitByRoot hl hs z).1 ≠ 0 := fun h ↦ hk' (by rw [← hz, h, zero_mul])
        simp only [Units.val_mk0]
        field_simp
        rw [hz]
      right_inv t := by simp }

/-- The split parametrization sends a point to its eigencoordinate `x (i + 1) - l * x (i + 2)`. -/
@[simp] theorem coe_markoffHurwitzConicEquivUnits {i : Fin 3} (hl : l ^ 2 - c * a * l + 1 = 0)
    (hs : (c * a) ^ 2 ≠ 4) (hk : a ^ 2 ≠ k) (x : markoffHurwitzConic c k i a) :
    (markoffHurwitzConicEquivUnits i hl hs hk x : K) =
      (x : Fin 3 → K) (i + 1) - l * (x : Fin 3 → K) (i + 2) := by
  simp [markoffHurwitzConicEquivUnits, splitByRoot_apply, sub_eq_add_neg]

/-- The point attached to `t ∈ Kˣ` by the split parametrization has coordinate `a` at `i`. -/
@[simp] theorem markoffHurwitzConicEquivUnits_symm_apply_self {i : Fin 3}
    (hl : l ^ 2 - c * a * l + 1 = 0) (hs : (c * a) ^ 2 ≠ 4) (hk : a ^ 2 ≠ k) (t : Kˣ) :
    ((markoffHurwitzConicEquivUnits i hl hs hk).symm t : Fin 3 → K) i = a := by
  simp [markoffHurwitzConicEquivUnits]

/-- The point attached to `t ∈ Kˣ` by the split parametrization has coordinate
`(l (k - a²) / t - (c a - l) t) / (2 l - c a)` at `i + 1`. -/
@[simp] theorem markoffHurwitzConicEquivUnits_symm_apply_add_one {i : Fin 3}
    (hl : l ^ 2 - c * a * l + 1 = 0) (hs : (c * a) ^ 2 ≠ 4) (hk : a ^ 2 ≠ k) (t : Kˣ) :
    ((markoffHurwitzConicEquivUnits i hl hs hk).symm t : Fin 3 → K) (i + 1) =
      (l * ((k - a ^ 2) / t) - (c * a - l) * t) / (2 * l - c * a) := by
  simp only [markoffHurwitzConicEquivUnits, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk,
    markoffHurwitzConicEquivNorm_symm_apply_add_one, splitByRoot, algEquivProdOfRoots_symm_apply,
    Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  ring

/-- The point attached to `t ∈ Kˣ` by the split parametrization has coordinate
`((k - a²) / t - t) / (2 l - c a)` at `i + 2`. -/
@[simp] theorem markoffHurwitzConicEquivUnits_symm_apply_add_two {i : Fin 3}
    (hl : l ^ 2 - c * a * l + 1 = 0) (hs : (c * a) ^ 2 ≠ 4) (hk : a ^ 2 ≠ k) (t : Kˣ) :
    ((markoffHurwitzConicEquivUnits i hl hs hk).symm t : Fin 3 → K) (i + 2) =
      ((k - a ^ 2) / t - t) / (2 * l - c * a) := by
  simp only [markoffHurwitzConicEquivUnits, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk,
    markoffHurwitzConicEquivNorm_symm_apply_add_two, splitByRoot, algEquivProdOfRoots_symm_apply,
    Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  ring

/-- **On a split conic section the rotation is multiplication by the eigenvalue.** Under
`markoffHurwitzConicEquivUnits`, the rotation about `i` acts on `Kˣ` as multiplication by `l`. -/
theorem markoffHurwitzConicEquivUnits_markoffHurwitzConicRotation {i : Fin 3}
    (hl : l ^ 2 - c * a * l + 1 = 0) (hs : (c * a) ^ 2 ≠ 4) (hk : a ^ 2 ≠ k)
    (x : markoffHurwitzConic c k i a) :
    (markoffHurwitzConicEquivUnits i hl hs hk (markoffHurwitzConicRotation c k i a x) : K) =
      l * markoffHurwitzConicEquivUnits i hl hs hk x := by
  have hx : (x : Fin 3 → K) i = a := (mem_markoffHurwitzConic_iff.1 x.property).2.2
  simp only [coe_markoffHurwitzConicEquivUnits, markoffHurwitzConicRotation_apply_coe,
    markoffHurwitzRotation_apply_add_one, markoffHurwitzRotation_apply_add_two, hx]
  linear_combination (x : Fin 3 → K) (i + 2) * hl

/-- The `n`-th power of the rotation acts on a split conic section as multiplication by
`l ^ n`. -/
theorem markoffHurwitzConicEquivUnits_markoffHurwitzConicRotation_pow {i : Fin 3}
    (hl : l ^ 2 - c * a * l + 1 = 0) (hs : (c * a) ^ 2 ≠ 4) (hk : a ^ 2 ≠ k) (n : ℕ)
    (x : markoffHurwitzConic c k i a) :
    (markoffHurwitzConicEquivUnits i hl hs hk ((markoffHurwitzConicRotation c k i a ^ n) x) : K) =
      l ^ n * markoffHurwitzConicEquivUnits i hl hs hk x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (markoffHurwitzConicRotation c k i a), Equiv.Perm.mul_apply,
      markoffHurwitzConicEquivUnits_markoffHurwitzConicRotation, ih, ← mul_assoc, ← pow_succ']

/-- **Split conic sections have `q - 1` points.** If `X² - c a X + 1` has a root in `K` with
`(c a)² ≠ 4`, and `a² ≠ k`, then the conic section `x i = a` at level `k` has as many points as
`Kˣ`: over a finite field with `q` elements, `q - 1` points. -/
theorem natCard_markoffHurwitzConic_of_root {i : Fin 3}
    (hl : l ^ 2 - c * a * l + 1 = 0) (hs : (c * a) ^ 2 ≠ 4) (hk : a ^ 2 ≠ k) :
    Nat.card (markoffHurwitzConic c k i a) = Nat.card K - 1 := by
  rw [Nat.card_congr (markoffHurwitzConicEquivUnits i hl hs hk), Nat.card_units]

/-- **Nonsplit conic sections have `q + 1` points.** Over a finite field with `q` elements, if
`X² - c a X + 1` has no root in the field and `a² ≠ k`, then the conic section `x i = a` at
level `k` has `q + 1` points: it is a level set of the norm of the quadratic field extension
`QuadraticAlgebra K (-1) (c * a)`. -/
theorem natCard_markoffHurwitzConic_of_forall_ne_zero [Finite K] {i : Fin 3}
    (hl : ∀ l : K, l ^ 2 - c * a * l + 1 ≠ 0) (hk : a ^ 2 ≠ k) :
    Nat.card (markoffHurwitzConic c k i a) = Nat.card K + 1 := by
  have : Fact (∀ r : K, r ^ 2 ≠ -1 + c * a * r) :=
    ⟨fun r h ↦ hl r (by linear_combination h)⟩
  have : Finite (QuadraticAlgebra K (-1) (c * a)) := Module.finite_of_finite K
  rw [Nat.card_congr (markoffHurwitzConicEquivNorm c k i a (ne_zero_or_ne_zero_of_sq_ne hk))]
  simp_rw [← Algebra.norm_quadraticAlgebra_apply]
  exact FiniteField.natCard_norm_eq (sub_ne_zero.2 hk.symm)

end Field

end TauCeti
