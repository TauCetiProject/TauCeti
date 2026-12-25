/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Analysis.FunctionalSpaces.C1Jet.Comp
public import TauCeti.Analysis.Normed.Operator.BoundedLinearMaps

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Products of C¹ jets

Let `A` be a real normed algebra, for instance `ℝ` or `ℂ`. The `A`-valued C¹ jets on a compact set
`K` multiply by the Leibniz rule: the product of `(f, Df)` and `(g, Dg)` has value `f g` and
derivative `f • Dg + Df <• g`, that is `v ↦ f (Dg v) + (Df v) g`. With the constant jet `1` this
makes the jets a ring, and the norm `‖f‖_∞ + ‖D‖_∞` is submultiplicative:

`‖f g‖_∞ + ‖D (f g)‖_∞ ≤ ‖f‖_∞ ‖g‖_∞ + ‖f‖_∞ ‖Dg‖_∞ + ‖Df‖_∞ ‖g‖_∞ ≤ ‖(f, Df)‖ ‖(g, Dg)‖`.

So the jets form a normed algebra, a Banach algebra when `A` is complete, and commutative when
`A` is. No convexity of
`K` is needed: the segment identity of the product follows from the product rule along each
segment in `K`.

Multiplication commutes with pullback by C¹ maps. Together with the pullback bound, the
submultiplicative norm bounds the weighted composition operators `f ↦ w · (f ∘ Φ)` on C¹ jets,
the summands of transfer operators, by `‖w‖ max 1 ‖DΦ‖_∞`.

## Main definitions

* `TauCeti.C1Jet.instNormedRing`: the jets with values in a real normed algebra form a normed
  ring under the Leibniz product.
* `TauCeti.C1Jet.instNormedAlgebra`: they form a normed `𝕜`-algebra when `A` is one.
* `TauCeti.C1Jet.instNormedCommRing`: they are commutative when `A` is.

## Main results

* `TauCeti.C1Jet.value_mul`, `TauCeti.C1Jet.deriv_mul_apply`: the pointwise Leibniz rule.
* `TauCeti.C1Jet.deriv_mul'` and `TauCeti.C1Jet.deriv_mul`: the identity of continuous
  derivative fields, in general and for commutative targets respectively.
* `TauCeti.C1Jet.norm_deriv_mul_le`: `‖D (f g)‖_∞ ≤ ‖f‖_∞ ‖Dg‖_∞ + ‖Df‖_∞ ‖g‖_∞`.
* `TauCeti.C1Jet.mul_comp`: pullback is multiplicative.

## References

* A. Gamburd, M. Magee, R. Ronan, *An asymptotic formula for integer points on Markoff–Hurwitz
  varieties*, Ann. of Math. 190 (2019), Lemma 46 and the proof of Lemma 38, where the bound
  `‖f g‖_{C¹} ≤ ‖f‖_{C¹} ‖g‖_{C¹}` is used for complex-valued `C¹` functions.
-/

public section

noncomputable section

open scoped RightActions

namespace TauCeti.C1Jet

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} [CompactSpace K]

section One

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace 𝕜 A]
  [SMulCommClass ℝ 𝕜 A] [One A]

/-- The constant jet `1`, with value `1` and derivative `0`. -/
instance instOne : One (C1Jet 𝕜 K A) where
  one := mk 1 0 fun x y h ↦ by simp

@[simp]
theorem value_one : (1 : C1Jet 𝕜 K A).value = 1 :=
  value_mk _ _ _

@[simp]
theorem deriv_one : (1 : C1Jet 𝕜 K A).deriv = 0 :=
  deriv_mk _ _ _

/-- On a nonempty set, the constant jet `1` has norm `1`. -/
instance instNormOneClass [Nonempty K] [NormOneClass A] : NormOneClass (C1Jet 𝕜 K A) where
  norm_one := by
    rw [norm_def, value_one, deriv_one, norm_one, norm_zero (E := C(K, E →L[ℝ] A)), add_zero]

variable [CompleteSpace A] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {J : Set F} [CompactSpace J]

/-- Pullback by a C¹ map preserves the constant jet `1`. -/
@[simp]
theorem one_comp (Φ : C1Jet ℝ K F) (hK : Convex ℝ K) (hJ : Convex ℝ J)
    (hΦ : ∀ x : K, Φ.value x ∈ J) :
    (1 : C1Jet 𝕜 J A).comp Φ hK hJ hΦ = 1 := by
  ext x : 2 <;> simp

end One

section Ring

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A]

/-- The product of jets, by the Leibniz rule: the value is `f g` and the derivative is
`f • Dg + Df <• g`, that is `v ↦ f (Dg v) + (Df v) g`. -/
instance instMul : Mul (C1Jet 𝕜 K A) where
  mul j k := mk (j.value * k.value)
    ⟨fun x ↦ j.value x • k.deriv x + j.deriv x <• k.value x, by
      have h (x : K) : j.value x • k.deriv x + j.deriv x <• k.value x =
          (ContinuousLinearMap.mul ℝ A (j.value x)).comp (k.deriv x) +
            ((ContinuousLinearMap.mul ℝ A).flip (k.value x)).comp (j.deriv x) := by
        ext v
        simp
      simp only [h]
      fun_prop⟩
    fun x y h ↦ by
      by_cases hA : CompleteSpace A
      swap
      · -- Without completeness every integral vanishes, so jets are constant along segments.
        have hj := j.sub_eq_integral h
        have hk := k.sub_eq_integral h
        rw [MeasureTheory.integral_of_not_completeSpace hA, sub_eq_zero] at hj hk ⊢
        simp [hj, hk]
      -- Along the segment `[x, y] ⊆ K`, extensions of the two values have the derivative
      -- components as derivatives within the segment, so the product rule and the fundamental
      -- theorem of calculus give the segment identity of the product.
      classical
      let gj : E → A := Function.extend Subtype.val j.value 0
      let gk : E → A := Function.extend Subtype.val k.value 0
      have hgj (z : K) : gj z = j.value z := Subtype.val_injective.extend_apply _ _ _
      have hgk (z : K) : gk z = k.value z := Subtype.val_injective.extend_apply _ _ _
      have hv (z : K) : (j.value * k.value) z = (gj * gk) z := by
        simp [hgj, hgk]
      rw [hv, hv]
      refine sub_eq_integral_of_hasFDerivWithinAt h fun z hz ↦ ?_
      have hS := convex_segment (𝕜 := ℝ) (x : E) y
      have := (j.hasFDerivWithinAt_of_subset hS h hgj z hz).mul'
        (k.hasFDerivWithinAt_of_subset hS h hgk z hz)
      rwa [hgj, hgk] at this

@[simp]
theorem value_mul (j k : C1Jet 𝕜 K A) : (j * k).value = j.value * k.value :=
  value_mk _ _ _

/-- **The Leibniz rule**: `D (f g) = f • Dg + Df <• g`. -/
@[simp]
theorem deriv_mul_apply (j k : C1Jet 𝕜 K A) (x : K) :
    (j * k).deriv x = j.value x • k.deriv x + j.deriv x <• k.value x := by
  -- By definition, `j * k` is the jet `mk` of the Leibniz pair.
  rw [show j * k = mk _ _ _ from rfl, deriv_mk, ContinuousMap.coe_mk]

/-- The Leibniz rule as an equality of continuous maps, with the second factor acting
on the right through the opposite algebra. -/
theorem deriv_mul' (j k : C1Jet 𝕜 K A) :
    (j * k).deriv = j.value • k.deriv +
      (MulOpposite.opHomeomorph.toContinuousMap.comp k.value) • j.deriv := by
  ext x
  simp

/-- The jets with values in a real normed algebra form a ring under the Leibniz product. -/
instance instRing : Ring (C1Jet 𝕜 K A) where
  __ := instNormedAddCommGroup.toAddCommGroup
  mul_assoc j k l := by
    ext x : 2
    · simp [mul_assoc]
    · ext v
      simp [mul_assoc, add_assoc]
  one_mul j := by ext x : 2 <;> simp
  mul_one j := by ext x : 2 <;> simp
  left_distrib j k l := by
    ext x : 2
    · simp [mul_add]
    · ext v
      simp [mul_add]
      abel
  right_distrib j k l := by
    ext x : 2
    · simp [add_mul]
    · ext v
      simp [add_mul]
      abel
  zero_mul j := by ext x : 2 <;> simp
  mul_zero j := by ext x : 2 <;> simp

variable (𝕜 K A) in
/-- The value component of a jet, as a ring homomorphism. -/
def valueRingHom : C1Jet 𝕜 K A →+* C(K, A) where
  toFun := value
  map_one' := value_one
  map_mul' := value_mul
  map_zero' := value_zero
  map_add' := value_add

@[simp]
theorem valueRingHom_apply (j : C1Jet 𝕜 K A) : valueRingHom 𝕜 K A j = j.value :=
  (rfl)

@[simp]
theorem value_pow (j : C1Jet 𝕜 K A) (n : ℕ) : (j ^ n).value = j.value ^ n :=
  map_pow (valueRingHom 𝕜 K A) j n

@[simp]
theorem value_natCast (n : ℕ) : (n : C1Jet 𝕜 K A).value = n :=
  map_natCast (valueRingHom 𝕜 K A) n

@[simp]
theorem value_intCast (n : ℤ) : (n : C1Jet 𝕜 K A).value = n :=
  map_intCast (valueRingHom 𝕜 K A) n

@[simp]
theorem deriv_natCast (n : ℕ) : (n : C1Jet 𝕜 K A).deriv = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp]
theorem deriv_intCast (n : ℤ) : (n : C1Jet 𝕜 K A).deriv = 0 := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [Int.cast_negSucc, -Nat.cast_add]

@[simp]
theorem value_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : C1Jet 𝕜 K A).value = ofNat(n) :=
  value_natCast n

@[simp]
theorem deriv_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : C1Jet 𝕜 K A).deriv = 0 :=
  deriv_natCast n

/-- The derivative part of the Leibniz bound: `‖D (f g)‖_∞ ≤ ‖f‖_∞ ‖Dg‖_∞ + ‖Df‖_∞ ‖g‖_∞`. -/
theorem norm_deriv_mul_le (j k : C1Jet 𝕜 K A) :
    ‖(j * k).deriv‖ ≤ ‖j.value‖ * ‖k.deriv‖ + ‖j.deriv‖ * ‖k.value‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  rw [deriv_mul_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_smul_le _ _).trans (mul_le_mul
      (j.value.norm_coe_le_norm x) (k.deriv.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))
  · grw [ContinuousLinearMap.opNorm_smul_le, MulOpposite.norm_op, mul_comm,
      j.deriv.norm_coe_le_norm x, k.value.norm_coe_le_norm x]

/-- The jets with values in a real normed algebra form a normed ring: the norm
`‖f‖_∞ + ‖Df‖_∞` is submultiplicative, `‖f g‖ ≤ ‖f‖ ‖g‖`. -/
instance instNormedRing : NormedRing (C1Jet 𝕜 K A) where
  __ := instNormedAddCommGroup
  __ := instRing
  norm_mul_le j k := by
    rw [norm_def, norm_def, norm_def]
    have h₁ : ‖(j * k).value‖ ≤ ‖j.value‖ * ‖k.value‖ := by
      rw [value_mul]
      exact norm_mul_le _ _
    have h₂ := norm_deriv_mul_le j k
    have := mul_nonneg (norm_nonneg j.deriv) (norm_nonneg k.deriv)
    nlinarith

/-- The jet of a product of functions that are `C¹` on `K` is the product of their jets. -/
theorem ofContDiffOn_mul [CompleteSpace A] (hKu : UniqueDiffOn ℝ K) {f g : E → A}
    (hf : ContDiffOn ℝ 1 f K) (hg : ContDiffOn ℝ 1 g K) :
    ofContDiffOn 𝕜 hKu (hf.mul hg) = ofContDiffOn 𝕜 hKu hf * ofContDiffOn 𝕜 hKu hg := by
  ext x : 2
  · simp
  · simp only [deriv_ofContDiffOn_apply, deriv_mul_apply, value_ofContDiffOn_apply]
    exact fderivWithin_mul' (hKu x x.property)
      (hf.differentiableOn one_ne_zero x x.property) (hg.differentiableOn one_ne_zero x x.property)

variable [CompleteSpace A] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {J : Set F} [CompactSpace J]

/-- Pullback by a C¹ map is multiplicative. -/
@[simp]
theorem mul_comp (j k : C1Jet 𝕜 J A) (Φ : C1Jet ℝ K F) (hK : Convex ℝ K) (hJ : Convex ℝ J)
    (hΦ : ∀ x : K, Φ.value x ∈ J) :
    (j * k).comp Φ hK hJ hΦ = j.comp Φ hK hJ hΦ * k.comp Φ hK hJ hΦ := by
  ext x : 2
  · simp
  · ext v
    simp

end Ring

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra 𝕜 A] [SMulCommClass ℝ 𝕜 A]

/-- The jets with values in a normed `𝕜`-algebra form a normed `𝕜`-algebra. -/
instance instNormedAlgebra : NormedAlgebra 𝕜 (C1Jet 𝕜 K A) where
  __ := Algebra.ofModule
    (fun c j k ↦ by
      ext x : 2
      · simp
      · ext v
        simp [smul_add])
    (fun c j k ↦ by
      ext x : 2
      · simp
      · ext v
        simp [smul_add])
  norm_smul_le := norm_smul_le

@[simp]
theorem value_algebraMap (c : 𝕜) :
    (algebraMap 𝕜 (C1Jet 𝕜 K A) c).value = algebraMap 𝕜 C(K, A) c := by
  rw [Algebra.algebraMap_eq_smul_one, value_smul, value_one, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem deriv_algebraMap (c : 𝕜) : (algebraMap 𝕜 (C1Jet 𝕜 K A) c).deriv = 0 := by
  ext x : 1
  simp [Algebra.algebraMap_eq_smul_one]

end Algebra

section CommRing

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [NormedSpace 𝕜 A]
  [SMulCommClass ℝ 𝕜 A]

/-- For a commutative target both terms of the Leibniz rule use the left action. -/
@[simp]
theorem deriv_mul (j k : C1Jet 𝕜 K A) :
    (j * k).deriv = j.value • k.deriv + k.value • j.deriv := by
  ext x
  simp

/-- The jets with values in a commutative real normed algebra form a commutative normed ring. -/
instance instNormedCommRing : NormedCommRing (C1Jet 𝕜 K A) where
  __ := instNormedRing
  mul_comm j k := by
    ext x : 2
    · simp [mul_comm]
    · ext v
      simp [add_comm]

end CommRing

end TauCeti.C1Jet
