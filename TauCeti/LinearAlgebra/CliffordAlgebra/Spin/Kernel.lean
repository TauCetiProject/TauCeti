/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpecialOrthogonal
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Map
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic

/-!
# The kernel of the Spin action

On a subsingleton quadratic space, the Spin action is a bijection between trivial groups, so its
kernel is trivial. In particular, this describes the zero-dimensional case over a field. For a
positive-dimensional finite nondegenerate quadratic space over a field where `2` is invertible,
the kernel instead consists of the two scalar elements. The proof first shows that an even
Clifford element commuting with every generating vector is scalar, using contraction and the
exterior-algebra basis. Unitarity then restricts the scalar to `1` or `-1`.

## Main results

* `CliffordAlgebra.algebraMap_mem_spinGroup_of_isUnit`: a square root of unity lies in the Spin
  group as soon as the quadratic form takes a unit value.
* `CliffordAlgebra.mem_ker_spinToSpecialOrthogonal_of_coe_eq_algebraMap`: a scalar Spin element
  acts trivially.
* `CliffordAlgebra.mem_ker_spinToSpecialOrthogonal_iff`: a Spin element is in the kernel
exactly when it is `1` or the canonical scalar `-1`.
* `QuadraticMap.Isometry.spinGroupMap_negOne`: maps induced by quadratic isometries preserve the
  canonical scalar `-1`.
* `CliffordAlgebra.eq_or_eq_negOne_mul_of_spinToSpecialOrthogonal_eq`: two Spin elements with the
  same projection differ by at most the canonical scalar `-1`.
* `CliffordAlgebra.ker_spinToSpecialOrthogonal_eq_bot_of_subsingleton`: on a subsingleton module,
  the kernel of the Spin action is trivial.
* `CliffordAlgebra.spinToSpecialOrthogonal_bijective_of_subsingleton`: on a subsingleton module,
  the Spin action is bijective.
* `CliffordAlgebra.ker_spinToSpecialOrthogonal_eq_bot_of_finrank_eq_zero` and
  `CliffordAlgebra.spinToSpecialOrthogonal_bijective_of_finrank_eq_zero` specialize these results
  to zero-dimensional vector spaces.
* `CliffordAlgebra.card_ker_spinToSpecialOrthogonal`: the kernel of the Spin action on
  the special orthogonal group has cardinality two in positive dimension.
* `CliffordAlgebra.zmodTwoMulEquivKerSpinToSpecialOrthogonal`: the kernel is canonically
  equivalent to `Multiplicative (ZMod 2)`.
* `CliffordAlgebra.zmodTwoMulEquivKerSpinToSpecialOrthogonal_apply_ofAdd_one`: the chosen
  generator maps to the scalar `-1`.
* `CliffordAlgebra.zmodTwoMulEquivKerSpinToSpecialOrthogonal_symm_apply_negOne`: the inverse
  sends the scalar `-1` to the chosen generator.
* `QuadraticForm.commute_of_mem_ker_spinToSpecialOrthogonal` and
  `QuadraticForm.ker_spinToSpecialOrthogonal_le_center`: over any commutative ring in which `2` is
  invertible, a Spin element acting trivially commutes with the whole Clifford algebra, so the
  kernel of the Spin action is central.

## References

See H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §2.
-/

public section

namespace CliffordAlgebra

open TauCeti

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M)

section Scalar

variable {K : Type u} [Field K] [Module K M]

/-! ### Square roots of unity, and the scalar `-1`, in the Spin group -/

/-- A square root of unity belongs to the Spin group when the quadratic form is a unit on some
vector: it is the product of the two invertible vectors `ζ (Q v)⁻¹ • v` and `v`. -/
theorem algebraMap_mem_spinGroup_of_isUnit (Q : QuadraticForm R M) (v : M)
    (hvQ : IsUnit (Q v)) {ζ : R} (hζ : ζ ^ 2 = 1) :
    algebraMap R (CliffordAlgebra Q) ζ ∈ spinGroup Q := by
  let u := (IsUnit.of_pow_eq_one hζ two_ne_zero).unit
  rw [spinGroup.mem_iff]
  refine ⟨?_, ?_⟩
  · refine ⟨⟨_, unitsMap_algebraMap_mem_lipschitzGroup ⟨v, hvQ⟩ u, rfl⟩, ?_⟩
    simp [Unitary.mem_iff, ← sq, ← map_pow, hζ]
  · exact (CliffordAlgebra.even Q).algebraMap_mem ζ

/-- The scalar `-1` belongs to the Spin group when the quadratic form is a unit
on some vector. -/
theorem neg_one_mem_spinGroup_of_isUnit (Q : QuadraticForm R M) (v : M)
    (hvQ : IsUnit (Q v)) :
    (-1 : CliffordAlgebra Q) ∈ spinGroup Q := by
  simpa using algebraMap_mem_spinGroup_of_isUnit Q v hvQ (ζ := -1) neg_one_sq

/-- The scalar `-1` belongs to the Spin group of a nonzero quadratic form over a field. -/
theorem neg_one_mem_spinGroup (Q : QuadraticForm K M) (hQ : Q ≠ 0) :
    (-1 : CliffordAlgebra Q) ∈ spinGroup Q := by
  obtain ⟨v, hv⟩ := QuadraticMap.exists_isUnit_of_ne_zero hQ
  exact neg_one_mem_spinGroup_of_isUnit Q v hv

namespace spinGroup

/-- The canonical scalar `-1` in the Spin group of a nonzero quadratic form over a field. -/
def negOne (Q : QuadraticForm K M) (hQ : Q ≠ 0) : spinGroup Q :=
  ⟨-1, neg_one_mem_spinGroup Q hQ⟩

/-- The underlying Clifford element of `spinGroup.negOne` is the scalar `-1`. -/
@[simp]
theorem coe_negOne (Q : QuadraticForm K M) (hQ : Q ≠ 0) :
    (negOne Q hQ : CliffordAlgebra Q) = -1 :=
  (rfl)

/-- The canonical scalar `-1` squares to the identity. -/
@[simp]
theorem negOne_mul_self (Q : QuadraticForm K M) (hQ : Q ≠ 0) :
    negOne Q hQ * negOne Q hQ = 1 := by
  apply Subtype.ext
  simp

/-- The canonical scalar `-1` is central in the Spin group. -/
theorem negOne_mul_comm (Q : QuadraticForm K M) (hQ : Q ≠ 0) (g : spinGroup Q) :
    negOne Q hQ * g = g * negOne Q hQ :=
  Subtype.ext (by simp)

/-- The canonical scalar `-1` in the Spin group is not the identity when `2` is invertible. -/
theorem negOne_ne_one (Q : QuadraticForm K M) [Invertible (2 : K)] (hQ : Q ≠ 0) :
    negOne Q hQ ≠ 1 := by
  intro h
  have hK : (-1 : K) = 1 := by
    apply algebraMap_injective Q
    simpa using congrArg (fun x : spinGroup Q ↦ (x : CliffordAlgebra Q)) h
  apply Invertible.ne_zero (2 : K)
  calc
    (2 : K) = 1 - (-1) := by ring
    _ = 1 - 1 := by rw [hK]
    _ = 0 := sub_self 1

end spinGroup

variable [FiniteDimensional K M] (Q : QuadraticForm K M) [Invertible (2 : K)]

omit [FiniteDimensional K M] in
private theorem commute_ι_of_mem_ker_spinToOrthogonal
    (x : spinGroup Q) (hx : x ∈ MonoidHom.ker (spinToOrthogonal Q)) (v : M) :
    Commute (x : CliffordAlgebra Q) (ι Q v) := by
  rw [MonoidHom.mem_ker] at hx
  have hfix : spinVectorAction Q x v = v := by
    have h := congrArg
      (fun g : QuadraticMap.orthogonalGroup Q => ((g : M ≃ₗ[K] M) v)) hx
    rw [coe_spinToOrthogonal_apply] at h
    simpa using h
  have hconj :
      (x : CliffordAlgebra Q) * ι Q v * star (x : CliffordAlgebra Q) = ι Q v := by
    rw [← ι_spinVectorAction_apply Q x v, hfix]
  rw [commute_iff_eq]
  calc
    (x : CliffordAlgebra Q) * ι Q v =
        ((x : CliffordAlgebra Q) * ι Q v * star (x : CliffordAlgebra Q)) * x := by
          rw [mul_assoc, spinGroup.star_mul_self_of_mem x.property, mul_one]
    _ = ι Q v * x := by rw [hconj]

private theorem exists_coe_eq_algebraMap_of_mem_ker_spinToOrthogonal
    (hQ : Q.Nondegenerate) (x : spinGroup Q)
    (hx : x ∈ MonoidHom.ker (spinToOrthogonal Q)) :
    ∃ r : K, (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r := by
  exact exists_eq_algebraMap_of_mem_even_of_commute Q hQ x (spinGroup.mem_even x.property)
    (commute_ι_of_mem_ker_spinToOrthogonal Q x hx)

private theorem coe_eq_one_or_eq_neg_one_of_mem_ker_spinToOrthogonal
    (hQ : Q.Nondegenerate) (x : spinGroup Q)
    (hx : x ∈ MonoidHom.ker (spinToOrthogonal Q)) :
    (x : CliffordAlgebra Q) = 1 ∨ (x : CliffordAlgebra Q) = -1 := by
  obtain ⟨r, hr⟩ := exists_coe_eq_algebraMap_of_mem_ker_spinToOrthogonal Q hQ x hx
  have hr_sq : r * r = 1 := by
    apply algebraMap_injective Q
    simpa only [hr, star_algebraMap, map_mul, map_one] using
      spinGroup.star_mul_self_of_mem x.property
  rcases (mul_self_eq_one_iff.mp hr_sq) with rfl | rfl
  · left
    simpa using hr
  · right
    simpa using hr

end Scalar

section NegOne

variable [Invertible (2 : R)]

/-- A Spin element whose Clifford value is a scalar lies in the kernel of the Spin action. -/
theorem mem_ker_spinToSpecialOrthogonal_of_coe_eq_algebraMap
    (x : spinGroup Q) {r : R} (h : (x : CliffordAlgebra Q) = algebraMap R _ r) :
    x ∈ MonoidHom.ker (spinToSpecialOrthogonal Q) := by
  rw [MonoidHom.mem_ker]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro m
  rw [coe_spinToSpecialOrthogonal_apply]
  apply ι_injective Q
  have hc : Commute (x : CliffordAlgebra Q) (ι Q m) := h ▸ Algebra.commute_algebraMap_left r _
  rw [ι_spinVectorAction_apply, hc.eq, mul_assoc, spinGroup.mul_star_self_of_mem x.property,
      mul_one]
  simp

/-- A Spin element whose Clifford value is `-1` lies in the kernel of the Spin action. -/
theorem mem_ker_spinToSpecialOrthogonal_of_coe_eq_neg_one
    (x : spinGroup Q) (h : (x : CliffordAlgebra Q) = -1) :
    x ∈ MonoidHom.ker (spinToSpecialOrthogonal Q) :=
  mem_ker_spinToSpecialOrthogonal_of_coe_eq_algebraMap Q x (r := -1) (by simpa using h)

namespace spinGroup

variable {K : Type u} [Field K] [Module K M]
  [Invertible (2 : K)]

/-- The scalar `-1` lies in the kernel of the Spin action. -/
theorem negOne_mem_ker_spinToSpecialOrthogonal
    (Q : QuadraticForm K M) (hQ : Q ≠ 0) :
    negOne Q hQ ∈ MonoidHom.ker (spinToSpecialOrthogonal Q) :=
  mem_ker_spinToSpecialOrthogonal_of_coe_eq_neg_one Q _ (coe_negOne Q hQ)

/-- The scalar `-1` acts trivially on the quadratic space. -/
@[simp]
theorem spinToSpecialOrthogonal_negOne
    (Q : QuadraticForm K M) (hQ : Q ≠ 0) :
    spinToSpecialOrthogonal Q (negOne Q hQ) = 1 :=
  MonoidHom.mem_ker.mp (negOne_mem_ker_spinToSpecialOrthogonal Q hQ)

/-- The scalar `-1` acts trivially under the primary orthogonal Spin action. -/
@[simp]
theorem spinToOrthogonal_negOne
    (Q : QuadraticForm K M) (hQ : Q ≠ 0) :
    spinToOrthogonal Q (negOne Q hQ) = 1 := by
  rw [← MonoidHom.mem_ker, ← ker_spinToSpecialOrthogonal]
  exact negOne_mem_ker_spinToSpecialOrthogonal Q hQ

end spinGroup

end NegOne

end CliffordAlgebra

namespace QuadraticMap.Isometry

universe u v w


variable {K : Type u} [Field K]
  {M : Type v} [AddCommGroup M] [Module K M]
  {N : Type w} [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {P : QuadraticForm K N}

/-- A Spin-group map induced by a quadratic isometry preserves the canonical scalar `-1`. -/
@[simp]
theorem spinGroupMap_negOne (f : Q →qᵢ P) (hQ : Q ≠ 0) :
    f.spinGroupMap (CliffordAlgebra.spinGroup.negOne Q hQ) =
      CliffordAlgebra.spinGroup.negOne P (by
        intro hP
        apply hQ
        ext x
        simpa [hP] using (f.map_app x).symm) := by
  apply Subtype.ext
  rw [coe_spinGroupMap_apply, CliffordAlgebra.spinGroup.coe_negOne,
    CliffordAlgebra.spinGroup.coe_negOne, map_neg, map_one]

end QuadraticMap.Isometry

namespace CliffordAlgebra

section Kernel

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The Spin action on a subsingleton quadratic space has trivial kernel. -/
theorem ker_spinToSpecialOrthogonal_eq_bot_of_subsingleton [Subsingleton M]
    (Q : QuadraticForm R M) [Invertible (2 : R)] :
    MonoidHom.ker (spinToSpecialOrthogonal Q) = ⊥ := by
  exact (MonoidHom.ker_eq_bot_iff _).2 (Function.injective_of_subsingleton _)

/-- The Spin action on a subsingleton quadratic space is a bijection between trivial groups. -/
theorem spinToSpecialOrthogonal_bijective_of_subsingleton [Subsingleton M]
    (Q : QuadraticForm R M) [Invertible (2 : R)] :
    Function.Bijective (spinToSpecialOrthogonal Q) := by
  exact Function.bijective_of_subsingleton' _

variable {K : Type u} {M : Type v} [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M]

/-- A Spin element lies in the kernel of the special-orthogonal action exactly when it is
the scalar `1` or the canonical scalar `-1`. -/
theorem mem_ker_spinToSpecialOrthogonal_iff
    (Q : QuadraticForm K M) [Invertible (2 : K)] [Nontrivial M]
    (hQ : Q.Nondegenerate)
    (x : spinGroup Q) :
    x ∈ MonoidHom.ker (spinToSpecialOrthogonal Q) ↔
      x = 1 ∨ x = spinGroup.negOne Q hQ.ne_zero := by
  constructor
  · intro hx
    rcases coe_eq_one_or_eq_neg_one_of_mem_ker_spinToOrthogonal Q hQ x
      (ker_spinToSpecialOrthogonal Q ▸ hx) with h | h
    · left
      apply Subtype.ext
      exact h
    · right
      apply Subtype.ext
      simpa using h
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact spinGroup.negOne_mem_ker_spinToSpecialOrthogonal Q hQ.ne_zero

/-- Two Spin elements with the same special-orthogonal projection are equal or differ by the
canonical scalar `-1`. -/
theorem eq_or_eq_negOne_mul_of_spinToSpecialOrthogonal_eq
    (Q : QuadraticForm K M) [Invertible (2 : K)] [Nontrivial M]
    (hQ : Q.Nondegenerate) (x z : spinGroup Q)
    (h : spinToSpecialOrthogonal Q x = spinToSpecialOrthogonal Q z) :
    x = z ∨ x = spinGroup.negOne Q hQ.ne_zero * z := by
  have hker : x / z ∈ MonoidHom.ker (spinToSpecialOrthogonal Q) :=
    (spinToSpecialOrthogonal Q).div_mem_ker_iff.mpr h
  rcases (mem_ker_spinToSpecialOrthogonal_iff Q hQ (x / z)).mp hker with hOne | hNeg
  · left
    calc
      x = (x / z) * z := (div_mul_cancel x z).symm
      _ = z := by rw [hOne, one_mul]
  · right
    calc
      x = (x / z) * z := (div_mul_cancel x z).symm
      _ = spinGroup.negOne Q hQ.ne_zero * z := by rw [hNeg]

/-- A Spin element lies in the kernel of the orthogonal action exactly when it is
the scalar `1` or the canonical scalar `-1`. -/
theorem mem_ker_spinToOrthogonal_iff
    (Q : QuadraticForm K M) [Invertible (2 : K)] [Nontrivial M]
    (hQ : Q.Nondegenerate) (x : spinGroup Q) :
    x ∈ MonoidHom.ker (spinToOrthogonal Q) ↔
      x = 1 ∨ x = spinGroup.negOne Q hQ.ne_zero := by
  rw [← ker_spinToSpecialOrthogonal]
  exact mem_ker_spinToSpecialOrthogonal_iff Q hQ x

/-- The Spin action on a zero-dimensional quadratic space has trivial kernel. -/
theorem ker_spinToSpecialOrthogonal_eq_bot_of_finrank_eq_zero
    (hM : Module.finrank K M = 0) (Q : QuadraticForm K M) [Invertible (2 : K)] :
    MonoidHom.ker (spinToSpecialOrthogonal Q) = ⊥ := by
  let _ : Subsingleton M := Module.finrank_zero_iff.mp hM
  exact ker_spinToSpecialOrthogonal_eq_bot_of_subsingleton Q

/-- The Spin action on a zero-dimensional quadratic space is a bijection between trivial
groups. -/
theorem spinToSpecialOrthogonal_bijective_of_finrank_eq_zero
    (hM : Module.finrank K M = 0) (Q : QuadraticForm K M) [Invertible (2 : K)] :
    Function.Bijective (spinToSpecialOrthogonal Q) := by
  let _ : Subsingleton M := Module.finrank_zero_iff.mp hM
  exact spinToSpecialOrthogonal_bijective_of_subsingleton Q

omit [FiniteDimensional K M] in
/-- The kernel of the Spin action on a positive-dimensional finite nondegenerate quadratic space
over a field where `2` is invertible has cardinality two. -/
theorem card_ker_spinToSpecialOrthogonal (hM : 0 < Module.finrank K M)
    (Q : QuadraticForm K M) [Invertible (2 : K)] (hQ : Q.Nondegenerate) :
    Nat.card (MonoidHom.ker (spinToSpecialOrthogonal Q)) = 2 := by
  have : FiniteDimensional K M := Module.finite_of_finrank_pos hM
  let _ : Nontrivial M := Module.nontrivial_of_finrank_pos hM
  rw [Nat.card_eq_two_iff' (1 : MonoidHom.ker (spinToSpecialOrthogonal Q))]
  have hQ0 := hQ.ne_zero
  let z : MonoidHom.ker (spinToSpecialOrthogonal Q) :=
    ⟨spinGroup.negOne Q hQ0, spinGroup.negOne_mem_ker_spinToSpecialOrthogonal Q hQ0⟩
  refine ⟨z, ?_, ?_⟩
  · intro hz
    exact spinGroup.negOne_ne_one Q hQ0 (congrArg Subtype.val hz)
  · intro y hy
    apply Subtype.ext
    rcases (mem_ker_spinToSpecialOrthogonal_iff Q hQ y).mp y.property with h | h
    · exfalso
      apply hy
      apply Subtype.ext
      exact h
    · simpa [z] using h

/-- The kernel of the Spin action on a positive-dimensional nondegenerate quadratic space over a
field in which `2` is invertible is canonically the cyclic group of order two, with its generator
sent to the scalar `-1`. -/
noncomputable def zmodTwoMulEquivKerSpinToSpecialOrthogonal [Nontrivial M]
    (Q : QuadraticForm K M) [Invertible (2 : K)]
    (hQ : Q.Nondegenerate) :
    Multiplicative (ZMod 2) ≃* MonoidHom.ker (spinToSpecialOrthogonal Q) :=
  let z : MonoidHom.ker (spinToSpecialOrthogonal Q) :=
    ⟨spinGroup.negOne Q hQ.ne_zero,
      spinGroup.negOne_mem_ker_spinToSpecialOrthogonal Q hQ.ne_zero⟩
  zmodMulEquivOfGenerator (g := z)
    (fun _ ↦ mem_zpowers_of_prime_card (p := 2)
      (card_ker_spinToSpecialOrthogonal Module.finrank_pos Q hQ)
      (fun h ↦ spinGroup.negOne_ne_one Q hQ.ne_zero (congrArg Subtype.val h)))
    (card_ker_spinToSpecialOrthogonal Module.finrank_pos Q hQ)

/-- The chosen generator of `Multiplicative (ZMod 2)` maps to the scalar `-1` in the Spin
kernel. -/
@[simp]
theorem zmodTwoMulEquivKerSpinToSpecialOrthogonal_apply_ofAdd_one [Nontrivial M]
    (Q : QuadraticForm K M) [Invertible (2 : K)]
    (hQ : Q.Nondegenerate) :
    zmodTwoMulEquivKerSpinToSpecialOrthogonal Q hQ (Multiplicative.ofAdd 1) =
      ⟨spinGroup.negOne Q hQ.ne_zero,
        spinGroup.negOne_mem_ker_spinToSpecialOrthogonal Q hQ.ne_zero⟩ := by
  simp only [zmodTwoMulEquivKerSpinToSpecialOrthogonal,
    zmodMulEquivOfGenerator_apply_ofAdd_one]

/-- The inverse kernel equivalence sends the scalar `-1` to the chosen generator of
`Multiplicative (ZMod 2)`. -/
@[simp]
theorem zmodTwoMulEquivKerSpinToSpecialOrthogonal_symm_apply_negOne [Nontrivial M]
    (Q : QuadraticForm K M) [Invertible (2 : K)]
    (hQ : Q.Nondegenerate) :
    (zmodTwoMulEquivKerSpinToSpecialOrthogonal Q hQ).symm
        ⟨spinGroup.negOne Q hQ.ne_zero,
          spinGroup.negOne_mem_ker_spinToSpecialOrthogonal Q hQ.ne_zero⟩ =
      Multiplicative.ofAdd 1 := by
  simp only [zmodTwoMulEquivKerSpinToSpecialOrthogonal,
    zmodMulEquivOfGenerator_symm_apply_generator]

end Kernel

end CliffordAlgebra

namespace QuadraticForm

open CliffordAlgebra

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  [Invertible (2 : R)] (Q : QuadraticForm R M)

/-- An element of the Spin group acting trivially on the quadratic space commutes with every
element of the Clifford algebra: it commutes with the generating vectors `ι Q m`. -/
theorem commute_of_mem_ker_spinToSpecialOrthogonal {x : spinGroup Q}
    (hx : x ∈ MonoidHom.ker (spinToSpecialOrthogonal Q)) (y : CliffordAlgebra Q) :
    Commute (x : CliffordAlgebra Q) y := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    ((adjoin_range_ι (Q := Q)).ge Algebra.mem_top) ?_
  rintro _ ⟨m, rfl⟩
  have h := ι_spinVectorAction_apply_mul Q x m
  rw [← coe_spinToSpecialOrthogonal_apply, MonoidHom.mem_ker.mp hx, OneMemClass.coe_one,
    one_apply_eq_self] at h
  exact h.symm

/-- The kernel of the Spin action `Spin(Q) → SO(Q)` is central. -/
theorem ker_spinToSpecialOrthogonal_le_center :
    MonoidHom.ker (spinToSpecialOrthogonal Q) ≤ Subgroup.center (spinGroup Q) :=
  fun _ hx => Subgroup.mem_center_iff.mpr fun g =>
    Subtype.ext (Q.commute_of_mem_ker_spinToSpecialOrthogonal hx g).eq.symm

end QuadraticForm
