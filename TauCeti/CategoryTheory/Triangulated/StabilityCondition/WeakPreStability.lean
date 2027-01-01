/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Shift
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.PreStability
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.CategoryTheory.Triangulated.Slicing.GrothendieckGroup

/-!
# Weak pre-stability conditions

Let `C` be an essentially small pretriangulated category and `v : K₀(C) →+ Λ` a class map, as for
`TauCeti.PreStabilityCondition`. A *weak pre-stability condition* with respect to `v` (BLMNPS,
Definition 14.1) is a slicing `P` of `C` together with a central charge `Z : Λ →+ ℂ` such that every
nonzero object `E` of a slice `P φ` has its central charge `Z(v[E])` on the ray
`ℝ_{>0} · exp (iπφ)` when `φ` is not an integer, and on the closed ray `ℝ_{≥0} · exp (iπφ)` when it
is. So the central charge may vanish on a nonzero object of a slice, but only when its phase is an
integer.

The *zero-charge part* `A⁰(σ)` of `σ` is the property of lying in `P 1` with central charge zero.
For every integer `n`, the objects of `P n` with central charge zero are, up to isomorphism, the
shifts `F⟦n - 1⟧` of the objects `F` of `A⁰(σ)`: `P(n) ∩ {Z = 0} = A⁰(σ)[n − 1]`. So `A⁰(σ)`
determines every nonzero object with central charge zero that lies in a slice.

Pre-stability conditions are the weak pre-stability conditions whose zero-charge part contains only
zero objects (`TauCeti.PreStabilityCondition.equivWeakPreStabilityCondition`). A nonzero object of
a slice of non-integer phase has nonzero central charge. So if `A⁰(σ)` has a nonzero object, then
for `t ∉ ℤ` no weak pre-stability condition on the slicing `φ ↦ P (φ + t)` has central charge
`c · Z` for a complex number `c`, and the formula `λ · (Z, P) = (exp (−iπλ) Z, φ ↦ P (φ + Re λ))`
for the action of `ℂ` on pre-stability conditions does not give a weak pre-stability condition
when `Re λ ∉ ℤ`.

## Main definitions

* `TauCeti.WeakPreStabilityCondition v`: weak pre-stability conditions with respect to `v`.
* `TauCeti.WeakPreStabilityCondition.zeroCharge`: the zero-charge part `A⁰(σ)`.
* `TauCeti.PreStabilityCondition.toWeakPreStabilityCondition`: a pre-stability condition as a weak
  one.
* `TauCeti.WeakPreStabilityCondition.toPreStabilityCondition`: a weak pre-stability condition with
  `A⁰(σ) = 0` as a pre-stability condition.
* `TauCeti.PreStabilityCondition.equivWeakPreStabilityCondition`: pre-stability conditions are the
  weak pre-stability conditions with `A⁰(σ) = 0`.

## Main results

* `TauCeti.WeakPreStabilityCondition.exists_eq_intCast_of_Z_eq_zero`,
  `TauCeti.WeakPreStabilityCondition.Z_ne_zero_of_mem`: a nonzero object of a slice with central
  charge zero has integer phase; a nonzero object of a slice of non-integer phase has nonzero
  central charge.
* `TauCeti.WeakPreStabilityCondition.Z_eq_norm_mul_exp_of_mem`: the central charge of an object of
  `P(φ)` is `|Z(v[E])| · exp (iπφ)`.
* `TauCeti.WeakPreStabilityCondition.arg_Z_of_mem`: for `φ ∈ (-1, 1]`, the central charge of an
  object of `P(φ)` is zero or has argument `πφ`.
* `TauCeti.WeakPreStabilityCondition.arg_Z_pos_of_interval`,
  `TauCeti.WeakPreStabilityCondition.arg_Z_mem_Ioc_of_interval`: the central charge of an object of
  `P((0, 1])` is zero or has positive argument; for `φ < 1`, that of a nonzero object of `P((0, φ])`
  has argument in `(0, πφ]`, so it is not zero.
* `TauCeti.WeakPreStabilityCondition.P_intCast_and_Z_eq_zero_iff`: `P(n) ∩ {Z = 0} = A⁰(σ)[n − 1]`
  for every integer `n`.
* `TauCeti.PreStabilityCondition.isZero_of_zeroCharge`,
  `TauCeti.PreStabilityCondition.zeroCharge_toWeakPreStabilityCondition`: a pre-stability condition,
  as a weak one, has `A⁰ = 0`.
* `TauCeti.WeakPreStabilityCondition.not_forall_Z_eq_mul_of_slicing_eq_shift`: when `A⁰(σ) ≠ 0`,
  no weak pre-stability condition on the slicing `φ ↦ P (φ + t)` with `t ∉ ℤ` has central charge
  `c · Z`.

## References

* Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry and Paolo Stellari,
  *Stability conditions in families*, Publ. Math. IHÉS 133 (2021), Definitions 14.1 and 14.3.
* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Definition 5.1.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2` (MIT licence). In
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/Heart/Equivalence.lean`,
  `charge_mem_upperHalfPlane_and_arg_le_phiPlus` is followed by
  `TauCeti.WeakPreStabilityCondition.arg_Z_mem_Ioc_of_interval`, and in
  `DerivedAlgGeo/Analysis/Complex/PhaseGeometry.lean`, `arg_add_le_max` by `Complex.arg_add_le_max`.
  The proofs here are redone on Tau Ceti's slicings.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated ZeroObject Set

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddZero Λ]

variable (v : TriangulatedK0.{w} C →+ Λ) in
/-- A weak pre-stability condition with respect to the class map `v : K₀(C) →+ Λ` (BLMNPS,
Definition 14.1): a slicing of `C` and a central charge `Z : Λ →+ ℂ` such that every nonzero object
`E` of the slice `P φ` has central charge `Z(v[E]) = m · exp (iπφ)` for some real `m ≥ 0`, with
`m > 0` unless `φ` is an integer. -/
@[ext]
structure WeakPreStabilityCondition where
  /-- The slicing. -/
  slicing : Slicing C
  /-- The central charge. -/
  Z : Λ →+ ℂ
  /-- Every nonzero object of `P φ` has central charge on the closed ray `ℝ_{≥0} · exp (iπφ)`, and
  on the open ray unless `φ` is an integer. -/
  mem_ray (φ : ℝ) (E : C) (hE : slicing.P φ E) (hE' : ¬ IsZero E) :
    ∃ m : ℝ, 0 ≤ m ∧ (m = 0 → ∃ n : ℤ, φ = n) ∧
      Z (v (TriangulatedK0.of E)) = (m : ℂ) * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I)

namespace WeakPreStabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : WeakPreStabilityCondition v) {E : C}

/-- A nonzero object of a slice whose central charge is zero has integer phase. -/
theorem exists_eq_intCast_of_Z_eq_zero {φ : ℝ} (hE : σ.slicing.P φ E) (hE' : ¬ IsZero E)
    (hZ : σ.Z (v (TriangulatedK0.of E)) = 0) : ∃ n : ℤ, φ = n := by
  obtain ⟨m, -, hm, h⟩ := σ.mem_ray φ E hE hE'
  rw [h] at hZ
  exact hm (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 hZ).resolve_right (Complex.exp_ne_zero _)))

/-- A nonzero object of a slice whose phase is not an integer has nonzero central charge. -/
theorem Z_ne_zero_of_mem {φ : ℝ} (hE : σ.slicing.P φ E) (hE' : ¬ IsZero E)
    (hφ : ∀ n : ℤ, φ ≠ n) : σ.Z (v (TriangulatedK0.of E)) ≠ 0 := fun hZ ↦
  (σ.exists_eq_intCast_of_Z_eq_zero hE hE' hZ).elim hφ

/-- The central charge of an object `E` of the slice `P(φ)` is `|Z(v[E])| · exp (iπφ)`, also when it
vanishes. -/
theorem Z_eq_norm_mul_exp_of_mem {φ : ℝ} (hE : σ.slicing.P φ E) :
    σ.Z (v (TriangulatedK0.of E)) =
      ‖σ.Z (v (TriangulatedK0.of E))‖ * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I) := by
  by_cases hE' : IsZero E
  · simp [TriangulatedK0.of_eq_zero_of_isZero hE']
  obtain ⟨m, hm, -, h⟩ := σ.mem_ray φ E hE hE'
  rw [h, Complex.norm_ofReal_mul_exp_mul_I hm]

/-- For `φ ∈ (-1, 1]`, the central charge of an object of the slice `P(φ)` is zero or has argument
`πφ`. -/
theorem arg_Z_of_mem {φ : ℝ} (hφ : φ ∈ Ioc (-1) 1) (hE : σ.slicing.P φ E)
    (hZ : σ.Z (v (TriangulatedK0.of E)) ≠ 0) :
    (σ.Z (v (TriangulatedK0.of E))).arg = Real.pi * φ := by
  rw [σ.Z_eq_norm_mul_exp_of_mem hE, Complex.arg_ofReal_mul_exp_mul_I (norm_pos_iff.2 hZ)]
  constructor <;> nlinarith [hφ.1, hφ.2, Real.pi_pos]

/-- The central charge of an object with phases in `(0, 1]` is zero or has positive argument. -/
theorem arg_Z_pos_of_interval (hE : σ.slicing.interval (Ioc 0 1) E)
    (hZ : σ.Z (v (TriangulatedK0.of E)) ≠ 0) : 0 < (σ.Z (v (TriangulatedK0.of E))).arg := by
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 hE
  revert hZ
  rw [F.map_map_of_eq_sum_factor σ.Z v]
  refine Finset.sum_induction _ (fun z : ℂ ↦ z ≠ 0 → 0 < z.arg) (fun z w hz hw h ↦ ?_)
    (fun h ↦ absurd rfl h) fun i _ hi ↦ ?_
  · rcases eq_or_ne z 0 with rfl | hz₀
    · simpa using hw (by simpa using h)
    rcases eq_or_ne w 0 with rfl | hw₀
    · simpa using hz hz₀
    exact Complex.arg_add_pos (hz hz₀) (hw hw₀)
  · rw [σ.arg_Z_of_mem ⟨by linarith [(hF i).1], (hF i).2⟩ (F.mem_factor i) hi]
    exact mul_pos Real.pi_pos (hF i).1

/-- For `φ < 1`, the central charge of a nonzero object with phases in `(0, φ]` has argument in
`(0, πφ]`; in particular it is not zero. -/
theorem arg_Z_mem_Ioc_of_interval {φ : ℝ} (hφ : φ < 1) (hE : σ.slicing.interval (Ioc 0 φ) E)
    (hE' : ¬ IsZero E) : (σ.Z (v (TriangulatedK0.of E))).arg ∈ Ioc 0 (Real.pi * φ) := by
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 hE
  have := NeZero.of_pos (F.n_pos hE')
  rw [F.map_map_of_eq_sum_factor σ.Z v]
  refine Finset.sum_induction_nonempty _ (fun z : ℂ ↦ z.arg ∈ Ioc 0 (Real.pi * φ))
    (fun z w hz hw ↦ ⟨Complex.arg_add_pos hz.1 hw.1,
      (Complex.arg_add_le_max hz.1.le hw.1.le).trans (max_le hz.2 hw.2)⟩) Finset.univ_nonempty
    fun i _ ↦ ?_
  obtain ⟨hi₀, hi⟩ := hF i
  -- the phase of a factor lies in `(0, 1)`, so it is not an integer
  rw [σ.arg_Z_of_mem ⟨by linarith, hi.trans hφ.le⟩ (F.mem_factor i)
    (σ.Z_ne_zero_of_mem (F.mem_factor i) (F.not_isZero_factor i)
      (ne_intCast_of_mem_Ioo_zero_one ⟨hi₀, hi.trans_lt hφ⟩))]
  exact ⟨mul_pos Real.pi_pos hi₀, mul_le_mul_of_nonneg_left hi Real.pi_nonneg⟩

/-- The zero-charge part `A⁰(σ)` of a weak pre-stability condition: the objects of the slice `P 1`
with central charge zero (compare BLMNPS, Definition 14.3, where `A⁰` is taken in the heart
`P((0, 1])`). -/
def zeroCharge : ObjectProperty C :=
  fun E ↦ σ.slicing.P 1 E ∧ σ.Z (v (TriangulatedK0.of E)) = 0

/-- An object lies in the zero-charge part `A⁰(σ)` when it lies in `P 1` and has central charge
zero. -/
@[simp]
lemma zeroCharge_def : σ.zeroCharge E ↔ σ.slicing.P 1 E ∧ σ.Z (v (TriangulatedK0.of E)) = 0 :=
  Iff.rfl

instance : σ.zeroCharge.IsClosedUnderIsomorphisms where
  of_iso e hE := by
    rw [zeroCharge_def] at hE ⊢
    rw [← TriangulatedK0.of_congr e]
    exact ⟨(σ.slicing.P 1).prop_of_iso e hE.1, hE.2⟩

instance : σ.zeroCharge.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, σ.zeroCharge_def.2
    ⟨(σ.slicing.P 1).prop_of_isZero (isZero_zero C), by simp⟩⟩

/-- **`P(n) ∩ {Z = 0} = A⁰(σ)[n − 1]`.** For every integer `n`, an object `E` lies in `P n` and
has central charge zero exactly when it is isomorphic to `F⟦n - 1⟧` for an object `F` of the
zero-charge part `A⁰(σ)`. -/
theorem P_intCast_and_Z_eq_zero_iff (n : ℤ) :
    σ.slicing.P n E ∧ σ.Z (v (TriangulatedK0.of E)) = 0 ↔
      σ.zeroCharge.map (shiftFunctor C (n - 1)) E := by
  constructor
  · rintro ⟨hE, hZ⟩
    refine ⟨E⟦1 - n⟧, σ.zeroCharge_def.2 ⟨?_, ?_⟩,
      ⟨(shiftFunctorCompIsoId C (1 - n) (n - 1) (by abel)).app E⟩⟩
    · have h := (σ.slicing.shift_int_iff n (1 - n) E).2 hE
      rwa [show (n : ℝ) + ((1 - n : ℤ) : ℝ) = 1 by push_cast; ring] at h
    · rw [σ.Z.map_map_triangulatedK0_of_shift, hZ, smul_zero]
  · rintro ⟨F, hF, ⟨e⟩⟩
    obtain ⟨hF, hFZ⟩ := σ.zeroCharge_def.1 hF
    refine ⟨(σ.slicing.P n).prop_of_iso e ?_, ?_⟩
    · have h := (σ.slicing.shift_int_iff 1 (n - 1) F).2 hF
      rwa [show (1 : ℝ) + ((n - 1 : ℤ) : ℝ) = n by push_cast; ring] at h
    · rw [← TriangulatedK0.of_congr e, σ.Z.map_map_triangulatedK0_of_shift, hFZ, smul_zero]

/-- A weak pre-stability condition whose zero-charge part `A⁰(σ)` contains only zero objects is a
pre-stability condition: its nonzero semistable objects have nonzero central charge. -/
def toPreStabilityCondition (h : ∀ E, σ.zeroCharge E → IsZero E) : PreStabilityCondition v where
  slicing := σ.slicing
  Z := σ.Z
  mem_ray φ E hE hE' := by
    obtain ⟨m, hm₀, hm, hZ⟩ := σ.mem_ray φ E hE hE'
    refine ⟨m, hm₀.lt_of_ne fun hm' ↦ hE' ?_, hZ⟩
    obtain ⟨n, rfl⟩ := hm hm'.symm
    obtain ⟨F, hF, ⟨e⟩⟩ := (σ.P_intCast_and_Z_eq_zero_iff n).1 ⟨hE, by simp [hZ, ← hm']⟩
    exact ((shiftFunctor C (n - 1)).map_isZero (h F hF)).of_iso e.symm

/-- The slicing of `σ.toPreStabilityCondition h` is that of `σ`. -/
@[simp]
lemma toPreStabilityCondition_slicing (h : ∀ E, σ.zeroCharge E → IsZero E) :
    (σ.toPreStabilityCondition h).slicing = σ.slicing :=
  (rfl)

/-- The central charge of `σ.toPreStabilityCondition h` is that of `σ`. -/
@[simp]
lemma toPreStabilityCondition_Z (h : ∀ E, σ.zeroCharge E → IsZero E) :
    (σ.toPreStabilityCondition h).Z = σ.Z :=
  (rfl)

/-- **The formula for the action of `ℂ` does not preserve weak pre-stability conditions with
`A⁰ ≠ 0`.** If the zero-charge part `A⁰(σ)` has a nonzero object and the real number `t` is not an
integer, no weak pre-stability condition with slicing `φ ↦ σ.slicing.P (φ + t)` has central charge
`c · σ.Z` for a complex number `c`. For `c = exp (−iπλ)` and `t = Re λ` this is the pair
`(exp (−iπλ) Z, φ ↦ P (φ + Re λ))` given by the action of `λ ∈ ℂ` on pre-stability conditions; for
`λ = 1/2`, `A⁰(σ)` lands in the slice of phase `1/2` with central charge zero. -/
theorem not_forall_Z_eq_mul_of_slicing_eq_shift (hE : σ.zeroCharge E) (hE' : ¬ IsZero E) {t : ℝ}
    (ht : ∀ n : ℤ, t ≠ n) {τ : WeakPreStabilityCondition v}
    (hτ : τ.slicing = σ.slicing.shift t) (c : ℂ) : ¬ ∀ x, τ.Z x = c * σ.Z x := by
  obtain ⟨hP, hZ⟩ := σ.zeroCharge_def.1 hE
  intro h
  refine τ.Z_ne_zero_of_mem (φ := 1 - t) ?_ hE' (fun n hn ↦ ht (1 - n) (by push_cast; linarith))
    (by rw [h, hZ, mul_zero])
  rw [hτ, Slicing.shift_def, sub_add_cancel]
  exact hP

end WeakPreStabilityCondition

namespace PreStabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v) {E : C}

/-- A pre-stability condition is a weak pre-stability condition: the central charge of a nonzero
semistable object lies on the open ray, so on the closed one. -/
def toWeakPreStabilityCondition : WeakPreStabilityCondition v where
  slicing := σ.slicing
  Z := σ.Z
  mem_ray φ E hE hE' := by
    obtain ⟨m, hm, hZ⟩ := σ.mem_ray φ E hE hE'
    exact ⟨m, hm.le, fun hm' ↦ absurd hm' hm.ne', hZ⟩

/-- The slicing of `σ.toWeakPreStabilityCondition` is that of `σ`. -/
@[simp]
lemma toWeakPreStabilityCondition_slicing : σ.toWeakPreStabilityCondition.slicing = σ.slicing :=
  (rfl)

/-- The central charge of `σ.toWeakPreStabilityCondition` is that of `σ`. -/
@[simp]
lemma toWeakPreStabilityCondition_Z : σ.toWeakPreStabilityCondition.Z = σ.Z :=
  (rfl)

/-- Reading a pre-stability condition as a weak one and back gives the same pre-stability
condition. -/
@[simp]
lemma toWeakPreStabilityCondition_toPreStabilityCondition
    (h : ∀ E, σ.toWeakPreStabilityCondition.zeroCharge E → IsZero E) :
    σ.toWeakPreStabilityCondition.toPreStabilityCondition h = σ := by
  ext <;> simp

/-- A pre-stability condition, as a weak one, has zero-charge part `A⁰ = 0`: its objects are
zero. -/
theorem isZero_of_zeroCharge (hE : σ.toWeakPreStabilityCondition.zeroCharge E) : IsZero E := by
  rw [WeakPreStabilityCondition.zeroCharge_def, toWeakPreStabilityCondition_slicing,
    toWeakPreStabilityCondition_Z] at hE
  by_contra hE'
  exact σ.Z_ne_zero_of_mem hE.1 hE' hE.2

/-- **`A⁰ = 0`**: the zero-charge part of a pre-stability condition, as a weak one, consists of the
zero objects. -/
theorem zeroCharge_toWeakPreStabilityCondition :
    σ.toWeakPreStabilityCondition.zeroCharge = (IsZero : ObjectProperty C) :=
  funext fun _ ↦ propext ⟨σ.isZero_of_zeroCharge,
    σ.toWeakPreStabilityCondition.zeroCharge.prop_of_isZero⟩

variable (v) in
/-- **Pre-stability conditions are the weak pre-stability conditions with `A⁰ = 0`.** A
pre-stability condition is a weak one whose zero-charge part contains only zero objects, and a weak
pre-stability condition whose zero-charge part contains only zero objects is a pre-stability
condition. -/
def equivWeakPreStabilityCondition :
    PreStabilityCondition v ≃
      {τ : WeakPreStabilityCondition v // ∀ E, τ.zeroCharge E → IsZero E} where
  toFun σ := ⟨σ.toWeakPreStabilityCondition, fun _ ↦ σ.isZero_of_zeroCharge⟩
  invFun τ := τ.val.toPreStabilityCondition τ.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- `equivWeakPreStabilityCondition` sends `σ` to `σ.toWeakPreStabilityCondition`. -/
@[simp]
lemma equivWeakPreStabilityCondition_apply_coe :
    (equivWeakPreStabilityCondition v σ : WeakPreStabilityCondition v) =
      σ.toWeakPreStabilityCondition :=
  (rfl)

/-- The inverse of `equivWeakPreStabilityCondition` sends `τ` to `τ.toPreStabilityCondition`. -/
@[simp]
lemma equivWeakPreStabilityCondition_symm_apply
    (τ : {τ : WeakPreStabilityCondition v // ∀ E, τ.zeroCharge E → IsZero E}) :
    (equivWeakPreStabilityCondition v).symm τ = τ.val.toPreStabilityCondition τ.property :=
  (rfl)

end PreStabilityCondition

/-- Reading a weak pre-stability condition with `A⁰(σ) = 0` as a pre-stability condition and back
gives the same weak pre-stability condition. -/
@[simp]
lemma WeakPreStabilityCondition.toPreStabilityCondition_toWeakPreStabilityCondition
    {v : TriangulatedK0.{w} C →+ Λ} (σ : WeakPreStabilityCondition v)
    (h : ∀ E, σ.zeroCharge E → IsZero E) :
    (σ.toPreStabilityCondition h).toWeakPreStabilityCondition = σ := by
  ext <;> simp

end TauCeti
