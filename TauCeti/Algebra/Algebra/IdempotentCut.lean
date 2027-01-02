/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.Algebra.Ring.Hom
public import TauCeti.Algebra.Ring.SquareZero
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Tactic.Module

/-!
# Cutting an algebra along an idempotent scalar

For an idempotent `e` of a commutative ring `R` and an `R`-algebra `A`, the map `g ↦ e • g` is
multiplicative, and its unitization (`MulHom.unitize`) is the monoid endomorphism
`g ↦ e • g + (1 - e) • 1` of `A`, the **cut** of `A` along `e`. When `A` is a matrix algebra over a
product of rings and `e` is the indicator of some factors, the cut of `g` is `g` on those factors
and `1` on the others.

## Main definitions and results

* `IsIdempotentElem.cut`: the monoid endomorphism `g ↦ e • g + (1 - e) • 1` of `A`.
* `IsIdempotentElem.cut_apply`: the cut of `g` is `e • g + (1 - e) • 1`.
* `IsIdempotentElem.cut_eq_cut_iff`: the cuts of `g` and `h` agree exactly when `e • g = e • h`;
  in particular (`IsIdempotentElem.cut_eq_one_iff`) the cut of `g` is `1` exactly when
  `e • g = e • 1`.
* `IsIdempotentElem.mul_cut_eq_cut_mul_of_cut_eq`: if `h` and `g` have the same cut and
  `g y = z g`, then `h · cut(y) = cut(z) · h`.
* `IsIdempotentElem.cut_mul_cut_of_mul_eq_zero`: cuts along orthogonal idempotents multiply to the
  cut along the sum.
* `IsIdempotentElem.section_one`: the image of `1` under a linear section is an idempotent.
* `IsIdempotentElem.unitsMap_cut_mem_commutator`: commutators lift along a surjection to cuts.
* `IsIdempotentElem.map_cut`: a ring homomorphism semilinear over `φ` carries the cut along `e` to
  the cut along `φ e`.
* `IsIdempotentElem.unitsMap_cut_oneAddSMul`: for `n * n = 0`, the cut of `1 + t • n` is
  `1 + (e * t) • n`.
-/

public section

namespace IsIdempotentElem

/-- Let `s` be a section of a map `p : R → L` with `s (p t * y) = t * s y`. Then `s 1` is an
idempotent of `R`. -/
theorem section_one {R L : Type*} [Mul R] [MulOneClass L] {p : R → L} {s : L → R}
    (hs : ∀ t y, s (p t * y) = t * s y) (hps : ∀ y, p (s y) = y) : IsIdempotentElem (s 1) := by
  rw [IsIdempotentElem, ← hs, hps, mul_one]

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {e : R}

/-- For an idempotent `e` of a commutative ring `R`, the **cut** `g ↦ e • g + (1 - e) • 1` of an
`R`-algebra `A` along `e`: the unitization (`MulHom.unitize`) of the multiplicative map
`g ↦ e • g`. -/
def cut (he : IsIdempotentElem e) : A →* A :=
  MulHom.unitize
    { toFun g := e • g
      map_mul' g h := by rw [smul_mul_smul_comm, he.eq] }

/-- The cut of `g` along the idempotent `e` is `e • g + (1 - e) • 1`. -/
@[simp]
theorem cut_apply (he : IsIdempotentElem e) (g : A) : he.cut g = e • g + (1 - e) • 1 := by
  rw [cut, MulHom.unitize_apply, MulHom.coe_mk, sub_smul, one_smul]

/-- The cuts of `g` and `h` along the idempotent `e` agree exactly when `e • g = e • h`. -/
theorem cut_eq_cut_iff (he : IsIdempotentElem e) {g h : A} :
    he.cut g = he.cut h ↔ e • g = e • h := by
  rw [he.cut_apply, he.cut_apply, add_left_inj]

/-- The cut of `g` along the idempotent `e` is `1` exactly when `e • g = e • 1`. -/
theorem cut_eq_one_iff (he : IsIdempotentElem e) {g : A} : he.cut g = 1 ↔ e • g = e • 1 := by
  rw [← he.cut_eq_cut_iff, map_one]

/-- **Moving a cut past an element with the same cut.** If `h` and `g` have the same cut along `e`
and `g y = z g`, then `h · cut(y) = cut(z) · h`. -/
theorem mul_cut_eq_cut_mul_of_cut_eq (he : IsIdempotentElem e) {g h y z : A}
    (hgh : he.cut h = he.cut g) (hyz : g * y = z * g) : h * he.cut y = he.cut z * h := by
  have hs : e • h = e • g := he.cut_eq_cut_iff.1 hgh
  have key : e • (h * y) = e • (z * h) := by
    rw [← smul_mul_assoc, hs, smul_mul_assoc, hyz, ← mul_smul_comm, ← hs, mul_smul_comm]
  simp only [he.cut_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, key]

/-- The product of the cuts along two orthogonal idempotents is the cut along their sum. -/
theorem cut_mul_cut_of_mul_eq_zero {e' : R} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (h : e * e' = 0) (x : A) :
    he.cut x * he'.cut x = (he.add he' (by rw [mul_comm e' e, h, add_zero])).cut x := by
  simp only [cut_apply, add_mul, mul_add, smul_mul_smul_comm, mul_sub, sub_mul, h, mul_one, one_mul]
  module

/-- **Lifting commutators to a cut.** Let `f : A →+* B` be a surjective ring homomorphism whose
kernel is killed by the idempotent `e`. If the image of a unit `x` lies in the commutator subgroup
of `Bˣ`, then the cut of `x` along `e` lies in the commutator subgroup of `Aˣ`. -/
theorem unitsMap_cut_mem_commutator {B : Type*} [Ring B] (he : IsIdempotentElem e)
    (f : A →+* B) (hf : Function.Surjective f) (hker : ∀ x, f x = 0 → e • x = 0) {x : Aˣ}
    (hx : Units.map (f : A →* B) x ∈ commutator Bˣ) :
    Units.map he.cut x ∈ commutator Aˣ := by
  have hcut {y z : A} (h : f y = f z) : he.cut y = he.cut z :=
    he.cut_eq_cut_iff.mpr <| sub_eq_zero.mp <| by
      rw [← smul_sub]
      exact hker _ (by rw [map_sub, h, sub_self])
  -- Since the cut only depends on the image under `f`, it factors through a homomorphism `B →* A`.
  have hle : Con.ker (f : A →* B) ≤ Con.ker he.cut := fun _ _ h ↦ hcut h
  let q := Con.quotientKerEquivOfSurjective (f : A →* B) hf
  let g : B →* A := ((Con.ker (f : A →* B)).lift he.cut hle).comp q.symm.toMonoidHom
  have hg : Units.map g (Units.map (f : A →* B) x) = Units.map he.cut x := Units.ext <| by
    -- By definition `q` is the homomorphism `Con.kerLift` induced by `f`.
    have hq : q.symm (f x) = ((x : A) : (Con.ker (f : A →* B)).Quotient) :=
      q.symm_apply_eq.mpr (Con.kerLift_mk (x : A)).symm
    rw [Units.coe_map, Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, hq, Con.lift_coe]
  rw [← hg]
  have := Subgroup.mem_map_of_mem (Units.map g) hx
  rw [map_commutator_eq] at this
  rw [commutator_def]
  exact Subgroup.commutator_mono le_top le_top this

/-- A ring homomorphism `f : A →+* B` that is semilinear over `φ : R →+* S` carries the cut along
`e` to the cut along an idempotent `e'` with `φ e = e'`. -/
theorem map_cut {S B : Type*} [CommRing S] [Ring B] [Algebra S B] (he : IsIdempotentElem e)
    {φ : R →+* S} {e' : S} (he' : IsIdempotentElem e') (hφ : φ e = e') (f : A →+* B)
    (hf : ∀ (r : R) (x : A), f (r • x) = φ r • f x) (x : A) : f (he.cut x) = he'.cut (f x) := by
  simp [hf, ← hφ]

/-- The cut of the unit `1 + t n`, for `n` of square zero, along the idempotent `e` is
`1 + (e t) n`. -/
theorem unitsMap_cut_oneAddSMul (he : IsIdempotentElem e) {n : A} (hn : n * n = 0)
    (t : Multiplicative R) :
    Units.map he.cut (Units.oneAddSMul R hn t) = Units.oneAddSMul R hn (.ofAdd (e * t.toAdd)) := by
  ext1
  simp only [Units.coe_map, Units.val_oneAddSMul, cut_apply, toAdd_ofAdd]
  module

end IsIdempotentElem
