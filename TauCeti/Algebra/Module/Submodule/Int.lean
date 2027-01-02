/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import TauCeti.Algebra.Module.Submodule.Saturation
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Subgroups as `ℤ`-submodules

For a `ℤ`-submodule `L` of an additive group and a vector `x`, the integers `a` with `a • x ∈ L`
are the multiples of a single natural number, the *denominator* `L.den x` of `x`: the order of `x`
modulo `L`. It is the least positive `n` with `n • x ∈ L`, or `0` if no positive multiple of `x`
lies in `L`. For the lattice `ℤ^ι` it is the least common denominator of the coordinates of a
rational vector. As another instance, the vectors of a sublattice `L` of `ℤ^m` supported on one
coordinate are the multiples of `d • eᵢ`, for `d = L.den eᵢ`.

The saturation of `L` by the nonzero integers consists of the vectors with a positive natural
multiple in `L`.

An additive map of additive groups has the same range, as an additive submonoid, as the `ℤ`-linear
map it defines.

## Main definitions

* `Submodule.den`: the denominator of a vector with respect to `L`.

## Main results

* `Submodule.den_dvd_iff`, `Submodule.natCast_den_dvd_iff`: the multiples of `L.den x` are the
  numbers `n` with `n • x ∈ L`.
* `Submodule.isLeast_den`: `L.den x` is the least positive `n` with `n • x ∈ L`, if there is one.
* `Submodule.den_pi`: the denominator for a finite product of subgroups is the least common multiple
  of the denominators of the components.
* `Submodule.toAddSubmonoid_saturation_nonZeroDivisors_int`: the saturation of `L` by the nonzero
  integers is `L.toAddSubmonoid.nsmulSaturation`.
* `AddMonoidHom.mrange_toIntLinearMap`: the range of `f.toIntLinearMap`, as an additive submonoid,
  is the range of `f`.
-/

public section

namespace Submodule

section Den

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] {L : Submodule ℤ M} {x : M}

/-- The denominator of a vector `x` with respect to a `ℤ`-submodule `L`: the order of `x` modulo
`L`. It is the least positive `n` with `n • x ∈ L`, or `0` if no positive multiple of `x` lies in
`L`. -/
noncomputable def den (L : Submodule ℤ M) (x : M) : ℕ :=
  addOrderOf (Quotient.mk x : M ⧸ L)

/-- The denominator of `x` is the order of `x` modulo `L`. -/
theorem den_def (L : Submodule ℤ M) (x : M) : L.den x = addOrderOf (Quotient.mk x : M ⧸ L) :=
  (rfl)

/-- The multiples of the denominator of `x` are the natural numbers `n` with `n • x ∈ L`. -/
theorem den_dvd_iff {n : ℕ} : L.den x ∣ n ↔ n • x ∈ L := by
  rw [den_def, addOrderOf_dvd_iff_nsmul_eq_zero, ← Quotient.mk_smul, Quotient.mk_eq_zero]

/-- The multiples of the denominator of `x` are the integers `a` with `a • x ∈ L`. -/
theorem natCast_den_dvd_iff {a : ℤ} : (L.den x : ℤ) ∣ a ↔ a • x ∈ L := by
  rw [den_def, addOrderOf_dvd_iff_zsmul_eq_zero, ← Quotient.mk_smul, Quotient.mk_eq_zero]

/-- The multiple of a vector by its denominator lies in the submodule. -/
@[simp]
theorem den_nsmul_mem (L : Submodule ℤ M) (x : M) : L.den x • x ∈ L :=
  den_dvd_iff.1 dvd_rfl

/-- A vector has denominator `1` exactly when it lies in the submodule. -/
@[simp]
theorem den_eq_one_iff : L.den x = 1 ↔ x ∈ L := by
  rw [← Nat.dvd_one, den_dvd_iff, one_nsmul]

/-- The zero vector has denominator `1`. -/
@[simp]
theorem den_zero (L : Submodule ℤ M) : L.den 0 = 1 :=
  den_eq_one_iff.2 L.zero_mem

/-- The denominator of a vector is positive exactly when a positive multiple of the vector lies in
the submodule. -/
@[simp]
theorem den_pos_iff : 0 < L.den x ↔ x ∈ L.toAddSubmonoid.nsmulSaturation := by
  rw [AddSubmonoid.mem_nsmulSaturation]
  exact ⟨fun h => ⟨L.den x, h, L.den_nsmul_mem x⟩,
    fun ⟨_, hn, hx⟩ => Nat.pos_of_dvd_of_pos (den_dvd_iff.2 hx) hn⟩

/-- Modulo a submodule with finite quotient, every vector has a positive denominator. -/
theorem den_pos (L : Submodule ℤ M) [Finite (M ⧸ L)] (x : M) : 0 < L.den x := by
  rw [den_def]
  exact addOrderOf_pos _

/-- The denominator of a vector is `0` exactly when no positive multiple of the vector lies in the
submodule. -/
@[simp]
theorem den_eq_zero_iff : L.den x = 0 ↔ x ∉ L.toAddSubmonoid.nsmulSaturation := by
  rw [← den_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- If a positive multiple of `x` lies in `L`, then the denominator of `x` is the least positive `n`
with `n • x ∈ L`. -/
theorem isLeast_den (hx : x ∈ L.toAddSubmonoid.nsmulSaturation) :
    IsLeast {n | 0 < n ∧ n • x ∈ L} (L.den x) :=
  ⟨⟨den_pos_iff.2 hx, L.den_nsmul_mem x⟩, fun _ hn => Nat.le_of_dvd hn.1 (den_dvd_iff.2 hn.2)⟩

/-- Vectors that differ by a vector of the submodule have the same denominator. -/
theorem den_eq_of_sub_mem {y : M} (h : x - y ∈ L) : L.den x = L.den y := by
  rw [den_def, den_def, (Quotient.eq L).2 h]

/-- Adding a vector of the submodule on the left does not change the denominator. -/
@[simp]
theorem den_add_of_mem_left (hx : x ∈ L) (y : M) : L.den (x + y) = L.den y :=
  den_eq_of_sub_mem (by simpa using hx)

/-- Adding a vector of the submodule on the right does not change the denominator. -/
@[simp]
theorem den_add_of_mem_right {y : M} (hy : y ∈ L) (x : M) : L.den (x + y) = L.den x :=
  den_eq_of_sub_mem (by simpa using hy)

/-- A vector and its negative have the same denominator. -/
@[simp]
theorem den_neg (L : Submodule ℤ M) (x : M) : L.den (-x) = L.den x :=
  eq_of_forall_dvd fun _ => by simp [den_dvd_iff]

/-- The denominator of a sum divides the least common multiple of the denominators. -/
theorem den_add_dvd_lcm (L : Submodule ℤ M) (x y : M) :
    L.den (x + y) ∣ (L.den x).lcm (L.den y) := by
  rw [den_dvd_iff, nsmul_add]
  exact L.add_mem (den_dvd_iff.1 (Nat.dvd_lcm_left _ _)) (den_dvd_iff.1 (Nat.dvd_lcm_right _ _))

/-- The denominator of a multiple of a vector divides the denominator of the vector. -/
theorem den_nsmul_dvd (L : Submodule ℤ M) (n : ℕ) (x : M) : L.den (n • x) ∣ L.den x := by
  rw [den_dvd_iff, nsmul_left_comm]
  exact L.nsmul_mem (L.den_nsmul_mem x) n

/-- Enlarging the submodule replaces the denominator of a vector by a divisor. -/
theorem den_dvd_den_of_le {L' : Submodule ℤ M} (h : L ≤ L') (x : M) : L'.den x ∣ L.den x :=
  den_dvd_iff.2 (h (L.den_nsmul_mem x))

/-- The denominator with respect to the preimage of a submodule under an additive map is the
denominator of the image. -/
@[simp]
theorem den_comap (L : Submodule ℤ N) (f : M →ₗ[ℤ] N) (x : M) :
    (L.comap f).den x = L.den (f x) :=
  eq_of_forall_dvd fun _ => by simp only [den_dvd_iff, mem_comap, map_nsmul]

/-- The multiples of the denominator with respect to a product of submodules are the common
multiples of the denominators of the components. -/
theorem den_pi_dvd_iff {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    {L : ∀ i, Submodule ℤ (M i)} {x : ∀ i, M i} {n : ℕ} :
    (pi Set.univ L).den x ∣ n ↔ ∀ i, (L i).den (x i) ∣ n := by
  simp [den_dvd_iff]

/-- The denominator with respect to a finite product of submodules is the least common multiple of
the denominators of the components. -/
theorem den_pi {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    (L : ∀ i, Submodule ℤ (M i)) (x : ∀ i, M i) :
    (pi Set.univ L).den x = Finset.univ.lcm fun i => (L i).den (x i) :=
  eq_of_forall_dvd fun _ => by simp [den_pi_dvd_iff]

end Den

/-- For a `ℤ`-submodule, the saturation by the nonzero integers consists of the vectors with a
positive natural multiple in the submodule. -/
theorem toAddSubmonoid_saturation_nonZeroDivisors_int {X : Type*} [AddCommGroup X]
    (P : Submodule ℤ X) :
    (saturation (nonZeroDivisors ℤ) P).toAddSubmonoid = P.toAddSubmonoid.nsmulSaturation := by
  ext x
  simp only [mem_toAddSubmonoid, mem_saturation_iff, mem_nonZeroDivisors_iff_ne_zero,
    AddSubmonoid.mem_nsmulSaturation]
  constructor
  · rintro ⟨r, hr, hx⟩
    refine ⟨r.natAbs, Int.natAbs_pos.2 hr, ?_⟩
    rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]
    exact P.smul_mem _ hx
  · rintro ⟨n, hn, hx⟩
    exact ⟨n, by exact_mod_cast hn.ne', by rwa [natCast_zsmul]⟩

end Submodule

/-- The range of an additive map regarded as a `ℤ`-linear map, as an additive submonoid, is the
range of the additive map. -/
@[simp]
theorem AddMonoidHom.mrange_toIntLinearMap {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) : AddMonoidHom.mrange f.toIntLinearMap = AddMonoidHom.mrange f :=
  SetLike.coe_injective <| by rw [coe_mrange, coe_mrange, coe_toIntLinearMap]
