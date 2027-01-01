/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import TauCeti.Algebra.Module.Submodule.Saturation
import Mathlib.RingTheory.Int.Basic

/-!
# Subgroups as `ℤ`-submodules

For a `ℤ`-submodule `L` of an additive group and a vector `x`, the integers `a` with `a • x ∈ L`
form an ideal of `ℤ`, hence are the multiples of a single natural number `d`. For instance, the
vectors of a sublattice of `ℤ^m` supported on one coordinate are the multiples of `d • eᵢ`.

The saturation of `L` by the nonzero integers consists of the vectors with a positive natural
multiple in `L`. The range of an additive map of additive groups is the same submonoid whether it is
taken as a `ℤ`-submodule or directly.

## Main results

* `Submodule.exists_smul_mem_iff_dvd`: `a • x ∈ L` exactly when `d ∣ a`, for some `d : ℕ`.
* `Submodule.toAddSubmonoid_saturation_nonZeroDivisors_int`: the saturation of `L` by the nonzero
  integers is `L.toAddSubmonoid.nsmulSaturation`.
* `AddMonoidHom.toAddSubmonoid_range_toIntLinearMap`: the additive submonoid of the range of
  `f.toIntLinearMap` is `AddMonoidHom.mrange f`.
-/

public section

namespace Submodule

/-- For a `ℤ`-submodule `L` and a vector `x`, there is `d : ℕ` such that `a • x ∈ L` exactly when
`d` divides `a`. -/
theorem exists_smul_mem_iff_dvd {M : Type*} [AddCommGroup M] (L : Submodule ℤ M) (x : M) :
    ∃ d : ℕ, ∀ a : ℤ, a • x ∈ L ↔ (d : ℤ) ∣ a := by
  let I : Ideal ℤ := L.comap (LinearMap.toSpanSingleton ℤ M x)
  refine ⟨(IsPrincipal.generator I).natAbs, fun a ↦ ?_⟩
  rw [Int.natAbs_dvd, ← IsPrincipal.mem_iff_generator_dvd]
  simp [I]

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

/-- The range of an additive map, as a `ℤ`-submodule, has the range of the map as its additive
submonoid. -/
theorem AddMonoidHom.toAddSubmonoid_range_toIntLinearMap {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (f : M →+ N) :
    (LinearMap.range f.toIntLinearMap).toAddSubmonoid = AddMonoidHom.mrange f := by
  ext x
  simp [-coe_toIntLinearMap_range]
