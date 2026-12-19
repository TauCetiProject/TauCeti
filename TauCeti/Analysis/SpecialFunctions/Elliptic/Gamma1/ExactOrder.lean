/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Pointed
import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic

/-!
# The marked point of an upper-half-plane point has exact order `N`

At positive level `N`, the point given by `1 / N` on `E_z = ℂ / (ℤ z + ℤ)` has exact order `N`
(`UpperHalfPlane.addOrderOf_weierstrassPoint_one_div`), so the marked lattice curve
`UpperHalfPlane.pointedWeierstrassCurve N z` belongs to
`TauCeti.PointedWeierstrassCurve.exactOrder ℂ N`
(`UpperHalfPlane.pointedWeierstrassCurve_mem_exactOrder`). Both follow from the order of the
division points of a basis period (`PeriodPair.addOrderOf_weierstrassPoint_latticeBasis_div`).
So the automorphism `-1` of `E_z` fixes this point, `-P = P`, exactly when `2 • P = 0`, that is
when `N ∣ 2`; with the point `0` at `N = 0`, this is `N ≤ 2` at every level
(`UpperHalfPlane.neg_weierstrassPoint_inv_natCast_eq_iff`).
-/

public section

open Complex TauCeti

namespace UpperHalfPlane

variable {N : ℕ}

/-- The point of `1 / N` on `E_z` has exact order `N`. -/
theorem addOrderOf_weierstrassPoint_one_div [NeZero N] (z : ℍ) :
    addOrderOf (z.periodPair.weierstrassPoint (1 / N)) = N := by
  simpa using z.periodPair.addOrderOf_weierstrassPoint_latticeBasis_div N 1

/-- **`-1` fixes the point `1 / N` exactly for `N ≤ 2`**: for `N ≥ 1`, `-P = P` means
`2 • P = 0`, that is `N ∣ 2`, the condition for `-I ∈ Γ₁(N)`
(`CongruenceSubgroup.neg_one_mem_Gamma1_iff`); at `N = 0` the point is `0`, as `0⁻¹ = 0`. The
point is written `N⁻¹`, the `simp` normal form of `1 / N`. -/
@[simp]
theorem neg_weierstrassPoint_inv_natCast_eq_iff (z : ℍ) :
    -z.periodPair.weierstrassPoint (N : ℂ)⁻¹ = z.periodPair.weierstrassPoint (N : ℂ)⁻¹ ↔
      N ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have : NeZero N := ⟨hN⟩
  rw [neg_eq_iff_add_eq_zero, ← two_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, inv_eq_one_div,
    addOrderOf_weierstrassPoint_one_div, Nat.dvd_prime Nat.prime_two]
  omega

/-- The pair `(E_z, P_z)` is an elliptic curve with a point of exact order `N`. -/
theorem pointedWeierstrassCurve_mem_exactOrder [NeZero N] (z : ℍ) :
    z.pointedWeierstrassCurve N ∈ PointedWeierstrassCurve.exactOrder ℂ N := by
  rw [pointedWeierstrassCurve_def, PointedWeierstrassCurve.mem_exactOrder_iff]
  exact ⟨inferInstanceAs z.periodPair.weierstrassCurve.IsElliptic,
    addOrderOf_weierstrassPoint_one_div z⟩

end UpperHalfPlane
