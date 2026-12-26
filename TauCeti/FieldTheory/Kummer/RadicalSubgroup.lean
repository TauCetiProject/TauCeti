/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.GroupTheory.Torsion

/-!
# Radicals in a field extension

The radicals in `L / K` are the nonzero elements of `L` with a positive power in `K`.
They form the preimage of the torsion subgroup of `Lˣ / Kˣ`.
-/

public section

namespace TauCeti

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The subgroup of `Lˣ` consisting of elements with a positive power in the base field. -/
def radicalSubgroup : Subgroup Lˣ :=
  (CommGroup.torsion (Lˣ ⧸ (Units.map (algebraMap K L : K →* L)).range)).comap
    (QuotientGroup.mk' _)

variable {K L}

/-- Membership in the radical subgroup means a positive power is in the image of the
base field. -/
@[simp]
theorem mem_radicalSubgroup_iff {t : Lˣ} :
    t ∈ radicalSubgroup K L ↔
      ∃ n : ℕ, 0 < n ∧ ∃ c : K, (t : L) ^ n = algebraMap K L c := by
  simp only [radicalSubgroup, Subgroup.mem_comap, CommGroup.mem_torsion,
    isOfFinOrder_iff_pow_eq_one, QuotientGroup.mk'_apply, ← QuotientGroup.mk_pow,
    QuotientGroup.eq_one_iff,
    MonoidHom.mem_range]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, (congrArg Units.val hc).symm⟩
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp [t.ne_zero] at hc
    exact ⟨Units.mk0 c hc0, Units.ext hc.symm⟩

/-- Every nonzero element of the base field is a radical in the extension. -/
theorem range_unitsMap_le_radicalSubgroup :
    (Units.map (algebraMap K L : K →* L)).range ≤ radicalSubgroup K L := by
  rintro _ ⟨c, rfl⟩
  exact mem_radicalSubgroup_iff.mpr ⟨1, Nat.one_pos, c, pow_one _⟩

end TauCeti
