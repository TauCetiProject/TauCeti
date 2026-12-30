/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Torsion
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Data.ZMod.MonoidHomEquiv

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
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  simpa only [Set.mem_range, Units.val_pow_eq_pow_val, eq_comm] using
    (mem_range_iff_exists_units_map_eq (algebraMap K L) (t ^ n)).symm

/-- Every nonzero element of the base field is a radical in the extension. -/
theorem range_unitsMap_le_radicalSubgroup :
    (Units.map (algebraMap K L : K →* L)).range ≤ radicalSubgroup K L := by
  rintro _ ⟨c, rfl⟩
  exact mem_radicalSubgroup_iff.mpr ⟨1, Nat.one_pos, c, pow_one _⟩

/-- A cyclic decomposition of the radical quotient lifts to radicals whose powers represent
the corresponding cyclic coordinates. Each chosen radical raised to `n i` lies in the image
of the base field. -/
theorem exists_radical_generator_lifts {ι : Type*} [DecidableEq ι] {n : ι → ℕ}
    (e : (radicalSubgroup K L ⧸
        (Units.map (algebraMap K L : K →* L)).range.subgroupOf (radicalSubgroup K L)) ≃*
      ((i : ι) → Multiplicative (ZMod (n i)))) :
    ∃ (t : ι → radicalSubgroup K L) (c : ι → K),
      (∀ (i : ι) (k : ℕ), e (QuotientGroup.mk (t i ^ k)) =
        Pi.mulSingle i (Multiplicative.ofAdd (k : ZMod (n i)))) ∧
      (∀ i, ((t i).val : L) ^ n i = algebraMap K L (c i)) := by
  let T := radicalSubgroup K L
  let H := (Units.map (algebraMap K L : K →* L)).range.subgroupOf T
  let g := e.toMonoidHom.comp (QuotientGroup.mk' H)
  have hg : Function.Surjective g := e.surjective.comp QuotientGroup.mk_surjective
  choose t ht using fun i ↦ hg (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))
  have htp (i : ι) (k : ℕ) :
      g (t i ^ k) = Pi.mulSingle i (Multiplicative.ofAdd (k : ZMod (n i))) := by
    rw [map_pow, ht, ← Pi.mulSingle_pow, Multiplicative.ofAdd_natCast]
  have hbase (i : ι) : t i ^ n i ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    apply e.injective
    rw [map_one]
    simpa [g, ZMod.natCast_self, QuotientGroup.mk'_apply] using htp i (n i)
  choose u hu using fun i ↦ (Subgroup.mem_subgroupOf.mp (hbase i) :
    ((t i ^ n i : T) : Lˣ) ∈ (Units.map (algebraMap K L : K →* L)).range)
  let x (i : ι) : L := (t i).val
  have hx (i : ι) : x i ^ n i = algebraMap K L (u i : K) := by
    simpa [x] using (congrArg Units.val (hu i)).symm
  exact ⟨t, fun i ↦ (u i : K), htp, hx⟩

end TauCeti
