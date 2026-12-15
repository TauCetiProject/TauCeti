/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Ideal.Int
import TauCeti.Algebra.Module.Rat
import TauCeti.Algebra.Module.Torsion.EulerQuotient

/-!
# The number of torsion points of a quotient by a full lattice

Let `L` be a full lattice in a finite-dimensional real vector space `E` and `f : E →+ G` a
surjective homomorphism of abelian groups with kernel `L`, so that `G` is a copy of the torus
`E ⧸ L`. For every integer `m`, the elements of `G` killed by `m` number `|m| ^ dim E`:
multiplication by `m ≠ 0` is bijective on `E`, so the connecting map of the snake lemma identifies
them with `L ⧸ mL`, and `L` is free of rank `dim E`. For `m = 0` both sides are `0`, unless
`E = 0`, when both are `1`.

## Main results

* `ZLattice.natCard_torsionBy_of_surjective_of_ker_eq`: if `f : E →+ G` is surjective with kernel a
  full lattice of a finite-dimensional real vector space `E`, then `|m| ^ dim E` elements of `G`
  are killed by `m`, for every integer `m`.
* `ZLattice.natCard_torsionBy_of_surjective_of_ker_eq_of_complex`: for a finite-dimensional complex
  vector space `V` the count is `|m| ^ (2 * dim_ℂ V)`.

## References

* Compare `New.Uniformisation.card_torsion` (`Lib/Shimura/Uniformisation/HolomorphicFamilies`, in
  the folder `grh` of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Function Module Submodule

namespace ZLattice

variable {G : Type*} [AddCommGroup G]

/-- **The torsion count of a torus.** If `f : E →+ G` is a surjective homomorphism from a
finite-dimensional real vector space whose kernel is a full lattice `L`, then for every integer
`m` exactly `|m| ^ dim E` elements of `G` are killed by `m`. For `m = 0` this says that `G` is
infinite unless `E = 0`. -/
theorem natCard_torsionBy_of_surjective_of_ker_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {f : E →+ G} (hf : Surjective f) (hker : f.ker = L.toAddSubgroup) (m : ℤ) :
    Nat.card (torsionBy ℤ G m) = m.natAbs ^ finrank ℝ E := by
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hexact : Exact L.subtype f.toIntLinearMap := fun x ↦ by
    rw [AddMonoidHom.coe_toIntLinearMap, ← AddMonoidHom.mem_ker, hker]
    simp
  -- The count for `m ≠ 0`, through the connecting isomorphism with `L ⧸ mL`.
  have key (k : ℤ) (hk : k ≠ 0) : Nat.card (torsionBy ℤ G k) = k.natAbs ^ finrank ℝ E := by
    have hq : Nat.card (ℤ ⧸ Ideal.span {k}) = k.natAbs := by
      rw [← Int.span_natAbs, Int.card_ideal_quot]
    rw [TauCeti.natCard_torsionBy_eq_pow_finrank_of_exact k hexact L.injective_subtype hf
      (TauCeti.bijective_zsmul_of_ne_zero ℝ hk), hq, ZLattice.rank ℝ L]
  rcases eq_or_ne m 0 with rfl | hm
  · rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hpos
    · -- `E = 0`, so `G = 0`.
      have : Subsingleton E := finrank_zero_iff.mp h0
      have : Subsingleton G := hf.subsingleton
      simp [h0]
    · -- `G` is infinite, as it has `k ^ dim E` elements killed by `k`, for every `k`.
      have : Infinite G := not_finite_iff_infinite.mp fun hfin ↦ by
        have hle := Nat.card_le_card_of_injective _
          (torsionBy ℤ G ((Nat.card G + 1 : ℕ) : ℤ)).injective_subtype
        rw [key _ (by positivity), Int.natAbs_natCast] at hle
        exact absurd (hle.trans' (Nat.le_self_pow hpos.ne' _)) (by lia)
      simp [hpos.ne']
  · exact key m hm

/-- **The torsion count of a complex torus.** If `f : V →+ G` is a surjective homomorphism from a
finite-dimensional complex vector space whose kernel is a full lattice `L`, then for every
integer `m` exactly `|m| ^ (2 * dim_ℂ V)` elements of `G` are killed by `m`. -/
theorem natCard_torsionBy_of_surjective_of_ker_eq_of_complex {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] (L : Submodule ℤ V) [DiscreteTopology L]
    [IsZLattice ℝ L] {f : V →+ G} (hf : Surjective f) (hker : f.ker = L.toAddSubgroup) (m : ℤ) :
    Nat.card (torsionBy ℤ G m) = m.natAbs ^ (2 * finrank ℂ V) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  rw [natCard_torsionBy_of_surjective_of_ker_eq L hf hker, finrank_real_of_complex]

end ZLattice
