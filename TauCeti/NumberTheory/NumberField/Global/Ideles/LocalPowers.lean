/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.PowerClasses
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.LocalPowers
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.Analysis.Normed.Field.Powers

/-!
# The index of the finite ideles that are `n`-th powers at finitely many places

Let `K` be a number field, `n ≠ 0` and `S` a finite set of finite places of `K`. The finite ideles
that are `n`-th powers at the places of `S`
(`IsDedekindDomain.FiniteAdeleRing.localPowerSubgroup`) have index
`∏_{v ∈ S} #(K_vˣ ⧸ (K_vˣ)ⁿ)` (`IsDedekindDomain.FiniteAdeleRing.index_localPowerSubgroup`),
and that product is at most `n ^ (2 #S + [K : ℚ])`
(`TauCeti.GlobalNumberFields.prod_card_powerClasses_adicCompletion_le`). So the index is finite
and at most `n ^ (2 #S + [K : ℚ])`, with no assumption on the roots of unity in `K` or on the places
in `S`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.index_localPowerSubgroup_le`: for `n ≠ 0`, the finite ideles
  that are `n`-th powers at the places of `S` have index at most `n ^ (2 #S + [K : ℚ])`.
* `IsDedekindDomain.FiniteAdeleRing.instFiniteIndexLocalPowerSubgroup`: for `n ≠ 0` they have
  finite index.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_localPowerSubgroup`: for a finite set `W` of finite
  places and `n ≠ 0`, `localPowerSubgroup K W n` is open in `𝔸_{K,f}^×`.

## References

* J. S. Milne, *Class Field Theory*, Chapter VII, §5 (the index of local `n`-th powers).
* Corresponding statements in the formalization https://github.com/lsernau/grh-lean (commit
  72fead102f663d5c7a407964a13dc0cf9d977207, `Lib/ClassField/Global/ExistenceTheorem`):
  `New.index_pow_local_le`, `New.index_idelesPowAt_ne_zero_and_le`.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace IsDedekindDomain.FiniteAdeleRing

variable {K : Type*} [Field K] [NumberField K]

/-- **The index of the finite ideles that are `n`-th powers at `S`.** For `n ≠ 0` and a finite
set `S` of finite places of a number field `K`, the finite ideles that are `n`-th powers at the
places of `S` have index at most `n ^ (2 #S + [K : ℚ])` in the finite ideles. -/
theorem index_localPowerSubgroup_le (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ}
    (hn : n ≠ 0) :
    (localPowerSubgroup K (S : Set (HeightOneSpectrum (𝓞 K))) n).index ≤
      n ^ (2 * S.card + Module.finrank ℚ K) := by
  rw [index_localPowerSubgroup]
  exact prod_card_powerClasses_adicCompletion_le S hn

/-- For `n ≠ 0` and a finite set `S` of finite places of a number field, the finite ideles that
are `n`-th powers at the places of `S` have finite index. -/
instance instFiniteIndexLocalPowerSubgroup (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ)
    [NeZero n] : (localPowerSubgroup K (S : Set (HeightOneSpectrum (𝓞 K))) n).FiniteIndex := by
  refine ⟨?_⟩
  rw [index_localPowerSubgroup, Finset.prod_ne_zero_iff]
  intro v _
  rw [← Subgroup.index_eq_card]
  exact Subgroup.FiniteIndex.index_ne_zero

/-- For a finite set `W` of finite places of a number field `K` and `n ≠ 0`, the finite ideles
that are `n`-th powers at every place of `W` form an open subgroup of `𝔸_{K,f}^×`. -/
theorem isOpen_localPowerSubgroup {W : Set (HeightOneSpectrum (𝓞 K))} (hW : W.Finite)
    {n : ℕ} (hn : n ≠ 0) :
    IsOpen (localPowerSubgroup K W n : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  have hcoe : (localPowerSubgroup K W n : Set (FiniteAdeleRing (𝓞 K) K)ˣ) =
      ⋂ v ∈ W, unitsProj K v ⁻¹'
        ((powMonoidHom n : (v.adicCompletion K)ˣ →* _).range : Set (v.adicCompletion K)ˣ) := by
    ext x
    simp [mem_localPowerSubgroup_iff]
  rw [hcoe]
  refine hW.isOpen_biInter fun v _ ↦ ?_
  refine (TauCeti.isOpen_range_powMonoidHom_units (K := v.adicCompletion K) ?_).preimage
    (continuous_unitsProj v)
  rw [← map_natCast (algebraMap K (v.adicCompletion K))]
  exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn)

end IsDedekindDomain.FiniteAdeleRing
