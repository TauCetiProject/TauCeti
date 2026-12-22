/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Weyl
public import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain

/-!
# Dominant weights of a Cartan datum of finite type

For a Cartan datum of finite type, the dominant weights are the dominant chamber of the root
pairing of the datum, which is a fundamental domain for the action of the Weyl group on the weight
lattice `X`.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.isDominant_iff_mem_dominantChamber`: the dominant weights are
  the dominant chamber.
* `TauCeti.CartanDatum.IsFiniteType.existsUnique_isDominant_weightAction`: every orbit of the Weyl
  group in `X` contains exactly one dominant weight.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1, no. 10.
-/

public section

open Set RootPairing

namespace TauCeti.CartanDatum.IsFiniteType

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} (hD : D.IsFiniteType)

/-- The dominant weights of the datum are those in the dominant chamber of its root pairing. -/
theorem isDominant_iff_mem_dominantChamber {lam : X} :
    D.IsDominant lam ↔ lam ∈ dominantChamber hD.toRootPairing hD.base := by
  rw [isDominant_iff, mem_dominantChamber]
  refine ⟨fun h j hj ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hD.mem_support_base_iff.mp hj
    simpa [coweight_def] using h i
  · simpa [coweight_def] using h _ (hD.baseIdx_mem_support i)

include hD in
/-- **Every orbit of the Weyl group in `X` contains exactly one dominant weight.** -/
theorem existsUnique_isDominant_weightAction (x : X) :
    ∃! y, (∃ w, D.weightAction w x = y) ∧ D.IsDominant y := by
  have h := existsUnique_mem_orbit_inter_dominantChamber hD.toRootPairing hD.base x
  refine (existsUnique_congr fun y ↦ ?_).mp h
  rw [mem_inter_iff, hD.isDominant_iff_mem_dominantChamber, MulAction.mem_orbit_iff,
    ← hD.weylGroupEquiv.exists_congr_right]
  simp

end TauCeti.CartanDatum.IsFiniteType
