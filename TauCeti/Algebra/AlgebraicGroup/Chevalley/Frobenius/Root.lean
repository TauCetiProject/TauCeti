/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ClosedImmersion

/-!
# Frobenius-fixed points of the root subgroups of a Chevalley datum

Let `D` be a Chevalley datum and `A` a commutative ring of exponential characteristic `p`. A root
element `x_γ(u)` of the points of `D` over `A` is fixed by the `p ^ k`-Frobenius exactly when
`u ^ p ^ k = u`. Consequently, if the range of `f : B →+* A` is the Frobenius-fixed subring of
`A`, the Frobenius-fixed points of the root subgroup `x_γ(A)` are the image of the root subgroup
`x_γ(B)` of the points over `B`.

For `p` prime, `k ≠ 0`, `A` an algebraic closure of `ZMod p` and `B` a field with `q = p ^ k`
elements, this says that the root groups of the finite untwisted group of Lie type are the
`x_γ(𝔽_q)`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.rootSubgroupPoints_mem_fixedSubgroup_frobenius_iff`: a root
  element is Frobenius-fixed exactly when its parameter is.
* `TauCeti.DynkinType.ChevalleyDatum.map_range_rootSubgroupPoints_eq_inf_fixedSubgroup_frobenius`:
  the root subgroup over `B` maps onto the Frobenius-fixed points of the root subgroup over `A`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 10–11.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]

/-- **A root element is Frobenius-fixed exactly when its parameter is**: `x_γ(u)` is fixed by
the `p ^ k`-Frobenius if and only if `u ^ p ^ k = u`. -/
-- A pre-simplification rule of high priority, so that it is tried before `mem_fixedSubgroup`
-- turns the membership into an equation between root elements.
@[simp↓ high]
theorem rootSubgroupPoints_mem_fixedSubgroup_frobenius_iff (γ : Fin t.numRoots) {u : A} :
    D.rootSubgroupPoints γ A (Multiplicative.ofAdd u) ∈ fixedSubgroup (D.frobenius p k A) ↔
      u ^ p ^ k = u := by
  rw [mem_fixedSubgroup, frobenius_rootSubgroupPoints,
    (D.rootSubgroupPoints_injective γ A).eq_iff, Multiplicative.ofAdd.apply_eq_iff_eq]

variable {p k A} {B : Type w} [CommRing B] {f : B →+* A}

/-- **The root subgroup over the fixed ring maps onto the Frobenius-fixed points of the root
subgroup.** If the range of `f : B →+* A` is the Frobenius-fixed subring of `A`, the image of
the root subgroup `x_γ(B)` is the group of Frobenius-fixed points of the root subgroup `x_γ(A)`.
For `p` prime, `k ≠ 0`, `A` an algebraic closure of `ZMod p` and `B` a field with `p ^ k`
elements, these are the finite root groups `x_γ(𝔽_q)`. -/
theorem map_range_rootSubgroupPoints_eq_inf_fixedSubgroup_frobenius
    (hf : f.range = frobeniusFixedSubring A p k) (γ : Fin t.numRoots) :
    (D.rootSubgroupPoints γ B).range.map
        ((D.pointsPresentation B).map (D.pointsPresentation A) f) =
      (D.rootSubgroupPoints γ A).range ⊓ fixedSubgroup (D.frobenius p k A) := by
  ext x
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨⟨_, (D.map_rootSubgroupPoints f γ b).symm⟩, D.map_mem_fixedSubgroup_frobenius hf.le _⟩
  · rintro ⟨⟨u, rfl⟩, hu⟩
    obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨b, rfl⟩ := hf.ge (mem_frobeniusFixedSubring.mpr
      ((D.rootSubgroupPoints_mem_fixedSubgroup_frobenius_iff p k A γ).mp hu))
    exact ⟨_, ⟨Multiplicative.ofAdd b, rfl⟩, D.map_rootSubgroupPoints f γ _⟩

end TauCeti.DynkinType.ChevalleyDatum
