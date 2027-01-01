/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.Chow.ProperPushforward

/-!
# Cycles and Chow classes lying over low-dimensional points

Let `f : X ⟶ Y` be a morphism of schemes. A cycle on `X` *lies over the points of `Y` of dimension
at most `k`* if each of its points with nonzero coefficient maps to a point of `Y` whose closure
has dimension at most `k` (`AlgebraicGeometry.Scheme.Hom.cyclesOverDimLE f k`). The classes of such
`m`-cycles form a subgroup `AlgebraicGeometry.Scheme.Hom.chowClassesOverDimLE f k m` of `CH_m(X)`.

Over a field, this subgroup contains the flat pullbacks of `k`-cycles
(`Chow.ChowGroup.flatPullback_mem_chowClassesOverDimLE`), and proper pushforward kills it when
`k < m` (`Chow.ChowGroup.properPushforward_eq_zero_of_mem_chowClassesOverDimLE`): a point of
dimension `m` with image of dimension less than `m` has a residue field extension of positive
transcendence degree, so it has residue degree `0`. This is the dimension count behind Fulton,
*Intersection Theory*, Proposition 3.1 (a).

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.cyclesOverDimLE f k`, with
  `AlgebraicGeometry.Scheme.Hom.mem_cyclesOverDimLE_iff`;
* `AlgebraicGeometry.Scheme.Hom.chowClassesOverDimLE f k m`, with
  `AlgebraicGeometry.Scheme.Hom.mem_chowClassesOverDimLE_iff` and
  `AlgebraicGeometry.Scheme.Hom.congr_mem_chowClassesOverDimLE_iff`;
* `Chow.ChowGroup.flatPullback_mem_chowClassesOverDimLE` and
  `Chow.ChowGroup.properPushforward_eq_zero_of_mem_chowClassesOverDimLE`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 3.1 (a).
* [The Stacks Project, Section 42.36](https://stacks.math.columbia.edu/tag/02TV).
-/

public section

open AlgebraicGeometry Order Topology TauCeti.AlgebraicGeometry.Chow

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The cycles on `X` lying over the points of `Y` of dimension at most `k`: the cycles whose points
with nonzero coefficient map to points of `Y` whose closure has dimension at most `k`. -/
def cyclesOverDimLE (f : X ⟶ Y) (k : ℤ) : AddSubgroup (AlgebraicCycle X ℤ) :=
  Function.locallyFinsuppWithin.supported ℤ Set.univ
    (f ⁻¹' {y | ∃ n : ℕ, height y = n ∧ (n : ℤ) ≤ k})

/-- A cycle lies over the points of dimension at most `k` exactly when each point of its support
maps to a point of dimension at most `k`. -/
@[simp]
theorem mem_cyclesOverDimLE_iff {f : X ⟶ Y} {k : ℤ} {β : AlgebraicCycle X ℤ} :
    β ∈ f.cyclesOverDimLE k ↔ ∀ x ∈ β.support, ∃ n : ℕ, height (f x) = n ∧ (n : ℤ) ≤ k :=
  Iff.rfl

variable [IsLocallyNoetherian X]

/-- The classes in `CH_m(X)` of `m`-cycles lying over the points of `Y` of dimension at most `k`
(`AlgebraicGeometry.Scheme.Hom.cyclesOverDimLE`). -/
noncomputable def chowClassesOverDimLE (f : X ⟶ Y) (k m : ℤ) : AddSubgroup (ChowGroup X m) :=
  ((f.cyclesOverDimLE k).comap (cyclesOfDimension X m).subtype).map cycleClass

/-- A class lies over the points of dimension at most `k` exactly when it is the class of a cycle
lying over them. -/
theorem mem_chowClassesOverDimLE_iff {f : X ⟶ Y} {k m : ℤ} {γ : ChowGroup X m} :
    γ ∈ f.chowClassesOverDimLE k m ↔
      ∃ β : cyclesOfDimension X m, (β : AlgebraicCycle X ℤ) ∈ f.cyclesOverDimLE k ∧
        cycleClass β = γ :=
  Iff.rfl

/-- The identification `Chow.ChowGroup.congr` of Chow groups in equal dimensions preserves the
classes lying over the points of dimension at most `k`. -/
@[simp]
theorem congr_mem_chowClassesOverDimLE_iff {f : X ⟶ Y} {k m m' : ℤ} (h : m = m')
    {γ : ChowGroup X m} :
    ChowGroup.congr h γ ∈ f.chowClassesOverDimLE k m' ↔ γ ∈ f.chowClassesOverDimLE k m := by
  subst h
  simp

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.Chow.ChowGroup

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] (κ : Type u) [Field κ] [X.Over (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))]

/-- **Flat pullbacks lie over the dimension of the cycle pulled back**: for `f` flat of pure
relative dimension `n` and `α ∈ CH_k(Y)`, the class `f^* α ∈ CH_{k+n}(X)` lies over the points of
`Y` of dimension at most `k`. -/
theorem flatPullback_mem_chowClassesOverDimLE [IsLocallyNoetherian Y] [Y.Over (Spec (.of κ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of κ))] (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of κ))] (n : ℕ)
    [PureRelativeDimension n f] {k : ℤ} (α : ChowGroup Y k) :
    flatPullback κ f n α ∈ f.chowClassesOverDimLE k (k + n) := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective α
  rw [flatPullback_cycleClass]
  refine Scheme.Hom.mem_chowClassesOverDimLE_iff.mpr
    ⟨_, Scheme.Hom.mem_cyclesOverDimLE_iff.mpr fun x hx ↦ ?_, rfl⟩
  rw [Function.mem_support, cyclesPullback_apply] at hx
  obtain ⟨j, hj, rfl⟩ :=
    mem_pointsOfDimension.mp (mem_cyclesOfDimension_iff.mp α.property (left_ne_zero_of_mul hx))
  exact ⟨j, hj, le_rfl⟩

/-- **Proper pushforward kills the classes lying over lower-dimensional points**: if `f` is proper
and `k < m`, then `f_*` vanishes on the classes in `CH_m(X)` lying over the points of `Y` of
dimension at most `k`. A point of `X` of dimension `m` whose image has smaller dimension has
infinite residue field extension, hence residue degree `0`. -/
theorem properPushforward_eq_zero_of_mem_chowClassesOverDimLE [IsLocallyNoetherian Y]
    [Y.Over (Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))] (f : X ⟶ Y)
    [f.IsOver (Spec (.of κ))] [IsProper f]
    {k m : ℤ} (hkm : k < m) {γ : ChowGroup X m} (hγ : γ ∈ f.chowClassesOverDimLE k m) :
    properPushforward κ f γ = 0 := by
  obtain ⟨β, hβ, rfl⟩ := Scheme.Hom.mem_chowClassesOverDimLE_iff.mp hγ
  rw [properPushforward_cycleClass, ← map_zero cycleClass]
  congr 1
  refine Subtype.ext (Function.locallyFinsuppWithin.ext fun y ↦ ?_)
  rw [cyclesMap_apply]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  by_cases hx : (β : AlgebraicCycle X ℤ) x = 0
  · rw [hx, zero_mul]
  · have hd : f.residueDegree x = 0 := by
      by_contra hd
      have h := height_apply_eq_height_of_residueDegree_ne_zero κ f hd
      obtain ⟨n, hn, hnk⟩ :=
        Scheme.Hom.mem_cyclesOverDimLE_iff.mp hβ x (Function.mem_support.mpr hx)
      obtain ⟨j, hj, rfl⟩ := mem_pointsOfDimension.mp (mem_cyclesOfDimension_iff.mp β.property hx)
      rw [hn, hj, ENat.natCast_inj] at h
      omega
    rw [hd, Nat.cast_zero, mul_zero]

end TauCeti.AlgebraicGeometry.Chow.ChowGroup
