/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Frobenius

/-!
# Frobenius-fixed points of a Chevalley datum

Let `D` be a Chevalley datum and `A` a commutative ring of exponential characteristic `p`. The
points of `D` over `A` fixed by the `p ^ k`-power Frobenius `D.frobenius p k A` are the points
whose matrix entries are fixed by `x ↦ x ^ p ^ k`. This file identifies them with the points of
`D` over the fixed ring: if `f : B →+* A` is injective with range the Frobenius-fixed subring
of `A`, then `f` induces an isomorphism from the points of `D` over `B` onto the Frobenius-fixed
points over `A`. For `p` prime, `k ≠ 0`, `A` an algebraic closure of `ZMod p` and `B` a field
with `q = p ^ k` elements this is the identification `G(𝔽_q) ≃* G(A)^F` of the finite group of
rational points with the fixed points of the Frobenius, for every isogeny type at once.

The compatibility of the isomorphism with the root subgroups, the torus, the positive unipotent
subgroup and the Borel subgroup is in the sibling modules
`TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Root`,
`TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Torus`,
`TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Positive` and
`TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Borel`.

No generation theorem for the points over a field is used, and none is asserted: the statements
concern the whole point group of the group scheme, not its elementary subgroup.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.pointsMulEquivFixedSubgroupFrobenius`: the isomorphism
  from the points over `B` onto the Frobenius-fixed points over `A`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mem_fixedSubgroup_frobenius_iff`: a point is Frobenius-fixed
  exactly when its matrix entries are.
* `TauCeti.DynkinType.ChevalleyDatum.fixedSubgroup_frobenius_le_of_dvd`: the Frobenius-fixed
  subgroups grow along divisibility of the exponent.
* `TauCeti.DynkinType.ChevalleyDatum.map_mem_fixedSubgroup_frobenius`,
  `TauCeti.DynkinType.ChevalleyDatum.fixedSubgroup_frobenius_le_range_map` and
  `TauCeti.DynkinType.ChevalleyDatum.range_map_eq_fixedSubgroup_frobenius`: the points over `B`
  map to Frobenius-fixed points, every Frobenius-fixed point comes from `B`, and so the image is
  the whole Frobenius-fixed subgroup.
* `TauCeti.DynkinType.ChevalleyDatum.finite_fixedSubgroup_frobenius` and
  `TauCeti.DynkinType.ChevalleyDatum.finite_fixedSubgroup_frobenius_of_isDomain`: the
  Frobenius-fixed subgroup is finite when the Frobenius-fixed subring is, in particular over a
  domain of prime characteristic `p` for `k ≠ 0`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 10–11.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

noncomputable section

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]

/-! ## Frobenius-fixed points -/

/-- A point of a Chevalley datum is fixed by the `p ^ k`-Frobenius exactly when each of its
matrix entries is fixed by `x ↦ x ^ p ^ k`. -/
theorem mem_fixedSubgroup_frobenius_iff {g : D.points A} :
    g ∈ fixedSubgroup (D.frobenius p k A) ↔
      ∀ i j, ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A) i j ^ p ^ k =
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) i j := by
  rw [frobenius_def,
    GeneralLinear.IntegralPointsPresentation.mem_fixedSubgroup_map_iterateFrobenius_iff]
  simp only [mem_frobeniusFixedSubring]

/-- The Frobenius-fixed subgroups grow along divisibility of the exponent. In the motivating
case this is the inclusion `G(𝔽_{p ^ m}) ⊆ G(𝔽_{p ^ l})`. -/
theorem fixedSubgroup_frobenius_le_of_dvd {m l : ℕ} (hml : m ∣ l) :
    fixedSubgroup (D.frobenius p m A) ≤ fixedSubgroup (D.frobenius p l A) := by
  rw [frobenius_def, frobenius_def]
  exact (D.pointsPresentation A).fixedSubgroup_map_iterateFrobenius_le_of_dvd p hml

/-- The Frobenius-fixed subgroup of the points of a Chevalley datum is finite when the
Frobenius-fixed subring of the value ring is. -/
theorem finite_fixedSubgroup_frobenius [Finite ↥(frobeniusFixedSubring A p k)] :
    Finite ↥(fixedSubgroup (D.frobenius p k A)) := by
  rw [frobenius_def]
  exact (D.pointsPresentation A).finite_fixedSubgroup_map_iterateFrobenius p k

/-- **The Frobenius-fixed points of a Chevalley datum over a domain form a finite group**, in
prime characteristic `p`, stated as `p ≠ 1` for the exponential characteristic, and for a
nontrivial power `p ^ k` of the Frobenius. For an algebraic closure of `ZMod p` this is the
finiteness of the untwisted group of Lie type of the datum over the field with `p ^ k` elements.
In characteristic zero or for `k = 0` the Frobenius is the identity, and its fixed subgroup is
the whole point group. -/
theorem finite_fixedSubgroup_frobenius_of_isDomain [IsDomain A] (hp : p ≠ 1) (hk : k ≠ 0) :
    Finite ↥(fixedSubgroup (D.frobenius p k A)) :=
  have := finite_frobeniusFixedSubring_of_ne_one A p hp k hk
  D.finite_fixedSubgroup_frobenius p k A

/-! ## The points over the fixed ring -/

variable {p k A} {B : Type w} [CommRing B] {f : B →+* A}

/-- A point of a Chevalley datum over a value ring that maps into the Frobenius-fixed subring
of `A` is Frobenius-fixed over `A`. -/
theorem map_mem_fixedSubgroup_frobenius (hf : f.range ≤ frobeniusFixedSubring A p k)
    (g : D.points B) :
    (D.pointsPresentation B).map (D.pointsPresentation A) f g ∈
      fixedSubgroup (D.frobenius p k A) := by
  rw [frobenius_def]
  exact (D.pointsPresentation A).map_mem_fixedSubgroup_map_iterateFrobenius
    (D.pointsPresentation B) hf g

/-- **Every Frobenius-fixed point comes from the smaller ring.** If `f : B →+* A` is injective
and its range contains the Frobenius-fixed subring of `A`, every point of a Chevalley datum over
`A` fixed by the `p ^ k`-Frobenius is the image of a point over `B`. -/
theorem fixedSubgroup_frobenius_le_range_map (hinj : Function.Injective f)
    (hf : frobeniusFixedSubring A p k ≤ f.range) :
    fixedSubgroup (D.frobenius p k A) ≤
      ((D.pointsPresentation B).map (D.pointsPresentation A) f).range := by
  rw [frobenius_def]
  exact (D.pointsPresentation A).fixedSubgroup_map_iterateFrobenius_le_range_map
    (D.pointsPresentation B) hinj hf

/-- If `f : B →+* A` is injective with range the Frobenius-fixed subring of `A`, the image of
the points of a Chevalley datum over `B` is the Frobenius-fixed subgroup of its points
over `A`. -/
theorem range_map_eq_fixedSubgroup_frobenius (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) :
    ((D.pointsPresentation B).map (D.pointsPresentation A) f).range =
      fixedSubgroup (D.frobenius p k A) := by
  rw [frobenius_def]
  exact (D.pointsPresentation A).range_map_eq_fixedSubgroup_map_iterateFrobenius
    (D.pointsPresentation B) hinj hf

/-- **The points over the fixed ring are the Frobenius-fixed points.** If `f : B →+* A` is
injective with range the Frobenius-fixed subring of `A`, the points of a Chevalley datum over `B`
are isomorphic, through `f`, to its points over `A` fixed by the `p ^ k`-Frobenius. For `p`
prime, `k ≠ 0`, `A` an algebraic closure of `ZMod p` and `B` a field with `q = p ^ k` elements
this is `G(𝔽_q) ≃* G(A)^F`. -/
def pointsMulEquivFixedSubgroupFrobenius (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) :
    D.points B ≃* ↥(fixedSubgroup (D.frobenius p k A)) :=
  ((D.pointsPresentation A).frobeniusFixedMulEquiv (D.pointsPresentation B) hinj hf).trans
    (MulEquiv.subgroupCongr (congrArg fixedSubgroup (D.frobenius_def p k A).symm))

/-- The isomorphism onto the Frobenius-fixed points is the map of points induced by `f`. -/
@[simp]
theorem coe_pointsMulEquivFixedSubgroupFrobenius_apply (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) (g : D.points B) :
    (D.pointsMulEquivFixedSubgroupFrobenius (p := p) (k := k) hinj hf g : D.points A) =
      (D.pointsPresentation B).map (D.pointsPresentation A) f g := by
  rw [pointsMulEquivFixedSubgroupFrobenius, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    GeneralLinear.IntegralPointsPresentation.coe_frobeniusFixedMulEquiv_apply]

/-- The inverse of the isomorphism reads a Frobenius-fixed point as a point over `B`: mapping
it back along `f` returns the point one started from. -/
@[simp]
theorem map_pointsMulEquivFixedSubgroupFrobenius_symm_apply (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) (x : ↥(fixedSubgroup (D.frobenius p k A))) :
    (D.pointsPresentation B).map (D.pointsPresentation A) f
        ((D.pointsMulEquivFixedSubgroupFrobenius hinj hf).symm x) = (x : D.points A) := by
  rw [← D.coe_pointsMulEquivFixedSubgroupFrobenius_apply hinj hf, MulEquiv.apply_symm_apply]

end

end TauCeti.DynkinType.ChevalleyDatum
