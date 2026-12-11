/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.FixedPoints
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Frobenius

/-!
# Frobenius-fixed points of a presented matrix point group

Let `P` present a subgroup of `GLₙ(A)` as the `A`-points of an integral Hopf ideal, for a
commutative ring `A` of exponential characteristic `p`. The `p ^ k`-power map of `A` induces the
endomorphism `P.map P (iterateFrobenius A p k)` of the point group, its `p ^ k`-Frobenius. This
file describes the fixed points of that Frobenius through the points of the same Hopf ideal over
a second ring `B` mapping injectively to `A`.

A point is Frobenius-fixed exactly when its matrix entries lie in the Frobenius-fixed subring
of `A`. If `f : B →+* A` is injective and its range contains that subring, every Frobenius-fixed
point is the image of a point over `B`; if the range is that subring, the point group over `B`
is isomorphic to the Frobenius-fixed subgroup. For `p` prime, `k ≠ 0`, `A` an algebraic closure
of `ZMod p` and `B` a field with `p ^ k` elements this is `G(𝔽_q) ≃* G(A)^F` for an arbitrary
copy `B` of `𝔽_q`, rather than for the fixed subring itself as in
`TauCeti.GeneralLinear.frobeniusFixedMulEquivOfCoeEq`.

The lifting statement is the case of the Frobenius in
`TauCeti.GeneralLinear.IntegralPointsPresentation.fixedSubgroup_map_le_range_map`, which holds
for every ring endomorphism of `A`. For `B` the Frobenius-fixed subring itself it is one
inclusion of `TauCeti.GeneralLinear.map_hopfIdealPointsSubgroup_frobeniusFixedSubring`, the
theorem that first identified the Frobenius-fixed points with the points over that subring.

It is also what `MonoidHom.fixedSubgroupCongrOfInjective` needs to descend twisted fixed
points. If an endomorphism `Φ` of the points over `A` has only Frobenius-fixed fixed points,
as happens when a power of `Φ` is the Frobenius, then its fixed points lie in the image of the
points over `B`, so they are the fixed points of any endomorphism of the points over `B` that `f`
intertwines with `Φ`.

## Main definitions

* `TauCeti.GeneralLinear.IntegralPointsPresentation.frobeniusFixedMulEquiv`: the points over `B`
  are the Frobenius-fixed points over `A`, when `f : B →+* A` is injective with range the
  Frobenius-fixed subring.

## Main results

All in the namespace `TauCeti.GeneralLinear.IntegralPointsPresentation`.

* `mem_fixedSubgroup_map_iterateFrobenius_iff`: a point is Frobenius-fixed exactly when its
  entries are.
* `fixedSubgroup_map_iterateFrobenius_le_range_map`: every Frobenius-fixed point comes from a
  point over `B`.
* `range_map_eq_fixedSubgroup_map_iterateFrobenius`: the image of the points over `B` is the
  Frobenius-fixed subgroup.
* `fixedSubgroup_map_iterateFrobenius_le_of_dvd`: the Frobenius-fixed subgroups grow along
  divisibility of the exponent.
* `finite_fixedSubgroup_map_iterateFrobenius`: the Frobenius-fixed subgroup is finite when the
  Frobenius-fixed subring is.

## References

* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
-/

public section

namespace TauCeti.GeneralLinear.IntegralPointsPresentation

universe v w

noncomputable section

variable {n : ℕ} {I : HopfIdeal ℤ (coordinateHopfAlgebra ℤ n)}
variable {A : Type v} {B : Type w} [CommRing A] [CommRing B]
variable (P : IntegralPointsPresentation n I A) (Q : IntegralPointsPresentation n I B)
variable (p k : ℕ) [ExpChar A p]

/-! ## Frobenius-fixed points -/

/-- A presented point is fixed by the `p ^ k`-Frobenius exactly when each of its matrix entries
lies in the Frobenius-fixed subring. -/
theorem mem_fixedSubgroup_map_iterateFrobenius_iff {g : P.val} :
    g ∈ fixedSubgroup (P.map P (iterateFrobenius A p k)) ↔
      ∀ i j, ((g : Matrix.GeneralLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A) i j ∈
        frobeniusFixedSubring A p k := by
  rw [mem_fixedSubgroup, ← Matrix.GeneralLinearGroup.map_iterateFrobenius_eq_self_iff,
    ← P.coe_map P, Subtype.ext_iff]

/-- The Frobenius-fixed subgroups grow along divisibility of the exponent. In the motivating
case this is the inclusion `G(𝔽_{p ^ m}) ⊆ G(𝔽_{p ^ l})`. -/
theorem fixedSubgroup_map_iterateFrobenius_le_of_dvd {m l : ℕ} (hml : m ∣ l) :
    fixedSubgroup (P.map P (iterateFrobenius A p m)) ≤
      fixedSubgroup (P.map P (iterateFrobenius A p l)) := by
  -- Read both fixed subgroups in the ambient general linear group, where the inclusion is
  -- `Matrix.GeneralLinearGroup.fixedSubgroup_map_iterateFrobenius_le_of_dvd`.
  refine (Subgroup.map_le_map_iff_of_injective P.val.subtype_injective).mp ?_
  rw [map_subtype_fixedSubgroup_of_coe_eq _ _ (P.coe_map P (iterateFrobenius A p m)),
    map_subtype_fixedSubgroup_of_coe_eq _ _ (P.coe_map P (iterateFrobenius A p l))]
  exact inf_le_inf_left _
    (Matrix.GeneralLinearGroup.fixedSubgroup_map_iterateFrobenius_le_of_dvd p hml)

/-! ## Points over a second value ring -/

variable {p k} {f : B →+* A}

/-- A point over a value ring that maps into the Frobenius-fixed subring is Frobenius-fixed. -/
theorem map_mem_fixedSubgroup_map_iterateFrobenius
    (hf : f.range ≤ frobeniusFixedSubring A p k) (g : Q.val) :
    Q.map P f g ∈ fixedSubgroup (P.map P (iterateFrobenius A p k)) := by
  refine (P.mem_fixedSubgroup_map_iterateFrobenius_iff p k).mpr fun i j => ?_
  rw [coe_map_apply]
  exact hf ⟨_, rfl⟩

/-- **Every Frobenius-fixed point comes from the smaller ring.** If `f : B →+* A` is injective
and its range contains the Frobenius-fixed subring of `A`, then every point over `A` fixed by the
`p ^ k`-Frobenius is the image of a point over `B`.

This is `TauCeti.GeneralLinear.IntegralPointsPresentation.fixedSubgroup_map_le_range_map` for the
Frobenius. For `B` the Frobenius-fixed subring it is the inclusion of the fixed points into the
points over that subring in
`TauCeti.GeneralLinear.map_hopfIdealPointsSubgroup_frobeniusFixedSubring`; the statement here
replaces the subring by any ring embedded in `A` whose image contains it. -/
theorem fixedSubgroup_map_iterateFrobenius_le_range_map (hinj : Function.Injective f)
    (hf : frobeniusFixedSubring A p k ≤ f.range) :
    fixedSubgroup (P.map P (iterateFrobenius A p k)) ≤ (Q.map P f).range :=
  P.fixedSubgroup_map_le_range_map Q hinj fun a ha =>
    hf (mem_frobeniusFixedSubring.mpr ((iterateFrobenius_def p k a).symm.trans ha))

/-- If `f : B →+* A` is injective with range the Frobenius-fixed subring of `A`, the image of the
points over `B` is the Frobenius-fixed subgroup of the points over `A`. -/
theorem range_map_eq_fixedSubgroup_map_iterateFrobenius (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) :
    (Q.map P f).range = fixedSubgroup (P.map P (iterateFrobenius A p k)) := by
  refine le_antisymm ?_ (P.fixedSubgroup_map_iterateFrobenius_le_range_map Q hinj hf.ge)
  rintro _ ⟨g, rfl⟩
  exact P.map_mem_fixedSubgroup_map_iterateFrobenius Q hf.le g

/-- **The points over the fixed ring are the Frobenius-fixed points.** If `f : B →+* A` is
injective with range the Frobenius-fixed subring of `A`, the point group over `B` is isomorphic,
through `f`, to the subgroup of the points over `A` fixed by the `p ^ k`-Frobenius. For `p`
prime, `k ≠ 0`, `B` a field with `p ^ k` elements and `A` a domain of characteristic `p`, every
`f` qualifies. -/
def frobeniusFixedMulEquiv (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) :
    Q.val ≃* ↥(fixedSubgroup (P.map P (iterateFrobenius A p k))) :=
  (MonoidHom.ofInjective (Q.map_injective P hinj)).trans
    (MulEquiv.subgroupCongr (P.range_map_eq_fixedSubgroup_map_iterateFrobenius Q hinj hf))

/-- The isomorphism onto the Frobenius-fixed points is the map of points induced by `f`. -/
@[simp]
theorem coe_frobeniusFixedMulEquiv_apply (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) (g : Q.val) :
    (P.frobeniusFixedMulEquiv Q (p := p) (k := k) hinj hf g : P.val) = Q.map P f g := by
  rw [frobeniusFixedMulEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply]

/-- The inverse of the isomorphism reads a Frobenius-fixed point as a point over `B`: mapping
it back along `f` returns the point one started from. -/
@[simp]
theorem map_frobeniusFixedMulEquiv_symm_apply (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k)
    (x : ↥(fixedSubgroup (P.map P (iterateFrobenius A p k)))) :
    Q.map P f ((P.frobeniusFixedMulEquiv Q hinj hf).symm x) = (x : P.val) := by
  rw [← P.coe_frobeniusFixedMulEquiv_apply Q hinj hf, MulEquiv.apply_symm_apply]

variable (p k) in
/-- The Frobenius-fixed subgroup is finite when the Frobenius-fixed subring is. For a domain of
prime characteristic `p` and `k ≠ 0` the hypothesis is
`TauCeti.finite_frobeniusFixedSubring`. -/
theorem finite_fixedSubgroup_map_iterateFrobenius [Finite ↥(frobeniusFixedSubring A p k)] :
    Finite ↥(fixedSubgroup (P.map P (iterateFrobenius A p k))) :=
  Finite.of_equiv _
    (P.frobeniusFixedMulEquiv
      (⟨_, rfl⟩ : IntegralPointsPresentation n I ↥(frobeniusFixedSubring A p k))
      (frobeniusFixedSubring A p k).subtype_injective
      (frobeniusFixedSubring A p k).range_subtype).toEquiv

end

end TauCeti.GeneralLinear.IntegralPointsPresentation
