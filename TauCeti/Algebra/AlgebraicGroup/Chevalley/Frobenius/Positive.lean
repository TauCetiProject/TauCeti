/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Coordinates

/-!
# Frobenius-fixed points of the positive unipotent subgroup of a Chevalley datum

Let `D` be a Chevalley datum, `A` a commutative ring of exponential characteristic `p`, and
`f : B →+* A` a ring homomorphism whose range is the subring of `A` fixed by `x ↦ x ^ p ^ k`.
This file shows that the Frobenius-fixed points of the positive unipotent subgroup `U(A)` are
the image of `U(B)`. No injectivity of `f` is needed.

For `p` prime, `k ≠ 0`, `A` an algebraic closure of `ZMod p` and `B` the field with `q = p ^ k`
elements this is the equality `U^F = U(𝔽_q)` for the Frobenius `F`: the unipotent subgroup of the
finite group of fixed points is that of the Chevalley datum over `𝔽_q`.

The statement rests on uniqueness of coordinates. An element of `U(A)` has unique positive root
coordinates, and these are natural in the value ring, so the Frobenius raises each coordinate to
its `p ^ k`-th power.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.map_positivePoints_eq_inf_fixedSubgroup_frobenius`:
  the image of `U(B)` is the group of Frobenius-fixed points of `U(A)`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 3 and 11.
* R. W. Carter, *Simple Groups of Lie Type*, Chapters 5 and 8.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable {p k : ℕ} {A : Type v} [CommRing A] [ExpChar A p]
variable {B : Type w} [CommRing B] {f : B →+* A}

/-- **The unipotent subgroup over the fixed ring maps onto the Frobenius-fixed points of the
unipotent subgroup.** If the range of `f : B →+* A` is the Frobenius-fixed subring of `A`, the
image of the positive unipotent subgroup `U(B)` is the group of Frobenius-fixed points of
`U(A)`. -/
theorem map_positivePoints_eq_inf_fixedSubgroup_frobenius
    (hf : f.range = frobeniusFixedSubring A p k) :
    (D.positivePoints B).map ((D.pointsPresentation B).map (D.pointsPresentation A) f) =
      D.positivePoints A ⊓ fixedSubgroup (D.frobenius p k A) := by
  classical
  refine le_antisymm (le_inf (D.map_positivePoints_le f) ?_) ?_
  · rintro _ ⟨g, -, rfl⟩
    exact D.map_mem_fixedSubgroup_frobenius hf.le g
  · rintro x ⟨hx, hfix⟩
    -- Coordinates on `U` along a list of all positive roots; they are natural in the value ring.
    let l := (Finset.univ : Finset {γ // γ ∈ posRoots (t.rationalRootSystem ht)
      (t.rationalBase ht)}).toList
    have hl : l.Nodup := Finset.nodup_toList _
    have hall : ∀ γ, γ ∈ l := fun γ => Finset.mem_toList.mpr (Finset.mem_univ γ)
    -- The Frobenius acts on `U(A)` by the change of value ring along `x ↦ x ^ p ^ k`.
    have hmap : D.mapPositivePoints (iterateFrobenius A p k) ⟨x, hx⟩ = ⟨x, hx⟩ := by
      refine Subtype.ext ?_
      rw [coe_mapPositivePoints_apply, ← frobenius_def]
      exact mem_fixedSubgroup.mp hfix
    -- So it raises each coordinate to its `p ^ k`-th power, and each coordinate is fixed.
    have hc := congrArg (D.positiveRootEquiv l hl hall A).symm hmap
    rw [positiveRootEquiv_symm_map] at hc
    have hb : ∀ γ, ∃ b : B, f b = (D.positiveRootEquiv l hl hall A).symm ⟨x, hx⟩ γ := fun γ =>
      hf.ge (mem_frobeniusFixedSubring.mpr
        ((iterateFrobenius_def p k _).symm.trans (congrFun hc γ)))
    choose b hb using hb
    -- The point over `B` with the lifted coordinates maps to `x`.
    refine ⟨D.positiveRootEquiv l hl hall B b, SetLike.coe_mem _, ?_⟩
    rw [← coe_mapPositivePoints_apply, map_positiveRootEquiv, (funext hb : f ∘ b = _),
      Equiv.apply_symm_apply]

end TauCeti.DynkinType.ChevalleyDatum
