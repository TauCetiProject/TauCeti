/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Basic
import TauCeti.Algebra.Group.Units.Basic

/-!
# Frobenius-fixed points of the torus of a Chevalley datum

Let `D` be a Chevalley datum and `A` a commutative ring of exponential characteristic `p`. The
torus point of the points of `D` over `A` with parameter `s` is fixed by the `p ^ k`-Frobenius
exactly when `s ^ p ^ k = s`. Consequently, if `f : B →+* A` is injective with range the
Frobenius-fixed subring of `A`, the Frobenius-fixed points of the torus over `A` are the image
of the torus of the points over `B`.

For `p` prime, `k ≠ 0`, `A` an algebraic closure of `ZMod p` and `B` a field with `q = p ^ k`
elements, this says that the torus of the finite untwisted group of Lie type is the torus over
`𝔽_q`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.torusPoints_mem_fixedSubgroup_frobenius_iff`: a torus
  element is Frobenius-fixed exactly when its parameter is.
* `TauCeti.DynkinType.ChevalleyDatum.map_range_torusPoints_eq_inf_fixedSubgroup_frobenius`:
  the torus over `B` maps onto the Frobenius-fixed points of the torus over `A`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 10–11.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]

/-- **A torus element is Frobenius-fixed exactly when its parameter is**: the torus point with
parameter `s` is fixed by the `p ^ k`-Frobenius if and only if `s ^ p ^ k = s`. -/
-- A pre-simplification rule of high priority, so that it is tried before `mem_fixedSubgroup`
-- turns the membership into an equation between torus elements.
@[simp↓ high]
theorem torusPoints_mem_fixedSubgroup_frobenius_iff {s : Fin t.rank → Aˣ} :
    D.torusPoints A s ∈ fixedSubgroup (D.frobenius p k A) ↔ s ^ p ^ k = s := by
  rw [mem_fixedSubgroup, frobenius_torusPoints, (D.torusPoints_injective A).eq_iff]

variable {p k A} {B : Type w} [CommRing B] {f : B →+* A}

/-- **The torus over the fixed ring maps onto the Frobenius-fixed points of the torus.** If
`f : B →+* A` is injective with range the Frobenius-fixed subring of `A`, the image of the torus
of the points over `B` is the group of Frobenius-fixed points of the torus of the points over
`A`. For `p` prime, `k ≠ 0`, `A` an algebraic closure of `ZMod p` and `B` a field with `p ^ k`
elements, this is the finite torus `T(𝔽_q)`. -/
theorem map_range_torusPoints_eq_inf_fixedSubgroup_frobenius (hinj : Function.Injective f)
    (hf : f.range = frobeniusFixedSubring A p k) :
    (D.torusPoints B).range.map ((D.pointsPresentation B).map (D.pointsPresentation A) f) =
      (D.torusPoints A).range ⊓ fixedSubgroup (D.frobenius p k A) := by
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨⟨_, (D.map_torusPoints f s).symm⟩, D.map_mem_fixedSubgroup_frobenius hf.le _⟩
  · rintro ⟨⟨s, rfl⟩, hs⟩
    have hs' : s ^ p ^ k = s := (D.torusPoints_mem_fixedSubgroup_frobenius_iff p k A).mp hs
    -- A Frobenius-fixed unit and its inverse both lie in the range of `f`, so the unit comes
    -- from a unit of `B`.
    have hfix : ∀ u : Aˣ, u ^ p ^ k = u → (u : A) ∈ Set.range f := fun u hu =>
      hf.ge (mem_frobeniusFixedSubring.mpr (by rw [← Units.val_pow_eq_pow_val, hu]))
    have hlift : ∀ i, ∃ b : Bˣ, Units.map f.toMonoidHom b = s i := fun i =>
      have hi : s i ^ p ^ k = s i := congrFun hs' i
      exists_units_map_eq_of_mem_range hinj (hfix _ hi) (hfix _ (by rw [inv_pow, hi]))
    choose b hb using hlift
    exact ⟨_, ⟨b, rfl⟩, (D.map_torusPoints f b).trans (congrArg (D.torusPoints A) (funext hb))⟩

end TauCeti.DynkinType.ChevalleyDatum
