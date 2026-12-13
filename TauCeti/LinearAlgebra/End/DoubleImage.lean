/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Taking images of commuting endomorphisms in either order

If `f` and `g` commute, `f` restricts to an endomorphism of the actual range of `g`.
The image of this restriction embeds onto `range (f * g)`. Interchanging `f` and `g`
therefore gives a canonical linear equivalence between the two nested image spaces.
This equivalence preserves the underlying ambient vector, and intertwines any third
endomorphism commuting with both operators.

These comparisons retain the actual subspaces, rather than only their dimensions. They
allow successive image restrictions of a commuting graded pair to be compared, including
their induced gradings and restricted operators.

## References

* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum Math. Pi 10 (2022), e24, proof of Proposition 3.5.
-/

public section

namespace Module.End

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Restrict an endomorphism to the range of a commuting endomorphism. -/
def onRange (f g : Module.End R V) (h : Commute f g) : Module.End R (LinearMap.range g) :=
  f.restrict (Function.Semiconj.mapsTo_range (LinearMap.congr_fun h.symm.eq))

@[simp]
theorem coe_onRange_apply (f g : Module.End R V) (h : Commute f g)
    (v : LinearMap.range g) : (f.onRange g h v : V) = f v :=
  (rfl)

/-- Restrictions of commuting endomorphisms to a common invariant range commute. -/
theorem onRange_commute {f g t : Module.End R V} (hfg : Commute f g)
    (hft : Commute f t) (hgt : Commute g t) :
    Commute (f.onRange t hft) (g.onRange t hgt) :=
  LinearMap.restrict_commute hfg _ _

/-- Including the image of the restriction of `f` to `range g` gives the actual range of `f * g`.
-/
theorem map_range_onRange (f g : Module.End R V) (h : Commute f g) :
    (LinearMap.range (f.onRange g h)).map (LinearMap.range g).subtype =
      LinearMap.range (f * g) := by
  have hcomp : (LinearMap.range g).subtype ∘ₗ f.onRange g h =
      f ∘ₗ (LinearMap.range g).subtype := by
    ext v
    simp
  rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp, Submodule.range_subtype,
    ← LinearMap.range_comp, Module.End.mul_eq_comp]

/-- Membership in the restricted image is membership of the ambient vector in the composite
range. -/
@[simp high]
theorem mem_range_onRange_iff (f g : Module.End R V) (h : Commute f g)
    (v : LinearMap.range g) :
    v ∈ LinearMap.range (f.onRange g h) ↔ (v : V) ∈ LinearMap.range (f * g) := by
  rw [← f.map_range_onRange g h]
  simp only [Submodule.mem_map, Submodule.subtype_apply, Subtype.coe_inj, exists_eq_right]

/-- The image of `f` restricted to `range g`, identified with the ambient range of `f * g`.
The identification sends a nested image vector to its underlying vector in the ambient module.
-/
def onRangeImageEquiv (f g : Module.End R V) (h : Commute f g) :
    LinearMap.range (f.onRange g h) ≃ₗ[R] LinearMap.range (f * g) :=
  ((LinearMap.range g).equivSubtypeMap _).trans
    (LinearEquiv.ofEq _ _ (f.map_range_onRange g h))

@[simp]
theorem coe_onRangeImageEquiv_apply (f g : Module.End R V) (h : Commute f g)
    (v : LinearMap.range (f.onRange g h)) : (f.onRangeImageEquiv g h v : V) = (v : V) :=
  (rfl)

@[simp]
theorem coe_onRangeImageEquiv_symm_apply (f g : Module.End R V) (h : Commute f g)
    (v : LinearMap.range (f * g)) :
    ((f.onRangeImageEquiv g h).symm v : V) = (v : V) :=
  (rfl)

/-- The canonical equivalence between the two orders of taking images of commuting
endomorphisms. Both sides embed onto the same ambient submodule `range (f * g)`.
-/
def doubleImageEquiv (f g : Module.End R V) (h : Commute f g) :
    LinearMap.range (f.onRange g h) ≃ₗ[R] LinearMap.range (g.onRange f h.symm) :=
  (f.onRangeImageEquiv g h).trans
    ((LinearEquiv.ofEq _ _ (congrArg LinearMap.range h.eq)).trans
      (g.onRangeImageEquiv f h.symm).symm)

@[simp]
theorem coe_doubleImageEquiv_apply (f g : Module.End R V) (h : Commute f g)
    (v : LinearMap.range (f.onRange g h)) : (f.doubleImageEquiv g h v : V) = (v : V) :=
  (rfl)

@[simp]
theorem doubleImageEquiv_symm (f g : Module.End R V) (h : Commute f g) :
    (f.doubleImageEquiv g h).symm = g.doubleImageEquiv f h.symm := by
  ext v
  rfl

/-- The common-image identification intertwines the restrictions of any endomorphism commuting
with both original operators. -/
theorem doubleImageEquiv_map_onRange (f g t : Module.End R V) (hfg : Commute f g)
    (htf : Commute t f) (htg : Commute t g)
    (v : LinearMap.range (f.onRange g hfg)) :
    f.doubleImageEquiv g hfg
        ((t.onRange g htg).onRange (f.onRange g hfg)
          (onRange_commute htf htg hfg) v) =
      (t.onRange f htf).onRange (g.onRange f hfg.symm)
        (onRange_commute htg htf hfg.symm) (f.doubleImageEquiv g hfg v) := by
  apply Subtype.ext
  apply Subtype.ext
  simp

end Module.End
