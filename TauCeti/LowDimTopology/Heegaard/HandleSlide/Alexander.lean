/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlexanderGrading
public import TauCeti.LowDimTopology.Heegaard.HandleSlide.Opposite

/-!
# Alexander gradings after a handle slide

Two doubly pointed Heegaard diagrams of a knot, or two multi-pointed diagrams of a link, are
related by isotopies and handle slides away from the basepoints, and by stabilizations. A handle
slide of an `α`-curve over another along an arc avoiding the basepoints keeps the old generators
(`TauCeti.HeegaardRegionSystem.handleSlideGenerator`). This file shows that it changes neither the
periodic values of the relative Alexander multigrading nor the relative Alexander multigrading of
two old generators, both for the slide over a curve running along the region of the slide the same
way as the slid curve (`TauCeti.HeegaardRegionSystem.handleSlide`) and for the slide over a curve
running along it the other way (`TauCeti.HeegaardRegionSystem.oppositeHandleSlide`). For a knot
these are the periodic Alexander values and the relative Alexander grading
`A(x) - A(y) = n_z(φ) - n_w(φ)`. The slide changes no basepoint, so the same `w`'s and `z`'s mark
the components in both diagrams.

Both statements come from the transport lemmas of
`TauCeti.LowDimTopology.Heegaard.AlexanderGrading`. The basepoints stay in the old regions
(`TauCeti.HeegaardRegionSystem.handleSlide_basepoint`), so a domain of the new diagram has the
multiplicities at the basepoints of its restriction to the old regions. Its boundary is a
combination of whole curves exactly when it is the transport of such a domain of the old diagram
(`TauCeti.HeegaardRegionSystem.arcBoundary_handleSlide_eq_zero_iff`), so the periodic values agree;
and it connects two old generators exactly when it is the transport of a domain connecting them in
the old diagram (`TauCeti.HeegaardRegionSystem.isDomainBetween_handleSlide_iff`), so the relative
gradings agree. These are the Alexander counterparts of
`TauCeti.HeegaardRegionSystem.relativeGrading_handleSlide` for the Maslov grading.

## Main results

* `TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_handleSlide` and
  `TauCeti.HeegaardRegionSystem.periodicAlexanderValues_handleSlide`: the periodic values are
  unchanged.
* `TauCeti.HeegaardRegionSystem.coe_relativeComponentAlexanderGrading_handleSlide` and
  `TauCeti.HeegaardRegionSystem.relativeComponentAlexanderGrading_handleSlide`: the relative
  Alexander multigrading of two old generators is unchanged, modulo the periodic values, or exactly
  when they vanish.
* `TauCeti.HeegaardRegionSystem.coe_relativeAlexanderGrading_handleSlide` and
  `TauCeti.HeegaardRegionSystem.relativeAlexanderGrading_handleSlide`: the same for the relative
  Alexander grading of a knot.
* The same statements for `TauCeti.HeegaardRegionSystem.oppositeHandleSlide`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §2: doubly pointed diagrams, the
  relative Alexander grading (Lemma 2.5) and the moves relating two diagrams of a knot
  (Proposition 2.2).
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3: multi-pointed diagrams of links,
  their Alexander multigrading and their moves.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint) {K : Type*} {ws zs : K → Finset Basepoint}
  {w z : Basepoint}

/-! ### The slide over a curve running along the region of the slide the same way -/

section HandleSlide

variable [DecidableEq Point] {a c : Point} (h : H.IsHandleSlideArc a c)

/-- Two old generators joined by a domain of the old diagram are joined by a domain of the new
one. -/
private theorem exists_isDomainBetween_handleSlide {x y : H.Generator}
    (hxy : ∃ D, H.IsDomainBetween x y D) :
    ∃ D', (H.handleSlide h).IsDomainBetween (handleSlideGenerator h x)
        (handleSlideGenerator h y) D' :=
  let ⟨_, hD⟩ := hxy
  ⟨_, (isDomainBetween_handleSlide_handleSlideDomain_iff h).mpr hD⟩

/-- The restriction to the old regions of a domain of the new diagram between two old generators
is a domain between them in the old diagram. -/
private theorem isDomainBetween_comp_inl_of_handleSlide {x y : H.Generator} {D'}
    (hD' : (H.handleSlide h).IsDomainBetween (handleSlideGenerator h x)
        (handleSlideGenerator h y) D') :
    H.IsDomainBetween x y (D' ∘ Sum.inl) :=
  ((isDomainBetween_handleSlide_iff h).mp hD').2

/-- A handle slide does not change the periodic values of the Alexander multigrading. -/
@[simp]
theorem periodicComponentAlexanderValues_handleSlide :
    (H.handleSlide h).periodicComponentAlexanderValues ws zs =
      H.periodicComponentAlexanderValues ws zs :=
  periodicComponentAlexanderValues_eq_of_arcBoundary_eq_zero_iff (handleSlide_basepoint h)
    (H.handleSlideDomain_comp_inl a c) fun _ => arcBoundary_handleSlide_eq_zero_iff h

/-- A handle slide does not change the periodic Alexander values of a knot. -/
@[simp]
theorem periodicAlexanderValues_handleSlide :
    (H.handleSlide h).periodicAlexanderValues w z = H.periodicAlexanderValues w z := by
  rw [periodicAlexanderValues_eq_map, periodicAlexanderValues_eq_map,
    periodicComponentAlexanderValues_handleSlide]

/-- A handle slide does not change the relative Alexander multigrading of two old generators,
modulo the periodic values. -/
theorem coe_relativeComponentAlexanderGrading_handleSlide (x y : H.Generator) :
    ((H.handleSlide h).relativeComponentAlexanderGrading ws zs (handleSlideGenerator h x)
        (handleSlideGenerator h y) : (K → ℤ) ⧸ H.periodicComponentAlexanderValues ws zs) =
      H.relativeComponentAlexanderGrading ws zs x y :=
  coe_relativeComponentAlexanderGrading_eq_of_forall_isDomainBetween (handleSlide_basepoint h)
    (H.exists_isDomainBetween_handleSlide h)
    fun _ => H.isDomainBetween_comp_inl_of_handleSlide h

/-- When the periodic values vanish, a handle slide does not change the relative Alexander
multigrading of two old generators. -/
theorem relativeComponentAlexanderGrading_handleSlide
    (hA : H.periodicComponentAlexanderValues ws zs = ⊥) (x y : H.Generator) :
    (H.handleSlide h).relativeComponentAlexanderGrading ws zs (handleSlideGenerator h x)
        (handleSlideGenerator h y) =
      H.relativeComponentAlexanderGrading ws zs x y :=
  relativeComponentAlexanderGrading_eq_of_forall_isDomainBetween hA (handleSlide_basepoint h)
    (H.exists_isDomainBetween_handleSlide h)
    fun _ => H.isDomainBetween_comp_inl_of_handleSlide h

/-- A handle slide does not change the relative Alexander grading of two old generators of a
knot diagram, modulo the periodic Alexander values. -/
theorem coe_relativeAlexanderGrading_handleSlide (x y : H.Generator) :
    ((H.handleSlide h).relativeAlexanderGrading w z (handleSlideGenerator h x)
        (handleSlideGenerator h y) : ℤ ⧸ H.periodicAlexanderValues w z) =
      H.relativeAlexanderGrading w z x y :=
  coe_relativeAlexanderGrading_eq_of_forall_isDomainBetween (handleSlide_basepoint h)
    (H.exists_isDomainBetween_handleSlide h)
    fun _ => H.isDomainBetween_comp_inl_of_handleSlide h

/-- When the periodic Alexander values vanish, as for a knot in `S³`, a handle slide does not
change the relative Alexander grading of two old generators. -/
theorem relativeAlexanderGrading_handleSlide (hA : H.periodicAlexanderValues w z = ⊥)
    (x y : H.Generator) :
    (H.handleSlide h).relativeAlexanderGrading w z (handleSlideGenerator h x)
        (handleSlideGenerator h y) =
      H.relativeAlexanderGrading w z x y :=
  relativeAlexanderGrading_eq_of_forall_isDomainBetween hA (handleSlide_basepoint h)
    (H.exists_isDomainBetween_handleSlide h)
    fun _ => H.isDomainBetween_comp_inl_of_handleSlide h

end HandleSlide

/-! ### The slide over a curve running along the region of the slide the other way -/

section OppositeHandleSlide

variable [DecidableEq Point] {a c : Point} (h : (H.reverseAlpha {H.alpha c}).IsHandleSlideArc a c)

/-- Two old generators joined by a domain of the old diagram are joined by a domain of the new
one. -/
private theorem exists_isDomainBetween_oppositeHandleSlide {x y : H.Generator}
    (hxy : ∃ D, H.IsDomainBetween x y D) :
    ∃ D', (H.oppositeHandleSlide h).IsDomainBetween (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) D' :=
  let ⟨_, hD⟩ := hxy
  ⟨_, H.isDomainBetween_oppositeHandleSlide_handleSlideDomain_iff.mpr hD⟩

/-- The restriction to the old regions of a domain of the new diagram between two old generators
is a domain between them in the old diagram. -/
private theorem isDomainBetween_comp_inl_of_oppositeHandleSlide {x y : H.Generator} {D'}
    (hD' : (H.oppositeHandleSlide h).IsDomainBetween (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) D') :
    H.IsDomainBetween x y (D' ∘ Sum.inl) :=
  (H.isDomainBetween_oppositeHandleSlide_iff.mp hD').2

/-- A handle slide does not change the periodic values of the Alexander multigrading. -/
@[simp]
theorem periodicComponentAlexanderValues_oppositeHandleSlide :
    (H.oppositeHandleSlide h).periodicComponentAlexanderValues ws zs =
      H.periodicComponentAlexanderValues ws zs :=
  periodicComponentAlexanderValues_eq_of_arcBoundary_eq_zero_iff
    (H.oppositeHandleSlide_basepoint h)
    ((H.reverseAlpha {H.alpha c}).handleSlideDomain_comp_inl a c)
    fun _ => H.arcBoundary_oppositeHandleSlide_eq_zero_iff

/-- A handle slide does not change the periodic Alexander values of a knot. -/
@[simp]
theorem periodicAlexanderValues_oppositeHandleSlide :
    (H.oppositeHandleSlide h).periodicAlexanderValues w z = H.periodicAlexanderValues w z := by
  rw [periodicAlexanderValues_eq_map, periodicAlexanderValues_eq_map,
    periodicComponentAlexanderValues_oppositeHandleSlide]

/-- A handle slide does not change the relative Alexander multigrading of two old generators,
modulo the periodic values. -/
theorem coe_relativeComponentAlexanderGrading_oppositeHandleSlide (x y : H.Generator) :
    ((H.oppositeHandleSlide h).relativeComponentAlexanderGrading ws zs
        (H.oppositeHandleSlideGenerator h x) (H.oppositeHandleSlideGenerator h y) :
        (K → ℤ) ⧸ H.periodicComponentAlexanderValues ws zs) =
      H.relativeComponentAlexanderGrading ws zs x y :=
  coe_relativeComponentAlexanderGrading_eq_of_forall_isDomainBetween
    (H.oppositeHandleSlide_basepoint h)
    (H.exists_isDomainBetween_oppositeHandleSlide h)
    fun _ => H.isDomainBetween_comp_inl_of_oppositeHandleSlide h

/-- When the periodic values vanish, a handle slide does not change the relative Alexander
multigrading of two old generators. -/
theorem relativeComponentAlexanderGrading_oppositeHandleSlide
    (hA : H.periodicComponentAlexanderValues ws zs = ⊥) (x y : H.Generator) :
    (H.oppositeHandleSlide h).relativeComponentAlexanderGrading ws zs
        (H.oppositeHandleSlideGenerator h x) (H.oppositeHandleSlideGenerator h y) =
      H.relativeComponentAlexanderGrading ws zs x y :=
  relativeComponentAlexanderGrading_eq_of_forall_isDomainBetween hA
    (H.oppositeHandleSlide_basepoint h)
    (H.exists_isDomainBetween_oppositeHandleSlide h)
    fun _ => H.isDomainBetween_comp_inl_of_oppositeHandleSlide h

/-- A handle slide does not change the relative Alexander grading of two old generators of a
knot diagram, modulo the periodic Alexander values. -/
theorem coe_relativeAlexanderGrading_oppositeHandleSlide (x y : H.Generator) :
    ((H.oppositeHandleSlide h).relativeAlexanderGrading w z (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) : ℤ ⧸ H.periodicAlexanderValues w z) =
      H.relativeAlexanderGrading w z x y :=
  coe_relativeAlexanderGrading_eq_of_forall_isDomainBetween (H.oppositeHandleSlide_basepoint h)
    (H.exists_isDomainBetween_oppositeHandleSlide h)
    fun _ => H.isDomainBetween_comp_inl_of_oppositeHandleSlide h

/-- When the periodic Alexander values vanish, as for a knot in `S³`, a handle slide does not
change the relative Alexander grading of two old generators. -/
theorem relativeAlexanderGrading_oppositeHandleSlide (hA : H.periodicAlexanderValues w z = ⊥)
    (x y : H.Generator) :
    (H.oppositeHandleSlide h).relativeAlexanderGrading w z (H.oppositeHandleSlideGenerator h x)
        (H.oppositeHandleSlideGenerator h y) =
      H.relativeAlexanderGrading w z x y :=
  relativeAlexanderGrading_eq_of_forall_isDomainBetween hA (H.oppositeHandleSlide_basepoint h)
    (H.exists_isDomainBetween_oppositeHandleSlide h)
    fun _ => H.isDomainBetween_comp_inl_of_oppositeHandleSlide h

end OppositeHandleSlide

end HeegaardRegionSystem

end TauCeti
