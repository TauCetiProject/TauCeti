/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlexanderGrading
public import TauCeti.LowDimTopology.Heegaard.FingerMove.Left

/-!
# Alexander gradings after a finger move

An isotopy of the attaching curves of a doubly pointed Heegaard diagram, or of a multi-pointed
diagram of a link, away from the basepoints is a sequence of finger moves and their inverses. A
finger move creates two intersection points and keeps the old generators
(`TauCeti.HeegaardRegionSystem.fingerMoveGenerator`). This file shows that it changes neither the
periodic values of the relative Alexander multigrading nor the relative Alexander multigrading of
two old generators, for the finger move across a `β`-arc having the region of the finger to its
right (`TauCeti.HeegaardRegionSystem.fingerMove`) and for the one across a `β`-arc having it to its
left (`TauCeti.HeegaardRegionSystem.leftFingerMove`). For a knot these are the periodic Alexander
values and the relative Alexander grading `A(x) - A(y) = n_z(φ) - n_w(φ)`. The finger move
changes no basepoint, so the same `w`'s and `z`'s mark the components in both diagrams.

Both statements come from the transport lemmas of
`TauCeti.LowDimTopology.Heegaard.AlexanderGrading`. The basepoints stay in the old regions
(`TauCeti.HeegaardRegionSystem.fingerMove_basepoint`), whose labels now name the pieces of them
containing the basepoints, so a domain of the new diagram has the multiplicities at the basepoints
of its restriction to the old regions. Its boundary is a combination of whole curves exactly when
it is the transport of such a domain of the old diagram
(`TauCeti.HeegaardRegionSystem.arcBoundary_fingerMove_eq_zero_iff`), so the periodic values agree;
and it connects two old generators exactly when it is the transport of a domain connecting them in
the old diagram (`TauCeti.HeegaardRegionSystem.isDomainBetween_fingerMove_iff`), so the relative
gradings agree. These are the Alexander counterparts of
`TauCeti.HeegaardRegionSystem.relativeGrading_fingerMove` for the Maslov grading.

## Main results

* `TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_fingerMove` and
  `TauCeti.HeegaardRegionSystem.periodicAlexanderValues_fingerMove`: the periodic values are
  unchanged.
* `TauCeti.HeegaardRegionSystem.coe_relativeComponentAlexanderGrading_fingerMove` and
  `TauCeti.HeegaardRegionSystem.relativeComponentAlexanderGrading_fingerMove`: the relative
  Alexander multigrading of two old generators is unchanged, modulo the periodic values, or exactly
  when they vanish.
* `TauCeti.HeegaardRegionSystem.coe_relativeAlexanderGrading_fingerMove` and
  `TauCeti.HeegaardRegionSystem.relativeAlexanderGrading_fingerMove`: the same for the relative
  Alexander grading of a knot.
* The same statements for `TauCeti.HeegaardRegionSystem.leftFingerMove`.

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

/-! ### The finger move across a `β`-arc having the region of the finger to its right -/

section FingerMove

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.IsFingerPath P)

/-- Two old generators joined by a domain of the old diagram are joined by a domain of the new
one. -/
private theorem exists_isDomainBetween_fingerMove {x y : H.Generator}
    (hxy : ∃ D, H.IsDomainBetween x y D) :
    ∃ D', (H.fingerMove hP).IsDomainBetween (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) D' :=
  let ⟨_, hD⟩ := hxy
  ⟨_, H.isDomainBetween_fingerMove_fingerMoveDomain_iff.mpr hD⟩

/-- The restriction to the old regions of a domain of the new diagram between two old generators
is a domain between them in the old diagram. -/
private theorem isDomainBetween_comp_inl_of_fingerMove {x y : H.Generator} {D'}
    (hD' : (H.fingerMove hP).IsDomainBetween (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) D') :
    H.IsDomainBetween x y (D' ∘ Sum.inl) :=
  (H.isDomainBetween_fingerMove_iff.mp hD').2

/-- A finger move does not change the periodic values of the Alexander multigrading. -/
@[simp]
theorem periodicComponentAlexanderValues_fingerMove :
    (H.fingerMove hP).periodicComponentAlexanderValues ws zs =
      H.periodicComponentAlexanderValues ws zs :=
  periodicComponentAlexanderValues_eq_of_arcBoundary_eq_zero_iff (H.fingerMove_basepoint hP)
    (H.fingerMoveDomain_comp_inl P) fun _ => H.arcBoundary_fingerMove_eq_zero_iff

/-- A finger move does not change the periodic Alexander values of a knot. -/
@[simp]
theorem periodicAlexanderValues_fingerMove :
    (H.fingerMove hP).periodicAlexanderValues w z = H.periodicAlexanderValues w z := by
  rw [periodicAlexanderValues_eq_map, periodicAlexanderValues_eq_map,
    periodicComponentAlexanderValues_fingerMove]

/-- A finger move does not change the relative Alexander multigrading of two old generators,
modulo the periodic values. -/
theorem coe_relativeComponentAlexanderGrading_fingerMove (x y : H.Generator) :
    ((H.fingerMove hP).relativeComponentAlexanderGrading ws zs (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) : (K → ℤ) ⧸ H.periodicComponentAlexanderValues ws zs) =
      H.relativeComponentAlexanderGrading ws zs x y :=
  coe_relativeComponentAlexanderGrading_eq_of_forall_isDomainBetween (H.fingerMove_basepoint hP)
    (H.exists_isDomainBetween_fingerMove hP)
    fun _ => H.isDomainBetween_comp_inl_of_fingerMove hP

/-- When the periodic values vanish, a finger move does not change the relative Alexander
multigrading of two old generators. -/
theorem relativeComponentAlexanderGrading_fingerMove
    (hA : H.periodicComponentAlexanderValues ws zs = ⊥) (x y : H.Generator) :
    (H.fingerMove hP).relativeComponentAlexanderGrading ws zs (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) =
      H.relativeComponentAlexanderGrading ws zs x y :=
  relativeComponentAlexanderGrading_eq_of_forall_isDomainBetween hA (H.fingerMove_basepoint hP)
    (H.exists_isDomainBetween_fingerMove hP)
    fun _ => H.isDomainBetween_comp_inl_of_fingerMove hP

/-- A finger move does not change the relative Alexander grading of two old generators of a
knot diagram, modulo the periodic Alexander values. -/
theorem coe_relativeAlexanderGrading_fingerMove (x y : H.Generator) :
    ((H.fingerMove hP).relativeAlexanderGrading w z (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) : ℤ ⧸ H.periodicAlexanderValues w z) =
      H.relativeAlexanderGrading w z x y :=
  coe_relativeAlexanderGrading_eq_of_forall_isDomainBetween (H.fingerMove_basepoint hP)
    (H.exists_isDomainBetween_fingerMove hP)
    fun _ => H.isDomainBetween_comp_inl_of_fingerMove hP

/-- When the periodic Alexander values vanish, as for a knot in `S³`, a finger move does not
change the relative Alexander grading of two old generators. -/
theorem relativeAlexanderGrading_fingerMove (hA : H.periodicAlexanderValues w z = ⊥)
    (x y : H.Generator) :
    (H.fingerMove hP).relativeAlexanderGrading w z (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) =
      H.relativeAlexanderGrading w z x y :=
  relativeAlexanderGrading_eq_of_forall_isDomainBetween hA (H.fingerMove_basepoint hP)
    (H.exists_isDomainBetween_fingerMove hP)
    fun _ => H.isDomainBetween_comp_inl_of_fingerMove hP

end FingerMove

/-! ### The finger move across a `β`-arc having the region of the finger to its left -/

section LeftFingerMove

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.reverseBeta.IsFingerPath P)

/-- Two old generators joined by a domain of the old diagram are joined by a domain of the new
one. -/
private theorem exists_isDomainBetween_leftFingerMove {x y : H.Generator}
    (hxy : ∃ D, H.IsDomainBetween x y D) :
    ∃ D', (H.leftFingerMove hP).IsDomainBetween (H.leftFingerMoveGenerator hP x)
        (H.leftFingerMoveGenerator hP y) D' :=
  let ⟨_, hD⟩ := hxy
  ⟨_, H.isDomainBetween_leftFingerMove_fingerMoveDomain_iff.mpr hD⟩

/-- The restriction to the old regions of a domain of the new diagram between two old generators
is a domain between them in the old diagram. -/
private theorem isDomainBetween_comp_inl_of_leftFingerMove {x y : H.Generator} {D'}
    (hD' : (H.leftFingerMove hP).IsDomainBetween (H.leftFingerMoveGenerator hP x)
        (H.leftFingerMoveGenerator hP y) D') :
    H.IsDomainBetween x y (D' ∘ Sum.inl) :=
  (H.isDomainBetween_leftFingerMove_iff.mp hD').2

/-- A finger move does not change the periodic values of the Alexander multigrading. -/
@[simp]
theorem periodicComponentAlexanderValues_leftFingerMove :
    (H.leftFingerMove hP).periodicComponentAlexanderValues ws zs =
      H.periodicComponentAlexanderValues ws zs :=
  periodicComponentAlexanderValues_eq_of_arcBoundary_eq_zero_iff (H.leftFingerMove_basepoint hP)
    (H.reverseBeta.fingerMoveDomain_comp_inl P) fun _ => H.arcBoundary_leftFingerMove_eq_zero_iff

/-- A finger move does not change the periodic Alexander values of a knot. -/
@[simp]
theorem periodicAlexanderValues_leftFingerMove :
    (H.leftFingerMove hP).periodicAlexanderValues w z = H.periodicAlexanderValues w z := by
  rw [periodicAlexanderValues_eq_map, periodicAlexanderValues_eq_map,
    periodicComponentAlexanderValues_leftFingerMove]

/-- A finger move does not change the relative Alexander multigrading of two old generators,
modulo the periodic values. -/
theorem coe_relativeComponentAlexanderGrading_leftFingerMove (x y : H.Generator) :
    ((H.leftFingerMove hP).relativeComponentAlexanderGrading ws zs
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) :
        (K → ℤ) ⧸ H.periodicComponentAlexanderValues ws zs) =
      H.relativeComponentAlexanderGrading ws zs x y :=
  coe_relativeComponentAlexanderGrading_eq_of_forall_isDomainBetween
    (H.leftFingerMove_basepoint hP)
    (H.exists_isDomainBetween_leftFingerMove hP)
    fun _ => H.isDomainBetween_comp_inl_of_leftFingerMove hP

/-- When the periodic values vanish, a finger move does not change the relative Alexander
multigrading of two old generators. -/
theorem relativeComponentAlexanderGrading_leftFingerMove
    (hA : H.periodicComponentAlexanderValues ws zs = ⊥) (x y : H.Generator) :
    (H.leftFingerMove hP).relativeComponentAlexanderGrading ws zs
        (H.leftFingerMoveGenerator hP x) (H.leftFingerMoveGenerator hP y) =
      H.relativeComponentAlexanderGrading ws zs x y :=
  relativeComponentAlexanderGrading_eq_of_forall_isDomainBetween hA
    (H.leftFingerMove_basepoint hP)
    (H.exists_isDomainBetween_leftFingerMove hP)
    fun _ => H.isDomainBetween_comp_inl_of_leftFingerMove hP

/-- A finger move does not change the relative Alexander grading of two old generators of a
knot diagram, modulo the periodic Alexander values. -/
theorem coe_relativeAlexanderGrading_leftFingerMove (x y : H.Generator) :
    ((H.leftFingerMove hP).relativeAlexanderGrading w z (H.leftFingerMoveGenerator hP x)
        (H.leftFingerMoveGenerator hP y) : ℤ ⧸ H.periodicAlexanderValues w z) =
      H.relativeAlexanderGrading w z x y :=
  coe_relativeAlexanderGrading_eq_of_forall_isDomainBetween (H.leftFingerMove_basepoint hP)
    (H.exists_isDomainBetween_leftFingerMove hP)
    fun _ => H.isDomainBetween_comp_inl_of_leftFingerMove hP

/-- When the periodic Alexander values vanish, as for a knot in `S³`, a finger move does not
change the relative Alexander grading of two old generators. -/
theorem relativeAlexanderGrading_leftFingerMove (hA : H.periodicAlexanderValues w z = ⊥)
    (x y : H.Generator) :
    (H.leftFingerMove hP).relativeAlexanderGrading w z (H.leftFingerMoveGenerator hP x)
        (H.leftFingerMoveGenerator hP y) =
      H.relativeAlexanderGrading w z x y :=
  relativeAlexanderGrading_eq_of_forall_isDomainBetween hA (H.leftFingerMove_basepoint hP)
    (H.exists_isDomainBetween_leftFingerMove hP)
    fun _ => H.isDomainBetween_comp_inl_of_leftFingerMove hP

end LeftFingerMove

end HeegaardRegionSystem

end TauCeti
