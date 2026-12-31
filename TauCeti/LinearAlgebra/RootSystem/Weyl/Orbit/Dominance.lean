/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Transport
import TauCeti.Analysis.Convex.Orbit
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.ConvexHull

/-!
# The dominance order on Weyl orbits

Let `P` be a root pairing over an ordered commutative ring with Weyl group `W`. This file compares
Weyl orbits of weights by inclusion of convex hulls (`RootPairing.weylOrbitLE`):

`W x ≤ W y` when the convex hull of `W x` is contained in the convex hull of `W y`.

This relation is reflexive and transitive, and its definition involves no base. Over a linearly
ordered field it is antisymmetric when `W` is finite (`RootPairing.weylOrbitLE_antisymm`). Now let
`P` be a finite, reduced and crystallographic root pairing over a linearly ordered field. For a base
`b`, every Weyl orbit contains exactly one dominant weight, and `W x ≤ W y` exactly when the
dominant representatives are comparable in cone dominance `RootPairing.rootConeLE`: their difference
is a nonnegative combination of the simple roots (`RootPairing.weylOrbitLE_iff_rootConeLE`). In
particular cone dominance of the dominant representatives does not depend on `b`.

The definition by convex hulls makes it evident that the relation is transported by every
equivalence of root pairings (`RootPairing.Equiv.weylOrbitLE_weylOrbitEquiv_iff`), in particular by
automorphisms which do not preserve a base.

Comparable orbits agree modulo the span of the roots (`RootPairing.mk_rootSpan_eq_of_weylOrbitLE`):
for a root pairing of a reductive group, they have the same central component. The orbit of a
central weight has nothing strictly below it, and when there are no roots, as for a torus, the
order is equality.

## Main definitions

* `RootPairing.weylOrbitLE`: the dominance order on Weyl orbits.

## Main results

* `RootPairing.weylOrbitLE_mk_iff`: `W x ≤ W y` exactly when `x` lies in the convex hull of `W y`.
* `RootPairing.weylOrbitLE_iff_rootConeLE`: for a finite, reduced and crystallographic root pairing
  over a linearly ordered field and every base, **the order is cone dominance of the dominant
  representatives.**
* `RootPairing.rootConeLE_dominantRepresentative_iff`: the same for the dominant representatives of
  two weights `x` and `y`: that of `x` lies below that of `y` exactly when `x` lies in the convex
  hull of `W y`.
* `RootPairing.weylOrbitLE_antisymm`: over a linearly ordered field, the relation is antisymmetric
  when the Weyl group is finite.
* `RootPairing.Equiv.weylOrbitLE_weylOrbitEquiv_iff`: equivalences of root pairings preserve the
  order.
* `RootPairing.mk_rootSpan_eq_of_weylOrbitLE`: comparable orbits agree modulo the span of the roots.
* `RootPairing.weylOrbitLE_iff_eq_of_isEmpty`: without roots, the order is equality.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans. Roy.
  Soc. London Ser. A 308 (1983), 523–615, §12, for the description by convex hulls.
* M. Rapoport and M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), 153–181, §2.
-/

public section

open MulAction

namespace RootPairing

/-! ### The order over an ordered ring -/

section OrderedRing

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R] [PartialOrder R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}

variable (P) in
/-- **The dominance order on Weyl orbits**: `ω ≤ ω'` when the convex hull of `ω` is contained in
the convex hull of `ω'`. No base is chosen. For a finite, reduced and crystallographic root pairing
over a linearly ordered field, it is, for every base, cone dominance of the dominant representatives
(`RootPairing.weylOrbitLE_iff_rootConeLE`). -/
def weylOrbitLE (ω ω' : orbitRel.Quotient P.weylGroup M) : Prop :=
  convexHull R ω.orbit ⊆ convexHull R ω'.orbit

/-- The definition of the dominance order on Weyl orbits, by inclusion of convex hulls. -/
theorem weylOrbitLE_iff_convexHull_subset {ω ω' : orbitRel.Quotient P.weylGroup M} :
    P.weylOrbitLE ω ω' ↔ convexHull R ω.orbit ⊆ convexHull R ω'.orbit :=
  Iff.rfl

/-- **The orbit of `x` lies below the orbit of `y` exactly when `x` lies in the convex hull of the
orbit of `y`.** -/
@[simp]
theorem weylOrbitLE_mk_iff {x y : M} :
    P.weylOrbitLE (Quotient.mk'' x) (Quotient.mk'' y) ↔
      x ∈ convexHull R (orbit P.weylGroup y) := by
  rw [weylOrbitLE_iff_convexHull_subset, orbitRel.Quotient.orbit_mk, orbitRel.Quotient.orbit_mk]
  refine ⟨fun h ↦ h (subset_convexHull R _ (mem_orbit_self x)),
    fun h ↦ convexHull_min ?_ (convex_convexHull R _)⟩
  rintro _ ⟨w, rfl⟩
  rw [← smul_convexHull_orbit (𝕜 := R) w y]
  exact Set.smul_mem_smul_set h

/-- The dominance order on Weyl orbits is reflexive. -/
@[refl, simp]
theorem weylOrbitLE_refl (ω : orbitRel.Quotient P.weylGroup M) : P.weylOrbitLE ω ω :=
  weylOrbitLE_iff_convexHull_subset.mpr subset_rfl

/-- The dominance order on Weyl orbits is transitive. -/
theorem weylOrbitLE_trans {ω₁ ω₂ ω₃ : orbitRel.Quotient P.weylGroup M}
    (h₁ : P.weylOrbitLE ω₁ ω₂) (h₂ : P.weylOrbitLE ω₂ ω₃) : P.weylOrbitLE ω₁ ω₃ :=
  weylOrbitLE_iff_convexHull_subset.mpr <|
    (weylOrbitLE_iff_convexHull_subset.mp h₁).trans (weylOrbitLE_iff_convexHull_subset.mp h₂)

/-- **Equivalences of root pairings preserve the dominance order on Weyl orbits.** For an
automorphism, no compatibility with a base is required. -/
@[simp]
theorem Equiv.weylOrbitLE_weylOrbitEquiv_iff (e : P.Equiv Q)
    {ω ω' : orbitRel.Quotient P.weylGroup M} :
    Q.weylOrbitLE (e.weylOrbitEquiv ω) (e.weylOrbitEquiv ω') ↔ P.weylOrbitLE ω ω' := by
  rw [weylOrbitLE_iff_convexHull_subset, e.orbit_weylOrbitEquiv, e.orbit_weylOrbitEquiv,
    ← LinearEquiv.coe_toLinearMap, ← LinearMap.image_convexHull, ← LinearMap.image_convexHull,
    LinearEquiv.coe_toLinearMap, Set.image_subset_image_iff e.weightEquiv.injective,
    weylOrbitLE_iff_convexHull_subset]

/-- **Comparable Weyl orbits agree modulo the span of the roots.** For a root pairing of a
reductive group, they have the same central component. -/
theorem mk_rootSpan_eq_of_weylOrbitLE {x y : M}
    (h : P.weylOrbitLE (Quotient.mk'' x) (Quotient.mk'' y)) :
    (Submodule.Quotient.mk x : M ⧸ P.rootSpan R) = Submodule.Quotient.mk y := by
  have hconv : Convex R ((P.rootSpan R).mkQ ⁻¹' {Submodule.Quotient.mk y}) :=
    (convex_singleton _).linear_preimage _
  refine convexHull_min ?_ hconv (weylOrbitLE_mk_iff.mp h)
  rintro _ ⟨w, rfl⟩
  exact weylGroup.mk_rootSpan_smul w y

/-- **Nothing lies strictly below the orbit of a central weight**, one on which every coroot
vanishes. -/
theorem weylOrbitLE_mk_iff_eq_of_mem_corootKer {y : M} (hy : y ∈ P.corootKer)
    {ω : orbitRel.Quotient P.weylGroup M} :
    P.weylOrbitLE ω (Quotient.mk'' y) ↔ ω = Quotient.mk'' y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weylOrbitLE_refl _⟩
  induction ω using Quotient.inductionOn with | h x
  have horbit : orbit P.weylGroup y = {y} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨mem_orbit_self y, fun _ ⟨w, hw⟩ ↦ hw ▸ weylGroup_smul_eq_self_of_mem_corootKer hy w⟩
  have hx := weylOrbitLE_mk_iff.mp h
  rw [horbit, convexHull_singleton, Set.mem_singleton_iff] at hx
  rw [hx]

/-- **Without roots, as for a torus, the dominance order is equality.** -/
theorem weylOrbitLE_iff_eq_of_isEmpty [IsEmpty ι] {ω ω' : orbitRel.Quotient P.weylGroup M} :
    P.weylOrbitLE ω ω' ↔ ω = ω' := by
  induction ω' using Quotient.inductionOn with | h y
  exact weylOrbitLE_mk_iff_eq_of_mem_corootKer (mem_corootKer.mpr isEmptyElim)

end OrderedRing

/-! ### Antisymmetry over a linearly ordered field -/

section Field

variable {ι 𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
  [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N] {P : RootPairing ι 𝕜 M N}

/-- **The dominance order on Weyl orbits is antisymmetric** over a linearly ordered field when the
Weyl group is finite: an orbit consists of the extreme points of its convex hull. -/
theorem weylOrbitLE_antisymm [Finite P.weylGroup] {ω ω' : orbitRel.Quotient P.weylGroup M}
    (h : P.weylOrbitLE ω ω') (h' : P.weylOrbitLE ω' ω) : ω = ω' := by
  induction ω using Quotient.inductionOn with | h x
  induction ω' using Quotient.inductionOn with | h y
  have hhull := (weylOrbitLE_iff_convexHull_subset.mp h).antisymm
    (weylOrbitLE_iff_convexHull_subset.mp h')
  refine orbitRel.Quotient.orbit_injective ?_
  rw [orbitRel.Quotient.orbit_mk, orbitRel.Quotient.orbit_mk] at hhull ⊢
  rw [← extremePoints_convexHull_orbit (𝕜 := 𝕜) (Finite.finite_mulAction_orbit _), hhull,
    extremePoints_convexHull_orbit (Finite.finite_mulAction_orbit _)]

/-! ### Comparison with cone dominance -/

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- **The dominance order on Weyl orbits is cone dominance of the dominant representatives**, for
every choice of a base of a finite, reduced and crystallographic root pairing over a linearly
ordered field. -/
theorem weylOrbitLE_iff_rootConeLE (b : P.Base) {ω ω' : orbitRel.Quotient P.weylGroup M} :
    P.weylOrbitLE ω ω' ↔
      P.rootConeLE b (P.weylOrbitEquivDominantChamber b ω)
        (P.weylOrbitEquivDominantChamber b ω') := by
  obtain ⟨x, rfl⟩ := (P.weylOrbitEquivDominantChamber b).symm.surjective ω
  obtain ⟨y, rfl⟩ := (P.weylOrbitEquivDominantChamber b).symm.surjective ω'
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, weylOrbitEquivDominantChamber_symm_apply,
    weylOrbitEquivDominantChamber_symm_apply]
  exact weylOrbitLE_mk_iff.trans
    (P.mem_convexHull_orbit_weylGroup_iff_rootConeLE b y.property x.property)

/-- **Cone dominance of dominant representatives**: the dominant representative of `x` lies below
that of `y` exactly when `x` lies in the convex hull of the Weyl orbit of `y`. -/
theorem rootConeLE_dominantRepresentative_iff (b : P.Base) {x y : M} :
    P.rootConeLE b (P.dominantRepresentative b x) (P.dominantRepresentative b y) ↔
      x ∈ convexHull 𝕜 (orbit P.weylGroup y) := by
  rw [← weylOrbitLE_mk_iff, weylOrbitLE_iff_rootConeLE b, Quotient.mk''_eq_mk,
    coe_weylOrbitEquivDominantChamber_mk, coe_weylOrbitEquivDominantChamber_mk]

end Field

end RootPairing
