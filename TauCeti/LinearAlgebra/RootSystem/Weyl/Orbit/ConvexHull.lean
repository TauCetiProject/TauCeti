/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.Analysis.Convex.Orbit
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length

/-!
# The convex hull of a Weyl orbit

Let `P` be a finite crystallographic reduced root pairing with a base `b`, and `W` its Weyl group.
For a weight `χ`, the convex hull of the orbit `W χ` is the polytope that bounds the weights of a
representation of highest weight `χ`. This file describes it by the cone dominance
`RootPairing.rootConeLE` of `b`, the order in which `ν ≤ χ` when `χ - ν` is a nonnegative
combination of the simple roots.

* A dominant weight `μ` with `μ ≤ χ` lies in the convex hull of `W χ`
  (`RootPairing.mem_convexHull_orbit_weylGroup_of_rootConeLE`). Consequently every weight `ν` with
  `w ν ≤ χ` for all `w ∈ W` lies in it
  (`RootPairing.mem_convexHull_orbit_weylGroup_of_forall_rootConeLE`); for a dominant `χ` these
  two conditions characterize the convex hull, and its dominant points are the dominant `μ ≤ χ`.
* The convex hull of `W χ` has exactly the points of `W χ` as extreme points. This holds for every
  finite orbit of a group acting linearly (`MulAction.extremePoints_convexHull_orbit`).

The coefficients are any linearly ordered field, for instance `ℚ`, where the statements compare
rational cocharacters. The roots need not span the weight space. For a root pairing of a reductive
group with a nontrivial centre, a weight has a central component, invisible to the coroots, that
every Weyl translate and every weight below it shares; the statements hold with that component
retained.
This is unlike `RootPairing.zero_mem_convexHull_orbit_weylGroup`, which needs the roots to span.

## Main results

* `RootPairing.rootConeLE_weylGroup_smul_of_mem_dominantChamber`: the Weyl orbit of a dominant
  weight lies below it in cone dominance.
* `RootPairing.convexHull_orbit_weylGroup_subset_setOf_rootConeLE`: so for a dominant `χ`, the
  convex hull of `W χ` lies below `χ`.
* `RootPairing.toLinearMap_le_of_mem_orbit_weylGroup`: a dominant coweight takes its largest value
  on the Weyl orbit of a dominant weight at that weight, and a larger coweight a larger value there.
* `RootPairing.sub_smul_root_mem_convexHull_orbit_weylGroup`: the segment from `x` to `sᵢ x` lies
  in the convex hull of `W x`.
* `RootPairing.mem_convexHull_orbit_weylGroup_of_rootConeLE`: **a dominant weight below `χ` lies
  in the convex hull of `W χ`.**
* `RootPairing.mem_convexHull_orbit_weylGroup_iff_forall_rootConeLE` and
  `RootPairing.mem_convexHull_orbit_weylGroup_iff_rootConeLE`: for a dominant `χ`, a weight lies in
  the convex hull of `W χ` exactly when all its Weyl translates lie below `χ`, and a dominant
  weight exactly when it lies below `χ`.

## The argument

The orbit of a dominant weight `μ` lies below it: along a reduced word, appending a simple
reflection `sᵢ` that lengthens `v` subtracts `⟨μ, αᵢ^∨⟩ · v αᵢ`, a nonnegative multiple of the
positive root `v αᵢ`. For the convex hull, a weight lies in the convex hull of a finite set exactly
when every linear form takes at it a value at most the greatest value on the set
(`Set.Finite.mem_convexHull_iff_forall_exists_apply_le`). A linear form is a coweight `c`, and
some Weyl translate `c'` of `c` is nonnegative on the simple roots: it lies in the dominant chamber
of the flipped root pairing. If `c'` corresponds to `w ∈ W`, then
`⟨μ, c⟩ = ⟨w μ, c'⟩ ≤ ⟨μ, c'⟩ ≤ ⟨χ, c'⟩ = ⟨w⁻¹ χ, c⟩`, by monotonicity of `c'` for cone dominance.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §10.3 and
  §13.2, for the dominant chamber and the dominant weights below a dominant weight.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 7–9*, Ch. VIII, §7, for the weights of the
  simple modules and the convex hull of the Weyl orbit of the highest weight.
-/

public section

open Set

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-! ### The Weyl orbit of a dominant weight lies below it -/

section OrderedRing

variable [IsDomain R] [PartialOrder R] [IsOrderedRing R] [Finite ι] (P : RootPairing ι R M N)
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- **The Weyl orbit of a dominant weight lies below it in cone dominance**: for `x` in the closed
dominant chamber and `w` in the Weyl group, `x - w • x` is a nonnegative combination of the simple
roots. The integral form, for a weight with natural values on the simple coroots, is
`TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral`. -/
theorem rootConeLE_weylGroup_smul_of_mem_dominantChamber {x : M}
    (hx : x ∈ dominantChamber P b) (w : P.weylGroup) : P.rootConeLE b (w • x) x := by
  induction w using P.weylGroup_induction_on_mul_ofIdx b with
  | one => simp
  | mul_ofIdx v i hi hvpos ih =>
    -- `x - v sᵢ x = (x - v x) + ⟨x, αᵢ^∨⟩ · v αᵢ`, and `v αᵢ` is a positive root
    rw [rootConeLE_iff_sub_mem_hull, sub_mul_ofIdx_smul]
    refine add_mem ((P.rootConeLE_iff_sub_mem_hull b).mp ih)
      (PointedCone.smul_mem _ ((mem_dominantChamber P b x).mp hx i hi) ?_)
    exact P.root_mem_hull_of_mem_posRoots b ((mem_posRoots P b _).mpr hvpos)

/-- **The convex hull of the Weyl orbit of a dominant weight lies below it** in cone dominance. -/
theorem convexHull_orbit_weylGroup_subset_setOf_rootConeLE {x : M}
    (hx : x ∈ dominantChamber P b) :
    convexHull R (MulAction.orbit P.weylGroup x) ⊆ {y | P.rootConeLE b y x} :=
  convexHull_min (fun _ ⟨w, hw⟩ ↦ hw ▸ P.rootConeLE_weylGroup_smul_of_mem_dominantChamber b hx w)
    (P.convex_setOf_rootConeLE b x)

omit [P.IsReduced] in
/-- **Pairings on the Weyl orbit of a dominant weight are bounded by those of the weight**: let `x`
be a dominant weight and `c` a dominant coweight, and let `c ≤ d` in cone dominance. Then
`⟨y, c⟩ ≤ ⟨x, d⟩` for every `y` in the Weyl orbit of `x`. -/
theorem toLinearMap_le_of_mem_orbit_weylGroup {x y : M} {c d : N} (hx : x ∈ dominantChamber P b)
    (hc : c ∈ dominantChamber P.flip b.flip) (hcd : P.flip.rootConeLE b.flip c d)
    (hy : y ∈ MulAction.orbit P.weylGroup x) : P.toLinearMap y c ≤ P.toLinearMap x d := by
  have := b.isReduced
  obtain ⟨w, rfl⟩ := hy
  have h := P.flip.toLinearMap_apply_le_of_rootConeLE b.flip hcd (c := x)
    (by simpa only [Base.flip_support, flip_root'] using (mem_dominantChamber P b x).mp hx)
  rw [flip_toLinearMap, LinearMap.flip_apply, LinearMap.flip_apply] at h
  exact (P.toLinearMap_apply_le_of_rootConeLE b
    (P.rootConeLE_weylGroup_smul_of_mem_dominantChamber b hx w)
    ((mem_dominantChamber_flip_iff P b c).mp hc)).trans h

end OrderedRing

section LinearOrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Module 𝕜 M] [Module 𝕜 N]
  (P : RootPairing ι 𝕜 M N)

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-! ### The segment from a weight to its reflection -/

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
/-- **The segment from `x` to its reflection `sᵢ x = x - ⟨x, αᵢ^∨⟩ αᵢ` lies in the convex hull of
the Weyl orbit of `x`**: it contains `x - c αᵢ` for every `c` between `0` and `⟨x, αᵢ^∨⟩`. -/
theorem sub_smul_root_mem_convexHull_orbit_weylGroup {x : M} {i : ι} {c : 𝕜}
    (hc : c ∈ uIcc 0 (P.coroot' i x)) :
    x - c • P.root i ∈ convexHull 𝕜 (MulAction.orbit P.weylGroup x) := by
  have hsx : x - P.coroot' i x • P.root i ∈ MulAction.orbit P.weylGroup x :=
    ⟨weylGroup.ofIdx P i, by simp [reflection_apply]⟩
  rw [← segment_eq_uIcc] at hc
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hc
  convert convex_convexHull 𝕜 _ (subset_convexHull 𝕜 _ (MulAction.mem_orbit_self x))
    (subset_convexHull 𝕜 _ hsx) hs ht hst using 1
  rw [smul_sub, ← add_sub_assoc, ← add_smul, hst, one_smul]
  simp [mul_smul]

/-! ### Dominant weights below `χ` lie in the convex hull of `W χ` -/

/-- **A dominant weight below `χ` lies in the convex hull of the Weyl orbit of `χ`.** Here `μ` is
dominant, and `χ - μ` is a nonnegative combination of the simple roots; `χ` itself need not
be dominant, and the roots need not span the weight space. -/
theorem mem_convexHull_orbit_weylGroup_of_rootConeLE {χ μ : M} (hμ : μ ∈ dominantChamber P b)
    (h : P.rootConeLE b μ χ) : μ ∈ convexHull 𝕜 (MulAction.orbit P.weylGroup χ) := by
  have := P.finite_weylGroup_of_base b
  have := P.flip.finite_weylGroup_of_base b.flip
  have hfin : (MulAction.orbit P.weylGroup χ).Finite :=
    Finite.finite_mulAction_orbit χ
  rw [hfin.mem_convexHull_iff_forall_exists_apply_le]
  intro f
  -- The linear form `f` is the pairing with a coweight `c`, as the root pairing is perfect.
  obtain ⟨c, rfl⟩ : ∃ c : N, P.toLinearMap.flip c = f :=
    ⟨_, P.toLinearMap.flip.apply_symm_toPerfPair_self f⟩
  -- A Weyl translate `c'` of `c` is dominant for the flipped root pairing.
  obtain ⟨u, hu⟩ := exists_mem_dominantChamber_of_finite_weylGroup P.flip b.flip c
  obtain ⟨w, rfl⟩ := (weylGroupFlipEquiv P).surjective u
  have hc : ∀ i ∈ b.support, 0 ≤ P.root' i (weylGroupFlipEquiv P w • c) :=
    (mem_dominantChamber_flip_iff P b _).mp hu
  have key (x : M) := P.toLinearMap_smul_weylGroupFlipEquiv_smul w x c
  refine ⟨w⁻¹ • χ, MulAction.mem_orbit _ _, ?_⟩
  rw [LinearMap.flip_apply, LinearMap.flip_apply]
  calc P.toLinearMap μ c = P.toLinearMap (w • μ) (weylGroupFlipEquiv P w • c) := (key μ).symm
    _ ≤ P.toLinearMap μ (weylGroupFlipEquiv P w • c) := P.toLinearMap_apply_le_of_rootConeLE b
        (P.rootConeLE_weylGroup_smul_of_mem_dominantChamber b hμ w) hc
    _ ≤ P.toLinearMap χ (weylGroupFlipEquiv P w • c) := P.toLinearMap_apply_le_of_rootConeLE b h hc
    _ = P.toLinearMap (w⁻¹ • χ) c := by rw [← key, smul_inv_smul]

/-- **A weight whose Weyl translates all lie below `χ` lies in the convex hull of `W χ`.** Here `χ`
need not be dominant. -/
theorem mem_convexHull_orbit_weylGroup_of_forall_rootConeLE {χ ν : M}
    (h : ∀ w : P.weylGroup, P.rootConeLE b (w • ν) χ) :
    ν ∈ convexHull 𝕜 (MulAction.orbit P.weylGroup χ) := by
  have := P.finite_weylGroup_of_base b
  obtain ⟨u, hu⟩ := exists_mem_dominantChamber_of_finite_weylGroup P b ν
  have hmem := Set.smul_mem_smul_set (a := u⁻¹)
    (P.mem_convexHull_orbit_weylGroup_of_rootConeLE b hu (h u))
  rwa [MulAction.smul_convexHull_orbit, inv_smul_smul] at hmem

/-- **The convex hull of the Weyl orbit of a dominant weight `χ`** consists of the weights all of
whose Weyl translates lie below `χ` in cone dominance. -/
theorem mem_convexHull_orbit_weylGroup_iff_forall_rootConeLE {χ ν : M}
    (hχ : χ ∈ dominantChamber P b) :
    ν ∈ convexHull 𝕜 (MulAction.orbit P.weylGroup χ) ↔
      ∀ w : P.weylGroup, P.rootConeLE b (w • ν) χ :=
  ⟨fun hν w ↦ P.convexHull_orbit_weylGroup_subset_setOf_rootConeLE b hχ
    (MulAction.smul_convexHull_orbit (𝕜 := 𝕜) w χ ▸ Set.smul_mem_smul_set hν),
    P.mem_convexHull_orbit_weylGroup_of_forall_rootConeLE b⟩

/-- **The dominant points of the convex hull of the Weyl orbit of a dominant weight `χ`** are the
dominant weights below `χ` in cone dominance. -/
theorem mem_convexHull_orbit_weylGroup_iff_rootConeLE {χ μ : M} (hχ : χ ∈ dominantChamber P b)
    (hμ : μ ∈ dominantChamber P b) :
    μ ∈ convexHull 𝕜 (MulAction.orbit P.weylGroup χ) ↔ P.rootConeLE b μ χ :=
  ⟨fun h ↦ P.convexHull_orbit_weylGroup_subset_setOf_rootConeLE b hχ h,
    P.mem_convexHull_orbit_weylGroup_of_rootConeLE b hμ⟩

end LinearOrderedField

end RootPairing
