/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Shift
public import TauCeti.CategoryTheory.Triangulated.TStructure.Nondegenerate

/-!
# Cohomological detection for nondegenerate t-structures

Let `t` be a nondegenerate t-structure (`TStructure.IsNondegenerate`) on a pretriangulated
category `C` satisfying the octahedral axiom. Then the heart-valued cohomology functors
`H^m = t.homologyZero.shift m` control every object of `C`, with no boundedness assumption on the
object ([BBD][bbd-1982], Proposition 1.3.7):

* `X ≤ n` if and only if `H^m X = 0` for all `m > n`, and dually `X ≥ n` if and only if
  `H^m X = 0` for all `m < n`;
* `X` is zero if and only if all its cohomology objects are zero;
* a morphism is an isomorphism if and only if it induces isomorphisms on all cohomology objects,
  that is, the family of functors `H^m` is conservative.

For `t`-bounded objects, the first two statements hold for any t-structure
(`TStructure.isLE_iff_isZero_homologyZero_shift_obj`,
`TStructure.isZero_iff_isZero_homologyZero_shift_obj`). For the canonical t-structure on the
derived category of an abelian category, which is nondegenerate
(`DerivedCategory.isNondegenerate_t`) but not bounded in general, they recover the fact that
cohomology detects the bounds of complexes.

## Main results

* `TStructure.isLE_iff_isZero_homologyZero_shift_obj_of_isNondegenerate`,
  `TStructure.isGE_iff_isZero_homologyZero_shift_obj_of_isNondegenerate`:
  cohomology detects the aisles and the coaisles.
* `TStructure.isZero_iff_isZero_homologyZero_shift_obj_of_isNondegenerate`:
  cohomology detects zero objects.
* `TStructure.isIso_iff_isIso_homologyZero_shift_map_of_isNondegenerate`:
  cohomology detects isomorphisms.

## Implementation notes

To show that `X ≤ n` when `H^m X = 0` for `m > n`, we apply the bounded case to the truncation
`τ_{≥n+1} X`, which is bounded below. Its cohomology agrees with that of `X` in degrees `> n` and
vanishes in the other degrees, so it lies in every coaisle `t.ge k`, hence is zero by
nondegeneracy. The coaisles are treated dually.

## References

* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], 1.3.7.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C) [t.IsNondegenerate]

/-- For a nondegenerate t-structure, an object is `≤ n` exactly when its cohomology vanishes in
all degrees `> n` ([BBD][bbd-1982], Proposition 1.3.7). -/
theorem isLE_iff_isZero_homologyZero_shift_obj_of_isNondegenerate (X : C) (n : ℤ) :
    t.IsLE X n ↔ ∀ m : ℤ, n < m → IsZero ((t.homologyZero.shift m).obj X) := by
  refine ⟨fun _ m hm ↦ t.isZero_homologyZero_shift_obj_of_isLE X n m hm, fun h ↦ ?_⟩
  -- The truncation `Y = τ_{≥n+1} X` has no cohomology, so it lies in every coaisle.
  let Y := (t.truncGE (n + 1)).obj X
  have hY (k : ℤ) : t.IsGE Y k := by
    refine (t.isGE_iff_isZero_homologyZero_shift_obj Y ⟨n + 1, inferInstance⟩ k).2 fun m _ ↦ ?_
    rcases le_or_gt m n with hm | hm
    · exact t.isZero_homologyZero_shift_obj_of_isGE Y (n + 1) m (by omega)
    · have := t.isIso_homologyZero_shift_map_truncGEπ_app X (n + 1) m (by omega)
      exact (h m hm).of_iso
        (asIso ((t.homologyZero.shift m).map ((t.truncGEπ (n + 1)).app X))).symm
  exact (t.isLE_iff_isZero_truncGE_obj n (n + 1) rfl X).2
    (IsNondegenerate.isZero_of_forall_isGE Y hY)

/-- For a nondegenerate t-structure, an object is `≥ n` exactly when its cohomology vanishes in
all degrees `< n` ([BBD][bbd-1982], Proposition 1.3.7). -/
theorem isGE_iff_isZero_homologyZero_shift_obj_of_isNondegenerate (X : C) (n : ℤ) :
    t.IsGE X n ↔ ∀ m : ℤ, m < n → IsZero ((t.homologyZero.shift m).obj X) := by
  refine ⟨fun _ m hm ↦ t.isZero_homologyZero_shift_obj_of_isGE X n m hm, fun h ↦ ?_⟩
  -- The truncation `Y = τ_{<n} X` has no cohomology, so it lies in every aisle.
  let Y := (t.truncLT n).obj X
  have hY (k : ℤ) : t.IsLE Y k := by
    refine (t.isLE_iff_isZero_homologyZero_shift_obj Y ⟨n - 1, inferInstance⟩ k).2 fun m _ ↦ ?_
    rcases lt_or_ge m n with hm | hm
    · have := t.isIso_homologyZero_shift_map_truncLTι_app X n m hm
      exact (h m hm).of_iso (asIso ((t.homologyZero.shift m).map ((t.truncLTι n).app X)))
    · exact t.isZero_homologyZero_shift_obj_of_isLE Y (n - 1) m (by omega)
  exact (t.isGE_iff_isZero_truncLT_obj n X).2 (IsNondegenerate.isZero_of_forall_isLE Y hY)

/-- For a nondegenerate t-structure, an object is zero exactly when all its cohomology objects
are zero ([BBD][bbd-1982], Proposition 1.3.7). -/
theorem isZero_iff_isZero_homologyZero_shift_obj_of_isNondegenerate (X : C) :
    IsZero X ↔ ∀ n : ℤ, IsZero ((t.homologyZero.shift n).obj X) :=
  ⟨fun hX n ↦ (t.homologyZero.shift n).map_isZero hX, fun h ↦
    IsNondegenerate.isZero_of_forall_isLE X fun n ↦
      (t.isLE_iff_isZero_homologyZero_shift_obj_of_isNondegenerate X n).2 fun m _ ↦ h m⟩

/-- For a nondegenerate t-structure, a morphism is an isomorphism exactly when it induces
isomorphisms on all cohomology objects: the cohomology functors form a conservative family
([BBD][bbd-1982], Proposition 1.3.7). -/
theorem isIso_iff_isIso_homologyZero_shift_map_of_isNondegenerate {X Y : C} (f : X ⟶ Y) :
    IsIso f ↔ ∀ n : ℤ, IsIso ((t.homologyZero.shift n).map f) := by
  refine ⟨fun _ n ↦ inferInstance, fun h ↦ ?_⟩
  -- The long exact sequence shows that the cone `Z` of `f` has no cohomology, so it is zero.
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  have hZ := (t.homologyZero.homologicalKernel.trW_iff_of_distinguished _ hT).1
    ((t.homologyZero.mem_homologicalKernel_trW_iff f).2 h)
  rw [Functor.mem_homologicalKernel_iff] at hZ
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1
    ((t.isZero_iff_isZero_homologyZero_shift_obj_of_isNondegenerate Z).2 hZ)

end CategoryTheory.Triangulated.TStructure
