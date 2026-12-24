/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.PreStability
import Mathlib.CategoryTheory.Preadditive.Schur
import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SliceAbelian

/-!
# Stable objects of a pre-stability condition

Let `σ` be a pre-stability condition on a triangulated category `C`, with slicing `P`. An object
`E` of `C` is *stable* when it is a simple object of the slice `P(φ)` for some `φ` (Bridgeland,
the paragraph after Lemma 5.2). The slice is the full subcategory of `C` on the semistable objects
of phase `φ` and the zero objects, and it is abelian (Bridgeland, Lemma 5.2;
`TauCeti.PreStabilityCondition.instAbelianFullSubcategoryP`).

A stable object is nonzero, so it lies in one slice only, that of the phase
`φ = σ.slicing.phiPlus E = σ.slicing.phiMinus E`. Hence an object `X` of a given slice `P(φ)` is
stable exactly when it is simple in that slice
(`TauCeti.PreStabilityCondition.isStable_obj_iff_simple`). In particular the factors of a
composition series in `P(φ)` are stable objects of `C`.

**Schur's lemma** for simple objects of `P(φ)` gives statements about morphisms of `C`: a nonzero
morphism `E ⟶ E'` of stable objects is an isomorphism, provided that the phase of `E'` is at most
that of `E`. The condition on the phases is needed: for slope stability on a smooth projective
curve, the inclusion `𝒪 ⟶ 𝒪(x)` for a point `x` is a nonzero morphism of stable objects and not an
isomorphism. So two stable objects of the same phase are isomorphic or have no nonzero morphisms
between them, and the endomorphism ring of a stable object is a division ring.

## Main definitions

* `TauCeti.PreStabilityCondition.IsStable`: stable objects of a pre-stability condition.
* `TauCeti.PreStabilityCondition.IsStable.divisionRingEnd`: the division ring structure on the
  endomorphism ring `End E` of a stable object `E`. It extends the ring structure `End E` has in a
  preadditive category, so for `C` linear over `k` it makes `End E` a division algebra over `k`.

## Main results

* `TauCeti.PreStabilityCondition.isStable_obj_iff_simple`: an object of `P(φ)` is stable exactly
  when it is simple in `P(φ)`.
* `TauCeti.PreStabilityCondition.IsStable.existsUnique_mem`: a stable object lies in exactly one
  slice.
* `TauCeti.PreStabilityCondition.isStable_shift_iff`: `E⟦n⟧` is stable exactly when `E` is.
* `TauCeti.PreStabilityCondition.IsStable.isIso_iff_ne_zero`: **Schur's lemma** for stable objects.
* `TauCeti.PreStabilityCondition.IsStable.nonempty_iso_or_forall_eq_zero`: two stable objects of
  the same phase are isomorphic or have no nonzero morphisms between them.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 5.2 and the paragraph after it.
-/

public section

namespace TauCeti.PreStabilityCondition

open CategoryTheory Limits Pretriangulated ObjectProperty

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v)
  {E E' : C}

/-- An object `E` is stable for a pre-stability condition `σ` when it is a simple object of the
slice `P(φ)`, as a full subcategory of `C`, for some `φ` (Bridgeland, the paragraph after
Lemma 5.2). -/
def IsStable (E : C) : Prop :=
  ∃ (φ : ℝ) (hE : σ.slicing.P φ E), Simple (⟨E, hE⟩ : (σ.slicing.P φ).FullSubcategory)

variable {σ}

/-- An object is stable exactly when it lies in some slice `P(φ)` and is a simple object there. For
an object of a given slice, see `TauCeti.PreStabilityCondition.isStable_obj_iff_simple`. -/
theorem isStable_def : σ.IsStable E ↔
    ∃ (φ : ℝ) (hE : σ.slicing.P φ E), Simple (⟨E, hE⟩ : (σ.slicing.P φ).FullSubcategory) :=
  Iff.rfl

/-- A stable object is nonzero. -/
theorem IsStable.not_isZero (hE : σ.IsStable E) : ¬ IsZero E := by
  obtain ⟨φ, h, hs⟩ := hE
  exact fun h0 ↦ Simple.not_isZero _
    (IsZero.of_full_of_faithful_of_isZero (σ.slicing.P φ).ι ⟨E, h⟩ h0)

/-- A stable object is semistable: `E` lies in the slice of the phase `φ⁺(E)`. -/
theorem IsStable.mem_phiPlus (hE : σ.IsStable E) : σ.slicing.P (σ.slicing.phiPlus E) E := by
  obtain ⟨φ, h, -⟩ := id hE
  rwa [σ.slicing.phiPlus_eq_of_mem hE.not_isZero h]

/-- **The phase of a stable object is unique**: it lies in exactly one slice. -/
theorem IsStable.existsUnique_mem (hE : σ.IsStable E) : ∃! φ, σ.slicing.P φ E :=
  ⟨_, hE.mem_phiPlus, fun _ h ↦ (σ.slicing.phiPlus_eq_of_mem hE.not_isZero h).symm⟩

/-- **The stable objects of phase `φ` are the simple objects of `P(φ)`.** -/
@[simp]
theorem isStable_obj_iff_simple {φ : ℝ} {X : (σ.slicing.P φ).FullSubcategory} :
    σ.IsStable X.obj ↔ Simple X := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ ⟨φ, X.property, hX⟩⟩
  obtain ⟨ψ, h, hs⟩ := id hX
  obtain rfl := hX.existsUnique_mem.unique h X.property
  exact hs

/-- Stability is invariant under isomorphisms. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms σ.IsStable where
  of_iso {E _} e := by
    rintro ⟨φ, h, _⟩
    exact ⟨φ, (σ.slicing.P φ).prop_of_iso e h,
      Simple.of_iso (Y := ⟨E, h⟩) ((σ.slicing.P φ).isoMk e.symm)⟩

/-- Stability is invariant under shifts: the shift by `n` is an equivalence between the slices
`P(φ)` and `P(φ + n)`. -/
@[simp]
theorem isStable_shift_iff {n : ℤ} : σ.IsStable (E⟦n⟧) ↔ σ.IsStable E := by
  have key (φ : ℝ) (h : σ.slicing.P φ E) : σ.IsStable (E⟦n⟧) ↔ σ.IsStable E := by
    let e := (shiftEquiv C n).congrFullSubcategory (P := σ.slicing.P φ)
      (Q := σ.slicing.P (φ + n)) (by ext X; exact σ.slicing.shift_int_iff φ n X)
    simpa [← isStable_obj_iff_simple, e] using simple_obj_iff e.functor ⟨E, h⟩
  refine ⟨fun hE ↦ ?_, fun hE ↦ (key _ hE.mem_phiPlus).2 hE⟩
  refine (key (σ.slicing.phiPlus (E⟦n⟧) - n) ?_).1 hE
  rw [← σ.slicing.shift_int_iff _ n, sub_add_cancel]
  exact hE.mem_phiPlus

variable [IsTriangulated C]

/-- **Schur's lemma for stable objects.** A morphism `E ⟶ E'` of stable objects, with the phase of
`E'` at most that of `E`, is an isomorphism exactly when it is nonzero. -/
theorem IsStable.isIso_iff_ne_zero (hE : σ.IsStable E) (hE' : σ.IsStable E')
    (h : σ.slicing.phiPlus E' ≤ σ.slicing.phiPlus E) (f : E ⟶ E') : IsIso f ↔ f ≠ 0 := by
  refine ⟨fun _ hf ↦ hE.not_isZero (IsZero.of_mono_eq_zero f hf), fun hf ↦ ?_⟩
  -- A nonzero morphism does not lower the phase, so `E` and `E'` lie in the same slice.
  have hmem := hE'.mem_phiPlus
  rw [h.antisymm (not_lt.1 fun hlt ↦
    hf (σ.slicing.hom_eq_zero hlt hE.mem_phiPlus hE'.mem_phiPlus f))] at hmem
  let X : (σ.slicing.P (σ.slicing.phiPlus E)).FullSubcategory := ⟨E, hE.mem_phiPlus⟩
  let Y : (σ.slicing.P (σ.slicing.phiPlus E)).FullSubcategory := ⟨E', hmem⟩
  have : Simple X := isStable_obj_iff_simple.1 hE
  have : Simple Y := isStable_obj_iff_simple.1 hE'
  have : IsIso (homMk f : X ⟶ Y) := isIso_of_hom_simple fun h0 ↦ hf congr(($h0).hom)
  exact inferInstanceAs (IsIso (homMk f : X ⟶ Y).hom)

/-- Two stable objects of the same phase are isomorphic or have no nonzero morphisms between
them, in either direction. -/
theorem IsStable.nonempty_iso_or_forall_eq_zero (hE : σ.IsStable E) (hE' : σ.IsStable E')
    (h : σ.slicing.phiPlus E = σ.slicing.phiPlus E') :
    Nonempty (E ≅ E') ∨ (∀ f : E ⟶ E', f = 0) ∧ ∀ f : E' ⟶ E, f = 0 := by
  refine or_iff_not_imp_left.2 fun hiso ↦ ⟨fun f ↦ ?_, fun f ↦ ?_⟩ <;> by_contra hf
  · have := (hE.isIso_iff_ne_zero hE' h.ge f).2 hf
    exact hiso ⟨asIso f⟩
  · have := (hE'.isIso_iff_ne_zero hE h.le f).2 hf
    exact hiso ⟨(asIso f).symm⟩

/-- **The endomorphism ring of a stable object is a division ring.** The ring structure is that of
`End E` in the preadditive category `C`. This is not an instance, since `σ` cannot be found from
`End E`. -/
noncomputable abbrev IsStable.divisionRingEnd (hE : σ.IsStable E) : DivisionRing (End E) :=
  have := nontrivial_end_of_not_isZero hE.not_isZero
  .ofIsUnitOrEqZero fun f ↦ or_iff_not_imp_right.2 fun hf ↦
    (isUnit_iff_isIso f).2 ((hE.isIso_iff_ne_zero hE le_rfl f.asHom).2 fun h ↦ hf (End.ext h))

-- The division ring structure extends the ring structure of `End E`.
example (hE : σ.IsStable E) :
    hE.divisionRingEnd.toRing = (inferInstance : Ring (End E)) := by
  with_reducible_and_instances rfl

-- When `C` is `k`-linear, the `k`-algebra structure of `End E` is one over this division ring, so
-- `End E` is a division algebra over `k`.
example {k : Type*} [CommSemiring k] [Linear k C] (hE : σ.IsStable E) :
    @Algebra k (End E) _ hE.divisionRingEnd.toDivisionSemiring.toSemiring :=
  inferInstance

end TauCeti.PreStabilityCondition
