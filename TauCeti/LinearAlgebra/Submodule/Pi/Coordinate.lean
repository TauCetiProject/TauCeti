/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Basic

import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Coordinate idempotents and product submodules

A submodule of a finite product over a common semiring is a product precisely when it
contains each coordinate part of each of its elements. This allows one to recover the
individual factors of a decomposed kernel. For a submodule `P` of a product of modules over a
ring that is stable under the coordinate idempotent at `i`, the quotient of the axis `i` by its
intersection with `P` is a retract of the quotient by `P`, so it inherits finiteness and
projectivity.
-/

public section

variable {ι : Type*} {R : Type*} [Semiring R] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

namespace Submodule

/-- Restricting a product submodule to an axis indexed by a member of `I`
recovers the corresponding factor. -/
@[simp]
theorem comap_single_pi [DecidableEq ι] (P : ∀ i, Submodule R (M i))
    {I : Set ι} {i : ι} (hi : i ∈ I) :
    (pi I P).comap (LinearMap.single R M i) = P i := by
  refine le_antisymm (fun x hx ↦ ?_) (le_comap_single_pi P)
  simpa using (mem_pi.mp (mem_comap.mp hx) i hi)

/-- A submodule of a finite product splits into its intersections with the axes exactly
when it is stable under every coordinate idempotent. -/
theorem pi_comap_single_eq_iff [Finite ι] [DecidableEq ι] (P : Submodule R (∀ i, M i)) :
    pi Set.univ (fun i ↦ P.comap (LinearMap.single R M i)) = P ↔
      ∀ x ∈ P, ∀ i, Pi.single i (x i) ∈ P := by
  have hle : pi Set.univ (fun i ↦ P.comap (LinearMap.single R M i)) ≤ P := by
    rw [← iSup_map_single]
    exact iSup_le fun _ ↦ map_comap_le _ _
  rw [le_antisymm_iff, and_iff_right hle]
  simp [IsMemLE.le_iff_mem_imp_mem, mem_pi]

section Ring

variable {R : Type*} [Ring R] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [DecidableEq ι] {P : Submodule R (∀ i, M i)}

/-- The coordinate projection `proj i` maps the quotient by a submodule `P` stable under the
coordinate idempotent at `i` onto the quotient of the axis `i` by its intersection with `P`, and
the inclusion of that axis is a section of it. -/
theorem mapQ_proj_comp_mapQ_single (i : ι) (hs : ∀ x ∈ P, Pi.single i (x i) ∈ P) :
    P.mapQ (P.comap (LinearMap.single R M i)) (LinearMap.proj i)
        (fun x hx ↦ by simpa using hs x hx) ∘ₗ
      (P.comap (LinearMap.single R M i)).mapQ P (LinearMap.single R M i) le_rfl =
      LinearMap.id := by
  rw [← mapQ_comp]
  ext x
  simp

/-- For a submodule `P` of a product stable under the coordinate idempotent at `i` and with finite
quotient, the quotient of the axis `i` by its intersection with `P` is finite. -/
theorem finite_quotient_comap_single [Module.Finite R ((∀ i, M i) ⧸ P)] (i : ι)
    (hs : ∀ x ∈ P, Pi.single i (x i) ∈ P) :
    Module.Finite R (M i ⧸ P.comap (LinearMap.single R M i)) :=
  Module.Finite.of_surjective
    (P.mapQ _ (LinearMap.proj i) fun x hx ↦ by simpa using hs x hx)
    (mapQ_surjective _ _ _ _ (LinearMap.proj_surjective i))

/-- For a submodule `P` of a product stable under the coordinate idempotent at `i` and with
projective quotient, the quotient of the axis `i` by its intersection with `P` is projective: it
is a retract of the quotient by `P`. -/
theorem projective_quotient_comap_single [Module.Projective R ((∀ i, M i) ⧸ P)] (i : ι)
    (hs : ∀ x ∈ P, Pi.single i (x i) ∈ P) :
    Module.Projective R (M i ⧸ P.comap (LinearMap.single R M i)) :=
  .of_split _ _ (mapQ_proj_comp_mapQ_single i hs)

omit [DecidableEq ι] in
/-- If a product of submodules has a finite quotient, so has each factor. -/
theorem finite_quotient_of_finite_quotient_pi (P : ∀ i, Submodule R (M i)) {I : Set ι}
    [Module.Finite R ((∀ i, M i) ⧸ pi I P)] {i : ι} (hi : i ∈ I) :
    Module.Finite R (M i ⧸ P i) := by
  classical
  rw [← comap_single_pi P hi]
  exact finite_quotient_comap_single i fun x hx ↦ le_comap_single_pi P (hx i hi)

omit [DecidableEq ι] in
/-- If a product of submodules has a projective quotient, so has each factor. -/
theorem projective_quotient_of_projective_quotient_pi (P : ∀ i, Submodule R (M i)) {I : Set ι}
    [Module.Projective R ((∀ i, M i) ⧸ pi I P)] {i : ι} (hi : i ∈ I) :
    Module.Projective R (M i ⧸ P i) := by
  classical
  rw [← comap_single_pi P hi]
  exact projective_quotient_comap_single i fun x hx ↦ le_comap_single_pi P (hx i hi)

end Ring

end Submodule
