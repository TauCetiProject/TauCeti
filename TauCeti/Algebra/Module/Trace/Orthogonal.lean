/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Trace.Quotient
public import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Trace kernels and right orthogonality

A morphism kills the trace of a projective family precisely when its range receives
only zero maps from members of the family. For an epimorphism this tests the target,
so in particular the trace quotient itself lies in the family's right orthogonal.
-/

public section

namespace TauCeti.Module

open CategoryTheory CategoryTheory.ObjectProperty

universe u v w

variable {R : Type u} [Ring R] {ι : Type w} (P : ι → ModuleCat.{v} R)
  [∀ j, Projective (P j)]

section Kernel

variable {M N : ModuleCat.{v} R}

/-- An epimorphism kills the trace of a projective family exactly when its target belongs to the
family's right orthogonal. -/
theorem traceFamily_le_ker_iff_rightOrthogonal (g : M ⟶ N) [Epi g] :
    traceFamily R (fun j ↦ ↥(P j)) M ≤ LinearMap.ker g.hom ↔ (ofObj P).rightOrthogonal N := by
  rw [rightOrthogonal_ofObj_iff]
  exact ⟨fun h j ↦ hom_eq_zero_of_traceFamily_le_ker P g h j,
    fun h ↦ traceFamily_le_ker_of_hom_eq_zero P M N h g⟩

/-- A morphism kills the trace of a projective family exactly when its range belongs to the
family's right orthogonal. -/
theorem traceFamily_le_ker_iff_rightOrthogonal_range (g : M ⟶ N) :
    traceFamily R (fun j ↦ ↥(P j)) M ≤ LinearMap.ker g.hom ↔
      (ofObj P).rightOrthogonal (ModuleCat.of R (LinearMap.range g.hom)) := by
  let q : M ⟶ ModuleCat.of R (LinearMap.range g.hom) := ModuleCat.ofHom g.hom.rangeRestrict
  have : Epi q := (ModuleCat.epi_iff_surjective q).2 g.hom.surjective_rangeRestrict
  simpa only [q, ModuleCat.hom_ofHom, LinearMap.ker_rangeRestrict] using
    traceFamily_le_ker_iff_rightOrthogonal P q

end Kernel

/-- The trace quotient by a projective family belongs to its right orthogonal. -/
@[simp]
theorem rightOrthogonal_traceQuotient (M : ModuleCat.{v} R) :
    (ofObj P).rightOrthogonal (traceQuotient P M) :=
  (traceFamily_le_ker_iff_rightOrthogonal P (traceQuotientπ P M)).1 (by rw [ker_traceQuotientπ])

end TauCeti.Module
