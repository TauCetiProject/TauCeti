/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.Order.CompactlyGenerated

import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Order.ModularLattice.CountablyGenerated

/-!
# Countably generated submodules

In the lattice of submodules, the countably generated elements in the sense of
`TauCeti.IsCountablyGeneratedElement` are exactly the submodules spanned by countable sets
(`Submodule.isCountablyGeneratedElement_iff`). Every submodule of a countable module is countably
generated (`Submodule.isCountablyGeneratedElement_of_countable`), and if every left ideal of a ring
is countably generated, then so is every submodule of a countably generated module
(`Submodule.isCountablyGeneratedElement_of_forall_ideal`).

## References

* C. U. Jensen, *On homological dimensions of rings with countably generated ideals*,
  Math. Scand. 18 (1966), 97–105, §2, Lemma 1, p. 98.
-/

public section

namespace Submodule

open TauCeti

/-- A submodule is a countably generated element of the lattice of submodules exactly when it is
spanned by a countable set. -/
theorem isCountablyGeneratedElement_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) :
    IsCountablyGeneratedElement N ↔ ∃ s : Set M, s.Countable ∧ span R s = N := by
  rw [TauCeti.isCountablyGeneratedElement_iff]
  constructor
  · rintro ⟨s, hs, hc, rfl⟩
    have := hs.to_subtype
    choose F hF using fun c : s ↦ (fg_iff_compact c.val).2 (hc c.val c.property)
    refine ⟨⋃ c, (F c : Set M), Set.countable_iUnion fun c ↦ (F c).countable_toSet, ?_⟩
    rw [span_iUnion, sSup_eq_iSup']
    exact iSup_congr hF
  · rintro ⟨s, hs, rfl⟩
    rw [span_eq_iSup_of_singleton_spans, ← TauCeti.isCountablyGeneratedElement_iff]
    exact isCountablyGeneratedElement_biSup hs fun x _ ↦
      (singleton_span_isCompactElement x).isCountablyGeneratedElement

/-- Every submodule of a countable module is countably generated. -/
theorem isCountablyGeneratedElement_of_countable {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Countable M] (N : Submodule R M) : IsCountablyGeneratedElement N :=
  N.isCountablyGeneratedElement_iff.2 ⟨N, Set.to_countable _, span_eq N⟩

/-- The image of a countably generated submodule under a semilinear map is countably generated. -/
theorem isCountablyGeneratedElement_map {R R₂ M M₂ : Type*} [Semiring R] [Semiring R₂]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R₂ M₂] {σ : R →+* R₂}
    [RingHomSurjective σ] (f : M →ₛₗ[σ] M₂) {N : Submodule R M}
    (hN : IsCountablyGeneratedElement N) : IsCountablyGeneratedElement (N.map f) := by
  obtain ⟨s, hs, rfl⟩ := N.isCountablyGeneratedElement_iff.1 hN
  exact (isCountablyGeneratedElement_iff _).2 ⟨f '' s, hs.image f, (map_span f s).symm⟩

/-- **Jensen's Lemma 1 for rings.** If every left ideal of `R` is countably generated, then so is
every submodule of a countably generated `R`-module. -/
theorem isCountablyGeneratedElement_of_forall_ideal {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (hR : ∀ I : Ideal R, IsCountablyGeneratedElement I)
    (hM : IsCountablyGeneratedElement (⊤ : Submodule R M)) (N : Submodule R M) :
    IsCountablyGeneratedElement N := by
  obtain ⟨s, hsc, hs⟩ := (isCountablyGeneratedElement_iff _).1 hM
  have := hsc.to_subtype
  rw [span_eq_iSup_of_singleton_spans, iSup_subtype'] at hs
  refine isCountablyGeneratedElement_of_le_iSup (fun x P hP ↦ ?_) (hs ▸ le_top)
  -- A submodule of the cyclic module `R ∙ x` is the image of a left ideal of `R`.
  rw [LinearMap.span_singleton_eq_range R M] at hP
  rw [← map_comap_eq_of_le hP]
  exact isCountablyGeneratedElement_map _ (hR _)

end Submodule
