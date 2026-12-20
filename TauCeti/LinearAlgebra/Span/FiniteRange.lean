/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Vectors with finitely generated span of images

For a family of linear maps `T : ι → M →ₗ[R] N` over a Noetherian ring, the vectors `x` whose
images `T i x` span a finitely generated submodule form `TauCeti.finiteSpanRangeSubmodule T`.
The `G`-finite vectors of a representation `ρ` (`Representation.gFiniteSubmodule`) are the case of
the family `ρ`. For the family of right translations of continuous functions on a topological
monoid, this submodule contains the representative functions
(`TauCeti.finiteDimensional_span_range_comp_mulRight`).

## Main definitions

* `TauCeti.finiteSpanRangeSubmodule T`: the submodule of vectors `x` whose images `T i x` span a
  finitely generated submodule.

## Main statements

* `TauCeti.mem_finiteSpanRangeSubmodule`: membership unfolds to finite generation of the span.
-/

public section

namespace TauCeti

variable {R ι M N : Type*} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- For a family of linear maps `T`, the vectors whose images span a finitely generated
submodule form a submodule. -/
def finiteSpanRangeSubmodule (T : ι → M →ₗ[R] N) : Submodule R M where
  carrier := {x | Module.Finite R (Submodule.span R (Set.range fun i ↦ T i x))}
  zero_mem' := Module.Finite.of_fg (Submodule.fg_bot.of_le
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ by simp)))
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    refine Module.Finite.of_fg <|
      ((Module.Finite.iff_fg.mp hx).sup (Module.Finite.iff_fg.mp hy)).of_le
        (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    refine Module.Finite.of_fg <| (Module.Finite.iff_fg.mp hx).of_le (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, map_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)

/-- Membership in `finiteSpanRangeSubmodule T` is finite generation of the span of the images. -/
@[simp]
theorem mem_finiteSpanRangeSubmodule {T : ι → M →ₗ[R] N} {x : M} :
    x ∈ finiteSpanRangeSubmodule T ↔
      Module.Finite R (Submodule.span R (Set.range fun i ↦ T i x)) :=
  (Iff.rfl)

end TauCeti
