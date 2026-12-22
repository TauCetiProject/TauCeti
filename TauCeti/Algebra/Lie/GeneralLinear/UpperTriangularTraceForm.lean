/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Borel
public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm

/-!
# Upper triangular representations with a nondegenerate trace form

Let `K` be a commutative ring and `R : G →* Matrix ι ι K` a representation of a monoid by upper
triangular matrices. The commutator `R(g) R(h) − R(h) R(g)` of two of its values is strictly upper
triangular, so its product with every upper triangular matrix has trace zero: it lies in the span
of the image of `R` and is orthogonal to that span for the trace form `(A, B) ↦ tr (A B)`. So if
the trace form is nondegenerate on the span of the image, the image of `R` is commutative.

## Main results

* `MonoidHom.commute_of_isUpperTriangular`: a representation by upper triangular matrices whose
  trace form is nondegenerate on the span of its image has commutative image.
-/

public section

namespace MonoidHom

open Matrix TauCeti

variable {G K ι : Type*} [Monoid G] [CommRing K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- **Upper triangular representations with a nondegenerate trace form have commutative image.**
If every `R(g)` is upper triangular and the trace form is nondegenerate on the span of the image
of `R`, then any two `R(g)`, `R(h)` commute. -/
theorem commute_of_isUpperTriangular (R : G →* Matrix ι ι K)
    (hnd : ((traceBilinForm K ι).restrict (Submodule.span K (Set.range R))).Nondegenerate)
    (hR : ∀ g, (R g).IsUpperTriangular) (g₁ g₂ : G) : Commute (R g₁) (R g₂) := by
  have hnd := (traceBilinForm_restrict_span_range_nondegenerate_iff R).mp hnd
  have hN : R (g₁ * g₂) - R (g₂ * g₁) ∈ Submodule.span K (Set.range R) :=
    sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  rw [map_mul, map_mul] at hN
  have hstrict : (R g₁ * R g₂ - R g₂ * R g₁).IsStrictlyUpperTriangular := fun i j hij ↦ by
    simpa [LieRing.of_associative_ring_bracket] using
      lie_apply_eq_zero_of_mem_upperTriangular (mem_upperTriangular_iff_blockTriangular.mpr (hR g₁))
        (mem_upperTriangular_iff_blockTriangular.mpr (hR g₂)) hij
  -- the commutator is orthogonal to every `R(x)` for the trace form
  refine sub_eq_zero.mp (hnd _ hN fun x ↦ ?_)
  exact (hstrict.mul_blockTriangular (hR x)).trace_eq_zero

end MonoidHom
