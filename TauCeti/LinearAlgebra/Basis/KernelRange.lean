/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Diagonal

/-!
# The kernel, range and cokernel of a map that is diagonal in a pair of bases

Let `b` and `b'` be bases of `M` and `N` indexed by the same type, and let `g : M →ₗ[R] N` send
each basis vector `b i` to `w i • b' i`. The file `TauCeti.LinearAlgebra.Basis.Diagonal` describes
the coordinates of `g x` and the range of `g` by divisibility. This file describes the kernel and
the range by spanning vectors, and the cokernel as a product of cyclic modules. For the range, `b'`
can be any family of vectors `c`.

## Main definitions

* `Module.Basis.quotientRangeEquivPiSpan`: over a commutative ring and for a finite index type, the
  cokernel of `g` is `∏ᵢ R ⧸ (w i)`.

## Main results

* `Module.Basis.range_eq_span_range_smul_of_apply_eq_smul`: the range of `g` is spanned by the
  vectors `w i • c i`, if `g (b i) = w i • c i` for a family `c` in `N`.
* `Module.Basis.ker_eq_span_image_of_apply_eq_smul`: the kernel of `g` is spanned by the `b i` with
  `w i = 0`, when the nonzero weights are not zero divisors.
* `Module.Basis.range_eq_span_image_of_apply_eq_smul`: for such a family, the range of `g` is
  spanned by the `c i` with `w i ≠ 0`, when the nonzero weights are units.
-/

public section

namespace Module.Basis

variable {ι R M N : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  (b : Basis ι R M) {c : ι → N} {g : M →ₗ[R] N} {w : ι → R}

/-- The range of a linear map sending each basis vector `b i` to `w i • c i` is spanned by the
vectors `w i • c i`. -/
theorem range_eq_span_range_smul_of_apply_eq_smul (hg : ∀ i, g (b i) = w i • c i) :
    LinearMap.range g = Submodule.span R (Set.range fun i => w i • c i) := by
  rw [b.range_eq_span_comp, funext hg (f := g ∘ b)]

/-- The range of a linear map sending each basis vector `b i` to `w i • c i` is spanned by the
`c i` with `w i ≠ 0`, when the nonzero weights are units. -/
theorem range_eq_span_image_of_apply_eq_smul (hg : ∀ i, g (b i) = w i • c i)
    (hw : ∀ i, w i ≠ 0 → IsUnit (w i)) :
    LinearMap.range g = Submodule.span R (c '' {i | w i ≠ 0}) := by
  rw [b.range_eq_span_range_smul_of_apply_eq_smul hg]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    by_cases h : w i = 0
    · simp [h]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    exact (Submodule.smul_mem_iff_of_isUnit _ (hw i hi)).mp (Submodule.subset_span ⟨i, rfl⟩)

end Semiring

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  (b : Basis ι R M) (b' : Basis ι R N) {g : M →ₗ[R] N} {w : ι → R}

/-- The kernel of a linear map sending each basis vector `b i` to `w i • b' i` is spanned by the
`b i` with `w i = 0`, when the nonzero weights are not zero divisors. -/
theorem ker_eq_span_image_of_apply_eq_smul (hg : ∀ i, g (b i) = w i • b' i)
    (hw : ∀ i, w i ≠ 0 → w i ∈ nonZeroDivisors R) :
    LinearMap.ker g = Submodule.span R (b '' {i | w i = 0}) := by
  refine le_antisymm (fun x hx => b.mem_span_image.mpr fun i hi => ?_) (Submodule.span_le.mpr ?_)
  · by_contra h
    refine Finsupp.mem_support_iff.mp hi ((mem_nonZeroDivisors_iff.mp (hw i h)).1 _ ?_)
    rw [← b.repr_apply_eq_mul_of_apply_eq_smul b' hg, LinearMap.mem_ker.mp hx, map_zero,
      zero_apply]
  · rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hg, Set.mem_ofPred_eq.mp hi, zero_smul]

end CommSemiring

section CommRing

variable [CommRing R] [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
  (b : Basis ι R M) (b' : Basis ι R N) {g : M →ₗ[R] N} {w : ι → R}

/-- **The cokernel of a diagonal map.** If `g` sends each basis vector `b i` to `w i • b' i`, then
reducing the `i`-th coordinate in `b'` modulo `w i` identifies the cokernel of `g` with
`∏ᵢ R ⧸ (w i)`. -/
noncomputable def quotientRangeEquivPiSpan (hg : ∀ i, g (b i) = w i • b' i) :
    (N ⧸ LinearMap.range g) ≃ₗ[R] ∀ i, R ⧸ Ideal.span ({w i} : Set R) :=
  (Submodule.quotEquivOfEq _ _ (b.range_eq_span_range_smul_of_apply_eq_smul hg)).trans
    (b'.quotientSpanSMulEquiv w)

/-- The equivalence `Module.Basis.quotientRangeEquivPiSpan` sends the class of `y` to the classes
of its coordinates. -/
@[simp]
theorem quotientRangeEquivPiSpan_mk_apply (hg : ∀ i, g (b i) = w i • b' i) (y : N) (i : ι) :
    b.quotientRangeEquivPiSpan b' hg (Submodule.Quotient.mk y) i =
      Ideal.Quotient.mk (Ideal.span {w i}) (b'.repr y i) := by
  simp [quotientRangeEquivPiSpan]

end CommRing

end Module.Basis
