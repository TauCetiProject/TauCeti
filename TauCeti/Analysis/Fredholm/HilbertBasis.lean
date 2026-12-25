/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Isometry
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Data.Nat.Set

/-!
# Fredholm shifts along Hilbert bases

Let `b` and `c` be Hilbert bases of complete inner-product spaces `E` and `F`, and let `f` be an
injection of their index types that misses only finitely many indices. The isometry
`b i ↦ c (f i)` of `HilbertBasis.linearIsometryOfOrthonormal` is injective, and its range is the
orthogonal complement of the finitely many basis vectors `c j` with `j ∉ Set.range f`. So it is a
Fredholm operator of index `-#(Set.range f)ᶜ`. The unilateral shift `b n ↦ b (n + 1)` of a
Hilbert basis indexed by `ℕ` (`HilbertBasis.unilateralShift`) is the case of index `-1`; for
`hardyBasis` it is the forward shift on Hardy space in `TauCeti.Analysis.Fourier.Hardy.Index`.

## Main declarations

* `HilbertBasis.isFredholm_linearIsometryOfOrthonormal_comp`: the isometry `b i ↦ c (f i)` is
  Fredholm when `f` misses finitely many indices.
* `HilbertBasis.index_linearIsometryOfOrthonormal_comp`: its index is `-#(Set.range f)ᶜ`.

* `HilbertBasis.unilateralShift`: the shift `b n ↦ b (n + 1)` of a Hilbert basis indexed by `ℕ`,
  with `HilbertBasis.isFredholm_unilateralShift` and `HilbertBasis.index_unilateralShift`.
* `HilbertBasis.one_sub_unilateralShift_mul_star_self`: `1 - S S*` is the rank-one projection onto
  the line of `b 0`.

## References

* D. S. Freed, *The Atiyah–Singer index theorem*, Bull. Amer. Math. Soc. 58 (2021), 517–566,
  display (3.13).
* H. B. Lawson, Jr., and M.-L. Michelsohn, *Spin Geometry*, Princeton Mathematical Series 38,
  Princeton University Press, 1989, Chapter III, §7.
-/

public section

noncomputable section

namespace HilbertBasis

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) {f : ι → κ} (hf : Function.Injective f)

/-- The isometry `b i ↦ c (f i)` along an injection `f` of the index types of two Hilbert bases is
a Fredholm operator when `f` misses only finitely many indices. -/
theorem isFredholm_linearIsometryOfOrthonormal_comp (hfin : (Set.range f)ᶜ.Finite) :
    (b.linearIsometryOfOrthonormal (c.orthonormal.comp f hf)).toContinuousLinearMap.IsFredholm := by
  refine (b.linearIsometryOfOrthonormal _).isometry.isClosedEmbedding.isFredholm ?_
  rw [LinearIsometry.toLinearMap_toContinuousLinearMap,
    range_linearIsometryOfOrthonormal_comp b c hf]
  exact (Submodule.fg_span (hfin.image _)).cofg_of_isCompl
    (Submodule.isCompl_orthogonal_span_of_finite (hfin.image _))

omit [CompleteSpace E] in
/-- The isometry `b i ↦ c (f i)` along an injection `f` of the index types of two Hilbert bases
has index `-#(Set.range f)ᶜ` when `f` misses only finitely many indices: it is injective, and its
range is the orthogonal complement of the basis vectors `c j` with `j ∉ Set.range f`. -/
theorem index_linearIsometryOfOrthonormal_comp (hfin : (Set.range f)ᶜ.Finite) :
    (b.linearIsometryOfOrthonormal (c.orthonormal.comp f hf)).toContinuousLinearMap.index =
      -((Set.range f)ᶜ.ncard : ℤ) := by
  rw [ContinuousLinearMap.index_of_injective _ (b.linearIsometryOfOrthonormal _).injective,
    LinearIsometry.toLinearMap_toContinuousLinearMap, range_linearIsometryOfOrthonormal_comp b c hf,
    (Submodule.quotientEquivOfIsCompl _ _
      (Submodule.isCompl_orthogonal_span_of_finite (hfin.image _)).symm).finrank_eq,
    c.finrank_span_image]

/-! ### The unilateral shift -/

section UnilateralShift

open ContinuousLinearMap InnerProductSpace

variable (b : HilbertBasis ℕ 𝕜 E)

/-- The **unilateral shift** of a Hilbert basis indexed by `ℕ`: the isometry `b n ↦ b (n + 1)`. -/
def unilateralShift : E →L[𝕜] E :=
  (b.linearIsometryOfOrthonormal
    (b.orthonormal.comp Nat.succ Nat.succ_injective)).toContinuousLinearMap

@[simp]
theorem unilateralShift_apply_self (n : ℕ) : b.unilateralShift (b n) = b (n + 1) :=
  b.linearIsometryOfOrthonormal_apply_self _ n

/-- The unilateral shift is the only continuous linear map sending each `b n` to `b (n + 1)`. -/
theorem eq_unilateralShift_iff {T : E →L[𝕜] E} :
    T = b.unilateralShift ↔ ∀ n, T (b n) = b (n + 1) :=
  ⟨fun h n ↦ h ▸ b.unilateralShift_apply_self n, b.eq_linearIsometryOfOrthonormal _⟩

@[simp]
theorem unilateralShift_pow_apply_self (m n : ℕ) :
    (b.unilateralShift ^ m) (b n) = b (n + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_def, comp_apply, ih, unilateralShift_apply_self, add_assoc]

theorem isometry_unilateralShift : Isometry b.unilateralShift :=
  (b.linearIsometryOfOrthonormal _).isometry

/-- The unilateral shift is a Fredholm operator. -/
theorem isFredholm_unilateralShift : b.unilateralShift.IsFredholm :=
  b.isFredholm_linearIsometryOfOrthonormal_comp b Nat.succ_injective
    (Nat.compl_range_succ ▸ Set.finite_singleton 0)

/-- The unilateral shift has Fredholm index `-1`: it is injective, and its range has codimension
one. -/
@[simp]
theorem index_unilateralShift : b.unilateralShift.index = -1 := by
  rw [unilateralShift, b.index_linearIsometryOfOrthonormal_comp b Nat.succ_injective
    (Nat.compl_range_succ ▸ Set.finite_singleton 0), Nat.compl_range_succ, Set.ncard_singleton,
    Nat.cast_one]

@[simp]
theorem star_unilateralShift_mul_self : star b.unilateralShift * b.unilateralShift = 1 :=
  (isometry_iff_adjoint_comp_self _).1 b.isometry_unilateralShift

/-- The adjoint of the unilateral shift is the backward shift: it kills `b 0`. -/
@[simp]
theorem adjoint_unilateralShift_apply_zero : adjoint b.unilateralShift (b 0) = 0 := by
  have h : innerSL 𝕜 (b 0) ∘L b.unilateralShift = 0 :=
    b.ext_continuousLinearMap fun n ↦ by simp [b.orthonormal.inner_eq_zero n.succ_ne_zero.symm]
  exact ext_inner_right 𝕜 fun y ↦ by simpa [adjoint_inner_left] using congr($h y)

/-- The adjoint of the unilateral shift is the backward shift: it sends `b (n + 1)` to `b n`. -/
@[simp]
theorem adjoint_unilateralShift_apply_succ (n : ℕ) :
    adjoint b.unilateralShift (b (n + 1)) = b n := by
  rw [← unilateralShift_apply_self]
  exact congr($(b.star_unilateralShift_mul_self) (b n))

/-- The range projection `S S*` of the unilateral shift misses only the line of `b 0`. -/
theorem one_sub_unilateralShift_mul_star_self :
    1 - b.unilateralShift * star b.unilateralShift = rankOne 𝕜 (b 0) (b 0) := by
  refine b.ext_continuousLinearMap fun n ↦ ?_
  cases n with
  | zero => simp [star_eq_adjoint, b.orthonormal.norm_eq_one]
  | succ n => simp [star_eq_adjoint, b.orthonormal.inner_eq_zero n.succ_ne_zero.symm]

end UnilateralShift

end HilbertBasis
