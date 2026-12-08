/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import TauCeti.LinearAlgebra.LinearMap.Comp
public import TauCeti.LinearAlgebra.Projection

/-!
# Projections and fixed vectors of a linear map with a left inverse

Let `f : E → F` be a linear map with a linear left inverse `g`, so `g ∘ f = id`. The range of
`f` and the kernel of `g` are complementary (`LinearMap.isCompl_range_ker_of_leftInverse`). This
file identifies the two projections of that decomposition: `f ∘ g` is the projection onto the
range of `f` along the kernel of `g`, and `P = id - f ∘ g` is the projection onto the kernel of
`g` along the range of `f`. Mathlib's API for `Submodule.projection` then applies to `P`: it is
idempotent (`Submodule.isIdempotentElem_projection`), its range is `ker g`
(`Submodule.range_projection`), it fixes `ker g` (`Submodule.projection_apply_of_mem_left`), and
every vector is uniquely `f (g x) + P x` (`Submodule.existsUnique_add_of_isCompl`).

For a linear endomorphism `φ` with a left inverse `ψ`, the map `1 - φ` sends `ψ`-fixed vectors
into the kernel of `ψ`, since `ψ (x - φ x) = ψ x - x = 0` when `ψ x = x`. Its kernel is the
submodule of vectors fixed by both `φ` and `ψ`. It need not be surjective: on polynomials with
`φ = expand 3` and `ψ = contract 3`, the variable `X` lies in the kernel of `ψ`, but no
`ψ`-fixed polynomial `x` has `x - φ x = X`
(`LinearMap.exists_not_surjective_fixedSubmoduleToKer` in
`TauCeti.Examples.LinearAlgebra.LinearMap.LeftInverse`).

The motivating case is a `(φ, Γ)`-module `M` with its Frobenius `φ` and the left inverse `ψ` of
`φ`. Then `P = 1 - φ ∘ ψ` is the projection of `M` onto `M^{ψ = 0}` along `φ(M)`, and the map
`1 - φ : M^{ψ = 1} → M^{ψ = 0}` appears in the study of the `ψ`-cohomology of `M`; its
surjectivity is an arithmetic input, not a formal consequence of `ψ ∘ φ = id`.

## Main definitions

* `LinearMap.fixedSubmoduleToKer`: for `ψ ∘ φ = id`, the map `1 - φ` from the `ψ`-fixed vectors
  to the kernel of `ψ`.

## Main results

* `LinearMap.projection_range_ker_of_leftInverse`: `f ∘ g` is the projection onto `range f`
  along `ker g`.
* `LinearMap.projection_ker_range_of_leftInverse`: `id - f ∘ g` is the projection onto `ker g`
  along `range f`.
* `LinearMap.isIdempotentElem_id_sub_comp_of_leftInverse`: `id - f ∘ g` is idempotent.
* `LinearMap.map_ker_fixedSubmoduleToKer`: the kernel of `1 - φ` on the `ψ`-fixed vectors is the
  submodule of vectors fixed by both `φ` and `ψ`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), Definition 2.2.6 and §4.2.
-/

public section

open Function

namespace LinearMap

section Projection

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  {f : E →ₗ[R] F} {g : F →ₗ[R] E}

/-- If `g` is a left inverse of `f`, then `f ∘ g` is the projection onto the range of `f` along
the kernel of `g`. -/
theorem projection_range_ker_of_leftInverse (h : LeftInverse g f) :
    (range f).projection (ker g) (isCompl_range_ker_of_leftInverse h) = f ∘ₗ g :=
  ext fun x ↦ Submodule.projection_apply_eq_of_mem_of_sub_mem _ (mem_range_self f (g x))
    (by rw [mem_ker, map_sub, comp_apply, h (g x), sub_self])

/-- If `g` is a left inverse of `f`, then `id - f ∘ g` is the projection onto the kernel of `g`
along the range of `f`. -/
theorem projection_ker_range_of_leftInverse (h : LeftInverse g f) :
    (ker g).projection (range f) (isCompl_range_ker_of_leftInverse h).symm = id - f ∘ₗ g := by
  rw [Submodule.projection_eq_id_sub_projection (isCompl_range_ker_of_leftInverse h),
    projection_range_ker_of_leftInverse h]

/-- If `g` is a left inverse of `f`, then `id - f ∘ g` is idempotent. -/
theorem isIdempotentElem_id_sub_comp_of_leftInverse (h : LeftInverse g f) :
    IsIdempotentElem (id - f ∘ₗ g) :=
  projection_ker_range_of_leftInverse h ▸ Submodule.isIdempotentElem_projection _

end Projection

section FixedSubmodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {φ ψ : M →ₗ[R] M}

/-- For a linear endomorphism `φ` with a left inverse `ψ`, the map `1 - φ` from the `ψ`-fixed
vectors to the kernel of `ψ`. -/
def fixedSubmoduleToKer (h : LeftInverse ψ φ) : ψ.fixedSubmodule →ₗ[R] ker ψ :=
  (id - φ).restrict fun x hx ↦ by
    rw [mem_fixedSubmodule_iff] at hx
    simp [hx, h x]

/-- `1 - φ` sends a `ψ`-fixed vector `x` to `x - φ x`. -/
@[simp]
theorem coe_fixedSubmoduleToKer_apply (h : LeftInverse ψ φ) (x : ψ.fixedSubmodule) :
    (fixedSubmoduleToKer h x : M) = x - φ x :=
  (rfl)

/-- A `ψ`-fixed vector lies in the kernel of `1 - φ` exactly when it is also `φ`-fixed. -/
theorem ker_fixedSubmoduleToKer (h : LeftInverse ψ φ) :
    ker (fixedSubmoduleToKer h) = φ.fixedSubmodule.comap ψ.fixedSubmodule.subtype := by
  ext x
  simp [Subtype.ext_iff, sub_eq_zero, eq_comm (a := (x : M))]

/-- The kernel of `1 - φ` on the `ψ`-fixed vectors is the submodule of vectors fixed by both `φ`
and `ψ`. -/
theorem map_ker_fixedSubmoduleToKer (h : LeftInverse ψ φ) :
    (ker (fixedSubmoduleToKer h)).map ψ.fixedSubmodule.subtype =
      φ.fixedSubmodule ⊓ ψ.fixedSubmodule := by
  rw [ker_fixedSubmoduleToKer, Submodule.map_comap_subtype, inf_comm]

end FixedSubmodule

end LinearMap
