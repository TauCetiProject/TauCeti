/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Monoid
public import TauCeti.Analysis.Fredholm.PathConnected

/-!
# The group of path components of the Fredholm operators

The Fredholm index on the path components of the Fredholm operators is a monoid homomorphism to
`Multiplicative ℤ` (`ZerothHomotopy.fredholmIndexMonoidHom`). When `E` is an infinite-dimensional
complex Hilbert space it is a bijection (`ZerothHomotopy.fredholmIndexEquiv`), hence an
isomorphism of monoids `ZerothHomotopy.fredholmIndexMulEquiv`; in particular the path components
form a group.

Infinite dimension is needed: on a finite-dimensional space every endomorphism is Fredholm of
index `0`, and the Fredholm locus is path connected, so the component monoid is trivial.

## Main definitions

* `ZerothHomotopy.fredholmIndexMulEquiv`: the Fredholm index as an isomorphism of monoids from
  the path components of the Fredholm operators on an infinite-dimensional complex Hilbert space
  onto `Multiplicative ℤ`.
-/

public section

namespace ZerothHomotopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The path components of the Fredholm operators form the group `ℤ`.** On an
infinite-dimensional complex Hilbert space `E`, the Fredholm index identifies the monoid of
norm-path components of the Fredholm operators on `E` with `Multiplicative ℤ`. -/
noncomputable def fredholmIndexMulEquiv (hE : ¬ FiniteDimensional ℂ E) :
    ZerothHomotopy {T : E →L[ℂ] E // T.IsFredholm} ≃* Multiplicative ℤ :=
  MulEquiv.ofBijective (fredholmIndexMonoidHom ℂ E) <| by
    rw [show ⇑(fredholmIndexMonoidHom ℂ E) = Multiplicative.ofAdd ∘ fredholmIndex from
      funext (fredholmIndexMonoidHom_apply (𝕜 := ℂ))]
    exact Multiplicative.ofAdd.bijective.comp (fredholmIndex_bijective hE)

@[simp]
theorem fredholmIndexMulEquiv_apply (hE : ¬ FiniteDimensional ℂ E)
    (x : ZerothHomotopy {T : E →L[ℂ] E // T.IsFredholm}) :
    fredholmIndexMulEquiv hE x = Multiplicative.ofAdd x.fredholmIndex :=
  fredholmIndexMonoidHom_apply x

/-- `ZerothHomotopy.fredholmIndexMulEquiv` is the bijection `ZerothHomotopy.fredholmIndexEquiv`
followed by `Multiplicative.ofAdd`. -/
theorem fredholmIndexMulEquiv_toEquiv (hE : ¬ FiniteDimensional ℂ E) :
    (fredholmIndexMulEquiv hE).toEquiv = (fredholmIndexEquiv hE).trans Multiplicative.ofAdd :=
  Equiv.ext fun x => by simp

/-- The inverse of `ZerothHomotopy.fredholmIndexMulEquiv` sends `n` to a path component of
index `n.toAdd`. -/
@[simp]
theorem fredholmIndex_fredholmIndexMulEquiv_symm (hE : ¬ FiniteDimensional ℂ E)
    (n : Multiplicative ℤ) : ((fredholmIndexMulEquiv hE).symm n).fredholmIndex = n.toAdd := by
  rw [← toAdd_ofAdd ((fredholmIndexMulEquiv hE).symm n).fredholmIndex,
    ← fredholmIndexMulEquiv_apply hE, MulEquiv.apply_symm_apply]

/-- The inverse of `ZerothHomotopy.fredholmIndexMulEquiv` sends the index of a Fredholm operator
`T` to the path component of `T`. -/
@[simp]
theorem fredholmIndexMulEquiv_symm_ofAdd_index (hE : ¬ FiniteDimensional ℂ E)
    (T : {T : E →L[ℂ] E // T.IsFredholm}) :
    (fredholmIndexMulEquiv hE).symm (Multiplicative.ofAdd T.val.index) = .mk T := by
  rw [MulEquiv.symm_apply_eq, fredholmIndexMulEquiv_apply, fredholmIndex_mk]

end ZerothHomotopy
