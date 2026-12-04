/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Monoid
public import TauCeti.Analysis.Fredholm.PathConnected

/-!
# The path components of the Fredholm operators as the group `ℤ`

The Fredholm index on the path components of the Fredholm operators is a monoid homomorphism to
`Multiplicative ℤ` (`ZerothHomotopy.fredholmIndexMonoidHom`). When `E` is an infinite-dimensional
complex Hilbert space it is a bijection (`ZerothHomotopy.fredholmIndexEquiv`), hence an
isomorphism of monoids `ZerothHomotopy.fredholmIndexMulEquiv`. So every path component is a unit
(`ZerothHomotopy.isUnit_of_not_finiteDimensional`), and the monoid of path components carries the
group structure `ZerothHomotopy.fredholmGroup`, a definition rather than an instance since it
depends on the hypothesis that `E` is infinite-dimensional.

Infinite dimension is needed: on a finite-dimensional space every endomorphism is Fredholm of
index `0`, and the Fredholm locus is path connected, so the component monoid is trivial.

## Main definitions

* `ZerothHomotopy.fredholmIndexMulEquiv`: the Fredholm index as an isomorphism of monoids from
  the path components of the Fredholm operators on an infinite-dimensional complex Hilbert space
  onto `Multiplicative ℤ`.
* `ZerothHomotopy.fredholmGroup`: the group structure on these path components extending their
  monoid structure.

## Main results

* `ZerothHomotopy.isUnit_of_not_finiteDimensional`: every path component is a unit.
-/

public section

namespace ZerothHomotopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The path components of the Fredholm operators are isomorphic to `Multiplicative ℤ`.** On
an infinite-dimensional complex Hilbert space `E`, the Fredholm index is an isomorphism of monoids
from the norm-path components of the Fredholm operators on `E` onto `Multiplicative ℤ`. -/
noncomputable def fredholmIndexMulEquiv (hE : ¬ FiniteDimensional ℂ E) :
    ZerothHomotopy {T : E →L[ℂ] E // T.IsFredholm} ≃* Multiplicative ℤ :=
  MulEquiv.ofBijective (fredholmIndexMonoidHom ℂ E) <| by
    rw [coe_fredholmIndexMonoidHom]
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
  simpa only [fredholmIndexMulEquiv_apply, toAdd_ofAdd] using
    congrArg Multiplicative.toAdd ((fredholmIndexMulEquiv hE).apply_symm_apply n)

/-- The inverse of `ZerothHomotopy.fredholmIndexMulEquiv` sends the index of a Fredholm operator
`T` to the path component of `T`. -/
@[simp]
theorem fredholmIndexMulEquiv_symm_ofAdd_index (hE : ¬ FiniteDimensional ℂ E)
    (T : {T : E →L[ℂ] E // T.IsFredholm}) :
    (fredholmIndexMulEquiv hE).symm (Multiplicative.ofAdd T.val.index) = .mk T := by
  rw [MulEquiv.symm_apply_eq, fredholmIndexMulEquiv_apply, fredholmIndex_mk]

/-- On an infinite-dimensional complex Hilbert space, every path component of the Fredholm
operators is a unit of their monoid. -/
theorem isUnit_of_not_finiteDimensional (hE : ¬ FiniteDimensional ℂ E)
    (x : ZerothHomotopy {T : E →L[ℂ] E // T.IsFredholm}) : IsUnit x :=
  (isUnit_map_iff (fredholmIndexMulEquiv hE) x).mp (Group.isUnit _)

/-- The group structure on the path components of the Fredholm operators on an
infinite-dimensional complex Hilbert space, extending their monoid structure. It is a definition
and not an instance because it depends on `hE`. -/
noncomputable abbrev fredholmGroup (hE : ¬ FiniteDimensional ℂ E) :
    Group (ZerothHomotopy {T : E →L[ℂ] E // T.IsFredholm}) :=
  groupOfIsUnit (isUnit_of_not_finiteDimensional hE)

end ZerothHomotopy
