/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.NormalForm.Abstract
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The kernel, cokernel and index of an abstract normal form

An abstract normal form `A x = A.linear x + A.singular x` (`TauCeti.AbstractNormalForm`) comes
with a chosen complement `A.cokernel` of the range of its linear part, a subspace rather than a
quotient. Its Kuranishi map (`TauCeti.AbstractNormalForm.kuranishiMap`) goes from the kernel of
`A.linear` to `A.cokernel`, and its zeros are the zeros of `A`.

This file compares the chosen cokernel with the quotient by the range, which is what the index of
`A.linear` (`ContinuousLinearMap.index`) is defined with. The two have the same dimension, so the
index is the dimension of the kernel minus that of the chosen cokernel, and the cokernel is
finite-dimensional when the range has finite codimension. When `A.linear` is Fredholm, the
Kuranishi map is therefore a map between finite-dimensional spaces whose dimensions differ by the
index: this is the finite-dimensional reduction of Kuranishi.

## Main results

* `TauCeti.AbstractNormalForm.finrank_cokernel`: the chosen cokernel has the dimension of the
  quotient by the range of the linear part.
* `TauCeti.AbstractNormalForm.index_linear_eq_finrank_sub`: the index of the linear part is the
  dimension of its kernel minus the dimension of the chosen cokernel.
* `TauCeti.AbstractNormalForm.finiteDimensional_cokernel`: the chosen cokernel is
  finite-dimensional when the range of the linear part has finite codimension, for instance when
  the linear part is Fredholm.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Remark 3.4 and the discussion of the
  Lyapunov–Schmidt reduction after Theorem 3.5.
* M. Kuranishi, *New proof for the existence of locally complete families of complex structures*,
  Proc. Conf. Complex Analysis (Minneapolis, 1964), Springer (1965), 142–154.
-/

public section

open Module

namespace TauCeti.AbstractNormalForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}
  (A : AbstractNormalForm 𝕜 E F n)

/-- The chosen cokernel of an abstract normal form has the dimension of the quotient by the range
of the linear part. -/
theorem finrank_cokernel : finrank 𝕜 A.cokernel = finrank 𝕜 (F ⧸ A.linear.range) :=
  (Submodule.quotientEquivOfIsCompl _ _ A.isTopCompl_cokernel_range.isCompl.symm).finrank_eq.symm

/-- The index of the linear part of an abstract normal form is the dimension of its kernel minus
the dimension of the chosen cokernel. -/
theorem index_linear_eq_finrank_sub :
    A.linear.index = (finrank 𝕜 A.linear.ker : ℤ) - finrank 𝕜 A.cokernel :=
  A.linear.index_eq_finrank_sub_of_isCompl A.isTopCompl_cokernel_range.isCompl.symm

/-- The chosen cokernel of an abstract normal form is finite-dimensional when the range of the
linear part has finite codimension, for instance when the linear part is Fredholm
(`ContinuousLinearMap.IsFredholm.finite_coker`). -/
theorem finiteDimensional_cokernel (h : A.linear.range.CoFG) : FiniteDimensional 𝕜 A.cokernel :=
  Module.Finite.iff_fg.2 (Submodule.CoFG.fg_of_isCompl A.isTopCompl_cokernel_range.isCompl.symm h)

end TauCeti.AbstractNormalForm
