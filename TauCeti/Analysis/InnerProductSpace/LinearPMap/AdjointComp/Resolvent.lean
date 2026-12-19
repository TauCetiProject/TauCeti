/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# The negative real axis lies in the resolvent set of `T†T`

For a closed densely defined operator `T` between real or complex Hilbert spaces, the operator
`T†T` on its maximal domain (`LinearPMap.adjointComp`) is self-adjoint
(`LinearPMap.isSelfAdjoint_adjointComp`) and nonnegative, `re ⟪T†T x, x⟫ = ‖T x‖² ≥ 0`
(`LinearPMap.re_inner_adjointComp_nonneg`). Hence every negative real number lies in its resolvent
set (`LinearPMap.ofReal_mem_continuousResolventSet_adjointComp`): `t - T†T` is invertible with
bounded inverse for `t < 0`. In particular `T†T` has a real resolvent point, which is how
compactness of its resolvent is tested for operators on real Hilbert spaces, such as the Hodge
Laplacians `d* d` of functions and `d d*` of top forms.

## Main results

* `LinearPMap.ofReal_mem_continuousResolventSet_adjointComp`: every negative real number is a
  resolvent point of `T†T`.

## References

* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer GTM 68, 1980, Chapter 5 (`T*T` is
  self-adjoint and nonnegative, and the resolvent set of a semibounded self-adjoint operator).
-/

public section

namespace LinearPMap

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **The negative reals are resolvent points of `T†T`.** For a closed densely defined operator
`T` between Hilbert spaces and a real number `t < 0`, the scalar `t` lies in the resolvent set of
the nonnegative self-adjoint operator `T†T`. -/
theorem ofReal_mem_continuousResolventSet_adjointComp (T : E →ₗ.[𝕜] F) (hT : T.IsClosed)
    (hd : Dense (T.domain : Set E)) {t : ℝ} (ht : t < 0) :
    (t : 𝕜) ∈ T.adjointComp.continuousResolventSet :=
  (isSelfAdjoint_adjointComp T hT hd).ofReal_mem_continuousResolventSet_of_lt (γ := 0)
    (fun x ↦ by rw [zero_mul]; exact re_inner_adjointComp_nonneg hd x) ht

end LinearPMap
