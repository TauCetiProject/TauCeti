/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Reduction

/-!
# Base change of the identity component of a closed subgroup

Let `G` be an affine group of finite type over a field `k` and `K` an extension field of `k`. The
identity component of a closed subgroup `N` of `G` commutes with extension of the base field:
`(N°)_K = (N_K)°`.

Suppose that the tensor square of `H ⧸ nilradical H` over `k` is reduced, where `H` is the
coordinate ring of `G`. This holds when `k` is perfect, and it makes the reduction `G_red` a closed
subgroup of `G`. Then every reduced geometrically connected closed subgroup of `G_K` lies in
`((G_red)°)_K`, the base change of a closed subgroup defined over `k`.

## Main results

* `TauCeti.HopfIdeal.baseChangeHopfIdeal_identityComponent`: `(N°)_K = (N_K)°`.
* `TauCeti.HopfIdeal.baseChangeHopfIdeal_identityComponent_reduction_le_of_isReduced_quotient`:
  reduced geometrically connected closed subgroups of `G_K` lie in `((G_red)°)_K`, if the tensor
  square of `H ⧸ nilradical H` is reduced.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.34.
-/

public section

open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The identity component of a closed subgroup commutes with extension of the base field**:
`(N°)_K = (N_K)°` as closed subgroups of `G_K`. -/
@[simp]
theorem baseChangeHopfIdeal_identityComponent {K : Type u} [Field K] [Algebra k K]
    (I : HopfIdeal k H) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) I.identityComponent =
      identityComponent (H := FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  have hN : I.identityComponent = (HopfAlgebra.identityComponentHopfIdeal
      (k := k) (H := FiniteTypeCommHopfAlgCat.quotient H I)).comapOfSurjective
        (CommHopfAlgCat.mkQuotient H.obj I).hom (CommHopfAlgCat.mkQuotient_surjective _ _) :=
    HopfIdeal.ext fun x ↦ by rw [mem_identityComponent, mem_comapOfSurjective]
  ext x
  rw [hN, CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective,
    CommHopfAlgCat.baseChangeHopfIdeal_identityComponentHopfIdeal, mem_comapOfSurjective,
    mem_identityComponent, ← CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIso_hom,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, ← _root_.CommHopfAlgCat.ofIso_apply]
  exact HopfAlgebra.apply_mem_identityComponentHopfIdeal_iff
    (_root_.CommHopfAlgCat.ofIso (CommHopfAlgCat.quotientBaseChangeIso (K := K) I))

/-- Suppose that the tensor square of `H ⧸ nilradical H` is reduced, so that the reduction `G_red`
is a closed subgroup of `G`; this holds when `k` is perfect. Then every reduced geometrically
connected closed subgroup of `G_K` lies in the base change of the identity component `(G_red)°`, a
closed subgroup defined over `k`. -/
theorem baseChangeHopfIdeal_identityComponent_reduction_le_of_isReduced_quotient
    [IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))] {K : Type u} [Field K] [Algebra k K]
    (I : HopfIdeal K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H))
    [IsReduced ((K ⊗[k] H) ⧸ I.toIdeal)]
    (hI : geometricallyConnectedCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) I).obj) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (reduction k H).identityComponent ≤ I := by
  rw [baseChangeHopfIdeal_identityComponent]
  exact identityComponent_le_of_le (H := FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
    (CommHopfAlgCat.baseChangeHopfIdeal_reduction_le_of_isReduced_quotient I) hI

end TauCeti.HopfIdeal
