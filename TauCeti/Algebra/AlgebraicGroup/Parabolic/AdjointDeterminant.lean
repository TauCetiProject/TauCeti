/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Connected
import TauCeti.Algebra.AlgebraicGroup.Reductive.AdjointDeterminant

/-!
# The adjoint determinant of a parabolic subgroup

Let `P` be a parabolic subgroup of a connected affine group `G` of finite type over a field `k` of
any characteristic, for instance of a reductive group. Let `N` be a normal closed subgroup of `P`
over `k` whose base change to an algebraic closure of `k` is the unipotent radical of `P` there.
This file proves

`det (Ad p | Lie P) = det (Ad p | Lie N)`

for every point `p` of `P` with values in a commutative `k`-algebra. For a local field `k` the
normalized absolute value of this determinant is the modulus character `δ_P`.

The determinant on `Lie P` is the product of those on `Lie N` and on `Lie (P ⧸ N)`. As `P` is
connected (`TauCeti.HopfIdeal.IsParabolic.geometricallyConnected`), the quotient `P ⧸ N` is a
connected reductive group, so its adjoint determinant is `1`. When `P = M ⋉ N` is a Levi
decomposition, `P ⧸ N` is the Levi subgroup `M`; the identity does not depend on the choice of `M`.

Over a perfect field the unipotent radical of `P` over `k` is such a subgroup `N`. Over an imperfect
field the existence of `N` is a hypothesis: it is not proved here, and it can fail when `G` is not
reductive, already for `P = G`.

## Main declarations

* `TauCeti.HopfIdeal.IsParabolic.det_adjointRepresentation_eq_of_baseChangeHopfIdeal_eq`: the
  identity over an arbitrary field, for a given `N`.
* `TauCeti.HopfIdeal.IsParabolic.det_adjointRepresentation_eq_unipotentRadical`: the identity over a
  perfect field, with `N` the unipotent radical over `k`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§14.2 and 21.11.
* B. Conrad, *Reductive group schemes*, §1.2 and Proposition 1.4.7.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal.IsParabolic

universe u w

variable {k : Type u} [Field k] {A : Type w} [CommRing A] [Algebra k A]
  {G : FiniteTypeCommHopfAlgCat.{u, u} k} {P : HopfIdeal k G}

/-- **The adjoint determinant of a parabolic subgroup is computed on its unipotent radical**, over
an arbitrary field. Let `P` be a parabolic subgroup of a connected affine group of finite type and
let `N` be a normal closed subgroup of `P` whose base change to an algebraic closure is the
unipotent radical of `P` there. Then `det (Ad p | Lie P) = det (Ad p | Lie N)` for every point `p`
of `P`. -/
theorem det_adjointRepresentation_eq_of_baseChangeHopfIdeal_eq (hP : IsParabolic k G.obj P)
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    {N : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient G P)} (hN : N.IsNormal)
    (hrad : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) N =
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k)
          (FiniteTypeCommHopfAlgCat.quotient G P)))
    (p : WithConv (FiniteTypeCommHopfAlgCat.quotient G P →ₐ[k] A)) :
    LinearMap.det (Derivation.adjointRepresentation k _ A p) =
      LinearMap.det (hN.adjointRepresentation A p) :=
  have := (smoothCommHopfAlgProperty_iff _).mp hP.smooth
  FiniteTypeCommHopfAlgCat.det_adjointRepresentation_eq_of_baseChangeHopfIdeal_eq _
    (hP.geometricallyConnected hG) hN hrad p

/-- **The adjoint determinant of a parabolic subgroup is computed on its unipotent radical**, over a
perfect field: `det (Ad p | Lie P) = det (Ad p | Lie R_u(P))` for every point `p` of a parabolic
subgroup `P` of a connected affine group of finite type. -/
theorem det_adjointRepresentation_eq_unipotentRadical [PerfectField k]
    (hP : IsParabolic k G.obj P) (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (p : WithConv (FiniteTypeCommHopfAlgCat.quotient G P →ₐ[k] A)) :
    LinearMap.det (Derivation.adjointRepresentation k _ A p) =
      LinearMap.det ((FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient G P)).adjointRepresentation A p) :=
  have := (smoothCommHopfAlgProperty_iff _).mp hP.smooth
  FiniteTypeCommHopfAlgCat.det_adjointRepresentation_eq_unipotentRadical _
    (hP.geometricallyConnected hG) p

end TauCeti.HopfIdeal.IsParabolic
