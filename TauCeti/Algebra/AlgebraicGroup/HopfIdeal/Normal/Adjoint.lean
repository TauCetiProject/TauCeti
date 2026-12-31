/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# The adjoint action on the Lie algebra of a normal closed subgroup

Let `N` be a normal closed subgroup of an affine group `G`. The adjoint action of `G` preserves the
Lie algebra of `N`, so each group of points `G(B)` acts on the `B`-valued Lie algebra of `N`. For a
subgroup `Γ` of the rational points, the vectors that `Γ` fixes form the Lie algebra of the
centralizer of `Γ` in `N`.

Let `L` be a closed subgroup of `G` that is reduced and linearly reductive, over an algebraically
closed field. Then `L(k)` acts semisimply on the Lie algebra of `N`, because it does so on the Lie
algebra of `G` (`TauCeti.HopfIdeal.isSemisimpleRepresentation_adjointRepresentation_comp`). In
characteristic zero this applies to `L = N` as soon as the identity component of `N` is reductive.
In the same way, a group of rational points of `G` acts semisimply on the Lie algebra of `N` if it
acts semisimply on a faithful representation of `G`, over any field of characteristic zero.

## Main definitions

* `TauCeti.HopfIdeal.IsNormal.adjointRepresentation`: the action of `G(B)` on the Lie algebra of a
  normal closed subgroup.

## Main results

* `TauCeti.HopfIdeal.IsNormal.mem_invariants_adjointRepresentation_comp_iff`: the fixed vectors of
  `Γ` are the vectors in the Lie algebra of the centralizer of `Γ`.
* `TauCeti.HopfIdeal.IsNormal.isSemisimpleRepresentation_adjointRepresentation_comp`: over an
  algebraically closed field, the rational points of a reduced linearly reductive closed subgroup
  act semisimply.
* `TauCeti.HopfIdeal.IsNormal.isSemisimpleRepresentation_adjointRepresentation_comp_of_isFaithful`:
  in characteristic zero, a group of rational points which acts semisimply on a faithful
  representation of `G` acts semisimply on the Lie algebra of `N`.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §10 and §22.
-/

public section

open WithConv

namespace TauCeti.HopfIdeal

section CommRing

variable {R H B : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [CommRing B]
  [Algebra R B] {I : HopfIdeal R H}

/-- The adjoint action of the `B`-points of an affine group preserves the `B`-valued Lie algebra of
a normal closed subgroup. -/
theorem IsNormal.adjointRepresentation_apply_mem_lieSubalgebra (hI : I.IsNormal)
    (g : WithConv (H →ₐ[R] B)) {d : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hd : d ∈ I.lieSubalgebra (B := B)) :
    Derivation.adjointRepresentation R H B g d ∈ I.lieSubalgebra (B := B) := by
  rw [Derivation.adjointRepresentation_apply]
  exact hI.adDerivation_mem_lieSubalgebra _ hd

variable (B) in
/-- The adjoint action of the `B`-points of an affine group on the `B`-valued Lie algebra of a
normal closed subgroup. -/
noncomputable def IsNormal.adjointRepresentation (hI : I.IsNormal) :
    Representation B (WithConv (H →ₐ[R] B)) (I.lieSubalgebra (B := B)) :=
  (Derivation.adjointRepresentation R H B).subrepresentation
    (I.lieSubalgebra (B := B)).toSubmodule fun g _ hd ↦
      Submodule.mem_comap.mpr (hI.adjointRepresentation_apply_mem_lieSubalgebra g hd)

@[simp]
theorem IsNormal.coe_adjointRepresentation_apply (hI : I.IsNormal) (g : WithConv (H →ₐ[R] B))
    (d : I.lieSubalgebra (B := B)) :
    (hI.adjointRepresentation B g d : Derivation R H (Bialgebra.CounitAlgebra R H B)) =
      Derivation.adjointRepresentation R H B g d :=
  (rfl)

/-- A vector of the Lie algebra of a normal closed subgroup is fixed by a group `Γ` of rational
points exactly when it lies in the Lie algebra of the centralizer of `Γ`. -/
theorem IsNormal.mem_invariants_adjointRepresentation_comp_iff (hI : I.IsNormal)
    {Γ : Subgroup (WithConv (H →ₐ[R] R))} {d : I.lieSubalgebra (B := R)} :
    d ∈ Representation.invariants ((hI.adjointRepresentation R).comp Γ.subtype) ↔
      (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) ∈
        (pointCentralizer (Γ : Set (WithConv (H →ₐ[R] R)))).lieSubalgebra (B := R) := by
  simp only [mem_lieSubalgebra_pointCentralizer_iff, Representation.mem_invariants, Subtype.forall,
    Subtype.ext_iff, MonoidHom.comp_apply, Subgroup.subtype_apply,
    hI.coe_adjointRepresentation_apply, SetLike.mem_coe]

end CommRing

section Semisimple

universe u

variable {k : Type u} [Field k]

/-- A group of rational points that acts semisimply on the Lie algebra of an affine group acts
semisimply on the Lie algebra of each normal closed subgroup. -/
theorem IsNormal.isSemisimpleRepresentation_adjointRepresentation_comp_of_derivation {H : Type*}
    [CommRing H] [_root_.HopfAlgebra k H] {I : HopfIdeal k H} (hI : I.IsNormal)
    {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (hΓ : Representation.IsSemisimpleRepresentation
      ((Derivation.adjointRepresentation k H k).comp Γ.subtype)) :
    Representation.IsSemisimpleRepresentation
      ((hI.adjointRepresentation k).comp Γ.subtype) := by
  let S : Subrepresentation (Derivation.adjointRepresentation k H k) :=
    ⟨(I.lieSubalgebra (B := k)).toSubmodule, fun g _ hd ↦
      hI.adjointRepresentation_apply_mem_lieSubalgebra g hd⟩
  rw [IsNormal.adjointRepresentation, ← S.toRepresentation_eq_subrepresentation,
    ← S.toRepresentation_res]
  exact (S.res _).subtype.isSemisimpleRepresentation_of_injective (S.res _).subtype_injective

/-- Over an algebraically closed field, the rational points of a reduced linearly reductive closed
subgroup act semisimply on the Lie algebra of each normal closed subgroup. -/
theorem IsNormal.isSemisimpleRepresentation_adjointRepresentation_comp [IsAlgClosed k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H} (hI : I.IsNormal)
    (J : HopfIdeal k H) [IsReduced (FiniteTypeCommHopfAlgCat.quotient H J)]
    (hJ : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J).obj) :
    Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation k).comp
      (CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k)).subtype) :=
  hI.isSemisimpleRepresentation_adjointRepresentation_comp_of_derivation
    (HopfIdeal.isSemisimpleRepresentation_adjointRepresentation_comp J hJ)

/-- Over a field of characteristic zero, a group of rational points that acts semisimply on one
faithful representation of an affine group acts semisimply on the Lie algebra of each normal closed
subgroup. -/
theorem IsNormal.isSemisimpleRepresentation_adjointRepresentation_comp_of_isFaithful [CharZero k]
    {H V : Type u} [CommRing H] [_root_.HopfAlgebra k H] {I : HopfIdeal k H} (hI : I.IsNormal)
    [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (hΓ : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp Γ.subtype)) :
    Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation k).comp Γ.subtype) :=
  hI.isSemisimpleRepresentation_adjointRepresentation_comp_of_derivation
    (hV.isSemisimpleRepresentation_adjointRepresentation_comp hΓ)

end Semisimple

end TauCeti.HopfIdeal
