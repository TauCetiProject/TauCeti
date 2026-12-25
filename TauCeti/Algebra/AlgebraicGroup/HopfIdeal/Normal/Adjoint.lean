/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Subcomodule
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# The adjoint action on the Lie algebra of a normal closed subgroup

Let `N` be a normal closed subgroup of an affine group `G`. The adjoint action of `G` preserves the
Lie algebra of `N`, so each group of points `G(B)` acts on the `B`-valued Lie algebra of `N`. For a
subgroup `Γ` of the rational points, the vectors that `Γ` fixes form the Lie algebra of the
centralizer of `Γ` in `N`.

Let `L` be a closed subgroup of `G` that is reduced and linearly reductive, over an algebraically
closed field. Then `L(k)` acts semisimply on the Lie algebra of `G` and on that of `N`. In
characteristic zero this applies to `L = N` as soon as the identity component of `N` is reductive.

## Main definitions

* `TauCeti.HopfIdeal.IsNormal.adjointRepresentation`: the action of `G(B)` on the Lie algebra of a
  normal closed subgroup.

## Main results

* `TauCeti.HopfIdeal.IsNormal.mem_invariants_adjointRepresentation_comp_iff`: the fixed vectors of
  `Γ` are the vectors in the Lie algebra of the centralizer of `Γ`.
* `TauCeti.HopfIdeal.isSemisimpleRepresentation_adjointRepresentation_comp`,
  `TauCeti.HopfIdeal.IsNormal.isSemisimpleRepresentation_adjointRepresentation_comp`: the rational
  points of a linearly reductive closed subgroup act semisimply.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §10 and §22.
-/

public section

open WithConv

namespace Derivation

open TauCeti

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The identification of the dual of the cotangent space with the derivations at the identity
carries the adjoint comodule action of a rational point to its adjoint representation. -/
theorem cotangentLinearEquiv_basePointsRepresentation (g : WithConv (H →ₐ[R] R))
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    letI := adjointComodule (R := R) (H := H)
    cotangentLinearEquiv (B := R) (Comodule.basePointsRepresentation (H := H)
        (Module.Dual R (Bialgebra.CotangentSpace R H)) g x) =
      adjointRepresentation R H R g (cotangentLinearEquiv (B := R) x) := by
  let _ := adjointComodule (R := R) (H := H)
  rw [← dualCotangentMap_pointConjugationBialgEquiv, cotangentLinearEquiv_dualCotangentMap,
    derivationComp_pointConjugationBialgEquiv, mapValue_ofId_eq_pointInCounitAlgebra,
    adjointRepresentation_apply]

end Derivation

namespace TauCeti.HopfIdeal

section CommRing

variable {R H B : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [CommRing B]
  [Algebra R B] {I : HopfIdeal R H}

variable (B) in
/-- The adjoint action of the `B`-points of an affine group on the `B`-valued Lie algebra of a
normal closed subgroup. -/
noncomputable def IsNormal.adjointRepresentation (hI : I.IsNormal) :
    Representation B (WithConv (H →ₐ[R] B)) (I.lieSubalgebra (B := B)) :=
  (Derivation.adjointRepresentation R H B).subrepresentation
    (I.lieSubalgebra (B := B)).toSubmodule fun g _ hd ↦ by
      rw [Submodule.mem_comap, Derivation.adjointRepresentation_apply]
      exact hI.adDerivation_mem_lieSubalgebra _ hd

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
  rw [mem_lieSubalgebra_pointCentralizer_iff, Representation.mem_invariants, Subtype.forall]
  exact forall₂_congr fun γ _ ↦ Subtype.ext_iff

end CommRing

section LinearlyReductive

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Over an algebraically closed field, the rational points of a reduced linearly reductive closed
subgroup act semisimply on the Lie algebra of the ambient group. -/
theorem isSemisimpleRepresentation_adjointRepresentation_comp (J : HopfIdeal k H)
    [IsReduced (FiniteTypeCommHopfAlgCat.quotient H J)]
    (hJ : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J).obj) :
    Representation.IsSemisimpleRepresentation ((Derivation.adjointRepresentation k H k).comp
      (CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k)).subtype) := by
  let _ := Derivation.adjointComodule (R := k) (H := H)
  let M := Module.Dual k (Bialgebra.CotangentSpace k H)
  let q := (CommHopfAlgCat.mkQuotient H.obj J).hom
  -- Restrict the adjoint comodule to the closed subgroup, where it is completely reducible.
  let _ : Comodule k (FiniteTypeCommHopfAlgCat.quotient H J) M := Comodule.Corestrict q.toCoalgHom
  have h := (((linearlyReductiveCommHopfAlgProperty_iff _ _).mp hJ).isCompletelyReducible
    (V := M)).isSemisimpleRepresentation_basePointsRepresentation
  let φ : WithConv ((CommHopfAlgCat.quotient H.obj J) →ₐ[k] k) →* WithConv (H →ₐ[k] k) :=
    BialgHom.mapDomain (A := k) q
  have hN : CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k) = φ.range :=
    SetLike.coe_injective (CommHopfAlgCat.range_mapDomain_mkQuotient H.obj J).symm
  rw [hN, ← φ.rangeRestrict.isSemisimpleRepresentation_comp_surjective_iff
    φ.rangeRestrict_surjective]
  let e : Representation.Equiv
      (Comodule.basePointsRepresentation (R := k) (H := CommHopfAlgCat.quotient H.obj J) M)
      (((Derivation.adjointRepresentation k H k).comp φ.range.subtype).comp φ.rangeRestrict) :=
    .mk (Derivation.cotangentLinearEquiv (B := k)) fun g ↦ by
      ext1 x
      have hg := LinearMap.congr_fun (Comodule.basePointsRepresentation_corestrict (M := M) q g) x
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hg]
      exact Derivation.cotangentLinearEquiv_basePointsRepresentation (φ g) x
  exact e.isSemisimpleRepresentation_iff.mp h

/-- Over an algebraically closed field, the rational points of a reduced linearly reductive closed
subgroup act semisimply on the Lie algebra of each normal closed subgroup. -/
theorem IsNormal.isSemisimpleRepresentation_adjointRepresentation_comp {I : HopfIdeal k H}
    (hI : I.IsNormal) (J : HopfIdeal k H) [IsReduced (FiniteTypeCommHopfAlgCat.quotient H J)]
    (hJ : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J).obj) :
    Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation k).comp
      (CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k)).subtype) :=
  have := HopfIdeal.isSemisimpleRepresentation_adjointRepresentation_comp J hJ
  let N := CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k)
  let f : Representation.IntertwiningMap ((hI.adjointRepresentation k).comp N.subtype)
      ((Derivation.adjointRepresentation k H k).comp N.subtype) :=
    ⟨(I.lieSubalgebra (B := k)).toSubmodule.subtype, fun g ↦ LinearMap.ext fun d ↦
      hI.coe_adjointRepresentation_apply g.val d⟩
  f.isSemisimpleRepresentation_of_injective Subtype.val_injective

end LinearlyReductive

end TauCeti.HopfIdeal
