/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.PseudoReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.Character
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Determinant
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.FormallySmooth
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Descent

/-!
# The adjoint determinant of a parabolic subgroup

Let `k` be a field of any characteristic and let `A` be a commutative `k`-algebra. If `M` is a
reductive group over `k`, then `det (Ad g | Lie M) = 1` for all `g ∈ M(A)`: the determinant is a
character of `M` which is trivial on the center, and such a character is trivial.

Let `P` be an affine group of finite type with a smooth normal subgroup `N` such that `M = P ⧸ N` is
reductive. Then for `p ∈ P(A)`

`det (Ad p | Lie P) = det (Ad p | Lie N)`.

The main example is a parabolic subgroup `P = M ⋉ N` of a reductive group, with unipotent radical
`N`. For a local field `k` the normalized absolute value of this determinant is the modulus
character of `P(k)`. This file proves the identity for any smooth normal subgroup `N` with reductive
quotient, for instance one with a reductive complement, and then in three cases. Over an arbitrary
field `P` may be any smooth connected group and `N` a normal subgroup whose base change to an
algebraic closure is the unipotent radical there; the existence of such an `N` is a hypothesis. Over
a perfect field the unipotent radical `N` of `P` has this property. Over an arbitrary field
`P = P(λ)` is the parabolic subgroup defined by a cocharacter `λ` of a smooth group, `N = U(λ)`, and
the centralizer `Z(λ)` is assumed to be reductive.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.det_adjointRepresentation_eq_one`: the adjoint
  representation of a reductive group has determinant one.
* `TauCeti.FiniteTypeCommHopfAlgCat.det_adjointRepresentation_eq_mul_of_kernelHopfIdeal_eq`: the
  adjoint determinant of an extension by a smooth group is multiplicative.
* `TauCeti.reductiveCommHopfAlgProperty.det_adjointRepresentation_eq_of_kernelHopfIdeal_eq`: the
  adjoint determinant of an extension of a reductive group by a smooth group `N` is the determinant
  on `Lie N`.
* `TauCeti.reductiveCommHopfAlgProperty.det_adjointRepresentation_eq_of_coinvariants`: the same for
  a smooth normal subgroup `N` of `P` with `P ⧸ N` reductive.
* `TauCeti.reductiveCommHopfAlgProperty.coinvariants_of_isComplement`: `P ⧸ N` is reductive if `N`
  has a reductive complement.
* `TauCeti.FiniteTypeCommHopfAlgCat.det_adjointRepresentation_eq_of_baseChangeHopfIdeal_eq`: the
  case of the geometric unipotent radical, over any field.
* `TauCeti.FiniteTypeCommHopfAlgCat.det_adjointRepresentation_eq_unipotentRadical`: the case of the
  unipotent radical, over a perfect field.
* `TauCeti.reductiveCommHopfAlgProperty.det_adjointRepresentation_parabolic_eq`: the case of
  the parabolic subgroup of a cocharacter, over any field.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§14.2 and 21.11.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 13, 19 and 21.
-/

public section

open CategoryTheory TauCeti.Cocharacter

namespace TauCeti

universe u w

variable {k : Type u} [Field k] {A : Type w} [CommRing A] [Algebra k A]

/-- **The adjoint determinant of an extension.** Let `f` be the coordinate map of a quotient
homomorphism `P → M` with smooth kernel `N` cut out by `I`. For every point `p` of `P` with image
`m` in `M`, `det (Ad p | Lie P) = det (Ad p | Lie N) * det (Ad m | Lie M)`. -/
theorem FiniteTypeCommHopfAlgCat.det_adjointRepresentation_eq_mul_of_kernelHopfIdeal_eq
    {M P : FiniteTypeCommHopfAlgCat.{u, u} k} (f : M.obj ⟶ P.obj)
    (hf : Function.Injective f.hom) {I : HopfIdeal k P}
    (hker : CommHopfAlgCat.kernelHopfIdeal f = I) (hI : I.IsNormal)
    [Algebra.Smooth k (CommHopfAlgCat.quotient P.obj I)] (p : WithConv (P →ₐ[k] A)) :
    LinearMap.det (Derivation.adjointRepresentation k P A p) =
      LinearMap.det (hI.adjointRepresentation A p) *
        LinearMap.det (Derivation.adjointRepresentation k M A (BialgHom.mapDomain f.hom p)) := by
  subst hker
  have hsmooth := (_root_.CommHopfAlgCat.smooth_iff_algebraSmooth_quotient_kernelHopfIdeal f
    ((CommHopfAlgCat.Hom.faithfullyFlat_iff_injective f).mpr hf)).mpr inferInstance
  exact CommHopfAlgCat.det_adjointRepresentation_eq_mul f
    (derivationCompLieHom_surjective_of_formallySmooth _ hsmooth.formallySmooth) p

namespace reductiveCommHopfAlgProperty

/-- **The adjoint representation of a reductive group has determinant one**, over a field of any
characteristic and for points with values in any commutative algebra. -/
theorem det_adjointRepresentation_eq_one {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hG : reductiveCommHopfAlgProperty k G) (g : WithConv (G →ₐ[k] A)) :
    LinearMap.det (Derivation.adjointRepresentation k G A g) = 1 := by
  let _ := Derivation.adjointComodule (R := k) (H := G)
  let b := Module.finBasis k (Module.Dual k (Bialgebra.CotangentSpace k G))
  let χ : GroupLike k G := ⟨_, Comodule.isGroupLikeElem_det_coefficientMatrix (C := G) b⟩
  -- The determinant is a character `χ` of `G`, and it is trivial on the center.
  have hχ : χ = 1 := hG.groupLike_eq_one_of_sub_one_mem_centerDefiningIdeal <|
    (CommHopfAlgCat.mem_centerDefiningIdeal_iff G.obj).mpr fun B z hz ↦ by
      rw [map_sub, map_one, sub_eq_zero]
      exact (Derivation.det_adjointRepresentation b z).symm.trans <| by
        rw [Derivation.adjointRepresentation_eq_one_of_isCentralPoint hz, map_one]
  rw [Derivation.det_adjointRepresentation b g]
  exact (congrArg g.ofConv (congrArg GroupLike.val hχ)).trans (map_one _)

/-- **The adjoint determinant of an extension of a reductive group.** Let `f` be the coordinate map
of a quotient homomorphism `P → M` onto a reductive group, with smooth kernel `N` cut out by `I`.
Then `det (Ad p | Lie P) = det (Ad p | Lie N)` for every point `p` of `P`. -/
theorem det_adjointRepresentation_eq_of_kernelHopfIdeal_eq
    {M P : FiniteTypeCommHopfAlgCat.{u, u} k} (hM : reductiveCommHopfAlgProperty k M)
    (f : M.obj ⟶ P.obj) (hf : Function.Injective f.hom) {I : HopfIdeal k P}
    (hker : CommHopfAlgCat.kernelHopfIdeal f = I) (hI : I.IsNormal)
    [Algebra.Smooth k (CommHopfAlgCat.quotient P.obj I)] (p : WithConv (P →ₐ[k] A)) :
    LinearMap.det (Derivation.adjointRepresentation k P A p) =
      LinearMap.det (hI.adjointRepresentation A p) := by
  rw [FiniteTypeCommHopfAlgCat.det_adjointRepresentation_eq_mul_of_kernelHopfIdeal_eq f hf hker hI,
    hM.det_adjointRepresentation_eq_one, mul_one]

/-- **The adjoint determinant is computed on a smooth normal subgroup with reductive quotient.** Let
`N` be a smooth normal closed subgroup of `P` such that `P ⧸ N` is reductive. Then
`det (Ad p | Lie P) = det (Ad p | Lie N)` for every point `p` of `P`. -/
theorem det_adjointRepresentation_eq_of_coinvariants {P : FiniteTypeCommHopfAlgCat.{u, u} k}
    {N : HopfIdeal k P} (hN : N.IsNormal)
    (hM : reductiveCommHopfAlgProperty k ⟨CommHopfAlgCat.coinvariants hN,
      (finiteTypeCommHopfAlgProperty_iff _).mpr hN.finiteType_coinvariants⟩)
    [Algebra.Smooth k (CommHopfAlgCat.quotient P.obj N)] (p : WithConv (P →ₐ[k] A)) :
    LinearMap.det (Derivation.adjointRepresentation k P A p) =
      LinearMap.det (hN.adjointRepresentation A p) :=
  hM.det_adjointRepresentation_eq_of_kernelHopfIdeal_eq (CommHopfAlgCat.coinvariantsι hN)
    (CommHopfAlgCat.faithfullyFlat_coinvariantsι hN).injective
    (CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hN) hN p

/-- An affine group with a smooth normal subgroup `N` such that `P ⧸ N` is reductive is smooth. -/
theorem smooth_of_coinvariants {P : FiniteTypeCommHopfAlgCat.{u, u} k}
    {N : HopfIdeal k P} (hN : N.IsNormal)
    (hM : reductiveCommHopfAlgProperty k ⟨CommHopfAlgCat.coinvariants hN,
      (finiteTypeCommHopfAlgProperty_iff _).mpr hN.finiteType_coinvariants⟩)
    [hs : Algebra.Smooth k (CommHopfAlgCat.quotient P.obj N)] : Algebra.Smooth k P := by
  have := hM.smooth
  rw [← CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hN] at hs
  exact CommHopfAlgCat.algebraSmooth_of_algebraSmooth_quotient_kernelHopfIdeal
    (CommHopfAlgCat.coinvariantsι hN) (CommHopfAlgCat.faithfullyFlat_coinvariantsι hN) hs

/-- **The quotient by a normal subgroup with a reductive complement is reductive.** If `L` is a
complement of the normal subgroup `N` of `P` and `L` is reductive, then `P ⧸ N` is reductive, since
`L → P ⧸ N` is an isomorphism. -/
theorem coinvariants_of_isComplement {P : FiniteTypeCommHopfAlgCat.{u, u} k}
    {N L : HopfIdeal k P}
    (hL : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient P L))
    (hN : N.IsNormal) (hNL : N.IsComplement L) :
    reductiveCommHopfAlgProperty k ⟨CommHopfAlgCat.coinvariants hN,
      (finiteTypeCommHopfAlgProperty_iff _).mpr hN.finiteType_coinvariants⟩ :=
  have : IsIso (CommHopfAlgCat.coinvariantsι hN ≫ CommHopfAlgCat.mkQuotient P.obj L) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (HopfIdeal.isComplement_iff.mp hNL)
  (reductiveCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _
    (asIso (CommHopfAlgCat.coinvariantsι hN ≫ CommHopfAlgCat.mkQuotient P.obj L)).symm) hL

/-- **The adjoint determinant of the parabolic subgroup of a cocharacter**, over any field. Let `λ`
be a cocharacter of a smooth affine group of finite type, given by `l` on coordinates, whose
centralizer `Z(λ)` is reductive. Then `det (Ad p | Lie P(λ)) = det (Ad p | Lie U(λ))` for every
point `p` of `P(λ)`. Here `U(λ)` is considered as a normal subgroup of `P(λ)`. -/
theorem det_adjointRepresentation_parabolic_eq {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    [Algebra.Smooth k G] (l : G →ₐc[k] LaurentPolynomial k)
    (hZ : reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G (leviDefiningHopfIdeal l)))
    (p : WithConv (FiniteTypeCommHopfAlgCat.quotient G (parabolicDefiningHopfIdeal l) →ₐ[k] A)) :
    LinearMap.det (Derivation.adjointRepresentation k _ A p) =
      LinearMap.det ((BialgHom.isNormal_unipotentDefiningHopfIdeal_map_parabolic l
        ).adjointRepresentation A p) := by
  have := (BialgHom.isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic l).smooth
  exact hZ.det_adjointRepresentation_eq_of_kernelHopfIdeal_eq
    (P := FiniteTypeCommHopfAlgCat.quotient G (parabolicDefiningHopfIdeal l))
    l.parabolicLimitToLeviCoordinateMap l.parabolicLimitToLeviCoordinateMap_injective
    l.kernelHopfIdeal_parabolicLimitToLeviCoordinateMap _ p

end reductiveCommHopfAlgProperty

/-- **The adjoint determinant is computed on the geometric unipotent radical.** Let `P` be a smooth
connected affine group of finite type over an arbitrary field `k`, and let `N` be a normal closed
subgroup of `P` whose base change to an algebraic closure is the unipotent radical there. Then
`det (Ad p | Lie P) = det (Ad p | Lie N)` for every point `p` of `P`. Over a perfect field the
unipotent radical is such a subgroup
(`TauCeti.FiniteTypeCommHopfAlgCat.det_adjointRepresentation_eq_unipotentRadical`). -/
theorem FiniteTypeCommHopfAlgCat.det_adjointRepresentation_eq_of_baseChangeHopfIdeal_eq
    (P : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k P]
    (hconnected : geometricallyConnectedCommHopfAlgProperty k P.obj) {N : HopfIdeal k P}
    (hN : N.IsNormal)
    (hrad : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) N =
      unipotentRadicalDefiningIdeal (baseChange (K := AlgebraicClosure k) P))
    (p : WithConv (P →ₐ[k] A)) :
    LinearMap.det (Derivation.adjointRepresentation k P A p) =
      LinearMap.det (hN.adjointRepresentation A p) := by
  let K := AlgebraicClosure k
  let PK := baseChange (K := K) P
  have : Algebra.Smooth K PK := Algebra.Smooth.baseChange k P K
  have hsmooth : Algebra.Smooth k (CommHopfAlgCat.quotient P.obj N) :=
    (smoothCommHopfAlgProperty_iff _).mp <|
      (smoothCommHopfAlgProperty_quotient_baseChange_iff (K := K) N).mp <| by
        rw [hrad]
        exact (smoothCommHopfAlgProperty_iff _).mpr
          (isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal PK).smooth
  -- The quotient `P ⧸ N` is reductive, because it is so over the algebraic closure.
  let M : FiniteTypeCommHopfAlgCat.{u, u} k := ⟨CommHopfAlgCat.coinvariants hN,
    (finiteTypeCommHopfAlgProperty_iff _).mpr hN.finiteType_coinvariants⟩
  have hM : reductiveCommHopfAlgProperty k M :=
    .of_baseChange (K := K) <| (reductiveCommHopfAlgProperty K).prop_of_iso
      (ObjectProperty.isoMk _ (CommHopfAlgCat.coinvariantsBaseChangeIsoOfEq (K := K) hN
        hrad).symm)
      (reductive_coinvariants_unipotentRadical PK (hconnected.baseChange k K P.obj))
  exact hM.det_adjointRepresentation_eq_of_coinvariants hN p

/-- **The adjoint determinant is computed on the unipotent radical.** Let `P` be a smooth connected
affine group of finite type over a perfect field, for instance a parabolic subgroup of a reductive
group. Then `det (Ad p | Lie P) = det (Ad p | Lie R_u(P))` for every point `p` of `P`. -/
theorem FiniteTypeCommHopfAlgCat.det_adjointRepresentation_eq_unipotentRadical [PerfectField k]
    (P : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k P]
    (hconnected : geometricallyConnectedCommHopfAlgProperty k P.obj) (p : WithConv (P →ₐ[k] A)) :
    LinearMap.det (Derivation.adjointRepresentation k P A p) =
      LinearMap.det ((isNormal_unipotentRadicalDefiningIdeal P).adjointRepresentation A p) :=
  det_adjointRepresentation_eq_of_baseChangeHopfIdeal_eq P hconnected
    (isNormal_unipotentRadicalDefiningIdeal P)
    (baseChangeHopfIdeal_unipotentRadicalDefiningIdeal_of_perfectField P) p

end TauCeti
