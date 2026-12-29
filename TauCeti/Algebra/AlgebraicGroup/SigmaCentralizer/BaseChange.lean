/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Basic
public import TauCeti.RingTheory.Etale.Torsor.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.Hopf.NormCentralizer

/-!
# Base change of the algebraic `σ`-centralizer

Let `S / R` be a finite étale Galois extension of commutative rings whose Galois group is cyclic of
order `r`, and let `σ` be the automorphism of `S` given by a generator. Let `G = Spec H` be an
affine group over `R` and let `δ ∈ G(S)`. The `σ`-centralizer of `δ` is an affine group over `R`
(`TauCeti.CommHopfAlgCat.sigmaCentralizer`). This file shows that over every `R`-algebra `T` with a
map `ι : S → T` it becomes isomorphic to the centralizer in `G_T` of a single point, the image of
the twisted norm `δ σ(δ) ⋯ σ^(r-1)(δ)`. In particular this holds for `T = S`.

For a `T`-algebra `A`, the isomorphism sends a point `g ∈ G(A ⊗[R] S)` with `δ σ(g) = g δ` to its
image in `G(A)` under the map `A ⊗[R] S → A`, `a ⊗ s ↦ a ι(s)`. That this is a bijection onto the
centralizer of the norm is `TauCeti.HopfAlgebra.twistedCentralizerBaseChangeEquivCentralizer`.

The closed subgroup of `G_T` is given by a Hopf ideal `J` that is equal to
`TauCeti.HopfIdeal.pointCentralizer` of the norm, so that other descriptions of the centralizer can
be used directly.

## Main definitions and results

* `TauCeti.CommHopfAlgCat.sigmaCentralizerBaseChangePointsMulEquiv`: the bijection on points.
* `TauCeti.CommHopfAlgCat.sigmaCentralizerBaseChangeIso`: the isomorphism of affine groups over `T`.
* `TauCeti.CommHopfAlgCat.mapDomain_mkQuotient_comp_sigmaCentralizerBaseChangeIso_inv`: the
  isomorphism induces the bijection.

## References

* R. E. Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), §5.
-/

public section

open Algebra.TensorProduct CategoryTheory WithConv
open _root_.CommHopfAlgCat (quotient mkQuotient)
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {R S T H G : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
  [CommRing H] [HopfAlgebra R H] [Module.Finite R S] [Module.Projective R S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G R S] [Finite G]
  [Algebra.IsFiniteEtaleTorsor G R S] {g : G} {σ : S →ₐ[R] S}
  (ι : S →ₐ[R] T) (hσ : ∀ s, σ s = g • s) (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (δ : WithConv (H →ₐ[R] S)) {J : HopfIdeal T (T ⊗[R] H)}
  (hJ : HopfIdeal.pointCentralizer {(AlgHom.baseChangePointsMulEquiv (k := R)
    (AlgHom.mapValue ι ((AlgHom.mapValue σ).twistedNorm (orderOf g) δ)))} = J)

section Points

variable (A : Type w) [CommRing A] [Algebra R A] [Algebra T A] [IsScalarTower R T A]

/-- **The points of the `σ`-centralizer over a `T`-algebra `A`.** Let `σ` generate the Galois group
of `S / R` and let `ι : S → T` be a map of `R`-algebras. The `A`-points of the base change to `T` of
the `σ`-centralizer of `δ` are the `A`-points of the centralizer in `G_T` of the image of the
twisted norm of `δ`. -/
noncomputable def sigmaCentralizerBaseChangePointsMulEquiv :
    WithConv (baseChange (K := T) (sigmaCentralizer σ δ) →ₐ[T] A) ≃*
      ↥(quotientPointsSubgroup (.of T (T ⊗[R] H)) J (CommAlgCat.of T A)) :=
  letI : Algebra S A := ((IsScalarTower.toAlgHom R T A).comp ι).toAlgebra
  haveI : IsScalarTower R S A := .of_algHom ((IsScalarTower.toAlgHom R T A).comp ι)
  have hσ' : σ = MulSemiringAction.toAlgHom R S g := AlgHom.ext hσ
  -- This holds by the choice of the `S`-algebra structure on `A`.
  have hι : (IsScalarTower.toAlgHom R T A).comp ι = IsScalarTower.toAlgHom R S A := rfl
  ((AlgHom.baseChangePointsMulEquiv (k := R) (K := T) (A := sigmaCentralizer σ δ)
    (R := A)).symm.trans (sigmaCentralizerPointsMulEquiv σ δ A)).trans <|
      ((MulEquiv.subgroupCongr (by
        rw [hσ', AlgHom.twistedCentralizerBaseChange_eq_fixedSubgroup])).trans
        (HopfAlgebra.twistedCentralizerBaseChangeEquivCentralizer A hg δ)).trans <|
          ((AlgHom.baseChangePointsMulEquiv (k := R) (K := T) (A := H) (R := A)).subgroupMap
            _).trans <| .subgroupCongr <| by
              ext y
              obtain ⟨x, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := T)).surjective y
              rw [← hJ,
                HopfIdeal.baseChangePointsMulEquiv_mem_quotientPointsSubgroup_pointCentralizer_iff,
                AlgHom.mapValue_mapValue, hι, ← hσ']
              exact Subgroup.mem_map_equiv.trans (by rw [MulEquiv.symm_apply_apply])

variable {A}

/-- The bijection `sigmaCentralizerBaseChangePointsMulEquiv` is induced by the map `A ⊗[R] S → A`,
`a ⊗ s ↦ a ι(s)`. -/
@[simp]
theorem coe_sigmaCentralizerBaseChangePointsMulEquiv
    (y : WithConv (baseChange (K := T) (sigmaCentralizer σ δ) →ₐ[T] A)) :
    (sigmaCentralizerBaseChangePointsMulEquiv ι hσ hg δ hJ A y : WithConv (T ⊗[R] H →ₐ[T] A)) =
      AlgHom.baseChangePointsMulEquiv (k := R) (K := T)
        (AlgHom.mapValue (productMap (.id R A) ((IsScalarTower.toAlgHom R T A).comp ι))
          (sigmaCentralizerPointsMulEquiv σ δ A
            ((AlgHom.baseChangePointsMulEquiv (k := R)).symm y))) := by
  simp only [sigmaCentralizerBaseChangePointsMulEquiv, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MulEquiv.coe_subgroupMap_apply,
    HopfAlgebra.coe_twistedCentralizerBaseChangeEquivCentralizer_apply]
  -- The structure map `S → A` in the definition is `s ↦ ι(s)`.
  rfl

/-- The bijection `sigmaCentralizerBaseChangePointsMulEquiv` is natural in the `T`-algebra `A`. -/
theorem mapValue_sigmaCentralizerBaseChangePointsMulEquiv {B : Type v} [CommRing B] [Algebra R B]
    [Algebra T B] [IsScalarTower R T B] (φ : A →ₐ[T] B)
    (y : WithConv (baseChange (K := T) (sigmaCentralizer σ δ) →ₐ[T] A)) :
    AlgHom.mapValue φ
        (sigmaCentralizerBaseChangePointsMulEquiv ι hσ hg δ hJ A y :
          WithConv (T ⊗[R] H →ₐ[T] A)) =
      sigmaCentralizerBaseChangePointsMulEquiv ι hσ hg δ hJ B (AlgHom.mapValue φ y) := by
  have h : (φ.restrictScalars R).comp
      (productMap (.id R A) ((IsScalarTower.toAlgHom R T A).comp ι)) =
      (productMap (.id R B) ((IsScalarTower.toAlgHom R T B).comp ι)).comp
        (map (φ.restrictScalars R) (.id R S)) := by
    ext <;> simp
  rw [coe_sigmaCentralizerBaseChangePointsMulEquiv, coe_sigmaCentralizerBaseChangePointsMulEquiv,
    AlgHom.mapValue_baseChangePointsMulEquiv, AlgHom.baseChangePointsMulEquiv_symm_mapValue,
    ← mapValue_sigmaCentralizerPointsMulEquiv, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue,
    h]

end Points

/-- If a point of the centralizer of the norm and a point of the base change of the `σ`-centralizer
correspond to the same point of `G(A)`, then so do their images under a map of value algebras. -/
private theorem ofInjective_quotientPointsHom_mapValue_eq {A : Type v} {B : Type w} [CommRing A]
    [Algebra T A] [Algebra R A] [IsScalarTower R T A] [CommRing B] [Algebra T B] [Algebra R B]
    [IsScalarTower R T B] (φ : A →ₐ[T] B)
    (x : HopfAlgebra.points (R := T) (H := quotient (.of T (T ⊗[R] H)) J) (CommAlgCat.of T A))
    (y : HopfAlgebra.points (R := T) (H := baseChange (K := T) (sigmaCentralizer σ δ))
      (CommAlgCat.of T A))
    (hxy : MonoidHom.ofInjective (quotientPointsHom_injective _ _ _) x =
      sigmaCentralizerBaseChangePointsMulEquiv ι hσ hg δ hJ A y) :
    MonoidHom.ofInjective (quotientPointsHom_injective _ _ (CommAlgCat.of T B))
        (AlgHom.mapValue φ x) =
      sigmaCentralizerBaseChangePointsMulEquiv ι hσ hg δ hJ B (AlgHom.mapValue φ y) :=
  Subtype.ext <| by
    rw [← mapValue_sigmaCentralizerBaseChangePointsMulEquiv, ← hxy, MonoidHom.ofInjective_apply,
      MonoidHom.ofInjective_apply, coe_quotientPointsHom, coe_quotientPointsHom]
    exact BialgHom.mapDomain_mapValue_apply (mkQuotient _ _).hom φ x

/-- **The `σ`-centralizer is a form of the centralizer of the twisted norm.** Let `S / R` be a
finite étale Galois extension whose Galois group is generated by `σ`, of order `r`, and let
`ι : S → T` be a map of `R`-algebras. The base change to `T` of the `σ`-centralizer of `δ ∈ G(S)` is
isomorphic to the centralizer in `G_T` of the image of `δ σ(δ) ⋯ σ^(r-1)(δ)`. -/
noncomputable def sigmaCentralizerBaseChangeIso :
    baseChange (K := T) (sigmaCentralizer σ δ) ≅ quotient (.of T (T ⊗[R] H)) J :=
  isoOfPointsTower (S := R)
    (fun A [CommRing A] [Algebra T A] ↦
      ↥(quotientPointsSubgroup (.of T (T ⊗[R] H)) J (CommAlgCat.of T A)))
    (fun _ ↦ MonoidHom.ofInjective (quotientPointsHom_injective _ _ _))
    (fun A ↦ sigmaCentralizerBaseChangePointsMulEquiv ι hσ hg δ hJ A)
    (ofInjective_quotientPointsHom_mapValue_eq ι hσ hg δ hJ)

variable {A : Type w} [CommRing A] [Algebra R A] [Algebra T A] [IsScalarTower R T A]

/-- The isomorphism `sigmaCentralizerBaseChangeIso`, followed by the inclusion of the centralizer
into `G_T`, is `sigmaCentralizerBaseChangePointsMulEquiv` on points. -/
theorem mapDomain_mkQuotient_comp_sigmaCentralizerBaseChangeIso_inv
    (y : WithConv (baseChange (K := T) (sigmaCentralizer σ δ) →ₐ[T] A)) :
    BialgHom.mapDomain (mkQuotient _ _ ≫ (sigmaCentralizerBaseChangeIso ι hσ hg δ hJ).inv).hom y =
      (sigmaCentralizerBaseChangePointsMulEquiv ι hσ hg δ hJ A y :
        WithConv (T ⊗[R] H →ₐ[T] A)) := by
  unfold sigmaCentralizerBaseChangeIso
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp]
  have key := congrArg Subtype.val <| apply_comp_isoOfPointsTower_inv (S := R) _ _ _
    (ofInjective_quotientPointsHom_mapValue_eq ι hσ hg δ hJ)
    (MonoidHom.ofInjective (quotientPointsHom_injective _ _ (CommAlgCat.of T A)))
    (sigmaCentralizerBaseChangePointsMulEquiv ι hσ hg δ hJ A)
    (fun _ _ _ _ _ ↦ ofInjective_quotientPointsHom_mapValue_eq (B := A) ι hσ hg δ hJ) y
  refine Eq.trans ?_ key
  rw [MonoidHom.ofInjective_apply, coe_quotientPointsHom, MonoidHom.comp_apply]
  exact congrArg _ (BialgHom.mapDomain_apply _ y)

/-- The point of the `σ`-centralizer that corresponds to a point `x` of the centralizer of the norm
under `sigmaCentralizerBaseChangeIso` is sent to `x` by
`sigmaCentralizerBaseChangePointsMulEquiv`. -/
theorem coe_sigmaCentralizerBaseChangePointsMulEquiv_mapDomain_hom
    (x : WithConv (quotient (.of T (T ⊗[R] H)) J →ₐ[T] A)) :
    (sigmaCentralizerBaseChangePointsMulEquiv ι hσ hg δ hJ A
        (BialgHom.mapDomain (sigmaCentralizerBaseChangeIso ι hσ hg δ hJ).hom.hom x) :
      WithConv (T ⊗[R] H →ₐ[T] A)) =
        BialgHom.mapDomain (mkQuotient (.of T (T ⊗[R] H)) J).hom x := by
  set i := sigmaCentralizerBaseChangeIso ι hσ hg δ hJ with hi
  have h : (mkQuotient (.of T (T ⊗[R] H)) J ≫ i.inv) ≫ i.hom =
      mkQuotient (.of T (T ⊗[R] H)) J := by
    rw [Category.assoc, i.inv_hom_id, Category.comp_id]
  rw [← mapDomain_mkQuotient_comp_sigmaCentralizerBaseChangeIso_inv, ← hi, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, h]

end TauCeti.CommHopfAlgCat
