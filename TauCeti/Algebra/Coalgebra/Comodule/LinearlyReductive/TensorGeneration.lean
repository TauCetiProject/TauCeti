/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.RestrictScalars
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange
public import TauCeti.CategoryTheory.Monoidal.TensorPow.RetractHull
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FiniteType
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Transport

/-!
# Tensor generation for linearly reductive groups over arbitrary coefficient algebras

Let `H` be a linearly reductive commutative Hopf algebra over a field `k`, the coordinate ring of an
affine group `G`, and let `A` be a commutative `k`-algebra. No condition is imposed on `A`; it can
have nilpotents and need not be Noetherian. This file describes the representations of `G` over `A`
on finite projective `A`-modules, that is, the comodules over `A ⊗[k] H` that are finite and
projective over `A`.

Each of them is a retract of the scalar extension `A ⊗[k] V` of a representation `V` over `k`. If
the matrix coefficients of a family `F` of representations over `k` span `H`, then `V` is a retract
of a finite sum of members of `F`. So one family over `k` generates the representations over all `A`
by finite sums and retracts. If the matrix coefficients of one representation `U` generate `H` as an
algebra, the tensor powers of `U` are such a family, and the representations over `A` on finite
projective modules are exactly the retracts of finite sums of tensor powers of `A ⊗[k] U`. Duals of
`U` are not used. Such a `U` exists when `H` is of finite type. For a product of two groups, the
external tensor products of members of two spanning families are a spanning family.

The first step holds over a commutative semiring `R` in place of `k`, if `H` is projective over `R`
and has a normalized left invariant integral. It is Maschke's theorem over `A ⊗[R] H`
(`TauCeti.Comodule.Hom.exists_rightInverse_of_surjective`).

Linear reductivity is needed: in characteristic `2` the representation of `SL₂` on binary quadratic
forms is not a retract of a finite sum of tensor powers of the standard representation, see
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.TensorPower`.

## Main results

* `TauCeti.FGComoduleCat.exists_surjective_baseChange`: a finite comodule over `A ⊗[R] H` is a
  quotient of the scalar extension of a finite comodule over `H`.
* `TauCeti.FGComoduleCat.exists_retract_baseChange`: with a normalized integral, a finite projective
  comodule over `A ⊗[R] H` is a retract of such a scalar extension.
* `TauCeti.Coalgebra.IsLinearlyReductive.exists_retract_biproduct_baseChange`: generation by the
  scalar extensions of a spanning family.
* `TauCeti.Coalgebra.IsLinearlyReductive.tensorPowRetractHull_baseChange_obj`: generation by the
  tensor powers of `A ⊗[k] U`.
* `TauCeti.Coalgebra.IsLinearlyReductive.exists_forall_tensorPowRetractHull_baseChange_obj`: the
  existence of one `U` for all `A`.
* `TauCeti.Coalgebra.IsLinearlyReductive.exists_retract_biproduct_baseChange_externalTensor`:
  generation by external tensor products for a product of two groups.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), Section IX.2 and the proof of
  Proposition IX.5.1, for the generation of representations over a coefficient ring by exterior
  products and by tensor powers of one representation.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2, for the change of base ring and the
  local finiteness of representations.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.5.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti.FGComoduleCat
open scoped TensorProduct

namespace TauCeti

universe u v w x y

namespace FGComoduleCat

variable {R : Type u} [CommSemiring R] {A : Type x} [CommSemiring A] [Algebra R A] {H : Type v}

/-- Let the bialgebra `H` be projective over `R`. A comodule over `A ⊗[R] H` that is finitely
generated over `A` is a quotient of the scalar extension of an `H`-comodule that is finitely
generated over `R`. -/
theorem exists_surjective_baseChange [Semiring H] [Bialgebra R H] [Module.Projective R H]
    (M : FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] H)) :
    ∃ (V : FGComoduleCat.{u, v, max x w} R H) (p : (baseChange R H A).obj V ⟶ M),
      Function.Surjective p := by
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := .of_compHom R A M
  let := Comodule.restrictScalars (R := R) (A := A) (C := H) (M := M)
  obtain ⟨V, hV, p, hp, -⟩ :=
    Comodule.exists_finite_subcomodule_surjective_baseChange (A := A) (H := H) R M
  have : Module.Finite R V := hV
  let := Comodule.baseChange (R := R) (H := H) (M := V) A
  -- The object `(baseChange R H A).obj (of V)` is `A ⊗[R] V` by definition.
  let p' : of (A ⊗[R] V) ⟶ M := ofHom p
  exact ⟨of V, p', hp⟩

/-- **Finite projective comodules are retracts of scalar extensions.** Let `H` be projective over
`R` with a left invariant integral `φ` such that `φ 1 = 1`. A comodule over `A ⊗[R] H` that is
finitely generated and projective over `A` is a retract of the scalar extension of an `H`-comodule
that is finitely generated over `R`. -/
theorem exists_retract_baseChange [CommSemiring H] [HopfAlgebra R H] [Module.Projective R H]
    {φ : H →ₗ[R] R} (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1)
    (M : FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] H)) (hM : isProjective A _ M) :
    ∃ V : FGComoduleCat.{u, v, max x w} R H, Nonempty (Retract M ((baseChange R H A).obj V)) := by
  obtain ⟨V, p, hp⟩ := exists_surjective_baseChange (R := R) M
  have : Module.Projective A M := (isProjective_iff M).mp hM
  obtain ⟨t, ht⟩ := Comodule.Hom.exists_rightInverse_of_surjective
    (M := (baseChange R H A).obj V) (N := M) hφ h1 p.hom hp
  exact ⟨V, ⟨⟨ObjectProperty.homMk t, p, ObjectProperty.hom_ext _ ht⟩⟩⟩

end FGComoduleCat

namespace Coalgebra.IsLinearlyReductive

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- Over a linearly reductive group, every representation over `A` on a finite projective module is
a retract of the scalar extension of a finite-dimensional representation. -/
theorem exists_retract_baseChange (hH : IsLinearlyReductive.{u, v, u} k H)
    {A : Type x} [CommSemiring A] [Algebra k A]
    (M : FGComoduleCat.{x, max x v, max x w} A (A ⊗[k] H)) (hM : isProjective A _ M) :
    ∃ V : FGComoduleCat.{u, v, max x w} k H, Nonempty (Retract M ((baseChange k H A).obj V)) :=
  have h := hH.sSup_simpleCoefficientSubmodules_eq_top
  FGComoduleCat.exists_retract_baseChange (isLeftInvariantIntegral_sweedlerIntegral h)
    (sweedlerIntegral_one h) M hM

/-- **Generation by a spanning family.** Let the matrix coefficients of the family `F` of
finite-dimensional representations of a linearly reductive group span `H`. For every commutative
`k`-algebra `A`, every representation over `A` on a finite projective module is a retract of a
finite sum of scalar extensions of members of `F`. -/
theorem exists_retract_biproduct_baseChange (hH : IsLinearlyReductive.{u, v, u} k H)
    {κ : Type} {F : κ → FGComoduleCat.{u, v, max x w} k H}
    (hF : ⨆ i, Comodule.matrixCoefficientSubmodule (R := k) (C := H) (M := F i) = ⊤)
    {A : Type x} [CommRing A] [Algebra k A]
    (M : FGComoduleCat.{x, max x v, max x w} A (A ⊗[k] H)) (hM : isProjective A _ M) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → κ),
      Nonempty (Retract M (⨁ fun j ↦ (baseChange k H A).obj (F (g j)))) := by
  obtain ⟨V, ⟨r⟩⟩ := hH.exists_retract_baseChange M hM
  obtain ⟨ι, _, g, ⟨s⟩⟩ :=
    (hH.matrixCoefficientSubmodule_le_iSup_iff_exists_retract (M := V) (F := F)).mp
      (le_top.trans_eq hF.symm)
  exact ⟨ι, inferInstance, g,
    ⟨r.trans ((s.map (baseChange k H A)).trans (.ofIso ((baseChange k H A).mapBiproduct _)))⟩⟩

/-- Let the matrix coefficients of a finite-dimensional representation `U` of a linearly reductive
group generate `H` as an algebra. Every finite-dimensional representation is a retract of a finite
sum of tensor powers of `U`. -/
theorem tensorPowRetractHull_eq_top (hH : IsLinearlyReductive.{u, v, u} k H)
    {U : FGComoduleCat.{u, v, u} k H}
    (hU : Comodule.matrixCoefficientSubalgebra (R := k) (C := H) (M := U) = ⊤) :
    tensorPowRetractHull U = ⊤ :=
  eq_top_iff.mpr fun M _ ↦ (tensorPowRetractHull_iff U M).mpr <|
    hH.matrixCoefficientSubmodule_le_iSup_iff_exists_retract.mp <| by
      rw [iSup_matrixCoefficientSubmodule_tensorPow, hU, Algebra.top_toSubmodule]
      exact le_top

/-- **Tensor generation over every coefficient algebra.** Let the matrix coefficients of a
finite-dimensional representation `U` of a linearly reductive group generate `H` as an algebra. For
every commutative `k`-algebra `A` in the universe of `k`, the representations over `A` on finite
projective modules are the retracts of finite sums of tensor powers of `A ⊗[k] U`. -/
theorem tensorPowRetractHull_baseChange_obj (hH : IsLinearlyReductive.{u, v, u} k H)
    {U : FGComoduleCat.{u, v, u} k H}
    (hU : Comodule.matrixCoefficientSubalgebra (R := k) (C := H) (M := U) = ⊤)
    (A : Type u) [CommRing A] [Algebra k A] :
    tensorPowRetractHull ((baseChange k H A).obj U) = isProjective A (A ⊗[k] H) := by
  refine le_antisymm (tensorPowRetractHull_le_iff.mpr ?_) fun M hM ↦ ?_
  · -- The carrier of `(baseChange k H A).obj U` is `A ⊗[k] U` by definition.
    exact (isProjective_iff _).mpr (inferInstanceAs (Module.Projective A (A ⊗[k] U)))
  · obtain ⟨V, ⟨r⟩⟩ := hH.exists_retract_baseChange M hM
    exact (tensorPowRetractHull _).prop_of_retract r <|
      tensorPowRetractHull_obj (baseChange k H A) (hH.tensorPowRetractHull_eq_top hU ▸ trivial)

/-- **A tensor generator for all coefficient algebras.** Let `G` be a linearly reductive group of
finite type over `k`. There is one finite-dimensional representation `U` of `G` such that for every
commutative `k`-algebra `A` in the universe of `k`, the representations of `G` over `A` on finite
projective modules are the retracts of finite sums of tensor powers of `A ⊗[k] U`. -/
theorem exists_forall_tensorPowRetractHull_baseChange_obj [Algebra.FiniteType k H]
    (hH : IsLinearlyReductive.{u, v, u} k H) :
    ∃ U : FGComoduleCat.{u, v, u} k H, ∀ (A : Type u) [CommRing A] [Algebra k A],
      tensorPowRetractHull ((baseChange k H A).obj U) = isProjective A (A ⊗[k] H) := by
  obtain ⟨V, hV, hV'⟩ :=
    Comodule.exists_finite_subcomodule_matrixCoefficientSubalgebra_eq_top (k := k) (C := H)
  have : Module.Finite k V := hV
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  -- A copy of `V` in the universe of `k`.
  let e := (Module.finBasis k V).equivFun
  let := Comodule.Transport (C := H) e
  -- The carrier of `of (Fin _ → k)` is `Fin _ → k` with the transported coaction, by definition.
  have hU : Comodule.matrixCoefficientSubalgebra (R := k) (C := H)
      (M := of (R := k) (C := H) (Fin (Module.finrank k V) → k)) = ⊤ :=
    (Comodule.matrixCoefficientSubalgebra_transport e).trans hV'
  exact ⟨of (Fin (Module.finrank k V) → k), hH.tensorPowRetractHull_baseChange_obj hU⟩

/-- **Generation by external tensor products.** Let `F` and `F'` be families of finite-dimensional
representations of linearly reductive groups `G` and `G'` whose matrix coefficients span the
coordinate rings. For every commutative `k`-algebra `A`, every representation of `G × G'` over `A`
on a finite projective module is a retract of a finite sum of scalar extensions of external tensor
products `F a ⊠ F' b`. The families can be the tensor powers of two representations as in
`tensorPowRetractHull_baseChange_obj`, by
`TauCeti.FGComoduleCat.iSup_matrixCoefficientSubmodule_tensorPow`. -/
theorem exists_retract_biproduct_baseChange_externalTensor {H' : Type w} [CommRing H']
    [HopfAlgebra k H'] (hH : IsLinearlyReductive.{u, v, u} k H)
    (hH' : IsLinearlyReductive.{u, w, u} k H') {κ κ' : Type}
    {F : κ → FGComoduleCat.{u, v, max x y} k H} {F' : κ' → FGComoduleCat.{u, w, max x y} k H'}
    (hF : ⨆ i, Comodule.matrixCoefficientSubmodule (R := k) (C := H) (M := F i) = ⊤)
    (hF' : ⨆ i, Comodule.matrixCoefficientSubmodule (R := k) (C := H') (M := F' i) = ⊤)
    {A : Type x} [CommRing A] [Algebra k A]
    (M : FGComoduleCat.{x, max x v w, max x y} A (A ⊗[k] (H ⊗[k] H')))
    (hM : isProjective A _ M) :
    ∃ (ι : Type) (_ : Finite ι) (a : ι → κ) (b : ι → κ'),
      Nonempty (Retract M (⨁ fun j ↦ (baseChange k (H ⊗[k] H') A).obj
        (externalTensor k H H' (F (a j)) (F' (b j))))) := by
  obtain ⟨ι, _, g, hg⟩ := (isLinearlyReductive_tensorProduct_iff.mpr
    ⟨hH, hH'⟩).exists_retract_biproduct_baseChange
      (iSup_matrixCoefficientSubmodule_externalTensor hF hF') M hM
  exact ⟨ι, inferInstance, fun j ↦ (g j).1, fun j ↦ (g j).2, hg⟩

end Coalgebra.IsLinearlyReductive

end TauCeti
