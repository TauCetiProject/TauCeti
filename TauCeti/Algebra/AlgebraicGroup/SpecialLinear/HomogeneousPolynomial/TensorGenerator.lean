/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.HomogeneousPolynomial.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Tensor.IntegralGenerator
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Dual
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.TensorGenerator
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient

/-!
# An integral tensor generator for `SLₙ`

Let `R` be a commutative ring. We construct one finite projective representation `U` of `SLₙ` over
`R` which generates the finite projective representations of `SLₙ` over every `R`-algebra `A`, in
the following sense. Every such representation has a left resolution with bounded weights whose
terms lie in the thick tensor hull of `A ⊗ U`, that is, are obtained from the tensor powers of
`A ⊗ U` by retracts and by extensions, kernels and cokernels in exact sequences which split over
`A`. Integers need not be invertible in `R`, and representations need not be completely reducible.

Let `P_d` be the representation of `SLₙ` on homogeneous polynomials of degree `d` in the matrix
entries. It is the restriction of the representation of `GLₙ` on these polynomials, which is
`Sym^d (Stdⁿ)` for the standard representation `Std`. The coefficients of a representation of `SLₙ`
come from polynomials of bounded degree, so it has a resolution by finite direct sums of duals of
the `P_d` with `d` bounded. As the determinant is trivial on `SLₙ`, no twists occur, in contrast to
`GLₙ`. The restriction to `SLₙ` of the tensor generator of `GLₙ` generates all `P_d` and their
duals.

## Main results

* `TauCeti.SpecialLinear.exists_isLeftResolution_biproduct_dual_homogeneousComodule`: resolutions
  with bounded weights.
* `TauCeti.SpecialLinear.exists_forall_tensorThickHull_homogeneousComodule`: one representation
  generates all `P_d` and their duals.
* `TauCeti.SpecialLinear.exists_forall_exists_isLeftResolution_tensorThickHull`: resolutions with
  bounded weights of all finite projective representations over all `R`-algebras, by one integral
  representation.
* `TauCeti.SpecialLinear.exists_isIntegralTensorGenerator`: the same in terms of
  `TauCeti.FGComoduleCat.IsIntegralTensorGenerator`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §IX.2 and the proof of Proposition IX.5.1,
  for resolutions with finitely many weights and the reduction to tensor powers of one
  representation.
* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
-/

public section

open CategoryTheory Limits

namespace TauCeti.SpecialLinear

open FGComoduleCat

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **Resolutions with bounded weights for `SLₙ`.** Let `V` be a finite projective representation of
`SLₙ` over a commutative ring. There is a natural number `N` and a left resolution of `V`, in
general infinite, all of whose terms are finite direct sums of the `N + 1` representations `P_dᵛ`
with `d ≤ N`, where `P_d` is the representation on homogeneous polynomials of degree `d` in the
matrix entries. By `DiagonalizableGroup.exists_finset_forall_weightSpace_eq_bot_of_iso_biproduct`,
one finite set contains the weights of all terms. -/
theorem exists_isLeftResolution_biproduct_dual_homogeneousComodule
    (V : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) (hV : isProjective R _ V) :
    ∃ (N : ℕ) (K : ChainComplex (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) ℕ)
      (ε : K.X 0 ⟶ V), IsLeftResolution ε ∧
        ∀ j, ∃ (ι : Type) (_ : Finite ι) (d : ι → Fin (N + 1)),
          Nonempty (K.X j ≅ ⨁ fun x ↦ dual R _ (homogeneousComodule R n (d x))) := by
  obtain ⟨P, hP, h⟩ :=
    exists_fg_forall_exists_isLeftResolution_biproduct_dualCorestrict V hV
      (Function.Involutive.bijective HopfAlgebra.antipode_antipode)
  obtain ⟨N, hN⟩ := exists_le_range_coalgHomDesc_homogeneousCoalgHom R n hP
  obtain ⟨K, ε, hε, hK⟩ := h _ (coalgHomDesc_homogeneousCoalgHom_window_injective R n N) hN
  refine ⟨N, K, ε, hε, fun j ↦ ?_⟩
  obtain ⟨ι, hι, d, e⟩ := hK j
  -- By definition, `(homogeneousCoalgHom R n d).dualCorestrict` is the dual of
  -- `homogeneousComodule R n d`: `FGComoduleCat.corestrict` keeps the module and changes the
  -- coaction to `Comodule.Corestrict`.
  exact ⟨ι, hι, fun x ↦ d x, e⟩

/-- **One representation of `SLₙ` generates all `P_d` and their duals.** There is a finite
projective representation `U` of `SLₙ` over `R` whose thick tensor hull is closed under duals and
contains, for all `d`, the representation on homogeneous polynomials of degree `d` in the matrix
entries. -/
theorem exists_forall_tensorThickHull_homogeneousComodule :
    ∃ U : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n), isProjective R _ U ∧
      tensorThickHull U ≤ (tensorThickHull U).inverseImageDual ∧
        ∀ d, tensorThickHull U (homogeneousComodule R n d) := by
  obtain ⟨U, _, hUd, hUP⟩ :=
    GeneralLinear.exists_forall_tensorThickHull_twistedPolynomialComodule R n
  let F := GeneralLinear.restrictSpecialLinear R n
  have hd := tensorThickHull_map_le_inverseImageDual F (·.corestrict _) hUd
  exact ⟨F.obj U, ObjectProperty.inverseImageDual_le_isProjective _ _
    (hd _ (tensorThickHull_self _)), hd, fun d ↦ (tensorThickHull (F.obj U)).prop_of_iso
      (restrictTwistedPolynomialComoduleIso R n d 0)
        (tensorThickHull_map F (·.corestrict _) (hUP d 0))⟩

/-- **An integral tensor generator for `SLₙ`.** There is a finite projective representation `U` of
`SLₙ` over `R` such that for every `R`-algebra `A` in the universe of `R`, every finite projective
representation of `SLₙ` over `A` has a left resolution, in general infinite, whose terms lie in the
thick tensor hull of the representation `A ⊗ U` and which has bounded weights: for some `N`, all its
terms are finite direct sums of the `N + 1` representations `P_dᵛ` with `d ≤ N`, where `P_d` is the
representation on homogeneous polynomials of degree `d` in the matrix entries. -/
theorem exists_forall_exists_isLeftResolution_tensorThickHull :
    ∃ U : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n), isProjective R _ U ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A]
        (V : FGComoduleCat.{u, u, u} A (coordinateHopfAlgebra A n)), isProjective A _ V →
          ∃ (N : ℕ) (K : ChainComplex (FGComoduleCat.{u, u, u} A (coordinateHopfAlgebra A n)) ℕ)
            (ε : K.X 0 ⟶ V), IsLeftResolution ε ∧
              (∀ j, tensorThickHull ((extendScalars R A n).obj U) (K.X j)) ∧
                ∀ j, ∃ (ι : Type) (_ : Finite ι) (d : ι → Fin (N + 1)), Nonempty (K.X j ≅
                  ⨁ fun x ↦ dual A _ (homogeneousComodule A n (d x))) := by
  obtain ⟨U, hU, hUd, hUP⟩ := exists_forall_tensorThickHull_homogeneousComodule R n
  refine ⟨U, hU, fun A _ _ V hV ↦ ?_⟩
  obtain ⟨N, K, ε, hε, hK⟩ := exists_isLeftResolution_biproduct_dual_homogeneousComodule A n V hV
  refine ⟨N, K, ε, hε, fun j ↦ ?_, hK⟩
  obtain ⟨ι, _, d, ⟨e⟩⟩ := hK j
  exact (extendScalars R A n).tensorThickHull_map_of_iso_biproduct_dual
    (fun h ↦ (h.baseChange A).corestrict _) hUd (fun x ↦ hUP (d x))
      (fun x ↦ homogeneousComoduleBaseChangeIso R A n (d x)) e

/-- **`SLₙ` has an integral tensor generator.** This records the part of
`exists_forall_exists_isLeftResolution_tensorThickHull` which makes sense for every affine group. -/
theorem exists_isIntegralTensorGenerator :
    ∃ U : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n), IsIntegralTensorGenerator U := by
  obtain ⟨U, hU, h⟩ := exists_forall_exists_isLeftResolution_tensorThickHull R n
  refine ⟨U, hU, fun A _ _ ↦ BialgHom.exists_isLeftResolution_of_comp_eq_id
    (coordinateHopfAlgebraBaseChangeIso.{u, u} R A n).hom.hom
    (coordinateHopfAlgebraBaseChangeIso.{u, u} R A n).inv.hom
    (by rw [← _root_.CommHopfAlgCat.hom_comp, Iso.hom_inv_id, CommHopfAlgCat.hom_id_eq_bialgHom_id])
    fun V hV ↦ ?_⟩
  obtain ⟨N, K, ε, hε, hK, hKT⟩ := h A V hV
  exact ⟨K, ε, hε, hK, exists_fg_forall_matrixCoefficientSubmodule_le_of_iso_biproduct
    (fun d : Fin (N + 1) ↦ dual A _ (homogeneousComodule A n d)) hKT⟩

end TauCeti.SpecialLinear
