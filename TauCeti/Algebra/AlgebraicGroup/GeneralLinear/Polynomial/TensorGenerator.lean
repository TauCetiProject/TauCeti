/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.TensorGenerator
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Dual
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Resolution
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.SymmetricPower

/-!
# An integral tensor generator for `GLₙ`

Let `R` be a commutative ring. We construct one finite projective representation `U` of `GLₙ` over
`R` which generates the finite projective representations of `GLₙ` over every `R`-algebra `A`, in
the following sense. Every such representation has a left resolution with bounded weights whose
terms lie in the thick tensor hull of `A ⊗ U`, that is, are obtained from the tensor powers of
`A ⊗ U` by retracts and by extensions, kernels and cokernels in exact sequences which split over
`A`. Integers need not be invertible in `R`, and representations need not be completely reducible.

Let `P_d` be the representation on homogeneous polynomials of degree `d` in the matrix entries. By
`TauCeti.GeneralLinear.exists_isLeftResolution_biproduct_dual_twistedPolynomialComodule` there are
resolutions by finite direct sums of duals of the representations `P_d ⊗ det ^ m`, where `m` is
fixed and `d` is bounded. So the terms are sums of members of one finite family, and only finitely
many weights occur in the resolution. Now `P_d ⊗ det ^ m` is `Sym^d (Stdⁿ) ⊗ det ^ m` for the
standard representation `Std`, and the thick tensor hull of a suitable `U` contains all of these and
is closed under duals. All of this is compatible with extension of scalars.

## Main results

* `TauCeti.GeneralLinear.exists_forall_tensorThickHull_twistedPolynomialComodule`: one
  representation generates all `P_d ⊗ det ^ m` and their duals.
* `TauCeti.GeneralLinear.exists_forall_exists_isLeftResolution_tensorThickHull`: resolutions with
  bounded weights of all finite projective representations over all `R`-algebras, by one integral
  representation.
* `TauCeti.GeneralLinear.exists_isIntegralTensorGenerator`: the same in terms of
  `TauCeti.FGComoduleCat.IsIntegralTensorGenerator`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), proof of Proposition IX.5.1, for the
  reduction to tensor powers of one representation.
* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti.GeneralLinear

open FGComoduleCat

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

section

attribute [local instance] piStandardComodule Comodule.symmetricPower

/-- **One representation of `GLₙ` generates all `P_d ⊗ det ^ m` and their duals.** There is a finite
projective representation `U` of `GLₙ` over `R` whose thick tensor hull is closed under duals and
contains, for all `d : ℕ` and `m : ℤ`, the representation on homogeneous polynomials of degree `d`
in the matrix entries, twisted by `det ^ m`. -/
theorem exists_forall_tensorThickHull_twistedPolynomialComodule :
    ∃ U : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n), isProjective R _ U ∧
      tensorThickHull U ≤ (tensorThickHull U).inverseImageDual ∧
        ∀ d m, tensorThickHull U (twistedPolynomialComodule R n d m) := by
  obtain ⟨U, hU, hUd, h⟩ := exists_forall_tensorThickHull_symmetricPower_line R
    (coordinateHopfAlgebra R n) (Fin n → Fin n → R) (Subgroup.zpowers (determinantGroupLike R n))
  exact ⟨U, hU, hUd, fun d m ↦ (tensorThickHull U).prop_of_iso
    (twistedPolynomialComoduleSymmetricPowerIso R n d m)
      (h d _ (zpow_mem (Subgroup.mem_zpowers _) m))⟩

end

/-- **An integral tensor generator for `GLₙ`.** There is a finite projective representation `U` of
`GLₙ` over `R` such that for every `R`-algebra `A` in the universe of `R`, every finite projective
representation of `GLₙ` over `A` has a left resolution, in general infinite, whose terms lie in the
thick tensor hull of the representation `A ⊗ U` and which has bounded weights: for some `N` and `k`,
all its terms are finite direct sums of the `N + 1` representations `(P_d ⊗ det ^ (-k))ᵛ` with
`d ≤ N`, where `P_d` is the representation on homogeneous polynomials of degree `d` in the matrix
entries. By `exists_finset_forall_weightSpace_eq_bot_of_dual_twistedPolynomialComodule`, one finite
set contains the weights of all terms. -/
theorem exists_forall_exists_isLeftResolution_tensorThickHull :
    ∃ U : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n), isProjective R _ U ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A]
        (V : FGComoduleCat.{u, u, u} A (coordinateHopfAlgebra A n)), isProjective A _ V →
          ∃ (N k : ℕ) (K : ChainComplex (FGComoduleCat.{u, u, u} A (coordinateHopfAlgebra A n)) ℕ)
            (ε : K.X 0 ⟶ V), IsLeftResolution ε ∧
              (∀ j, tensorThickHull ((extendScalars R A n).obj U) (K.X j)) ∧
                ∀ j, ∃ (ι : Type) (_ : Finite ι) (d : ι → Fin (N + 1)), Nonempty (K.X j ≅
                  ⨁ fun x ↦ dual A _ (twistedPolynomialComodule A n (d x) (-k))) := by
  obtain ⟨U, hU, hUd, hUP⟩ := exists_forall_tensorThickHull_twistedPolynomialComodule R n
  refine ⟨U, hU, fun A _ _ V hV ↦ ?_⟩
  obtain ⟨N, k, K, ε, hε, hK⟩ :=
    exists_isLeftResolution_biproduct_dual_twistedPolynomialComodule A n V hV
  refine ⟨N, k, K, ε, hε, fun j ↦ ?_, hK⟩
  obtain ⟨ι, _, d, ⟨e⟩⟩ := hK j
  exact (extendScalars R A n).tensorThickHull_map_of_iso_biproduct_dual
    (fun h ↦ (h.baseChange A).corestrict _) hUd (fun x ↦ hUP (d x) (-k))
      (fun x ↦ twistedPolynomialComoduleBaseChangeIso R A n (d x) (-k)) e

/-- **`GLₙ` has an integral tensor generator.** This records the part of
`exists_forall_exists_isLeftResolution_tensorThickHull` which makes sense for every affine group. -/
theorem exists_isIntegralTensorGenerator :
    ∃ U : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n), IsIntegralTensorGenerator U := by
  obtain ⟨U, hU, h⟩ := exists_forall_exists_isLeftResolution_tensorThickHull R n
  refine ⟨U, hU, fun A _ _ ↦ exists_isLeftResolution_of_comp_eq_id
    (coordinateHopfAlgebraBaseChangeBialgEquiv R A n).toBialgHom
    (coordinateHopfAlgebraBaseChangeBialgEquiv R A n).symm.toBialgHom
    (BialgHom.ext (coordinateHopfAlgebraBaseChangeBialgEquiv R A n).symm_apply_apply) fun V hV ↦ ?_⟩
  obtain ⟨N, k, K, ε, hε, hK, hKT⟩ := h A V hV
  exact ⟨K, ε, hε, hK, exists_fg_forall_matrixCoefficientSubmodule_le_of_iso_biproduct
    (fun d : Fin (N + 1) ↦ dual A _ (twistedPolynomialComodule A n d (-k))) hKT⟩

end TauCeti.GeneralLinear
