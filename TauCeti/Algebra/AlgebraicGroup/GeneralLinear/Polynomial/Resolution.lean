/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Twist
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Dual
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.LinearAlgebra.TensorProduct.Finiteness

/-!
# Resolutions of representations of `GLₙ` with bounded weights

Let `R` be a commutative ring and let `P_d` be the representation of `GLₙ` on homogeneous
polynomials of degree `d` in the matrix entries. By
`TauCeti.GeneralLinear.twistedPolynomialComoduleZeroIso` it is the symmetric power
`Sym^d (Stdⁿ)` of `n` copies of the standard representation. We show that every finitely generated
projective representation of `GLₙ` over `R` has a left resolution whose terms are finite direct sums
of the duals `(P_d ⊗ det ^ (-k))ᵛ`, where `d` is bounded and `k` is fixed. The resolution may be
infinite and the number of summands may grow, but every summand belongs to one fixed finite family
of representations, so only finitely many weights occur.

The proof is by coefficients. The coefficients of `V` lie in a finitely generated submodule of the
coordinate ring of `GLₙ`. The antipode maps this submodule into the module `D` of all functions
`p · det ^ (-k)` with `p` a polynomial of degree at most `N`, for some `N` and `k`. Here `D` is a
finite free coalgebra, and the antipode makes `V` a comodule over the opposite coalgebra of `D`. All
terms of a resolution of `V` by finite free comodules over that opposite coalgebra are again
comodules over it, which is what bounds the weights.

## Main results

* `TauCeti.GeneralLinear.exists_isLeftResolution_biproduct_dual_twistedPolynomialComodule`: the
  resolutions.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), §IX.2 and the proof of Proposition IX.5.1, for the use of resolutions
  with finitely many weights.
* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
-/

public section

open CategoryTheory Limits

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **Resolutions with bounded weights for `GLₙ`.** Let `V` be a finitely generated projective
representation of `GLₙ` over a commutative ring. There are natural numbers `N` and `k` and a
resolution of `V`, in general infinite to the left, all of whose terms are finite direct sums of the
`N + 1` representations `(P_d ⊗ det ^ (-k))ᵛ` with `d ≤ N`, where `P_d` is the representation on
homogeneous polynomials of degree `d` in the matrix entries. -/
theorem exists_isLeftResolution_biproduct_dual_twistedPolynomialComodule
    (V : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n))
    (hV : FGComoduleCat.isProjective R _ V) :
    ∃ (N k : ℕ) (K : ChainComplex (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) ℕ)
      (ε : K.X 0 ⟶ V), FGComoduleCat.IsLeftResolution ε ∧
        ∀ j, ∃ (ι : Type) (_ : Finite ι) (d : ι → Fin (N + 1)),
          Nonempty (K.X j ≅
            ⨁ fun x ↦ FGComoduleCat.dual R _ (twistedPolynomialComodule R n (d x) (-k))) := by
  obtain ⟨P, hP, hVP⟩ := (Comodule.coact (R := R) (C := coordinateHopfAlgebra R n)
    (M := V)).exists_fg_forall_mem_range_lTensor
  obtain ⟨N, k, h⟩ := exists_le_range_coalgHomDesc_twistedPolynomialCoalgHom R n
    (hP.map (HopfAlgebra.antipode R))
  -- The antipode is an involution, so the coefficients of `V` are antipodes of twisted polynomials.
  have hPle : P ≤ LinearMap.range (Pi.coalgHomDesc fun d : Fin (N + 1) ↦
      twistedPolynomialCoalgHom R n d (-k)).antipodeComp.toLinearMap := fun f hf ↦ by
    obtain ⟨p, hp⟩ := h ⟨f, hf, rfl⟩
    exact ⟨Coop.mk p, (CoalgHom.antipodeComp_apply _ _).trans <|
      (congrArg _ hp).trans (HopfAlgebra.antipode_antipode f)⟩
  obtain ⟨K, ε, hε, hK⟩ := FGComoduleCat.exists_isLeftResolution_biproduct_dualCorestrict _
    (CoalgHom.antipodeComp_injective (Function.Involutive.injective HopfAlgebra.antipode_antipode)
      (coalgHomDesc_twistedPolynomialCoalgHom_injective R n N (-k))) V hV fun v ↦
        TensorProduct.range_map_mono le_rfl (P.range_subtype.trans_le hPle) (hVP v)
  -- By definition, `FGComoduleCat.corestrict` keeps the module and changes the coaction to
  -- `Comodule.Corestrict`. So the terms `(twistedPolynomialCoalgHom R n d (-k)).dualCorestrict` of
  -- `hK` are the duals of the comodules `twistedPolynomialComodule R n d (-k)`.
  exact ⟨N, k, K, ε, hε, hK⟩

end TauCeti.GeneralLinear
