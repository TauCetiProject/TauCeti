/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.Algebra.Lie.SpecialLinear.CompanionSlice
public import TauCeti.RingTheory.JetAlgebra.Slice
import TauCeti.Algebra.Lie.GeneralLinear.Finrank

/-!
# Invariants of `sl_n⟦u⟧` on arcs

The symmetric algebra `S(sl_n)` is the algebra of polynomial functions on the dual of `sl_n`, and
its arc algebra is the algebra of functions on `sl_n*⟦u⟧`, on which the formal currents `sl_n⟦u⟧`
act. For `sl_n` over `ℂ` this algebra with its action is also the associated graded of the vacuum
module of the affine Kac–Moody algebra. We prove the type `A` case of the affine invariant theorem:
if `R` is a commutative ring in which `n = m + 1` is invertible and division by positive integers
is unique, then the invariants are the polynomial ring on the coefficients `P_(i,k)`, for `i < m`
and `k ≥ 0`, of the power series `Pᵢ(A(u))`, where `P₀, …, P_(m-1)` are the coefficients of the
characteristic polynomial.

To state it, identify `sl_n` with its dual by the trace form. The coordinate functions then form a
trace-zero matrix `TauCeti.genericSlMatrix` with entries in `S(sl_n)`, and the `Pᵢ` are the
coefficients of its characteristic polynomial. The proof applies the transversal slice criterion of
`TauCeti.RingTheory.JetAlgebra.Slice` to the companion matrices with trace zero, see
`TauCeti.Algebra.Lie.SpecialLinear.CompanionSlice`.

## Main definitions

* `TauCeti.slCurrentInvariantsEquiv`: the invariants of `sl_n⟦u⟧` in the arc algebra of `S(sl_n)`
  are a polynomial ring.

## Main results

* `TauCeti.currentInvariants_sl_eq_adjoin`, `TauCeti.algebraicIndependent_jetCoord_charpoly_coeff`:
  the jet coordinates of the coefficients of the characteristic polynomial generate the invariants
  on arcs, and are algebraically independent.

## References

* M. Raïs and P. Tauvel, *Indice et polynômes invariants pour certaines algèbres de Lie*,
  J. reine angew. Math. 425 (1992), 123–140.
* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge University Press, 2007,
  Chapter 3.
-/

public section

noncomputable section

open LieAlgebra.SpecialLinear

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

open ArcAlgebra HasseSchmidtAlgebra

variable (R : Type*) [CommRing R] (m : ℕ) [Invertible (Fintype.card (Fin (m + 1)) : R)]

local notation "adDer" =>
  SymmetricAlgebra.lieModuleDerivation R (sl (Fin (m + 1)) R) (sl (Fin (m + 1)) R)

private theorem isGenericallyTransversal_slCompanionSlice :
    IsGenericallyTransversal adDer (slCompanionSlice R m) :=
  .of_forall_mem fun _ ↦ sliceTangentSpan_slCompanionSlice_eq_top R m ▸ Submodule.mem_top

private theorem lieModuleDerivation_charpoly_coeff_genericSlMatrix (x : sl (Fin (m + 1)) R)
    (i : Fin m) : adDer x ((genericSlMatrix R (Fin (m + 1))).charpoly.coeff i) = 0 :=
  SymmetricAlgebra.mem_lieInvariants.1 (charpoly_coeff_genericSlMatrix_mem_lieInvariants i) x

/-- **The generators of the invariants of `sl_(m+1)⟦u⟧` on arcs are free**: the jet coordinates of
the coefficients of the characteristic polynomial are algebraically independent. -/
theorem algebraicIndependent_jetCoord_charpoly_coeff :
    AlgebraicIndependent R fun p : Fin m × ℕ ↦
      jetCoord R ⊤ ((genericSlMatrix R (Fin (m + 1))).charpoly.coeff p.1) p.2 :=
  algebraicIndependent_jetCoord (P := fun i : Fin m ↦ (genericSlMatrix R _).charpoly.coeff i)
    (bijective_slCompanionSlice_comp_aeval_charpoly_coeff R m)

variable [HasUniqueDiv R]

/-- **The invariants of `sl_(m+1)⟦u⟧` on arcs**: the polynomial ring on `Fin m × ℕ` is isomorphic to
the invariants of the formal currents of `sl_(m+1)` in the arc algebra of `S(sl_(m+1))`, the
variable `X (i, k)` corresponding to the `k`-th jet coordinate of the `i`-th coefficient of the
characteristic polynomial. -/
def slCurrentInvariantsEquiv : MvPolynomial (Fin m × ℕ) R ≃ₐ[R] currentInvariants adDer :=
  mvPolynomialEquivCurrentInvariants
    (fun i : Fin m ↦ (genericSlMatrix R (Fin (m + 1))).charpoly.coeff i)
    (isGenericallyTransversal_slCompanionSlice R m)
    (lieModuleDerivation_charpoly_coeff_genericSlMatrix R m)
    (bijective_slCompanionSlice_comp_aeval_charpoly_coeff R m)

/-- As a map to the arc algebra, `TauCeti.slCurrentInvariantsEquiv` evaluates polynomials at the jet
coordinates of the coefficients of the characteristic polynomial. -/
theorem coe_slCurrentInvariantsEquiv_apply (P : MvPolynomial (Fin m × ℕ) R) :
    (slCurrentInvariantsEquiv R m P : ArcAlgebra R (SymmetricAlgebra R (sl (Fin (m + 1)) R))) =
      MvPolynomial.aeval (fun p : Fin m × ℕ ↦
        jetCoord R ⊤ ((genericSlMatrix R (Fin (m + 1))).charpoly.coeff p.1) p.2) P :=
  coe_mvPolynomialEquivCurrentInvariants_apply ..

@[simp]
theorem coe_slCurrentInvariantsEquiv_X (p : Fin m × ℕ) :
    (slCurrentInvariantsEquiv R m (.X p) : ArcAlgebra R (SymmetricAlgebra R (sl (Fin (m + 1)) R))) =
      jetCoord R ⊤ ((genericSlMatrix R (Fin (m + 1))).charpoly.coeff p.1) p.2 :=
  coe_mvPolynomialEquivCurrentInvariants_X ..

/-- **Generators of the invariants of `sl_(m+1)⟦u⟧` on arcs**: they are generated by the jet
coordinates of the coefficients of the characteristic polynomial. -/
theorem currentInvariants_sl_eq_adjoin : currentInvariants adDer =
    Algebra.adjoin R (Set.range fun p : Fin m × ℕ ↦
      jetCoord R ⊤ ((genericSlMatrix R (Fin (m + 1))).charpoly.coeff p.1) p.2) :=
  currentInvariants_eq_adjoin (P := fun i : Fin m ↦ (genericSlMatrix R _).charpoly.coeff i)
    (isGenericallyTransversal_slCompanionSlice R m)
    (lieModuleDerivation_charpoly_coeff_genericSlMatrix R m)
    (bijective_slCompanionSlice_comp_aeval_charpoly_coeff R m).surjective

end TauCeti
