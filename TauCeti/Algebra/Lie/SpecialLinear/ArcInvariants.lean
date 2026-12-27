/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.Algebra.Lie.SpecialLinear.CompanionSlice
public import TauCeti.RingTheory.JetAlgebra.Grading
public import TauCeti.RingTheory.JetAlgebra.Slice
public import TauCeti.Algebra.Lie.GeneralLinear.Finrank
public import TauCeti.RingTheory.PowerSeries.EulerTransform
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries
import TauCeti.RingTheory.GradedAlgebra.Subalgebra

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

For the weight grading of the arc algebra (`TauCeti.ArcAlgebra.weightGrading`), in which the jet
coordinate `x⁽ᵏ⁾` of a linear function has weight `k + 1`, the generator `P_(i,k)` has weight
`m + 1 - i + k`, since `Pᵢ` is homogeneous of degree `m + 1 - i`. So the invariants are a graded
polynomial algebra, and their character is the product
`∏_(i < m) ∏_(k ≥ 0) (1 - q ^ (m + 1 - i + k))⁻¹`: for `sl₂` it is `∏_(k ≥ 0) (1 - q ^ (k + 2))⁻¹`,
and for `sl₃`, with generators of degrees `2` and `3`, its coefficient of `q ^ 4` is `3`, from
`P_(1,2)`, `P_(1,0) ^ 2` and `P_(0,1)`.

## Main definitions

* `TauCeti.slCurrentInvariantsEquiv`: the invariants of `sl_n⟦u⟧` in the arc algebra of `S(sl_n)`
  are a polynomial ring.

## Main results

* `TauCeti.currentInvariants_sl_eq_adjoin`, `TauCeti.algebraicIndependent_jetCoord_charpoly_coeff`:
  the jet coordinates of the coefficients of the characteristic polynomial generate the invariants
  on arcs, and are algebraically independent.
* `TauCeti.finrank_currentInvariants_sl_inf_weightGrading`,
  `TauCeti.hasProd_finrank_currentInvariants_sl_inf_weightGrading`: the ranks of the weight
  pieces of the invariants, and their generating series, the character of the invariants.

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

/-! ### The character of the invariants -/

omit [Invertible (Fintype.card (Fin (m + 1)) : R)] [HasUniqueDiv R] in
variable {R} in
/-- **The weights of the generators.** For `i + j = card n`, the `k`-th jet coordinate of the
coefficient of `X ^ i` in the characteristic polynomial of the generic trace-zero matrix has weight
`j + k` in the weight grading of the arc algebra. -/
theorem jetCoord_charpoly_coeff_genericSlMatrix_mem_weightGrading {n : Type*} [Fintype n]
    [DecidableEq n] [Invertible (Fintype.card n : R)] {i j : ℕ} (h : i + j = Fintype.card n)
    (k : ℕ) : jetCoord R ⊤ ((genericSlMatrix R n).charpoly.coeff i) k ∈
      weightGrading R (sl n R) (j + k) :=
  jetCoord_mem_weightGrading (charpoly_coeff_genericSlMatrix_mem_pow h) k

/-- The invariants of `sl_(m+1)⟦u⟧` on arcs are a homogeneous subalgebra for the weight grading:
they are generated by the homogeneous elements `P_(i,k)`. -/
theorem isHomogeneous_currentInvariants_sl :
    DirectSum.SetLike.IsHomogeneous (weightGrading R (sl (Fin (m + 1)) R))
      (currentInvariants adDer) := by
  rw [currentInvariants_sl_eq_adjoin]
  refine Algebra.isHomogeneous_adjoin fun _ ⟨p, hp⟩ ↦ hp ▸
    ⟨_, jetCoord_charpoly_coeff_genericSlMatrix_mem_weightGrading (j := m + 1 - p.1) ?_ p.2⟩
  have := p.1.isLt
  simp only [Fintype.card_fin]
  omega

/-- **The dimensions of the invariants of `sl_(m+1)⟦u⟧` on arcs.** The rank of the invariants of
weight `n` is the number of monomials of weight `n` in the generators `P_(i,k)`, for `i < m` and
`k ≥ 0`, where `P_(i,k)` has weight `m + 1 - i + k`. -/
theorem finrank_currentInvariants_sl_inf_weightGrading [Nontrivial R] (n : ℕ) :
    Module.finrank R ↥(Subalgebra.toSubmodule (currentInvariants adDer) ⊓
        weightGrading R (sl (Fin (m + 1)) R) n) =
      Nat.card {e : Fin m × ℕ →₀ ℕ //
        Finsupp.weight (fun p : Fin m × ℕ ↦ m + 1 - p.1 + p.2) e = n} := by
  let _ := Subalgebra.gradedAlgebra (isHomogeneous_currentInvariants_sl R m)
  let f : Fin m × ℕ → currentInvariants adDer := fun p ↦ slCurrentInvariantsEquiv R m (.X p)
  have hf : MvPolynomial.aeval f = (slCurrentInvariantsEquiv R m).toAlgHom :=
    MvPolynomial.algHom_ext fun p ↦ by simp [f]
  rw [← Subalgebra.finrank_grading]
  have hbij : Function.Bijective (MvPolynomial.aeval (R := R) f) := by
    rw [hf]
    exact (slCurrentInvariantsEquiv R m).bijective
  refine GradedAlgebra.finrank_eq_natCard_weight _ (fun p ↦ ?_) hbij n
  rw [Subalgebra.mem_grading_iff, coe_slCurrentInvariantsEquiv_X]
  refine jetCoord_charpoly_coeff_genericSlMatrix_mem_weightGrading ?_ p.2
  have := p.1.isLt
  simp only [Fintype.card_fin]
  omega

open scoped PowerSeries.WithPiTopology in
/-- **The character of the invariants of `sl_(m+1)⟦u⟧` on arcs.** The generating series of the ranks
of the weight pieces of the invariants is the convergent product
`∏_(i < m) ∏_(k ≥ 0) (1 - q ^ (m + 1 - i + k))⁻¹`, with coefficients cast into any commutative
topological ring `S`. The coefficients of the characteristic polynomial have the degrees
`2, …, m + 1`, the exponents of `sl_(m+1)` plus one, so this is
`∏ᵢ ∏_(k ≥ 0) (1 - q ^ (dᵢ + 1 + k))⁻¹` for the exponents `dᵢ = 1, …, m`. -/
theorem hasProd_finrank_currentInvariants_sl_inf_weightGrading [Nontrivial R] (S : Type*)
    [CommRing S] [TopologicalSpace S] :
    HasProd (fun p : Fin m × ℕ ↦
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ (m + 1 - p.1 + p.2) : PowerSeries S) 1)
      (PowerSeries.mk fun n ↦ (Module.finrank R ↥(Subalgebra.toSubmodule (currentInvariants adDer) ⊓
        weightGrading R (sl (Fin (m + 1)) R) n) : S)) := by
  simp_rw [finrank_currentInvariants_sl_inf_weightGrading]
  refine PowerSeries.hasProd_invOfUnit_one_sub_X_pow_natCard_weight
    (fun p ↦ by have := p.1.isLt; omega) fun n ↦ ?_
  refine (Set.finite_univ.prod (Set.finite_le_nat n)).subset fun p hp ↦ ⟨trivial, ?_⟩
  simp only [Set.mem_ofPred_eq] at hp ⊢
  omega

end TauCeti
