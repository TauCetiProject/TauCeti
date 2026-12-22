/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Schur
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum

/-!
# A faithful root realization of the equivariant circle algebra

The two Chern families of the circle algebra can be split into two disjoint alphabets
of independent roots. The map `rootMap` sends each Chern class to the corresponding
elementary symmetric polynomial and is injective over every commutative base ring.
The equivariant parameters become the elementary symmetric polynomials of the combined
alphabet. In particular their action on the circle algebra is faithful.

The specified circle Schur classes become ordinary Schur polynomials in the first
alphabet. Thus equalities in the Chern presentation can be tested in a polynomial ring
of independent roots, without specializing roots to equal scalar values or passing to
a field. This is the splitting-principle model for the integral equivariant
Grassmannian presentation used by H. Wu, *Equivariant colored sl(N)-homology for links*,
arXiv:1002.2662v2, §2.3. The injection reuses the fundamental theorem of symmetric
polynomials separately in each alphabet; no Schur-basis or flatness assertion is assumed.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.CircleAlgebra

variable (R : Type*) [CommRing R] (N a : ℕ)

/-- Split both Chern families into independent roots in disjoint alphabets. -/
def rootMap : CircleAlgebra R N a →ₐ[R] MvPolynomial (Fin a ⊕ Fin (N - a)) R :=
  (aeval (Sum.elim
    (fun i : Fin a ↦ rename Sum.inl (esymm (Fin a) R (i.val + 1)))
    (fun j : Fin (N - a) ↦ rename Sum.inr (esymm (Fin (N - a)) R (j.val + 1))))).comp
    (polynomialEquiv R N a).toAlgHom

/-- The first Chern family is elementary symmetric in the first root alphabet. -/
@[simp] theorem rootMap_c (i : Fin a) :
    rootMap R N a (c i) = rename Sum.inl (esymm (Fin a) R (i.val + 1)) := by
  simp [rootMap]

/-- The complementary Chern family is elementary symmetric in the second root alphabet. -/
@[simp] theorem rootMap_b (j : Fin (N - a)) :
    rootMap R N a (b j) = rename Sum.inr (esymm (Fin (N - a)) R (j.val + 1)) := by
  simp [rootMap]

/-- Splitting both Chern families is faithful over an arbitrary commutative ring. -/
theorem rootMap_injective : Function.Injective (rootMap R N a) :=
  (algebraicIndependent_iff_injective_aeval.mp
    (algebraicIndependent_esymm_sum_type R (by simp) (by simp))).comp
      (polynomialEquiv R N a).injective

/-- Each equivariant parameter becomes the elementary symmetric polynomial in all roots. -/
@[simp] theorem rootMap_e (r : Fin N) :
    rootMap R N a (e r) = esymm (Fin a ⊕ Fin (N - a)) R (r.val + 1) := by
  have hcoeff {k : ℕ} (f : Fin k → Fin a ⊕ Fin (N - a)) (n : ℕ) :
      (chernPolynomial (fun i : Fin k ↦ rename f (esymm (Fin k) R (i.val + 1)))).coeff n =
        rename f (esymm (Fin k) R n) := by
    have h := congrArg (fun p : Polynomial (MvPolynomial (Fin a ⊕ Fin (N - a)) R) ↦
      p.coeff n) ((rename f).toRingHom.map_chernPolynomial
        (fun i : Fin k ↦ esymm (Fin k) R (i.val + 1)))
    simp only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h
    rw [← h]
    congr 1
    simpa only [elementaryCoefficient_of_nonneg _ (Int.natCast_nonneg n),
      Int.toNat_natCast, esymmInt_natCast] using
        (elementaryCoefficient_esymm (R := R) k (n : ℤ))
  have h := (rootMap R N a).toRingHom.map_coeff_mul_chernPolynomial
    (c (R := R) (N := N) (a := a)) b (r.val + 1)
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rootMap_c, rootMap_b] at h
  rw [← coeff_mul_chernPolynomial r, h, Polynomial.coeff_mul, esymm_sum_type]
  simp only [hcoeff]

/-- Arbitrary equivariant coefficient polynomials are evaluated at the elementary
symmetric polynomials of the combined root alphabet. -/
-- Rewrite the coefficient action before simplifying the quotient algebra map.
@[simp↓] theorem rootMap_algebraMap (p : MvPolynomial (Fin N) R) :
    rootMap R N a (algebraMap (MvPolynomial (Fin N) R) (CircleAlgebra R N a) p) =
      aeval (fun r : Fin N ↦ esymm (Fin a ⊕ Fin (N - a)) R (r.val + 1)) p := by
  have h : (rootMap R N a).comp
      (IsScalarTower.toAlgHom R (MvPolynomial (Fin N) R) (CircleAlgebra R N a)) =
      aeval (fun r : Fin N ↦ esymm (Fin a ⊕ Fin (N - a)) R (r.val + 1)) := by
    ext r
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ← e_def,
      rootMap_e, aeval_X]
  exact AlgHom.congr_fun h p

/-- No nonzero polynomial in the equivariant parameters becomes zero in the universal
circle algebra. This also holds outside the intended label range. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin N) R) (CircleAlgebra R N a)) := by
  have hi := algebraicIndependent_iff_injective_aeval.mp
    (algebraicIndependent_esymm R (σ := Fin a ⊕ Fin (N - a))
      (n := N) (by simp; omega))
  intro p q hpq
  apply hi
  simpa only [rootMap_algebraMap] using congrArg (rootMap R N a) hpq

/-- The equivariant coefficient ring acts faithfully on the universal circle algebra. -/
instance : FaithfulSMul (MvPolynomial (Fin N) R) (CircleAlgebra R N a) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap_injective R N a)

/-- Circle Schur classes become the ordinary Schur polynomials in the first root alphabet.
Only the width bound needed for the Jacobi–Trudi determinant is required. -/
@[simp] theorem rootMap_schur (μ : YoungDiagram) (hμ : μ.rowLen 0 ≤ N - a) :
    rootMap R N a (schur R N a μ) = rename Sum.inl (diagramSchurPoly a R μ) := by
  have h : (aeval (R := R) (Sum.elim
      (fun i : Fin a ↦ rename Sum.inl (esymm (Fin a) R (i.val + 1)))
      (fun j : Fin (N - a) ↦ rename Sum.inr (esymm (Fin (N - a)) R (j.val + 1))))).comp
        (rename (Sum.inl : Fin a → Fin a ⊕ Fin (N - a))) =
      (rename Sum.inl).comp (aeval (fun i : Fin a ↦ esymm (Fin a) R (i.val + 1))) := by
    ext i
    simp
  simp only [rootMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, polynomialEquiv_schur]
  rw [circleSchurPolynomial_eq_rename,
    ← AlgHom.comp_apply, h, AlgHom.comp_apply]
  congr 1
  simpa only [circleSchurPolynomial_eq_rename, aeval_rename, Function.comp_def,
    Sum.elim_inl] using aeval_circleSchurPolynomial (R := R) N a μ hμ (fun _ ↦ 0)

end TauCeti.CircleAlgebra
