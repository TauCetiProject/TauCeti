/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Specialization
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Grassmannian.Basic
public import TauCeti.Combinatorics.Young.Rect.Partitions
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Nonequivariant circle algebras

Setting the positive equivariant parameters to zero in the two-family Chern presentation
recovers the quotient of symmetric polynomials by the complete symmetric functions above
the rectangle width. The comparison identifies the specified Schur determinants, giving
a rectangular Schur basis over every commutative ring.

The presentation follows H. Wu, *Equivariant colored sl(N)-homology for links*,
arXiv:1002.2662v2, §2.3. The Schur basis uses the algebraic Grassmannian presentation
of W. Fulton, *Young Tableaux*, §9.4, as formalized in
`TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Grassmannian.Basic`.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.CircleAlgebra

variable (R : Type*) [CommRing R] (N a : ℕ)

/-- The circle presentation with every positive equivariant parameter equal to zero. -/
abbrev Nonequivariant := Specialization a (fun _ : Fin N ↦ (0 : R))

private abbrev Grassmannian :=
  symmetricSubalgebra (Fin a) R ⧸ grassmannianIdeal a (N - a) R

private def grassmannianProjection : symmetricSubalgebra (Fin a) R →ₐ[R]
    Grassmannian R N a := Ideal.Quotient.mkₐ R _

private theorem grassmannian_factorization :
    chernPolynomial (fun i : Fin a ↦
      grassmannianProjection R N a (symmetricEsymm (Fin a) R (i.val + 1))) *
    chernPolynomial (fun j : Fin (N - a) ↦ (-1 : Grassmannian R N a) ^ (j.val + 1) *
      grassmannianProjection R N a (symmetricHsymm (Fin a) R (j.val + 1))) = 1 := by
  have ht : (chernPolynomial (fun j : Fin (N - a) ↦
        (-1 : Grassmannian R N a) ^ (j.val + 1) *
          grassmannianProjection R N a (symmetricHsymm (Fin a) R (j.val + 1))) :
        PowerSeries (Grassmannian R N a)) =
      PowerSeries.mk (fun n ↦ (-1 : Grassmannian R N a) ^ n *
        grassmannianProjection R N a (symmetricHsymm (Fin a) R n)) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      have h0 : symmetricHsymm (Fin a) R 0 = 1 :=
        Subtype.ext ((coe_symmetricHsymm 0).trans (hsymm_zero _ _))
      simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe, chernPolynomial_coeff_zero,
        pow_zero, h0, map_one, one_mul]
    | succ n =>
      by_cases hn : n < N - a
      · simpa only [PowerSeries.coeff_mk, Polynomial.coeff_coe] using
          chernPolynomial_coeff_succ _ ⟨n, hn⟩
      · have hz : grassmannianProjection R N a (symmetricHsymm (Fin a) R (n + 1)) = 0 := by
          rw [grassmannianProjection, Ideal.Quotient.mkₐ_eq_mk]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (symmetricHsymm_mem_grassmannianIdeal (by omega))
        simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe,
          chernPolynomial_coeff_eq_zero _ (by omega : N - a < n + 1), hz, mul_zero]
  apply Polynomial.coe_injective (Grassmannian R N a)
  rw [Polynomial.coe_mul, Polynomial.coe_one, ht]
  have h := RingHom.chernPolynomial_mul_mk_signed_hsymm
    (R := R) (T := Grassmannian R N a) (a := a)
    (grassmannianProjection R N a).toRingHom
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h

private def fromNonequivariant : Nonequivariant R N a →ₐ[R] Grassmannian R N a :=
  Specialization.lift a (fun _ : Fin N ↦ (0 : R))
    (fun i ↦ grassmannianProjection R N a (symmetricEsymm (Fin a) R (i.val + 1)))
    (fun j ↦ (-1 : Grassmannian R N a) ^ (j.val + 1) *
      grassmannianProjection R N a (symmetricHsymm (Fin a) R (j.val + 1)))
    (fun r ↦ by
      rw [grassmannian_factorization]
      simp only [Polynomial.coeff_one, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        ↓reduceIte, map_zero])

private def symmetricToNonequivariant : symmetricSubalgebra (Fin a) R →ₐ[R]
    Nonequivariant R N a :=
  (aeval (Specialization.c a (fun _ : Fin N ↦ (0 : R)))).comp
    (esymmAlgEquiv (n := a) (Fin a) R (by simp)).symm.toAlgHom

@[simp] private theorem symmetricToNonequivariant_esymm (i : Fin a) :
    symmetricToNonequivariant R N a (symmetricEsymm (Fin a) R (i.val + 1)) =
      Specialization.c a (fun _ : Fin N ↦ (0 : R)) i := by
  have he : symmetricEsymm (Fin a) R (i.val + 1) =
      ⟨esymm (Fin a) R (i.val + 1), esymm_isSymmetric _ _ _⟩ :=
    Subtype.ext (coe_symmetricEsymm (i.val + 1))
  simp only [symmetricToNonequivariant, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    he, esymmAlgEquiv_symm_apply, aeval_X]

private theorem signed_hsymm_series_eq_chern_b (ha : a ≤ N) :
    PowerSeries.mk (fun n ↦ (-1 : Nonequivariant R N a) ^ n *
      symmetricToNonequivariant R N a (symmetricHsymm (Fin a) R n)) =
      chernPolynomial (Specialization.b a (fun _ : Fin N ↦ (0 : R))) := by
  have hu : IsUnit (chernPolynomial (Specialization.c a (fun _ : Fin N ↦ (0 : R))) :
      PowerSeries (Nonequivariant R N a)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  apply hu.mul_left_cancel
  have hi := RingHom.chernPolynomial_mul_mk_signed_hsymm (R := R) (a := a)
    (symmetricToNonequivariant R N a).toRingHom
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    symmetricToNonequivariant_esymm] at hi
  rw [hi, ← Polynomial.coe_mul,
    Specialization.chernPolynomial_c_mul_chernPolynomial_b _ ha]
  simp only [map_zero, chernPolynomial_zero, Polynomial.coe_one]

private theorem symmetricToNonequivariant_hsymm_zero (ha : a ≤ N) {n : ℕ}
    (hn : N - a < n) :
    symmetricToNonequivariant R N a (symmetricHsymm (Fin a) R n) = 0 := by
  have h := congrArg (PowerSeries.coeff n) (signed_hsymm_series_eq_chern_b R N a ha)
  simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe,
    chernPolynomial_coeff_eq_zero _ hn] at h
  exact (isUnit_neg_one.pow n).mul_left_cancel (by simpa using h)

private def toNonequivariant (ha : a ≤ N) : Grassmannian R N a →ₐ[R]
    Nonequivariant R N a :=
  Ideal.Quotient.liftₐ _ (symmetricToNonequivariant R N a) (by
    intro p hp
    apply RingHom.mem_ker.mp
    apply (grassmannianIdeal_le_iff.mpr (fun j ↦ RingHom.mem_ker.mpr
      (symmetricToNonequivariant_hsymm_zero R N a ha (by omega))) :
      grassmannianIdeal a (N - a) R ≤ RingHom.ker
        (symmetricToNonequivariant R N a).toRingHom) hp)

@[simp] private theorem toNonequivariant_mk (ha : a ≤ N)
    (p : symmetricSubalgebra (Fin a) R) :
    toNonequivariant R N a ha (Ideal.Quotient.mk _ p) =
      symmetricToNonequivariant R N a p := by
  rw [toNonequivariant, Ideal.Quotient.liftₐ_apply]
  exact Ideal.Quotient.lift_mk _ _ _

private theorem fromNonequivariant_symmetricTo (p : symmetricSubalgebra (Fin a) R) :
    fromNonequivariant R N a (symmetricToNonequivariant R N a p) =
      grassmannianProjection R N a p := by
  have h : (fromNonequivariant R N a).comp (symmetricToNonequivariant R N a) =
      grassmannianProjection R N a := by
    apply (AlgHom.cancel_right
      (f := (esymmAlgEquiv (n := a) (Fin a) R (by simp)).toAlgHom)
      (esymmAlgEquiv (n := a) (Fin a) R (by simp)).surjective).mp
    ext i
    have hi : esymmAlgHom (Fin a) R a (X i) =
        symmetricEsymm (Fin a) R (i.val + 1) := by
      apply Subtype.ext
      simp [esymmAlgHom_apply, coe_symmetricEsymm]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, esymmAlgEquiv_apply, hi,
      symmetricToNonequivariant_esymm, fromNonequivariant, Specialization.lift_c]
  exact AlgHom.congr_fun h p

namespace Nonequivariant

/-- The zero-parameter Chern presentation is the classical symmetric-polynomial quotient
by `h_{N-a+1}, …, h_N`. The first Chern family maps to the elementary symmetric classes. -/
def grassmannianEquiv (ha : a ≤ N) : Nonequivariant R N a ≃ₐ[R]
    (symmetricSubalgebra (Fin a) R ⧸ grassmannianIdeal a (N - a) R) :=
  AlgEquiv.ofAlgHom (fromNonequivariant R N a) (toNonequivariant R N a ha)
    (by
      apply Ideal.Quotient.algHom_ext
      ext p
      simp only [AlgHom.comp_apply, AlgHom.id_apply, grassmannianProjection,
        Ideal.Quotient.mkₐ_eq_mk, toNonequivariant_mk,
        fromNonequivariant_symmetricTo])
    (by
      apply Specialization.hom_ext
      · intro i
        simp only [AlgHom.comp_apply, AlgHom.id_apply, fromNonequivariant,
          Specialization.lift_c, grassmannianProjection, Ideal.Quotient.mkₐ_eq_mk,
          toNonequivariant_mk, symmetricToNonequivariant_esymm]
      · intro j
        have h := congrArg (PowerSeries.coeff (j.val + 1))
          (signed_hsymm_series_eq_chern_b R N a ha)
        simpa only [AlgHom.comp_apply, AlgHom.id_apply, fromNonequivariant,
          Specialization.lift_b, map_mul, map_pow, map_neg, map_one,
          grassmannianProjection, Ideal.Quotient.mkₐ_eq_mk, toNonequivariant_mk,
          PowerSeries.coeff_mk, Polynomial.coeff_coe, chernPolynomial_coeff_succ] using h)

/-- The comparison sends the first Chern generators to elementary symmetric classes. -/
@[simp] theorem grassmannianEquiv_c (ha : a ≤ N) (i : Fin a) :
    grassmannianEquiv R N a ha (Specialization.c a (fun _ : Fin N ↦ (0 : R)) i) =
      Ideal.Quotient.mk (grassmannianIdeal a (N - a) R)
        (symmetricEsymm (Fin a) R (i.val + 1)) := by
  simp [grassmannianEquiv, fromNonequivariant, grassmannianProjection]

/-- Complementary Chern classes become the signed complete symmetric classes. -/
@[simp] theorem grassmannianEquiv_b (ha : a ≤ N) (j : Fin (N - a)) :
    grassmannianEquiv R N a ha (Specialization.b a (fun _ : Fin N ↦ (0 : R)) j) =
      (-1 : symmetricSubalgebra (Fin a) R ⧸ grassmannianIdeal a (N - a) R) ^ (j.val + 1) *
        Ideal.Quotient.mk (grassmannianIdeal a (N - a) R)
          (symmetricHsymm (Fin a) R (j.val + 1)) := by
  simp [grassmannianEquiv, fromNonequivariant, grassmannianProjection]

/-- On a symmetric polynomial, the inverse comparison substitutes the first Chern family
in its elementary-symmetric coordinates. -/
@[simp] theorem grassmannianEquiv_symm_mk (ha : a ≤ N)
    (p : symmetricSubalgebra (Fin a) R) :
    (grassmannianEquiv R N a ha).symm (Ideal.Quotient.mk _ p) =
      aeval (Specialization.c a (fun _ : Fin N ↦ (0 : R)))
        ((esymmAlgEquiv (n := a) (Fin a) R (by simp)).symm p) := by
  simp only [grassmannianEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply,
    toNonequivariant_mk, symmetricToNonequivariant, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom]

/-- The presentation comparison identifies the prescribed Chern determinant with the
classical Schur class. Only the diagram's width bound is needed. -/
@[simp] theorem grassmannianEquiv_schur (ha : a ≤ N) (μ : YoungDiagram)
    (hμ : μ.rowLen 0 ≤ N - a) :
    grassmannianEquiv R N a ha (Specialization.schur a (fun _ : Fin N ↦ (0 : R)) μ) =
      Ideal.Quotient.mk (grassmannianIdeal a (N - a) R) (symmetricDiagramSchurPoly a R μ) := by
  let v : Fin a ⊕ Fin (N - a) → symmetricSubalgebra (Fin a) R :=
    Sum.elim (fun i ↦ symmetricEsymm (Fin a) R (i.val + 1)) (fun _ ↦ 0)
  have hs : aeval v (circleSchurPolynomial R N a μ) = symmetricDiagramSchurPoly a R μ := by
    apply Subtype.ext
    rw [← Subalgebra.mvPolynomial_aeval_coe, coe_symmetricDiagramSchurPoly]
    have hv : (fun i ↦ (v i : MvPolynomial (Fin a) R)) =
        Sum.elim (fun i : Fin a ↦ esymm (Fin a) R (i.val + 1)) (fun _ ↦ 0) := by
      funext i
      cases i <;> simp [v]
    rw [hv]
    exact aeval_circleSchurPolynomial N a μ hμ (fun _ ↦ 0)
  have hc := MvPolynomial.comp_aeval_apply (R := R)
    (S₁ := symmetricSubalgebra (Fin a) R) (B := Grassmannian R N a)
    v (grassmannianProjection R N a) (circleSchurPolynomial R N a μ)
  have hm := hc.symm.trans (congrArg (grassmannianProjection R N a) hs)
  rw [grassmannianEquiv, AlgEquiv.ofAlgHom_apply, fromNonequivariant,
    Specialization.schur_eq_mk, Specialization.lift_mk]
  rw [circleSchurPolynomial_eq_rename, aeval_rename] at hm ⊢
  simpa only [v, Function.comp_def, Sum.elim_inl, grassmannianProjection,
    Ideal.Quotient.mkₐ_eq_mk] using hm

/-- The rectangular Schur determinants form a basis of the zero-parameter circle algebra
for every commutative coefficient ring. -/
def schurBasis (ha : a ≤ N) :
    Module.Basis (Set.Iic (YoungDiagram.rect a (N - a))) R
      (Nonequivariant R N a) :=
  (grassmannianSchurBasis a (N - a) R).map (grassmannianEquiv R N a ha).symm.toLinearEquiv

/-- The basis vectors are the specified circle Schur classes, without rescaling. -/
@[simp] theorem schurBasis_apply (ha : a ≤ N)
    (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    schurBasis R N a ha μ = Specialization.schur a (fun _ : Fin N ↦ (0 : R)) μ := by
  rw [schurBasis, Module.Basis.map_apply, grassmannianSchurBasis_apply,
    AlgEquiv.coe_toLinearEquiv]
  exact (grassmannianEquiv R N a ha).symm_apply_eq.mpr
    (grassmannianEquiv_schur R N a ha μ (YoungDiagram.le_rect_iff.mp μ.property).2).symm

/-- The nonequivariant circle algebra is free over its coefficient ring. -/
instance [ha : Fact (a ≤ N)] : Module.Free R (Nonequivariant R N a) :=
  .of_basis (schurBasis R N a ha.out)

/-- The nonequivariant circle algebra is finitely generated over its coefficient ring. -/
instance [ha : Fact (a ≤ N)] : Module.Finite R (Nonequivariant R N a) :=
  .of_basis (schurBasis R N a ha.out)

/-- Its module rank is the binomial coefficient counting diagrams in the rectangle. -/
theorem finrank [Nontrivial R] (ha : a ≤ N) :
    Module.finrank R (Nonequivariant R N a) = N.choose a := by
  rw [Module.finrank_eq_card_basis (schurBasis R N a ha), ← Nat.card_eq_fintype_card]
  have hc := YoungDiagram.natCard_le_rect a (N - a)
  simpa only [Nat.add_sub_of_le ha] using hc

end Nonequivariant

end TauCeti.CircleAlgebra
