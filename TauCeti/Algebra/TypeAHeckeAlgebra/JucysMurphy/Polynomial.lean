/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Finite
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.StandardTableau.Content
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.Minpoly.Field

/-!
# An integral content polynomial for Jucys–Murphy elements

For a label `i`, take the distinct integer contents of its cells in all standard tableaux
on `n` boxes. The product of `X - q^(2c)` over these contents annihilates `J_i` over every
commutative coefficient ring and every unit parameter. Distinct integer contents contribute
separate factors even when their eigenvalues coincide after specialization.

This gives a polynomial constraint on the Jucys–Murphy action at singular parameters without
extending generic spectral projections through their vanishing denominators. The proof uses
the existing split seminormal representation over the fraction field of the universal Laurent
ring, then injectivity of PBW coefficient change and specialization. Consequently, every
eigenvalue in an arbitrary representation over a field is a tableau content value, also at
singular parameters.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Polynomial YoungTableau

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The content polynomial of `J_i`. Its factors are indexed by distinct integer contents,
not by their possibly coincident values in the coefficient ring. -/
noncomputable def jucysMurphyContentPolynomial (q : Rˣ) (i : Fin n) : R[X] := by
  classical
  exact ∏ c ∈ Finset.univ.image (fun t : Σ μ : n.Partition,
      StandardYoungTableau (YoungDiagram.ofPartition μ) =>
      labelContent t.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)),
    (X - C ((q ^ (2 * c) : Rˣ) : R))

open scoped Classical in
/-- The product formula for the content polynomial, indexed by distinct integer contents. -/
theorem jucysMurphyContentPolynomial_eq_prod (q : Rˣ) (i : Fin n) :
    jucysMurphyContentPolynomial q i =
      ∏ c ∈ Finset.univ.image (fun t : Σ μ : n.Partition,
        StandardYoungTableau (YoungDiagram.ofPartition μ) =>
        labelContent t.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)),
      (X - C ((q ^ (2 * c) : Rˣ) : R)) := (rfl)

/-- The content polynomial is monic, including after specialization to a singular parameter. -/
@[simp]
theorem monic_jucysMurphyContentPolynomial (q : Rˣ) (i : Fin n) :
    (jucysMurphyContentPolynomial q i).Monic := by
  classical
  exact monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

/-- Coefficient change preserves the content polynomial with all of its integer-content
factors; colliding eigenvalues do not discard factors. -/
@[simp]
theorem map_jucysMurphyContentPolynomial {S : Type*} [CommRing S]
    (f : R →+* S) (q : Rˣ) (i : Fin n) :
    (jucysMurphyContentPolynomial q i).map f =
      jucysMurphyContentPolynomial (Units.map f q) i := by
  classical
  simp [jucysMurphyContentPolynomial, Polynomial.map_prod, ← map_zpow]

/-- Over a domain, the roots of the content polynomial are exactly the tableau content
values. This also describes collisions of distinct integer contents. -/
@[simp]
theorem eval_jucysMurphyContentPolynomial_eq_zero_iff [IsDomain R]
    (q : Rˣ) (i : Fin n) (r : R) :
    (jucysMurphyContentPolynomial q i).eval r = 0 ↔
      ∃ (μ : n.Partition) (t : StandardYoungTableau (YoungDiagram.ofPartition μ)),
        r = ((q ^ (2 * labelContent t.toTableau
          (Fin.cast (YoungDiagram.card_ofPartition μ).symm i)) : Rˣ) : R) := by
  classical
  simp [jucysMurphyContentPolynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

private theorem aeval_jucysMurphyContentPolynomial_of_separated {K : Type*} [Field K]
    (q : Kˣ) (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (i : Fin n) :
    aeval (jucysMurphy q i) (jucysMurphyContentPolynomial q i) = 0 := by
  classical
  apply (seminormalPiEquiv hn).injective
  rw [map_zero, ← aeval_algHom_apply]
  ext μ s t
  have hdiag := aeval_algHom_apply (Matrix.diagonalAlgHom K)
    (fun t : StandardYoungTableau (YoungDiagram.ofPartition μ) =>
      ((q ^ (2 * labelContent t.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition μ).symm i)) : Kˣ) : K))
    (jucysMurphyContentPolynomial q i)
  have hμ := aeval_algHom_apply
    (Pi.evalAlgHom K (fun μ : n.Partition => Matrix
      (StandardYoungTableau (YoungDiagram.ofPartition μ))
      (StandardYoungTableau (YoungDiagram.ofPartition μ)) K) μ)
    (seminormalPiEquiv hn (jucysMurphy q i)) (jucysMurphyContentPolynomial q i)
  simp only [Pi.evalAlgHom_apply] at hμ
  simp only [Matrix.diagonalAlgHom_apply] at hdiag
  rw [seminormalPiEquiv_jucysMurphy, hdiag] at hμ
  have hzero : (aeval (fun t : StandardYoungTableau (YoungDiagram.ofPartition μ) =>
      ((q ^ (2 * labelContent t.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition μ).symm i)) : Kˣ) : K))
      (jucysMurphyContentPolynomial q i)) = 0 := by
    funext t
    rw [aeval_pi]
    exact (eval_jucysMurphyContentPolynomial_eq_zero_iff q i _).mpr ⟨μ, t, rfl⟩
  simp only [hzero, Pi.zero_def, Matrix.diagonal_zero] at hμ
  exact congrFun (congrFun hμ.symm s) t

private theorem generic_quantumIntegers_ne_zero (d : ℕ) (hd : 0 < d) :
    additiveContent
      (((Units.map
        (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))).toMonoidHom
        (LaurentPolynomial.genericUnit ℤ) : (FractionRing (LaurentPolynomial ℤ))ˣ) :
          FractionRing (LaurentPolynomial ℤ)) ^ 2) d ≠ 0 := by
  let A := LaurentPolynomial ℤ
  let F := FractionRing A
  let u := LaurentPolynomial.genericUnit ℤ
  let v := Units.map (algebraMap A F).toMonoidHom u
  intro hz
  have heq := sub_one_mul_additiveContent (pow_ne_zero 2 v.ne_zero) (d : ℤ)
  rw [hz, mul_zero, zpow_natCast, ← pow_mul] at heq
  have heq' : (v : F) ^ (2 * d) = 1 := sub_eq_zero.mp heq.symm
  have hpow : (algebraMap A F) (LaurentPolynomial.T ((2 * d : ℕ) : ℤ)) = (v : F) ^ (2 * d) := by
    have hv : (v : F) = (algebraMap A F) (LaurentPolynomial.T 1) := by simp [v, u]
    rw [hv, ← map_pow]
    exact congrArg (algebraMap A F) (by rw [LaurentPolynomial.T_pow, mul_one])
  have hne := LaurentPolynomial.T_sub_T_ne_zero (R := ℤ) (m := (2 * d : ℕ))
    (n := 0) (by omega)
  apply hne
  apply IsFractionRing.injective A F
  rw [map_sub, hpow, LaurentPolynomial.T_zero, map_one, heq', sub_self, map_zero]

private theorem aeval_jucysMurphyContentPolynomial_generic (i : Fin n) :
    aeval (jucysMurphy (LaurentPolynomial.genericUnit ℤ) i)
      (jucysMurphyContentPolynomial (LaurentPolynomial.genericUnit ℤ) i) = 0 := by
  let A := LaurentPolynomial ℤ
  let F := FractionRing A
  let u := LaurentPolynomial.genericUnit ℤ
  let v := Units.map (algebraMap A F).toMonoidHom u
  have hv : algebraMap A F (u : A) = (v : F) := rfl
  apply map_injective hv (IsFractionRing.injective A F)
  rw [map_zero]
  have ht := map_aeval_eq_aeval_map (φ := algebraMap A F)
    (ψ := (map n hv).toRingHom) (by
      apply RingHom.ext
      intro a
      exact ((map n hv).commutes a).symm)
    (jucysMurphyContentPolynomial u i) (jucysMurphy u i)
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at ht
  rw [map_jucysMurphy, map_jucysMurphyContentPolynomial] at ht
  exact ht.trans (aeval_jucysMurphyContentPolynomial_of_separated v
    (fun d hd _ => generic_quantumIntegers_ne_zero d hd) i)

/-- The content polynomial annihilates the actual Jucys–Murphy element over every
commutative ring and unit parameter. No semisimplicity or separated-root assumption is needed. -/
@[simp]
theorem aeval_jucysMurphyContentPolynomial (q : Rˣ) (i : Fin n) :
    aeval (jucysMurphy q i) (jucysMurphyContentPolynomial q i) = 0 := by
  let A := LaurentPolynomial ℤ
  let u := LaurentPolynomial.genericUnit ℤ
  let f : A →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) q
  let : Algebra A R := f.toAlgebra
  have hu : Units.map f u = q := by
    apply Units.ext
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, u, LaurentPolynomial.genericUnit_val,
      f, zpow_one] using LaurentPolynomial.eval₂_T (Int.castRingHom R) q 1
  have hv : algebraMap A R (u : A) = (q : R) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact congrArg Units.val hu
  have h := congrArg (map n hv) (aeval_jucysMurphyContentPolynomial_generic i)
  have ht := map_aeval_eq_aeval_map (φ := algebraMap A R)
    (ψ := (map n hv).toRingHom) (by
      apply RingHom.ext
      intro a
      exact ((map n hv).commutes a).symm)
    (jucysMurphyContentPolynomial u i) (jucysMurphy u i)
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at ht
  rw [map_jucysMurphy, map_jucysMurphyContentPolynomial,
    RingHom.algebraMap_toAlgebra, hu] at ht
  exact ht.symm.trans (h.trans (map_zero _))

/-- Every eigenvalue of `J_i` in any Hecke representation is a tableau content value,
including in modular characteristic and at roots of unity. No finite-dimensionality or
semisimplicity hypothesis on the representation is needed. -/
theorem exists_tableau_of_hasEigenvalue_jucysMurphy {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {q : Kˣ} {i : Fin n} {r : K}
    {ρ : TypeAHeckeAlgebra K q n →ₐ[K] Module.End K V}
    (hr : (ρ (jucysMurphy q i)).HasEigenvalue r) :
    ∃ (μ : n.Partition) (t : StandardYoungTableau (YoungDiagram.ofPartition μ)),
      r = ((q ^ (2 * labelContent t.toTableau
        (Fin.cast (YoungDiagram.card_ofPartition μ).symm i)) : Kˣ) : K) := by
  have hz : aeval (ρ (jucysMurphy q i)) (jucysMurphyContentPolynomial q i) = 0 := by
    rw [aeval_algHom_apply, aeval_jucysMurphyContentPolynomial, map_zero]
  exact (eval_jucysMurphyContentPolynomial_eq_zero_iff q i r).mp
    ((Module.End.isRoot_of_hasEigenvalue hr).dvd (minpoly.dvd K _ hz))

end TauCeti.TypeAHeckeAlgebra
