/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Matrix.Rank.PowMinor
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.Polynomial.DivX.Aeval
import TauCeti.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Power minors of diagonal-variable matrix products

For a matrix `x : Matrix N N R` over a commutative ring `R` and a labelling `c : N → ι`, consider
`y = diagonal (X ∘ c) * x.map C` over `MvPolynomial ι R`. Each `m`-th power minor `y.powMinor m a`
is homogeneous of degree `∑ i : Fin m, (i : ℕ)`. Thus if `e : ι → M` has `Finsupp.weight e`
injective on degree `∑ i : Fin m, (i : ℕ)`, the vanishing of `powMinor` for the specialized matrix
over `AddMonoidAlgebra R M` (in particular `LaurentPolynomial R = AddMonoidAlgebra R ℤ`) forces
`y.powMinor m a = 0`.

When `R` is an integral domain, `c : N → ι` is surjective, `x ∈ GL N R`, and
`m ≤ Fintype.card ι + 1`, the vanishing of all `y.powMinor m a` forces `Fintype.card ι < m` and
forces `x⁻¹` to be scalar on each fiber of `c`.

## Main results

* `Matrix.isHomogeneous_powMinor_diagonal_X_mul`: each `powMinor` of `diagonal (X ∘ c) * x.map C`
  is homogeneous of degree `∑ i : Fin m, (i : ℕ)`.
* `Matrix.powMinor_diagonal_X_mul_eq_zero_of_powMinor_diagonal_single_eq_zero`: specialization along
  an injective weight map `Finsupp.weight e` reflects the vanishing of `powMinor`.
* `Matrix.totalDegree_optionEquivLeft_symm_charpoly_diagonal_X_mul_le`: the characteristic
  polynomial of `diagonal (X ∘ c) * x.map C`, viewed in `MvPolynomial (Option ι) R`, has total
  degree at most `Fintype.card N`.
* `Matrix.inv_scalar_on_blocks_of_aeval_diagonal_X_mul_eq_zero`: if a polynomial `p` killing
  `diagonal (X ∘ c) * x.map C` has nonzero `∏ i, X i` coefficient in `p.coeff 0`, then `x⁻¹` is
  scalar on each fiber of `c`.
* `Matrix.totalDegree_optionEquivLeft_symm_le_natDegree_of_dvd_charpoly_diagonal_X_mul`: any factor
  `p` of `(diagonal (X ∘ c) * x.map C).charpoly` over an integral domain has total degree at most
  `p.natDegree` when viewed in `MvPolynomial (Option ι) R`.
* `Matrix.natDegree_eq_card_and_coeff_coeff_zero_ne_zero_of_dvd_charpoly_diagonal_X_mul`: a factor
  `p` of `(diagonal (X ∘ c) * x.map C).charpoly` of degree at most `Fintype.card ι` killing
  `diagonal (X ∘ c) * x.map C` (with `c` surjective and `x ∈ GL N R`) has degree `Fintype.card ι`
  and nonzero squarefree monomial `∏ i, X i` in `p.coeff 0`.
* `Matrix.card_lt_and_inv_scalar_on_blocks_of_powMinor_diagonal_X_mul_eq_zero`: vanishing of all
  `m`-th power minors for `m ≤ Fintype.card ι + 1` forces `Fintype.card ι < m` and `x⁻¹` scalar on
  each fiber of `c`.
* `Matrix.card_lt_and_inv_scalar_on_blocks_of_powMinor_diagonal_single_eq_zero`: the corresponding
  criterion over `AddMonoidAlgebra R M` under weight injectivity in degree `∑ i : Fin m, (i : ℕ)`.
* `Matrix.exists_surjective_comp_eq_of_powMinor_diagonal_single_eq_zero`: the analogous vanishing
  for `diagonal (fun p ↦ single (κ p) 1)` writes `κ = e ∘ c`, `c` onto, if every `e i` occurs.

## References

* N. Boston, H. W. Lenstra, Jr., and K. A. Ribet, *Quotients of group rings arising from
  two-dimensional representations*, C. R. Acad. Sci. Paris Sér. I Math. 312 (1991), 323–328.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies 151, Princeton University Press, 2001, §VII.1.8.

## Provenance

Ported from the community Riemann Hypothesis repository
(<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6`, Apache 2.0),
file `src/Lib/GaloisRep/KillingPolynomials.lean` (`New.isHomogeneous_powMinor_diagonal_X_mul`,
`New.powMinor_diagonal_X_mul_eq_zero`, `New.HasNoSmallRelations.inv_scalar_on_blocks`), which
descends from `grh-lean` (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). The port follows the earlier Tau Ceti port in
<https://github.com/TauCetiProject/TauCeti/pull/51981>. Generalized from `Fin n → ℤ` over a normed
field to an arbitrary index type `ι`, an arbitrary additive commutative monoid `M` of weights, and
any integral domain `R`.
`Matrix.exists_surjective_comp_eq_of_powMinor_diagonal_single_eq_zero` is adapted from
`New.exists_surjective_comp_eq_of_powMinor_diagonal_eq_zero` of that `grh-lean` file (commit
`72fead102f`), from integer weights over a normed field to unique-sums weights over a domain.
-/

public section

open Finset MvPolynomial

namespace Matrix

section CommRing

variable {N ι R M : Type*} [Fintype N] [DecidableEq N] [CommRing R]

/-- Each minor `powMinor` of order `m` of `diagonal (X ∘ c) * x.map C` over `MvPolynomial ι R` is
homogeneous of degree `∑ i : Fin m, (i : ℕ)`. -/
theorem isHomogeneous_powMinor_diagonal_X_mul (c : N → ι) (x : Matrix N N R) (m : ℕ)
    (a : Fin m → N × N) :
    ((diagonal (X ∘ c) * x.map C).powMinor m a).IsHomogeneous (∑ i : Fin m, (i : ℕ)) := by
  set y : Matrix N N (MvPolynomial ι R) := diagonal (X ∘ c) * x.map C
  have hy (j : ℕ) : ∀ p q : N, ((y ^ j) p q).IsHomogeneous j := by
    induction j with
    | zero =>
      intro p q
      simp [← totalDegree_zero_iff_isHomogeneous, Matrix.one_apply, apply_ite]
    | succ j ih =>
      intro p q
      rw [pow_succ', Matrix.mul_apply]
      refine IsHomogeneous.sum (h := fun r _ ↦ ?_)
      have h_entry : y p r = C (x p r) * X (c p) := by simp [y, diagonal_mul, mul_comm]
      rw [h_entry]
      simpa [add_comm] using (isHomogeneous_C_mul_X (x p r) (c p)).mul (ih r q)
  rw [powMinor_def, det_apply']
  refine IsHomogeneous.sum (h := fun σ _ ↦ ?_)
  rw [← map_intCast (C : R →+* MvPolynomial ι R), ← Equiv.sum_comp σ]
  simp only [submatrix_apply, id_eq, powRows_apply]
  exact (IsHomogeneous.prod (h := fun (i : Fin m) _ ↦ hy (σ i) (a i).fst (a i).snd)).C_mul _

/-- If `Finsupp.weight e` is injective on exponent vectors of degree `∑ i : Fin m, (i : ℕ)` and the
`m`-th power minor `powMinor` of `diagonal (fun p ↦ single (e (c p)) 1) * x.map singleZeroRingHom`
over `AddMonoidAlgebra R M` vanishes at `a`, then the corresponding minor of
`diagonal (X ∘ c) * x.map C` over `MvPolynomial ι R` vanishes as well. -/
theorem powMinor_diagonal_X_mul_eq_zero_of_powMinor_diagonal_single_eq_zero [AddCommMonoid M]
    {c : N → ι} {e : ι → M} {x : Matrix N N R} {m : ℕ} {a : Fin m → N × N}
    (he : {α : ι →₀ ℕ | α.degree = ∑ i : Fin m, (i : ℕ)}.InjOn (Finsupp.weight e))
    (h_vanish : (diagonal (fun p ↦ AddMonoidAlgebra.single (e (c p)) (1 : R)) *
      x.map AddMonoidAlgebra.singleZeroRingHom).powMinor m a = 0) :
    (diagonal (X ∘ c) * x.map C).powMinor m a = 0 := by
  let _ := Classical.decEq M
  set y : Matrix N N (MvPolynomial ι R) := diagonal (X ∘ c) * x.map C
  let ψ : MvPolynomial ι R →ₐ[R] AddMonoidAlgebra R M :=
    AddMonoidAlgebra.mapDomainAlgHom R R (Finsupp.weight e)
  have hψ_X (i : ι) : ψ (X i) = AddMonoidAlgebra.single (e i) 1 := by
    simp [ψ, MvPolynomial.X, ← MvPolynomial.single_eq_monomial, Finsupp.weight_single]
  have hψ_C (r : R) : ψ (C r) = AddMonoidAlgebra.singleZeroRingHom r := by
    rw [← MvPolynomial.monomial_zero', ← MvPolynomial.single_eq_monomial]
    simp [ψ, AddMonoidAlgebra.singleZeroRingHom]
  have h_subst : y.map ψ.toRingHom =
      diagonal (fun p ↦ AddMonoidAlgebra.single (e (c p)) (1 : R)) *
        x.map AddMonoidAlgebra.singleZeroRingHom := by
    ext p q
    simp [y, diagonal_mul, hψ_X, hψ_C]
  have h_zero : ψ (y.powMinor m a) = 0 :=
    (powMinor_map y ψ.toRingHom m a).symm.trans (by rw [h_subst, h_vanish])
  have h_inj : Set.InjOn (Finsupp.weight e) (y.powMinor m a).support :=
    he.mono ((homogeneousSubmodule_eq_finsupp_supported ι R (∑ i : Fin m, (i : ℕ))).le
      (isHomogeneous_powMinor_diagonal_X_mul c x m a))
  have h_support : (ψ (y.powMinor m a)).coeff.support =
      (y.powMinor m a).support.image (Finsupp.weight e) := by
    simp only [ψ, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
      MvPolynomial.support]
    exact Finsupp.mapDomain_support_of_injOn _ h_inj
  rw [h_zero] at h_support
  simpa using h_support.symm

/-- Viewed in `MvPolynomial (Option ι) R` via `(optionEquivLeft R ι).symm`, the characteristic
polynomial of `diagonal (X ∘ c) * x.map C` has total degree at most `Fintype.card N`. -/
theorem totalDegree_optionEquivLeft_symm_charpoly_diagonal_X_mul_le (c : N → ι)
    (x : Matrix N N R) :
    ((optionEquivLeft R ι).symm (diagonal (X ∘ c) * x.map C).charpoly).totalDegree ≤
      Fintype.card N := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Subsingleton.elim ((optionEquivLeft R ι).symm _) 0]
  set y : Matrix N N (MvPolynomial ι R) := diagonal (X ∘ c) * x.map C
  set M : Matrix N N (MvPolynomial (Option ι) R) :=
    (charmatrix y).map (optionEquivLeft R ι).symm.toRingHom
  have hM (i j : N) : (M i j).totalDegree ≤ 1 := by
    have h_entry : M i j = (if i = j then X (none : Option ι) else 0) -
        X (some (c i)) * C (x i j) := by
      simp [M, charmatrix, y, diagonal_apply, apply_ite]
    rw [h_entry]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C])
  have h_det : (optionEquivLeft R ι).symm y.charpoly = M.det := by
    simpa [M, charpoly] using RingHom.map_det (optionEquivLeft R ι).symm.toRingHom (charmatrix y)
  rw [h_det]
  simpa using totalDegree_det_le hM

/-- If `x ∈ GL N R` over a commutative ring without zero divisors and a polynomial `p` killing
`diagonal (X ∘ c) * x.map C` has nonzero squarefree monomial `∏ i, X i` in `p.coeff 0`, then `x⁻¹`
is scalar on each fiber of `c`: for `a ≠ b` with `c a = c b`, `x⁻¹ a b = 0` and
`x⁻¹ a a = x⁻¹ b b`. -/
theorem inv_scalar_on_blocks_of_aeval_diagonal_X_mul_eq_zero [Finite ι] [NoZeroDivisors R]
    {c : N → ι} {x : GL N R} {p : Polynomial (MvPolynomial ι R)}
    (hp_root : Polynomial.aeval (diagonal (X ∘ c) * (x : Matrix N N R).map C) p = 0)
    (hα : (p.coeff 0).coeff (Finsupp.equivFunOnFinite.symm 1) ≠ 0)
    {a b : N} (hab : c a = c b) (hne : a ≠ b) :
    x⁻¹ a b = 0 ∧ x⁻¹ a a = x⁻¹ b b := by
  let _ := Classical.decEq ι
  set y : Matrix N N (MvPolynomial ι R) := diagonal (X ∘ c) * (x : Matrix N N R).map C with hy
  set α : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm 1
  have hα_one : ⇑α = 1 := by ext i; simp [α]
  have h_yx : y * (x : Matrix N N R)⁻¹.map C = diagonal (X ∘ c) := by
    simp [hy, mul_assoc, ← Matrix.map_mul, ← coe_units_inv,
      Matrix.map_one C (map_zero _) (map_one _)]
  set z : Matrix N N (MvPolynomial ι R) := (x : Matrix N N R).map C * Polynomial.aeval y p.divX.divX
  have h_prod : Polynomial.aeval y p * (x : Matrix N N R)⁻¹.map C =
      diagonal (X ∘ c) * z * diagonal (X ∘ c) +
      (p.divX.coeff 0) • diagonal (X ∘ c) + (p.coeff 0) • (x : Matrix N N R)⁻¹.map C := by
    calc Polynomial.aeval y p * (x : Matrix N N R)⁻¹.map C
      _ = (y * (Polynomial.aeval y p.divX.divX * y + algebraMap _ _ (p.divX.coeff 0)) +
            algebraMap _ _ (p.coeff 0)) * (x : Matrix N N R)⁻¹.map C := by
          rw [Polynomial.aeval_eq_mul_aeval_divX_add, Polynomial.aeval_eq_aeval_divX_mul_add]
      _ = y * Polynomial.aeval y p.divX.divX * (y * (x : Matrix N N R)⁻¹.map C) +
            (p.divX.coeff 0) • (y * (x : Matrix N N R)⁻¹.map C) +
            (p.coeff 0) • (x : Matrix N N R)⁻¹.map C := by
          simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, mul_assoc,
            mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      _ = diagonal (X ∘ c) * z * diagonal (X ∘ c) +
            (p.divX.coeff 0) • diagonal (X ∘ c) + (p.coeff 0) • (x : Matrix N N R)⁻¹.map C := by
          rw [h_yx]; simp only [hy, z, mul_assoc]
  have h_sq {u v : N} (huv : c u = c v) : (X (c u) * z u v * X (c v)).coeff α = 0 := by
    rw [huv, coeff_mul_X']; simp [coeff_X_mul', hα_one]
  have h_entry {u v : N} (huv : c u = c v) :
      (if u = v then (p.coeff 1 * X (c u)).coeff α else 0) +
        x⁻¹ u v * (p.coeff 0).coeff α = 0 := by
    have h0 : (diagonal (X ∘ c) * z * diagonal (X ∘ c) + (p.divX.coeff 0) • diagonal (X ∘ c) +
        (p.coeff 0) • (x : Matrix N N R)⁻¹.map C : Matrix N N _) u v = 0 := by
      rw [← h_prod, hp_root, zero_mul, Matrix.zero_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul, diagonal_apply,
      map_apply, Function.comp_apply, smul_eq_mul] at h0
    have h1 : (X (c u) * z u v * X (c v)).coeff α +
        ((p.divX.coeff 0) * if u = v then X (c u) else 0).coeff α +
        ((p.coeff 0) * C (x⁻¹ u v)).coeff α = 0 := by
      simpa [← coe_units_inv] using congr_arg (lcoeff R α) h0
    rw [h_sq huv, zero_add, Polynomial.coeff_divX, mul_comm (p.coeff 0), coeff_C_mul] at h1
    split_ifs at h1 ⊢ <;> simpa using h1
  have h_ab : x⁻¹ a b = 0 :=
    Or.resolve_right (mul_eq_zero.mp (by simpa [hne] using h_entry hab)) hα
  have h_diag : x⁻¹ a a * (p.coeff 0).coeff α = x⁻¹ b b * (p.coeff 0).coeff α := by
    have ha := h_entry (rfl : c a = c a); have hb := h_entry (rfl : c b = c b)
    simp only [↓reduceIte, hab] at ha hb; linear_combination ha - hb
  exact ⟨h_ab, mul_right_cancel₀ hα h_diag⟩

end CommRing

section Domain

variable {N ι R M : Type*} [Fintype N] [DecidableEq N] [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, any factor `p` of `(diagonal (X ∘ c) * x.map C).charpoly` has
total degree at most `p.natDegree` when viewed in `MvPolynomial (Option ι) R`. -/
theorem totalDegree_optionEquivLeft_symm_le_natDegree_of_dvd_charpoly_diagonal_X_mul
    {c : N → ι} {x : Matrix N N R} {p : Polynomial (MvPolynomial ι R)}
    (hdvd : p ∣ (diagonal (X ∘ c) * x.map C).charpoly) :
    ((optionEquivLeft R ι).symm p).totalDegree ≤ p.natDegree := by
  set y : Matrix N N (MvPolynomial ι R) := diagonal (X ∘ c) * x.map C
  set Φ : Polynomial (MvPolynomial ι R) ≃ₐ[R] MvPolynomial (Option ι) R :=
    (optionEquivLeft R ι).symm
  obtain ⟨q, hq⟩ := hdvd
  have hpq_ne : p * q ≠ 0 := hq ▸ y.charpoly_monic.ne_zero
  have hp_ne : Φ p ≠ 0 := (map_ne_zero_iff Φ Φ.injective).mpr (left_ne_zero_of_mul hpq_ne)
  have hq_ne : Φ q ≠ 0 := (map_ne_zero_iff Φ Φ.injective).mpr (right_ne_zero_of_mul hpq_ne)
  have hq_le : q.natDegree ≤ (Φ q).totalDegree := by
    simpa [Φ, ← natDegree_optionEquivLeft] using degreeOf_le_totalDegree (Φ q) none
  have h_add : (Φ p).totalDegree + (Φ q).totalDegree ≤ p.natDegree + q.natDegree := by
    calc (Φ p).totalDegree + (Φ q).totalDegree
      _ = (Φ y.charpoly).totalDegree := by
          rw [← totalDegree_mul_of_isDomain hp_ne hq_ne, ← map_mul, ← hq]
      _ ≤ Fintype.card N := totalDegree_optionEquivLeft_symm_charpoly_diagonal_X_mul_le c x
      _ = (p * q).natDegree := by rw [← y.charpoly_natDegree_eq_dim, hq]
      _ ≤ p.natDegree + q.natDegree := Polynomial.natDegree_mul_le
  omega

variable [Fintype ι]

/-- Let `R` be an integral domain, `c : N → ι` surjective, and `x ∈ GL N R`. If a factor `p` of
`(diagonal (X ∘ c) * x.map C).charpoly` of degree at most `Fintype.card ι` kills
`diagonal (X ∘ c) * x.map C`, then `p.natDegree = Fintype.card ι` and the squarefree monomial
`∏ i, X i` has nonzero coefficient in `p.coeff 0`. -/
theorem natDegree_eq_card_and_coeff_coeff_zero_ne_zero_of_dvd_charpoly_diagonal_X_mul {c : N → ι}
    (hc : Function.Surjective c) {x : GL N R} {p : Polynomial (MvPolynomial ι R)}
    (hdvd : p ∣ (diagonal (X ∘ c) * (x : Matrix N N R).map C).charpoly)
    (hp_deg : p.natDegree ≤ Fintype.card ι)
    (hp_root : Polynomial.aeval (diagonal (X ∘ c) * (x : Matrix N N R).map C) p = 0) :
    p.natDegree = Fintype.card ι ∧
      (p.coeff 0).coeff (Finsupp.equivFunOnFinite.symm 1) ≠ 0 := by
  let _ := Classical.decEq ι
  set y : Matrix N N (MvPolynomial ι R) := diagonal (X ∘ c) * (x : Matrix N N R).map C with hy
  obtain ⟨q, hq⟩ := hdvd
  have h_det : y.det ≠ 0 := by simpa [y, prod_eq_zero_iff] using (x.map C).det_ne_zero
  obtain ⟨hp_const, _⟩ : p.coeff 0 ≠ 0 ∧ q.coeff 0 ≠ 0 := by
    simpa [det_eq_sign_charpoly_coeff, hq] using h_det
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp hp_const
  have hα_le : ∑ i, α i ≤ p.natDegree := by
    calc ∑ i, α i
      _ ≤ (p.coeff 0).totalDegree := by
          simpa [α.sum_fintype] using le_totalDegree (mem_support_iff.mpr hα)
      _ ≤ ((optionEquivLeft R ι).symm p).totalDegree := by
          simpa using totalDegree_coeff_optionEquivLeft_le
            (p := (optionEquivLeft R ι).symm p) (i := 0)
      _ ≤ p.natDegree :=
          totalDegree_optionEquivLeft_symm_le_natDegree_of_dvd_charpoly_diagonal_X_mul ⟨q, hq⟩
  have hα_pos : 1 ≤ ⇑α := by
    refine hc.forall.mpr fun a ↦ Nat.pos_of_ne_zero fun hα_zero ↦ hα ?_
    have h_entry : (y * Polynomial.aeval y p.divX) a a =
        X (c a) * (((x : Matrix N N R).map C * Polynomial.aeval y p.divX : Matrix N N _) a a) := by
      rw [hy, mul_assoc, diagonal_mul, Function.comp_apply]
    have h_first : ((y * Polynomial.aeval y p.divX) a a).coeff α = 0 := by
      rw [h_entry, coeff_X_mul']; simp [hα_zero]
    have h_coeff : lcoeff R α ((y * Polynomial.aeval y p.divX +
        algebraMap _ _ (p.coeff 0)) a a) = 0 := by
      rw [← Polynomial.aeval_eq_mul_aeval_divX_add, hp_root]; simp
    rw [Matrix.add_apply, map_add, lcoeff_apply, h_first, zero_add, lcoeff_apply] at h_coeff
    simpa [Algebra.algebraMap_eq_smul_one] using h_coeff
  have h_card : Fintype.card ι ≤ ∑ i, α i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hα_pos i
  have hα_one : α = Finsupp.equivFunOnFinite.symm 1 := by
    ext i; by_contra h_ne
    have : Fintype.card ι < ∑ j, α j := by
      simpa using Finset.sum_lt_sum (fun j _ ↦ hα_pos j)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hα_pos i) (Ne.symm h_ne)⟩
    omega
  exact ⟨by omega, hα_one ▸ hα⟩

/-- Let `R` be an integral domain, `c : N → ι` surjective, `x ∈ GL N R`, and
`m ≤ Fintype.card ι + 1`. If every `m`-th power minor `powMinor` of `diagonal (X ∘ c) * x.map C`
vanishes, then `Fintype.card ι < m`, and `x⁻¹` is scalar on each fiber of `c`: for `a ≠ b` with
`c a = c b`, `x⁻¹ a b = 0` and `x⁻¹ a a = x⁻¹ b b`. -/
theorem card_lt_and_inv_scalar_on_blocks_of_powMinor_diagonal_X_mul_eq_zero {c : N → ι}
    (hc : Function.Surjective c) {x : GL N R} {m : ℕ} (hm : m ≤ Fintype.card ι + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      (diagonal (X ∘ c) * (x : Matrix N N R).map C).powMinor m a = 0) :
    Fintype.card ι < m ∧
      ∀ {a b : N}, c a = c b → a ≠ b → x⁻¹ a b = 0 ∧ x⁻¹ a a = x⁻¹ b b := by
  let _ := Classical.decEq ι
  let f : R →+* FractionRing R := algebraMap R (FractionRing R)
  let xK : GL N (FractionRing R) := Units.map (RingHom.mapMatrix f).toMonoidHom x
  set yK : Matrix N N (MvPolynomial ι (FractionRing R)) :=
    diagonal (X ∘ c) * (xK : Matrix N N _).map C
  have h_vanishK (a : Fin m → N × N) : yK.powMinor m a = 0 := by
    have h_map : (diagonal (X ∘ c) * (x : Matrix N N R).map C).map (MvPolynomial.map f) = yK := by
      ext u v; simp [yK, xK, diagonal_mul]
    rw [← h_map, powMinor_map, h_vanish, map_zero]
  obtain ⟨p, _, hdvd, hp_deg, hp_root⟩ := exists_monic_dvd_charpoly_natDegree_lt_and_aeval_eq_zero
    (forall_powMinor_eq_zero_iff.mp h_vanishK)
  obtain ⟨hp_card, hα⟩ :=
    natDegree_eq_card_and_coeff_coeff_zero_ne_zero_of_dvd_charpoly_diagonal_X_mul hc hdvd
      (by omega) hp_root
  refine ⟨by omega, fun {a b} hab hne ↦ ?_⟩
  obtain ⟨h_ab, h_diag⟩ :=
    inv_scalar_on_blocks_of_aeval_diagonal_X_mul_eq_zero hp_root hα hab hne
  have h_inv_K (u v : N) : xK⁻¹ u v = f (x⁻¹ u v) := by
    simp [xK, Units.coe_map_inv]
  refine ⟨IsFractionRing.injective R (FractionRing R) (by rw [← h_inv_K, map_zero]; exact h_ab),
    IsFractionRing.injective R (FractionRing R) ?_⟩
  rw [← h_inv_K, ← h_inv_K]
  exact h_diag

/-- Over `AddMonoidAlgebra R M` (including `LaurentPolynomial R = AddMonoidAlgebra R ℤ`), if
`Finsupp.weight e` is injective on exponent vectors of degree `∑ i : Fin m, (i : ℕ)`, `c : N → ι`
is surjective, `x ∈ GL N R`, and `m ≤ Fintype.card ι + 1`, then the vanishing of all `m`-th power
minors `powMinor` of `diagonal (fun p ↦ single (e (c p)) 1) * x.map singleZeroRingHom` forces
`Fintype.card ι < m` and forces `x⁻¹` to be scalar on each fiber of `c`. -/
theorem card_lt_and_inv_scalar_on_blocks_of_powMinor_diagonal_single_eq_zero [AddCommMonoid M]
    {c : N → ι} (hc : Function.Surjective c) {e : ι → M} {x : GL N R} {m : ℕ}
    (hm : m ≤ Fintype.card ι + 1)
    (he : {α : ι →₀ ℕ | α.degree = ∑ i : Fin m, (i : ℕ)}.InjOn (Finsupp.weight e))
    (h_vanish : ∀ a : Fin m → N × N,
      (diagonal (fun p ↦ AddMonoidAlgebra.single (e (c p)) (1 : R)) *
        (x : Matrix N N R).map AddMonoidAlgebra.singleZeroRingHom).powMinor m a = 0) :
    Fintype.card ι < m ∧
      ∀ {a b : N}, c a = c b → a ≠ b → x⁻¹ a b = 0 ∧ x⁻¹ a a = x⁻¹ b b :=
  card_lt_and_inv_scalar_on_blocks_of_powMinor_diagonal_X_mul_eq_zero hc hm fun a ↦
    powMinor_diagonal_X_mul_eq_zero_of_powMinor_diagonal_single_eq_zero he (h_vanish a)

/-- Over `AddMonoidAlgebra R M` with `M` having unique sums, if the distinct weights `e i` occur
among the `κ p` and all minors `powMinor` of order `Fintype.card ι + 1` of
`diagonal (fun p ↦ single (κ p) 1)` vanish, then `κ = e ∘ c` for a surjective `c : N → ι`. -/
theorem exists_surjective_comp_eq_of_powMinor_diagonal_single_eq_zero [AddCommMonoid M]
    [UniqueSums M] {e : ι → M} (he : Function.Injective e) {κ : N → M}
    (hκ : ∀ i, e i ∈ Set.range κ)
    (h : ∀ a, (diagonal fun p ↦ AddMonoidAlgebra.single (κ p) (1 : R)).powMinor
      (Fintype.card ι + 1) a = 0) :
    ∃ c : N → ι, Function.Surjective c ∧ e ∘ c = κ := by
  choose l hl using hκ
  set σ := (Fintype.equivFin ι).symm
  have h_inj : Function.Injective ((fun p ↦ AddMonoidAlgebra.single (κ p) (1 : R)) ∘ l ∘ σ) :=
    fun i i' h_eq ↦ σ.injective <| he <| by
      simpa [hl] using AddMonoidAlgebra.single_left_injective one_ne_zero h_eq
  choose f hf using exists_eq_of_forall_powMinor_diagonal_eq_zero h h_inj
  have hf' (p : N) : e (σ (f p)) = κ p := by
    simpa [hl] using AddMonoidAlgebra.single_left_injective one_ne_zero (hf p)
  exact ⟨fun p ↦ σ (f p), fun i ↦ ⟨l i, he ((hf' (l i)).trans (hl i))⟩, funext hf'⟩

end Domain

end Matrix
