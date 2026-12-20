/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Grading
public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.Basic
public import TauCeti.KnotTheory.Foam.CircleAlgebra.SplitSeparable
public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import TauCeti.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.RingHom.Basis

/-!
# The universal equivariant ring and its specializations

Over a commutative ring `R`, the universal rank-`N` equivariant ring `R[e₁, …, e_N]` carries the
circle polynomial `P_N(x) = x^N - e₁ x^(N-1) + ⋯ + (-1)^N e_N`, already constructed as
`TauCeti.CircleAlgebra.singleLabelPolynomial R N`. Sending an `R`-algebra map
`φ : R[e₁, …, e_N] → S` to the image polynomial `P_N.map φ` gives a bijection `algHomEquivMonic`
with monic polynomials of degree `N` over `S` (`Polynomial.MonicDegreeEq S N`), obtained by
composing Mathlib's `MvPolynomial.mapEquivMonic` with the signed index reversal relating
`singleLabelPolynomial` to `Polynomial.freeMonic`. For `R = ℤ` this is the bijection
`ringHomEquivMonic` between ring maps `ℤ[e₁, …, e_N] →+* S` and monic polynomials of degree `N`
over `S`.

The inverse `specialization` sends `P = x^N + ∑_{k ≥ 1} p_k x^(N-k)` to `e_k ↦ (-1)^k p_k`. It is
natural under ring homomorphisms (`comp_specialization`), so every specialization of the universal
theory is a base change of the universal one. For a graded target ring `S`, `specialization N P`
respects the grading (including under the quantum-degree sign flip `d ↦ -d`, where `e_k` has
quantum degree `-2k`) if and only if each coefficient `p_k` lies in the corresponding graded piece.

We also record the principal specializations of the universal ring:
* the `U(1)^N`-equivariant ring `R[X₁, …, X_N]`, where `e_k ↦ e_k(X₁, …, X_N)` maps `P_N` to
  `∏ j, (X - C (X j))`, which is free of rank `N!` over `R[e₁, …, e_N]` via the Artin monomial
  basis and becomes split separable after inverting the Vandermonde determinant
  `(Matrix.vandermonde MvPolynomial.X).det`;
* Khovanov–Rozansky's undeformed `sl(N)` theory (`P = X^N`, killing all `e_k`), Gornik's
  deformation (`P = X^N - 1`), graded Gornik (`P = X^N - β^N`), Krasner's universal traceless ring
  (`P = X^N + a_{N-2} X^{N-2} + ⋯ + a₀`), Lewark–Lobb's `ℷ` potential (`P = X^N - X^(N-1)`), and
  Khovanov's universal rank-two Frobenius extension (`P = X^2 - h X - t`).

## Main definitions

* `TauCeti.CircleAlgebra.specializationAlgHom`, `TauCeti.CircleAlgebra.specialization`: the map
  `e_k ↦ (-1)^k p_k` attached to a polynomial `P`.
* `TauCeti.CircleAlgebra.algHomEquivMonic`, `TauCeti.CircleAlgebra.ringHomEquivMonic`: bijections
  between coefficient maps from `R[e₁, …, e_N]` (or `ℤ[e₁, …, e_N]`) and monic polynomials of
  degree `N`.
* `TauCeti.CircleAlgebra.u1EquivariantMap`, `TauCeti.CircleAlgebra.u1EquivariantBasis`: the
  `U(1)^N`-equivariant specialization and its Artin basis of rank `N!`.
* `TauCeti.CircleAlgebra.krasnerPolynomial`, `TauCeti.CircleAlgebra.krasnerAlgHomEquivTraceless`:
  Krasner's universal traceless polynomial and its universal property.

## Main statements

* `TauCeti.CircleAlgebra.map_singleLabelPolynomial_specialization`: for `P` with coefficient `1`
  in degree `N` and zero coefficients above degree `N`, mapping `singleLabelPolynomial ℤ N` along
  `specialization N P` recovers `P`.
* `TauCeti.CircleAlgebra.comp_specialization`: specialization commutes with ring homomorphisms.
* `TauCeti.CircleAlgebra.specialization_mem_quantum_iff`: `specialization N P` is homogeneous for
  quantum degrees (`e_k` in degree `-2k`) iff each `P.coeff (N - k)` lies in degree `-2k`.
* `TauCeti.CircleAlgebra.finrank_u1EquivariantMap`: the `U(1)^N`-equivariant ring has rank `N!`
  over `R[e₁, …, e_N]`.
* `TauCeti.CircleAlgebra.isSplitSeparable_localizationAway_det_vandermonde`: inverting the
  Vandermonde determinant makes the `U(1)^N`-equivariant circle polynomial split separable.

## References

* M. Khovanov, *Link homology and Frobenius extensions*, Fund. Math. 190 (2006),
  arXiv:math/0411447.
* M. Khovanov, L. Rozansky, *Matrix factorizations and link homology*, Fund. Math. 199 (2008),
  arXiv:math/0401268.
* D. Krasner, *Equivariant sl(n)-link homology*, Algebr. Geom. Topol. 10 (2010), 1–32,
  arXiv:0804.3751v2: Theorem 2.
* B. Gornik, *Note on Khovanov link cohomology*, arXiv:math/0402266v2.
* L. Lewark, A. Lobb, *Upsilon-like concordance invariants from sl_n knot cohomology*,
  Geom. Topol. 23 (2019), 745–780, arXiv:1707.00891v2.
* H. Wu, *Equivariant colored sl(N)-homology for links*, J. Knot Theory Ramifications 21 (2012),
  arXiv:1002.2662v2: §2.3.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial
open scoped Polynomial

section UniversalRing

variable (R : Type*) [CommRing R] (N : ℕ)

/-- The signed index reversal sending the `freeMonic` coordinates (`X j` = coefficient of `x^j`)
to the `singleLabelPolynomial` coordinates (`X i` = `e_{i+1}`, signed coefficient of
`x^{N - (i + 1)}`). -/
private def freeToEquiv : MvPolynomial (Fin N) R ≃ₐ[R] MvPolynomial (Fin N) R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun j : Fin N ↦
      MvPolynomial.C ((-1 : R) ^ (N - j.val)) * MvPolynomial.X j.rev)
    (MvPolynomial.aeval fun i : Fin N ↦
      MvPolynomial.C ((-1 : R) ^ (i.val + 1)) * MvPolynomial.X i.rev)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      have h : N - (i.rev : ℕ) = i.val + 1 := by rw [Fin.val_rev]; omega
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul, map_pow,
        map_neg, map_one, ← mul_assoc, Fin.rev_rev, h]
      rw [← mul_pow]
      simp)
    (by
      apply MvPolynomial.algHom_ext
      intro j
      have h : (j.rev : ℕ) + 1 = N - j.val := by rw [Fin.val_rev]; omega
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul, map_pow,
        map_neg, map_one, ← mul_assoc, Fin.rev_rev, h]
      rw [← mul_pow]
      simp)

private theorem map_freeMonic_freeToEquiv :
    (Polynomial.freeMonic R N).map (freeToEquiv R N).toAlgHom.toRingHom =
      singleLabelPolynomial R N := by
  have hsymm : (singleLabelPolynomial R N).map (freeToEquiv R N).symm.toAlgHom.toRingHom =
      Polynomial.freeMonic R N := by
    refine map_singleLabelPolynomial_eq R N _ ?_ ?_ fun i ↦ ?_
    · simp [Polynomial.coeff_freeMonic]
    · intro k hk
      simp [Polynomial.coeff_freeMonic, show ¬k < N by omega, hk.ne']
    · have hlt : N - (i.val + 1) < N := by omega
      have hrev : i.rev = ⟨N - (i.val + 1), hlt⟩ := Fin.ext (by rw [Fin.val_rev])
      simp [freeToEquiv, Polynomial.coeff_freeMonic, hlt, hrev]
  rw [← hsymm, Polynomial.map_map]
  have hid : (freeToEquiv R N).toAlgHom.toRingHom.comp
      (freeToEquiv R N).symm.toAlgHom.toRingHom = RingHom.id _ :=
    RingHom.ext fun x ↦ (freeToEquiv R N).apply_symm_apply x
  rw [hid, Polynomial.map_id]

/-- The specialization `R[e₁, …, e_N] →ₐ[R] S` attached to a polynomial `P : S[X]`:
`e_{i+1} ↦ (-1)^(i+1) * P.coeff (N - (i + 1))`. -/
def specializationAlgHom {S : Type*} [CommRing S] [Algebra R S] (P : S[X]) :
    MvPolynomial (Fin N) R →ₐ[R] S :=
  MvPolynomial.aeval fun i : Fin N ↦ (-1) ^ (i.val + 1) * P.coeff (N - (i.val + 1))

/-- The specialization sends `e_{i+1}` to `(-1)^(i+1)` times the degree-`(N - (i + 1))`
coefficient of `P`. -/
@[simp] theorem specializationAlgHom_X {S : Type*} [CommRing S] [Algebra R S]
    (P : S[X]) (i : Fin N) :
    specializationAlgHom R N P (MvPolynomial.X i) =
      (-1) ^ (i.val + 1) * P.coeff (N - (i.val + 1)) :=
  MvPolynomial.aeval_X _ i

/-- The specialization `ℤ[e₁, …, e_N] →+* R` attached to a polynomial `P : R[X]`:
`e_{i+1} ↦ (-1)^(i+1) * P.coeff (N - (i + 1))`. -/
def specialization (N : ℕ) {R : Type*} [CommRing R] (P : R[X]) :
    MvPolynomial (Fin N) ℤ →+* R :=
  (specializationAlgHom ℤ N P).toRingHom

/-- The integral specialization sends `e_{i+1}` to `(-1)^(i+1)` times the degree-`(N - (i + 1))`
coefficient of `P`. -/
@[simp] theorem specialization_X {R : Type*} [CommRing R] (N : ℕ) (P : R[X]) (i : Fin N) :
    specialization N P (MvPolynomial.X i) =
      (-1) ^ (i.val + 1) * P.coeff (N - (i.val + 1)) :=
  specializationAlgHom_X ℤ N P i

/-- Mapping `singleLabelPolynomial R N` along `specializationAlgHom R N P` recovers `P` whenever
`P` has coefficient `1` in degree `N` and vanishes above degree `N` (in particular whenever `P` is
monic of degree `N`). -/
theorem map_singleLabelPolynomial_specializationAlgHom {S : Type*} [CommRing S] [Algebra R S]
    {P : S[X]} (h1 : P.coeff N = 1) (h0 : ∀ i, N < i → P.coeff i = 0) :
    (singleLabelPolynomial R N).map (specializationAlgHom R N P).toRingHom = P :=
  map_singleLabelPolynomial_eq R N (specializationAlgHom R N P).toRingHom h1 h0
    (specializationAlgHom_X R N P)

/-- Mapping the universal circle polynomial `singleLabelPolynomial ℤ N` along `specialization N P`
recovers `P` whenever `P` has coefficient `1` in degree `N` and vanishes above degree `N` (in
particular whenever `P` is monic of degree `N`). -/
theorem map_singleLabelPolynomial_specialization {R : Type*} [CommRing R] {N : ℕ}
    {P : R[X]} (h1 : P.coeff N = 1) (h0 : ∀ i, N < i → P.coeff i = 0) :
    (singleLabelPolynomial ℤ N).map (specialization N P) = P :=
  map_singleLabelPolynomial_specializationAlgHom ℤ N h1 h0

/-- For any `R`-algebra `S`, `R`-algebra maps `R[e₁, …, e_N] →ₐ[R] S` correspond bijectively to
monic polynomials of degree `N` over `S` (`Polynomial.MonicDegreeEq S N`), via
`φ ↦ (singleLabelPolynomial R N).map φ`. -/
def algHomEquivMonic (S : Type*) [CommRing S] [Algebra R S] :
    (MvPolynomial (Fin N) R →ₐ[R] S) ≃ Polynomial.MonicDegreeEq S N :=
  ({ toFun := fun φ ↦ φ.comp (freeToEquiv R N).toAlgHom
     invFun := fun ψ ↦ ψ.comp (freeToEquiv R N).symm.toAlgHom
     left_inv := fun φ ↦ by ext i; simp
     right_inv := fun ψ ↦ by ext i; simp } :
      (MvPolynomial (Fin N) R →ₐ[R] S) ≃ (MvPolynomial (Fin N) R →ₐ[R] S)).trans
    (MvPolynomial.mapEquivMonic R S N)

/-- The forward direction of `algHomEquivMonic` maps the universal circle polynomial along `φ`. -/
@[simp] theorem algHomEquivMonic_apply_val {S : Type*} [CommRing S] [Algebra R S]
    (φ : MvPolynomial (Fin N) R →ₐ[R] S) :
    (algHomEquivMonic R N S φ).val = (singleLabelPolynomial R N).map φ.toRingHom := by
  simp only [algHomEquivMonic, Equiv.trans_apply, Equiv.coe_fn_mk,
    MvPolynomial.mapEquivMonic, Polynomial.MonicDegreeEq.map_coe,
    Polynomial.MonicDegreeEq.freeMonic_coe]
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, ← Polynomial.map_map,
    ← AlgHom.toRingHom_eq_coe, ← AlgHom.toRingHom_eq_coe, map_freeMonic_freeToEquiv]

/-- The inverse of `algHomEquivMonic` is `specializationAlgHom`. -/
@[simp] theorem algHomEquivMonic_symm_apply {S : Type*} [CommRing S] [Algebra R S]
    (P : Polynomial.MonicDegreeEq S N) :
    (algHomEquivMonic R N S).symm P = specializationAlgHom R N P.val := by
  refine (algHomEquivMonic R N S).injective ?_
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [algHomEquivMonic_apply_val,
    map_singleLabelPolynomial_specializationAlgHom R N P.property.1 P.property.2]

/-- Ring maps `ℤ[e₁, …, e_N] →+* R` correspond bijectively to monic polynomials of degree `N`
over `R` (`Polynomial.MonicDegreeEq R N`), via `φ ↦ (singleLabelPolynomial ℤ N).map φ`. -/
def ringHomEquivMonic (R : Type*) [CommRing R] (N : ℕ) :
    (MvPolynomial (Fin N) ℤ →+* R) ≃ Polynomial.MonicDegreeEq R N :=
  (RingHom.equivIntAlgHom (R := MvPolynomial (Fin N) ℤ) (S := R)).trans (algHomEquivMonic ℤ N R)

/-- The forward direction of `ringHomEquivMonic` maps the integral universal circle polynomial
along `φ`. -/
@[simp] theorem ringHomEquivMonic_apply_val {R : Type*} [CommRing R] (N : ℕ)
    (φ : MvPolynomial (Fin N) ℤ →+* R) :
    (ringHomEquivMonic R N φ).val = (singleLabelPolynomial ℤ N).map φ :=
  algHomEquivMonic_apply_val ℤ N φ.toIntAlgHom

/-- The inverse of `ringHomEquivMonic` is `specialization`. -/
@[simp] theorem ringHomEquivMonic_symm_apply {R : Type*} [CommRing R] (N : ℕ)
    (P : Polynomial.MonicDegreeEq R N) :
    (ringHomEquivMonic R N).symm P = specialization N P.val :=
  congrArg AlgHom.toRingHom (algHomEquivMonic_symm_apply ℤ N P)

/-- Recovering an `R`-algebra map `φ` from its specialized circle polynomial. -/
@[simp] theorem specializationAlgHom_map_singleLabelPolynomial {S : Type*} [CommRing S]
    [Algebra R S] (φ : MvPolynomial (Fin N) R →ₐ[R] S) :
    specializationAlgHom R N ((singleLabelPolynomial R N).map (φ : MvPolynomial (Fin N) R →+* S)) =
      φ := by
  simpa only [← AlgHom.toRingHom_eq_coe, ← algHomEquivMonic_apply_val,
    ← algHomEquivMonic_symm_apply] using (algHomEquivMonic R N S).symm_apply_apply φ

/-- Recovering a ring map `φ : ℤ[e₁, …, e_N] →+* R` from its specialized circle polynomial. -/
@[simp] theorem specialization_map_singleLabelPolynomial {R : Type*} [CommRing R] (N : ℕ)
    (φ : MvPolynomial (Fin N) ℤ →+* R) :
    specialization N ((singleLabelPolynomial ℤ N).map φ) = φ := by
  simpa only [← ringHomEquivMonic_apply_val, ← ringHomEquivMonic_symm_apply] using
    (ringHomEquivMonic R N).symm_apply_apply φ

/-- The specialization of the universal circle polynomial is the identity algebra map. -/
@[simp] theorem specializationAlgHom_singleLabelPolynomial :
    specializationAlgHom R N (singleLabelPolynomial R N) = AlgHom.id R _ := by
  simpa using specializationAlgHom_map_singleLabelPolynomial R N (AlgHom.id R _)

/-- The integral specialization of the universal circle polynomial is the identity ring map. -/
@[simp] theorem specialization_singleLabelPolynomial (N : ℕ) :
    specialization N (singleLabelPolynomial ℤ N) = RingHom.id _ := by
  simpa using specialization_map_singleLabelPolynomial N (RingHom.id _)

/-- Postcomposing a specialization with an `R`-algebra map gives the specialization of the mapped
polynomial. -/
theorem comp_specializationAlgHom {S T : Type*} [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] (f : S →ₐ[R] T) (P : S[X]) :
    f.comp (specializationAlgHom R N P) = specializationAlgHom R N (P.map f.toRingHom) := by
  ext i
  simp [Polynomial.coeff_map]

/-- Postcomposing an integral specialization with a ring map gives the specialization of the mapped
polynomial. -/
theorem comp_specialization {R S : Type*} [CommRing R] [CommRing S] (N : ℕ)
    (f : R →+* S) (P : R[X]) :
    f.comp (specialization N P) = specialization N (P.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp
  · intro i; simp [Polynomial.coeff_map]

end UniversalRing

section GradedSpecializations

/-- `specialization N P` preserves a grading of the target ring along an additive regrading
`r : ℤ →+ ι` of foam degrees if and only if each coefficient `P.coeff (N - (i + 1))` lies in
degree `r (2 * (i + 1))`. -/
theorem specialization_mem_iff {R S ι : Type*} [CommRing R] [SetLike S R]
    [AddSubgroupClass S R] [AddCommMonoid ι] (𝒜 : ι → S) [SetLike.GradedMonoid 𝒜]
    (r : ℤ →+ ι) (N : ℕ) (P : R[X]) :
    (∀ ⦃d : ℤ⦄ ⦃p : MvPolynomial (Fin N) ℤ⦄,
      p ∈ coefficientGrading ℤ N d → specialization N P p ∈ 𝒜 (r d)) ↔
    ∀ i : Fin N, P.coeff (N - (i.val + 1)) ∈ 𝒜 (r (2 * (i.val + 1 : ℤ))) := by
  have h := MvPolynomial.WeightedHomogeneousSubmodule.map_mem_iff
    (fun i : Fin N ↦ 2 * (i.val + 1 : ℤ)) 𝒜 r (specialization N P)
  refine h.trans (forall_congr' fun i ↦ ?_)
  rw [specialization_X]
  rcases Nat.even_or_odd' (i.val + 1) with ⟨k, hk | hk⟩ <;>
    simp [hk, pow_succ, pow_mul, neg_mem_iff]

/-- Under the quantum-degree convention (`j = -d`, so `e_k` has quantum degree `-2k`),
`specialization N P` is homogeneous if and only if `P.coeff (N - k)` has quantum degree `-2k`
for every `1 ≤ k ≤ N`. -/
theorem specialization_mem_quantum_iff {R S : Type*} [CommRing R] [SetLike S R]
    [AddSubgroupClass S R] (𝒜 : ℤ → S) [SetLike.GradedMonoid 𝒜] (N : ℕ) (P : R[X]) :
    (∀ ⦃d : ℤ⦄ ⦃p : MvPolynomial (Fin N) ℤ⦄,
      p ∈ coefficientGrading ℤ N d → specialization N P p ∈ 𝒜 (-d)) ↔
    ∀ i : Fin N, P.coeff (N - (i.val + 1)) ∈ 𝒜 (-(2 * (i.val + 1 : ℤ))) :=
  specialization_mem_iff 𝒜 (-AddMonoidHom.id ℤ) N P

end GradedSpecializations

section U1Equivariant

variable (R : Type*) [CommRing R] (N : ℕ)

/-- The `U(1)^N`-equivariant specialization `R[e₁, …, e_N] →ₐ[R] R[X₁, …, X_N]`, sending
`e_{i+1}` to the `(i + 1)`-th elementary symmetric polynomial in `X₁, …, X_N`. -/
def u1EquivariantMap : MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) R :=
  (MvPolynomial.symmetricSubalgebra (Fin N) R).val.comp (MvPolynomial.esymmAlgHom (Fin N) R N)

/-- `u1EquivariantMap` sends `e_{i+1}` to `esymm (Fin N) R (i + 1)`. -/
@[simp] theorem u1EquivariantMap_X (i : Fin N) :
    u1EquivariantMap R N (MvPolynomial.X i) = MvPolynomial.esymm (Fin N) R (i.val + 1) := by
  simp [u1EquivariantMap, MvPolynomial.esymmAlgHom_apply]

/-- The `U(1)^N`-equivariant map sends the universal circle polynomial to `∏ j, (X - C (X j))`. -/
theorem map_singleLabelPolynomial_u1EquivariantMap :
    (singleLabelPolynomial R N).map (u1EquivariantMap R N).toRingHom =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin N) R)) := by
  refine map_singleLabelPolynomial_eq R N _ ?_ ?_ fun i ↦ ?_
  · rw [MvPolynomial.prod_X_sub_C_coeff R (Fin N) (k := N) (by simp)]
    simp
  · intro k hk
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    calc (∏ j : Fin N, (Polynomial.X - Polynomial.C (MvPolynomial.X j :
          MvPolynomial (Fin N) R))).natDegree
        ≤ ∑ j : Fin N, (Polynomial.X - Polynomial.C (MvPolynomial.X j :
          MvPolynomial (Fin N) R)).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _ : Fin N, 1 := Finset.sum_le_sum
          (f := fun j : Fin N ↦ (Polynomial.X - Polynomial.C
            (MvPolynomial.X j : MvPolynomial (Fin N) R)).natDegree)
          fun j _ ↦ Polynomial.natDegree_X_sub_C_le _
      _ = N := by simp
      _ < k := hk
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, u1EquivariantMap_X,
      MvPolynomial.prod_X_sub_C_coeff R (Fin N) (k := N - (i.val + 1)) (by simp)]
    have hpow : N - (N - (i.val + 1)) = i.val + 1 := by omega
    simp only [Fintype.card_fin, hpow, ← mul_assoc, ← mul_pow]
    simp

/-- `u1EquivariantMap R N` is the specialization attached to `∏ j, (X - C (X j))`. -/
theorem specializationAlgHom_prod_X_sub_C :
    specializationAlgHom R N
      (∏ j : Fin N, (Polynomial.X - Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin N) R))) =
      u1EquivariantMap R N := by
  rw [← map_singleLabelPolynomial_u1EquivariantMap R N, AlgHom.toRingHom_eq_coe,
    specializationAlgHom_map_singleLabelPolynomial]

/-- Under the quantum grading on `ℤ[X₁, …, X_N]` with every `X j` in degree `-2`, the
`U(1)^N`-equivariant map sends foam degree `d` into quantum degree `-d`. -/
theorem u1EquivariantMap_mem_quantum {d : ℤ} {p : MvPolynomial (Fin N) ℤ}
    (hp : p ∈ coefficientGrading ℤ N d) :
    u1EquivariantMap ℤ N p ∈
      MvPolynomial.weightedHomogeneousSubmodule ℤ (fun _ : Fin N ↦ (-2 : ℤ)) (-d) := by
  have : SetLike.GradedMonoid
      (MvPolynomial.weightedHomogeneousSubmodule ℤ (fun _ : Fin N ↦ (-2 : ℤ))) :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
  let w : ℕ →+ ℤ := (-2 : ℤ) • Nat.castAddMonoidHom ℤ
  refine (MvPolynomial.WeightedHomogeneousSubmodule.map_mem_iff
    (fun i : Fin N ↦ 2 * (i.val + 1 : ℤ))
    (MvPolynomial.weightedHomogeneousSubmodule ℤ (fun _ : Fin N ↦ (-2 : ℤ)))
    (-AddMonoidHom.id ℤ) (u1EquivariantMap ℤ N).toRingHom).mpr (fun i ↦ ?_) hp
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, u1EquivariantMap_X,
    AddMonoidHom.neg_apply, AddMonoidHom.id_apply]
  have hes := (MvPolynomial.isHomogeneous_esymm (σ := Fin N) (R := ℤ) (i.val + 1)).comp_weight w
  have hw : w ∘ (1 : Fin N → ℕ) = fun _ : Fin N ↦ (-2 : ℤ) := by
    funext j; simp [w]
  have hd : w (i.val + 1) = -(2 * (i.val + 1 : ℤ)) := by
    simp [w]
  rwa [hw, hd] at hes

/-- Coordinate map transporting `artinMonomialBasis` from the symmetric subalgebra to
`R[e₁, …, e_N]` along `esymmAlgEquiv`. -/
private def u1EquivariantRepr :
    MvPolynomial (Fin N) R ≃+ (TauCeti.ArtinExponent N →₀ MvPolynomial (Fin N) R) :=
  (TauCeti.artinMonomialBasis R N).repr.toAddEquiv.trans
    (Finsupp.mapRange.addEquiv
      (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).symm.toRingEquiv.toAddEquiv)

private theorem u1EquivariantRepr_mul (p q : MvPolynomial (Fin N) R) :
    u1EquivariantRepr R N ((u1EquivariantMap R N).toRingHom p * q) =
      p • u1EquivariantRepr R N q := by
  let e := MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)
  have hmul : (u1EquivariantMap R N).toRingHom p * q = e p • q := by
    simp [u1EquivariantMap, e, Subalgebra.smul_def, MvPolynomial.esymmAlgEquiv_apply]
  have hrep : ∀ a, (TauCeti.artinMonomialBasis R N).repr (e p • q) a =
      e p * (TauCeti.artinMonomialBasis R N).repr q a := fun a ↦ by
    rw [map_smul, smul_apply, smul_eq_mul]
  apply Finsupp.ext
  intro a
  simp only [u1EquivariantRepr, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv, hmul,
    Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_apply, smul_apply, smul_eq_mul,
    RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv, AlgEquiv.coe_toRingEquiv]
  change e.symm ((TauCeti.artinMonomialBasis R N).repr (e p • q) a) =
    p * e.symm ((TauCeti.artinMonomialBasis R N).repr q a)
  rw [hrep a, map_mul, AlgEquiv.symm_apply_apply]

/-- The Artin monomial basis exhibiting `R[X₁, …, X_N]` as a free module of rank `N!` over
`R[e₁, …, e_N]` along `u1EquivariantMap R N`. -/
def u1EquivariantBasis :
    @Module.Basis (TauCeti.ArtinExponent N) (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) R) _ _
      (u1EquivariantMap R N).toRingHom.toAlgebra.toModule :=
  RingHom.basisOfAddEquiv (u1EquivariantMap R N).toRingHom
    (u1EquivariantRepr R N) (u1EquivariantRepr_mul R N)

/-- The basis vectors of `u1EquivariantBasis` are the Artin monomials `∏ i, X i ^ a i`. -/
@[simp] theorem u1EquivariantBasis_apply (a : TauCeti.ArtinExponent N) :
    u1EquivariantBasis R N a = ∏ i : Fin N, MvPolynomial.X i ^ (a i : ℕ) := by
  rw [u1EquivariantBasis, RingHom.basisOfAddEquiv_apply]
  simp only [u1EquivariantRepr, AddEquiv.symm_trans_apply, Finsupp.mapRange.addEquiv_symm,
    Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_single,
    RingEquiv.toAddEquiv_eq_coe, AlgEquiv.symm_toRingEquiv, RingEquiv.coe_toAddEquiv_symm,
    AddEquiv.symm_symm, RingEquiv.coe_toAddEquiv, AlgEquiv.coe_toRingEquiv, map_one]
  exact ((TauCeti.artinMonomialBasis R N).repr_symm_single a 1).trans (by
    simp [TauCeti.artinMonomialBasis_apply])

/-- The `U(1)^N`-equivariant ring `R[X₁, …, X_N]` is free over `R[e₁, …, e_N]`. -/
theorem free_u1EquivariantMap :
    @Module.Free (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) R) _ _
      (u1EquivariantMap R N).toRingHom.toAlgebra.toModule :=
  @Module.Free.of_basis (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) R) _ _
    (u1EquivariantMap R N).toRingHom.toAlgebra.toModule _ (u1EquivariantBasis R N)

/-- Over a nontrivial ring `R`, the `U(1)^N`-equivariant ring `R[X₁, …, X_N]` has rank `N!` over
`R[e₁, …, e_N]`. -/
theorem finrank_u1EquivariantMap [Nontrivial R] :
    @Module.finrank (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) R) _ _
      (u1EquivariantMap R N).toRingHom.toAlgebra.toModule = N.factorial := by
  let _ : Module (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) R) :=
    (u1EquivariantMap R N).toRingHom.toAlgebra.toModule
  rw [Module.finrank_eq_card_basis (u1EquivariantBasis R N), TauCeti.card_artinExponent]

/-- Any ring homomorphism out of `R[X₁, …, X_N]` that sends the Vandermonde determinant to a unit
specializes the universal circle polynomial to a split separable polynomial. -/
theorem isSplitSeparable_map_u1EquivariantMap {S : Type*} [CommRing S]
    (ψ : MvPolynomial (Fin N) R →+* S)
    (hψ : IsUnit (ψ (Matrix.vandermonde (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R)).det)) :
    IsSplitSeparable N
      ((singleLabelPolynomial R N).map (ψ.comp (u1EquivariantMap R N).toRingHom))
      (fun i ↦ ψ (MvPolynomial.X i)) where
  eq_prod := by
    rw [← Polynomial.map_map, map_singleLabelPolynomial_u1EquivariantMap, Polynomial.map_prod]
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  isUnit_sub i j hij := by
    rw [Matrix.det_vandermonde] at hψ
    rw [← map_sub]
    exact isUnit_of_dvd_unit (map_dvd ψ (MvPolynomial.X_sub_X_dvd_vandermonde hij)) hψ

/-- Inverting the Vandermonde determinant makes the `U(1)^N`-equivariant circle polynomial split
separable. -/
theorem isSplitSeparable_localizationAway_det_vandermonde (S : Type*) [CommRing S]
    [Algebra (MvPolynomial (Fin N) R) S]
    [IsLocalization.Away
      (Matrix.vandermonde (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R)).det S] :
    IsSplitSeparable N
      ((singleLabelPolynomial R N).map
        ((algebraMap (MvPolynomial (Fin N) R) S).comp (u1EquivariantMap R N).toRingHom))
      (fun i ↦ algebraMap (MvPolynomial (Fin N) R) S (MvPolynomial.X i)) :=
  isSplitSeparable_map_u1EquivariantMap R N (algebraMap (MvPolynomial (Fin N) R) S)
    (IsLocalization.Away.algebraMap_isUnit
      (Matrix.vandermonde (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R)).det)

end U1Equivariant

section NamedSpecializations

variable (R : Type*) [CommRing R]

/-! ### Khovanov–Rozansky `sl(N)` specialization -/

/-- The specialization attached to `X^N` sends every equivariant parameter `e_k` to `0`. -/
theorem specializationAlgHom_X_pow (N : ℕ) {S : Type*} [CommRing S] [Algebra R S] :
    specializationAlgHom R N (Polynomial.X ^ N : S[X]) = MvPolynomial.aeval 0 := by
  ext i
  have hne : N - (i.val + 1) ≠ N := by omega
  simp [Polynomial.coeff_X_pow, hne]

/-- The integral specialization attached to `X^N` sends every `e_k` to `0`. -/
theorem specialization_X_pow_X (N : ℕ) (i : Fin N) :
    specialization N (Polynomial.X ^ N : R[X]) (MvPolynomial.X i) = 0 := by
  simp [specialization, specializationAlgHom_X_pow]

/-! ### Gornik and graded Gornik specializations -/

/-- The specialization attached to Gornik's polynomial `X^N - 1` sends `e_N` to `(-1)^(N+1)` and
all lower `e_k` to `0`. -/
theorem specializationAlgHom_X_pow_sub_one_X (N : ℕ) {S : Type*} [CommRing S] [Algebra R S]
    (i : Fin N) :
    specializationAlgHom R N (Polynomial.X ^ N - 1 : S[X]) (MvPolynomial.X i) =
      if i.val + 1 = N then (-1 : S) ^ (N + 1) else 0 := by
  rw [specializationAlgHom_X, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right (fun h ↦ by omega : N - (i.val + 1) ≠ N), zero_sub, Polynomial.coeff_one]
  split_ifs with h1 h2
  · rw [h2, pow_succ]
  · omega
  · omega
  · simp

/-- For the graded Gornik polynomial `X^N - β^N` over `R[β]`, where `β` has quantum degree `-2`,
the specialization `ℤ[e₁, …, e_N] →+* R[β]` is homogeneous for quantum degrees. -/
theorem specialization_gradedGornik_mem_quantum (N : ℕ) {d : ℤ} {p : MvPolynomial (Fin N) ℤ}
    (hp : p ∈ coefficientGrading ℤ N d) :
    specialization N (Polynomial.X ^ N - Polynomial.C (Polynomial.X ^ N : R[X])) p ∈
      (MvPolynomial.weightedHomogeneousSubmodule R (fun _ : Unit ↦ (-2 : ℤ)) (-d)).map
        (MvPolynomial.uniqueAlgEquiv R Unit).toLinearMap := by
  let e := MvPolynomial.uniqueAlgEquiv R Unit
  let 𝒜 : ℤ → Submodule R R[X] := fun k ↦
    (MvPolynomial.weightedHomogeneousSubmodule R (fun _ : Unit ↦ (-2 : ℤ)) k).map e.toLinearMap
  have : SetLike.GradedMonoid 𝒜 :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid_map (fun _ : Unit ↦ (-2 : ℤ)) e
  refine (specialization_mem_quantum_iff 𝒜 N _).mpr (fun i ↦ ?_) hp
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right (fun h ↦ by omega : N - (i.val + 1) ≠ N), zero_sub, Polynomial.coeff_C]
  split_ifs with h0
  · have hi : ((i.val + 1 : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast (by omega : i.val + 1 = N)
    refine (𝒜 _).neg_mem ?_
    refine ⟨MvPolynomial.X () ^ N, ?_, by simp [e]⟩
    have hx : (MvPolynomial.X () ^ N : MvPolynomial Unit R).IsWeightedHomogeneous
        (fun _ : Unit ↦ (-2 : ℤ)) (N • (-2 : ℤ)) :=
      (MvPolynomial.isWeightedHomogeneous_X R (fun _ : Unit ↦ (-2 : ℤ)) ()).pow N
    have hdeg : (N : ℕ) • (-2 : ℤ) = -(2 * (i.val + 1 : ℤ)) := by
      rw [nsmul_eq_mul, ← hi]
      push_cast
      ring
    rwa [hdeg] at hx
  · simpa only [neg_zero] using (𝒜 _).zero_mem

/-! ### Krasner's universal traceless specialization -/

/-- Projection sending the `X^(N-1)` coordinate of `Polynomial.freeMonic` to `0`. -/
private def krasnerProj (N : ℕ) : MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin (N - 1)) R :=
  MvPolynomial.aeval fun j : Fin N ↦
    if h : j.val < N - 1 then MvPolynomial.X ⟨j.val, h⟩ else 0

/-- Krasner's universal traceless monic polynomial `X^N + ∑_{i < N-1} a_i X^i` over
`R[a₀, …, a_{N-2}]`, obtained from Mathlib's `Polynomial.freeMonic` by killing the `X^(N-1)`
coefficient. -/
def krasnerPolynomial (N : ℕ) : (MvPolynomial (Fin (N - 1)) R)[X] :=
  (Polynomial.freeMonic R N).map (krasnerProj R N).toRingHom

/-- The coefficients of Krasner's universal traceless polynomial. -/
theorem krasnerPolynomial_coeff (N k : ℕ) :
    (krasnerPolynomial R N).coeff k =
      if h : k < N - 1 then MvPolynomial.X ⟨k, h⟩ else if k = N then 1 else 0 := by
  rw [krasnerPolynomial, Polynomial.coeff_map, Polynomial.coeff_freeMonic]
  by_cases h1 : k < N - 1
  · have h2 : k < N := by omega
    simp [h1, h2, krasnerProj]
  · by_cases h2 : k < N
    · simp [h1, h2, krasnerProj, show k ≠ N by omega]
    · by_cases h3 : k = N <;> simp [h1, h2, h3]

/-- Krasner's universal polynomial is monic. -/
theorem krasnerPolynomial_monic (N : ℕ) : (krasnerPolynomial R N).Monic :=
  (Polynomial.monic_freeMonic R N).map _

/-- Over a nontrivial ring, Krasner's universal polynomial has degree `N`. -/
@[simp] theorem krasnerPolynomial_natDegree [Nontrivial R] (N : ℕ) :
    (krasnerPolynomial R N).natDegree = N :=
  ((Polynomial.monic_freeMonic R N).natDegree_map _).trans (Polynomial.natDegree_freeMonic R N)

/-- For `N ≥ 1`, Krasner's universal polynomial is traceless (its `X^(N-1)` coefficient is `0`). -/
@[simp] theorem krasnerPolynomial_coeff_pred {N : ℕ} (hN : 1 ≤ N) :
    (krasnerPolynomial R N).coeff (N - 1) = 0 := by
  rw [krasnerPolynomial_coeff, dite_eq_right (lt_irrefl _), ite_eq_right (by omega)]

/-- **Universal property of Krasner's ring**: for `N ≥ 1`, `R`-algebra maps from
`R[a₀, …, a_{N-2}]` to `S` correspond bijectively to traceless monic polynomials of degree `N`
over `S`, via `ψ ↦ (krasnerPolynomial R N).map ψ`. -/
def krasnerAlgHomEquivTraceless {N : ℕ} (hN : 1 ≤ N) (S : Type*) [CommRing S] [Algebra R S] :
    (MvPolynomial (Fin (N - 1)) R →ₐ[R] S) ≃
      {p : Polynomial.MonicDegreeEq S N // p.val.coeff (N - 1) = 0} :=
  ({ toFun := fun ψ ↦ ⟨ψ.comp (krasnerProj R N), by simp [krasnerProj]⟩
     invFun := fun φ ↦ φ.val.comp (MvPolynomial.rename (Fin.castLE (Nat.sub_le N 1)))
     left_inv := fun ψ ↦ by
       ext i
       simp [krasnerProj, MvPolynomial.rename_X]
     right_inv := fun φ ↦ by
       apply Subtype.ext
       ext j
       simp only [AlgHom.comp_apply, krasnerProj, MvPolynomial.aeval_X]
       split_ifs with h
       · simp [MvPolynomial.rename_X]
       · have hj : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
         simp [hj, φ.property] } :
      (MvPolynomial (Fin (N - 1)) R →ₐ[R] S) ≃
        {φ : MvPolynomial (Fin N) R →ₐ[R] S // φ (MvPolynomial.X ⟨N - 1, by omega⟩) = 0}).trans
    ((MvPolynomial.mapEquivMonic R S N).subtypeEquiv fun φ ↦ by
      have hlt : N - 1 < N := by omega
      change φ (MvPolynomial.X ⟨N - 1, hlt⟩) = 0 ↔
        ((Polynomial.freeMonic R N).map φ.toRingHom).coeff (N - 1) = 0
      rw [Polynomial.coeff_map, Polynomial.coeff_freeMonic, dite_eq_left hlt,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe])

/-- The forward direction of `krasnerAlgHomEquivTraceless` maps `krasnerPolynomial` along `ψ`. -/
@[simp] theorem krasnerAlgHomEquivTraceless_apply_val {N : ℕ} (hN : 1 ≤ N) {S : Type*}
    [CommRing S] [Algebra R S] (ψ : MvPolynomial (Fin (N - 1)) R →ₐ[R] S) :
    (krasnerAlgHomEquivTraceless R hN S ψ).val.val =
      (krasnerPolynomial R N).map ψ.toRingHom := by
  simp only [krasnerAlgHomEquivTraceless, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Equiv.coe_fn_mk, MvPolynomial.mapEquivMonic, Polynomial.MonicDegreeEq.map_coe,
    Polynomial.MonicDegreeEq.freeMonic_coe, krasnerPolynomial]
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, Polynomial.map_map,
    ← AlgHom.toRingHom_eq_coe, ← AlgHom.toRingHom_eq_coe]

/-- The inverse direction of `krasnerAlgHomEquivTraceless` sends `a_i` to the `i`-th coefficient
of the traceless polynomial. -/
@[simp] theorem krasnerAlgHomEquivTraceless_symm_X {N : ℕ} (hN : 1 ≤ N) {S : Type*}
    [CommRing S] [Algebra R S]
    (p : {p : Polynomial.MonicDegreeEq S N // p.val.coeff (N - 1) = 0}) (i : Fin (N - 1)) :
    (krasnerAlgHomEquivTraceless R hN S).symm p (MvPolynomial.X i) = p.val.val.coeff i.val := by
  simp [krasnerAlgHomEquivTraceless, MvPolynomial.mapEquivMonic, MvPolynomial.rename_X]

/-- Under the quantum grading on `R[a₀, …, a_{N-2}]` with `a_j` in degree `-2(N - j)`,
the specialization to Krasner's universal traceless polynomial is homogeneous. -/
theorem specialization_krasnerPolynomial_mem_quantum (N : ℕ) {d : ℤ}
    {p : MvPolynomial (Fin N) ℤ} (hp : p ∈ coefficientGrading ℤ N d) :
    specialization N (krasnerPolynomial R N) p ∈
      MvPolynomial.weightedHomogeneousSubmodule R
        (fun j : Fin (N - 1) ↦ -(2 * ((N : ℤ) - j.val))) (-d) := by
  let w : Fin (N - 1) → ℤ := fun j ↦ -(2 * ((N : ℤ) - j.val))
  have : SetLike.GradedMonoid (MvPolynomial.weightedHomogeneousSubmodule R w) :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
  refine (specialization_mem_quantum_iff (MvPolynomial.weightedHomogeneousSubmodule R w) N
    (krasnerPolynomial R N)).mpr (fun i ↦ ?_) hp
  rw [krasnerPolynomial_coeff]
  split_ifs with hlt heq
  · have hdeg : w ⟨N - (i.val + 1), hlt⟩ = -(2 * (i.val + 1 : ℤ)) := by
      dsimp [w]
      have hle : i.val + 1 ≤ N := i.isLt
      omega
    rw [← hdeg]
    exact MvPolynomial.isWeightedHomogeneous_X R w ⟨N - (i.val + 1), hlt⟩
  · omega
  · exact (MvPolynomial.weightedHomogeneousSubmodule R w _).zero_mem

/-! ### Lewark–Lobb `ℷ` potential -/

/-- The specialization attached to Lewark–Lobb's potential `X^N - X^(N-1)` sends `e₁` to `1` and
`e_k` to `0` for `k ≥ 2`. -/
theorem specializationAlgHom_X_pow_sub_X_pow_pred {N : ℕ} {S : Type*} [CommRing S]
    [Algebra R S] (i : Fin N) :
    specializationAlgHom R N (Polynomial.X ^ N - Polynomial.X ^ (N - 1) : S[X])
        (MvPolynomial.X i) = if i.val = 0 then 1 else 0 := by
  have hN : 1 ≤ N := i.pos
  rw [specializationAlgHom_X, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right (fun h ↦ by omega : N - (i.val + 1) ≠ N), zero_sub, Polynomial.coeff_X_pow]
  split_ifs with h1 h2
  · simp [h2]
  · omega
  · omega
  · simp

/-! ### Khovanov's rank-two specialization

The rank-two specialization `X^2 - h X - t` is Khovanov's universal rank-two Frobenius extension
(M. Khovanov, *Link homology and Frobenius extensions*, Fund. Math. 190 (2006),
arXiv:math/0411447). -/

/-- At rank `N = 2`, the specialization attached to `X^2 - h X - t` sends `e₁ ↦ h`. -/
theorem specializationAlgHom_rankTwo_X_zero {S : Type*} [CommRing S] [Algebra R S]
    (h t : S) :
    specializationAlgHom R 2 (Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t)
        (MvPolynomial.X 0) = h := by
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]

/-- At rank `N = 2`, the specialization attached to `X^2 - h X - t` sends `e₂ ↦ -t`. -/
theorem specializationAlgHom_rankTwo_X_one {S : Type*} [CommRing S] [Algebra R S]
    (h t : S) :
    specializationAlgHom R 2 (Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t)
        (MvPolynomial.X 1) = -t := by
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]

/-- Mapping the universal rank-two circle polynomial along the specialization attached to
`X^2 - h X - t` recovers `X^2 - h X - t`. -/
theorem map_singleLabelPolynomial_rankTwo {S : Type*} [CommRing S] [Algebra R S] (h t : S) :
    (singleLabelPolynomial R 2).map
        (specializationAlgHom R 2
          (Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t)).toRingHom =
      Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t :=
  map_singleLabelPolynomial_specializationAlgHom R 2
    (by simp [Polynomial.coeff_X_pow])
    (fun i hi ↦ by
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, hi.ne',
        show i ≠ 0 by omega, show i ≠ 1 by omega])

end NamedSpecializations

end TauCeti.CircleAlgebra
