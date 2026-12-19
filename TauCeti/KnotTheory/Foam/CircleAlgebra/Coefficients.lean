/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Grading
public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.Basic
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Specialization
public import TauCeti.KnotTheory.Foam.CircleAlgebra.SplitSeparable
public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import TauCeti.RingTheory.AdjoinRoot.Basic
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
On the `1`-labelled circle algebra, base change identifies the specialized presentation with
`AdjoinRoot P`; at rank `N = 1`, every specialization has circle algebra `S`.

We also record the principal specializations of the universal ring:
* the `U(1)^N`-equivariant ring `R[X₁, …, X_N]`, where `e_k ↦ e_k(X₁, …, X_N)` maps `P_N` to
  `∏ j, (X - C (X j))`, which is free of rank `N!` over `R[e₁, …, e_N]` via the Artin monomial
  basis and becomes split separable after inverting the Vandermonde product;
* Khovanov–Rozansky's undeformed theory (`P = X^N`, killing all `e_k`), Gornik's deformation
  (`P = X^N - 1`, split separable whenever `X^N - 1` factors over a primitive `N`-th root of unity
  and `N` is a unit), graded Gornik (`P = X^N - β^N`), Krasner's universal traceless ring
  (`P = X^N + a_{N-2} X^{N-2} + ⋯ + a₀`), Lewark–Lobb's `ℷ` potential (`P = X^N - X^(N-1)`), and
  the rank-two specialization `P = X^2 - h X - t`.

## Main definitions

* `TauCeti.CircleAlgebra.singleLabelMonic`: `singleLabelPolynomial R N` as a
  `Polynomial.MonicDegreeEq`.
* `TauCeti.CircleAlgebra.specializationAlgHom`, `TauCeti.CircleAlgebra.specialization`: the map
  `e_k ↦ (-1)^k p_k` attached to a polynomial `P`.
* `TauCeti.CircleAlgebra.algHomEquivMonic`, `TauCeti.CircleAlgebra.ringHomEquivMonic`: bijections
  between coefficient maps from `R[e₁, …, e_N]` (or `ℤ[e₁, …, e_N]`) and monic polynomials of
  degree `N`.
* `TauCeti.CircleAlgebra.Specialization.singleLabelEquiv`: identification of the specialized
  `1`-labelled circle algebra with `AdjoinRoot` of the specialized circle polynomial.
* `TauCeti.CircleAlgebra.u1EquivariantMap`, `TauCeti.CircleAlgebra.u1EquivariantBasis`,
  `TauCeti.CircleAlgebra.vandermondeProduct`: the `U(1)^N`-equivariant specialization, its Artin
  basis of rank `N!`, and the Vandermonde product.
* `TauCeti.CircleAlgebra.krasnerPolynomial`, `TauCeti.CircleAlgebra.krasnerAlgHomEquivTraceless`:
  Krasner's universal traceless polynomial and its universal property.

## Main statements

* `TauCeti.CircleAlgebra.map_singleLabelPolynomial_specialization`: for monic `P` of degree `N`,
  mapping `singleLabelPolynomial ℤ N` along `specialization N P` recovers `P`.
* `TauCeti.CircleAlgebra.comp_specialization`: specialization commutes with ring homomorphisms.
* `TauCeti.CircleAlgebra.specialization_mem_quantum_iff`: `specialization N P` is homogeneous for
  quantum degrees (`e_k` in degree `-2k`) iff each `P.coeff (N - k)` lies in degree `-2k`.
* `TauCeti.CircleAlgebra.u1Equivariant_finrank`: the `U(1)^N`-equivariant ring has rank `N!` over
  `R[e₁, …, e_N]`.
* `TauCeti.CircleAlgebra.isSplitSeparable_localizationAway_vandermondeProduct`: inverting the
  Vandermonde product makes the `U(1)^N`-equivariant circle polynomial split separable.
* `TauCeti.CircleAlgebra.isSplitSeparable_X_pow_sub_one`: Gornik's polynomial `X^N - 1` is split
  separable over any domain containing a primitive `N`-th root of unity in which `N` is a unit.

## References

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
open scoped Polynomial TensorProduct

section UniversalRing

variable (R : Type*) [CommRing R] (N : ℕ)

/-- The coefficient of `X ^ (N - (i + 1))` in `singleLabelPolynomial R N` is
`(-1) ^ (i + 1) * e_{i+1}`. -/
@[simp] theorem coeff_singleLabelPolynomial_sub (i : Fin N) :
    (singleLabelPolynomial R N).coeff (N - (i.val + 1)) =
      (-1) ^ (i.val + 1) * MvPolynomial.X i := by
  rw [singleLabelPolynomial_coeff R N (N - (i.val + 1)) (Nat.sub_le _ _)]
  have hsub : N - (N - (i.val + 1)) = i.val + 1 := by omega
  rw [hsub, chernPolynomial_coeff_succ]

/-- The degree-`N` coefficient of `singleLabelPolynomial R N` is `1`. -/
@[simp] theorem singleLabelPolynomial_coeff_self :
    (singleLabelPolynomial R N).coeff N = 1 := by
  rw [singleLabelPolynomial_coeff R N N le_rfl, Nat.sub_self, pow_zero, one_mul,
    chernPolynomial_coeff_zero]

/-- All coefficients of `singleLabelPolynomial R N` above degree `N` vanish. -/
theorem singleLabelPolynomial_coeff_of_gt {i : ℕ} (hi : N < i) :
    (singleLabelPolynomial R N).coeff i = 0 := by
  nontriviality R
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (by rwa [singleLabelPolynomial_natDegree R N])

/-- The universal circle polynomial as a `Polynomial.MonicDegreeEq`. -/
def singleLabelMonic : Polynomial.MonicDegreeEq (MvPolynomial (Fin N) R) N :=
  ⟨singleLabelPolynomial R N, singleLabelPolynomial_coeff_self R N,
    fun _ hi ↦ singleLabelPolynomial_coeff_of_gt R N hi⟩

/-- The underlying polynomial of `singleLabelMonic` is `singleLabelPolynomial`. -/
@[simp] theorem singleLabelMonic_val :
    (singleLabelMonic R N).val = singleLabelPolynomial R N := (rfl)

/-- The explicit sum presentation `X^N + ∑ i : Fin N, (-1)^(i+1) e_{i+1} X^(N-(i+1))` of the
universal circle polynomial `singleLabelPolynomial R N`. -/
theorem singleLabelPolynomial_eq_sum :
    singleLabelPolynomial R N =
      Polynomial.X ^ N +
        ∑ i : Fin N, Polynomial.C ((-1) ^ (i.val + 1) * MvPolynomial.X i) *
          Polynomial.X ^ (N - (i.val + 1)) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < N
  · let j : Fin N := ⟨N - 1 - k, by omega⟩
    have hj : k = N - (j.val + 1) := by dsimp [j]; omega
    rw [ite_eq_right (fun h ↦ absurd h hk.ne), zero_add, Finset.sum_eq_single j]
    · rw [ite_eq_left hj, hj, coeff_singleLabelPolynomial_sub]
    · intro i _ hij
      refine ite_eq_right fun h ↦ hij (Fin.ext ?_)
      dsimp [j]; omega
    · intro hjmem
      exact absurd (Finset.mem_univ j) hjmem
  · have hsum : (∑ i : Fin N, if k = N - (i.val + 1) then
        (-1 : MvPolynomial (Fin N) R) ^ (i.val + 1) * MvPolynomial.X i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
    rw [hsum, add_zero]
    split_ifs with heq
    · rw [heq]; exact singleLabelPolynomial_coeff_self R N
    · exact singleLabelPolynomial_coeff_of_gt R N (by omega)

/-- Mapping coefficients of the universal circle polynomial along `MvPolynomial.map f` yields the
universal circle polynomial over the target ring. -/
@[simp] theorem map_map_singleLabelPolynomial {S : Type*} [CommRing S] (f : R →+* S) :
    (singleLabelPolynomial R N).map (MvPolynomial.map f) = singleLabelPolynomial S N := by
  simp only [singleLabelPolynomial_eq_sum, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_neg, Polynomial.map_one, map_mul, map_pow, map_neg, map_one,
    MvPolynomial.map_X]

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

private theorem freeToEquiv_X (j : Fin N) :
    freeToEquiv R N (MvPolynomial.X j) =
      (-1 : MvPolynomial (Fin N) R) ^ (N - j.val) * MvPolynomial.X j.rev := by
  simp [freeToEquiv]

private theorem map_freeMonic_freeToEquiv :
    (Polynomial.freeMonic R N).map (freeToEquiv R N).toAlgHom.toRingHom =
      singleLabelPolynomial R N := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [Polynomial.coeff_map, Polynomial.coeff_freeMonic]
  split_ifs with hk hkn
  · let j : Fin N := ⟨k, hk⟩
    have hsub : N - (j.rev.val + 1) = k := by simp only [j, Fin.val_rev]; omega
    have hpow : N - j.val = j.rev.val + 1 := by simp only [j, Fin.val_rev]; omega
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toAlgHom]
    rw [freeToEquiv_X R N j, hpow, ← hsub, coeff_singleLabelPolynomial_sub]
  · subst hkn; simp
  · rw [map_zero, singleLabelPolynomial_coeff_of_gt R N (by omega)]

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
  have hcomp : (φ.comp (freeToEquiv R N).toAlgHom).toRingHom =
      φ.toRingHom.comp (freeToEquiv R N).toAlgHom.toRingHom := rfl
  rw [hcomp, ← Polynomial.map_map, map_freeMonic_freeToEquiv]

/-- The inverse of `algHomEquivMonic` is `specializationAlgHom`. -/
@[simp] theorem algHomEquivMonic_symm_apply {S : Type*} [CommRing S] [Algebra R S]
    (P : Polynomial.MonicDegreeEq S N) :
    (algHomEquivMonic R N S).symm P = specializationAlgHom R N P.val := by
  refine (algHomEquivMonic R N S).injective ?_
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [algHomEquivMonic_apply_val]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [Polynomial.coeff_map]
  by_cases hk : k < N
  · let j : Fin N := ⟨N - 1 - k, by omega⟩
    have hj : N - (j.val + 1) = k := by dsimp [j]; omega
    rw [← hj, coeff_singleLabelPolynomial_sub, map_mul, map_pow, map_neg, map_one,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, specializationAlgHom_X, ← mul_assoc, ← mul_pow]
    simp
  · rw [P.coeff_of_ge k (not_lt.mp hk)]
    split_ifs with hkn
    · subst hkn; simp
    · rw [singleLabelPolynomial_coeff_of_gt R N (by omega), map_zero]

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

/-- Mapping `singleLabelPolynomial R N` along `specializationAlgHom R N P` recovers `P` whenever
`P` is monic of degree `N`. -/
theorem map_singleLabelPolynomial_specializationAlgHom {S : Type*} [CommRing S] [Algebra R S]
    {P : S[X]} (hP : P.Monic) (hN : P.natDegree = N) :
    (singleLabelPolynomial R N).map (specializationAlgHom R N P).toRingHom = P := by
  let Q : Polynomial.MonicDegreeEq S N := Polynomial.MonicDegreeEq.mk P hP hN
  have h := congrArg Subtype.val ((algHomEquivMonic R N S).apply_symm_apply Q)
  simpa only [algHomEquivMonic_apply_val, algHomEquivMonic_symm_apply, Q,
    Polynomial.MonicDegreeEq.mk_coe] using h

/-- Mapping the universal circle polynomial `singleLabelPolynomial ℤ N` along `specialization N P`
recovers `P` whenever `P` is monic of degree `N`. -/
theorem map_singleLabelPolynomial_specialization {R : Type*} [CommRing R] {N : ℕ}
    {P : R[X]} (hP : P.Monic) (hN : P.natDegree = N) :
    (singleLabelPolynomial ℤ N).map (specialization N P) = P :=
  map_singleLabelPolynomial_specializationAlgHom ℤ N hP hN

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

section CircleAlgebraBaseChange

variable (R S : Type*) [CommRing R] [CommRing S]

/-- For `N > 0`, the specialized `1`-labelled circle algebra is canonically isomorphic to
`AdjoinRoot` of the specialized circle polynomial, sending `c 0` to `AdjoinRoot.root`. -/
def Specialization.singleLabelEquiv (N : ℕ) (hN : 0 < N) [Algebra (MvPolynomial (Fin N) R) S] :
    Specialization 1
        (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (MvPolynomial.X i)) ≃ₐ[S]
      AdjoinRoot ((singleLabelPolynomial R N).map (algebraMap (MvPolynomial (Fin N) R) S)) :=
  (baseChangeEquiv (R := R) (S := S) (N := N) (a := 1)).symm.trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl (CircleAlgebra.singleLabelEquiv R N hN)).trans <|
      AdjoinRoot.algebraTensorAlgEquiv S (singleLabelPolynomial R N)

/-- `Specialization.singleLabelEquiv` sends the Chern class `c 0` to the root of the specialized
circle polynomial. -/
@[simp] theorem Specialization.singleLabelEquiv_c (N : ℕ) (hN : 0 < N)
    [Algebra (MvPolynomial (Fin N) R) S] :
    Specialization.singleLabelEquiv R S N hN
        (Specialization.c 1
          (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (MvPolynomial.X i)) 0) =
      AdjoinRoot.root
        ((singleLabelPolynomial R N).map (algebraMap (MvPolynomial (Fin N) R) S)) := by
  rw [← baseChangeEquiv_tmul_c (R := R) (S := S) (N := N) (a := 1) 0,
    Specialization.singleLabelEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply]
  simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, CircleAlgebra.singleLabelEquiv_c,
    AdjoinRoot.algebraTensorAlgEquiv_one_tmul_root]

/-- At rank `N = 1`, the universal circle polynomial is `X - e₁`. -/
theorem singleLabelPolynomial_one :
    singleLabelPolynomial R 1 = Polynomial.X - Polynomial.C (MvPolynomial.X 0) := by
  rw [singleLabelPolynomial_eq_sum]
  simp [sub_eq_add_neg]

/-- At rank `N = 1`, the universal `1`-labelled circle algebra is canonically isomorphic to the
coefficient ring `Λ₁ = R[e₁]`, sending `c 0` to `e₁`. -/
def singleLabelEquivRankOne :
    CircleAlgebra R 1 1 ≃ₐ[MvPolynomial (Fin 1) R] MvPolynomial (Fin 1) R :=
  AlgEquiv.ofAlgHom
    (CircleAlgebra.lift (R := R) (N := 1) (a := 1) (fun _ : Fin 1 ↦ MvPolynomial.X 0)
      (fun j : Fin 0 ↦ j.elim0) (by simp [chernPolynomial_fin_one]))
    (Algebra.ofId (MvPolynomial (Fin 1) R) (CircleAlgebra R 1 1))
    (by ext)
    (by
      refine CircleAlgebra.hom_ext (R := R) (N := 1) (a := 1) (S := CircleAlgebra R 1 1)
        (fun i ↦ ?_) (fun j ↦ j.elim0)
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hrel := CircleAlgebra.coeff_mul_chernPolynomial (R := R) (N := 1) (a := 1) 0
      have h0 : chernPolynomial (b (R := R) (N := 1) (a := 1)) = 1 := chernPolynomial_fin_zero _
      rw [h0, mul_one, chernPolynomial_coeff_succ] at hrel
      simpa [e_def] using hrel.symm)

/-- `singleLabelEquivRankOne` sends `c 0` to `e₁`. -/
@[simp] theorem singleLabelEquivRankOne_c :
    singleLabelEquivRankOne R (c 0) = MvPolynomial.X 0 := by
  simp [singleLabelEquivRankOne]

/-- At rank `N = 1`, every specialization has circle algebra isomorphic to the coefficient ring `S`,
sending `c 0` to the specialized parameter `e 0`. -/
def Specialization.rankOneEquiv (e : Fin 1 → S) : Specialization 1 e ≃ₐ[S] S :=
  AlgEquiv.ofAlgHom
    (Specialization.lift 1 e (fun _ : Fin 1 ↦ e 0) (fun j : Fin 0 ↦ j.elim0) (fun r ↦ by
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr
      rw [chernPolynomial_fin_zero, mul_one]
      exact chernPolynomial_coeff_succ (fun _ : Fin 1 ↦ e 0) 0))
    (Algebra.ofId S (Specialization 1 e))
    (by ext)
    (by
      refine Specialization.hom_ext 1 e (fun i ↦ ?_) (fun j ↦ j.elim0)
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hrel := Specialization.coeff_mul_chernPolynomial 1 e 0
      have h0 : chernPolynomial (Specialization.b 1 e) = 1 := chernPolynomial_fin_zero _
      rw [h0, mul_one, chernPolynomial_coeff_succ] at hrel
      simpa using hrel.symm)

/-- `Specialization.rankOneEquiv` sends `c 0` to `e 0`. -/
@[simp] theorem Specialization.rankOneEquiv_c (e : Fin 1 → S) :
    Specialization.rankOneEquiv S e (Specialization.c 1 e 0) = e 0 := by
  simp [Specialization.rankOneEquiv]

end CircleAlgebraBaseChange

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
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [Polynomial.coeff_map]
  by_cases hk : k < N
  · let i : Fin N := ⟨N - 1 - k, by omega⟩
    have hi : N - (i.val + 1) = k := by dsimp [i]; omega
    have hpow : N - k = i.val + 1 := by dsimp [i]; omega
    rw [← hi, coeff_singleLabelPolynomial_sub, map_mul, map_pow, map_neg, map_one,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, u1EquivariantMap_X,
      MvPolynomial.prod_X_sub_C_coeff R (Fin N) (k := N - (i.val + 1)) (by simp)]
    simp only [Fintype.card_fin, hi, hpow]
  · by_cases hkn : k = N
    · rw [hkn, singleLabelPolynomial_coeff_self, map_one,
        MvPolynomial.prod_X_sub_C_coeff R (Fin N) (k := N) (by simp)]
      simp
    · rw [singleLabelPolynomial_coeff_of_gt R N (by omega), map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by
        calc (∏ j : Fin N, (Polynomial.X - Polynomial.C (MvPolynomial.X j :
              MvPolynomial (Fin N) R))).natDegree
            ≤ ∑ j : Fin N, (Polynomial.X - Polynomial.C (MvPolynomial.X j :
              MvPolynomial (Fin N) R)).natDegree := Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _ : Fin N, 1 := Finset.sum_le_sum
              (f := fun j : Fin N ↦ (Polynomial.X - Polynomial.C
                (MvPolynomial.X j : MvPolynomial (Fin N) R)).natDegree)
              fun j _ ↦ Polynomial.natDegree_X_sub_C_le _
          _ = N := by simp
          _ < k := by omega)).symm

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
  have h := (MvPolynomial.WeightedHomogeneousSubmodule.map_mem_iff
    (fun i : Fin N ↦ 2 * (i.val + 1 : ℤ))
    (MvPolynomial.weightedHomogeneousSubmodule ℤ (fun _ : Fin N ↦ (-2 : ℤ)))
    (-AddMonoidHom.id ℤ) (u1EquivariantMap ℤ N).toRingHom).mpr (fun i ↦ ?_) hp
  · exact h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, u1EquivariantMap_X,
      AddMonoidHom.neg_apply, AddMonoidHom.id_apply]
    have hes := (MvPolynomial.isHomogeneous_esymm (σ := Fin N) (R := ℤ) (i.val + 1)).comp_weight
      (AddMonoidHom.mk' (fun n : ℕ ↦ (n : ℤ) * (-2)) fun a b ↦ by push_cast; ring)
    have hw : (AddMonoidHom.mk' (fun n : ℕ ↦ (n : ℤ) * (-2)) (fun a b ↦ by push_cast; ring) ∘
        (1 : Fin N → ℕ)) = fun _ : Fin N ↦ (-2 : ℤ) := by
      funext j; simp
    have hd : (AddMonoidHom.mk' (fun n : ℕ ↦ (n : ℤ) * (-2)) (fun a b ↦ by push_cast; ring))
        (i.val + 1) = -(2 * (i.val + 1 : ℤ)) := by
      simp only [AddMonoidHom.mk'_apply]; push_cast; ring
    rw [hw, hd] at hes
    exact hes

/-- Coordinate map transporting `artinMonomialBasis` from the symmetric subalgebra to
`R[e₁, …, e_N]` along `esymmAlgEquiv`. -/
private def u1EquivariantRepr :
    MvPolynomial (Fin N) R ≃+ (TauCeti.ArtinExponent N →₀ MvPolynomial (Fin N) R) :=
  (TauCeti.artinMonomialBasis R N).repr.toAddEquiv.trans
    (Finsupp.mapRange.addEquiv
      (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).symm.toAddEquiv)

private theorem u1EquivariantRepr_mul (p q : MvPolynomial (Fin N) R) :
    u1EquivariantRepr R N ((u1EquivariantMap R N).toRingHom p * q) =
      p • u1EquivariantRepr R N q := by
  let e := MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)
  have hmul : (u1EquivariantMap R N).toRingHom p * q = e p • q := by
    simp [u1EquivariantMap, e, Subalgebra.smul_def, MvPolynomial.esymmAlgEquiv_apply]
  have hrep : (TauCeti.artinMonomialBasis R N).repr.toAddEquiv (e p • q) =
      e p • (TauCeti.artinMonomialBasis R N).repr.toAddEquiv q :=
    map_smul (TauCeti.artinMonomialBasis R N).repr (e p) q
  apply Finsupp.ext
  intro a
  rw [u1EquivariantRepr, AddEquiv.trans_apply, AddEquiv.trans_apply, hmul, hrep]
  simp only [Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_apply, smul_apply, smul_eq_mul]
  exact (map_mul e.symm (e p) ((TauCeti.artinMonomialBasis R N).repr q a)).trans
    (by rw [e.symm_apply_apply]; rfl)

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
    Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_single]
  have hone : (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).symm.toAddEquiv.symm 1 =
      1 := map_one (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N))
  rw [hone]
  exact ((TauCeti.artinMonomialBasis R N).repr_symm_single a 1).trans (by
    simp [TauCeti.artinMonomialBasis_apply])

/-- The `U(1)^N`-equivariant ring `R[X₁, …, X_N]` is free over `R[e₁, …, e_N]`. -/
theorem u1Equivariant_free :
    @Module.Free (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) R) _ _
      (u1EquivariantMap R N).toRingHom.toAlgebra.toModule :=
  @Module.Free.of_basis (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) R) _ _
    (u1EquivariantMap R N).toRingHom.toAlgebra.toModule _ (u1EquivariantBasis R N)

/-- Over a nontrivial ring `R`, the `U(1)^N`-equivariant ring `R[X₁, …, X_N]` has rank `N!` over
`R[e₁, …, e_N]`. -/
theorem u1Equivariant_finrank [Nontrivial R] :
    @Module.finrank (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) R) _ _
      (u1EquivariantMap R N).toRingHom.toAlgebra.toModule = N.factorial := by
  let _ : Module (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) R) :=
    (u1EquivariantMap R N).toRingHom.toAlgebra.toModule
  rw [Module.finrank_eq_card_basis (u1EquivariantBasis R N), TauCeti.card_artinExponent]

/-- The Vandermonde product `∏_{i < j} (X_j - X_i)` in `R[X₁, …, X_N]`. -/
def vandermondeProduct : MvPolynomial (Fin N) R :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)

/-- Unfolding the Vandermonde product. -/
theorem vandermondeProduct_def :
    vandermondeProduct R N =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i) := (rfl)

/-- Any ring homomorphism out of `R[X₁, …, X_N]` that sends the Vandermonde product to a unit
specializes the universal circle polynomial to a split separable polynomial. -/
theorem isSplitSeparable_map_u1EquivariantMap {S : Type*} [CommRing S]
    (ψ : MvPolynomial (Fin N) R →+* S) (hψ : IsUnit (ψ (vandermondeProduct R N))) :
    IsSplitSeparable N
      ((singleLabelPolynomial R N).map (ψ.comp (u1EquivariantMap R N).toRingHom))
      (fun i ↦ ψ (MvPolynomial.X i)) where
  eq_prod := by
    rw [← Polynomial.map_map, map_singleLabelPolynomial_u1EquivariantMap, Polynomial.map_prod]
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  isUnit_sub i j hij := by
    simp only [vandermondeProduct, map_prod, map_sub, IsUnit.prod_iff] at hψ
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h := hψ i (Finset.mem_univ i) j (Finset.mem_Ioi.mpr hlt)
      simpa only [neg_sub] using h.neg
    · exact hψ j (Finset.mem_univ j) i (Finset.mem_Ioi.mpr hgt)

/-- Inverting the Vandermonde product makes the `U(1)^N`-equivariant circle polynomial split
separable. -/
theorem isSplitSeparable_localizationAway_vandermondeProduct (S : Type*) [CommRing S]
    [Algebra (MvPolynomial (Fin N) R) S] [IsLocalization.Away (vandermondeProduct R N) S] :
    IsSplitSeparable N
      ((singleLabelPolynomial R N).map
        ((algebraMap (MvPolynomial (Fin N) R) S).comp (u1EquivariantMap R N).toRingHom))
      (fun i ↦ algebraMap (MvPolynomial (Fin N) R) S (MvPolynomial.X i)) :=
  isSplitSeparable_map_u1EquivariantMap R N (algebraMap (MvPolynomial (Fin N) R) S)
    (IsLocalization.Away.algebraMap_isUnit (vandermondeProduct R N))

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

/-- If `X^N - 1 = ∏ i : Fin N, (X - C (ζ^i))` in `R[X]` and `N` is a unit in `R`, then `X^N - 1`
is split separable with roots `ζ^i`. -/
theorem isSplitSeparable_X_pow_sub_one_of_eq_prod {N : ℕ} {ζ : R}
    (hprod : (Polynomial.X ^ N - 1 : R[X]) = ∏ i : Fin N, (Polynomial.X - Polynomial.C (ζ ^ i.val)))
    (hu : IsUnit (N : R)) :
    IsSplitSeparable N (Polynomial.X ^ N - 1) (fun i : Fin N ↦ ζ ^ i.val) where
  eq_prod := hprod
  isUnit_sub i j hij := by
    have hζN : ζ ^ N = 1 := by
      rcases eq_or_ne N 1 with rfl | hN1
      · exact absurd (Subsingleton.elim i j) hij
      · have hlt : 1 < N := by have := i.isLt; omega
        have h1 := congrArg (Polynomial.eval ζ) hprod
        have hzero : (∏ k : Fin N, (ζ - ζ ^ k.val)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (⟨1, hlt⟩ : Fin N)) (by simp)
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_prod, Polynomial.eval_C, hzero] at h1
        exact sub_eq_zero.mp h1
    have hζunit : IsUnit ζ := by
      have hNpos : 0 < N := Fin.pos i
      refine IsUnit.of_mul_eq_one (ζ ^ (N - 1)) ?_
      rw [← pow_succ', Nat.sub_add_cancel hNpos, hζN]
    have hd := congrArg (fun p ↦ p.derivative.eval (ζ ^ i.val)) hprod
    have hnodal : Polynomial.eval (ζ ^ i.val)
        (Polynomial.derivative (∏ k : Fin N, (Polynomial.X - Polynomial.C (ζ ^ k.val)))) =
        ∏ k ∈ Finset.univ.erase i, (ζ ^ i.val - ζ ^ k.val) := by
      have h := Lagrange.eval_nodal_derivative_eval_node_eq (s := Finset.univ)
        (v := fun k : Fin N ↦ ζ ^ k.val) (Finset.mem_univ i)
      rw [Lagrange.eval_nodal] at h
      exact h
    rw [hnodal] at hd
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at hd
    have hunit_prod : IsUnit (∏ k ∈ Finset.univ.erase i, (ζ ^ i.val - ζ ^ k.val)) := by
      rw [← hd]
      exact hu.mul ((hζunit.pow i.val).pow (N - 1))
    exact (IsUnit.prod_iff.mp hunit_prod) j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

/-- Over any domain containing a primitive `N`-th root of unity `ζ` in which `N` is a unit,
Gornik's polynomial `X^N - 1` is split separable with roots `ζ^i`. -/
theorem isSplitSeparable_X_pow_sub_one [IsDomain R] {N : ℕ} (hN : 0 < N) {ζ : R}
    (hζ : IsPrimitiveRoot ζ N) (hu : IsUnit (N : R)) :
    IsSplitSeparable N (Polynomial.X ^ N - 1) (fun i : Fin N ↦ ζ ^ i.val) := by
  classical
  refine isSplitSeparable_X_pow_sub_one_of_eq_prod R ?_ hu
  rw [Polynomial.X_pow_sub_one_eq_prod hN hζ]
  have hinj : Function.Injective (fun i : Fin N ↦ ζ ^ i.val) := fun a b hab ↦
    Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr a.isLt) (Finset.mem_range.mpr b.isLt) hab)
  have himg : (Finset.univ : Finset (Fin N)).image (fun i : Fin N ↦ ζ ^ i.val) =
      Polynomial.nthRootsFinset N (1 : R) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.mem_nthRootsFinset hN, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  rw [← himg, Finset.prod_image fun _ _ _ _ hab ↦ hinj hab]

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

/-- Krasner's universal traceless monic polynomial `X^N + ∑_{i < N-1} a_i X^i` over
`R[a₀, …, a_{N-2}]`. -/
def krasnerPolynomial (N : ℕ) : (MvPolynomial (Fin (N - 1)) R)[X] :=
  Polynomial.X ^ N +
    ∑ i : Fin (N - 1), Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i.val

/-- The coefficients of Krasner's universal traceless polynomial. -/
theorem krasnerPolynomial_coeff (N k : ℕ) :
    (krasnerPolynomial R N).coeff k =
      if h : k < N - 1 then MvPolynomial.X ⟨k, h⟩ else if k = N then 1 else 0 := by
  simp only [krasnerPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero]
  by_cases h : k < N - 1
  · rw [ite_eq_right (fun heq ↦ by omega), zero_add, dite_eq_left h, Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi
      exact ite_eq_right fun heq ↦ hi (Fin.ext heq.symm)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right h, Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega), add_zero]

/-- Krasner's universal polynomial is monic. -/
theorem krasnerPolynomial_monic (N : ℕ) : (krasnerPolynomial R N).Monic := by
  nontriviality R
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one N ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [krasnerPolynomial_coeff, dite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [krasnerPolynomial_coeff, dite_eq_right (by omega), ite_eq_left rfl]

/-- Over a nontrivial ring, Krasner's universal polynomial has degree `N`. -/
@[simp] theorem krasnerPolynomial_natDegree [Nontrivial R] (N : ℕ) :
    (krasnerPolynomial R N).natDegree = N :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
      rw [krasnerPolynomial_coeff, dite_eq_right (by omega), ite_eq_right (by omega)])
    (by rw [krasnerPolynomial_coeff, dite_eq_right (by omega), ite_eq_left rfl]; exact one_ne_zero)

/-- For `N ≥ 1`, Krasner's universal polynomial is traceless (its `X^(N-1)` coefficient is `0`). -/
@[simp] theorem krasnerPolynomial_coeff_pred {N : ℕ} (hN : 1 ≤ N) :
    (krasnerPolynomial R N).coeff (N - 1) = 0 := by
  rw [krasnerPolynomial_coeff, dite_eq_right (lt_irrefl _), ite_eq_right (by omega)]

/-- **Universal property of Krasner's ring**: for `N ≥ 1`, `R`-algebra maps from
`R[a₀, …, a_{N-2}]` to `S` correspond bijectively to traceless monic polynomials of degree `N`
over `S`, via `ψ ↦ (krasnerPolynomial R N).map ψ`. -/
def krasnerAlgHomEquivTraceless {N : ℕ} (hN : 1 ≤ N) (S : Type*) [CommRing S] [Algebra R S] :
    (MvPolynomial (Fin (N - 1)) R →ₐ[R] S) ≃
      {p : Polynomial.MonicDegreeEq S N // p.val.coeff (N - 1) = 0} where
  toFun ψ := ⟨⟨(krasnerPolynomial R N).map ψ.toRingHom,
    by rw [Polynomial.coeff_map, krasnerPolynomial_coeff, dite_eq_right (by omega),
      ite_eq_left rfl, map_one],
    fun i hi ↦ by
      rw [Polynomial.coeff_map, krasnerPolynomial_coeff, dite_eq_right (by omega),
        ite_eq_right hi.ne', map_zero]⟩,
    by rw [Polynomial.coeff_map, krasnerPolynomial_coeff_pred R hN, map_zero]⟩
  invFun p := MvPolynomial.aeval fun i : Fin (N - 1) ↦ p.val.val.coeff i.val
  left_inv ψ := by
    ext i
    simp [krasnerPolynomial_coeff]
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [Polynomial.coeff_map, krasnerPolynomial_coeff]
    split_ifs with h1 h2
    · simp
    · subst h2; simpa using p.val.property.1.symm
    · rw [map_zero]
      by_cases hpred : k = N - 1
      · subst hpred; exact p.property.symm
      · exact (p.val.property.2 k (by omega)).symm

/-- The forward direction of `krasnerAlgHomEquivTraceless` maps `krasnerPolynomial` along `ψ`. -/
@[simp] theorem krasnerAlgHomEquivTraceless_apply_val {N : ℕ} (hN : 1 ≤ N) {S : Type*}
    [CommRing S] [Algebra R S] (ψ : MvPolynomial (Fin (N - 1)) R →ₐ[R] S) :
    (krasnerAlgHomEquivTraceless R hN S ψ).val.val =
      (krasnerPolynomial R N).map ψ.toRingHom := (rfl)

/-- The inverse direction of `krasnerAlgHomEquivTraceless` sends `a_i` to the `i`-th coefficient
of the traceless polynomial. -/
@[simp] theorem krasnerAlgHomEquivTraceless_symm_X {N : ℕ} (hN : 1 ≤ N) {S : Type*}
    [CommRing S] [Algebra R S]
    (p : {p : Polynomial.MonicDegreeEq S N // p.val.coeff (N - 1) = 0}) (i : Fin (N - 1)) :
    (krasnerAlgHomEquivTraceless R hN S).symm p (MvPolynomial.X i) = p.val.val.coeff i.val :=
  MvPolynomial.aeval_X _ i

/-- Under the quantum grading on `R[a₀, …, a_{N-2}]` with `a_j` in degree `-2(N - j)`,
the specialization to Krasner's universal traceless polynomial is homogeneous. -/
theorem specialization_krasner_mem_quantum (N : ℕ) {d : ℤ}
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

/-! ### Lewark–Lobb `ℷ` potential and rank-two specializations -/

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

/-- At rank `N = 2`, the universal circle polynomial is `X^2 - e₁ X + e₂`. -/
theorem singleLabelPolynomial_two :
    singleLabelPolynomial R 2 =
      Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 1) := by
  rw [singleLabelPolynomial_eq_sum, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub, pow_one, neg_one_sq,
    one_mul, neg_mul, map_neg]
  ring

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
      Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t := by
  rw [singleLabelPolynomial_two, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, specializationAlgHom_rankTwo_X_zero,
    specializationAlgHom_rankTwo_X_one, map_neg, sub_eq_add_neg, sub_eq_add_neg]

end NamedSpecializations

end TauCeti.CircleAlgebra
