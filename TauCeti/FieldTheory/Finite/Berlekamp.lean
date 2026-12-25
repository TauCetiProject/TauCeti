/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.Algebra.GCDMonoid.Finset
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.ProdXSubC
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.Factors
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Berlekamp's algorithm

Let `K` be a finite field with `q` elements and `f` a polynomial over `K`. Berlekamp's algorithm
finds the irreducible factors of `f` from the solutions `h` of `h ^ q = h` in `K[X] ⧸ (f)`. They
form the subalgebra `TauCeti.FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1`, the
Berlekamp subalgebra of `f`. This file proves the facts on which the algorithm rests.

## Main definitions

* `Polynomial.frobeniusFixedSubalgebraEquiv`: for `f ≠ 0`, the Berlekamp subalgebra is isomorphic
  to the algebra of functions from the monic irreducible factors of `f` to `K`.
* `Polynomial.berlekampMatrix`: for `f` monic of degree `n`, the matrix of the Frobenius
  `a ↦ a ^ q` of `K[X] ⧸ (f)` in the basis `1, x, …, x ^ (n - 1)`.

## Main results

* `Polynomial.prod_gcd_sub_C_eq`: if `f` is monic and `f ∣ h ^ q - h`, then
  `∏ c : K, gcd f (h - C c) = f`.
* `Polynomial.exists_not_isUnit_gcd_sub_C`: if `f ∣ h ^ q - h` and `0 < deg h < deg f`, some
  `gcd f (h - C c)` is neither a unit nor associated to `f`.
* `Polynomial.mk_mem_frobeniusFixedSubalgebra_iff`: the class of `h` is in the Berlekamp
  subalgebra if and only if `h` is congruent to a constant modulo each prime power dividing `f`.
* `Polynomial.finrank_frobeniusFixedSubalgebra_adjoinRoot`: for `f ≠ 0`, the dimension of the
  Berlekamp subalgebra is the number of distinct monic irreducible factors of `f`.
* `Polynomial.rank_berlekampMatrix_sub_one_add_card`: for `f` monic with matrix `Q`, the rank of
  `Q - 1` plus the number of distinct monic irreducible factors of `f` is the degree of `f`.
* `Polynomial.irreducible_iff_rank_berlekampMatrix_sub_one`: a monic squarefree `f` is irreducible
  if and only if the rank of `Q - 1` plus one is the degree of `f`.
* `Polynomial.exists_separates_of_span_eq_top`: a family that spans the Berlekamp subalgebra
  separates any two monic irreducible factors of `f`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997,
  Theorem 4.1, p. 148 (the product of the gcds), p. 149 (nontrivial splitting), pp. 149–150 (the
  number of solutions of `h ^ q = h`), p. 150 (the rank) and p. 151 (separation).
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, §14.8, pp. 401–402 (the subalgebra, the matrix and the irreducibility criterion).
* F. Winkler, *Computer Algebra*, lecture notes, RISC Linz, 2012, Lemma 5.1.1, p. 64, and
  Theorem 5.1.2, p. 65.
* E. R. Berlekamp, Factoring polynomials over large finite fields, *Math. Comp.* 24 (1970),
  713–735.
* B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, commit `be3d095`, files
  `Berlekamp.lean`, `ChineseRemainder.lean` and `Basic.lean` of `POLY/FactorizationAlgorithms`: a
  prior Lean formalization, with the dimension, rank and separation for monic squarefree `f`.

Lidl and Niederreiter, like `lean-POLY`, count the solutions, compute the rank and separate the
factors for squarefree `f`. Here `f` may have repeated factors: the fields `K[X] ⧸ (p)` are replaced
by the local rings `K[X] ⧸ (p ^ e)`, in which the solutions of `a ^ q = a` are still the constants.
-/

public section

open TauCeti UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K]

section Constants

variable [DecidableEq K] {f : K[X]}

/-- The algebra homomorphism that sends a family `c` of constants to the class that is congruent
to `c p` modulo the largest power of `p` that divides `f`, for each `p`. -/
private noncomputable def constantsAlgHom (hf : f ≠ 0) :
    (primeFactors f → K) →ₐ[K] AdjoinRoot f :=
  (AdjoinRoot.equivPiPrimePowers hf).symm.toAlgHom.comp
    (AlgHom.pi fun p ↦ (Algebra.ofId K _).comp (Pi.evalAlgHom K _ p))

private theorem eq_constantsAlgHom_iff (hf : f ≠ 0) (x : AdjoinRoot f) (c : primeFactors f → K) :
    x = constantsAlgHom hf c ↔
      ∀ p, AdjoinRoot.equivPiPrimePowers hf x p = algebraMap K _ (c p) := by
  simp only [constantsAlgHom, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.eq_symm_apply,
    funext_iff, AlgHom.pi_apply, Pi.evalAlgHom_apply, Algebra.ofId_apply]

private theorem constantsAlgHom_injective (hf : f ≠ 0) :
    Function.Injective (constantsAlgHom hf) := by
  refine fun c d hcd ↦ _root_.funext fun p ↦ ?_
  have := AdjoinRoot.isLocalRing_pow_multiplicity p.property
  exact (algebraMap K (AdjoinRoot ((p : K[X]) ^ multiplicity (p : K[X]) f))).injective
    (((eq_constantsAlgHom_iff hf _ c).mp rfl p).symm.trans
      ((eq_constantsAlgHom_iff hf _ d).mp hcd p))

end Constants

variable [Fintype K]

/-! ### Polynomials fixed by the Frobenius modulo `f` -/

/-- The class of `h` in `K[X] ⧸ (f)` is fixed by the Frobenius if and only if `f` divides
`h ^ q - h`, where `q` is the number of elements of `K`. -/
theorem mk_mem_frobeniusFixedSubalgebra_iff_dvd (f h : K[X]) :
    AdjoinRoot.mk f h ∈ FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1 ↔
      f ∣ h ^ Fintype.card K - h := by
  rw [FiniteField.mem_frobeniusFixedSubalgebra, pow_one, Nat.card_eq_fintype_card, ← map_pow,
    AdjoinRoot.mk_eq_mk]

/-- For `g` irreducible, `g ^ e` divides `h ^ q - h`, where `q` is the number of elements of `K`,
if and only if it divides `h - C c` for some `c : K`. -/
theorem pow_dvd_pow_card_sub_iff {g : K[X]} (hg : Irreducible g) (e : ℕ) (h : K[X]) :
    g ^ e ∣ h ^ Fintype.card K - h ↔ ∃ c : K, g ^ e ∣ h - C c := by
  obtain rfl | he := eq_or_ne e 0
  · simp
  have := AdjoinRoot.isLocalRing_pow hg he
  rw [← AdjoinRoot.mk_eq_mk, map_pow, FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
  simp only [Set.mem_range, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← AdjoinRoot.mk_eq_mk,
    eq_comm]

/-- For any `f` and `h`, the class of `h` in `K[X] ⧸ (f)` is fixed by the Frobenius if and only if,
for each power `g ^ e` of an irreducible polynomial that divides `f`, there is a constant `c` with
`g ^ e ∣ h - C c`. For `f = 0` this says that `h` is a constant. -/
theorem mk_mem_frobeniusFixedSubalgebra_iff (f h : K[X]) :
    AdjoinRoot.mk f h ∈ FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1 ↔
      ∀ g : K[X], Irreducible g → ∀ e : ℕ, g ^ e ∣ f → ∃ c : K, g ^ e ∣ h - C c := by
  rw [mk_mem_frobeniusFixedSubalgebra_iff_dvd]
  refine .trans ⟨fun hf g _ e he ↦ he.trans hf, fun H ↦ ?_⟩
    (forall₄_congr fun g hg e _ ↦ pow_dvd_pow_card_sub_iff hg e h)
  obtain rfl | hf := eq_or_ne f 0
  · by_contra h0
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_prime_left (prime_X (R := K))
      fun h1 ↦ h0 (h1 ▸ dvd_rfl)
    exact hn (H X irreducible_X _ (dvd_zero _))
  · exact (dvd_iff_emultiplicity_le hf).mpr fun p hp ↦
      emultiplicity_le_emultiplicity_iff.mpr (H p hp.irreducible)

variable {f h : K[X]}

section DecidableEq

variable [DecidableEq K]

/-! ### The product of the greatest common divisors -/

/-- If `f` divides `h ^ q - h`, where `q` is the number of elements of `K`, then `f` is associated
to the product of the `gcd f (h - C c)` over `c : K`. -/
theorem associated_prod_gcd_sub_C (hh : f ∣ h ^ Fintype.card K - h) :
    Associated (∏ c : K, gcd f (h - C c)) f := by
  refine Finset.associated_prod_gcd_of_dvd_prod (fun a _ b _ hab ↦ ?_)
    (hh.trans (prod_sub_C_eq_pow_card_sub h).symm.dvd)
  exact (isCoprime_sub_C_of_isUnit_sub h (sub_ne_zero.mpr hab).isUnit).isRelPrime

/-- **Berlekamp's identity**: if `f` is monic and divides `h ^ q - h`, where `q` is the number of
elements of `K`, then `f` is the product of the `gcd f (h - C c)` over `c : K`. -/
theorem prod_gcd_sub_C_eq (hf : f.Monic) (hh : f ∣ h ^ Fintype.card K - h) :
    ∏ c : K, gcd f (h - C c) = f := by
  refine eq_of_monic_of_associated (monic_prod_of_monic _ _ fun c _ ↦ ?_) hf
    (associated_prod_gcd_sub_C hh)
  rw [← normalize_gcd]
  exact monic_normalize fun h0 ↦ hf.ne_zero ((gcd_eq_zero_iff _ _).mp h0).1

/-- If `f` divides `h ^ q - h`, where `q` is the number of elements of `K`, and
`0 < deg h < deg f`, then for some `c : K` the divisor `gcd f (h - C c)` of `f` is neither a unit
nor associated to `f`. -/
theorem exists_not_isUnit_gcd_sub_C (hh : f ∣ h ^ Fintype.card K - h) (h0 : 0 < h.natDegree)
    (hlt : h.natDegree < f.natDegree) :
    ∃ c : K, ¬IsUnit (gcd f (h - C c)) ∧ ¬Associated (gcd f (h - C c)) f := by
  by_contra! H
  have hunit (c : K) : IsUnit (gcd f (h - C c)) := by
    refine by_contra fun hc ↦ hlt.not_ge ?_
    have hdvd : f ∣ h - C c := (H c hc).symm.dvd.trans (gcd_dvd_right f _)
    refine (natDegree_le_of_dvd hdvd fun h1 ↦ ?_).trans_eq natDegree_sub_C
    simp [sub_eq_zero.mp h1] at h0
  have hf := (associated_prod_gcd_sub_C hh).isUnit (IsUnit.prod_univ_iff.mpr hunit)
  exact hlt.not_ge ((natDegree_eq_zero_of_isUnit hf).trans_le h.natDegree.zero_le)

/-! ### The structure of the Berlekamp subalgebra -/

private theorem range_constantsAlgHom (hf : f ≠ 0) :
    (constantsAlgHom hf).range = FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1 := by
  ext x
  rw [AlgHom.mem_range, FiniteField.mem_frobeniusFixedSubalgebra, pow_one]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨c, rfl⟩
    have hc : c ^ Nat.card K = c := _root_.funext fun p ↦ by simp [FiniteField.pow_card]
    rw [← map_pow, hc]
  · have H (p : primeFactors f) :
        ∃ c : K, algebraMap K _ c = AdjoinRoot.equivPiPrimePowers hf x p := by
      have := AdjoinRoot.isLocalRing_pow_multiplicity p.property
      refine (FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap _).mp ?_
      simpa only [map_pow, Pi.pow_apply] using
        congrFun (congrArg (AdjoinRoot.equivPiPrimePowers hf) hx) p
    choose c hc using H
    exact ⟨c, ((eq_constantsAlgHom_iff hf x c).mpr fun p ↦ (hc p).symm).symm⟩

/-- For `f ≠ 0`, the subalgebra of `K[X] ⧸ (f)` fixed by the Frobenius is isomorphic to the algebra
of functions from the monic irreducible factors of `f` to `K`. The class of `h` goes to the function
whose value at `p` is the constant congruent to `h` modulo `p`. -/
noncomputable def frobeniusFixedSubalgebraEquiv (hf : f ≠ 0) :
    FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1 ≃ₐ[K] (primeFactors f → K) :=
  ((AlgEquiv.ofInjective (constantsAlgHom hf) (constantsAlgHom_injective hf)).trans
    (Subalgebra.equivOfEq _ _ (range_constantsAlgHom hf))).symm

/-- The class of `h` is the element of the Frobenius-fixed subalgebra of `K[X] ⧸ (f)` with constants
`c` if and only if `h` is congruent to `c p` modulo each power of `p` that divides `f`, for each
monic irreducible factor `p` of `f`. -/
theorem mk_eq_frobeniusFixedSubalgebraEquiv_symm_iff (hf : f ≠ 0) (c : primeFactors f → K)
    (h : K[X]) :
    AdjoinRoot.mk f h = ((frobeniusFixedSubalgebraEquiv hf).symm c : AdjoinRoot f) ↔
      ∀ (p : primeFactors f) (e : ℕ), (p : K[X]) ^ e ∣ f → (p : K[X]) ^ e ∣ h - C (c p) := by
  have hc : ((frobeniusFixedSubalgebraEquiv hf).symm c : AdjoinRoot f) = constantsAlgHom hf c := by
    rw [frobeniusFixedSubalgebraEquiv, AlgEquiv.symm_symm, AlgEquiv.trans_apply,
      Subalgebra.equivOfEq_apply, AlgEquiv.ofInjective_apply]
  rw [hc, eq_constantsAlgHom_iff]
  refine forall_congr' fun p ↦ ?_
  rw [AdjoinRoot.equivPiPrimePowers_mk, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C,
    AdjoinRoot.mk_eq_mk]
  refine ⟨fun H e he ↦ (pow_dvd_pow _ ?_).trans H, fun H ↦ H _ (pow_multiplicity_dvd _ _)⟩
  exact (finiteMultiplicity_of_mem_primeFactors p.property).le_multiplicity_of_pow_dvd he

/-- Let `f ≠ 0` and let `x` be the class of `h` in the Frobenius-fixed subalgebra of `K[X] ⧸ (f)`.
The value of `frobeniusFixedSubalgebraEquiv hf x` at a monic irreducible factor `p` of `f` is the
only constant `c` with `p ∣ h - C c`. -/
theorem frobeniusFixedSubalgebraEquiv_apply_eq_iff (hf : f ≠ 0)
    {x : FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1} {h : K[X]}
    (hx : AdjoinRoot.mk f h = x) (p : primeFactors f) (c : K) :
    frobeniusFixedSubalgebraEquiv hf x p = c ↔ (p : K[X]) ∣ h - C c := by
  have hdvd : (p : K[X]) ∣ h - C (frobeniusFixedSubalgebraEquiv hf x p) := by
    have := (mk_eq_frobeniusFixedSubalgebraEquiv_symm_iff hf (frobeniusFixedSubalgebraEquiv hf x)
      h).mp (by rwa [AlgEquiv.symm_apply_apply]) p 1
    rw [pow_one] at this
    exact this (dvd_of_mem_primeFactors p.property)
  refine ⟨fun hc ↦ hc ▸ hdvd, fun hc ↦ by_contra fun hne ↦ ?_⟩
  refine (irreducible_of_mem_primeFactors p.property).not_dvd_isUnit
    (isUnit_C.mpr (sub_ne_zero.mpr hne).isUnit) ?_
  simpa only [sub_sub_sub_cancel_left, C_sub] using dvd_sub hc hdvd

/-- For `f ≠ 0`, the dimension over `K` of the subalgebra of `K[X] ⧸ (f)` fixed by the Frobenius is
the number of monic irreducible factors of `f`, counted without multiplicity. -/
theorem finrank_frobeniusFixedSubalgebra_adjoinRoot (hf : f ≠ 0) :
    Module.finrank K (FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1) =
      (primeFactors f).card := by
  rw [(frobeniusFixedSubalgebraEquiv hf).toLinearEquiv.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **Separation of the factors**: let the family `b` span the subalgebra of `K[X] ⧸ (f)` fixed by
the Frobenius, and let `g₁ ≠ g₂` be monic irreducible factors of `f`. Then some `b j` is congruent
to different constants modulo `g₁` and `g₂`. For a basis `b` the hypothesis is `b.span_eq`. -/
theorem exists_separates_of_span_eq_top {ι : Type*}
    {b : ι → FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1}
    (hb : Submodule.span K (Set.range b) = ⊤) {g₁ g₂ : K[X]} (hg₁ : g₁ ∈ primeFactors f)
    (hg₂ : g₂ ∈ primeFactors f) (hne : g₁ ≠ g₂) :
    ∃ j : ι, ∀ h : K[X], AdjoinRoot.mk f h = b j →
      ∃ c₁ c₂ : K, c₁ ≠ c₂ ∧ g₁ ∣ h - C c₁ ∧ g₂ ∣ h - C c₂ := by
  have hf : f ≠ 0 := by rintro rfl; simp at hg₁
  let e := frobeniusFixedSubalgebraEquiv hf
  obtain ⟨j, hj⟩ : ∃ j, e (b j) ⟨g₁, hg₁⟩ ≠ e (b j) ⟨g₂, hg₂⟩ := by
    by_contra! H
    have h1 : LinearMap.proj ⟨g₁, hg₁⟩ ∘ₗ e.toLinearMap =
        LinearMap.proj ⟨g₂, hg₂⟩ ∘ₗ e.toLinearMap := LinearMap.ext_on_range hb H
    have h2 := LinearMap.congr_fun h1 (e.symm (Pi.single ⟨g₁, hg₁⟩ 1))
    simp [hne.symm] at h2
  exact ⟨j, fun h hh ↦ ⟨_, _, hj, (frobeniusFixedSubalgebraEquiv_apply_eq_iff hf hh _ _).mp rfl,
    (frobeniusFixedSubalgebraEquiv_apply_eq_iff hf hh _ _).mp rfl⟩⟩

end DecidableEq

/-! ### The Petr–Berlekamp matrix -/

/-- The **Petr–Berlekamp matrix** of a monic polynomial `f` of degree `n` over a finite field with
`q` elements: the matrix of the Frobenius `a ↦ a ^ q` of `K[X] ⧸ (f)` in the basis
`1, x, …, x ^ (n - 1)`. Some authors use the transpose. -/
noncomputable def berlekampMatrix (f : K[X]) (hf : f.Monic) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.powerBasisAux' hf)
    (FiniteField.frobeniusAlgHom K (AdjoinRoot f)).toLinearMap

/-- `berlekampMatrix f hf` is the matrix of the Frobenius in the basis `powerBasisAux' hf`. -/
theorem berlekampMatrix_def (hf : f.Monic) : berlekampMatrix f hf =
    LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.powerBasisAux' hf)
      (FiniteField.frobeniusAlgHom K (AdjoinRoot f)).toLinearMap := (rfl)

/-- The entry of the Petr–Berlekamp matrix of `f` in row `i` and column `j` is the coefficient of
`X ^ i` in the remainder of `X ^ (q * j)` modulo `f`, where `q` is the number of elements of `K`. -/
theorem berlekampMatrix_apply (hf : f.Monic) (i j : Fin f.natDegree) :
    berlekampMatrix f hf i j = (X ^ (Fintype.card K * j) %ₘ f).coeff i := by
  rw [berlekampMatrix_def, LinearMap.toMatrix_apply, AdjoinRoot.powerBasisAux'_apply,
    AlgHom.toLinearMap_apply, FiniteField.frobeniusAlgHom_apply, ← AdjoinRoot.mk_X, ← map_pow,
    ← map_pow, ← pow_mul, mul_comm, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk]

/-- The Petr–Berlekamp matrix of `f` sends the coordinates of `x` in the basis
`1, x, …, x ^ (n - 1)` of `K[X] ⧸ (f)` to those of `x ^ q`. -/
theorem berlekampMatrix_mulVec_repr (hf : f.Monic) (x : AdjoinRoot f) :
    (berlekampMatrix f hf).mulVec ((AdjoinRoot.powerBasisAux' hf).repr x) =
      (AdjoinRoot.powerBasisAux' hf).repr (x ^ Fintype.card K) := by
  rw [berlekampMatrix_def, LinearMap.toMatrix_mulVec_repr, AlgHom.toLinearMap_apply,
    FiniteField.frobeniusAlgHom_apply]

/-- An element of `K[X] ⧸ (f)`, for `f` monic with Petr–Berlekamp matrix `Q`, is fixed by the
Frobenius if and only if its coordinates in the basis `1, x, …, x ^ (n - 1)` are in the kernel of
`Q - 1`. -/
theorem mem_frobeniusFixedSubalgebra_iff_mulVec_repr (hf : f.Monic) (x : AdjoinRoot f) :
    x ∈ FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1 ↔
      (berlekampMatrix f hf - 1).mulVec ((AdjoinRoot.powerBasisAux' hf).repr x) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, berlekampMatrix_mulVec_repr,
    DFunLike.coe_injective.eq_iff, (AdjoinRoot.powerBasisAux' hf).repr.injective.eq_iff,
    FiniteField.mem_frobeniusFixedSubalgebra, pow_one, Nat.card_eq_fintype_card]

/-- For `f` monic with Petr–Berlekamp matrix `Q`, the rank of `Q - 1` plus the number of monic
irreducible factors of `f`, counted without multiplicity, is the degree of `f`. -/
theorem rank_berlekampMatrix_sub_one_add_card [DecidableEq K] (hf : f.Monic) :
    (berlekampMatrix f hf - 1).rank + (primeFactors f).card = f.natDegree := by
  have := hf.finite_adjoinRoot
  let F := (FiniteField.frobeniusAlgHom K (AdjoinRoot f)).toLinearMap
  have hker : Subalgebra.toSubmodule (FiniteField.frobeniusFixedSubalgebra K (AdjoinRoot f) 1) =
      (F - LinearMap.id).ker := by
    rw [FiniteField.frobeniusFixedSubalgebra_def, pow_one, AlgHom.equalizer_toSubmodule,
      LinearMap.eqLocus_eq_ker_sub, AlgHom.toLinearMap_id]
  have hmat : berlekampMatrix f hf - 1 = LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hf)
      (AdjoinRoot.powerBasisAux' hf) (F - LinearMap.id) := by
    rw [map_sub, LinearMap.toMatrix_id, berlekampMatrix_def]
  rw [hmat, LinearMap.rank_toMatrix, ← finrank_frobeniusFixedSubalgebra_adjoinRoot hf.ne_zero,
    ← Subalgebra.finrank_toSubmodule, hker, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' hf), Fintype.card_fin]

/-- A monic squarefree polynomial `f` with Petr–Berlekamp matrix `Q` is irreducible if and only if
the rank of `Q - 1` plus one is the degree of `f`. -/
theorem irreducible_iff_rank_berlekampMatrix_sub_one (hf : f.Monic) (hsq : Squarefree f) :
    Irreducible f ↔ (berlekampMatrix f hf - 1).rank + 1 = f.natDegree := by
  classical
  have h := rank_berlekampMatrix_sub_one_add_card hf
  rw [← card_normalizedFactors_eq_one_iff, ← primeFactors_val_eq_normalizedFactors hsq.isRadical,
    Finset.card_val]
  omega

end Polynomial
