/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import TauCeti.Analysis.Normed.Field.UnitsBall
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean

/-!
# Eigenvalues of matrices upper unitriangular modulo an ideal

Let `I` be an ideal of a commutative ring `R` and let `g ∈ GL_m(R)` be upper unitriangular
modulo `I`, that is, `g` lies in `TauCeti.upperUnitriangularCongruenceSubgroup m I`. Then the
characteristic polynomial of `g` is `(X - 1) ^ m` modulo `I`
(`TauCeti.map_charpoly_eq_X_sub_one_pow_of_mem_upperUnitriangularCongruenceSubgroup`), and its
characteristic polynomial shifted to `X + 1` is weakly Eisenstein at `I`.

Map `g` to an ultrametric normed field `K` by a ring homomorphism `φ` with `‖φ x‖ ≤ r` on `I`.
Then `‖φ x‖ ≤ 1` on `I` as well, since `I` contains the powers of its elements. The characteristic
polynomial of `g` shifted to `X + 1` is congruent to `X ^ m`, so its lower coefficients have norm
at most `r` and at most one, and every eigenvalue `ν` of the image of `g` satisfies
`‖ν - 1‖ ^ m ≤ r`
(`TauCeti.norm_sub_one_pow_le_of_mem_spectrum_of_mem_upperUnitriangularCongruenceSubgroup`).
If moreover `r ^ (p - 1) < ‖p‖ ^ m` for a prime `p` with `‖p‖ < 1`, the eigenvalues lie in the
torsion-free group `TauCeti.unitsBallSubgroup` of units near one, so they generate a torsion-free
subgroup of `Kˣ`.

The main case is the pro-`ℓ` Iwahori subgroup, treated in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Eigenvalue`.

## Main results

* `TauCeti.map_charpoly_eq_X_sub_one_pow_of_mem_upperUnitriangularCongruenceSubgroup`: the
  characteristic polynomial of an upper unitriangular matrix modulo `I` is `(X - 1) ^ m`
  modulo `I`.
* `TauCeti.isWeaklyEisensteinAt_charpoly_comp_of_mem_upperUnitriangularCongruenceSubgroup`: its
  shift to `X + 1` is weakly Eisenstein at `I`.
* `TauCeti.norm_sub_one_pow_le_of_mem_spectrum_of_mem_upperUnitriangularCongruenceSubgroup`:
  the eigenvalue bound `‖ν - 1‖ ^ m ≤ r`.
* `TauCeti.isMulTorsionFree_closure_spectrum_of_mem_upperUnitriangularCongruenceSubgroup`: the
  eigenvalues generate a torsion-free group when `r ^ (p - 1) < ‖p‖ ^ m`.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Abelian surfaces over totally real fields are
  potentially modular*, Publ. Math. IHÉS 134 (2021), Lemma 7.8.3.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {m : Type*} [Fintype m] [LinearOrder m] {R : Type*} [CommRing R] {I : Ideal R}

/-- **The characteristic polynomial of an upper unitriangular matrix modulo `I`.** If `g` is
upper unitriangular modulo `I`, its characteristic polynomial is `(X - 1) ^ m` modulo `I`. -/
theorem map_charpoly_eq_X_sub_one_pow_of_mem_upperUnitriangularCongruenceSubgroup {g : GL m R}
    (hg : g ∈ upperUnitriangularCongruenceSubgroup m I) :
    (g : Matrix m m R).charpoly.map (Ideal.Quotient.mk I) = (X - 1) ^ Fintype.card m := by
  have hu := (UpperUnitriangularGroup.mem_iff.mp (map_mem_upperUnitriangularGroup_iff.mpr hg))
  have hmap : (g : Matrix m m R).map (Ideal.Quotient.mk I) =
      (GeneralLinearGroup.map (Ideal.Quotient.mk I) g : Matrix m m (R ⧸ I)) := by
    ext i j
    exact (GeneralLinearGroup.map_apply (Ideal.Quotient.mk I) i j g).symm
  rw [← charpoly_map, hmap, charpoly_of_isUpperTriangular _ hu.isUpperTriangular,
    Finset.prod_congr rfl fun i _ ↦ by rw [hu.apply_diag i, map_one], Finset.prod_const,
    Finset.card_univ]

/-- If `g` is upper unitriangular modulo `I`, its characteristic polynomial shifted to `X + 1` is
weakly Eisenstein at `I`: it is congruent to `X ^ m` modulo `I`, so its coefficients below the
leading one lie in `I`. -/
theorem isWeaklyEisensteinAt_charpoly_comp_of_mem_upperUnitriangularCongruenceSubgroup
    {g : GL m R} (hg : g ∈ upperUnitriangularCongruenceSubgroup m I) :
    ((g : Matrix m m R).charpoly.comp (X + C 1)).IsWeaklyEisensteinAt I := by
  refine ⟨fun {i} hi ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · -- In the zero ring every coefficient is `0 ∈ I`.
    convert I.zero_mem
  rw [natDegree_comp_eq_of_mul_ne_zero (by
      rw [(charpoly_monic _).leadingCoeff, leadingCoeff_X_add_C, one_pow, one_mul]
      exact one_ne_zero),
    natDegree_X_add_C, mul_one, charpoly_natDegree_eq_dim] at hi
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_comp,
    map_charpoly_eq_X_sub_one_pow_of_mem_upperUnitriangularCongruenceSubgroup hg]
  simp [hi.ne]

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {φ : R →+* K} {r : ℝ}

/-- **Eigenvalues of matrices upper unitriangular modulo `I`.** Let `g` be upper unitriangular
modulo `I` and let `φ` map `R` to an ultrametric normed field with `‖φ x‖ ≤ r` on `I`. Then every
eigenvalue `ν` of the image of `g` satisfies `‖ν - 1‖ ^ m ≤ r`. -/
theorem norm_sub_one_pow_le_of_mem_spectrum_of_mem_upperUnitriangularCongruenceSubgroup
    (hφ : ∀ x ∈ I, ‖φ x‖ ≤ r) {g : GL m R}
    (hg : g ∈ upperUnitriangularCongruenceSubgroup m I) {ν : K}
    (hν : ν ∈ spectrum K ((g : Matrix m m R).map φ)) : ‖ν - 1‖ ^ Fintype.card m ≤ r := by
  have : Nontrivial R := φ.domain_nontrivial
  -- `‖φ x‖ ≤ 1` on `I`: otherwise the powers of `x`, which lie in `I`, would exceed `r`.
  have hφ₁ {x : R} (hx : x ∈ I) : ‖φ x‖ ≤ 1 := by
    by_contra! h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r h
    refine (hφ _ (I.pow_mem_of_mem hx (k + 1) k.succ_pos)).not_gt ?_
    rw [map_pow, norm_pow]
    exact hk.trans (pow_lt_pow_right₀ h k.lt_succ_self)
  -- `ν - 1` is a root of the image under `φ` of the shifted characteristic polynomial, which is
  -- monic of degree `m` with lower coefficients of norm at most `min r 1`.
  set q := (g : Matrix m m R).charpoly.comp (X + C 1)
  have hq : q.Monic := (charpoly_monic _).comp_X_add_C 1
  have hqφ : q.map φ = ((g : Matrix m m R).map φ).charpoly.comp (X + C 1) := by
    rw [map_comp, charpoly_map]
    simp
  have hdeg : (q.map φ).natDegree = Fintype.card m := by
    rw [hqφ, natDegree_comp, natDegree_X_add_C, mul_one, charpoly_natDegree_eq_dim]
  have hroot : (q.map φ).eval (ν - 1) = 0 := by
    rw [hqφ, eval_comp]
    simpa using mem_spectrum_iff_isRoot_charpoly.mp hν
  have h := (hq.map φ).apply_pow_natDegree_le_of_eval_eq_zero norm_nonneg norm_mul_le
    (fun x k _ ↦ norm_pow x k) IsUltrametricDist.isNonarchimedean_norm hroot (min_le_right r 1)
    fun i hi ↦ by
      have hi := (isWeaklyEisensteinAt_charpoly_comp_of_mem_upperUnitriangularCongruenceSubgroup
        hg).mem ((hq.natDegree_map φ) ▸ hi)
      rw [coeff_map]
      exact le_min (hφ _ hi) (hφ₁ hi)
  rw [hdeg] at h
  exact h.trans (min_le_left r 1)

/-- **Eigenvalues of matrices upper unitriangular modulo `I` generate a torsion-free group.**
Let `g` be upper unitriangular modulo `I` and let `φ` map `R` to an ultrametric normed field with
`‖φ x‖ ≤ r` on `I`. If `p` is a prime with `‖p‖ < 1` and
`r ^ (p - 1) < ‖p‖ ^ m`, the units that are eigenvalues of the image of `g` generate a
torsion-free subgroup of `Kˣ`. -/
theorem isMulTorsionFree_closure_spectrum_of_mem_upperUnitriangularCongruenceSubgroup
    (hφ : ∀ x ∈ I, ‖φ x‖ ≤ r) {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1)
    (hrp : r ^ (p - 1) < ‖(p : K)‖ ^ Fintype.card m) {g : GL m R}
    (hg : g ∈ upperUnitriangularCongruenceSubgroup m I) :
    IsMulTorsionFree
      (Subgroup.closure {u : Kˣ | (u : K) ∈ spectrum K ((g : Matrix m m R).map φ)}) :=
  isMulTorsionFree_closure_of_norm_sub_one_pow_lt hp hpK fun _ hu ↦ by
    -- `‖u - 1‖ ^ ((p - 1) m) ≤ r ^ (p - 1) < ‖p‖ ^ m`.
    refine lt_of_pow_lt_pow_left₀ (Fintype.card m) (norm_nonneg _) ?_
    rw [pow_right_comm]
    exact (pow_le_pow_left₀ (by positivity)
      (norm_sub_one_pow_le_of_mem_spectrum_of_mem_upperUnitriangularCongruenceSubgroup hφ hg hu)
      _).trans_lt hrp

end TauCeti
