/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Neat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Matrix.Charpoly.Congruence
import TauCeti.LinearAlgebra.Matrix.UnitriangularP
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Neatness from congruences at two primes

Let `A` be a subring of a field `K` and `g ∈ GLₙ(A)`. Suppose that `g` reduces to an element of
`q`-power order in a ring of characteristic `q`, and to an element of `q'`-power order in a ring of
characteristic `q'`, for distinct primes `q` and `q'`. Then `g` is neat in `GLₙ(K)`: its
eigenvalues in `K` generate a torsion-free subgroup of `Kˣ`.

The eigenvalues of `g` and their inverses are integral over `A`. Choose a prime `P` of the
integral closure `C` of `A` in `K` lying over a maximal ideal of `A` that contains the kernel of
the reduction of characteristic `q`. With `N = q ^ a` and `g ^ N ≡ 1`, the characteristic
polynomial of `g ^ N` is `(X - 1) ^ n` modulo `P`, so every eigenvalue `λ` satisfies
`λ ^ N ≡ 1 (mod P)` (`Matrix.sub_one_mem_of_aeval_charpoly_eq_zero`), and hence so does every
element of the group they generate. A root of unity of `C` congruent to `1` modulo `P` has
`q`-power order, since `q ∈ P` and `C` is a domain
(`TauCeti.exists_pow_prime_pow_eq_one_of_sub_one_mem`). So a root of unity in the eigenvalue
group has both `q`-power and `q'`-power order, and is `1`.

This is the criterion by which a compact open level `K = ∏_v K_v` of an adelic group is neat as
soon as two of its factors `K_v`, `K_{v'}` are pro-`q` and pro-`q'` groups for distinct residue
characteristics `q ≠ q'`, for instance pro-`v` Iwahori subgroups: every element of an arithmetic
intersection `G(F) ∩ x K x⁻¹` satisfies the hypotheses at `v` and at `v'`. A single such factor
does not suffice: `(1, 1; -3, -2) ∈ GL₂(ℤ)` is upper unitriangular modulo `3` and has order `3`.

## Main results

* `TauCeti.isNeat_toLin_map_of_pow_eq_one`: an element of `GLₙ(A)` whose reductions in
  characteristics `q ≠ q'` have `q`-power and `q'`-power order is neat in `GLₙ(K)`.
* `TauCeti.isNeat_toLin_map_of_isPGroup`: the same for every element of a subgroup of `GLₙ(A)`
  whose two reductions are a `q`-group and a `q'`-group.
* `TauCeti.isNeat_toLin_map_of_mem_upperUnitriangularCongruenceSubgroup`: an element of `GLₙ(A)`
  that is upper unitriangular modulo two ideals of residue characteristics `q ≠ q'` is neat.

## References

* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze,
  R. Taylor and J. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  §6.5.1, Lemma 6.5.2 and its proof.
* J. S. Milne, *Introduction to Shimura varieties*, §3, p. 34.
-/

public section

namespace TauCeti

open LinearMap.GeneralLinearGroup Matrix.GeneralLinearGroup Polynomial

section Neat

variable {n A K : Type*} [Fintype n] [DecidableEq n] [CommRing A] [Field K] [Algebra A K]

/-- An eigenvalue in `K` of the image of `g ∈ GLₙ(A)` is a root of the characteristic polynomial
of `g`, so it is integral over `A`. -/
private theorem aeval_charpoly_eq_zero_of_hasEigenvalue {g : GL n A} {μ : K}
    (hμ : Module.End.HasEigenvalue (toLin (map (algebraMap A K) g) : Module.End K (n → K)) μ) :
    aeval μ (g : Matrix n n A).charpoly = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, coe_toLin, Matrix.charpoly_mulVecLin] at hμ
  have hmap : ((map (algebraMap A K) g : GL n K) : Matrix n n K) =
      (g : Matrix n n A).map (algebraMap A K) := by
    ext i j
    rw [Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply]
  rw [hmap, Matrix.charpoly_map] at hμ
  rwa [aeval_def, ← eval_map]

/-- The units of the integral closure `C` of `A` in `K` whose `N`-th power is congruent to `1`
modulo the ideal `P` of `C`, as a subgroup of `Kˣ`. -/
private noncomputable def congruenceUnits (P : Ideal (integralClosure A K)) (N : ℕ) :
    Subgroup Kˣ :=
  ((rootsOfUnity N (integralClosure A K ⧸ P)).comap
    (Units.map (Ideal.Quotient.mk P).toMonoidHom)).map
      (Units.map (integralClosure A K).val.toMonoidHom)

/-- If `g` reduces under `f` to an element killed by `N`, then its eigenvalue group lies in the
units of the integral closure whose `N`-th power is `1` modulo any prime `P` over `ker f`. -/
private theorem eigenvalueSubgroup_le_congruenceUnits {B : Type*} [CommRing B] {f : A →+* B}
    {g : GL n A} {N : ℕ} (hg : map f g ^ N = 1) {P : Ideal (integralClosure A K)} [P.IsPrime]
    (hP : RingHom.ker f ≤ P.under A) :
    eigenvalueSubgroup (toLin (map (algebraMap A K) g)) ≤ congruenceUnits P N := by
  rw [eigenvalueSubgroup_le_iff]
  intro μ hμ
  -- `μ` and `μ⁻¹` are eigenvalues of `g` and `g⁻¹`, hence integral over `A`.
  have hint : ∀ {h : GL n A} {ν : Kˣ},
      Module.End.HasEigenvalue (toLin (map (algebraMap A K) h) : Module.End K (n → K)) ν →
        (ν : K) ∈ integralClosure A K := fun hν ↦
    ⟨_, Matrix.charpoly_monic _, by
      rw [← aeval_def]
      exact aeval_charpoly_eq_zero_of_hasEigenvalue hν⟩
  have hμinv : Module.End.HasEigenvalue
      (toLin (map (algebraMap A K) g⁻¹) : Module.End K (n → K)) (μ⁻¹ : Kˣ) := by
    rw [map_inv, map_inv, hasEigenvalue_inv_iff, inv_inv]
    exact hμ
  let u : (integralClosure A K)ˣ :=
    ⟨⟨μ, hint hμ⟩, ⟨(μ⁻¹ : Kˣ), hint hμinv⟩, Subtype.ext μ.mul_inv, Subtype.ext μ.inv_mul⟩
  refine Subgroup.mem_map.mpr ⟨u, ?_, Units.ext rfl⟩
  -- `μ ^ N` is an eigenvalue of `g ^ N`, which reduces to `1`.
  have hμN : Module.End.HasEigenvalue
      (toLin (map (algebraMap A K) (g ^ N)) : Module.End K (n → K)) ((μ : K) ^ N) := by
    rw [map_pow, map_pow]
    exact hμ.pow N
  have hroot : aeval ((u : integralClosure A K) ^ N) ((g ^ N : GL n A) : Matrix n n A).charpoly =
      0 := by
    apply Subtype.val_injective
    rw [← (integralClosure A K).val_apply, ← aeval_algHom_apply, Subalgebra.val_apply,
      SubmonoidClass.coe_pow, ZeroMemClass.coe_zero]
    exact aeval_charpoly_eq_zero_of_hasEigenvalue hμN
  have hM : ((g ^ N : GL n A) : Matrix n n A).map f = 1 := by
    ext i j
    rw [Matrix.map_apply, ← Matrix.GeneralLinearGroup.map_apply, map_pow, hg, Units.val_one]
  have hcong := Matrix.sub_one_mem_of_aeval_charpoly_eq_zero hM hP hroot
  rw [Subgroup.mem_comap, mem_rootsOfUnity, ← map_pow, Units.ext_iff, Units.coe_map,
    Units.val_one]
  exact (Ideal.Quotient.eq.mpr (by rwa [Units.val_pow_eq_pow_val])).trans (map_one _)

/-- An element of finite order of `congruenceUnits P N`, for a proper ideal `P` containing a
prime `q`, has order dividing `N * q ^ k` for some `k`. -/
private theorem exists_pow_mul_prime_pow_eq_one {P : Ideal (integralClosure A K)} (hP : P ≠ ⊤)
    {q : ℕ} (hq : q.Prime) (hqP : (q : integralClosure A K) ∈ P) {N : ℕ} {z : Kˣ}
    (hz : z ∈ congruenceUnits P N) (hfin : IsOfFinOrder z) : ∃ k, z ^ (N * q ^ k) = 1 := by
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hz
  have hι : Function.Injective (Units.map (integralClosure A K).val.toMonoidHom) :=
    Units.map_injective Subtype.val_injective
  have hm : orderOf u ≠ 0 :=
    (orderOf_injective _ hι u ▸ hfin.orderOf_pos).ne'
  -- The `N`-th power of `u` is a root of unity congruent to `1` modulo `P`.
  have hmem : (u : integralClosure A K) ^ N - 1 ∈ P := by
    rw [Subgroup.mem_comap, mem_rootsOfUnity, ← map_pow, Units.ext_iff, Units.coe_map,
      Units.val_one] at hu
    rw [← Ideal.Quotient.eq, map_one, map_pow]
    exact hu
  obtain ⟨k, hk⟩ := exists_pow_prime_pow_eq_one_of_sub_one_mem hP hq hqP hm
    (by rw [← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
      Units.val_one, one_pow]) hmem
  have hu1 : u ^ (N * q ^ k) = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, pow_mul, hk, Units.val_one])
  exact ⟨k, by rw [← map_pow, hu1, map_one]⟩

variable [FaithfulSMul A K]

/-- **Neatness from congruences at two primes.** Let `A` be a subring of a field `K` and
`g ∈ GLₙ(A)`. If `g` reduces under `f` to an element of `q`-power order in a ring of
characteristic `q`, and under `f'` to an element of `q'`-power order in a ring of characteristic
`q'`, for distinct primes `q ≠ q'`, then `g` is neat in `GLₙ(K)`. -/
theorem isNeat_toLin_map_of_pow_eq_one {B B' : Type*} [CommRing B] [CommRing B'] {q q' : ℕ}
    [hq : Fact q.Prime] [hq' : Fact q'.Prime] (hqq' : q ≠ q') [CharP B q] [CharP B' q']
    {f : A →+* B} {f' : A →+* B'} {g : GL n A} {a a' : ℕ} (hg : map f g ^ q ^ a = 1)
    (hg' : map f' g ^ q' ^ a' = 1) : IsNeat (toLin (map (algebraMap A K) g)) := by
  have : Nontrivial B := CharP.nontrivial_of_char_ne_one hq.out.ne_one
  have : Nontrivial B' := CharP.nontrivial_of_char_ne_one hq'.out.ne_one
  -- Primes of the integral closure `C` of `A` in `K` over the kernels of `f` and `f'`, which
  -- contain `q` and `q'`.
  have hC : Function.Injective (algebraMap A (integralClosure A K)) := fun x y h ↦
    FaithfulSMul.algebraMap_injective A K (by simpa using congrArg Subtype.val h)
  have hprime {I : Ideal A} (hI : I ≠ ⊤) :
      ∃ P : Ideal (integralClosure A K), P.IsPrime ∧ I ≤ P.under A := by
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨P, hP, hPu⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral 𝔪
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hC]; exact bot_le)
    exact ⟨P, hP.isPrime, hPu ▸ hle⟩
  obtain ⟨P, hP, hfP⟩ := hprime (RingHom.ker_ne_top f)
  obtain ⟨P', hP', hfP'⟩ := hprime (RingHom.ker_ne_top f')
  have hqP : (q : integralClosure A K) ∈ P := by
    simpa using hfP (show (q : A) ∈ RingHom.ker f by simp)
  have hqP' : (q' : integralClosure A K) ∈ P' := by
    simpa using hfP' (show (q' : A) ∈ RingHom.ker f' by simp)
  refine isNeat_iff.mpr fun z hz hfin ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_mul_prime_pow_eq_one hP.ne_top hq.out hqP
    (eigenvalueSubgroup_le_congruenceUnits hg hfP hz) hfin
  obtain ⟨k', hk'⟩ := exists_pow_mul_prime_pow_eq_one hP'.ne_top hq'.out hqP'
    (eigenvalueSubgroup_le_congruenceUnits hg' hfP' hz) hfin
  -- The order of `z` divides a power of `q` and a power of `q'`, so it is `1`.
  rw [← pow_add] at hk hk'
  have hcop : (q ^ (a + k)).Coprime (q' ^ (a' + k')) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hq.out hq'.out).mpr hqq')
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd
    (hcop.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hk)) (orderOf_dvd_of_pow_eq_one hk'))

/-- **Neatness from two pro-`p` reductions.** Let `A` be a subring of a field `K` and `Γ` a
subgroup of `GLₙ(A)` whose reduction under `f`, into a ring of characteristic `q`, is a `q`-group,
and whose reduction under `f'`, into a ring of characteristic `q'`, is a `q'`-group, for distinct
primes `q ≠ q'`. Then every element of `Γ` is neat in `GLₙ(K)`. -/
theorem isNeat_toLin_map_of_isPGroup {B B' : Type*} [CommRing B] [CommRing B'] {q q' : ℕ}
    [Fact q.Prime] [Fact q'.Prime] (hqq' : q ≠ q') [CharP B q] [CharP B' q'] {f : A →+* B}
    {f' : A →+* B'} {Γ : Subgroup (GL n A)} (hΓ : IsPGroup q (Γ.map (map f)))
    (hΓ' : IsPGroup q' (Γ.map (map f'))) {g : GL n A} (hg : g ∈ Γ) :
    IsNeat (toLin (map (algebraMap A K) g)) := by
  obtain ⟨a, ha⟩ := hΓ ⟨map f g, Subgroup.mem_map_of_mem _ hg⟩
  obtain ⟨a', ha'⟩ := hΓ' ⟨map f' g, Subgroup.mem_map_of_mem _ hg⟩
  exact isNeat_toLin_map_of_pow_eq_one hqq' (congrArg Subtype.val ha) (congrArg Subtype.val ha')

end Neat

section UpperUnitriangular

variable {n A K : Type*} [Fintype n] [LinearOrder n] [CommRing A] [Field K] [Algebra A K]
  [FaithfulSMul A K]

/-- **Two pro-`p` Iwahori congruences force neatness.** Let `A` be a subring of a field `K`, and
`I`, `I'` ideals of `A` whose quotients have distinct prime characteristics `q ≠ q'`. An element
of `GLₙ(A)` that is upper unitriangular modulo `I` and modulo `I'` is neat in `GLₙ(K)`. -/
theorem isNeat_toLin_map_of_mem_upperUnitriangularCongruenceSubgroup {q q' : ℕ} [Fact q.Prime]
    [Fact q'.Prime] (hqq' : q ≠ q') {I I' : Ideal A} [CharP (A ⧸ I) q] [CharP (A ⧸ I') q']
    {g : GL n A} (hg : g ∈ upperUnitriangularCongruenceSubgroup n I)
    (hg' : g ∈ upperUnitriangularCongruenceSubgroup n I') :
    IsNeat (toLin (map (algebraMap A K) g)) := by
  obtain ⟨a, ha⟩ := isPGroup_upperUnitriangularGroup (p := q)
    ⟨_, map_mem_upperUnitriangularGroup_iff.mpr hg⟩
  obtain ⟨a', ha'⟩ := isPGroup_upperUnitriangularGroup (p := q')
    ⟨_, map_mem_upperUnitriangularGroup_iff.mpr hg'⟩
  exact isNeat_toLin_map_of_pow_eq_one hqq' (congrArg Subtype.val ha) (congrArg Subtype.val ha')

end UpperUnitriangular

end TauCeti
