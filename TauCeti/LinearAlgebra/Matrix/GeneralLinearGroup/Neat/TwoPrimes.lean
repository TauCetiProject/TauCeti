/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Neat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import Mathlib.Algebra.CharP.Reduced
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Congruence
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Neatness from congruences at two primes

Let `A` be a subring of a field `K` and `g ∈ GLₙ(A)`. Suppose that `g` reduces to an element of
`q`-power order in a ring of characteristic `q`, and to an element of `q'`-power order in a ring of
characteristic `q'`, for distinct primes `q` and `q'`. Then `g` is neat in `GLₙ(K)`: its
eigenvalues in `K` generate a torsion-free subgroup of `Kˣ`. If `K` has prime characteristic `q`,
one such reduction is enough.

The eigenvalues of `g` and their inverses are integral over `A`
(`Matrix.isIntegral_of_hasEigenvalue_map`). Choose a prime `P` of the integral closure `C` of `A`
in `K` lying over a maximal ideal of `A` that contains the kernel of the reduction of
characteristic `q`. With `N = q ^ a` and `g ^ N ≡ 1`, the characteristic
polynomial of `g ^ N` is `(X - 1) ^ n` modulo `P`, so every eigenvalue `λ` satisfies
`λ ^ N ≡ 1 (mod P)` (`Matrix.sub_one_mem_of_aeval_charpoly_eq_zero`), and hence so does every
element of the group they generate. A root of unity of `C` congruent to `1` modulo `P` has
`q`-power order, since `q ∈ P` and `C` is a domain
(`TauCeti.exists_pow_prime_pow_eq_one_of_sub_one_mem`). So a root of unity in the eigenvalue
group has both `q`-power and `q'`-power order, and is `1`. If `K` has characteristic `q`, then `1`
is its only root of unity of `q`-power order, and the argument at `q` suffices.

The argument at one prime stands alone: the torsion of the eigenvalue group of `g` consists of
elements of `q`-power order. Applied at two places of a global field, to the local components of a
point of a compact open level `K = ∏_v K_v` two of whose factors are pro-`q` and pro-`q'` groups,
with `q` and `q'` the residue characteristics of the two places, it gives the neatness of such
levels (`TauCeti.AdelicPoints.isNeatLevel_of_isPGroup`). When `K` has characteristic zero, a single
such factor does not suffice: `(1, 1; -3, -2) ∈ GL₂(ℤ)` is upper unitriangular modulo `3` and has
order `3`.

## Main results

* `TauCeti.exists_pow_prime_pow_eq_one_of_mem_eigenvalueSubgroup`: if an element of `GLₙ(A)`
  reduces to an element of `q`-power order in characteristic `q`, every element of finite order of
  its eigenvalue group in `Kˣ` has `q`-power order.
* `TauCeti.isNeat_toLin_map_of_pow_eq_one_of_charP`: when `K` has characteristic `q`, a
  single reduction of `q`-power order, in any nonzero ring, makes the element neat in `GLₙ(K)`.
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

/-- The units of the integral closure `C` of `A` in `K` whose `N`-th power is congruent to `1`
modulo the ideal `P` of `C`, as a subgroup of `Kˣ`. -/
private noncomputable def congruenceUnits (P : Ideal (integralClosure A K)) (N : ℕ) :
    Subgroup Kˣ :=
  ((rootsOfUnity N (integralClosure A K ⧸ P)).comap
    (Units.map (Ideal.Quotient.mk P).toMonoidHom)).map
      (Units.map (integralClosure A K).val.toMonoidHom)

/-- An element of `Kˣ` lies in `congruenceUnits P N` exactly when it is a unit `u` of the integral
closure with `u ^ N ≡ 1` modulo `P`. -/
private theorem mem_congruenceUnits_iff {P : Ideal (integralClosure A K)} {N : ℕ} {z : Kˣ} :
    z ∈ congruenceUnits P N ↔ ∃ u : (integralClosure A K)ˣ,
      (u : integralClosure A K) ^ N - 1 ∈ P ∧
        Units.map (integralClosure A K).val.toMonoidHom u = z := by
  rw [congruenceUnits, Subgroup.mem_map]
  refine exists_congr fun u ↦ and_congr_left' ?_
  simp [mem_rootsOfUnity, Units.ext_iff, ← Ideal.Quotient.eq]

/-- If `g` reduces under `f` to an element killed by `N`, then its eigenvalue group lies in the
units of the integral closure whose `N`-th power is `1` modulo any prime `P` over `ker f`. -/
private theorem eigenvalueSubgroup_le_congruenceUnits {B : Type*} [CommRing B] {f : A →+* B}
    {g : GL n A} {N : ℕ} (hg : map f g ^ N = 1) {P : Ideal (integralClosure A K)} [P.IsPrime]
    (hP : RingHom.ker f ≤ P.under A) :
    eigenvalueSubgroup (toLin (map (algebraMap A K) g)) ≤ congruenceUnits P N := by
  rw [eigenvalueSubgroup_le_iff]
  intro μ hμ
  -- The image of `h ∈ GLₙ(A)` acts on `Kⁿ` as the matrix of `h` mapped to `K`.
  have hlin (h : GL n A) : (toLin (map (algebraMap A K) h) : Module.End K (n → K)) =
      ((h : Matrix n n A).map (algebraMap A K)).mulVecLin := by
    rw [coe_toLin]
    exact congrArg Matrix.mulVecLin
      (Matrix.ext fun i j ↦ Matrix.GeneralLinearGroup.map_apply _ i j h)
  -- `μ` and `μ⁻¹` are eigenvalues of `g` and `g⁻¹`, hence integral over `A`.
  have hint : ∀ {h : GL n A} {ν : Kˣ},
      Module.End.HasEigenvalue (toLin (map (algebraMap A K) h) : Module.End K (n → K)) ν →
        (ν : K) ∈ integralClosure A K := fun hν ↦ by
    rw [hlin] at hν
    exact (mem_integralClosure_iff A K).mpr (Matrix.isIntegral_of_hasEigenvalue_map hν)
  have hμinv : Module.End.HasEigenvalue
      (toLin (map (algebraMap A K) g⁻¹) : Module.End K (n → K)) (μ⁻¹ : Kˣ) := by
    rw [map_inv, map_inv, hasEigenvalue_inv_iff, inv_inv]
    exact hμ
  let u : (integralClosure A K)ˣ :=
    ⟨⟨μ, hint hμ⟩, ⟨(μ⁻¹ : Kˣ), hint hμinv⟩, Subtype.ext μ.mul_inv, Subtype.ext μ.inv_mul⟩
  refine mem_congruenceUnits_iff.mpr ⟨u, ?_, Units.ext (by simp [u])⟩
  -- `μ ^ N` is an eigenvalue of `g ^ N`, which reduces to `1`.
  have hμN : Module.End.HasEigenvalue
      (toLin (map (algebraMap A K) (g ^ N)) : Module.End K (n → K)) ((μ : K) ^ N) := by
    rw [map_pow, map_pow]
    exact hμ.pow N
  have hroot : aeval ((u : integralClosure A K) ^ N) ((g ^ N : GL n A) : Matrix n n A).charpoly =
      0 := by
    rw [hlin] at hμN
    exact Subtype.val_injective (by
      simpa [aeval_subalgebra_coe] using Matrix.aeval_charpoly_eq_zero_of_hasEigenvalue_map hμN)
  have hM : ((g ^ N : GL n A) : Matrix n n A).map f = 1 := by
    ext i j
    rw [Matrix.map_apply, ← Matrix.GeneralLinearGroup.map_apply, map_pow, hg, Units.val_one]
  rw [← Units.val_pow_eq_pow_val]
  exact Matrix.sub_one_mem_of_aeval_charpoly_eq_zero hM hP hroot

/-- An element of finite order of `congruenceUnits P N`, for a proper ideal `P` containing a
prime `q`, has order dividing `N * q ^ k` for some `k`. -/
private theorem exists_pow_mul_prime_pow_eq_one {P : Ideal (integralClosure A K)} (hP : P ≠ ⊤)
    {q : ℕ} (hq : q.Prime) (hqP : (q : integralClosure A K) ∈ P) {N : ℕ} {z : Kˣ}
    (hz : z ∈ congruenceUnits P N) (hfin : IsOfFinOrder z) : ∃ k, z ^ (N * q ^ k) = 1 := by
  obtain ⟨u, hmem, rfl⟩ := mem_congruenceUnits_iff.mp hz
  have hι : Function.Injective (Units.map (integralClosure A K).val.toMonoidHom) :=
    Units.map_injective Subtype.val_injective
  have hm : orderOf u ≠ 0 :=
    (orderOf_injective _ hι u ▸ hfin.orderOf_pos).ne'
  obtain ⟨k, hk⟩ := exists_pow_prime_pow_eq_one_of_sub_one_mem hP hq hqP hm
    (by simp [pow_right_comm _ N, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one])
    hmem
  have hu1 : u ^ (N * q ^ k) = 1 :=
    Units.ext (by simp [pow_mul, hk])
  exact ⟨k, by rw [← map_pow, hu1, map_one]⟩

variable [FaithfulSMul A K]

/-- **Torsion eigenvalues from a congruence at one prime.** Let `A` be a subring of a field `K` and
`g ∈ GLₙ(A)`. If `g` reduces under `f` to an element of `q`-power order in a ring of
characteristic `q`, then every element of finite order of the subgroup of `Kˣ` generated by the
eigenvalues of `g` has `q`-power order. -/
theorem exists_pow_prime_pow_eq_one_of_mem_eigenvalueSubgroup {B : Type*} [CommRing B] {q : ℕ}
    [hq : Fact q.Prime] [CharP B q] {f : A →+* B} {g : GL n A} {a : ℕ} (hg : map f g ^ q ^ a = 1)
    {z : Kˣ} (hz : z ∈ eigenvalueSubgroup (toLin (map (algebraMap A K) g)))
    (hfin : IsOfFinOrder z) : ∃ k, z ^ q ^ k = 1 := by
  have : Nontrivial B := CharP.nontrivial_of_char_ne_one hq.out.ne_one
  -- A prime `P` of the integral closure `C` of `A` in `K` over the kernel of `f`, which contains
  -- `q`.
  have hC : Function.Injective (algebraMap A (integralClosure A K)) := fun x y h ↦
    FaithfulSMul.algebraMap_injective A K (by simpa using congrArg Subtype.val h)
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top f)
  obtain ⟨P, hP, hPu⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral 𝔪
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hC]; exact bot_le)
  have hfP : RingHom.ker f ≤ P.under A := hPu ▸ hle
  have hqP : (q : integralClosure A K) ∈ P := by
    simpa using hfP (show (q : A) ∈ RingHom.ker f by simp)
  obtain ⟨k, hk⟩ := exists_pow_mul_prime_pow_eq_one hP.ne_top hq.out hqP
    (eigenvalueSubgroup_le_congruenceUnits hg hfP hz) hfin
  exact ⟨a + k, by rwa [pow_add]⟩

/-- **Neatness from a congruence at one prime in positive characteristic.** Let `A` be a subring of
a field `K` of characteristic `q` and `g ∈ GLₙ(A)`. If `g` reduces under `f` to an element of
`q`-power order in a nonzero ring, then `g` is neat in `GLₙ(K)`: a field of characteristic `q` has
no nontrivial root of unity of `q`-power order. -/
theorem isNeat_toLin_map_of_pow_eq_one_of_charP {B : Type*} [CommRing B] [Nontrivial B] {q : ℕ}
    [hq : Fact q.Prime] [CharP K q] {f : A →+* B} {g : GL n A} {a : ℕ}
    (hg : map f g ^ q ^ a = 1) : IsNeat (toLin (map (algebraMap A K) g)) := by
  refine isNeat_iff.mpr fun z hz hfin ↦ ?_
  have hqA : (q : A) = 0 := FaithfulSMul.algebraMap_injective A K (by simp)
  have : CharP B q :=
    (CharP.charP_iff_prime_eq_zero hq.out).mpr (by simpa using congrArg f hqA)
  obtain ⟨k, hk⟩ := exists_pow_prime_pow_eq_one_of_mem_eigenvalueSubgroup hg hz hfin
  have : ExpChar K q := .prime hq.out
  have hz1 := (ExpChar.pow_prime_pow_mul_eq_one_iff q k 1 (z : K)).mp
    (by rw [mul_one, ← Units.val_pow_eq_pow_val, hk, Units.val_one])
  exact Units.ext (by simpa using hz1)

/-- **Neatness from congruences at two primes.** Let `A` be a subring of a field `K` and
`g ∈ GLₙ(A)`. If `g` reduces under `f` to an element of `q`-power order in a ring of
characteristic `q`, and under `f'` to an element of `q'`-power order in a ring of characteristic
`q'`, for distinct primes `q ≠ q'`, then `g` is neat in `GLₙ(K)`. -/
theorem isNeat_toLin_map_of_pow_eq_one {B B' : Type*} [CommRing B] [CommRing B'] {q q' : ℕ}
    [hq : Fact q.Prime] [hq' : Fact q'.Prime] (hqq' : q ≠ q') [CharP B q] [CharP B' q']
    {f : A →+* B} {f' : A →+* B'} {g : GL n A} {a a' : ℕ} (hg : map f g ^ q ^ a = 1)
    (hg' : map f' g ^ q' ^ a' = 1) : IsNeat (toLin (map (algebraMap A K) g)) := by
  refine isNeat_iff.mpr fun z hz hfin ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_prime_pow_eq_one_of_mem_eigenvalueSubgroup hg hz hfin
  obtain ⟨k', hk'⟩ := exists_pow_prime_pow_eq_one_of_mem_eigenvalueSubgroup hg' hz hfin
  -- The order of `z` divides a power of `q` and a power of `q'`, which are coprime.
  have h1 := pow_gcd_eq_one.mpr ⟨hk, hk'⟩
  rwa [(Nat.Coprime.pow k k' ((Nat.coprime_primes hq.out hq'.out).mpr hqq')).gcd_eq_one,
    pow_one] at h1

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
    IsNeat (toLin (map (algebraMap A K) g)) :=
  isNeat_toLin_map_of_isPGroup hqq'
    (isPGroup_map_upperUnitriangularCongruenceSubgroup.to_le (Subgroup.map_mono inf_le_left))
    (isPGroup_map_upperUnitriangularCongruenceSubgroup.to_le (Subgroup.map_mono inf_le_right))
    (Subgroup.mem_inf.mpr ⟨hg, hg'⟩)

end UpperUnitriangular

end TauCeti
