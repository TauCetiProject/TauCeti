/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.GeneralLinearGroup.PinkNeat
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Ultrametric

/-!
# Principal congruence levels are neat in the sense of Pink

Let `R` be a Dedekind domain with fraction field `K`, and let `K(N) ≤ GLₙ(𝔸_{K,f})` be the
principal congruence level of an ideal `N` of `R`
(`IsDedekindDomain.FiniteAdeleRing.principalLevel`). Fix a family `w` of finite places of `R`,
for instance all places away from a finite set `□`, and let `GLₙ(𝔸_{K,f})` act on `Ωⱼⁿ` through
its component at `wⱼ`, for a field `Ωⱼ` algebraic over the completion at `wⱼ`, such as an
algebraic closure. This file proves that `K(N)` is neat in the sense of Pink for this family of
representations (`Subgroup.IsPinkNeat`) as soon as `N ⊆ p ^ e R` for a prime number `p` lying
below some `wⱼ`, with `3 ≤ p ^ e` (`IsDedekindDomain.FiniteAdeleRing.isPinkNeat_principalLevel`).
Over `ℤ` this is the neatness, in the sense of Pink and Lan, of the principal congruence
subgroup of level `n ≥ 3` prime to `□`
(`IsDedekindDomain.FiniteAdeleRing.isPinkNeat_principalLevel_int`): some prime power `p ^ e ≥ 3`
divides `n`, an odd prime factor of `n`, or `4` when `n` is a power of `2`.

The local input is Serre's lemma
(`IsDedekindDomain.FiniteAdeleRing.isNeat_toLin_map_proj_of_mem_principalLevel`): the component at
`v | p` of an element of `K(N)` is a matrix in `1 + p ^ e Mₙ(𝒪_v)`, its eigenvalues in `Ω` lie
within `|p| ^ e < |p| ^ (1 / (p - 1))` of one, and such units generate a torsion-free group. So
that component alone is neat, which is stronger than the common-torsion condition of Pink.

Level three is optimal: `-1` lies in `K(N)` when `2 ∈ N`, and it is not Pink neat at any family
of places of residue characteristic different from two
(`IsDedekindDomain.FiniteAdeleRing.not_isPinkNeat_principalLevel_of_two_mem`).

## Main declarations

* `IsDedekindDomain.FiniteAdeleRing.isNeat_toLin_map_proj_of_mem_principalLevel`: an element of
  `K(N)`, `N ⊆ p ^ e R`, acts neatly through its component at a place above `p`.
* `IsDedekindDomain.FiniteAdeleRing.isPinkNeat_principalLevel`: such a level is Pink neat for every
  family of places containing a place above `p`.
* `IsDedekindDomain.FiniteAdeleRing.isPinkNeat_principalLevel_int`: over `ℤ`, the level `K(n)`,
  `n ≥ 3`, is Pink neat for every family of places containing those dividing `n`.
* `IsDedekindDomain.FiniteAdeleRing.not_isPinkNeat_principalLevel_of_two_mem`: `K(N)` is not Pink
  neat when `2 ∈ N`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, London Math. Soc.
  Monographs 36 (2013), Definition 1.4.1.8 and Remark 1.4.1.9.
* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §3,
  Proposition 3.5, p. 34.
* J.-P. Serre, *Rigidité du foncteur de Jacobi d'échelon n ≥ 3*, appendix to Exp. 17 of
  Séminaire Henri Cartan 13 (1960/61).
-/

public section

open IsDedekindDomain LinearMap LinearMap.GeneralLinearGroup Polynomial

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The component at a place `v` of an element of `K(N)`, for `N ⊆ p ^ e R`, is a matrix
`1 + p ^ e • A` with `A` integral at `v`. -/
private theorem exists_map_proj_eq_one_add_smul_of_mem_principalLevel {v : HeightOneSpectrum R}
    {p e : ℕ} {N : Ideal R} (hN : N ≤ Ideal.span {(p : R) ^ e}) {g : GL ι 𝔸ᶠ[R, K]}
    (hg : g ∈ principalLevel K ι N) :
    ∃ A : Matrix ι ι (v.adicCompletion K), (∀ i j, A i j ∈ v.adicCompletionIntegers K) ∧
      (g : Matrix ι ι 𝔸ᶠ[R, K]).map (proj K v) = 1 + (p : v.adicCompletion K) ^ e • A := by
  obtain ⟨hint, -, h⟩ := mem_principalLevel_iff.mp hg
  have hle : completedIdeal K N ≤ Ideal.span {(p : integralAdeles R K) ^ e} :=
    (completedIdeal_mono K hN).trans_eq
      (by rw [completedIdeal_span_singleton, map_pow, map_natCast])
  choose c hc using fun i j ↦ Ideal.mem_span_singleton.mp (hle (h i j))
  refine ⟨Matrix.of fun i j ↦ (c i j : 𝔸ᶠ[R, K]) v,
    fun i j ↦ mem_integralAdeles.mp (c i j).property v, ?_⟩
  ext i j
  have hv := congrArg (fun z : integralAdeles R K ↦ proj K v (z : 𝔸ᶠ[R, K])) (hc i j)
  have hone : (((1 : Matrix ι ι (integralAdeles R K)) i j : integralAdeles R K) :
      𝔸ᶠ[R, K]) v = (1 : Matrix ι ι (v.adicCompletion K)) i j := by
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  have hpow : ((p : 𝔸ᶠ[R, K]) ^ e) v = (p : v.adicCompletion K) ^ e := by
    rw [← proj_apply, map_pow, map_natCast]
  have h1 : (g : Matrix ι ι 𝔸ᶠ[R, K]) i j v - (1 : Matrix ι ι (v.adicCompletion K)) i j =
      (p : v.adicCompletion K) ^ e * (c i j : 𝔸ᶠ[R, K]) v := by
    simpa [hone, hpow] using hv
  rw [Matrix.map_apply, proj_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, ← h1, add_sub_cancel]

/-- **Serre's lemma at one place.** Let `v` be a finite place above a prime number `p`, let
`3 ≤ p ^ e` and `N ⊆ p ^ e R`. For `g ∈ K(N)`, the component of `g` at `v`
acts neatly on `Ωⁿ`, for every field `Ω` algebraic over the completion `K_v`: the eigenvalues of
that component in `Ω` generate a torsion-free group. -/
theorem isNeat_toLin_map_proj_of_mem_principalLevel {v : HeightOneSpectrum R} {p e : ℕ}
    (hp : p.Prime) (hpv : (p : R) ∈ v.asIdeal) (he : 3 ≤ p ^ e)
    {N : Ideal R} (hN : N ≤ Ideal.span {(p : R) ^ e}) (Ω : Type*) [Field Ω]
    [Algebra (v.adicCompletion K) Ω] [Algebra.IsAlgebraic (v.adicCompletion K) Ω]
    {g : GL ι 𝔸ᶠ[R, K]} (hg : g ∈ principalLevel K ι N) :
    IsNeat (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map
      ((algebraMap (v.adicCompletion K) Ω).comp (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K))
        g)) := by
  rcases eq_or_ne (p : K) 0 with hpK | hpK
  · -- In characteristic `p` the level is trivial, as `N ⊆ p ^ e R = 0`.
    have hpR : (p : R) = 0 := IsFractionRing.injective R K (by simpa using hpK)
    have he0 : e ≠ 0 := by
      rintro rfl
      simp at he
    rw [hpR, zero_pow he0, Ideal.span_singleton_eq_bot.mpr rfl, le_bot_iff] at hN
    rw [hN, principalLevel_bot, Subgroup.mem_bot] at hg
    simp [hg]
  -- The component of `g` at `v` is `1 + p ^ e • A` with `A` integral.
  obtain ⟨A, hA, hg'⟩ := exists_map_proj_eq_one_add_smul_of_mem_principalLevel (v := v) hN hg
  -- Give `K_v` the norm of its discrete valuation.
  let _ := Valuation.IsRankOneDiscrete.rankOne
    (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))) one_lt_two
  let _ : NontriviallyNormedField (v.adicCompletion K) := Valued.toNontriviallyNormedField _ _
  have hp1 : ‖(p : v.adicCompletion K)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, ← map_natCast (algebraMap R (v.adicCompletion K)),
      v.valuedAdicCompletion_eq_valuation, v.valuation_lt_one_iff_mem]
    exact hpv
  have hp0 : 0 < ‖(p : v.adicCompletion K)‖ := by
    rw [norm_pos_iff, ← map_natCast (algebraMap K (v.adicCompletion K))]
    exact (_root_.map_ne_zero _).mpr hpK
  have he' : 1 < e * (p - 1) := by
    have := hp.two_le
    rcases e with _ | _ | e
    · simp at he
    · simp only [zero_add, pow_one, one_mul] at he ⊢
      lia
    · nlinarith [Nat.sub_add_cancel hp.one_le]
  have key := Matrix.isMulTorsionFree_closure_aroots_charpoly_one_add_smul (Ω := Ω) hp hp1
    (A := A) (fun i j ↦ Valued.toNormedField.norm_le_one_iff.mpr (hA i j))
    (c := (p : v.adicCompletion K) ^ e) (by
      rw [norm_pow, ← pow_mul]
      exact pow_lt_self_of_lt_one₀ hp0 hp1 he')
  rw [← hg'] at key
  have hmap : ((Matrix.GeneralLinearGroup.map ((algebraMap (v.adicCompletion K) Ω).comp
      (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K)) g : GL ι Ω) : Matrix ι ι Ω) =
      ((g : Matrix ι ι 𝔸ᶠ[R, K]).map (proj K v)).map (algebraMap (v.adicCompletion K) Ω) := by
    ext i j
    simp [Matrix.GeneralLinearGroup.map_apply]
  rw [isNeat_def, eigenvalueSubgroup_def]
  refine (congrArg (fun S ↦ IsMulTorsionFree (Subgroup.closure S)) (Set.ext fun z ↦ ?_)).mpr key
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Matrix.GeneralLinearGroup.coe_toLin,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin, aroots,
    mem_roots ((Matrix.charpoly_monic _).map _).ne_zero, IsRoot.def, IsRoot.def, hmap,
    Matrix.charpoly_map]

/-- **Principal congruence levels are Pink neat.** Let `w` be a family of finite places of `R`,
and let `GLₙ(𝔸_{K,f})` act on `Ωⱼⁿ` through its component at `wⱼ`, for fields `Ωⱼ` algebraic over
the completions. If some `wⱼ` lies above a prime number `p`, `3 ≤ p ^ e` and `N ⊆ p ^ e R`, then
`K(N)` is neat in the sense of Pink for this family. -/
theorem isPinkNeat_principalLevel {σ : Type*} (w : σ → HeightOneSpectrum R) (Ω : σ → Type*)
    [∀ j, Field (Ω j)] [∀ j, Algebra ((w j).adicCompletion K) (Ω j)]
    [∀ j, Algebra.IsAlgebraic ((w j).adicCompletion K) (Ω j)] {j₀ : σ} {p e : ℕ} (hp : p.Prime)
    (hpw : (p : R) ∈ (w j₀).asIdeal) (he : 3 ≤ p ^ e) {N : Ideal R}
    (hN : N ≤ Ideal.span {(p : R) ^ e}) :
    (principalLevel K ι N).IsPinkNeat fun j ↦ Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp
      (Matrix.GeneralLinearGroup.map ((algebraMap ((w j).adicCompletion K) (Ω j)).comp
        (proj K (w j) : 𝔸ᶠ[R, K] →+* (w j).adicCompletion K))) :=
  Subgroup.isPinkNeat_of_forall_isNeat j₀ fun _ hg ↦
    isNeat_toLin_map_proj_of_mem_principalLevel hp hpw he hN (Ω j₀) hg

/-- **The principal congruence subgroups of level `n ≥ 3` are Pink neat.** Over `ℤ`, let `w` be a
family of finite places containing every place dividing `n`, for instance all places away from
a finite set of primes not dividing `n`. Then the principal level `K(n) ≤ GLₘ(𝔸_{ℚ,f})` is neat
in the sense of Pink for the actions through the components at the `wⱼ`. -/
theorem isPinkNeat_principalLevel_int {σ : Type*} (w : σ → HeightOneSpectrum ℤ)
    (Ω : σ → Type*) [∀ j, Field (Ω j)] [∀ j, Algebra ((w j).adicCompletion ℚ) (Ω j)]
    [∀ j, Algebra.IsAlgebraic ((w j).adicCompletion ℚ) (Ω j)] {n : ℕ} (hn : 3 ≤ n)
    (hw : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ∃ j, (ℓ : ℤ) ∈ (w j).asIdeal) :
    (principalLevel ℚ ι (Ideal.span {(n : ℤ)})).IsPinkNeat fun j ↦
      Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp
        (Matrix.GeneralLinearGroup.map ((algebraMap ((w j).adicCompletion ℚ) (Ω j)).comp
          (proj ℚ (w j) : 𝔸ᶠ[ℤ, ℚ] →+* (w j).adicCompletion ℚ))) := by
  obtain ⟨p, e, hp, he, hdvd⟩ := Nat.exists_prime_pow_dvd_of_three_le hn
  obtain ⟨j, hj⟩ := hw p hp ((Nat.dvd_of_pow_dvd (by
    rcases e with _ | e
    · simp at he
    · lia) hdvd))
  refine isPinkNeat_principalLevel w Ω hp (by exact_mod_cast hj) he ?_
  rw [Ideal.span_singleton_le_span_singleton]
  exact_mod_cast hdvd

/-- **Level two is not Pink neat.** If `2 ∈ N`, the scalar `-1` lies in `K(N)`, and it is not Pink
neat for the actions on nonzero spaces `Ωⱼⁿ` over fields `Ωⱼ` of characteristic different from
two: `-1` is an eigenvalue of order two at every place. -/
theorem not_isPinkNeat_principalLevel_of_two_mem [Nonempty ι] {σ : Type*}
    (w : σ → HeightOneSpectrum R) (Ω : σ → Type*) [∀ j, Field (Ω j)] [∀ j, NeZero (2 : Ω j)]
    [∀ j, Algebra ((w j).adicCompletion K) (Ω j)] {N : Ideal R} (h2 : (2 : R) ∈ N) :
    ¬ (principalLevel K ι N).IsPinkNeat fun j ↦
      Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp
        (Matrix.GeneralLinearGroup.map ((algebraMap ((w j).adicCompletion K) (Ω j)).comp
          (proj K (w j) : 𝔸ᶠ[R, K] →+* (w j).adicCompletion K))) := fun hN ↦ by
  have hmem : Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) (-1 : GL ι R) ∈
      principalLevel K ι N := by
    refine map_algebraMap_mem_principalLevel fun i j ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simpa [Matrix.one_apply, sub_eq_add_neg, ← two_mul, mul_comm] using
        N.mul_mem_left (-1) h2
    · simp [hij]
  refine TauCeti.not_isPinkNeat_neg_one (K := Ω) (V := fun j ↦ ι → Ω j)
    (Subgroup.isPinkNeat_iff.mp hN _ hmem |>.of_eigenvalueSubgroup_le fun j ↦ ?_)
  refine le_of_eq (congrArg _ (Units.ext ?_))
  ext v k
  rcases eq_or_ne k v with rfl | hkv <;> simp [*]

end IsDedekindDomain.FiniteAdeleRing
