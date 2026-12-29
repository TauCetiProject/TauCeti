/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The substitutions `X ↦ X ^ k` modulo `X ^ r - 1`

Let `E = R[X] ⧸ (X ^ r - 1)` and let `ξ` be the class of `X`. Since `(ξ ^ k) ^ r = 1`, every `k`
defines an endomorphism `σ_k` of the `R`-algebra `E` with `σ_k (g(ξ)) = g(ξ ^ k)`. Composition
multiplies the exponents, `σ_k` depends only on `k` modulo `r`, and `σ_k` is an automorphism when
`k` is coprime to `r`. For `R = ZMod p` with `p` prime, `σ_p` is the Frobenius map `a ↦ a ^ p`.

For an exponent `k` the elements `a` with `σ_k a = a ^ k` form a submonoid `D(k)` of `E`. If `a`
lies in `D(k)` and in `D(j)`, it lies in `D(k * j)`: raising to the power `k * j` is then the
substitution `σ_(k * j)`. So an element of `D(n)`, for `n` a multiple of the characteristic `p`,
lies in `D(n ^ u * p ^ v)` for all `u` and `v`. This is the algebraic mechanism of the AKS
primality test, whose polynomial congruences say that the elements `ξ + j` lie in `D(n)`.

## Main definitions

* `TauCeti.Computational.aksSubstitution R r k`: the endomorphism `σ_k` of
  `AdjoinRoot (X ^ r - 1 : R[X])`.
* `TauCeti.Computational.aksSubstitutionEquiv R h`: for `k` coprime to `r`, the automorphism `σ_k`.
* `TauCeti.Computational.aksPowerCompatible R r k`: the submonoid `D(k)` of the elements `a` with
  `σ_k a = a ^ k`.

## Main results

* `TauCeti.Computational.aksSubstitution_comp`: `σ_k ∘ σ_j = σ_(k * j)`.
* `TauCeti.Computational.aksSubstitution_eq_iff`: `σ_k = σ_j` exactly when `k ≡ j` modulo `r`.
* `TauCeti.Computational.aksSubstitution_frobenius`: over `ZMod p`, `σ_p a = a ^ p`.
* `TauCeti.Computational.mem_aksPowerCompatible_mul`: membership in `D(k)` and in `D(j)` implies
  membership in `D(k * j)`.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., §21.2,
  Lemmas 21.6–21.8, pp. 553–555.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti.Computational

variable (R : Type*) [CommRing R] (r k j : ℕ)

/-- The substitution `ξ ↦ ξ ^ k` in `R[X] ⧸ (X ^ r - 1)`, where `ξ` is the class of `X`: the
endomorphism of `R`-algebras taking the class of `g(X)` to the class of `g(X ^ k)`. -/
def aksSubstitution :
    AdjoinRoot (X ^ r - 1 : R[X]) →ₐ[R] AdjoinRoot (X ^ r - 1 : R[X]) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (AdjoinRoot.root _ ^ k) (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, ← pow_mul, mul_comm, pow_mul,
      AdjoinRoot.root_X_pow_sub_one_pow, one_pow, sub_self])

/-- The substitution `σ_k` takes the class `ξ` of `X` to `ξ ^ k`. -/
@[simp]
theorem aksSubstitution_root :
    aksSubstitution R r k (AdjoinRoot.root _) = AdjoinRoot.root _ ^ k :=
  AdjoinRoot.liftAlgHom_root ..

/-- The substitution `σ_k` takes `g(ξ)` to `g(ξ ^ k)`. -/
@[simp]
theorem aksSubstitution_mk (g : R[X]) :
    aksSubstitution R r k (AdjoinRoot.mk _ g) = aeval (AdjoinRoot.root _ ^ k) g :=
  AdjoinRoot.liftAlgHom_mk ..

/-- The substitution `σ₁` is the identity. -/
@[simp]
theorem aksSubstitution_one : aksSubstitution R r 1 = AlgHom.id R _ :=
  AdjoinRoot.algHom_ext (by simp)

/-- Substitutions compose by multiplying their exponents: `σ_k ∘ σ_j = σ_(k * j)`. -/
theorem aksSubstitution_comp :
    (aksSubstitution R r k).comp (aksSubstitution R r j) = aksSubstitution R r (k * j) :=
  AdjoinRoot.algHom_ext (by simp [pow_mul])

variable {R r k j}

/-- The substitution `σ_k` depends only on `k` modulo `r`. -/
theorem aksSubstitution_congr (h : k ≡ j [MOD r]) :
    aksSubstitution R r k = aksSubstitution R r j :=
  AdjoinRoot.algHom_ext <| by
    simpa using pow_eq_pow_of_modEq h (AdjoinRoot.root_X_pow_sub_one_pow r)

/-- Two substitutions agree exactly when their exponents are congruent modulo `r`. -/
theorem aksSubstitution_eq_iff [Nontrivial R] :
    aksSubstitution R r k = aksSubstitution R r j ↔ k ≡ j [MOD r] := by
  rw [← AdjoinRoot.root_X_pow_sub_one_pow_eq_pow_iff (R := R)]
  exact ⟨fun h ↦ by simpa using DFunLike.congr_fun h (AdjoinRoot.root _),
    fun h ↦ AdjoinRoot.algHom_ext (by simpa using h)⟩

/-- For `k` coprime to `r`, the substitution `σ_k` is bijective: its inverse is `σ_m` for an
inverse `m` of `k` modulo `r`. -/
theorem aksSubstitution_bijective (h : k.Coprime r) :
    Function.Bijective (aksSubstitution R r k) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k * m ≡ 1 [MOD r] := by
    rcases eq_or_ne r 0 with rfl | hr
    · exact ⟨1, by rw [mul_one, Nat.coprime_zero_right k |>.1 h]⟩
    · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_of_coprime 1 h hr
      exact ⟨m, hm⟩
  have hkm : (aksSubstitution R r k).comp (aksSubstitution R r m) = AlgHom.id R _ := by
    rw [aksSubstitution_comp, aksSubstitution_congr hm, aksSubstitution_one]
  have hmk : (aksSubstitution R r m).comp (aksSubstitution R r k) = AlgHom.id R _ := by
    rw [aksSubstitution_comp, mul_comm, aksSubstitution_congr hm, aksSubstitution_one]
  exact Function.bijective_iff_has_inverse.2
    ⟨aksSubstitution R r m, DFunLike.congr_fun hmk, DFunLike.congr_fun hkm⟩

variable (R) in
/-- For `k` coprime to `r`, the substitution `σ_k` as an automorphism of the `R`-algebra
`R[X] ⧸ (X ^ r - 1)`. -/
def aksSubstitutionEquiv (h : k.Coprime r) :
    AdjoinRoot (X ^ r - 1 : R[X]) ≃ₐ[R] AdjoinRoot (X ^ r - 1 : R[X]) :=
  AlgEquiv.ofBijective (aksSubstitution R r k) (aksSubstitution_bijective h)

/-- The automorphism `aksSubstitutionEquiv R h` is the substitution `σ_k`. -/
@[simp]
theorem coe_aksSubstitutionEquiv (h : k.Coprime r) :
    (aksSubstitutionEquiv R h : AdjoinRoot (X ^ r - 1 : R[X]) →ₐ[R] _) = aksSubstitution R r k :=
  (rfl)

/-- The automorphism `aksSubstitutionEquiv R h` acts as the substitution `σ_k`. -/
@[simp]
theorem aksSubstitutionEquiv_apply (h : k.Coprime r) (a : AdjoinRoot (X ^ r - 1 : R[X])) :
    aksSubstitutionEquiv R h a = aksSubstitution R r k a :=
  (rfl)

/-- The inverse of the automorphism `σ_k` is the substitution `σ_m`, for any inverse `m` of `k`
modulo `r`. -/
theorem aksSubstitutionEquiv_symm_apply {m : ℕ} (h : k.Coprime r) (hm : k * m ≡ 1 [MOD r])
    (a : AdjoinRoot (X ^ r - 1 : R[X])) :
    (aksSubstitutionEquiv R h).symm a = aksSubstitution R r m a := by
  rw [AlgEquiv.symm_apply_eq, aksSubstitutionEquiv_apply, ← AlgHom.comp_apply,
    aksSubstitution_comp, aksSubstitution_congr hm, aksSubstitution_one, AlgHom.id_apply]

/-- Over `ZMod p`, with `p` prime, the substitution `σ_p` is the Frobenius map `a ↦ a ^ p`. -/
theorem aksSubstitution_frobenius {p : ℕ} [Fact p.Prime]
    (a : AdjoinRoot (X ^ r - 1 : (ZMod p)[X])) :
    aksSubstitution (ZMod p) r p a = a ^ p := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [aksSubstitution_mk, ← expand_aeval, ZMod.expand_card, AdjoinRoot.aeval_eq, map_pow]

variable (R r k) in
/-- The elements `a` of `R[X] ⧸ (X ^ r - 1)` on which the substitution `σ_k` is the `k`-th power
map, `σ_k a = a ^ k`. They form a submonoid. -/
def aksPowerCompatible : Submonoid (AdjoinRoot (X ^ r - 1 : R[X])) :=
  (aksSubstitution R r k : _ →* _).eqLocusM (powMonoidHom k)

/-- Membership in `aksPowerCompatible R r k` is the equation `σ_k a = a ^ k`. -/
@[simp]
theorem mem_aksPowerCompatible {a : AdjoinRoot (X ^ r - 1 : R[X])} :
    a ∈ aksPowerCompatible R r k ↔ aksSubstitution R r k a = a ^ k :=
  Iff.rfl

/-- If `σ_k a = a ^ k` and `σ_j a = a ^ j`, then `σ_(k * j) a = a ^ (k * j)`. -/
theorem mem_aksPowerCompatible_mul {a : AdjoinRoot (X ^ r - 1 : R[X])}
    (hk : a ∈ aksPowerCompatible R r k) (hj : a ∈ aksPowerCompatible R r j) :
    a ∈ aksPowerCompatible R r (k * j) := by
  rw [mem_aksPowerCompatible] at *
  rw [← aksSubstitution_comp, AlgHom.comp_apply, hj, map_pow, hk, pow_mul]

/-- If `σ_k a = a ^ k`, then `σ_(k ^ u) a = a ^ (k ^ u)` for every `u`. -/
theorem mem_aksPowerCompatible_pow {a : AdjoinRoot (X ^ r - 1 : R[X])}
    (hk : a ∈ aksPowerCompatible R r k) (u : ℕ) : a ∈ aksPowerCompatible R r (k ^ u) := by
  induction u with
  | zero => simp
  | succ u ih => exact pow_succ k u ▸ mem_aksPowerCompatible_mul ih hk

/-- Over `ZMod p`, with `p` prime, every element of `(ZMod p)[X] ⧸ (X ^ r - 1)` lies in `D(p)`. -/
theorem mem_aksPowerCompatible_frobenius {p : ℕ} [Fact p.Prime]
    (a : AdjoinRoot (X ^ r - 1 : (ZMod p)[X])) : a ∈ aksPowerCompatible (ZMod p) r p :=
  mem_aksPowerCompatible.2 (aksSubstitution_frobenius a)

/-- For a natural number `c`, the element `ξ + c` lies in `D(k)` exactly when
`(ξ + c) ^ k = ξ ^ k + c`. -/
theorem root_add_natCast_mem_aksPowerCompatible_iff {c : ℕ} :
    AdjoinRoot.root (X ^ r - 1 : R[X]) + (c : AdjoinRoot (X ^ r - 1 : R[X])) ∈
        aksPowerCompatible R r k ↔
      (AdjoinRoot.root (X ^ r - 1 : R[X]) + (c : AdjoinRoot (X ^ r - 1 : R[X]))) ^ k =
        AdjoinRoot.root (X ^ r - 1 : R[X]) ^ k + (c : AdjoinRoot (X ^ r - 1 : R[X])) := by
  rw [mem_aksPowerCompatible, map_add, aksSubstitution_root, map_natCast, eq_comm]

end TauCeti.Computational

end
