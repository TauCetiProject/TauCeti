/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.PolynomialTwist
public import TauCeti.NumberTheory.StickelbergerSystem.SingletonValuation
public import TauCeti.NumberTheory.Cyclotomic.Stickelberger.Line
public import TauCeti.RingTheory.Polynomial.Gauss.Valuation.OneAddXPowCongruence
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Stickelberger systems on a line

Let `Θ_Q ∈ O[C_Q]` be a Stickelberger system (`TauCeti.IsStickelbergerSystem`) with twisting
character `ϑ`, exponents `e_1, …, e_r` and place parameters `q_v`, and let `χ : G → ℤ/n` be a
character. For a finite set `Q` of places put `P_Q(X) = Σ_c a_c (1 + X) ^ χ(g_c)` for
`Θ_Q = Σ_c a_c [c]`, read through the lifts `g_c` of the system. At `X = ζ - 1` with `ζ ^ n = 1`
this is the value of the character `ζ ^ χ` at `Θ_Q`, and at `X = 0` the value of the trivial
character.

Let `J` be an auxiliary set containing a place `P₀`, with Frobenius elements `φ_v` at its places,
such that the characters `ζ ^ χ` have modulus `{P₀}` and `χ(φ_v) = 1` for `v ≠ P₀`. Then the norm
relations of the system at the roots of unity of order `n` say that `P_J` is congruent, modulo
`(1 + X) ^ n - 1` and up to a power of `1 + X`, to `P_{P₀}` times the cleared product of the Euler
pairs at the places `v ≠ P₀` of `J` (`TauCeti.Stickelberger.clearedEulerProduct`).

For `n = p ^ N` and an additive valuation `v` with infinite residue field, the constant term
`1(Θ_{P₀})` of `P_{P₀}` has valuation at most `β = v(1(Θ_∅)) + 2r v(ϑ(g₀) - 1)` when `ϑ(φ_{P₀})` is
close to `ϑ(g₀)` and `q_{P₀}` close to `1`
(`TauCeti.IsStickelbergerSystem.addValuation_evalMonoidAlgebra_element_singleton_le`), and the
Euler pairs are units. The congruence then bounds the valuation of `P_J` at some point of every
circle `v(x) = v(c)` with `0 ≤ v(c) ≤ v(p)` small enough against `N`: there
`v(P_J(x)) ≤ β + 2r |J \ {P₀}| v(c)`.

For a family of characters `χ_w` indexed by `J`, the multivariate polynomial is obtained by
evaluating `Θ_J` against `∏_w (1 + X_w) ^ χ_w`. On the `P₀` coordinate line, where all other
coordinates are zero, this polynomial specializes to `P_J` for `χ = χ_{P₀}`. Under the valuation
hypotheses above, the bound therefore holds at a point with all coordinate valuations at least
`v(c)`.

## Main results

* `TauCeti.eval_evalMonoidAlgebra_one_add_X_pow`: the value of `P_Q` at an arbitrary point.
* `TauCeti.eval_sub_one_evalMonoidAlgebra_one_add_X_pow`,
  `TauCeti.eval_zero_evalMonoidAlgebra_one_add_X_pow`: the values of `P_Q` at `ζ - 1` and at `0`.
* `TauCeti.evalMonoidAlgebra_mem_lifts`: `P_Q` lifts along a ring hom whose range contains `O`.
* `TauCeti.IsStickelbergerSystem.one_add_X_pow_sub_one_dvd_evalMonoidAlgebra_sub`: the congruence
  of `P_J` with `P_{P₀}` times the cleared Euler product.
* `TauCeti.IsStickelbergerSystem.exists_addValuation_eval_evalMonoidAlgebra_le`: the bound
  `v(P_J(x)) ≤ β + 2r |J \ {P₀}| v(c)` at some `x` with `v(x) = v(c)`.
* `TauCeti.IsStickelbergerSystem.exists_addValuation_aeval_evalMonoidAlgebra_le`: under the same
  hypotheses for the character at `P₀`, the bound holds for the multivariate polynomial of a
  family of characters indexed by `J`, at a point with all coordinate valuations at least `v(c)`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/New/Congruences/Selmer/StickelbergerLine.lean`: `New.Selmer.coe_eval_groupRingEval_lineChar`,
`New.Selmer.coe_eval_zero_groupRingEval_lineChar`,
`New.Selmer.StickelbergerSystem.groupRingEval_element_eq_mul_prod_eulerFactor`,
`New.Selmer.StickelbergerSystem.exists_congruence_lineChar_element` and
`New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le`. There the system is the
concrete one on the norm-one class groups of a CM field, valued in the integral elements of an
algebraic closure of `ℚ_ℓ`, and the primes `J` are tied primes. Here the system, the valuation and
the hypotheses on `J` are abstract. The file proves the one-variable estimate and uses it to bound
the multivariate evaluation of `∏_w (1 + X_w) ^ χ_w` on `Θ_J` by setting `X_{P₀} = x` and the
other coordinates to zero.
-/

public section

open Polynomial Finset

namespace TauCeti

section Line

variable {K O C G : Type*} [CommSemiring O] (lift : C → G)

/-- At `X = x`, evaluating `g ↦ (1 + X) ^ e(g)` for a natural-number exponent function `e` on a
monoid-algebra element `a` gives the value on `a` of `g ↦ (1 + x) ^ e(g)`. -/
theorem eval_evalMonoidAlgebra_one_add_X_pow [CommSemiring K] [Algebra O K] (e : G → ℕ) (x : K)
    (a : MonoidAlgebra O C) :
    (evalMonoidAlgebra lift (fun g ↦ (1 + X : K[X]) ^ e g) a).eval x =
      evalMonoidAlgebra lift (fun g ↦ (1 + x) ^ e g) a := by
  have hEval := map_evalMonoidAlgebra lift ((leval x).restrictScalars O)
    (fun g ↦ (1 + X : K[X]) ^ e g) a
  simp only [LinearMap.restrictScalars_apply, leval_apply] at hEval
  rw [hEval]
  refine congrArg (evalMonoidAlgebra lift · a) (funext fun g ↦ ?_)
  rw [eval_pow, eval_add, eval_one, eval_X]

/-- At `X = ζ - 1` with `ζ ^ n = 1`, evaluating `g ↦ (1 + X) ^ χ(g)` on an element `a` of the
monoid algebra gives the value of the character `g ↦ ζ ^ χ(g)` on `a`. -/
theorem eval_sub_one_evalMonoidAlgebra_one_add_X_pow [Monoid G] {n : ℕ}
    (χ : G →* Multiplicative (ZMod n)) [CommRing K] [Algebra O K] [NeZero n] {ζ : K}
    (hζ : ζ ^ n = 1) (a : MonoidAlgebra O C) :
    (evalMonoidAlgebra lift (fun g ↦ (1 + X : K[X]) ^ (χ g).toAdd.val) a).eval (ζ - 1) =
      evalMonoidAlgebra lift ((AddChar.zmodChar n hζ).toMonoidHom.comp χ) a := by
  rw [eval_evalMonoidAlgebra_one_add_X_pow lift (fun g ↦ (χ g).toAdd.val), add_sub_cancel]
  exact congrArg (evalMonoidAlgebra lift · a) (funext fun g ↦ by simp [AddChar.zmodChar_apply])

/-- At `X = 0`, evaluating `g ↦ (1 + X) ^ e(g)` for a natural-number exponent function `e` on `a`
gives the value of the trivial character on `a`. -/
theorem eval_zero_evalMonoidAlgebra_one_add_X_pow [Monoid G] [CommSemiring K] [Algebra O K]
    (e : G → ℕ)
    (a : MonoidAlgebra O C) :
    (evalMonoidAlgebra lift (fun g ↦ (1 + X : K[X]) ^ e g) a).eval 0 =
      evalMonoidAlgebra lift (1 : G →* K) a := by
  rw [eval_evalMonoidAlgebra_one_add_X_pow lift e]
  exact congrArg (evalMonoidAlgebra lift · a) (funext fun g ↦ by simp)

end Line

section Lifts

variable {R S O C G : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring O] [Algebra O S]

/-- If `O` maps into the range of `f : R →+* S` and `F` takes values in the polynomials that lift
along `f`, then `evalMonoidAlgebra lift F a` lifts along `f`. -/
theorem evalMonoidAlgebra_mem_lifts (f : R →+* S) (hO : ∀ o : O, algebraMap O S o ∈ Set.range f)
    (lift : C → G) {F : G → S[X]} (hF : ∀ g, F g ∈ lifts f) (a : MonoidAlgebra O C) :
    evalMonoidAlgebra lift F a ∈ lifts f := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa using add_mem ha hb
  | single c r =>
    obtain ⟨r', hr'⟩ := hO r
    rw [evalMonoidAlgebra_single, Algebra.smul_def, Polynomial.algebraMap_apply, ← hr']
    exact mul_mem (C_mem_lifts f r') (hF _)

end Lifts

namespace IsStickelbergerSystem

variable {K O ι G : Type*} [Field K] [DecidableEq ι] [CommSemiring O] [Algebra O K] [Monoid G]
  {C : Finset ι → Type*} {lift : ∀ Q : Finset ι, C Q → G}
  {IsAux : Finset ι → Prop} {HasModulus : Finset ι → (G →* K) → Prop}
  {q : ι → K} {IsFrob : ι → G → Prop} {g₀ : G} {twistChar : G →* Kˣ} {exponents : List ℤ}
  {element : ∀ Q : Finset ι, MonoidAlgebra O (C Q)}

/-- **The norm relation on a line, as a congruence.** Let `χ : G → ℤ/n` be a character, `ζ₀` a
primitive `n`-th root of unity, `J` an auxiliary set containing `P₀`, and suppose that the
characters `ζ ^ χ` have modulus `{P₀}` for all `ζ` with `ζ ^ n = 1`, and that `χ(φ_v) = 1` for
Frobenius elements `φ_v` at the places `v ≠ P₀` of `J`. Then the polynomials
`P_Q = Σ a_c (1 + X) ^ χ(g_c)` attached to `Θ_Q = Σ a_c [c]` satisfy
`P_J ≡ (1 + X) ^ ((n - 1) |s|) P_{P₀} B` modulo `(1 + X) ^ n - 1`, where `B` is the cleared
product of the Euler pairs `(ϑ(φ_v) q_v ^ (-e), ϑ(φ_v)⁻¹ q_v ^ (-e))` over `s`, the pairs of a
place `v ≠ P₀` of `J` and a position `e` in the exponent list. -/
theorem one_add_X_pow_sub_one_dvd_evalMonoidAlgebra_sub
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    (hAux_anti : ∀ {A B : Finset ι}, A ⊆ B → IsAux B → IsAux A)
    (hMod_mono : ∀ {A B : Finset ι} {ψ : G →* K}, A ⊆ B → HasModulus A ψ → HasModulus B ψ)
    {n : ℕ} [NeZero n] {ζ₀ : K} (hζ₀ : IsPrimitiveRoot ζ₀ n) (χ : G →* Multiplicative (ZMod n))
    {J : Finset ι} {P₀ : ι} (hP₀ : P₀ ∈ J) (hJ : IsAux J)
    (hmod : ∀ (ζ : K) (hζ : ζ ^ n = 1),
      HasModulus {P₀} ((AddChar.zmodChar n hζ).toMonoidHom.comp χ))
    {φ : ι → G} (hφ : ∀ v ∈ J.erase P₀, IsFrob v (φ v))
    (hχ : ∀ v ∈ J.erase P₀, χ (φ v) = Multiplicative.ofAdd 1) :
    ((1 + X : K[X]) ^ n - 1) ∣
      evalMonoidAlgebra (lift J) (fun g ↦ (1 + X : K[X]) ^ (χ g).toAdd.val) (element J) -
        (1 + X : K[X]) ^ ((n - 1) * #(J.erase P₀ ×ˢ (univ : Finset (Fin exponents.length)))) *
          (evalMonoidAlgebra (lift {P₀}) (fun g ↦ (1 + X : K[X]) ^ (χ g).toAdd.val)
              (element {P₀}) *
            Stickelberger.clearedEulerProduct (J.erase P₀ ×ˢ univ)
              (fun x : ι × Fin exponents.length ↦
                (twistChar (φ x.1) : K) * q x.1 ^ (-exponents[x.2] : ℤ))
              (fun x : ι × Fin exponents.length ↦
                (twistChar (φ x.1) : K)⁻¹ * q x.1 ^ (-exponents[x.2] : ℤ))) := by
  rw [Stickelberger.one_add_X_pow_sub_one_dvd_sub_mul_mul_clearedEulerProduct_iff (RingHom.id K)
    Function.injective_id (NeZero.pos n) hζ₀]
  intro z hz
  simp only [eval₂_id, RingHom.id_apply]
  rw [eval_sub_one_evalMonoidAlgebra_one_add_X_pow _ _ hz,
    eval_sub_one_evalMonoidAlgebra_one_add_X_pow _ _ hz]
  set ψ : G →* K := (AddChar.zmodChar n hz).toMonoidHom.comp χ
  have hunion : {P₀} ∪ J.erase P₀ = J := by
    rw [← insert_eq, insert_erase hP₀]
  have hrel := h.evalMonoidAlgebra_element_union hAux_anti hMod_mono
    (disjoint_singleton_left.2 (notMem_erase P₀ J)) (by rwa [hunion]) (hmod z hz) hφ
  rw [hunion] at hrel
  rw [hrel, prod_product]
  congr 1
  refine prod_congr rfl fun v hv ↦ ?_
  have hψ : ψ (φ v) = z := by
    simpa [ψ, hχ v hv] using AddChar.zmodChar_apply' hz 1
  rw [hψ, symmetricEulerFactor_mul_eq_prod_map, ← Fin.prod_univ_fun_getElem]
  simp only [Fin.getElem_fin]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- **The value of a Stickelberger element on a line.** Let `v` be an additive valuation of `K`
with infinite residue field, nonnegative on the coefficients `O`, under which the twisting
character `ϑ` takes unit values. Let `χ : G → ℤ/p^N` be a character, `ζ₀` a primitive `p^N`-th
root of unity, `J` an auxiliary set containing `P₀`, with Frobenius elements `φ_v` at the places
of `J`, such that the characters `ζ ^ χ` (`ζ ^ p^N = 1`) have modulus `{P₀}` and `χ(φ_v) = 1` for
`v ≠ P₀`, and the parameters `q_v` of the places `v ≠ P₀` are units. Let
`β = v(1(Θ_∅)) + 2r v(ϑ(g₀) - 1)`, with `r` the number of exponents, and suppose `β < M` for
some `M` up to which `ϑ(φ_{P₀}) ≡ ϑ(g₀)` and `q_{P₀} ≡ 1`. Then for every `c` with
`0 ≤ v(c) ≤ v(p)` and `β + 2r|J \ {P₀}| v(c) < (N + 1) v(c)`, the polynomial
`P(X) = Σ a_c (1 + X) ^ χ(g_c)` attached to `Θ_J = Σ a_c [c]` satisfies
`v(P(x)) ≤ β + 2r|J \ {P₀}| v(c)` at some `x` with `v(x) = v(c)`. -/
theorem exists_addValuation_eval_evalMonoidAlgebra_le
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    (v : AddValuation K (WithTop Γ))
    [Infinite (IsLocalRing.ResidueField v.toValuation.valuationSubring)]
    (hAux_anti : ∀ {A B : Finset ι}, A ⊆ B → IsAux B → IsAux A)
    (hMod_mono : ∀ {A B : Finset ι} {ψ : G →* K}, A ⊆ B → HasModulus A ψ → HasModulus B ψ)
    (hMod_one : HasModulus ∅ 1)
    {p N : ℕ} [NeZero p] {ζ₀ : K} (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ N))
    (χ : G →* Multiplicative (ZMod (p ^ N)))
    {J : Finset ι} {P₀ : ι} (hP₀ : P₀ ∈ J) (hJ : IsAux J)
    (hmod : ∀ (ζ : K) (hζ : ζ ^ (p ^ N) = 1),
      HasModulus {P₀} ((AddChar.zmodChar (p ^ N) hζ).toMonoidHom.comp χ))
    {φ : ι → G} (hφ : ∀ v ∈ J, IsFrob v (φ v))
    (hχ : ∀ v ∈ J.erase P₀, χ (φ v) = Multiplicative.ofAdd 1)
    (hO : ∀ o : O, 0 ≤ v (algebraMap O K o)) (hϑ : ∀ g, v (twistChar g : K) = 0)
    (hq : ∀ w ∈ J.erase P₀, v (q w) = 0)
    {M : WithTop Γ} (hφM : M ≤ v ((twistChar (φ P₀) : K) - twistChar g₀))
    (hqM : M ≤ v (q P₀ - 1))
    (hβ : v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
        (2 * exponents.length) • v ((twistChar g₀ : K) - 1) < M)
    {c : K} (hc : 0 ≤ v c) (hcp : v c ≤ v (p : K))
    (hsep : v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
        (2 * exponents.length) • v ((twistChar g₀ : K) - 1) +
        (2 * exponents.length * #(J.erase P₀)) • v c < (N + 1) • v c) :
    ∃ x : K, v x = v c ∧
      v ((evalMonoidAlgebra (lift J) (fun g ↦ (1 + X : K[X]) ^ (χ g).toAdd.val)
          (element J)).eval x) ≤
        v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
          (2 * exponents.length) • v ((twistChar g₀ : K) - 1) +
          (2 * exponents.length * #(J.erase P₀)) • v c := by
  classical
  set V := v.toValuation with hV
  set β := v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
    (2 * exponents.length) • v ((twistChar g₀ : K) - 1)
  set s := J.erase P₀ ×ˢ (univ : Finset (Fin exponents.length))
  set a : ι × Fin exponents.length → K :=
    fun x ↦ (twistChar (φ x.1) : K) * q x.1 ^ (-exponents[x.2] : ℤ)
  set b : ι × Fin exponents.length → K :=
    fun x ↦ (twistChar (φ x.1) : K)⁻¹ * q x.1 ^ (-exponents[x.2] : ℤ)
  set A := evalMonoidAlgebra (lift {P₀}) (fun g ↦ (1 + X : K[X]) ^ (χ g).toAdd.val)
    (element {P₀})
  set B := Stickelberger.clearedEulerProduct s a b
  obtain ⟨H, hH⟩ := h.one_add_X_pow_sub_one_dvd_evalMonoidAlgebra_sub hAux_anti hMod_mono hζ₀ χ
    hP₀ hJ hmod (fun w hw ↦ hφ w (mem_of_mem_erase hw)) hχ
  -- The Euler pairs are units.
  have hab (x : ι × Fin exponents.length) (hx : x ∈ s) : V (a x) = 1 ∧ V (b x) = 1 := by
    have hqx := hq x.1 (mem_product.1 hx).1
    simp [a, b, hV, AddValuation.toValuation_apply, hqx, hϑ]
  have ha : ∏ x ∈ s, a x ≠ 0 :=
    prod_ne_zero_iff.2 fun x hx h0 ↦ by simpa [h0] using (hab x hx).1
  have hB_lead : v B.leadingCoeff = 0 := by
    refine ((AddValuation.toValuation_eq_toValuation_iff v (y := 1)).1 ?_).trans v.map_one
    rw [map_one, Stickelberger.leadingCoeff_clearedEulerProduct ha, map_prod]
    exact prod_eq_one fun x hx ↦ by rw [Valuation.map_neg, (hab x hx).1]
  -- The polynomials have integral coefficients.
  have hmem {y : K} (hy : V y ≤ 1) : y ∈ Set.range V.integer.subtype :=
    ⟨⟨y, (Valuation.mem_integer_iff _ _).2 hy⟩, rfl⟩
  have hO' (o : O) : algebraMap O K o ∈ Set.range V.integer.subtype :=
    hmem ((AddValuation.mem_integer_toValuation_iff v).2 (hO o))
  have hX (m : ℕ) : (1 + X : K[X]) ^ m ∈ lifts V.integer.subtype :=
    pow_mem (add_mem (one_mem _) (X_mem_lifts _)) m
  have hB_lifts : B ∈ lifts V.integer.subtype := Stickelberger.clearedEulerProduct_mem_lifts _
    (fun x hx ↦ hmem (hab x hx).1.le) (fun x hx ↦ hmem (hab x hx).2.le)
  -- The constant term of `A` is the value at `Θ_{P₀}` of the trivial character.
  have hA0 : v (A.coeff 0) ≤ β := by
    rw [coeff_zero_eq_eval_zero,
      eval_zero_evalMonoidAlgebra_one_add_X_pow _ (fun g ↦ (χ g).toAdd.val)]
    exact h.addValuation_evalMonoidAlgebra_element_singleton_le v
      (hAux_anti (singleton_subset_iff.2 hP₀) hJ) hMod_one (hφ P₀ hP₀) hO (hϑ g₀) hφM hqM hβ
  have hs : B.natDegree = 2 * exponents.length * #(J.erase P₀) := by
    rw [Stickelberger.natDegree_clearedEulerProduct ha, card_product, card_univ, Fintype.card_fin]
    ring
  obtain ⟨x, hx, hPx⟩ := v.exists_eval_le_of_one_add_X_pow_congruence
    (evalMonoidAlgebra_mem_lifts _ hO' _ (fun _ ↦ hX _) _)
    (evalMonoidAlgebra_mem_lifts _ hO' _ (fun _ ↦ hX _) _) hB_lifts hH hB_lead hc hcp
    (by rw [hs]; exact (add_le_add hA0 le_rfl).trans_lt hsep)
    (by rw [ENat.card_eq_top_of_infinite]; exact ENat.natCast_lt_top _)
  exact ⟨x, hx, hs ▸ hPx.trans (add_le_add hA0 le_rfl)⟩

/-- **The multivariate value of a Stickelberger element.** Let `v` be an additive valuation of `K`
with infinite residue field, nonnegative on `O`, under which the twisting character `ϑ` has unit
values. Let `J` be an auxiliary set containing `P₀`, with Frobenius elements `φ_w` and characters
`χ_w : G → ℤ/p^N` for `w ∈ J`, where `p ≠ 0` and `K` contains a primitive `p^N`-th root of unity.
Assume auxiliary sets are closed under subsets, admissibility for a modulus persists under
enlargement, and the trivial character is admissible for the empty modulus. Suppose
`ζ ^ χ_P₀` has modulus `{P₀}` for every `p^N`-th root `ζ`, `χ_P₀(φ_w) = 1` for `w ≠ P₀`,
and the parameters `q_w` are units for `w ≠ P₀`. Let `β = v(1(Θ_∅)) + 2r v(ϑ(g₀) - 1)`,
where `r` is the number of exponents, and suppose `β < M`, `v(ϑ(φ_P₀) - ϑ(g₀)) ≥ M`
and `v(q_P₀ - 1) ≥ M`. If
`0 ≤ v(c) ≤ v(p)` and `β + 2r|J \ {P₀}| v(c) < (N + 1) v(c)`, there is a point with each
coordinate of valuation at least `v(c)` at which the evaluation of `∏_w (1 + X_w) ^ χ_w` on
`Θ_J` has valuation at most `β + 2r|J \ {P₀}| v(c)`. -/
theorem exists_addValuation_aeval_evalMonoidAlgebra_le
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    (v : AddValuation K (WithTop Γ))
    [Infinite (IsLocalRing.ResidueField v.toValuation.valuationSubring)]
    (hAux_anti : ∀ {A B : Finset ι}, A ⊆ B → IsAux B → IsAux A)
    (hMod_mono : ∀ {A B : Finset ι} {ψ : G →* K}, A ⊆ B → HasModulus A ψ → HasModulus B ψ)
    (hMod_one : HasModulus ∅ 1)
    {p N : ℕ} [NeZero p] {ζ₀ : K} (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ N))
    {J : Finset ι} {P₀ : ι} (hP₀ : P₀ ∈ J) (hJ : IsAux J)
    (χ : J → G →* Multiplicative (ZMod (p ^ N)))
    (hmod : ∀ (ζ : K) (hζ : ζ ^ (p ^ N) = 1),
      HasModulus {P₀} ((AddChar.zmodChar (p ^ N) hζ).toMonoidHom.comp (χ ⟨P₀, hP₀⟩)))
    {φ : ι → G} (hφ : ∀ w ∈ J, IsFrob w (φ w))
    (hχ : ∀ w ∈ J.erase P₀, χ ⟨P₀, hP₀⟩ (φ w) = Multiplicative.ofAdd 1)
    (hO : ∀ o : O, 0 ≤ v (algebraMap O K o)) (hϑ : ∀ g, v (twistChar g : K) = 0)
    (hq : ∀ w ∈ J.erase P₀, v (q w) = 0)
    {M : WithTop Γ} (hφM : M ≤ v ((twistChar (φ P₀) : K) - twistChar g₀))
    (hqM : M ≤ v (q P₀ - 1))
    (hβ : v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
        (2 * exponents.length) • v ((twistChar g₀ : K) - 1) < M)
    {c : K} (hc : 0 ≤ v c) (hcp : v c ≤ v (p : K))
    (hsep : v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
        (2 * exponents.length) • v ((twistChar g₀ : K) - 1) +
        (2 * exponents.length * #(J.erase P₀)) • v c < (N + 1) • v c) :
    ∃ y : J → K, (∀ w, v c ≤ v (y w)) ∧
      v (MvPolynomial.aeval (R := O) y
        (evalMonoidAlgebra (lift J) (polynomialTwist (fun w g ↦ (χ w g).toAdd)) (element J))) ≤
        v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
          (2 * exponents.length) • v ((twistChar g₀ : K) - 1) +
          (2 * exponents.length * #(J.erase P₀)) • v c := by
  obtain ⟨x, hx, hval⟩ := h.exists_addValuation_eval_evalMonoidAlgebra_le v hAux_anti hMod_mono
    hMod_one hζ₀ (χ ⟨P₀, hP₀⟩) hP₀ hJ hmod hφ hχ hO hϑ hq hφM hqM hβ hc hcp hsep
  let first : J := ⟨P₀, hP₀⟩
  let y := Function.update (0 : J → K) first x
  refine ⟨y, ?_, ?_⟩
  · intro w
    by_cases hw : w = first
    · subst w
      simp only [y, Function.update_self, hx, le_refl]
    · simp only [y, Function.update_of_ne hw, Pi.zero_apply, v.map_zero, le_top]
  · have hEval := map_evalMonoidAlgebra (lift J) (MvPolynomial.aeval (R := O) y).toLinearMap
      (polynomialTwist fun w g ↦ (χ w g).toAdd) (element J)
    simp only [AlgHom.toLinearMap_apply, aeval_polynomialTwist] at hEval
    rw [hEval]
    have hProd (g : G) : ∏ w, (1 + y w) ^ (χ w g).toAdd.val =
        (1 + x) ^ (χ first g).toAdd.val := by
      rw [Finset.prod_eq_single_of_mem first (Finset.mem_univ _)]
      · simp only [y, Function.update_self]
      · intro w _ hw
        simp only [y, Function.update_of_ne hw, Pi.zero_apply, add_zero, one_pow]
    rw [funext hProd, ← eval_evalMonoidAlgebra_one_add_X_pow (lift J)
      (fun g ↦ (χ first g).toAdd.val) x]
    exact hval

end IsStickelbergerSystem

end TauCeti
