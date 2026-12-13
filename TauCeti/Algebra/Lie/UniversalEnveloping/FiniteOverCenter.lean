/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Finite
public import TauCeti.Algebra.Lie.UniversalEnveloping.PCenter
public import TauCeti.Algebra.Subalgebra.Center.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.FiniteType

/-!
# Finite generation over central subalgebras

Let `L` be a Lie algebra over a commutative ring `R` and let `S` be a commutative ring acting on
`U(L)` by central scalars. If the canonical images in `U(L)` of a finite family spanning `L` are
integral over `S`, then `U(L)` is finite as an `S`-module.

For a finite-dimensional Lie algebra over a field of prime characteristic `p` the central
`p`-polynomials of `TauCeti.Algebra.Lie.UniversalEnveloping.PCenter` supply such an `S`: one
`p`-polynomial for each member of a basis. The subalgebra of the center that they generate is
Noetherian, `U(L)` is finite over it, and each generator lies in the augmentation ideal.
The finiteness argument uses the monic-relation theorem of
`TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Finite`.

Those three conclusions are exactly the input to the Krull-intersection step of the
positive-characteristic proof of Ado--Iwasawa: Noetherianity and module-finiteness let the
generalized Krull intersection theorem apply, and augmentation membership makes the quotient of
`U(L)` by the ideal the generators span finite dimensional.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.exists_monic_and_natDegree_eq_and_aeval_ι_eq_zero`: a
  central `p`-polynomial in `ι x` gives a monic relation of degree `p ^ e` for `ι x` over any
  subalgebra of the centre containing it.
* `TauCeti.UniversalEnvelopingAlgebra.exists_pCentralGenerators_moduleFinite`: in prime
  characteristic, finitely many central `p`-polynomials generate a Noetherian coefficient algebra
  over which the enveloping algebra is module-finite.

## References

* N. Jacobson, *Lie Algebras*, Chapter VI, section 2.
-/

public section

open scoped Pointwise

universe u v

namespace TauCeti

namespace UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Field

variable (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L]

local notation "Uₖ" => _root_.UniversalEnvelopingAlgebra K L

/-- **A central `p`-polynomial is a monic relation of degree `p ^ e` for its Lie generator.**  If
an element `c` of a subalgebra `S` of the centre of `U(L)` is the `p`-polynomial
`ι x ^ p ^ e + ∑ i, a i • ι x ^ p ^ i` with `1 < p`, then `ι x` is a root of the monic polynomial
`X ^ p ^ e + ∑ i, a i X ^ p ^ i - c` over `S`, whose degree is `p ^ e`.  The degree bounds the
exponents of `ι x` needed to span `U(L)` over `S`. -/
theorem exists_monic_and_natDegree_eq_and_aeval_ι_eq_zero {p : ℕ} (hp : 1 < p) {e : ℕ}
    (a : Fin e → K) (x : L) {S : Subalgebra K (Subalgebra.center K Uₖ)} (c : S)
    (hc : ((c : Subalgebra.center K Uₖ) : Uₖ) = _root_.UniversalEnvelopingAlgebra.ι K x ^ p ^ e +
        ∑ i : Fin e, a i • _root_.UniversalEnvelopingAlgebra.ι K x ^ p ^ (i : ℕ)) :
    ∃ P : Polynomial S, P.Monic ∧ P.natDegree = p ^ e ∧
      Polynomial.aeval (_root_.UniversalEnvelopingAlgebra.ι K x) P = 0 := by
  have : Nontrivial Uₖ := (Bialgebra.algebraMap_injective (R := K) Uₖ).nontrivial
  have hKS : ∀ k : K, algebraMap S Uₖ (algebraMap K S k) = algebraMap K Uₖ k := fun k ↦
    (IsScalarTower.algebraMap_apply K S Uₖ k).symm
  let r : Polynomial S :=
    (∑ i : Fin e, Polynomial.C (algebraMap K S (a i)) * Polynomial.X ^ p ^ (i : ℕ)) -
      Polynomial.C c
  have hsum : Polynomial.degree
      (∑ i : Fin e, Polynomial.C (algebraMap K S (a i)) *
        Polynomial.X ^ p ^ (i : ℕ)) < (p ^ e : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt <|
      (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ ↦
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt <|
          WithBot.coe_lt_coe.mpr (Nat.pow_lt_pow_right hp i.isLt)
  have hr : Polynomial.degree r < (p ^ e : WithBot ℕ) :=
    (Polynomial.degree_sub_le _ _).trans_lt <| max_lt hsum <|
      Polynomial.degree_C_le.trans_lt <|
        WithBot.coe_lt_coe.mpr (pow_pos (Nat.zero_lt_of_lt hp) e)
  have hc' : algebraMap S Uₖ c =
      _root_.UniversalEnvelopingAlgebra.ι K x ^ p ^ e +
        ∑ i : Fin e, a i • _root_.UniversalEnvelopingAlgebra.ι K x ^ p ^ (i : ℕ) := by
    rw [Subalgebra.algebraMap_def, Subalgebra.centerAlgebra_algebraMap_apply, hc]
  refine ⟨Polynomial.X ^ p ^ e + r, Polynomial.monic_X_pow_add hr, ?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  dsimp only [r]
  -- The evaluation map is spelled out: with it left implicit, `map_add` and friends give `rw`
  -- and `simp` no way to pin down the `FunLike` class of `Polynomial ↥S →ₐ[↥S] U(L)`.
  rw [map_add (Polynomial.aeval (R := S) _), map_sub (Polynomial.aeval (R := S) _),
    map_sum (Polynomial.aeval (R := S) _)]
  simp only [map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hc', hKS,
    ← Algebra.smul_def]
  abel

/-- **The enveloping algebra is module-finite over a Noetherian algebra generated by central
`p`-polynomials.** For a finite-dimensional Lie algebra `L` over a field of prime characteristic
`p`, there is one central `p`-polynomial for each member of a finite basis. These elements lie in
the augmentation ideal. Their algebra `S` in the center of `U(L)` is Noetherian, and `U(L)` is a
finite `S`-module.

The generators are returned together with the exponent `e i` and the coefficients `a i` that
exhibit `c i` as a `p`-polynomial in the `i`-th member of `Module.finBasis K L`, and with their
augmentation-ideal membership, both of which are needed when passing to a finite-dimensional
quotient. -/
theorem exists_pCentralGenerators_moduleFinite (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K L] :
    ∃ (e : Fin (Module.finrank K L) → ℕ) (a : ∀ i, Fin (e i) → K)
      (c : Fin (Module.finrank K L) → Subalgebra.center K Uₖ),
      (∀ i, (c i : Uₖ) =
        _root_.UniversalEnvelopingAlgebra.ι K (Module.finBasis K L i) ^ p ^ e i +
          ∑ j : Fin (e i), a i j •
            _root_.UniversalEnvelopingAlgebra.ι K (Module.finBasis K L i) ^ p ^ (j : ℕ)) ∧
      (∀ i, (c i : Uₖ) ∈ (HopfIdeal.augmentation K Uₖ).toIdeal) ∧
      let S := Algebra.adjoin K (Set.range c)
      IsNoetherianRing S ∧ Module.Finite S Uₖ := by
  let b := Module.finBasis K L
  choose e a hc using fun i ↦ exists_pCentralPolynomial K L p (b i)
  let c : Fin (Module.finrank K L) → Subalgebra.center K Uₖ := fun i ↦
    ⟨_root_.UniversalEnvelopingAlgebra.ι K (b i) ^ p ^ e i +
      ∑ j : Fin (e i), a i j •
        _root_.UniversalEnvelopingAlgebra.ι K (b i) ^ p ^ (j : ℕ), hc i⟩
  refine ⟨e, a, c, fun _ ↦ rfl, ?_, ?_⟩
  · intro i
    exact pPolynomial_ι_mem_augmentation_toIdeal K L
      (Fact.out : p.Prime).ne_zero (e i) (a i) (b i)
  · let S := Algebra.adjoin K (Set.range c)
    let _ : Algebra.FiniteType K S :=
      Algebra.FiniteType.adjoin_of_finite (Set.finite_range c)
    refine ⟨Algebra.FiniteType.isNoetherianRing K S, ?_⟩
    exact moduleFinite_of_isIntegral_of_span_eq_top K L S b b.span_eq (AlgHom.id K Uₖ)
      Function.surjective_id
      fun i ↦ by
        obtain ⟨P, hP, -, hPx⟩ := exists_monic_and_natDegree_eq_and_aeval_ι_eq_zero K L
          (Fact.out : p.Prime).one_lt (a i) (b i)
          (⟨c i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : S) rfl
        exact ⟨P, hP, by rwa [← Polynomial.aeval_def]⟩

end Field

end UniversalEnvelopingAlgebra

end TauCeti
