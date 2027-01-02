/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Hilbertian.SeveralParameters.Basic
import TauCeti.RingTheory.MvPolynomial.FractionRing
import TauCeti.RingTheory.MvPolynomial.IrreducibleSpecialization

/-!
# Hilbert irreducibility in several parameters and several variables

Let `K` be a Hilbertian field of characteristic zero, `σ` a set of parameters and `ι` a set of
variables, not necessarily finite. For every finite family of polynomials `F ∈ K[T_σ][X_ι]`
irreducible over the field `K(T_σ)` there are points `t ∈ K^σ` at which every `F(t, X) ∈ K[X_ι]` is
irreducible and has the same monomials as `F`, and these points are Zariski dense: a nonzero
polynomial guard `g(t) ≠ 0` can be imposed. The same holds for polynomials that are irreducible in
`K[T_σ][X_ι]` and involve some variable `X_i`.

The case of one variable is `TauCeti.IsHilbertian.exists_eval_ne_zero_forall_irreducible_map_eval`.
Kronecker's substitution `X_i ↦ X ^ e_i` reduces the theorem to that case: `F(t, X)` is irreducible
as soon as finitely many polynomials `q ∈ K[T_σ][X]` in one variable, irreducible over `K(T_σ)`,
stay irreducible at `t` and a nonzero polynomial in `K[T_σ]` does not vanish at `t`
(`MvPolynomial.exists_forall_irreducible_map_of_irreducible_map_algebraMap`).

As in the case of one variable, the theorem is proved with the coordinates of `t` in prescribed sets
that meet every one-parameter Hilbert set.

## Main results

* `TauCeti.exists_forall_mem_eval_ne_zero_forall_irreducible_mvPolynomial_map_eval`: the theorem
  with the coordinates in prescribed sets.
* `TauCeti.IsHilbertian.exists_eval_ne_zero_forall_irreducible_mvPolynomial_map_eval`: Hilbert
  irreducibility in several parameters and variables over a Hilbertian field of characteristic zero.
* `TauCeti.IsHilbertian.exists_eval_ne_zero_forall_irreducible_mvPolynomial_map_eval_of_irreducible`
  (the same for polynomials irreducible in `K[T_σ][X_ι]` that are not constant).

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press (2000),
  §1.9, Lemma 1, and §4.4.
* The reduction is also formalized in B. Braams, `lean-POLY`
  (<https://github.com/bjbraams/lean-POLY>), `POLY/Irreducibility/HilbertKronecker.lean`.
-/

public section

open Polynomial

namespace TauCeti

open RationalSpecialization

variable {K : Type*} [Field K] {σ ι : Type*}

/-- **Hilbert irreducibility in several parameters and variables, with coordinates in prescribed
sets.** Let `σ` be any set of parameters and suppose that for every `i ∈ σ` the set `D i ⊆ K` meets
the Hilbert set of every finite family of irreducible polynomials in `K(T)[Y]`. Then for every
finite family `s` of polynomials in `K[T_σ][X_ι]` irreducible over the field `K(T_σ)` and every
nonzero `g ∈ K[T_σ]` there is a point `t` with `t i ∈ D i` for all `i` and `g(t) ≠ 0` such that
every specialization `F(t, X)`, for `F ∈ s`, is irreducible and has the same monomials as `F`. -/
theorem exists_forall_mem_eval_ne_zero_forall_irreducible_mvPolynomial_map_eval {D : σ → Set K}
    (hD : ∀ i, ∀ s : Finset (RatFunc K)[X], (∀ p ∈ s, Irreducible p) →
      (hilbertSet (s : Set (RatFunc K)[X]) ∩ D i).Nonempty)
    {s : Finset (MvPolynomial ι (MvPolynomial σ K))}
    (hs : ∀ F ∈ s, Irreducible (F.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    {g : MvPolynomial σ K} (hg : g ≠ 0) :
    ∃ t : σ → K, (∀ i, t i ∈ D i) ∧ MvPolynomial.eval t g ≠ 0 ∧
      ∀ F ∈ s, (F.map (MvPolynomial.eval t)).support = F.support ∧
        Irreducible (F.map (MvPolynomial.eval t)) := by
  classical
  have hstep (F : s) :=
    MvPolynomial.exists_forall_irreducible_map_of_irreducible_map_algebraMap (k := K)
      (hs F F.property)
  choose S a ha hS hirr using hstep
  have hcoeff : ∏ F ∈ s, ∏ μ ∈ F.support, F.coeff μ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun F _ ↦
      Finset.prod_ne_zero_iff.mpr fun μ hμ ↦ MvPolynomial.mem_support_iff.mp hμ
  obtain ⟨t, htD, ht, htS⟩ := exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval hD
    (s := Finset.univ.biUnion S) (by simpa using fun q F hF hq ↦ hS ⟨F, hF⟩ q hq)
    (mul_ne_zero (mul_ne_zero hg hcoeff) (Finset.prod_ne_zero_iff.mpr fun F (_ : F ∈ Finset.univ) ↦
      ha F))
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at ht
  refine ⟨t, htD, ht.1.1, fun F hF ↦ ⟨?_, ?_⟩⟩
  · refine (MvPolynomial.support_map_subset _ _).antisymm fun μ hμ ↦ ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    exact ht.1.2 F hF μ hμ
  · exact hirr ⟨F, hF⟩ _ (ht.2 _ (Finset.mem_univ _)) fun q hq ↦
      (htS q (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hq⟩)).2

/-- **Hilbert irreducibility in several parameters and variables.** Let `K` be a Hilbertian field of
characteristic zero, `σ` any set of parameters and `ι` any set of variables. For every finite
family `s` of polynomials in `K[T_σ][X_ι]` irreducible over the field `K(T_σ)`, the points `t ∈ K^σ`
at which every `F(t, X)`, for `F ∈ s`, is irreducible and has the same monomials as `F` are Zariski
dense: there is one with `g(t) ≠ 0` for every nonzero `g ∈ K[T_σ]`. -/
theorem IsHilbertian.exists_eval_ne_zero_forall_irreducible_mvPolynomial_map_eval [CharZero K]
    (hK : IsHilbertian K) {s : Finset (MvPolynomial ι (MvPolynomial σ K))}
    (hs : ∀ F ∈ s, Irreducible (F.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    {g : MvPolynomial σ K} (hg : g ≠ 0) :
    ∃ t : σ → K, MvPolynomial.eval t g ≠ 0 ∧
      ∀ F ∈ s, (F.map (MvPolynomial.eval t)).support = F.support ∧
        Irreducible (F.map (MvPolynomial.eval t)) := by
  obtain ⟨t, -, h⟩ := exists_forall_mem_eval_ne_zero_forall_irreducible_mvPolynomial_map_eval
    (D := fun _ ↦ Set.univ)
    (fun _ s hs ↦ by simpa using isHilbertian_iff_of_charZero.mp hK s hs) hs hg
  exact ⟨t, h⟩

/-- **Hilbert irreducibility for irreducible polynomials in the parameters and the variables.** Let
`K` be a Hilbertian field of characteristic zero, `σ` any set of parameters and `ι` any set of
variables. For every finite family `s` of irreducible polynomials in `K[T_σ][X_ι]`, each involving
some variable `X_i`, and every nonzero `g ∈ K[T_σ]` there is a point `t ∈ K^σ` with `g(t) ≠ 0` at
which every `F(t, X)`, for `F ∈ s`, is irreducible and has the same monomials as `F`. -/
theorem IsHilbertian.exists_eval_ne_zero_forall_irreducible_mvPolynomial_map_eval_of_irreducible
    [CharZero K] (hK : IsHilbertian K) {s : Finset (MvPolynomial ι (MvPolynomial σ K))}
    (hs : ∀ F ∈ s, Irreducible F ∧ F.totalDegree ≠ 0) {g : MvPolynomial σ K} (hg : g ≠ 0) :
    ∃ t : σ → K, MvPolynomial.eval t g ≠ 0 ∧
      ∀ F ∈ s, (F.map (MvPolynomial.eval t)).support = F.support ∧
        Irreducible (F.map (MvPolynomial.eval t)) :=
  hK.exists_eval_ne_zero_forall_irreducible_mvPolynomial_map_eval
    (fun F hF ↦ (MvPolynomial.prime_map_algebraMap (M := nonZeroDivisors _) le_rfl
      (hs F hF).1.prime (hs F hF).2).irreducible) hg

end TauCeti
