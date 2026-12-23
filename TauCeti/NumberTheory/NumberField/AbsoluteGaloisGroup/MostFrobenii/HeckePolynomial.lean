/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.ApproximatingMonoid

/-!
# Attached representations from Hecke eigenvalues of uniform limits

Let `f ≠ 0` be a uniform limit of combinations of functions `s` that carry continuous
representations `r s` of `G_F = Field.absoluteGaloisGroup F` on `Fin n → K`, `K` an algebraically
closed ultrametric field of characteristic zero, with Frobenius characteristic polynomials the
images under `j : ℂ →+* K` of polynomials `Q s`. If, at almost all places of prime residue order,
operators that do not increase sup norms have `f` and the `s` as eigenvectors with eigenvalues
`-j (t i)`, where the `t i` are the Hecke eigenvalues of the Hecke polynomials
`TauCeti.glnHeckePolynomial` (`P` for `f`, `Q s` for `s`), then a representation is attached to
`j ∘ P`. The Hecke operators are rescaled by the coefficients `(-1) ^ i q ^ (i choose 2)` of the
Hecke polynomial, of norm at most `1`, and
`TauCeti.ContinuousRep.exists_isAttached_of_mem_closure_span` applies.

## Main results

* `TauCeti.ContinuousRep.exists_isAttached_of_glnHeckePolynomial`: a representation attached to
  the Hecke polynomials of a uniform limit of combinations of functions with representations.

## Provenance

Adapted from `New.GaloisRep.exists_attached_of_coeff_mem` and the first half of
`New.GaloisRep.exists_attached_and_isCompatibleAt_of_mem_uniformClosure` in
`src/Lib/GaloisRep/Main/SplitCase.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology NumberField IsDedekindDomain Polynomial

namespace TauCeti.ContinuousRep

open GaloisRep

/-- **Attached representations from Hecke eigenvalues.** Let `f ≠ 0` be a function `Z → K`, `K`
an algebraically closed ultrametric normed field of characteristic zero, in the uniform closure of
the span of a set `S` of functions, and let `j : ℂ →+* K`. Let each `s ∈ S` carry a continuous
representation `r s` of `G_F` on `Fin n → K` with Frobenius characteristic polynomials
`j (Q s)` along `mostFrobenii F`. Suppose that at all but finitely many places `w` with residue
field of prime order `q`, there are operators `T i`, `i ≤ n`, that do not increase sup norms and
act on `f` and on every `s` by `-j (t i)` and `-j (t' s i)`, where `P w` and `Q s w` are the
Hecke polynomials `glnHeckePolynomial n q` of `t` and `t' s`. If the coefficients
`-j ((P w).coeff (n - 1))` lie in a complete set `L` at all but finitely many such `w`, then some
continuous representation is attached to `j ∘ P`, with trace pairs as in
`exists_isAttached_of_mem_closure_span`. -/
theorem exists_isAttached_of_glnHeckePolynomial {F K Z : Type*} [Field F]
    [∀ g : Field.absoluteGaloisGroup F, NeBot (mostFrobeniiAt F g)]
    [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] {n : ℕ} [NeZero n]
    (j : ℂ →+* K) {S : Set (Z → K)} {f : Z → K} (hf₀ : f ≠ 0)
    (hf : UniformFun.ofFun f ∈
      closure (UniformFun.ofFun '' (Submodule.span K S : Set (Z → K))))
    (r : S → ContinuousRep (Field.absoluteGaloisGroup F) K (Fin n → K))
    (Q : S → HeightOneSpectrum (𝓞 F) → ℂ[X])
    (hr_frob : ∀ s, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      (r s y.frob).charpoly = (Q s y.place).map j)
    {L : Set K} (hL : IsComplete L) {P : HeightOneSpectrum (𝓞 F) → ℂ[X]}
    (hP_L : ∀ᶠ w in cofinite, (Nat.card (𝓞 F ⧸ w.asIdeal)).Prime →
      -j ((P w).coeff (n - 1)) ∈ L)
    (hE : ∀ᶠ w in cofinite, (Nat.card (𝓞 F ⧸ w.asIdeal)).Prime →
      ∃ T : Fin (n + 1) → (Z → K) →ₗ[K] Z → K,
        (∀ i (h : Z → K) (C : ℝ), (∀ x, ‖h x‖ ≤ C) → ∀ x, ‖T i h x‖ ≤ C) ∧
        (∃ t : Fin (n + 1) → ℂ, P w = glnHeckePolynomial n (Nat.card (𝓞 F ⧸ w.asIdeal) : ℂ) t ∧
          ∀ i, T i f = -j (t i) • f) ∧
        ∀ s : S, ∃ t : Fin (n + 1) → ℂ,
          Q s w = glnHeckePolynomial n (Nat.card (𝓞 F ⧸ w.asIdeal) : ℂ) t ∧
          ∀ i, T i s = -j (t i) • (s : Z → K)) :
    ∃ (k : ℕ → ℕ) (c : ∀ m, Fin (k m) → K) (y : (Σ m, Fin (k m)) → S)
      (N : Submonoid (K × ((Σ m, Fin (k m)) → K))), N.IsApproximating atTop c ∧
      (∀ (T : (Z → K) →ₗ[K] Z → K) (t : K) (φ : (Σ m, Fin (k m)) → K),
        (∀ (h : Z → K) (C : ℝ), (∀ x, ‖h x‖ ≤ C) → ∀ x, ‖T h x‖ ≤ C) →
        T f = t • f → (∀ i, T (y i) = φ i • (y i : Z → K)) → (t, φ) ∈ N) ∧
      ∃ ρ : ContinuousRep (Field.absoluteGaloisGroup F) K (Fin n → K),
        ρ.IsAttached (fun w ↦ (P w).map j) id ∧
        ∀ g, (ρ.toRepresentation.character g,
          fun i ↦ (r (y i)).toRepresentation.character g) ∈ N := by
  refine exists_isAttached_of_mem_closure_span hf₀ hf r (fun s w ↦ (Q s w).map j) hr_frob hL
    ?_ ?_ fun d hd ↦ ?_
  · filter_upwards [eventually_mostFrobenii hE] with y hy
    obtain ⟨-, -, ⟨t, hPt, -⟩, -⟩ := hy y.prime_natCard
    rw [Fintype.card_fin, hPt]
    exact (natDegree_map_le).trans (natDegree_glnHeckePolynomial_le _ _)
  · filter_upwards [eventually_mostFrobenii hP_L] with y hy
    simpa [coeff_map] using hy y.prime_natCard
  filter_upwards [eventually_mostFrobenii hE] with y hy
  obtain ⟨T, hT, ⟨t, hPt, hTf⟩, hTs⟩ := hy y.prime_natCard
  rw [Fintype.card_fin] at hd
  set q : ℕ := Nat.card (𝓞 F ⧸ y.place.asIdeal)
  let i : Fin (n + 1) := ⟨d, Nat.lt_succ_of_le hd⟩
  set a : K := (-1) ^ (n - d) * (q : K) ^ (n - d).choose 2 with ha
  have ha_le : ‖a‖ ≤ 1 := by
    rw [ha, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K q)
  have hcoeff (t : Fin (n + 1) → ℂ) :
      -((glnHeckePolynomial n (q : ℂ) t).map j).coeff d = a * -j (t i.rev) := by
    rw [coeff_map, coeff_glnHeckePolynomial_val (i := i)]
    simp [ha, i]
  refine ⟨a • T i.rev, fun h C hC x ↦ ?_, ?_, fun s ↦ ?_⟩
  · rw [LinearMap.smul_apply, Pi.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha_le).trans (hT _ h C hC x)
  · rw [hPt, hcoeff, LinearMap.smul_apply, hTf, smul_smul]
  · obtain ⟨t', hQt, hTt⟩ := hTs s
    rw [hQt, hcoeff, LinearMap.smul_apply, hTt, smul_smul]

end TauCeti.ContinuousRep
