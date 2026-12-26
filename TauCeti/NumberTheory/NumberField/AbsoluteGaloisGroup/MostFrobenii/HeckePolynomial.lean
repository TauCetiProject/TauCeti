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
images under a ring homomorphism `j : A →+* K` of polynomials `Q s`. Suppose that, for most
Frobenius data, operators that do not increase sup norms have `f` and the `s` as eigenvectors with
eigenvalues `-j (t i)`, where the `t i` are the Hecke eigenvalues of the Hecke polynomials
`TauCeti.glnHeckePolynomial` (`P` for `f`, `Q s` for `s`), and that the `-j ((P w).coeff (n - 1))`
lie in a complete subset of `K`. Then a representation is attached to `j ∘ P`. The field `K` is
ultrametric so that the integers `q ^ (i choose 2)` in the coefficients of the Hecke polynomial
have norm at most `1`.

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
the span of a set `S` of functions, and let `j : A →+* K` be a ring homomorphism. Let each `s ∈ S`
carry a continuous representation `r s` of `G_F` on `Fin n → K` with Frobenius characteristic
polynomials `j (Q s)` along `mostFrobenii F`. Suppose that along `mostFrobenii F`, at the place `w`
with residue field of order `q`, there are operators `T i`, `i ≤ n`, that do not increase sup
norms and act on `f` and on every `s` by `-j (t i)` and `-j (t' s i)`, where `P w` and `Q s w` are
the Hecke polynomials `glnHeckePolynomial n q` of `t` and `t' s`. If the coefficients
`-j ((P w).coeff (n - 1))` lie in a complete set `L` along `mostFrobenii F`, then some continuous
representation is attached to `j ∘ P`, with trace pairs as in
`exists_isAttached_of_mem_closure_span`. Hypotheses at all but finitely many places yield those
along `mostFrobenii F` by `eventually_mostFrobenii`. -/
theorem exists_isAttached_of_glnHeckePolynomial {F K Z A : Type*} [Field F]
    [∀ g : Field.absoluteGaloisGroup F, NeBot (mostFrobeniiAt F g)]
    [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Ring A] {n : ℕ}
    [NeZero n] (j : A →+* K) {S : Set (Z → K)} {f : Z → K} (hf₀ : f ≠ 0)
    (hf : UniformFun.ofFun f ∈
      closure (UniformFun.ofFun '' (Submodule.span K S : Set (Z → K))))
    (r : S → ContinuousRep (Field.absoluteGaloisGroup F) K (Fin n → K))
    (Q : S → HeightOneSpectrum (𝓞 F) → A[X])
    (hr_frob : ∀ s, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      (r s y.frob).charpoly = (Q s y.place).map j)
    {L : Set K} (hL : IsComplete L) {P : HeightOneSpectrum (𝓞 F) → A[X]}
    (hP_L : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, -j ((P y.place).coeff (n - 1)) ∈ L)
    (hE : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∃ T : Fin (n + 1) → (Z → K) →ₗ[K] Z → K,
        (∀ i (h : Z → K) (C : ℝ), (∀ x, ‖h x‖ ≤ C) → ∀ x, ‖T i h x‖ ≤ C) ∧
        (∃ t : Fin (n + 1) → A,
          P y.place = glnHeckePolynomial n (Nat.card (𝓞 F ⧸ y.place.asIdeal) : A) t ∧
          ∀ i, T i f = -j (t i) • f) ∧
        ∀ s : S, ∃ t : Fin (n + 1) → A,
          Q s y.place = glnHeckePolynomial n (Nat.card (𝓞 F ⧸ y.place.asIdeal) : A) t ∧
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
  · filter_upwards [hE] with y ⟨_, _, ⟨t, hPt, _⟩, _⟩
    rw [Fintype.card_fin, hPt]
    exact (natDegree_map_le).trans (natDegree_glnHeckePolynomial_le _ _)
  · exact hP_L.mono fun y hy ↦ by simpa [coeff_map] using hy
  filter_upwards [hE] with y ⟨T, hT, ⟨t, hPt, hTf⟩, hTs⟩
  rw [Fintype.card_fin] at hd
  set q : ℕ := Nat.card (𝓞 F ⧸ y.place.asIdeal)
  let i : Fin (n + 1) := ⟨d, Nat.lt_succ_of_le hd⟩
  set a : K := (-1) ^ (n - d) * (q : K) ^ (n - d).choose 2 with ha
  have ha_le : ‖a‖ ≤ 1 := by
    rw [ha, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K q)
  have hcoeff (t : Fin (n + 1) → A) :
      -((glnHeckePolynomial n (q : A) t).map j).coeff d = a * -j (t i.rev) := by
    rw [coeff_map, coeff_glnHeckePolynomial_val (i := i)]
    simp [ha, i]
  refine ⟨a • T i.rev, fun h C hC x ↦ ?_, ?_, fun s ↦ ?_⟩
  · rw [LinearMap.smul_apply, Pi.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha_le).trans (hT _ h C hC x)
  · rw [hPt, hcoeff, LinearMap.smul_apply, hTf, smul_smul]
  · obtain ⟨t', hQt, hTt⟩ := hTs s
    rw [hQt, hcoeff, LinearMap.smul_apply, hTt, smul_smul]

end TauCeti.ContinuousRep
