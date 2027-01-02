/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Hom.ZMod
public import TauCeti.RingTheory.Perfect.FinitePresentation

/-!
# Examples of perfectly finitely presented ring maps

Let `B` be a nonzero ring in which the prime `p` vanishes. The map from `B` to the perfection of the
polynomial ring `B[X_i : i ∈ σ]` is perfectly finitely presented exactly when `σ` is finite. In
particular `𝔽_p → 𝔽_p[t]^perf` is perfectly finitely presented with model `𝔽_p[t]`, while
`𝔽_p → 𝔽_p[t₁, t₂, …]^perf` is not. The identity of any ring is perfectly finitely presented.
-/

namespace TauCeti.Examples

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {B σ : Type*} [CommRing B]

/-- **Perfections of polynomial rings.** Over a nonzero ring `B` in which `p = 0`, the perfection of
the polynomial ring `B[X_i : i ∈ σ]` is perfectly finitely presented if and only if there are only
finitely many variables. -/
public theorem perfectlyFinitePresentation_colimitPerfection_mvPolynomial_iff [Nontrivial B]
    (h : (p : MvPolynomial σ B) = 0) :
    ((ColimitPerfection.of (MvPolynomial σ B) p h).comp C).PerfectlyFinitePresentation p ↔
      Finite σ := by
  classical
  refine ⟨fun hC ↦ ?_, fun _ ↦ .of_isPRadical
    (RingHom.finitePresentation_algebraMap.2 inferInstance) _⟩
  obtain ⟨A₀, _, g₀, φ, hg₀, _, hφ⟩ :=
    RingHom.perfectlyFinitePresentation_iff_exists_isPRadical.1 hC
  algebraize [g₀]
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.of_finitePresentation : Algebra.FiniteType B A₀).out
  -- The images of the generators of `A₀` involve only finitely many variables.
  choose n q hq using fun a ↦ ColimitPerfection.exists_eq_mk (φ a)
  let V : Finset σ := s.biUnion fun a ↦ (q a).vars
  by_contra hσ
  have : Infinite σ := not_finite_iff_infinite.1 hσ
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset V
  -- Setting all other variables to zero does not change the image of `A₀`.
  let τ : MvPolynomial σ B →ₐ[B] MvPolynomial σ B :=
    aeval fun i ↦ if i ∈ (V : Set σ) then X i else 0
  let T := ColimitPerfection.map h h (τ : MvPolynomial σ B →+* MvPolynomial σ B)
  have hT (a : A₀) : T (φ a) = φ a := by
    have ha : a ∈ Algebra.adjoin B (s : Set A₀) := hs ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rw [hq, ColimitPerfection.map_mk]
      exact congrArg _ (aeval_ite_mem_eq_self (q a) (Finset.coe_subset.2
        (Finset.subset_biUnion_of_mem (fun a ↦ (q a).vars) ha)))
    | algebraMap b =>
      have hb : φ (algebraMap B A₀ b) = ColimitPerfection.of _ p h (C b) := congr($hφ b)
      rw [hb, ColimitPerfection.map_of]
      exact congrArg _ (τ.commutes b)
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  -- But it kills the `p ^ m`-th power of `X k` that lies in this image.
  obtain ⟨m, a, ha⟩ := IsPRadical.pow_mem φ p (ColimitPerfection.of _ p h (X k))
  have h0 : ColimitPerfection.of (MvPolynomial σ B) p h (X k ^ p ^ m) = 0 := by
    rw [map_pow, ← ha, ← hT, ha, map_pow, ColimitPerfection.map_of]
    have hτ : (τ : MvPolynomial σ B →+* MvPolynomial σ B) (X k) = 0 := by simp [τ, hk]
    rw [hτ, map_zero, zero_pow (pow_ne_zero m hp.out.ne_zero)]
  obtain ⟨l, hl⟩ := ColimitPerfection.of_eq_zero_iff.1 h0
  rw [← pow_mul, X_pow_eq_monomial, monomial_eq_zero] at hl
  exact one_ne_zero hl

/-- The perfection of `𝔽_p[t]` is perfectly finitely presented over `𝔽_p`, with model `𝔽_p[t]`. -/
public theorem perfectlyFinitePresentation_colimitPerfection_polynomial_zmod (p : ℕ)
    [Fact p.Prime] :
    ((ColimitPerfection.of (Polynomial (ZMod p)) p (ZMod.natCast_eq_zero_of_algebra p _)).comp
      Polynomial.C).PerfectlyFinitePresentation p :=
  .of_isPRadical (RingHom.finitePresentation_algebraMap.2 inferInstance) _

/-- The perfection of the polynomial ring over `𝔽_p` in countably many variables is not perfectly
finitely presented over `𝔽_p`. -/
public theorem not_perfectlyFinitePresentation_colimitPerfection_mvPolynomial_nat (p : ℕ)
    [Fact p.Prime] :
    ¬ ((ColimitPerfection.of (MvPolynomial ℕ (ZMod p)) p (ZMod.natCast_eq_zero_of_algebra p _)).comp
      C).PerfectlyFinitePresentation p := by
  rw [perfectlyFinitePresentation_colimitPerfection_mvPolynomial_iff]
  exact not_finite_iff_infinite.2 inferInstance

/-- The identity of a ring is perfectly finitely presented. -/
example (B : Type*) [CommRing B] (p : ℕ) : (RingHom.id B).PerfectlyFinitePresentation p :=
  (RingHom.FinitePresentation.id B).perfectlyFinitePresentation

end TauCeti.Examples
