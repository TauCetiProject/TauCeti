/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual.Level
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Labelled
public import TauCeti.RingTheory.RamificationInertia.Inertia

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Representations of a descent-pair type

Let `E` be a CM number field with CM type `Φ` and normal algebraically closed extension `Ω`,
`ℓ` a prime, `ι : ℂ ≃+* ℚ_ℓᵃˡᵍ`, `c` an automorphism of `Gal(Ω/E)`, and `χ : Gal(Ω/E) →* ℚ_ℓᵃˡᵍ`
a character. Given a descent pair `O` of rank `r` with chosen places `O.chosen`, algebraically
closed extensions `F w` of the residue fields at `w ∈ O.chosen` (carrying the `𝓞 E`-algebra
structure induced by reduction at `w`), multiplicative characters `T w` of `F w`, and labels
`L w ∈ k_w[X]` at the chosen places:

* `TauCeti.ConjSelfDual.IsRepOfType`: a representation `R : Gal(Ω/E) →* M_m(ℚ_ℓᵃˡᵍ)` is a
  representation of type `(O, t, J, L, S)` if it is conjugate self-dual of level `S`
  (`TauCeti.ConjSelfDual.IsConjSelfDualOfLevel`), each `T w` (`w ∈ O.chosen`) is injective, and
  at every chosen place `w` and every `p`-adic embedding `e : Ω →+* ℚ_pᵃˡᵍ` over `w`, the label
  polynomial `L w` kills inertia at level `N(w) ^ (#r)! - 1` in the sense of
  `TauCeti.GaloisRep.IsLabelledAt` and `TauCeti.GaloisRep.PolyKillsAt` — meaning direct evaluation
  `P(R s) = 0` when `w ∤ ℓ`, and killing the linear Frobenius on `B_max`-periods when `w ∣ ℓ`.

Whenever each character `T w` (`w ∈ O.chosen`) is injective, the trivial rank-one representation
`1 : Gal(Ω/E) →* M_m(ℚ_ℓᵃˡᵍ)` (for any `[Unique m]`) is a representation of type
`(O, 1, {0}, X - 1, ∅)` (`TauCeti.ConjSelfDual.isRepOfType_one`). This supplies the seed
representation for constructing rank-one main summands of main pairs.

## Main definitions

* `TauCeti.ConjSelfDual.IsRepOfType`: representation of type `(O, t, J, L, S)`.

## Main results

* `TauCeti.ConjSelfDual.IsRepOfType.mono_level`: monotonicity in the level `S`.
* `TauCeti.ConjSelfDual.isRepOfType_one`: the trivial rank-one representation has type
  `(O, 1, {0}, X - 1, ∅)` whenever each `T w` is injective at the chosen places of `O`.

## Provenance

Adapted from `New.Selmer.IsRepOfType` in
`src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean` and `New.Selmer.isRepOfType_one`
in `src/New/Congruences/FitTwistsExist.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), stated here
with Tau Ceti's `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel`, `TauCeti.GaloisRep.IsLabelledAt`,
`TauCeti.GaloisRep.PolyKillsAt`, and `TauCeti.ThetaLift.DescentPair`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField PadicAlgCl Polynomial

namespace TauCeti.ConjSelfDual

variable {E : Type} {Ω : Type*} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω]
  [Normal E Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ}
  {m : Type*} [Fintype m] [DecidableEq m]

/-- A representation `R : Gal(Ω/E) →* M_m(ℚ_ℓᵃˡᵍ)` is a **representation of type `(O, t, J, L, S)`**
(with respect to algebraically closed extensions `F w` of the residue fields at `w ∈ O.chosen`
carrying the `𝓞 E`-algebra structure induced by reduction at `w`, and multiplicative characters
`T w` of `F w`) if it is conjugate self-dual of level `S` (with twist `t`, jumps `J`, and allowed
ramification set `M`), each `T w` is injective, and at every chosen place `w` of `O` and every
`p`-adic embedding `e : Ω →+* ℚ_pᵃˡᵍ` over `w`, the label `L w` kills inertia at level
`N(w) ^ (#r)! - 1` in the sense of `TauCeti.GaloisRep.IsLabelledAt` and
`TauCeti.GaloisRep.PolyKillsAt` (direct polynomial evaluation away from `ℓ`, and killing the
linear Frobenius on `B_max`-periods above `ℓ`). -/
structure IsRepOfType
    (c : (Ω ≃ₐ[E] Ω) ≃* (Ω ≃ₐ[E] Ω)) (χ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ)
    (ι : ℂ ≃+* PadicAlgCl ℓ) (M : Set (HeightOneSpectrum (𝓞 E)))
    (O : ThetaLift.DescentPair Φ r n)
    {F : O.chosen → Type*} [∀ w, Field (F w)] [∀ w, IsAlgClosed (F w)]
    [∀ w, Algebra (𝓞 E) (F w)]
    [∀ w, Algebra (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) (F w)]
    [∀ w, IsScalarTower (𝓞 E) (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) (F w)]
    (T : ∀ w, MulChar (F w) ℂ)
    (t : ℕ) (J : (E →+* ℂ) → Multiset ℤ)
    (L : ∀ w : O.chosen, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X])
    (S : Set (HeightOneSpectrum (𝓞 E)))
    (R : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)) : Prop
    extends IsConjSelfDualOfLevel c χ ι M t J S R where
  /-- At every chosen place `w` of `O`, the character `T w` is injective. -/
  injective_char : ∀ w : O.chosen, Function.Injective (T w)
  /-- At every chosen place `w` of `O` and every `p`-adic embedding `e` over `w`, the label
  polynomial `L w` kills inertia at level `N(w) ^ (#r)! - 1` in the sense of
  `TauCeti.GaloisRep.PolyKillsAt` (direct evaluation away from `ℓ`, and killing the linear
  Frobenius on `B_max`-periods above `ℓ`). -/
  isLabelledAt :
    ∀ (w : O.chosen) {p : ℕ} [Fact p.Prime] (e : Ω →+* PadicAlgCl p)
      (hw : (e.comp (algebraMap E Ω)).padicPrime p = w.val),
      GaloisRep.IsLabelledAt E e
        (@HeightOneSpectrum.coprime_absNorm_pow_sub_one (𝓞 E) _ _ _ _ w.val p
          (hw ▸ (e.comp (algebraMap E Ω)).liesOver_span_padicPrime (p := p))
          _ (Nat.factorial_ne_zero (Fintype.card r)))
        (T w) ι.toRingHom
        (GaloisRep.PolyKillsAt E (Representation.ofGL R.toHomUnits)
          ((integerValuationSubring p).comap e))
        (L w)

namespace IsRepOfType

variable {c : (Ω ≃ₐ[E] Ω) ≃* (Ω ≃ₐ[E] Ω)} {χ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ}
  {ι : ℂ ≃+* PadicAlgCl ℓ} {M : Set (HeightOneSpectrum (𝓞 E))}
  {O : ThetaLift.DescentPair Φ r n}
  {F : O.chosen → Type*} [∀ w, Field (F w)] [∀ w, IsAlgClosed (F w)]
  [∀ w, Algebra (𝓞 E) (F w)]
  [∀ w, Algebra (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) (F w)]
  [∀ w, IsScalarTower (𝓞 E) (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) (F w)]
  {T : ∀ w, MulChar (F w) ℂ}
  {t : ℕ} {J : (E →+* ℂ) → Multiset ℤ}
  {L : ∀ w : O.chosen, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X]}
  {S S' : Set (HeightOneSpectrum (𝓞 E))}
  {R : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)}

/-- Enlarging the level `S` preserves `IsRepOfType`. -/
theorem mono_level (h : IsRepOfType c χ ι M O T t J L S R) (hSS' : S ⊆ S') :
    IsRepOfType c χ ι M O T t J L S' R where
  toIsConjSelfDualOfLevel := h.toIsConjSelfDualOfLevel.mono_level hSS'
  injective_char := h.injective_char
  isLabelledAt := h.isLabelledAt

end IsRepOfType

/-- The trivial rank-one representation `1 : Gal(Ω/E) →* M_m(ℚ_ℓᵃˡᵍ)` (for any `[Unique m]`) is a
representation of type `(O, 1, {0}, X - 1, ∅)` for every descent pair `O`, whenever each `T w` is
injective at the chosen places of `O`. -/
theorem isRepOfType_one [Unique m]
    (c : (Ω ≃ₐ[E] Ω) ≃* (Ω ≃ₐ[E] Ω)) (χ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ)
    (ι : ℂ ≃+* PadicAlgCl ℓ) (M : Set (HeightOneSpectrum (𝓞 E)))
    (O : ThetaLift.DescentPair Φ r n)
    {F : O.chosen → Type*} [∀ w, Field (F w)] [∀ w, IsAlgClosed (F w)]
    [∀ w, Algebra (𝓞 E) (F w)]
    [∀ w, Algebra (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) (F w)]
    [∀ w, IsScalarTower (𝓞 E) (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) (F w)]
    (T : ∀ w, MulChar (F w) ℂ) (hT : ∀ w : O.chosen, Function.Injective (T w)) :
    IsRepOfType c χ ι M O T 1 (fun _ ↦ {0}) (fun _ ↦ X - 1) ∅
      (1 : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)) := by
  have htriv :
      Representation.ofGL (1 : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)).toHomUnits =
        Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[E] Ω) (m → PadicAlgCl ℓ) := by
    ext g v i
    simp [Representation.ofGL_apply]
  have hfinrank : Module.finrank (PadicAlgCl ℓ) (m → PadicAlgCl ℓ) = 1 := by
    rw [Module.finrank_pi, Fintype.card_unique]
  refine
    { continuous := continuous_const
      nondegenerate := by
        have hrange : Set.range (1 : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)) = {1} := by
          ext A; simp
        rw [hrange]
        have h1 : traceBilinForm (PadicAlgCl ℓ) m 1 1 ≠ 0 := by
          simp [traceBilinForm_apply]
        exact (traceBilinForm (PadicAlgCl ℓ) m).nondegenerate_restrict_of_disjoint_orthogonal
          (traceBilinForm_isSymm (PadicAlgCl ℓ) m).isRefl
          (LinearMap.BilinForm.isCompl_span_singleton_orthogonal h1).disjoint
      trace_conj := fun g ↦ by simp
      local_conditions := fun v _ A _ ↦ by
        rw [htriv]
        refine ⟨GaloisRep.isFiniteTypeAt_trivial, ?_, fun _ ↦ GaloisRep.isGoodAt_trivial⟩
        simpa [hfinrank] using
          GaloisRep.hasJumpsAt_trivial (K := E) (V := m → PadicAlgCl ℓ) (A := A) (ι := ι)
      injective_char := hT
      isLabelledAt := fun w p _ e hw ↦ by
        rw [htriv]
        exact GaloisRep.isLabelledAt_X_sub_one fun s _ ↦
          GaloisRep.polyKillsAt_trivial (K := E) (V := m → PadicAlgCl ℓ) (by simp) }

end TauCeti.ConjSelfDual
