/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual.Basic
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.LocalConditions
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Labelled
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RingTheory.RamificationInertia.Inertia

import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding

/-!
# Conjugate self-dual representations of a level and representations of a type

Let `E` be a number field with normal algebraically closed extension `Ω`, `ℓ` a prime,
`ι : ℂ ≃+* ℚ_ℓᵃˡᵍ`, `c` an automorphism of `Gal(Ω/E)` (such as conjugation by a lift of complex
conjugation), and `χ : Gal(Ω/E) →* ℚ_ℓᵃˡᵍ` a character (such as the inverse `ℓ`-adic cyclotomic
character). Given a set `M` of finite places of `E` (typically the places above the level primes
`p₀, p₁`), a level `S` (a set of finite places), a twist `t : ℕ`, and a family `J` of multisets of
Hodge–Tate jumps:

* `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel`: a representation `R : Gal(Ω/E) →* M_m(ℚ_ℓᵃˡᵍ)` is
  conjugate self-dual of level `S` if it is conjugate self-dual with twist `t`
  (`TauCeti.ConjSelfDual.IsConjSelfDual`) and, at every finite place `v` outside `S` or dividing
  `ℓ` or in `M`, and every place `A` of `Ω` lying over `v`, `R` is of finite type at `A`, has
  jumps `J` at `A`, and is good at `A` whenever `v ∉ M`.
* `TauCeti.ConjSelfDual.IsRepOfType`: for a CM field `E`, a descent pair `O` of rank `r` with
  chosen places `O.chosen`, algebraically closed extensions `F_w` of the residue fields at `w`
  (with the `𝓞 E`-algebra structure induced by reduction at `w`), multiplicative characters `T_w`
  of `F_w`, and labels `L_w ∈ k_w[X]` at the chosen places, `R` is a representation of type
  `(O, t, J, L, S)` if it is conjugate self-dual of level `S`, each `T_w` at a chosen place is
  injective, and at every chosen place `w` and every `p`-adic embedding `e : Ω →+* ℚ_pᵃˡᵍ` over
  `w`, inertia acts on `R` through the roots of `L_w` at level `N(w) ^ (#r)! - 1`
  (`TauCeti.GaloisRep.IsLabelledAt`).

The trivial rank-one representation `1 : Gal(Ω/E) →* M_m(ℚ_ℓᵃˡᵍ)` (for any `[Unique m]`) is a
representation of type `(O, 1, {0}, X - 1, ∅)` for every descent pair `O`
(`TauCeti.ConjSelfDual.isRepOfType_one`). This supplies the seed representation for constructing
rank-one main summands of main pairs.

## Main definitions

* `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel`: conjugate self-dual representation of level `S`.
* `TauCeti.ConjSelfDual.IsRepOfType`: representation of type `(O, t, J, L, S)`.

## Main results

* `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel.isFiniteTypeAt`,
  `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel.hasJumpsAt`,
  `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel.isGoodAt`,
  `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel.mono_level`: accessors and monotonicity in the level.
* `TauCeti.ConjSelfDual.IsRepOfType.isLabelledAt`,
  `TauCeti.ConjSelfDual.IsRepOfType.mono_level`: accessor and monotonicity in the level.
* `TauCeti.ConjSelfDual.isRepOfType_one`: the trivial rank-one representation has type
  `(O, 1, {0}, X - 1, ∅)`.

## Provenance

Adapted from `New.Selmer.IsConjSelfDualOfLevel` and `New.Selmer.IsRepOfType` in
`src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean` and `New.Selmer.isRepOfType_one`
in `src/New/Congruences/FitTwistsExist.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), stated here
with Tau Ceti's `TauCeti.ConjSelfDual.IsConjSelfDual`, `TauCeti.GaloisRep.IsFiniteTypeAt`,
`TauCeti.GaloisRep.IsGoodAt`, `TauCeti.GaloisRep.HasJumpsAt`, `TauCeti.GaloisRep.IsLabelledAt`,
and `TauCeti.ThetaLift.DescentPair`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField PadicAlgCl Polynomial

namespace TauCeti.ConjSelfDual

section Level

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]
  [Normal E Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {m : Type*} [Fintype m] [DecidableEq m]

/-- A representation `R : Gal(Ω/E) →* M_m(ℚ_ℓᵃˡᵍ)` is **conjugate self-dual of level `S`** (with
twist `t`, jumps `J`, and allowed ramification set `M`) if it satisfies `IsConjSelfDual c χ t R`
and, at every finite place `v` outside `S` or dividing `ℓ` or in `M`, and every place `A` of `Ω`
over `v`, `R` is of finite type at `A`, has jumps `J` at `A`, and is good at `A` when `v ∉ M`. -/
structure IsConjSelfDualOfLevel
    (c : (Ω ≃ₐ[E] Ω) ≃* (Ω ≃ₐ[E] Ω)) (χ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ)
    (ι : ℂ ≃+* PadicAlgCl ℓ) (M : Set (HeightOneSpectrum (𝓞 E)))
    (t : ℕ) (J : (E →+* ℂ) → Multiset ℤ) (S : Set (HeightOneSpectrum (𝓞 E)))
    (R : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)) : Prop extends IsConjSelfDual c χ t R where
  /-- Local conditions at every finite place outside `S` or dividing `ℓ` or in `M`. -/
  local_conditions :
    ∀ v ∉ S \ ({v : HeightOneSpectrum (𝓞 E) | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ M),
      ∀ ⦃A : ValuationSubring Ω⦄, A.LiesOver v →
        GaloisRep.IsFiniteTypeAt E (Representation.ofGL R.toHomUnits) A ∧
        GaloisRep.HasJumpsAt E (Representation.ofGL R.toHomUnits) A ι J ∧
        (v ∉ M → GaloisRep.IsGoodAt E (Representation.ofGL R.toHomUnits) A)

namespace IsConjSelfDualOfLevel

variable {c : (Ω ≃ₐ[E] Ω) ≃* (Ω ≃ₐ[E] Ω)} {χ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ}
  {ι : ℂ ≃+* PadicAlgCl ℓ} {M : Set (HeightOneSpectrum (𝓞 E))}
  {t : ℕ} {J : (E →+* ℂ) → Multiset ℤ} {S S' : Set (HeightOneSpectrum (𝓞 E))}
  {R : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)}

/-- `R` is of finite type at every place `A` over `v ∉ S \ ({v ∣ ℓ} ∪ M)`. -/
theorem isFiniteTypeAt (h : IsConjSelfDualOfLevel c χ ι M t J S R)
    {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ S \ ({v : HeightOneSpectrum (𝓞 E) | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ M))
    {A : ValuationSubring Ω} (hA : A.LiesOver v) :
    GaloisRep.IsFiniteTypeAt E (Representation.ofGL R.toHomUnits) A :=
  (h.local_conditions v hv hA).1

/-- `R` has jumps `J` at every place `A` over `v ∉ S \ ({v ∣ ℓ} ∪ M)`. -/
theorem hasJumpsAt (h : IsConjSelfDualOfLevel c χ ι M t J S R)
    {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ S \ ({v : HeightOneSpectrum (𝓞 E) | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ M))
    {A : ValuationSubring Ω} (hA : A.LiesOver v) :
    GaloisRep.HasJumpsAt E (Representation.ofGL R.toHomUnits) A ι J :=
  (h.local_conditions v hv hA).2.1

/-- `R` is good at every place `A` over `v ∉ S \ ({v ∣ ℓ} ∪ M)` with `v ∉ M`. -/
theorem isGoodAt (h : IsConjSelfDualOfLevel c χ ι M t J S R)
    {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ S \ ({v : HeightOneSpectrum (𝓞 E) | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ M))
    (hvM : v ∉ M) {A : ValuationSubring Ω} (hA : A.LiesOver v) :
    GaloisRep.IsGoodAt E (Representation.ofGL R.toHomUnits) A :=
  (h.local_conditions v hv hA).2.2 hvM

/-- Enlarging the level `S` preserves `IsConjSelfDualOfLevel`. -/
theorem mono_level (h : IsConjSelfDualOfLevel c χ ι M t J S R) (hSS' : S ⊆ S') :
    IsConjSelfDualOfLevel c χ ι M t J S' R where
  toIsConjSelfDual := h.toIsConjSelfDual
  local_conditions v hv _ hA :=
    h.local_conditions v (fun hmem ↦ hv ⟨hSS' hmem.1, hmem.2⟩) hA

end IsConjSelfDualOfLevel

end Level

section RepOfType

variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω]
  [Normal E Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ}
  {m : Type*} [Fintype m] [DecidableEq m]

/-- A representation `R : Gal(Ω/E) →* M_m(ℚ_ℓᵃˡᵍ)` is a **representation of type `(O, t, J, L, S)`**
(with respect to algebraically closed extensions `F w` of the residue fields at `w` carrying the
`𝓞 E`-algebra structure induced by reduction at `w`, and multiplicative characters `T w` of `F w`)
if it is conjugate self-dual of level `S` (with twist `t`, jumps `J`, and allowed ramification set
`M`), `T w` is injective at every chosen place `w` of `O`, and at every chosen place `w` of `O`
and every `p`-adic embedding `e : Ω →+* ℚ_pᵃˡᵍ` over `w`, inertia acts on `R` through the roots
of the label `L w` at level `N(w) ^ (#r)! - 1` (`TauCeti.GaloisRep.IsLabelledAt`). -/
structure IsRepOfType
    (c : (Ω ≃ₐ[E] Ω) ≃* (Ω ≃ₐ[E] Ω)) (χ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ)
    (ι : ℂ ≃+* PadicAlgCl ℓ) (M : Set (HeightOneSpectrum (𝓞 E)))
    (O : ThetaLift.DescentPair Φ r n)
    {F : HeightOneSpectrum (𝓞 E) → Type*} [∀ w, Field (F w)] [∀ w, IsAlgClosed (F w)]
    [∀ w, Algebra (𝓞 E) (F w)]
    [∀ w, Algebra (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) (F w)]
    [∀ w, IsScalarTower (𝓞 E) (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) (F w)]
    (T : ∀ w, MulChar (F w) ℂ)
    (t : ℕ) (J : (E →+* ℂ) → Multiset ℤ)
    (L : ∀ w : O.chosen, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X])
    (S : Set (HeightOneSpectrum (𝓞 E)))
    (R : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)) : Prop
    extends IsConjSelfDualOfLevel c χ ι M t J S R where
  /-- At every chosen place `w` of `O`, the character `T w` is injective. -/
  injective_char : ∀ w : O.chosen, Function.Injective (T w.val)
  /-- At every chosen place `w` of `O` and every `p`-adic embedding `e` over `w`, inertia acts on
  `R` through the roots of `L w` at level `N(w) ^ (#r)! - 1`. -/
  labelled :
    ∀ (w : O.chosen) {p : ℕ} [Fact p.Prime] (e : Ω →+* PadicAlgCl p)
      (hw : (e.comp (algebraMap E Ω)).padicPrime p = w.val),
      GaloisRep.IsLabelledAt E e
        (@HeightOneSpectrum.coprime_absNorm_pow_sub_one (𝓞 E) _ _ _ _ w.val p
          (hw ▸ (e.comp (algebraMap E Ω)).liesOver_span_padicPrime (p := p))
          _ (Nat.factorial_ne_zero (Fintype.card r)))
        (T w.val) ι.toRingHom
        (GaloisRep.PolyKillsAt E (Representation.ofGL R.toHomUnits)
          ((integerValuationSubring p).comap e))
        (L w)

namespace IsRepOfType

variable {c : (Ω ≃ₐ[E] Ω) ≃* (Ω ≃ₐ[E] Ω)} {χ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ}
  {ι : ℂ ≃+* PadicAlgCl ℓ} {M : Set (HeightOneSpectrum (𝓞 E))}
  {O : ThetaLift.DescentPair Φ r n}
  {F : HeightOneSpectrum (𝓞 E) → Type*} [∀ w, Field (F w)] [∀ w, IsAlgClosed (F w)]
  [∀ w, Algebra (𝓞 E) (F w)]
  [∀ w, Algebra (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) (F w)]
  [∀ w, IsScalarTower (𝓞 E) (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) (F w)]
  {T : ∀ w, MulChar (F w) ℂ}
  {t : ℕ} {J : (E →+* ℂ) → Multiset ℤ}
  {L : ∀ w : O.chosen, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X]}
  {S S' : Set (HeightOneSpectrum (𝓞 E))}
  {R : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)}

/-- At every chosen place `w` of `O` and every `p`-adic embedding `e` over `w`, inertia acts on
`R` through the roots of `L w` at level `N(w) ^ (#r)! - 1`. -/
theorem isLabelledAt (h : IsRepOfType c χ ι M O T t J L S R) (w : O.chosen)
    {p : ℕ} [Fact p.Prime] (e : Ω →+* PadicAlgCl p)
    (hw : (e.comp (algebraMap E Ω)).padicPrime p = w.val) :
    GaloisRep.IsLabelledAt E e
      (@HeightOneSpectrum.coprime_absNorm_pow_sub_one (𝓞 E) _ _ _ _ w.val p
        (hw ▸ (e.comp (algebraMap E Ω)).liesOver_span_padicPrime (p := p))
        _ (Nat.factorial_ne_zero (Fintype.card r)))
      (T w.val) ι.toRingHom
      (GaloisRep.PolyKillsAt E (Representation.ofGL R.toHomUnits)
        ((integerValuationSubring p).comap e))
      (L w) :=
  h.labelled w e hw

/-- Enlarging the level `S` preserves `IsRepOfType`. -/
theorem mono_level (h : IsRepOfType c χ ι M O T t J L S R) (hSS' : S ⊆ S') :
    IsRepOfType c χ ι M O T t J L S' R where
  toIsConjSelfDualOfLevel := h.toIsConjSelfDualOfLevel.mono_level hSS'
  injective_char := h.injective_char
  labelled := h.labelled

end IsRepOfType

/-- The trivial rank-one representation `1 : Gal(Ω/E) →* M_m(ℚ_ℓᵃˡᵍ)` (for any `[Unique m]`) is a
representation of type `(O, 1, {0}, X - 1, ∅)` for every descent pair `O`, whenever each `T w` is
injective at the chosen places of `O`. -/
theorem isRepOfType_one [Unique m]
    (c : (Ω ≃ₐ[E] Ω) ≃* (Ω ≃ₐ[E] Ω)) (χ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ)
    (ι : ℂ ≃+* PadicAlgCl ℓ) (M : Set (HeightOneSpectrum (𝓞 E)))
    (O : ThetaLift.DescentPair Φ r n)
    {F : HeightOneSpectrum (𝓞 E) → Type*} [∀ w, Field (F w)] [∀ w, IsAlgClosed (F w)]
    [∀ w, Algebra (𝓞 E) (F w)]
    [∀ w, Algebra (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) (F w)]
    [∀ w, IsScalarTower (𝓞 E) (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) (F w)]
    (T : ∀ w, MulChar (F w) ℂ) (hT : ∀ w : O.chosen, Function.Injective (T w.val)) :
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
        let W := Submodule.span (PadicAlgCl ℓ)
          (Set.range (1 : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)))
        have hleft : ((traceBilinForm (PadicAlgCl ℓ) m).restrict W).SeparatingLeft := by
          intro x hx
          ext
          have hrange : Set.range (1 : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)) = {1} := by
            ext A
            simp
          have hx1 : (x : Matrix m m (PadicAlgCl ℓ)) ∈
              Submodule.span (PadicAlgCl ℓ) {(1 : Matrix m m (PadicAlgCl ℓ))} := by
            simpa only [W, hrange] using x.property
          rw [Submodule.mem_span_singleton] at hx1
          obtain ⟨a, ha⟩ := hx1
          have h1mem : (1 : Matrix m m (PadicAlgCl ℓ)) ∈ W := Submodule.subset_span ⟨1, rfl⟩
          have h0 : a = 0 := by
            simpa [traceBilinForm_apply, ← ha] using hx ⟨1, h1mem⟩
          simp [← ha, h0]
        have hsymm := (traceBilinForm_isSymm (PadicAlgCl ℓ) m).restrict W
        exact ⟨hleft, fun x hx ↦ hleft x fun y ↦ (hsymm.eq x y).trans (hx y)⟩
      trace_conj := fun g ↦ by simp
      local_conditions := fun v _ A _ ↦ by
        rw [htriv]
        refine ⟨GaloisRep.isFiniteTypeAt_trivial, ?_, fun _ ↦ GaloisRep.isGoodAt_trivial⟩
        simpa [hfinrank] using
          GaloisRep.hasJumpsAt_trivial (K := E) (V := m → PadicAlgCl ℓ) (A := A) (ι := ι)
      injective_char := hT
      labelled := fun w p _ e hw ↦ by
        rw [htriv]
        exact GaloisRep.isLabelledAt_X_sub_one fun s _ ↦
          GaloisRep.polyKillsAt_trivial (K := E) (V := m → PadicAlgCl ℓ) (by simp) }

end RepOfType

end TauCeti.ConjSelfDual
