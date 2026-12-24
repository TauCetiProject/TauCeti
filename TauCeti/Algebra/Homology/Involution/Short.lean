/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.DualComplex

/-!
# Bounded projective models for short symmetric complexes

Ranicki's short groups use a strict projective model in degrees `0` through `n`, while the
symmetric structure itself is a homotopy-fixed-point class. This file supplies the model carrier
that precedes that class. It deliberately keeps the model data separate from a symmetric
structure, since a chain-homotopy equivalent complex can have a different strict support.

The duality in `TauCeti.ModuleWithInvolution.formDualComplex` reverses the support interval. Thus
a model in `[0,n]` has a coefficient dual model in `[-n,0]`, with no commutativity assumption on
the ring.

## Main definitions

* `ChainComplex.IsFiniteProjectiveTerms`: every term is finite projective.
* `ChainComplex.IsSupported`: all terms outside an interval are zero.
* `ChainComplex.ShortProjectiveModel`: a finite projective model supported in `[0,n]`.
* `ChainComplex.ShortProjectiveModel.realizes`: a model represents a chain complex up to homotopy.
* `ChainComplex.ShortProjectiveModel.dual`: the reversed model for an invertible coefficient.

The homotopy-fixed-point class, Poincaré condition, pairs, and cobordism quotient remain the next
step of §4.7. In particular, this carrier does not identify a strict pairing with a coherent
symmetric structure.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open TauCeti

universe u v

namespace ChainComplex

variable {R : Type u} [Ring R]

/-- Every term of `K` is a finitely generated projective left `R`-module. -/
def IsFiniteProjectiveTerms (K : ChainComplex (ModuleCat.{v} R) ℤ) : Prop :=
  ∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i)

/-- `K` is supported in the interval `[a,b]`. The endpoints need not be ordered. -/
def IsSupported (K : ChainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ) : Prop :=
  ∀ i, i < a ∨ b < i → IsZero (K.X i)

lemma IsSupported.isZero_of_lt (K : ChainComplex (ModuleCat.{v} R) ℤ)
    {a b i : ℤ} (hK : K.IsSupported a b) (hi : i < a) : IsZero (K.X i) :=
  hK i (Or.inl hi)

lemma IsSupported.isZero_of_gt (K : ChainComplex (ModuleCat.{v} R) ℤ)
    {a b i : ℤ} (hK : K.IsSupported a b) (hi : b < i) : IsZero (K.X i) :=
  hK i (Or.inr hi)

lemma IsSupported.mono (K : ChainComplex (ModuleCat.{v} R) ℤ) {a a' b b' : ℤ}
    (hK : K.IsSupported a b) (haa : a' ≤ a) (hbb : b ≤ b') : K.IsSupported a' b' := by
  intro i hi
  rcases hi with hi | hi
  · exact IsSupported.isZero_of_lt K hK (by omega)
  · exact IsSupported.isZero_of_gt K hK (by omega)

/-- A strict finite projective model for an `n`-dimensional short complex. -/
structure ProjectiveModel (a b : ℤ) where
  /-- The chosen strict chain-complex representative. -/
  carrier : ChainComplex (ModuleCat.{v} R) ℤ
  /-- All terms of the representative are finite projective. -/
  finite_projective : carrier.IsFiniteProjectiveTerms
  /-- The representative is supported in degrees `a` through `b`. -/
  supported : carrier.IsSupported a b

/-- A strict finite projective model supported in degrees `0` through `n`. -/
abbrev ShortProjectiveModel (n : ℤ) := ProjectiveModel (R := R) 0 n

namespace ProjectiveModel

variable {a b : ℤ} (P : ProjectiveModel (R := R) a b)

@[simp] lemma carrier_finite_projective : P.carrier.IsFiniteProjectiveTerms :=
  P.finite_projective

@[simp] lemma carrier_supported : P.carrier.IsSupported a b :=
  P.supported

/-- A strict model represents `K` when its carrier is homotopy equivalent to `K`. -/
def realizes (K : ChainComplex (ModuleCat.{v} R) ℤ) : Prop :=
  Nonempty (HomotopyEquiv P.carrier K)

lemma realizes_refl : P.realizes P.carrier :=
  ⟨HomotopyEquiv.refl _⟩

lemma realizes_trans {K L : ChainComplex (ModuleCat.{v} R) ℤ} (hK : P.realizes K)
    (e : HomotopyEquiv K L) : P.realizes L := by
  obtain ⟨eK⟩ := hK
  exact ⟨eK.trans e⟩

lemma realizes_of_iso {K : ChainComplex (ModuleCat.{v} R) ℤ} (e : P.carrier ≅ K) :
    P.realizes K :=
  ⟨HomotopyEquiv.ofIso e⟩

/-- The coefficient dual of a short model. Its carrier is supported in `[-n,0]`. -/
def dual {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] (J : TauCeti.ModuleWithInvolution R M) :
    ProjectiveModel (R := R) (-b) (-a) where
  carrier := J.formDualComplex P.carrier
  finite_projective := by
    intro i
    have hP := P.finite_projective (-i)
    let _ : Module.Finite R (P.carrier.X (-i)) := hP.1
    let _ : Module.Projective R (P.carrier.X (-i)) := hP.2
    change Module.Finite R (J.FormDual (P.carrier.X (-i))) ∧
      Module.Projective R (J.FormDual (P.carrier.X (-i)))
    exact ⟨inferInstance, inferInstance⟩
  supported := by
    intro i hi
    apply J.isZero_formDualComplex_X P.carrier
    rcases hi with hi | hi
    · exact IsSupported.isZero_of_gt P.carrier P.supported (by omega)
    · exact IsSupported.isZero_of_lt P.carrier P.supported (by omega)

@[simp] theorem dual_carrier {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (J : ModuleWithInvolution R M) :
    (P.dual J).carrier = J.formDualComplex P.carrier := by simp [dual]

@[simp] theorem dual_supported {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (J : ModuleWithInvolution R M) :
    (J.formDualComplex P.carrier).IsSupported (-b) (-a) := by
  simpa only [dual_carrier] using (P.dual J).supported

theorem realizes_dual {K : ChainComplex (ModuleCat.{v} R) ℤ}
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] (J : ModuleWithInvolution R M) (hP : P.realizes K) :
    (P.dual J).realizes (J.formDualComplex K) := by
  obtain ⟨e⟩ := hP
  exact ⟨(e.formDualComplex J).symm⟩

end ProjectiveModel

/-- Existence of a finite projective model for `K` supported in `[a,b]`. -/
def HasProjectiveModel (K : ChainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ) : Prop :=
  ∃ P : ProjectiveModel (R := R) a b, P.realizes K

/-- Existence of a short finite projective model for `K`. -/
abbrev HasShortProjectiveModel (K : ChainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) : Prop :=
  K.HasProjectiveModel 0 n

lemma HasProjectiveModel.of_homotopyEquiv {K L : ChainComplex (ModuleCat.{v} R) ℤ}
    {a b : ℤ} (hK : K.HasProjectiveModel a b) (e : HomotopyEquiv K L) :
    L.HasProjectiveModel a b := by
  obtain ⟨P, hP⟩ := hK
  exact ⟨P, ProjectiveModel.realizes_trans P hP e⟩

lemma HasProjectiveModel.dual {K : ChainComplex (ModuleCat.{v} R) ℤ} {a b : ℤ}
    (hK : K.HasProjectiveModel a b) {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (J : ModuleWithInvolution R M) :
    (J.formDualComplex K).HasProjectiveModel (-b) (-a) := by
  obtain ⟨P, hP⟩ := hK
  exact ⟨P.dual J, P.realizes_dual J hP⟩

lemma HasShortProjectiveModel.of_homotopyEquiv {K L : ChainComplex (ModuleCat.{v} R) ℤ} {n : ℤ}
    (hK : K.HasShortProjectiveModel n) (e : HomotopyEquiv K L) : L.HasShortProjectiveModel n :=
  HasProjectiveModel.of_homotopyEquiv hK e

end ChainComplex
