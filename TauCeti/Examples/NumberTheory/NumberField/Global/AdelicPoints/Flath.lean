/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Flath
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Examples for Flath's theorem over the finite adeles of a number field

For a number field `K` and `R = 𝓞 K` the completed local rings `𝒪_v` are compact, because the
residue fields are finite. So Flath's theorem applies to complex representations of
`GL_n(𝔸_{K,f})`: every irreducible admissible one is the restricted tensor product of its local
factors, which are irreducible, and almost all of which have a line of vectors fixed by
`GL_n(𝒪_v)`.
-/

public section

open Filter IsDedekindDomain NumberField Representation TauCeti TauCeti.AdelicPoints
open TauCeti.IntegralModel.SIntegerModel

-- With finite residue fields, the instance for the compactness of `𝒪_v` applies.
local instance {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Finite (𝓞 K ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

variable {K : Type*} [Field K] [NumberField K] [DecidableEq (HeightOneSpectrum (𝓞 K))] {n : ℕ}
  {U : Type*} [AddCommGroup U] [Module ℂ U]
  (τ : Representation ℂ
    (FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)) U)
  [IsAdmissible τ] [τ.IsIrreducible]

-- An irreducible admissible representation is the restricted tensor product of its local factors.
example : Nonempty (((generalLinear K n ∅).restrictedTensor Set.finite_empty
    (AdelicPoints.localFactor τ) (AdelicPoints.localFactorRef τ)
    (eventually_forall_mem_level_localFactor_apply_ref_eq_self τ _ Set.finite_empty)).Equiv τ) :=
  ⟨tensorEquiv τ _ Set.finite_empty⟩

-- The local factors are irreducible.
example (v : HeightOneSpectrum (𝓞 K)) : (AdelicPoints.localFactor τ v).IsIrreducible :=
  inferInstance

-- Almost all local factors are unramified.
example : ∀ᶠ v in cofinite, Module.finrank ℂ (invariants
    ((AdelicPoints.localFactor τ v).comp ((generalLinear K n ∅).level v).subtype)) = 1 :=
  AdelicPoints.eventually_finrank_invariants_localFactor_eq_one τ _ Set.finite_empty
