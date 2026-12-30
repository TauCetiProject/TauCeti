/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Exponent
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Inertia acting through the roots of a label

Let `K` be a number field, `Ω` a normal algebraically closed extension of `K`, `p` a prime, and
`e : Ω →+* ℚ_pᵃˡᵍ` an embedding inducing the place `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` of `Ω`. Let `T` be a
complex multiplicative character of a field `F` over `𝓞 K`, `m` a level coprime to `p`,
`ι : ℂ →+* ℚ_ℓᵃˡᵍ` a ring homomorphism, and `c ∈ R₀[X]` a polynomial over a ring `R₀` mapping to
`F` (typically the residue field of the place of `K` below `A`).

A relation `P : Gal(Ω/K) → ℚ_ℓᵃˡᵍ[X] → Prop` (typically `TauCeti.GaloisRep.PolyKillsAt`) is
*labelled by `c` at level `m`* (`TauCeti.GaloisRep.IsLabelledAt`) if, whenever `s ∈ Gal(Ω/K)` has
tame exponent `a` at level `m` (`TauCeti.PadicAlgCl.IsTameExponentAt`), `P` holds for `s` and the
polynomial `∏ x ∈ c.aroots F, (X - ι ((T ^ a) x))`.

## Main definitions

* `TauCeti.GaloisRep.IsLabelledAt`: `P` holds at every element with tame exponent `a` for the
  polynomial whose roots are `ι ((T ^ a) x)` as `x` runs over the roots of `c` in `F`.

## Main results

* `TauCeti.GaloisRep.isLabelledAt_iff`: unfolding lemma.
* `TauCeti.GaloisRep.IsLabelledAt.mono`: monotonicity in the predicate `P`.
* `TauCeti.GaloisRep.isLabelledAt_congr`: `IsLabelledAt` depends only on the place `A` induced by
  `e`, not on the choice of embedding `e`.
* `TauCeti.GaloisRep.isLabelledAt_X_sub_one`: if `P s (X - 1)` holds for every `s ∈ I_A`, then
  `P` is labelled by `X - 1`.

## Provenance

Adapted from `New.GaloisRep.IsLabelledAt` in
`src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), stated here
using Tau Ceti's `TauCeti.PadicAlgCl.IsTameExponentAt` and for an arbitrary coefficient ring `R₀`
over which `F` is an algebra.
-/

public section

noncomputable section

open NumberField PadicAlgCl Polynomial

namespace TauCeti.GaloisRep

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω]
  (e : Ω →+* PadicAlgCl p) {F : Type*} [Field F] [Algebra (𝓞 K) F]
  {R₀ : Type*} [CommRing R₀] [Algebra R₀ F]
  {m : ℕ} (hm : m.Coprime p) (T : MulChar F ℂ)
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ →+* PadicAlgCl ℓ)

/-- Inertia at the place induced by `e` acts through the roots of `c` at level `m`, in the sense
of the relation `P` between automorphisms and polynomials: whenever `s` has tame exponent `a` at
level `m` (`TauCeti.PadicAlgCl.IsTameExponentAt`), `P` holds for `s` and
`∏ x ∈ c.aroots F, (X - C (ι ((T ^ a) x)))`. -/
def IsLabelledAt (P : (Ω ≃ₐ[K] Ω) → (PadicAlgCl ℓ)[X] → Prop) (c : R₀[X]) : Prop :=
  ∀ ⦃s : Ω ≃ₐ[K] Ω⦄ ⦃a : ℕ⦄, PadicAlgCl.IsTameExponentAt K e hm T a s →
    P s ((c.aroots F).map fun x : F ↦ X - C (ι ((T ^ a) x))).prod

variable {K e hm T ι}

/-- Unfolding of `TauCeti.GaloisRep.IsLabelledAt`. -/
theorem isLabelledAt_iff {P : (Ω ≃ₐ[K] Ω) → (PadicAlgCl ℓ)[X] → Prop} {c : R₀[X]} :
    IsLabelledAt K e hm T ι P c ↔
      ∀ ⦃s : Ω ≃ₐ[K] Ω⦄ ⦃a : ℕ⦄, PadicAlgCl.IsTameExponentAt K e hm T a s →
        P s ((c.aroots F).map fun x : F ↦ X - C (ι ((T ^ a) x))).prod :=
  Iff.rfl

/-- `IsLabelledAt` is monotone in the predicate `P`. -/
theorem IsLabelledAt.mono {P P' : (Ω ≃ₐ[K] Ω) → (PadicAlgCl ℓ)[X] → Prop} {c : R₀[X]}
    (h : IsLabelledAt K e hm T ι P c) (hPP' : ∀ s Q, P s Q → P' s Q) :
    IsLabelledAt K e hm T ι P' c :=
  fun s _ hexp ↦ hPP' s _ (h hexp)

/-- `IsLabelledAt` depends only on the valuation subring induced by `e`, not on the choice of
embedding `e`. -/
theorem isLabelledAt_congr {e' : Ω →+* PadicAlgCl p}
    (h : (integerValuationSubring p).comap e = (integerValuationSubring p).comap e')
    {P : (Ω ≃ₐ[K] Ω) → (PadicAlgCl ℓ)[X] → Prop} {c : R₀[X]} :
    IsLabelledAt K e hm T ι P c ↔ IsLabelledAt K e' hm T ι P c := by
  simp only [IsLabelledAt, PadicAlgCl.isTameExponentAt_congr h]

/-- If `P s (X - 1)` holds for every element `s` of the inertia group at the place induced by `e`,
then `P` is labelled by `X - 1`. -/
theorem isLabelledAt_X_sub_one {P : (Ω ≃ₐ[K] Ω) → (PadicAlgCl ℓ)[X] → Prop}
    (hP : ∀ s ∈ (((integerValuationSubring p).comap e).inertiaSubgroup K).map (Subgroup.subtype _),
      P s (X - 1)) :
    IsLabelledAt K e hm T ι P (X - 1 : R₀[X]) := by
  intro s _ hexp
  have hroots : ((X - 1 : R₀[X]).aroots F) = {1} := by
    rw [← C_1, aroots_X_sub_C, map_one]
  rw [hroots, Multiset.map_singleton, Multiset.prod_singleton, map_one, map_one, C_1]
  exact hP s hexp.mem_inertiaSubgroup

end TauCeti.GaloisRep
