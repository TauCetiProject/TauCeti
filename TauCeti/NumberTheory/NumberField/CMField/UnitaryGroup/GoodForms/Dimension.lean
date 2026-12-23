/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GoodForms.Basic

/-!
# The dimension of the forms of principal level at a free level

Suppose the forms of type `e` and principal level `residueLevel E ι w ⊥` on `V` are identified,
as a complex vector space, with the algebraic modular forms of weight `ρ`, trivial character and an
open level `K` (`hequiv`; on a definite space this is the passage from automorphic to algebraic
forms). If `K` is free, that is the rational stabilizers `mackeySubgroup g K Γ` are trivial
(`hfree`), and `K` lies in a level `J` of finite relative index, then the forms of principal level
have dimension `[J : K] · m(J) · dim ρ` (`finrank_principalForms_eq_relIndex_mul_orbitMass_mul`),
where `m(J)` is the mass of `J` (`orbitMass`). This is main's count
`finrank_algebraicModularFormsOfLevel_eq_relIndex_mul_orbitMass_mul` carried across `hequiv`. The
good forms `e₀ · 𝒜(V)` form a subspace, so their dimension is at most this number
(`finrank_goodForms_le_relIndex_mul_orbitMass_mul`).

In the second-moment method `[J : K] = #G` for the residue group `G` at the auxiliary places, `m(J)`
is the mass of the standard genus and `dim ρ` the Bessel degree, which bounds the dimension of the
target forms.

## Main results

* `TauCeti.FramedHermitianSpace.finrank_principalForms_eq_relIndex_mul_orbitMass_mul`: the
  dimension of the forms of principal level at a free level.
* `TauCeti.FramedHermitianSpace.finrank_goodForms_le_relIndex_mul_orbitMass_mul`: the bound for the
  good forms.

## Attribution

Adapted from `New.Data.finrank_principalForms_spaceW` and
`New.Data.targetDim_le_card_mul_besselDegree_mul_mass` in
`src/New/Spanning/SecondMoment/SpanningTheorem.lean` of leanprover-community/riemann-hypothesis at
commit `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from
https://github.com/lsernau/grh-lean. There the space is the definite space of the data object, the
identification is `Space.algFormEquiv` and the index, mass and degree are computed; here they are
hypotheses or left as they are.
-/

public section

open IsDedekindDomain IsLocalRing MeasureTheory NumberField Representation Module
open TauCeti.integralAdelicUnitaryGroup

namespace TauCeti.FramedHermitianSpace

variable {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s) [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
  (w : σ → HeightOneSpectrum (𝓞 E))
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  {K J : Subgroup (finiteAdelicUnitaryGroup E ι)}

/-- **Forms of principal level at a free level.** If the forms of type `e` and principal level are
the algebraic modular forms of weight `ρ` and an open level `K` with trivial rational stabilizers
(`hequiv`, `hfree`), and `K ≤ J` has finite relative index, then the forms of principal level have
dimension `[J : K] · m(J) · dim ρ`, with `m(J)` the mass of `J`. -/
theorem finrank_principalForms_eq_relIndex_mul_orbitMass_mul (hKJ : K ≤ J)
    [K.IsFiniteRelIndex J] (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hfree : ∀ g, mackeySubgroup g K V.finiteRationalPoints = ⊥)
    (hequiv : V.formsOfTypeOfLevel μ e (residueLevel E ι w ⊥) ≃ₗ[ℂ]
      V.algebraicModularFormsOfLevel ρ K 1) :
    (finrank ℂ (V.principalForms μ e w) : ℚ) =
      K.relIndex J * orbitMass J (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) *
        finrank ℂ W := by
  rw [((principalFormsEquiv V μ e w).trans hequiv).finrank_eq,
    V.finrank_algebraicModularFormsOfLevel_eq_relIndex_mul_orbitMass_mul ρ hKJ hK hfree]

variable {μ e w} [Fintype σ] {k : σ → Type*} [∀ i, Field (k i)]
  [∀ i, Algebra (ResidueField ((w i).adicCompletionIntegers E)) (k i)] {L : Type*}

/-- **The dimension of the good forms.** Under the hypotheses of
`finrank_principalForms_eq_relIndex_mul_orbitMass_mul`, and when the forms of principal level are
finite-dimensional, the good forms `e₀ · 𝒜(V)` have dimension at most `[J : K] · m(J) · dim ρ`. -/
theorem finrank_goodForms_le_relIndex_mul_orbitMass_mul
    (hsurj : Function.Surjective (residuePi E ι w)) (T : ∀ i, MulChar (k i) ℂ) (π : σ → L)
    (M : ℕ) (hKJ : K ≤ J) [K.IsFiniteRelIndex J]
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hfree : ∀ g, mackeySubgroup g K V.finiteRationalPoints = ⊥)
    (hequiv : V.formsOfTypeOfLevel μ e (residueLevel E ι w ⊥) ≃ₗ[ℂ]
      V.algebraicModularFormsOfLevel ρ K 1)
    [Module.Finite ℂ (V.principalForms μ e w)] :
    (finrank ℂ (V.goodForms μ e hsurj T π M) : ℚ) ≤
      K.relIndex J * orbitMass J (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) *
        finrank ℂ W := by
  rw [← V.finrank_principalForms_eq_relIndex_mul_orbitMass_mul μ e w ρ hKJ hK hfree hequiv]
  -- The forms of principal level carry no `AddCommGroup` instance; use that of a `ℂ`-module.
  let := Module.addCommMonoidToAddCommGroup ℂ (M := V.principalForms μ e w)
  exact_mod_cast Submodule.finrank_le _

end TauCeti.FramedHermitianSpace
