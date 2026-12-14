/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Representation
public import TauCeti.NumberTheory.SecondMoment.GoodIdempotent

/-!
# Forms of principal level and good forms

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, let `e` be a
kernel on the archimedean group `G_∞(s)` and let `w` be a family of finite places of `E`. This
file defines the space `𝒜(V)` of forms of type `e` fixed by the principal residue level
`J = K(w, 1)` (`TauCeti.residueLevel E ι w ⊥`), the action on it of the product
`𝖦 = ∏ᵢ GL_n(k_{wᵢ})` of residue general linear groups by right translation by integral lifts,
and the *good forms* `e₀ · 𝒜(V)` cut out by the good idempotent
`TauCeti.SecondMoment.goodIdempotent`.

## Main definitions

* `TauCeti.FramedHermitianSpace.principalForms V μ e w`: the forms of type `e` fixed by
  `residueLevel E ι w ⊥`, as a submodule of the forms of type `e`;
  `TauCeti.FramedHermitianSpace.principalFormsEquiv` identifies it with the forms of type `e`
  and level `residueLevel E ι w ⊥`.
* `TauCeti.FramedHermitianSpace.principalRep V μ e hsurj`: the action of `𝖦` on these forms,
  through integral lifts, when the reduction at the places `w` is surjective.
* `TauCeti.FramedHermitianSpace.goodForms V μ e hsurj T π M`: the image `e₀ · 𝒜(V)` of the
  good idempotent.

## Main results

* `TauCeti.FramedHermitianSpace.mem_goodForms_iff`: when the good idempotent is idempotent, a form
  is good exactly when `e₀` fixes it.
* `TauCeti.FramedHermitianSpace.principalRep_apply_mem_goodForms`: the good forms are stable under
  `𝖦`, since `e₀` is central.

## References

* ShortGRH roadmap, ThetaLiftChainsAndTheSeesawIdentity §2.7 (forms of principal level, good
  forms and target forms), definitions only.

## Attribution

Adapted from `New.Data.principalForms`, `New.Data.principalRep` and `New.Data.goodForms` in
`src/New/UpperBound/Objects/Rows.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There `𝒜(V)` is built for the specific spaces of the
admissible data; here `V`, the kernel `e` and the places `w` are arbitrary, and the action is
`Representation.residueLevelRepresentation`. The target forms `New.Data.targetForms` and their
dimension `New.Data.targetDim` are the good forms of the specific space `Y_0`, not defined here.
-/

public section

noncomputable section

open IsDedekindDomain IsLocalRing Matrix MeasureTheory NumberField Representation
open TauCeti.integralAdelicUnitaryGroup
open scoped Polynomial

namespace TauCeti.FramedHermitianSpace

variable {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s) [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)

/-! ### Forms of principal level -/

/-- The space `𝒜(V)` of **forms of principal level**: the forms of type `e` fixed by right
translation by the principal residue level `residueLevel E ι w ⊥` at the places `w`, as a
submodule of the forms of type `e`. -/
def principalForms (w : σ → HeightOneSpectrum (𝓞 E)) :
    Submodule ℂ (V.formsOfType μ e).toSubmodule :=
  invariants (V := (V.formsOfType μ e).toSubmodule)
    ((V.formsOfType μ e).toRepresentation.comp (residueLevel E ι w ⊥).subtype)

variable {V μ e} {w : σ → HeightOneSpectrum (𝓞 E)}

/-- A form of type `e` has principal level exactly when it is a bounded automorphic function of
level `residueLevel E ι w ⊥`. -/
theorem mem_principalForms_iff (F : (V.formsOfType μ e).toSubmodule) :
    F ∈ V.principalForms μ e w ↔
      (F : V.BoundedAutomorphicFunction) ∈
        V.boundedAutomorphicFunctionsOfLevel (residueLevel E ι w ⊥) := by
  rw [mem_boundedAutomorphicFunctionsOfLevel_iff]
  simp only [principalForms, mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype,
    Subtype.forall, Subtype.ext_iff, Subrepresentation.coe_toRepresentation_apply,
    BoundedContinuousFunction.ext_iff, coe_boundedAutomorphicRepresentation_apply,
    BoundedContinuousFunction.rightRegular_apply]

variable (V μ e w)

/-- The forms of principal level are the forms of type `e` and level `residueLevel E ι w ⊥`. -/
theorem map_subtype_principalForms :
    (V.principalForms μ e w).map (V.formsOfType μ e).toSubmodule.subtype =
      V.formsOfTypeOfLevel μ e (residueLevel E ι w ⊥) := by
  ext F
  rw [Submodule.mem_map, mem_formsOfTypeOfLevel_iff, ← mem_boundedAutomorphicFunctionsOfLevel_iff]
  constructor
  · rintro ⟨F', hF', rfl⟩
    exact ⟨F'.property, (mem_principalForms_iff F').1 hF'⟩
  · rintro ⟨hF, hl⟩
    exact ⟨⟨F, hF⟩, (mem_principalForms_iff _).2 hl, rfl⟩

/-- The forms of principal level, identified with the forms of type `e` and level
`residueLevel E ι w ⊥`. -/
def principalFormsEquiv :
    V.principalForms μ e w ≃ₗ[ℂ] V.formsOfTypeOfLevel μ e (residueLevel E ι w ⊥) :=
  (Submodule.equivMapOfInjective _ Subtype.val_injective _).trans
    (LinearEquiv.ofEq _ _ (map_subtype_principalForms V μ e w))

variable {V μ e w}

/-- `principalFormsEquiv` does not change the underlying function. -/
@[simp]
theorem coe_principalFormsEquiv_apply (F : V.principalForms μ e w) :
    (principalFormsEquiv V μ e w F : V.BoundedAutomorphicFunction) = F :=
  (rfl)

/-! ### The action of the residue groups -/

variable (V μ e) in
/-- The action of `𝖦 = ∏ᵢ GL_n(k_{wᵢ})` on the forms of principal level, when the reduction at
the places `w` is surjective: an element acts by right translation by any of its integral
lifts. -/
def principalRep (hsurj : Function.Surjective (residuePi E ι w)) :
    Representation ℂ (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
      (V.principalForms μ e w) :=
  ((V.formsOfType μ e).toRepresentation.residueLevelRepresentation (R := ℂ)
    (V := (V.formsOfType μ e).toSubmodule) hsurj :)

variable (hsurj : Function.Surjective (residuePi E ι w))

/-- The reduction of an integral element `g` acts on forms of principal level as right
translation by `g`. -/
@[simp]
theorem coe_principalRep_apply_residuePi (g : integralAdelicUnitaryGroup E ι)
    (F : V.principalForms μ e w) :
    (principalRep V μ e hsurj (residuePi E ι w g) F : (V.formsOfType μ e).toSubmodule) =
      (V.formsOfType μ e).toRepresentation g F :=
  ((V.formsOfType μ e).toRepresentation.coe_residueLevelRepresentation_apply_residuePi
    (R := ℂ) (V := (V.formsOfType μ e).toSubmodule) hsurj g F :)

/-! ### Good forms -/

variable [Fintype σ] [∀ i, Finite (ResidueField ((w i).adicCompletionIntegers E))]
  {K : σ → Type*} [∀ i, Field (K i)]
  [∀ i, Algebra (ResidueField ((w i).adicCompletionIntegers E)) (K i)]
  {J : Type*}

variable (V μ e) in
/-- The **good forms** `e₀ · 𝒜(V)`: the image of the forms of principal level under the good
idempotent `e₀ = TauCeti.SecondMoment.goodIdempotent T ι π M` acting through `principalRep`. -/
def goodForms (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ) :
    Submodule ℂ (V.principalForms μ e w) :=
  LinearMap.range ((principalRep V μ e hsurj).asAlgebraHom (SecondMoment.goodIdempotent T ι π M))

/-- Unfolding lemma for `goodForms`. -/
theorem goodForms_def (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ) :
    V.goodForms μ e hsurj T π M = LinearMap.range
      ((principalRep V μ e hsurj).asAlgebraHom (SecondMoment.goodIdempotent T ι π M)) :=
  (rfl)

/-- When the good idempotent is idempotent
(`TauCeti.SecondMoment.isIdempotentElem_goodIdempotent`), a form of principal level is good
exactly when `e₀` fixes it. -/
theorem mem_goodForms_iff [∀ i, IsAlgClosed (K i)] {T : ∀ i, MulChar (K i) ℂ}
    (hT : ∀ i (P : (ResidueField ((w i).adicCompletionIntegers E))[X]), Irreducible P →
      P.natDegree ≤ Fintype.card ι →
      Set.InjOn (T i) {x | x ^ (Nat.card (ResidueField ((w i).adicCompletionIntegers E)) ^
        P.natDegree - 1) = 1})
    (π : σ → J) (M : ℕ) {F : V.principalForms μ e w} :
    F ∈ V.goodForms μ e hsurj T π M ↔
      (principalRep V μ e hsurj).asAlgebraHom (SecondMoment.goodIdempotent T ι π M) F = F :=
  LinearMap.IsIdempotentElem.mem_range_iff
    ((SecondMoment.isIdempotentElem_goodIdempotent T hT π M).map
      (principalRep V μ e hsurj).asAlgebraHom)

/-- The good forms are stable under `𝖦`, since the good idempotent is central. -/
theorem principalRep_apply_mem_goodForms (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ)
    (x : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) {F : V.principalForms μ e w}
    (hF : F ∈ V.goodForms μ e hsurj T π M) :
    principalRep V μ e hsurj x F ∈ V.goodForms μ e hsurj T π M := by
  obtain ⟨F', rfl⟩ := hF
  refine ⟨principalRep V μ e hsurj x F', ?_⟩
  have h := Subalgebra.mem_center_iff.mp (SecondMoment.goodIdempotent_mem_center T ι π M)
    (MonoidAlgebra.of ℂ _ x)
  rw [← asAlgebraHom_of, ← mul_apply_eq_comp, ← map_mul, ← h, map_mul, mul_apply_eq_comp]

end TauCeti.FramedHermitianSpace
