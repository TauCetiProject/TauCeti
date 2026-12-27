/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms

/-!
# Integral algebraic modular forms with given values at a free level

Let `E` be a CM field with a CM type `Φ`, and let `j : ℂ → F` be an embedding into an ultrametric
normed field over `ℚ_[p]`, with valuation ring `𝒪 = {z | ‖j z‖ ≤ 1}`. Consider the algebraic modular
forms of a weight `(μ, e)` and trivial character on the standard definite hermitian space of `E`, at
an open level with trivial class stabilizers. For every family of coordinate vectors over `𝒪`, one
for each class, there is exactly one form with these values at given representatives. It depends
`𝒪`-linearly on the family. If the level and the representatives are integral at the primes induced
by the embeddings `j ∘ conj ∘ Φ_τ`, the range of this linear map is the module of integral forms.

## Main definitions

* `TauCeti.CMType.formOfIntegralValues`: the form with given `𝒪`-valued coordinates at
  representatives of the classes.

## Main results

* `TauCeti.CMType.range_formOfIntegralValues`: these forms are exactly the integral forms.

## Provenance

This follows `New.Columns.sourceFormOfValues` and `New.Columns.range_sourceFormOfValues` of
`grh/src/New/UpperBound/Divisibility/HeckeEdges.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`, where they are stated for the weight and the
level of the source forms.
-/

public section

open NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] {F : Type*} [NormedField F] [IsUltrametricDist F]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
  {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e
local notation "𝒪" => RingHom.integralScalarSubring j
-- The primes of `E` induced by the embeddings `j ∘ conj ∘ Φ_τ`.
local notation "𝔓" => Set.range fun τ : InfinitePlace E ↦
  RingHom.padicPrime (RingHom.comp j (ComplexEmbedding.conjugate (Φ.embedding τ))) p
local notation "Classes" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X : Set (finiteAdelicUnitaryGroup E (Fin n))) K

variable (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n))))

/-- The form of an open level with trivial class stabilizers whose values at the representatives
`c q` of the classes have the given coordinates in `𝒪`, as an `𝒪`-linear map of these families. -/
noncomputable def formOfIntegralValues
    {c : Classes → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K (X).finiteRationalPoints = ⊥) :
    (Classes → (∀ τ, BoundedSSYT n (μ τ)) → 𝒪) →ₗ[𝒪] (X).algebraicModularFormsOfLevel ρ K 1 :=
  ((X).algebraicModularFormsOfLevelEvalEquiv ρ hK c hc hfree).symm.toLinearMap.restrictScalars 𝒪 ∘ₗ
    ((WeylCoord.toCoords (fun _ ↦ n) μ).symm.toLinearMap.restrictScalars 𝒪 ∘ₗ
      (Algebra.linearMap 𝒪 ℂ).compLeft _).compLeft _

/-- The form of a family of values has these coordinates at the representatives. -/
@[simp]
theorem coords_formOfIntegralValues_apply_rep
    {c : Classes → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K (X).finiteRationalPoints = ⊥)
    (f : Classes → (∀ τ, BoundedSSYT n (μ τ)) → 𝒪)
    (q : Classes) (A : ∀ τ, BoundedSSYT n (μ τ)) :
    ((Φ.formOfIntegralValues μ e j hK hc hfree f).val.val (c q)).coords A = f q A := by
  rw [formOfIntegralValues, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, (X).algebraicModularFormsOfLevelEvalEquiv_symm_apply_rep]
  -- What is left is the coordinates of the family pushed from `𝒪` to `ℂ`.
  simp [Algebra.algebraMap_ofSubsemiring_apply]

/-- The forms with prescribed values in `𝒪` are exactly the integral forms. At an open level with
trivial class stabilizers that is integral at the primes that the embeddings induce, the integral
forms are the range of `formOfIntegralValues` for representatives integral at these primes. -/
theorem range_formOfIntegralValues
    {c : Classes → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K (X).finiteRationalPoints = ⊥)
    (hKp : K ≤ integralOn E (Fin n) 𝔓)
    (hcp : ∀ q, c q ∈ integralOn E (Fin n) 𝔓) :
    (Φ.formOfIntegralValues μ e j hK hc hfree).range = Φ.integralFormsOfLevel μ e p j K 1 := by
  ext φ
  rw [LinearMap.mem_range, Φ.mem_integralFormsOfLevel_iff_forall_rep μ e p j hKp hc hcp]
  refine ⟨?_, fun h ↦ ⟨fun q A ↦ ⟨_, h q A⟩, ?_⟩⟩
  · rintro ⟨f, rfl⟩ q A
    rw [coords_formOfIntegralValues_apply_rep]
    exact (f q A).property
  · exact (X).algebraicModularFormsOfLevel_ext ρ c hc fun q ↦ WeylCoord.ext <| funext fun A ↦
      Φ.coords_formOfIntegralValues_apply_rep μ e j hK hc hfree _ q A

end TauCeti.CMType
