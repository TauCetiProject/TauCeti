/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.PadicComponents

/-!
# The p-adic model of algebraic modular forms

Use p-adic matrix coefficients to read a form on a definite unitary group, split the weight
over a set of infinite places, and reconstruct a form from p-adic equivariance conditions.

Adapted from `src/Lib/GaloisRep/Main/SplitCase.lean` and the weight congruence modules of the
community Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis
at `bc0e48a9c6`, Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright 2026
Anthropic, PBC).
-/

public section

noncomputable section

section

open Matrix NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F) (P : InfinitePlace E → Prop) [DecidablePred P]

local notation "σ" => fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))

/-- The `p`-adic weight of the diagrams `ν` at the infinite places with `P`, with determinant
powers `e`. -/
def padicWeightRepOn (ν : {τ // P τ} → YoungDiagram) (e : {τ // P τ} → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (ν τ))] :
    finiteAdelicUnitaryGroup E (Fin n) →* GL (∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) F :=
  (prodSchurRep (R := F) (N := fun _ ↦ n) ν e).comp (padicComponents p fun τ : {τ // P τ} ↦ σ τ)

theorem padicWeightRepOn_apply (ν : {τ // P τ} → YoungDiagram) (e : {τ // P τ} → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (ν τ))] (g : finiteAdelicUnitaryGroup E (Fin n)) :
    Φ.padicWeightRepOn p j P ν e g = prodSchurRep (R := F) (N := fun _ ↦ n) ν e
      (padicComponents p (fun τ : {τ // P τ} ↦ σ τ) g) :=
  (rfl)

/-- The matrices of a `p`-adic weight depend continuously on the point. -/
theorem continuous_coe_padicWeightRepOn (ν : {τ // P τ} → YoungDiagram) (e : {τ // P τ} → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (ν τ))] :
    Continuous fun g : finiteAdelicUnitaryGroup E (Fin n) ↦
      (Φ.padicWeightRepOn p j P ν e g).val := by
  simp only [padicWeightRepOn_apply]
  exact (continuous_coe_prodSchurRep _ _).comp (continuous_padicComponents p _)

end TauCeti.CMType

end

section

open NumberField Representation TauCeti.DualWeylModule

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] {F : Type*} [CommRing F] (j : ℂ →+* F)
  (P : InfinitePlace E → Prop) [DecidablePred P]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e

/-- The coordinates of the values of a coinduced function, after `j`. -/
def padicValues (φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ))
    (g : finiteAdelicUnitaryGroup E (Fin n)) : (∀ τ, BoundedSSYT n (μ τ)) → F :=
  fun i ↦ j ((φ.val g).coords i)

@[simp]
theorem padicValues_apply (φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ))
    (g : finiteAdelicUnitaryGroup E (Fin n)) (i : ∀ τ, BoundedSSYT n (μ τ)) :
    Φ.padicValues μ e j φ g i = j ((φ.val g).coords i) :=
  (rfl)

/-- The `p`-adic values of a coinduced function, with the coordinates split into those at the
places with `P` and the others. -/
def splitValues (φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    (∀ τ : {τ // P τ}, BoundedSSYT n (μ τ)) × (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F :=
  fun i ↦ Φ.padicValues μ e j φ g ((Equiv.piEquivPiSubtypeProd P _).symm i)

@[simp]
theorem splitValues_apply (φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ))
    (g : finiteAdelicUnitaryGroup E (Fin n)) (i) :
    Φ.splitValues μ e j P φ g i = j ((φ.val g).coords ((Equiv.piEquivPiSubtypeProd P _).symm i)) :=
  Φ.padicValues_apply μ e j φ g _

/-- The split function is the p-adic value composed with the inverse coordinate split. -/
theorem splitValues_def (φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    Φ.splitValues μ e j P φ g = Φ.padicValues μ e j φ g ∘
      (Equiv.piEquivPiSubtypeProd P _).symm := by
  unfold splitValues
  rfl

end TauCeti.CMType

end

section

open Matrix NumberField Representation TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e
local notation "σ" => fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))

/-- The weight `(μ, e)` evaluated at the components of a finite adelic point read through the
embeddings `j ∘ conj ∘ Φ_τ`. -/
def padicWeightRep :
    finiteAdelicUnitaryGroup E (Fin n) →* GL (∀ τ, BoundedSSYT n (μ τ)) F :=
  (prodSchurRep (R := F) (N := fun _ ↦ n) μ e).comp (padicComponents p σ)

theorem padicWeightRep_apply (g : finiteAdelicUnitaryGroup E (Fin n)) :
    Φ.padicWeightRep μ e p j g = prodSchurRep (R := F) (N := fun _ ↦ n) μ e
      (padicComponents p σ g) :=
  (rfl)

/-- If `w` does not lie above `p`, the `p`-adic weight is trivial on `ι_w(GL_n(E_w))`. -/
@[simp]
theorem padicWeightRep_ofSplitPlace_of_notMem {w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) (hp : (p : 𝓞 E) ∉ w.asIdeal)
    (g : GL (Fin n) (w.adicCompletion E)) :
    Φ.padicWeightRep μ e p j (ofSplitPlace E (Fin n) w hw g) = 1 := by
  rw [padicWeightRep_apply, padicComponents_ofSplitPlace_of_notMem p _ hw hp, map_one]

/-- **Rational points act through the `p`-adic weight.** After `j`, a rational point `γ` acts on the
coordinates of the weight `(μ, e)` by the `p`-adic weight at `γ`. -/
theorem map_coords_coefficientRep (γ : unitaryGroupOf (X).gram)
    (ξ : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    (fun i ↦ j (((X).coefficientRep ρ γ ξ).coords i)) =
      (Φ.padicWeightRep μ e p j ((X).finiteRationalEmbedding γ)).val *ᵥ fun i ↦ j (ξ.coords i) := by
  ext i
  rw [coords_coefficientRep_schurWeightRep_standard, padicWeightRep_apply,
    padicComponents_comp_finiteRationalEmbedding_standard, prodSchurRep_map, RingHom.map_mulVec,
    GeneralLinearGroup.val_map_apply, Function.comp_def]

/-- After `j`, the values of a coinduced function of weight `(μ, e)` on the standard space satisfy
`φ(γ g) = ρ_{μ,e}(γ) φ(g)`, where `γ` is read in the finite adelic unitary group. -/
theorem padicValues_finiteRationalEmbedding_mul
    (φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ))
    (γ : unitaryGroupOf (X).gram) (g : finiteAdelicUnitaryGroup E (Fin n)) :
    Φ.padicValues μ e j φ ((X).finiteRationalEmbedding γ * g) =
      (Φ.padicWeightRep μ e p j ((X).finiteRationalEmbedding γ)).val *ᵥ
        Φ.padicValues μ e j φ g := by
  ext i
  have h := congrFun (Φ.map_coords_coefficientRep μ e p j γ (φ.val g)) i
  rw [padicValues, φ.property γ g]
  exact h

/-- **Coinduced functions from `p`-adic equivariance.** A function to the
coordinates of the weight `(μ, e)` is coinduced exactly when, after `j`, the rational points act on
its values through the `p`-adic weight. -/
theorem mem_coindV_iff_padic
    (ψ : finiteAdelicUnitaryGroup E (Fin n) → WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    ψ ∈ coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ) ↔
      ∀ (γ : unitaryGroupOf (X).gram) g,
        (fun i ↦ j ((ψ ((X).finiteRationalEmbedding γ * g)).coords i)) =
          (Φ.padicWeightRep μ e p j ((X).finiteRationalEmbedding γ)).val *ᵥ
            fun i ↦ j ((ψ g).coords i) := by
  refine forall_congr' fun γ ↦ forall_congr' fun g ↦ ?_
  rw [← map_coords_coefficientRep]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  refine (WeylCoord.toCoords _ μ).injective (funext fun i ↦ j.injective ?_)
  simpa only [WeylCoord.toCoords_apply] using congrFun h i

end TauCeti.CMType

end

section

open Matrix NumberField Representation TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
  (P : InfinitePlace E → Prop) [DecidablePred P]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e
local notation "σ" => fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))

/-- The `p`-adic weight is the Kronecker product of its parts at the places with `P` and at the
others. -/
theorem coe_padicWeightRep_eq_submatrix (g : finiteAdelicUnitaryGroup E (Fin n)) :
    (Φ.padicWeightRep μ e p j g).val =
      ((Φ.padicWeightRepOn p j P (fun τ ↦ μ τ) (fun τ ↦ e τ) g).val ⊗ₖ
        (Φ.padicWeightRepOn p j (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ) g).val).submatrix
          (Equiv.piEquivPiSubtypeProd P _) (Equiv.piEquivPiSubtypeProd P _) := by
  rw [padicWeightRep_apply, coe_prodSchurRep_eq_kroneckerPi,
    kroneckerPi_eq_submatrix_kronecker P, padicWeightRepOn_apply, padicWeightRepOn_apply,
    coe_prodSchurRep_eq_kroneckerPi, coe_prodSchurRep_eq_kroneckerPi]
  simp only [padicComponents_apply]

/-- **Rational points act on the split values by the Kronecker product of the two weights.** -/
theorem splitValues_finiteRationalEmbedding_mul
    (φ : coindV (X).finiteRationalEmbedding ((X).coefficientRep ρ))
    (γ : unitaryGroupOf (X).gram) (g : finiteAdelicUnitaryGroup E (Fin n)) :
    Φ.splitValues μ e j P φ ((X).finiteRationalEmbedding γ * g) =
      ((Φ.padicWeightRepOn p j P (fun τ ↦ μ τ) (fun τ ↦ e τ)
          ((X).finiteRationalEmbedding γ)).val ⊗ₖ
        (Φ.padicWeightRepOn p j (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ)
          ((X).finiteRationalEmbedding γ)).val) *ᵥ
          Φ.splitValues μ e j P φ g := by
  funext i
  rw [splitValues_def, padicValues_finiteRationalEmbedding_mul Φ μ e p j φ γ g,
    coe_padicWeightRep_eq_submatrix Φ μ e p j P, submatrix_mulVec_equiv]
  simp only [splitValues_def, Function.comp_def, Equiv.apply_symm_apply]

end TauCeti.CMType

end

section

open Matrix NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F) (P : InfinitePlace E → Prop) [DecidablePred P]

local notation "σ" => fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))

/-- **The `p`-adic weight of combined diagrams** is the Kronecker product of the `p`-adic weights
of `ν` at the places with `P` and of `μ` at the others. -/
theorem coe_padicWeightRep_extend (ν : {τ // P τ} → YoungDiagram)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (ν τ))] [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    [∀ τ, DecidableEq (BoundedSSYT n (Function.extend Subtype.val ν μ τ))]
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    (Φ.padicWeightRep (Function.extend Subtype.val ν μ) e p j g).val =
      ((Φ.padicWeightRepOn p j P ν (fun τ ↦ e τ) g).val ⊗ₖ
        (Φ.padicWeightRepOn p j (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ) g).val).submatrix
          (combineCoordEquiv P (fun _ ↦ n) ν μ) (combineCoordEquiv P (fun _ ↦ n) ν μ) := by
  rw [coe_padicWeightRep_eq_submatrix Φ _ e p j P]
  have h₁ := coe_prodSchurRep_congr (R := F) (N := fun _ : {τ // P τ} ↦ n)
    (Subtype.val_injective.extend_apply ν μ) (fun τ ↦ e τ)
    (padicComponents p (fun τ : {τ // P τ} ↦ σ τ) g)
  have h₂ := coe_prodSchurRep_congr (R := F) (N := fun _ : {τ // ¬P τ} ↦ n)
    (fun τ ↦ Function.extend_val_apply' (g := ν) (j := μ) τ.property) (fun τ ↦ e τ)
    (padicComponents p (fun τ : {τ // ¬P τ} ↦ σ τ) g)
  rw [padicWeightRepOn_apply, padicWeightRepOn_apply, h₁, h₂, kroneckerMap_submatrix_submatrix,
    submatrix_submatrix, padicWeightRepOn_apply, padicWeightRepOn_apply, coe_combineCoordEquiv]

end TauCeti.CMType

end

section

open NumberField TauCeti TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup

namespace RingEquiv

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {F : Type*} [CommRing F]
  (j : ℂ ≃+* F) (P : InfinitePlace E → Prop) [DecidablePred P] (ν : {τ // P τ} → YoungDiagram)
  (μ : InfinitePlace E → YoungDiagram)

/-- The function of the combined weight, with diagrams `ν` at the places with `P` and `μ` at the
others, whose coordinates are `j⁻¹` of those of `φ'`. -/
def weylCoordOfPadic (φ' : finiteAdelicUnitaryGroup E (Fin n) →
      (∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) × (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F)
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    WeylCoord (fun _ : InfinitePlace E ↦ n) (Function.extend Subtype.val ν μ) :=
  (WeylCoord.toCoords _ _).symm fun x ↦ j.symm (φ' g (combineCoordEquiv P (fun _ ↦ n) ν μ x))

/-- The coordinates of `weylCoordOfPadic` recover the original p-adic function after applying
`j`. -/
@[simp]
theorem coords_weylCoordOfPadic (φ' : finiteAdelicUnitaryGroup E (Fin n) →
      (∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) × (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F)
    (g : finiteAdelicUnitaryGroup E (Fin n)) (x) :
    j ((j.weylCoordOfPadic P ν μ φ' g).coords x) =
      φ' g (combineCoordEquiv P (fun _ ↦ n) ν μ x) := by
  rw [weylCoordOfPadic, ← WeylCoord.toCoords_apply, LinearEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]

/-- If `φ'` transforms on the right under `K` by `j ∘ θ'`, so does `j.weylCoordOfPadic P ν μ φ'`
by `θ'`. -/
theorem weylCoordOfPadic_mul {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} (θ' : K →* ℂ)
    (φ' : finiteAdelicUnitaryGroup E (Fin n) →
      (∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) × (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F)
    (hφ' : ∀ g (u : K), φ' (g * u) = j (θ' u) • φ' g) (g : finiteAdelicUnitaryGroup E (Fin n))
    (u : K) :
    j.weylCoordOfPadic P ν μ φ' (g * u) = θ' u • j.weylCoordOfPadic P ν μ φ' g := by
  rw [weylCoordOfPadic, weylCoordOfPadic, ← map_smul, hφ']
  congr 1
  ext x
  simp

end RingEquiv

end

section

open Matrix NumberField Representation TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ ≃+* F) (P : InfinitePlace E → Prop) [DecidablePred P]
  (ν : {τ // P τ} → YoungDiagram) (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (ν τ))] [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  [∀ τ, DecidableEq (BoundedSSYT n (Function.extend Subtype.val ν μ τ))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)

/-- **Coinduced functions from `p`-adic equivariant functions.** If the rational points act on the
values of `φ'` through the Kronecker product of the `p`-adic weights of `ν` and `μ`, then the
function of the combined weight with coordinates `j⁻¹ ∘ φ'` is coinduced. -/
theorem weylCoordOfPadic_mem_coindV (φ' : finiteAdelicUnitaryGroup E (Fin n) →
      (∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) × (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F)
    (hφ' : ∀ (γ : unitaryGroupOf (X).gram) g, φ' ((X).finiteRationalEmbedding γ * g) =
      ((Φ.padicWeightRepOn p j.toRingHom P ν (fun τ ↦ e τ)
          ((X).finiteRationalEmbedding γ)).val ⊗ₖ
        (Φ.padicWeightRepOn p j.toRingHom (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ)
          ((X).finiteRationalEmbedding γ)).val) *ᵥ φ' g) :
    j.weylCoordOfPadic P ν μ φ' ∈ coindV (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n (Function.extend Subtype.val ν μ) e)) := by
  rw [Φ.mem_coindV_iff_padic (Function.extend Subtype.val ν μ) e p j.toRingHom]
  intro γ g
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.coords_weylCoordOfPadic]
  rw [coe_padicWeightRep_extend, submatrix_mulVec_equiv, hφ']
  ext x
  simp [Function.comp_def]

/-- **Forms of a level from `p`-adic equivariant functions.** If `φ'` is equivariant for the
rational points through the Kronecker product of the `p`-adic weights of `ν` and `μ`, and transforms
on the right under `K` by `j ∘ θ'` for a character `θ'` trivial on an open subgroup `U ≤ K`, then
`j.weylCoordOfPadic P ν μ φ'` is a form of level `(K, θ')` and of the combined weight. -/
theorem weylCoordOfPadic_mem_algebraicModularFormsOfLevel
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} (θ' : K →* ℂ)
    (U : OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n))) (hUK : ∀ u ∈ U, u ∈ K)
    (hθ' : ∀ u : K, (u : finiteAdelicUnitaryGroup E (Fin n)) ∈ U → θ' u = 1)
    (φ' : finiteAdelicUnitaryGroup E (Fin n) →
      (∀ τ : {τ // P τ}, BoundedSSYT n (ν τ)) × (∀ τ : {τ // ¬P τ}, BoundedSSYT n (μ τ)) → F)
    (hφ' : ∀ (γ : unitaryGroupOf (X).gram) g (u : K),
      φ' ((X).finiteRationalEmbedding γ * g * u) = j (θ' u) •
      (((Φ.padicWeightRepOn p j.toRingHom P ν (fun τ ↦ e τ)
          ((X).finiteRationalEmbedding γ)).val ⊗ₖ
        (Φ.padicWeightRepOn p j.toRingHom (fun τ ↦ ¬P τ) (fun τ ↦ μ τ) (fun τ ↦ e τ)
          ((X).finiteRationalEmbedding γ)).val) *ᵥ φ' g)) :
    ⟨j.weylCoordOfPadic P ν μ φ', Φ.weylCoordOfPadic_mem_coindV p j P ν μ e φ' fun γ g ↦ by
      simpa using hφ' γ g 1⟩ ∈
      (X).algebraicModularFormsOfLevel
        (Φ.schurWeightRep n (Function.extend Subtype.val ν μ) e) K θ' := by
  have hmul : ∀ g (u : K), φ' (g * u) = j (θ' u) • φ' g := fun g u ↦ by
    simpa using hφ' 1 g u
  refine ((X).mem_algebraicModularFormsOfLevel_iff _).2
    ⟨((X).mem_algebraicModularForms_iff _).2 ⟨U, fun u hu g ↦ ?_⟩,
      fun u g ↦ j.weylCoordOfPadic_mul P ν μ θ' φ' hmul g u⟩
  have h := j.weylCoordOfPadic_mul P ν μ θ' φ' hmul g ⟨u, hUK u hu⟩
  rwa [hθ' _ hu, one_smul] at h

end TauCeti.CMType

end
