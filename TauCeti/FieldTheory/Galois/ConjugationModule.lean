/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.ZpExtension
public import TauCeti.FieldTheory.Galois.Quotient
public import TauCeti.Topology.Algebra.GroupExtension.Conjugation
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.PowerSeries

/-!
# The completed conjugation module of a Galois tower

For a Galois tower E/L/K with abelian pro-p relative group, the exact sequence of Galois
groups gives the relative group a continuous module structure over the completed group algebra
of Gal(L/K). In a ℤ_p-extension the power-series coordinate identifies this with a module
over the one-variable power-series ring. These structures use conjugation by a lift in Gal(E/K).

See Sharifi, *Iwasawa Theory*, Definition 3.2.2 and Remark 3.2.5.
-/

public section

open Topology TauCeti
open scoped IsMulCommutative PowerSeries.WithPiTopology

namespace TauCeti

variable (K L E : Type*) [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]

section ExactSequence

variable [Normal K L] [Normal K E]

/-- Restriction in a Galois tower gives an exact sequence of Galois groups. -/
noncomputable def galoisGroupExtension : GroupExtension Gal(E/L) Gal(E/K) Gal(L/K) where
  inl := AlgEquiv.restrictScalarsHom K
  rightHom := AlgEquiv.restrictNormalHom L
  inl_injective := AlgEquiv.restrictScalarsHom_injective K
  range_inl_eq_ker_rightHom := AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K L E
  rightHom_surjective := AlgEquiv.restrictNormalHom_surjective E

/-- The inclusion of the relative group forgets the intermediate base field. -/
@[simp]
theorem galoisGroupExtension_inl : (galoisGroupExtension K L E).inl =
    AlgEquiv.restrictScalarsHom K := (rfl)

/-- The projection of the exact sequence is restriction to the intermediate field. -/
@[simp]
theorem galoisGroupExtension_rightHom : (galoisGroupExtension K L E).rightHom =
    AlgEquiv.restrictNormalHom L := (rfl)

/-- Inclusion of the relative Galois group induces its Krull topology. -/
theorem isInducing_galoisGroupExtension :
    IsInducing (galoisGroupExtension K L E).inl := by
  rw [galoisGroupExtension_inl]
  exact (AlgEquiv.isEmbedding_restrictScalarsHom K L E).isInducing

/-- Restriction to the intermediate field gives the Galois group its quotient topology. -/
theorem isQuotientMap_galoisGroupExtension_rightHom :
    IsQuotientMap (galoisGroupExtension K L E).rightHom := by
  let f := IsScalarTower.toAlgHom K L E
  have h : ⇑(AlgEquiv.restrictNormalHom (F := K) (K₁ := E) L) =
      f.equivFieldRange.symm.autCongrContinuousMulEquiv ∘
        AlgEquiv.restrictNormalHom f.fieldRange := by
    funext σ
    apply AlgEquiv.ext
    intro x
    apply f.injective
    -- The inclusion is an arbitrary embedding, so compare restrictions after applying it.
    change f ((AlgEquiv.restrictNormalHom L σ) x) = _
    have he : f.restrictNormalHom = AlgEquiv.restrictNormalHom L :=
      AlgHom.restrictNormalHom_toAlgHom
    rw [← he]
    rw [f.restrictNormalHom_commutes]
    simp only [Function.comp_apply, AlgEquiv.autCongrContinuousMulEquiv_apply,
      AlgEquiv.autCongr_apply, AlgEquiv.symm_symm, AlgEquiv.trans_apply]
    -- Express both sides using the field-range equivalence before cancelling its inverse.
    change σ (f x) = f (f.equivFieldRange.symm
      (AlgEquiv.restrictNormalHom f.fieldRange σ (f.equivFieldRange x)))
    rw [← AlgHom.equivFieldRange_apply_coe, ← AlgHom.equivFieldRange_apply_coe,
      AlgEquiv.apply_symm_apply]
    exact (AlgEquiv.restrictNormalHom_apply f.fieldRange σ (f.equivFieldRange x)).symm
  rw [galoisGroupExtension_rightHom, h]
  exact f.equivFieldRange.symm.autCongrContinuousMulEquiv.toHomeomorph.isQuotientMap.comp
    (isQuotientMap_restrictNormalHom f.fieldRange)

/-- Conjugation on the relative group is independent of the lift of the automorphism of
the intermediate field. -/
theorem conjugation_lift_independent [IsMulCommutative Gal(E/L)] {σ τ : Gal(E/K)}
    (h : AlgEquiv.restrictNormalHom L σ = AlgEquiv.restrictNormalHom L τ) (x : Gal(E/L)) :
    σ * AlgEquiv.restrictScalarsHom K x * σ⁻¹ =
      τ * AlgEquiv.restrictScalarsHom K x * τ⁻¹ := by
  let S := galoisGroupExtension K L E
  have h' : S.rightHom σ = S.rightHom τ := by simpa [S] using h
  have he := TauCeti.GroupExtension.conjAct_eq_of_rightHom_eq (S := S) h'
  have hh : S.inl (S.conjAct σ x) = S.inl (S.conjAct τ x) :=
    congrArg (fun e : MulAut Gal(E/L) ↦ S.inl (e x)) he
  rw [S.inl_conjAct_comm, S.inl_conjAct_comm] at hh
  simpa only [S, galoisGroupExtension_inl] using hh

end ExactSequence

variable [IsGalois K L] [IsGalois K E] [IsAbelianGalois L E] {p : ℕ} [Fact p.Prime]

/-- The arithmetic completed action on the abelian pro-p relative Galois group,
with its canonical additive and p-adic module structures. -/
@[instance_reducible]
noncomputable def arithmeticCompletedAction (hX : IsProP p Gal(E/L)) :
    Module (completedGroupAlgebra ℤ_[p] Gal(L/K)) (Additive Gal(E/L)) :=
  (galoisGroupExtension K L E).conjugationModule
    (isInducing_galoisGroupExtension K L E)
    (isQuotientMap_galoisGroupExtension_rightHom K L E) hX

/-- A group element in the arithmetic completed action acts by conjugation by a lift. -/
theorem arithmeticCompletedAction_of_smul (hX : IsProP p Gal(E/L))
    (σ : Gal(E/K)) (x : Gal(E/L)) :
    letI := arithmeticCompletedAction K L E hX
    AlgEquiv.restrictScalarsHom K
      (Additive.toMul (completedGroupAlgebra.of ℤ_[p] Gal(L/K)
        (AlgEquiv.restrictNormalHom L σ) • Additive.ofMul x)) =
      σ * AlgEquiv.restrictScalarsHom K x * σ⁻¹ := by
  have h := (galoisGroupExtension K L E).conjugationModule_of_smul
    (isInducing_galoisGroupExtension K L E)
    (isQuotientMap_galoisGroupExtension_rightHom K L E) hX σ x
  rw [galoisGroupExtension_rightHom] at h
  rw [arithmeticCompletedAction, h]
  exact (galoisGroupExtension K L E).inl_conjAct_comm

/-- The arithmetic completed action is jointly continuous for the Krull topology. -/
theorem continuousSMul_arithmeticCompletedAction (hX : IsProP p Gal(E/L)) :
    letI := arithmeticCompletedAction K L E hX
    ContinuousSMul (completedGroupAlgebra ℤ_[p] Gal(L/K)) (Additive Gal(E/L)) :=
  (galoisGroupExtension K L E).continuousSMul_conjugationModule
    (isInducing_galoisGroupExtension K L E)
    (isQuotientMap_galoisGroupExtension_rightHom K L E) hX

/-- The arithmetic action extends the p-adic scalar action. -/
theorem isScalarTower_arithmeticCompletedAction (hX : IsProP p Gal(E/L)) :
    letI := hX.module
    letI := arithmeticCompletedAction K L E hX
    IsScalarTower ℤ_[p] (completedGroupAlgebra ℤ_[p] Gal(L/K)) (Additive Gal(E/L)) :=
  (galoisGroupExtension K L E).isScalarTower_conjugationModule
    (isInducing_galoisGroupExtension K L E)
    (isQuotientMap_galoisGroupExtension_rightHom K L E) hX

end TauCeti

namespace TauCeti.ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L E : Type*} [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  [IsGalois K E] [IsAbelianGalois L E]
  (Z : ZpExtension p K L) (hX : IsProP p Gal(E/L)) {γ : Gal(L/K)}
  (hγ : (Subgroup.closure ({γ} : Set Gal(L/K))).topologicalClosure = ⊤)

/-- The arithmetic module of a ℤ_p-extension in the power-series coordinate at a
topological generator. -/
@[instance_reducible]
noncomputable def arithmeticPowerSeriesAction :
    Module (PowerSeries ℤ_[p]) (Additive Gal(E/L)) :=
  letI := Z.isAbelianGalois
  letI : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  letI : Infinite Gal(L/K) := Infinite.of_surjective Z.galEquiv Z.galEquiv.surjective
  letI := arithmeticCompletedAction K L E hX
  Module.compHom _ (completedGroupAlgebra.powerSeriesCoordinate
    ((isProP_multiplicative_padicInt p).of_equiv Z.galEquiv.symm) hγ).toRingHom

/-- In the power-series coordinate, the variable acts by the chosen generator minus the
identity, with the generator acting by conjugation by any lift. -/
theorem arithmeticPowerSeriesAction_X_smul (σ : Gal(E/K))
    (hσ : letI := Z.isGalois; AlgEquiv.restrictNormalHom L σ = γ) (x : Gal(E/L)) :
    letI := Z.arithmeticPowerSeriesAction hX hγ
    (PowerSeries.X : PowerSeries ℤ_[p]) • Additive.ofMul x =
      Additive.ofMul ((letI := Z.isGalois; galoisGroupExtension K L E).conjAct σ x) -
        Additive.ofMul x := by
  let := Z.isAbelianGalois
  have : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  have : Infinite Gal(L/K) := Infinite.of_surjective Z.galEquiv Z.galEquiv.surjective
  let := arithmeticCompletedAction K L E hX
  -- Restriction of scalars through the coordinate computes multiplication by the variable.
  change completedGroupAlgebra.powerSeriesCoordinate
    ((isProP_multiplicative_padicInt p).of_equiv Z.galEquiv.symm) hγ PowerSeries.X •
      Additive.ofMul x = _
  rw [completedGroupAlgebra.powerSeriesCoordinate_X, sub_smul, one_smul, ← hσ]
  congr 1
  apply Additive.toMul.injective
  apply AlgEquiv.restrictScalarsHom_injective K
  rw [arithmeticCompletedAction_of_smul]
  exact (galoisGroupExtension K L E).inl_conjAct_comm.symm

/-- The power-series action is continuous for the product topology on power series and the
Krull topology on the relative Galois group. -/
theorem continuousSMul_arithmeticPowerSeriesAction :
    letI := Z.arithmeticPowerSeriesAction hX hγ
    ContinuousSMul (PowerSeries ℤ_[p]) (Additive Gal(E/L)) := by
  let := Z.isAbelianGalois
  have : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  have : Infinite Gal(L/K) := Infinite.of_surjective Z.galEquiv Z.galEquiv.surjective
  let := arithmeticCompletedAction K L E hX
  have := continuousSMul_arithmeticCompletedAction K L E hX
  let := Z.arithmeticPowerSeriesAction hX hγ
  exact ⟨((completedGroupAlgebra.continuous_powerSeriesCoordinate
    ((isProP_multiplicative_padicInt p).of_equiv Z.galEquiv.symm) hγ).comp continuous_fst).smul
      continuous_snd⟩

/-- Coefficients of power series act by the original p-adic scalar action. -/
theorem isScalarTower_arithmeticPowerSeriesAction :
    letI := hX.module
    letI := Z.arithmeticPowerSeriesAction hX hγ
    IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (Additive Gal(E/L)) := by
  let := Z.isAbelianGalois
  have : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  have : Infinite Gal(L/K) := Infinite.of_surjective Z.galEquiv Z.galEquiv.surjective
  let := hX.module
  let := arithmeticCompletedAction K L E hX
  have := isScalarTower_arithmeticCompletedAction K L E hX
  let := Z.arithmeticPowerSeriesAction hX hγ
  refine ⟨fun r a x ↦ ?_⟩
  -- The algebra equivalence defining the restricted action is coefficient-linear.
  change completedGroupAlgebra.powerSeriesCoordinate
      ((isProP_multiplicative_padicInt p).of_equiv Z.galEquiv.symm) hγ (r • a) • x =
    r • (completedGroupAlgebra.powerSeriesCoordinate
      ((isProP_multiplicative_padicInt p).of_equiv Z.galEquiv.symm) hγ a • x)
  rw [map_smul, smul_assoc]

end TauCeti.ZpExtension
