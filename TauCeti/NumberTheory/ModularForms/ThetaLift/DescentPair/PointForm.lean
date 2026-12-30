/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.DeltaForm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Semilocal

/-!
# Point forms for descent pairs

Full-rank column data at the chosen places and a selection of rows at the twist places can be
realized by one integral adelic unitary point. Translating by such a point gives the class form
associated with these residue data, used to test the descent of algebraic modular forms.

Adapted from `New.Rows.exists_isPointLift` and `New.Rows.pointForm` in
`src/New/OneLift/TestedForms.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField
open Matrix.GeneralLinearGroup (transposeMulEquiv coe_unop_transposeMulEquiv)
open TauCeti.integralAdelicUnitaryGroup TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

/-- **Supported point lift.** An integral unitary point supported at the level places and their
conjugates can realize the full-rank columns `Y` at the chosen places and the rows of the identity
indexed by `O.embedding`, at the row indices `e`, at every twist place. -/
theorem exists_pointLift (Y : (w : O.chosen) → Matrix (Fin n) r (𝔽 w.val))
    (hY : ∀ w, Function.Injective (Y w).mulVecLin) (e : r ↪ Fin n) :
    ∃ A : integralAdelicUnitaryGroup E (Fin n),
      (A : finiteAdelicUnitaryGroup E (Fin n)) ∈
        supportedOn E (Fin n) (⋃ i, {columnFixingPlaces O.chosen O.twist i,
          (columnFixingPlaces O.chosen O.twist i).conjPlace}) ∧
      (∀ w : O.chosen, (residueProj E (Fin n) w.val A : Matrix (Fin n) (Fin n) _).submatrix
        id O.embedding = Y w) ∧
      (∀ w : O.twist, (residueProj E (Fin n) w.val A : Matrix (Fin n) (Fin n) _).submatrix
        e id = (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix O.embedding id) := by
  classical
  have hchosen (w : O.chosen) : Y w ∈ MulAction.orbit (GL (Fin n) (𝔽 w.val))
      ((1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding) := by
    rw [orbit_submatrix_one O.embedding.injective]
    exact mem_unimodularFrames_iff_injective_mulVecLin.mpr (hY w)
  have htwist (w : O.twist) : (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding ∈
      MulAction.orbit (GL (Fin n) (𝔽 w.val)) ((1 : Matrix (Fin n) (Fin n) _).submatrix id e) := by
    rw [orbit_submatrix_one e.injective]
    exact submatrix_one_mem_unimodularFrames O.embedding.injective
  choose C hC using fun w ↦ MulAction.mem_orbit_iff.mp (hchosen w)
  choose T hT using fun w ↦ MulAction.mem_orbit_iff.mp (htwist w)
  let x : ∀ i, O.residueGL i := Sum.rec C fun w ↦ (transposeMulEquiv _ (T w)).unop
  obtain ⟨A, hA, hred⟩ := exists_mem_supportedOn_residuePi_eq
    (columnFixingPlaces_injective O.disjoint)
    (fun i j h ↦ O.conjPlace_notMem_levelPlaces (O.columnFixingPlaces_mem_levelPlaces i)
      (h ▸ O.columnFixingPlaces_mem_levelPlaces j)) x
  have hproj (i : O.chosen ⊕ O.twist) :
      residueProj E (Fin n) (columnFixingPlaces O.chosen O.twist i) A = x i :=
    (residuePi_apply (columnFixingPlaces O.chosen O.twist) A i).symm.trans (congrFun hred i)
  have hcolumns (w : HeightOneSpectrum (𝓞 E)) (g : GL (Fin n) (𝔽 w)) (f : r → Fin n) :
      g • (1 : Matrix (Fin n) (Fin n) (𝔽 w)).submatrix id f =
        (g : Matrix (Fin n) (Fin n) (𝔽 w)).submatrix id f := by
    rw [GeneralLinearGroup.smul_def]
    simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
      mul_submatrix_one (Equiv.refl (Fin n)) f (g : Matrix (Fin n) (Fin n) (𝔽 w))
  refine ⟨A, hA, ?_, ?_⟩
  · intro w
    -- The family reduces to the prescribed completion at a chosen place.
    have hw : residueProj E (Fin n) w.val A = C w := hproj (.inl w)
    rw [hw]
    exact (hcolumns w.val (C w) O.embedding).symm.trans (hC w)
  · intro w
    -- The family reduces to the transposed completion at a twist place.
    have hw : residueProj E (Fin n) w.val A = (transposeMulEquiv _ (T w)).unop :=
      hproj (.inr w)
    rw [hw, coe_unop_transposeMulEquiv]
    have hcols := (hcolumns w.val (T w) e).symm.trans (hT w)
    simpa only [transpose_submatrix, transpose_one] using congrArg Matrix.transpose hcols

/-- The selected integral lift of the chosen-place columns `Y` and the twist-place rows `e`. -/
def pointLift (Y : (w : O.chosen) → Matrix (Fin n) r (𝔽 w.val))
    (hY : ∀ w, Function.Injective (Y w).mulVecLin) (e : r ↪ Fin n) :
    integralAdelicUnitaryGroup E (Fin n) :=
  (O.exists_pointLift Y hY e).choose

/-- The selected point lift is supported at the level places and their conjugates. -/
theorem pointLift_mem_supportedOn (Y : (w : O.chosen) → Matrix (Fin n) r (𝔽 w.val))
    (hY : ∀ w, Function.Injective (Y w).mulVecLin) (e : r ↪ Fin n) :
    (O.pointLift Y hY e : finiteAdelicUnitaryGroup E (Fin n)) ∈
      supportedOn E (Fin n) (⋃ i, {columnFixingPlaces O.chosen O.twist i,
        (columnFixingPlaces O.chosen O.twist i).conjPlace}) :=
  (O.exists_pointLift Y hY e).choose_spec.1

/-- The selected point lift has the prescribed columns at each chosen place. -/
theorem pointLift_submatrix_chosen (Y : (w : O.chosen) → Matrix (Fin n) r (𝔽 w.val))
    (hY : ∀ w, Function.Injective (Y w).mulVecLin) (e : r ↪ Fin n) (w : O.chosen) :
    (residueProj E (Fin n) w.val (O.pointLift Y hY e) : Matrix (Fin n) (Fin n) _).submatrix
      id O.embedding = Y w :=
  (O.exists_pointLift Y hY e).choose_spec.2.1 w

/-- The selected point lift has the specified identity rows at each twist place. -/
theorem pointLift_submatrix_twist (Y : (w : O.chosen) → Matrix (Fin n) r (𝔽 w.val))
    (hY : ∀ w, Function.Injective (Y w).mulVecLin) (e : r ↪ Fin n) (w : O.twist) :
    (residueProj E (Fin n) w.val (O.pointLift Y hY e) : Matrix (Fin n) (Fin n) _).submatrix e id =
      (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix O.embedding id :=
  (O.exists_pointLift Y hY e).choose_spec.2.2 w

/-- The point form of `h`, chosen-place column data `Y` of full column rank, and twist rows `e`
is the class form at the translate of `h` by `O.pointLift Y hY e`. This is a linear map in the
coefficient vector. -/
def pointForm (h : finiteAdelicUnitaryGroup E (Fin n))
    (Y : (w : O.chosen) → Matrix (Fin n) r (𝔽 w.val))
    (hY : ∀ w, Function.Injective (Y w).mulVecLin) (e : r ↪ Fin n) :
    (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace →ₗ[ℂ] O.formsV :=
  (FramedHermitianSpace.standard E (Fin n)).levelDeltaForm O.weightRep O.isOpen_levelGroup
    O.isOpen_ker_levelChar (h * O.pointLift Y hY e)

/-- A point form is the class form at the translate by the selected residue lift. -/
theorem pointForm_def (h : finiteAdelicUnitaryGroup E (Fin n))
    (Y : (w : O.chosen) → Matrix (Fin n) r (𝔽 w.val))
    (hY : ∀ w, Function.Injective (Y w).mulVecLin) (e : r ↪ Fin n) :
    O.pointForm h Y hY e =
      (FramedHermitianSpace.standard E (Fin n)).levelDeltaForm O.weightRep O.isOpen_levelGroup
        O.isOpen_ker_levelChar (h * O.pointLift Y hY e) := (rfl)

end TauCeti.ThetaLift.DescentPair
