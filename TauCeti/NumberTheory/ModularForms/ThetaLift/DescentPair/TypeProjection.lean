/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.OrthogonalIdempotent
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.ChosenAction
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.ChosenTamePart
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Hecke
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InvariantForm
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Idempotent

/-!
# Type projections on the forms of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) with chosen places `𝒞_O`, and
`G_O = ∏_{w ∈ 𝒞_O} GL_r(k_w)`. The group `G_O` acts on the forms `F(O)` of the pair by
`g ↦ ψ(g) · R(g)`, where `R(g)` is right translation by an integral lift of `diag(g_w, 1)`
(`TauCeti.ThetaLift.DescentPair.chosenAction`) and `ψ(g) = ∏_{w ∈ 𝒞_O} ψ_w(det g_w)`
(`TauCeti.ThetaLift.DescentPair.chosenDetChar`). This is
`TauCeti.ThetaLift.DescentPair.formAction`.

A central idempotent `e` of `ℂ[G_O]` acts on `F(O)` by an idempotent which is self-adjoint for
the pairing of algebraic modular forms attached to any form `B` on the weight invariant under the
coefficient representation (`TauCeti.ThetaLift.DescentPair.formsPairing`), because `G_O` acts by
isometries of that pairing. Its range is stable under the Hecke polynomials `H_w(X)` at every
split place `w` with `w, conj w` off the level places: an integral lift of `diag(g_w, 1)` can be
taken supported on the level places and their conjugates, so it commutes with the Hecke operators
at `w`.

For labels `c = (c_w)` over the residue fields `k_w`, and characters `T_w` of algebraically
closed extensions `K_w ⊇ k_w`, the **type projection** `e_c`
(`TauCeti.ThetaLift.DescentPair.typeProjection`) is the action of the tensor product
`⊗_w e_{c_w}` of the label idempotents (`TauCeti.HallAlgebra.tupleIdempotent`). When each `T_w` is
injective on the relevant roots of unity, `⊗_w e_{c_w}` is a central idempotent, so `e_c` is a
self-adjoint idempotent whose range is stable under the Hecke polynomials.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.formAction`: the action of `G_O` on `F(O)`.
* `TauCeti.ThetaLift.DescentPair.formsPairing`: the pairing of algebraic modular forms on `F(O)`.
* `TauCeti.ThetaLift.DescentPair.typeProjection`: the type projection `e_c`.

## Main results

* `TauCeti.ThetaLift.DescentPair.isInvariantSesqForm_formsPairing`: `G_O` acts by isometries.
* `TauCeti.ThetaLift.DescentPair.commute_asAlgebraHom_formsHeckePolynomialOperator`: the action
  of `ℂ[G_O]` commutes with the Hecke polynomials.
* `TauCeti.ThetaLift.DescentPair.isIdempotentElem_typeProjection`,
  `TauCeti.ThetaLift.DescentPair.formsPairing_typeProjection_left`,
  `TauCeti.ThetaLift.DescentPair.range_typeProjection_mem_invtSubmodule`: `e_c` is a
  self-adjoint idempotent with range stable under the Hecke polynomials.

## Attribution

Adapted from `New.DescentPair.formAction`, `New.DescentPair.innerAt_formAction`,
`New.DescentPair.groupAlgAction` and `New.DescentPair.innerAt_groupAlgAction`
(`src/New/OneLift/TestedForms.lean`, `src/New/UpperBound/Objects/AuxiliaryPair.lean`), and
`New.Selmer.typeProjection`, `New.Selmer.IsLiftSetting.isSymmetric_typeProjection` and
`New.Selmer.IsLiftSetting.range_typeProjection_mem_invtSubmodule`
(`src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean`), of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
pairing is the class inner product of complex forms; here it is that of any invariant form `B`.
-/

public noncomputable section

open IsDedekindDomain NumberField Representation Polynomial
open TauCeti.integralAdelicUnitaryGroup TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The residue field of `E` at a finite place `w`. -/
local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-! ### The action of `G_O` -/

/-- The action of `G_O = ∏_{w ∈ 𝒞_O} GL_r(k_w)` on the forms of the pair: `g` acts by
`∏_{w ∈ 𝒞_O} ψ_w(det g_w)` times right translation by an integral lift of `diag(g_w, 1)`. -/
def formAction : Representation ℂ ((w : O.chosen) → GL r (𝔽 w.val)) O.formsV where
  toFun g := (O.chosenDetChar g : ℂ) • O.chosenAction g
  map_one' := by simp
  map_mul' g h := by rw [map_mul, map_mul, Circle.coe_mul, smul_mul_smul_comm]

/-- `g` acts by `∏_{w ∈ 𝒞_O} ψ_w(det g_w)` times `chosenAction g`. -/
theorem formAction_apply (g : (w : O.chosen) → GL r (𝔽 w.val)) :
    O.formAction g = (O.chosenDetChar g : ℂ) • O.chosenAction g :=
  (rfl)

/-- `diag(g_w, 1)` has an integral lift supported on the level places and their conjugates. -/
theorem exists_lift_chosenResidueHom (g : (w : O.chosen) → GL r (𝔽 w.val)) :
    ∃ k : integralAdelicUnitaryGroup E (Fin n),
      (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ supportedOn E (Fin n)
          (⋃ i, {columnFixingPlaces O.chosen O.twist i,
            (columnFixingPlaces O.chosen O.twist i).conjPlace}) ∧
        residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) k = O.chosenResidueHom g :=
  exists_mem_supportedOn_residuePi_eq (columnFixingPlaces_injective O.disjoint)
    (fun i j h ↦ O.conjPlace_notMem_levelPlaces (O.columnFixingPlaces_mem_levelPlaces i)
      (h ▸ O.columnFixingPlaces_mem_levelPlaces j)) _

/-- `chosenAction g` is right translation by any integral lift of `diag(g_w, 1)`. -/
theorem coe_chosenAction_apply {g : (w : O.chosen) → GL r (𝔽 w.val)}
    {k : integralAdelicUnitaryGroup E (Fin n)}
    (hk : residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) k = O.chosenResidueHom g)
    (f : O.formsV) :
    (O.chosenAction g f : coindV (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)) =
      coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep) k f :=
  Subtype.ext <| funext fun x ↦ by rw [coe_coind_apply]; exact O.chosenAction_apply g f hk x

/-! ### The pairing -/

variable {B : (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace →ₗ⋆[ℂ]
  (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace →ₗ[ℂ] ℂ}
  (hB : IsInvariantSesqForm ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)
    B)

/-- The forms of the pair are algebraic modular forms. -/
theorem formsV_le_algebraicModularForms :
    O.formsV ≤ ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
      O.weightRep).toSubmodule := fun _ hf ↦
  ((FramedHermitianSpace.standard E (Fin n)).mem_algebraicModularFormsOfLevel_iff
    O.weightRep).1 hf |>.1

/-- The pairing of algebraic modular forms attached to `B`, on the forms of the pair. -/
def formsPairing : O.formsV →ₗ⋆[ℂ] O.formsV →ₗ[ℂ] ℂ :=
  (((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsPairing O.weightRep B hB).comp
    (Submodule.inclusion O.formsV_le_algebraicModularForms)).compl₂
    (Submodule.inclusion O.formsV_le_algebraicModularForms)

/-- `formsPairing` is the pairing of algebraic modular forms. -/
theorem formsPairing_apply (f f' : O.formsV) :
    O.formsPairing hB f f' =
      (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsPairing O.weightRep B hB
        (Submodule.inclusion O.formsV_le_algebraicModularForms f)
        (Submodule.inclusion O.formsV_le_algebraicModularForms f') :=
  (rfl)

/-- **`G_O` acts on the forms of the pair by isometries** of the pairing. -/
theorem isInvariantSesqForm_formsPairing : IsInvariantSesqForm O.formAction (O.formsPairing hB) :=
  isInvariantSesqForm_iff.2 fun g f f' ↦ by
    obtain ⟨k, -, hk⟩ := O.exists_lift_chosenResidueHom g
    have hR (y : O.formsV) : Submodule.inclusion O.formsV_le_algebraicModularForms
        (O.chosenAction g y) = ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
          O.weightRep).toRepresentation k
          (Submodule.inclusion O.formsV_le_algebraicModularForms y) :=
      Subtype.ext (O.coe_chosenAction_apply hk y)
    have hχ : starRingEnd ℂ (O.chosenDetChar g : ℂ) * (O.chosenDetChar g : ℂ) = 1 := by
      simp [Complex.conj_mul']
    rw [formsPairing_apply, formsPairing_apply, formAction_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul (Submodule.inclusion O.formsV_le_algebraicModularForms),
      map_smul (Submodule.inclusion O.formsV_le_algebraicModularForms), hR, hR]
    simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [(FramedHermitianSpace.isInvariantSesqForm_algebraicModularFormsPairing hB).apply]
    linear_combination ((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsPairing
      O.weightRep B hB (Submodule.inclusion O.formsV_le_algebraicModularForms f)
      (Submodule.inclusion O.formsV_le_algebraicModularForms f')) * hχ

/-- **A central idempotent of `ℂ[G_O]` acts by a self-adjoint operator** for the pairing. -/
theorem formsPairing_asAlgebraHom_left {e : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val))}
    (he : e ∈ centralIdempotents (MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val))))
    (f f' : O.formsV) :
    O.formsPairing hB (O.formAction.asAlgebraHom e f) f' =
      O.formsPairing hB f (O.formAction.asAlgebraHom e f') :=
  (O.isInvariantSesqForm_formsPairing hB).apply_asAlgebraHom_left_of_mem_centralIdempotents he f f'

/-! ### The Hecke polynomials -/

/-- **`G_O` commutes with the Hecke operators** at a place off the level. -/
theorem commute_formAction_formsSplitHeckeOperator (g : (w : O.chosen) → GL r (𝔽 w.val))
    (w : O.liftPlaces) (j : ℕ) :
    Commute (O.formAction g) (O.formsSplitHeckeOperator w j) := by
  obtain ⟨k, hks, hk⟩ := O.exists_lift_chosenResidueHom g
  obtain ⟨hw, hwL, hwL'⟩ := O.mem_liftPlaces.1 w.property
  -- the lift is supported away from `w` and `conj w`, which are not level places
  have hk' : (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ supportedOn E (Fin n)
      ({w.val, w.val.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ := by
    refine supportedOn_mono ?_ hks
    intro v hv hvw
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
    have hL := O.columnFixingPlaces_mem_levelPlaces i
    rcases hi with rfl | rfl <;> rcases hvw with h | h
    · exact hwL (h ▸ hL)
    · exact hwL' (h ▸ hL)
    · exact hwL' (by rw [← h, HeightOneSpectrum.conjPlace_conjPlace]; exact hL)
    · exact hwL (by
        rw [← HeightOneSpectrum.conjPlace_conjPlace w.val, ← h,
          HeightOneSpectrum.conjPlace_conjPlace]
        exact hL)
  refine LinearMap.ext fun f ↦ Subtype.ext ?_
  simp only [mul_apply_eq_comp, formAction_apply, LinearMap.smul_apply, Submodule.coe_smul,
    coe_formsSplitHeckeOperator_apply, O.coe_chosenAction_apply hk, map_smul]
  rw [splitHeckeOperator_apply_comm hw hk']

/-- **The action of `ℂ[G_O]` commutes with the Hecke polynomials** `H_w(X)` at every place `w`
off the level. -/
theorem commute_asAlgebraHom_formsHeckePolynomialOperator
    (a : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val))) (w : O.liftPlaces) (X : ℂ) :
    Commute (O.formAction.asAlgebraHom a) (O.formsHeckePolynomialOperator w X) := by
  have hT (j : ℕ) : Commute (O.formAction.asAlgebraHom a) (O.formsSplitHeckeOperator w j) := by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [asAlgebraHom_of]; exact O.commute_formAction_formsSplitHeckeOperator g w j
    | add a b ha hb => rw [map_add]; exact ha.add_left hb
    | smul c a ha => rw [map_smul]; exact ha.smul_left c
  refine LinearMap.ext fun f ↦ ?_
  simp only [mul_apply_eq_comp, formsHeckePolynomialOperator_def, glnHeckePolynomialOperator_apply,
    map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (LinearMap.congr_fun (hT i) f)

/-- The range of the action of any `a ∈ ℂ[G_O]` is stable under the Hecke polynomials at the
places off the level. -/
theorem range_asAlgebraHom_mem_invtSubmodule
    (a : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val))) (w : O.liftPlaces) (X : ℂ) :
    LinearMap.range (O.formAction.asAlgebraHom a) ∈
      Module.End.invtSubmodule (O.formsHeckePolynomialOperator w X) := by
  rintro _ ⟨f, rfl⟩
  exact ⟨O.formsHeckePolynomialOperator w X f,
    LinearMap.congr_fun (O.commute_asAlgebraHom_formsHeckePolynomialOperator a w X).eq f⟩

/-! ### The type projection -/

variable {K : O.chosen → Type*} [∀ w, Field (K w)]
  [∀ w : O.chosen, Algebra (IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E
    w.val)) (K w)]

/-- The **type projection** `e_c` of labels `c = (c_w)` over the residue fields at the chosen
places: the action of the tensor product `⊗_w e_{c_w}` of their label idempotents, for characters
`T_w` of extensions `K_w` of the residue fields. -/
def typeProjection (T : ∀ w, MulChar (K w) ℂ) (c : ∀ w : O.chosen, (𝔽 w.val)[X]) :
    Module.End ℂ O.formsV :=
  O.formAction.asAlgebraHom (HallAlgebra.tupleIdempotent T r c)

/-- **The range of the type projection is stable under the Hecke polynomials** `H_w(X)` at every
split place `w` with `w` and `conj w` off the level places. -/
theorem range_typeProjection_mem_invtSubmodule (T : ∀ w, MulChar (K w) ℂ) (w : O.liftPlaces)
    (X : ℂ) :
    LinearMap.range (O.typeProjection T c) ∈
      Module.End.invtSubmodule (O.formsHeckePolynomialOperator w X) :=
  O.range_asAlgebraHom_mem_invtSubmodule _ w X

variable [∀ w, IsAlgClosed (K w)] {T : ∀ w, MulChar (K w) ℂ}
  (hT : ∀ (w : O.chosen)
    (P : (IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w.val))[X]),
    Irreducible P → P.natDegree ≤ Fintype.card r → Set.InjOn (T w)
      {x | x ^ (Nat.card (IsLocalRing.ResidueField
        (HeightOneSpectrum.adicCompletionIntegers E w.val)) ^ P.natDegree - 1) = 1})
  (c : ∀ w : O.chosen, (IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E
    w.val))[X])

include hT in
/-- The tensor product of the label idempotents is a central idempotent. -/
theorem tupleIdempotent_mem_centralIdempotents :
    HallAlgebra.tupleIdempotent T r c ∈
      centralIdempotents (MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val))) :=
  mem_centralIdempotents.2 ⟨(HallAlgebra.orthogonalIdempotents_tupleIdempotent T hT).idem c,
    Subring.mem_center_iff.2 (Subalgebra.mem_center_iff.1
      (HallAlgebra.tupleIdempotent_mem_center T r c))⟩

include hT in
/-- **The type projection is idempotent.** -/
theorem isIdempotentElem_typeProjection : IsIdempotentElem (O.typeProjection T c) :=
  (mem_centralIdempotents.1 (O.tupleIdempotent_mem_centralIdempotents hT c)).1.map _

include hT in
/-- **The type projection is self-adjoint** for the pairing attached to any invariant form `B`. -/
theorem formsPairing_typeProjection_left (f f' : O.formsV) :
    O.formsPairing hB (O.typeProjection T c f) f' =
      O.formsPairing hB f (O.typeProjection T c f') :=
  O.formsPairing_asAlgebraHom_left hB (O.tupleIdempotent_mem_centralIdempotents hT c) f f'

end DescentPair

end TauCeti.ThetaLift
