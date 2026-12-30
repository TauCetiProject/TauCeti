/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.BigOperators
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.Logic.Equiv.Set
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.ChosenAction
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.ChosenTamePart
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Fock
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.LevelModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.ThetaLift.DescentBlock.Basic
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TameModulus
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.Basic

/-!
# The block datum, Fock datum and theta kernel of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) over a CM field `E` with CM type `Φ`
and Weil data `W`, with source space `W_O` of rank `r` and signs `ε`, definite target `V = I_n`,
chosen places `C`, twist places `Q`, and character `μ` with tame part `ψ` at the level places.

This file assembles the theta-lift datum and kernel of `O`:

* the pair theta kernel `O.pairThetaKernel`, built from the automorphic characters `O.charWAut W`
  and `O.charVAut W` (`DescentPair/Basic.lean`);
* the residue block datum `O.residueBlockDatum` on `n × r` matrices over the residue fields at
  `C` and `Q` (via `TauCeti.ThetaLift.descentBlockDatum`), pulled back to a function
  `O.blockDatumFn` on matrices modulo `O.levelModulus c` (`c ≠ 0`);
* the block datum `O.blockDatum` (`v ⊗ (lift Ψ_bl · vac)` via `TauCeti.WeilData.modDatum`) for
  any Fock vector `v`, and the Fock datum `O.fockDatum` at `v = polyVector (O.fockPoly ξ)`.

The main theorem `TauCeti.ThetaLift.DescentPair.pairWeilRep_ofFinite_blockDatum` computes the
action of an integral pair `(k, k')` whose reduction at the level places satisfies
`k' mod (C ⊕ Q) = diag(k mod C, 1) · j` for `j ∈ O.residueLevelGroup`: it multiplies
`O.blockDatum` by `(∏_{w ∈ C} ψ_w(det(k mod w)))⁻¹ · O.residueLevelGroupChar j`. In particular,
`(1, k')` for `k' ∈ O.levelGroup` acts by `O.levelChar k'`, and `(k, k')` with `k'` lifting
`O.chosenResidueHom (k mod C)` acts by `(∏_{w ∈ C} ψ_w(det(k mod w)))⁻¹`.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.pairThetaKernel`: the pair theta kernel of `O`.
* `TauCeti.ThetaLift.DescentPair.residueBlockDatum`: the block datum on residue matrices at `C`
  and `Q`.
* `TauCeti.ThetaLift.DescentPair.blockDatumFn`: the block datum pulled back modulo
  `O.levelModulus c`.
* `TauCeti.ThetaLift.DescentPair.blockDatum`, `TauCeti.ThetaLift.DescentPair.fockDatum`: the
  block datum and the Fock datum of `O` in `W.spaceOfData`.

## Main results

* `TauCeti.ThetaLift.DescentPair.residueBlockDatum_eq`: explicit formula for `residueBlockDatum`.
* `TauCeti.ThetaLift.DescentPair.residueBlockDatum_inv_mul_mul`: covariance of `residueBlockDatum`
  under the residue action at `C` and `Q`.
* `TauCeti.ThetaLift.DescentPair.blockDatumFn_kronecker_mulVec`: covariance of `blockDatumFn`
  under the Kronecker action modulo `O.levelModulus c`.
* `TauCeti.ThetaLift.DescentPair.pairWeilRep_ofFinite_blockDatum`: covariance of `blockDatum`
  under integral pairs `(k, k')` intertwining `O.chosenResidueHom` modulo `O.residueLevelGroup`.
* `TauCeti.ThetaLift.DescentPair.pairWeilRep_ofFinite_right_blockDatum_of_mem_levelGroup`:
  `(1, k')` for `k' ∈ O.levelGroup` scales `blockDatum` by `O.levelChar k'`.
* `TauCeti.ThetaLift.DescentPair.pairWeilRep_ofFinite_blockDatum_chosenResidueHom`: `(k, k')`
  lifting `diag(k mod C, 1)` scales `blockDatum` by `(∏_{w ∈ C} ψ_w(det(k mod w)))⁻¹`.

## Attribution

Adapted from `New.DescentPair.residueBlockDatum`, `New.DescentPair.blockDatum`,
`New.DescentPair.fockDatum`, `New.DescentPair.pairThetaKernel`,
`New.DescentPair.charV_detFin_eq_prod`, `New.DescentPair.residueBlockDatum_inv_mul_mul` and
`New.DescentPair.omega_blockDatum_eq_smul` in `src/New/UpperBound/Objects/AuxiliaryPair.lean` and
`New.DescentPair.omega_fockDatum_eq_inv_prod_smul` in
`src/New/Determinant/Norms/AdjointThetaLift.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). Here the
residue block datum reuses `TauCeti.ThetaLift.descentBlockDatum` and its covariance
`TauCeti.ThetaLift.descentBlockDatum_inv_mul_mul`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.integralAdelicUnitaryGroup TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {r : Type*}
  [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

local notation "E⁺" => maximalRealSubfield E
local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

/-! ### Pair theta kernel and determinant evaluations -/

/-- The pair theta kernel of `O`, for a lattice-invariant bounded functional `θ` on the space of
data of `Hom(W, V)`. -/
def pairThetaKernel (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7)
    {θ : W.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (O.space.hom (FramedHermitianSpace.standard E (Fin n))).rationalVectors θ) :
    FramedHermitianSpace.ThetaKernel O.space (FramedHermitianSpace.standard E (Fin n))
      (W.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs)) :=
  W.pairThetaKernel (O.charWAut W) (O.charVAut W) h₄ h₇ hθ

/-- Unfolding lemma for `pairThetaKernel`. -/
theorem pairThetaKernel_def (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7)
    {θ : W.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (O.space.hom (FramedHermitianSpace.standard E (Fin n))).rationalVectors θ) :
    O.pairThetaKernel W h₄ h₇ hθ =
      W.pairThetaKernel (O.charWAut W) (O.charVAut W) h₄ h₇ hθ :=
  (rfl)

/-- The representation of `O.pairThetaKernel` is `W.pairWeilRep` for `charWAut` and `charVAut`. -/
@[simp]
theorem pairThetaKernel_omega (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7)
    {θ : W.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (O.space.hom (FramedHermitianSpace.standard E (Fin n))).rationalVectors θ) :
    (O.pairThetaKernel W h₄ h₇ hθ).ω =
      W.pairWeilRep O.signs 1 (O.charWAut W) (O.charVAut W) h₄ h₇ :=
  W.pairThetaKernel_omega (O.charWAut W) (O.charVAut W) h₄ h₇ hθ

/-- The functional of `O.pairThetaKernel` is `θ`. -/
@[simp]
theorem pairThetaKernel_theta (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7)
    {θ : W.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (O.space.hom (FramedHermitianSpace.standard E (Fin n))).rationalVectors θ) :
    (O.pairThetaKernel W h₄ h₇ hθ).θ = θ :=
  W.pairThetaKernel_theta (O.charWAut W) (O.charVAut W) h₄ h₇ hθ

private theorem det_ofFinite_eq_detNormOne {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ)
    (k : finiteAdelicUnitaryGroup E ι) :
    adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k) = detNormOne E ι k :=
  Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite k)

private theorem normOneRestriction_upsilon_det_ofFinite (W : WeilData Φ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ)
    {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ integralAdelicUnitaryGroup E ι) :
    HeckeCharacter.normOneRestriction W.υ
      (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k)) = 1 := by
  rw [det_ofFinite_eq_detNormOne]
  simpa using (W.isSplitting.hasWeightTamePart_normOneRestriction (Q := ∅)).apply_detNormOne
    ⟨k, hk⟩

/-- On determinants of integral finite points of `U(V)`, `O.charWAut` is `1`. -/
theorem coe_charWAut_det_ofFinite (W : WeilData Φ) {k' : finiteAdelicUnitaryGroup E (Fin n)}
    (hk' : k' ∈ integralAdelicUnitaryGroup E (Fin n)) :
    ((O.charWAut W).val (adelicUnitaryGroup.det E 1 (adelicUnitaryGroup.ofFinite E 1 k')) : ℂ) =
      1 := by
  rw [O.coe_charWAut_apply, charW_apply, normOneRestriction_upsilon_det_ofFinite W 1 hk', one_pow,
    Circle.coe_one]

/-- On determinants of integral finite points of `U(W)`, `O.charVAut` is the product of
`O.chosenDetChar` and the tame parts at the twist places applied to the determinants of the
reductions. -/
theorem coe_charVAut_det_ofFinite (W : WeilData Φ) {k : finiteAdelicUnitaryGroup E r}
    (hk : k ∈ integralAdelicUnitaryGroup E r) :
    ((O.charVAut W).val
        (adelicUnitaryGroup.det E O.signs (adelicUnitaryGroup.ofFinite E O.signs k)) : ℂ) =
      (O.chosenDetChar (fun w ↦ residueProj E r w.val ⟨k, hk⟩) : ℂ) *
        ∏ w : O.twist,
          (O.twistTamePart w (GeneralLinearGroup.det (residueProj E r w.val ⟨k, hk⟩)) : ℂ) := by
  rw [O.coe_charVAut_apply, charV_apply, normOneRestriction_upsilon_det_ofFinite W O.signs hk,
    one_pow, mul_one, det_ofFinite_eq_detNormOne]
  have hker : normOneIdelesEquivKer E⁺ E (detNormOne E r k) =
      detNormOne E r k :=
    Subtype.ext (by simp)
  rw [hker, O.hasWeightTamePart.apply_detNormOne ⟨k, hk⟩]
  classical
  rw [Circle.coe_prod, ← Fintype.prod_equiv
    (Equiv.Finset.disjUnionEquiv O.chosen O.twist O.disjoint) _ _ (fun _ ↦ rfl),
    Fintype.prod_sum_type, chosenDetChar_apply, Circle.coe_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [chosenTamePart_def, Equiv.Finset.disjUnionEquiv_inl]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [twistTamePart_def, Equiv.Finset.disjUnionEquiv_inr]

/-! ### The block datum and the Fock datum -/

/-- Splitting `Fin n` into the image of `O.embedding` and its complement, as
`Equiv.ofInjectiveSumCompl`. -/
private def splitEquiv : r ⊕ ↥(Set.range O.embedding)ᶜ ≃ Fin n :=
  Equiv.ofInjectiveSumCompl O.embedding O.embedding.injective

@[simp]
private theorem splitEquiv_inl (a : r) : O.splitEquiv (.inl a) = O.embedding a :=
  Equiv.ofInjectiveSumCompl_apply_inl O.embedding.injective a

@[simp]
private theorem splitEquiv_inr (b : ↥(Set.range O.embedding)ᶜ) :
    O.splitEquiv (.inr b) = b.val :=
  Equiv.ofInjectiveSumCompl_apply_inr O.embedding.injective b

open Classical in
private theorem descentLabel_splitEquiv (x : r ⊕ ↥(Set.range O.embedding)ᶜ) :
    descentLabel (Set.range O.embedding) (O.splitEquiv x) = x.isLeft := by
  rcases x with a | b
  · simp
  · simp only [splitEquiv_inr, Sum.isLeft_inr]
    exact Bool.eq_false_iff.mpr (mt descentLabel_eq_true_iff.mp b.property)

/-- The multiplicative character on `𝔽 w` extending `O.twistTamePart w`. -/
private def twistMulChar (w : O.twist) : MulChar (𝔽 w.val) ℂ :=
  MulChar.ofUnitHom (Circle.toUnits.comp (O.twistTamePart w))

/-- The **residue block datum** of `O`: on families of `n × r` matrices over the residue fields at
the chosen and twist places, zero unless every chosen-place matrix is the inclusion matrix of
`O.embedding`, and then the product over the twist places of `ψ_w(det Y_{w, O.embedding})`. -/
def residueBlockDatum (X : ∀ w : O.chosen, Matrix (Fin n) r (𝔽 w.val))
    (Y : ∀ w : O.twist, Matrix (Fin n) r (𝔽 w.val)) : ℂ :=
  descentBlockDatum O.twistMulChar
    (fun w ↦ (X w).submatrix O.splitEquiv id)
    (fun w ↦ (Y w).submatrix O.splitEquiv id)

/-- Unfolding lemma for `residueBlockDatum` in terms of `descentBlockDatum`. -/
theorem residueBlockDatum_def (X : ∀ w : O.chosen, Matrix (Fin n) r (𝔽 w.val))
    (Y : ∀ w : O.twist, Matrix (Fin n) r (𝔽 w.val)) :
    O.residueBlockDatum X Y =
      descentBlockDatum
        (fun w : O.twist ↦ MulChar.ofUnitHom (Circle.toUnits.comp (O.twistTamePart w)))
        (fun w ↦ (X w).submatrix (Equiv.ofInjectiveSumCompl O.embedding O.embedding.injective) id)
        (fun w ↦ (Y w).submatrix
          (Equiv.ofInjectiveSumCompl O.embedding O.embedding.injective) id) :=
  (rfl)

open Classical in
/-- Explicit formula for `residueBlockDatum`. -/
theorem residueBlockDatum_eq (X : ∀ w : O.chosen, Matrix (Fin n) r (𝔽 w.val))
    (Y : ∀ w : O.twist, Matrix (Fin n) r (𝔽 w.val)) :
    O.residueBlockDatum X Y =
      if ∀ w : O.chosen, X w = (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding
      then ∏ w : O.twist,
        MulChar.ofUnitHom (Circle.toUnits.comp (O.twistTamePart w))
          ((Y w).submatrix O.embedding id).det
      else 0 := by
  rw [residueBlockDatum, descentBlockDatum_def]
  have hcond : (∀ w : O.chosen, (X w).submatrix O.splitEquiv id = Matrix.fromRows 1 0) ↔
      ∀ w : O.chosen, X w = (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding := by
    refine forall_congr' fun w ↦ ?_
    rw [← Matrix.submatrix_one_submatrix_ofInjectiveSumCompl O.embedding.injective]
    exact (Matrix.submatrix_injective O.splitEquiv.surjective Function.surjective_id).eq_iff
  refine if_congr hcond ?_ rfl
  refine Finset.prod_congr rfl fun w _ ↦ congrArg (O.twistMulChar w) (congrArg Matrix.det ?_)
  ext i j
  simp [Matrix.toRows₁]

/-- The **block datum function** on matrices over `Ô / (O.levelModulus c) Ô` (for `c ≠ 0`):
`O.residueBlockDatum` evaluated at the reductions of the matrix at the chosen and twist places. -/
def blockDatumFn (c : ℕ) (hc : c ≠ 0)
    (y : Fin n × r → integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus c).finitePart) :
    ℂ :=
  O.residueBlockDatum
    (fun w : O.chosen ↦
      (Matrix.of (Function.curry y)).map
        (w.val.quotientCompletedIdealResidue E (O.levelModulus_finitePart_le_of_mem_chosen hc w)))
    (fun w : O.twist ↦
      (Matrix.of (Function.curry y)).map
        (w.val.quotientCompletedIdealResidue E (O.levelModulus_finitePart_le_of_mem_twist c w)))

/-- Unfolding lemma for `blockDatumFn`. -/
theorem blockDatumFn_def (c : ℕ) (hc : c ≠ 0)
    (y : Fin n × r → integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus c).finitePart) :
    O.blockDatumFn c hc y = O.residueBlockDatum
      (fun w : O.chosen ↦ (Matrix.of (Function.curry y)).map
        (w.val.quotientCompletedIdealResidue E (O.levelModulus_finitePart_le_of_mem_chosen hc w)))
      (fun w : O.twist ↦ (Matrix.of (Function.curry y)).map
        (w.val.quotientCompletedIdealResidue E (O.levelModulus_finitePart_le_of_mem_twist c w))) :=
  (rfl)

/-- The **block datum** `v ⊗ (lift Ψ_bl · vac)` of `O` modulo `O.levelModulus c` (for `c ≠ 0`),
for a Fock vector `v` in the real coordinates of `Hom(W, V)`. -/
def blockDatum (W : WeilData Φ) [DecidableEq (InfinitePlace E)] (c : ℕ) (hc : c ≠ 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns (1 : Fin n → ℤˣ) O.signs))) :
    W.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) :=
  W.modDatum (O.isConjFree_levelModulus c) (O.blockDatumFn c hc) v

/-- Unfolding lemma for `blockDatum`. -/
theorem blockDatum_def (W : WeilData Φ) [DecidableEq (InfinitePlace E)] (c : ℕ) (hc : c ≠ 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns (1 : Fin n → ℤˣ) O.signs))) :
    O.blockDatum W c hc v = W.modDatum (O.isConjFree_levelModulus c) (O.blockDatumFn c hc) v :=
  (rfl)

/-- `blockDatum` is additive in the Fock vector. -/
theorem blockDatum_add (W : WeilData Φ) [DecidableEq (InfinitePlace E)] (c : ℕ) (hc : c ≠ 0)
    (v v' :
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns (1 : Fin n → ℤˣ) O.signs))) :
    O.blockDatum W c hc (v + v') = O.blockDatum W c hc v + O.blockDatum W c hc v' :=
  W.modDatum_add_right (O.isConjFree_levelModulus c) (O.blockDatumFn c hc) v v'

/-- `blockDatum` is homogeneous in the Fock vector. -/
theorem blockDatum_smul (W : WeilData Φ) [DecidableEq (InfinitePlace E)] (c : ℕ) (hc : c ≠ 0)
    (a : ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns (1 : Fin n → ℤˣ) O.signs))) :
    O.blockDatum W c hc (a • v) = a • O.blockDatum W c hc v :=
  W.modDatum_smul_right (O.isConjFree_levelModulus c) (O.blockDatumFn c hc) a v

/-- `blockDatum` of the zero Fock vector is zero. -/
@[simp]
theorem blockDatum_zero (W : WeilData Φ) [DecidableEq (InfinitePlace E)] (c : ℕ) (hc : c ≠ 0) :
    O.blockDatum W c hc 0 = 0 :=
  W.modDatum_zero_right (O.isConjFree_levelModulus c) (O.blockDatumFn c hc)

open Classical in
/-- The **Fock datum** `v_{P_ξ} ⊗ (lift Ψ_bl · vac)` of `O` for a vector `ξ` of the Weyl
module of weight `c_O`. -/
def fockDatum (W : WeilData Φ) [DecidableEq (InfinitePlace E)] (c : ℕ) (hc : c ≠ 0)
    (ξ : (∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) :
    W.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) :=
  O.blockDatum W c hc
    (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns (1 : Fin n → ℤˣ) O.signs))
      (O.fockPoly ξ))

open Classical in
/-- Unfolding lemma for `fockDatum`. -/
theorem fockDatum_def (W : WeilData Φ) [DecidableEq (InfinitePlace E)] (c : ℕ) (hc : c ≠ 0)
    (ξ : (∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) :
    O.fockDatum W c hc ξ = O.blockDatum W c hc
      (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns (1 : Fin n → ℤˣ) O.signs))
        (O.fockPoly ξ)) :=
  (rfl)

open Classical in
/-- `fockDatum` is additive in `ξ`. -/
theorem fockDatum_add (W : WeilData Φ) [DecidableEq (InfinitePlace E)] (c : ℕ) (hc : c ≠ 0)
    (ξ ξ' : (∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) :
    O.fockDatum W c hc (ξ + ξ') = O.fockDatum W c hc ξ + O.fockDatum W c hc ξ' := by
  simp only [fockDatum_def, map_add, blockDatum_add]

open Classical in
/-- `fockDatum` is homogeneous in `ξ`. -/
theorem fockDatum_smul (W : WeilData Φ) [DecidableEq (InfinitePlace E)] (c : ℕ) (hc : c ≠ 0)
    (a : ℂ) (ξ : (∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) :
    O.fockDatum W c hc (a • ξ) = a • O.fockDatum W c hc ξ := by
  simp only [fockDatum_def, map_smul, blockDatum_smul]

open Classical in
/-- `fockDatum` of zero is zero. -/
@[simp]
theorem fockDatum_zero (W : WeilData Φ) [DecidableEq (InfinitePlace E)] (c : ℕ) (hc : c ≠ 0) :
    O.fockDatum W c hc 0 = 0 := by
  simp only [fockDatum_def, map_zero, blockDatum_zero]

/-! ### Covariance of the block datum -/

open Classical in
/-- The component of `j ∈ O.residueLevelGroup` at a chosen place `w`, read in `GL (Fin n) (𝔽 w)`. -/
private abbrev residueLevelChosen (w : O.chosen) (j : O.residueLevelGroup) :
    GL (Fin n) (𝔽 w.val) :=
  j.val (.inl w)

open Classical in
/-- At a chosen place, `j ∈ O.residueLevelGroup` fixes the inclusion matrix of `O.embedding`. -/
private theorem coe_residueLevelChosen_mul_submatrix_one (w : O.chosen)
    (j : O.residueLevelGroup) :
    (O.residueLevelChosen w j : Matrix (Fin n) (Fin n) (𝔽 w.val)) *
        (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding =
      (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding := by
  have h := (mem_columnFixingResidueSubgroup_iff.mp j.property).1 w
  rw [← columnsFixingSubgroup_submatrix_one O.embedding] at h
  exact mem_columnsFixingSubgroup_iff.mp h

open Classical in
/-- At a twist place, reindexing the twist component `O.residueLevelGroupProj w j` of
`j ∈ O.residueLevelGroup` along `O.splitEquiv.symm` gives a block lower triangular matrix for
`Sum.isLeft`. -/
private def reindexResidueLevelTwist (w : O.twist) (j : O.residueLevelGroup) :
    blockTriangularGroup (𝔽 w.val)
      (Sum.isLeft : r ⊕ ↥(Set.range O.embedding)ᶜ → Bool) :=
  ⟨O.splitEquiv.symm.reindexGL (𝔽 w.val) (O.residueLevelGroupProj w j).val, by
    rw [mem_blockTriangularGroup_iff, Equiv.coe_reindexGL, Equiv.symm_symm]
    have h := (mem_blockTriangularGroup_iff.mp (O.residueLevelGroupProj w j).property).submatrix
      (f := ⇑O.splitEquiv)
    rwa [show descentLabel (Set.range O.embedding) ∘ O.splitEquiv = Sum.isLeft from
      funext O.descentLabel_splitEquiv] at h⟩

open Classical in
/-- The upper-left determinant of `reindexResidueLevelTwist` equals the determinant of the
`true`-diagonal block of `O.residueLevelGroupProj w j`. -/
private theorem det_toBlocks₁₁_reindexResidueLevelTwist (w : O.twist) (j : O.residueLevelGroup) :
    ((O.reindexResidueLevelTwist w j).val.val.toBlocks₁₁).det =
      (GeneralLinearGroup.det (BlockTriangularGroup.diagBlock
        (descentLabel (Set.range O.embedding)) true (O.residueLevelGroupProj w j)) : 𝔽 w.val) := by
  rw [GeneralLinearGroup.val_det_apply, BlockTriangularGroup.coe_diagBlock,
    Matrix.det_toSquareBlock_eq_det_submatrix O.embedding.injective _
      (fun _ ↦ descentLabel_eq_true_iff)]
  congr 1
  ext a c
  simp [reindexResidueLevelTwist, Equiv.coe_reindexGL, Matrix.toBlocks₁₁,
    -coe_residueLevelGroupProj_apply]

open Classical in
/-- At a chosen place `w`, if `k' = diag(k, 1) * j` for `j ∈ O.residueLevelGroup`, then
reindexing `k'` along `O.splitEquiv.symm` intertwines `fromRows 1 0` with `k`. -/
private theorem reindex_chosen_mul_fromRows_one_zero (w : O.chosen)
    (k : GL r (𝔽 w.val)) (k' : GL (Fin n) (𝔽 w.val)) (j : O.residueLevelGroup)
    (hC : k' = O.embedding.extendGL (𝔽 w.val) k * O.residueLevelChosen w j) :
    ((O.splitEquiv.symm.reindexGL (𝔽 w.val) k' : GL _ (𝔽 w.val)) :
        Matrix _ _ (𝔽 w.val)) *
        Matrix.fromRows (1 : Matrix r r (𝔽 w.val))
          (0 : Matrix ↥(Set.range O.embedding)ᶜ r (𝔽 w.val)) =
      Matrix.fromRows (1 : Matrix r r (𝔽 w.val))
          (0 : Matrix ↥(Set.range O.embedding)ᶜ r (𝔽 w.val)) *
        (k : Matrix r r (𝔽 w.val)) := by
  rw [← Matrix.submatrix_one_submatrix_ofInjectiveSumCompl O.embedding.injective,
    Equiv.coe_reindexGL, Equiv.symm_symm]
  have hmul : (k' : Matrix (Fin n) (Fin n) (𝔽 w.val)) *
      (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding =
      (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding *
        (k : Matrix r r (𝔽 w.val)) := by
    rw [hC, Units.val_mul, Matrix.mul_assoc, O.coe_residueLevelChosen_mul_submatrix_one,
      Function.Embedding.coe_extendGL_mul_submatrix_one]
  have hsub := congrArg (fun M : Matrix (Fin n) r (𝔽 w.val) ↦ M.submatrix O.splitEquiv id) hmul
  rw [Matrix.submatrix_mul (e₂ := O.splitEquiv) _ _ _ _ O.splitEquiv.bijective,
    Matrix.submatrix_mul (e₂ := id) _ _ _ _ Function.bijective_id,
    Matrix.submatrix_id_id] at hsub
  exact hsub

open Classical in
/-- Covariance of `residueBlockDatum`: if `k' = diag(k, 1) * j` at the chosen places and `k' = j`
at the twist places for `j ∈ O.residueLevelGroup`, then replacing `(X, Y)` by `(k'⁻¹ X k, k'⁻¹ Y k)`
multiplies `residueBlockDatum` by `O.residueLevelGroupChar j * ∏_{w ∈ Q} ψ_w(det k_w)`. -/
theorem residueBlockDatum_inv_mul_mul
    (kC : ∀ w : O.chosen, GL r (𝔽 w.val)) (kT : ∀ w : O.twist, GL r (𝔽 w.val))
    (k'C : ∀ w : O.chosen, GL (Fin n) (𝔽 w.val)) (k'T : ∀ w : O.twist, GL (Fin n) (𝔽 w.val))
    (j : O.residueLevelGroup)
    (hC : ∀ w : O.chosen, k'C w = O.chosenResidueHom kC (.inl w) * j.val (.inl w))
    (hT : ∀ w : O.twist, k'T w = j.val (.inr w))
    (X : ∀ w : O.chosen, Matrix (Fin n) r (𝔽 w.val))
    (Y : ∀ w : O.twist, Matrix (Fin n) r (𝔽 w.val)) :
    O.residueBlockDatum
        (fun w ↦ (↑(k'C w)⁻¹ : Matrix (Fin n) (Fin n) (𝔽 w.val)) * X w * (kC w : Matrix r r _))
        (fun w ↦ (↑(k'T w)⁻¹ : Matrix (Fin n) (Fin n) (𝔽 w.val)) * Y w * (kT w : Matrix r r _)) =
      O.residueLevelGroupChar j *
        (∏ w : O.twist, (O.twistTamePart w (GeneralLinearGroup.det (kT w)) : ℂ)) *
        O.residueBlockDatum X Y := by
  let h : ∀ w : O.chosen, GL (r ⊕ ↥(Set.range O.embedding)ᶜ) (𝔽 w.val) :=
    fun w ↦ O.splitEquiv.symm.reindexGL (𝔽 w.val) (k'C w)
  have hsub {R : Type} [CommRing R] (g : GL (Fin n) R) (M : Matrix (Fin n) r R) (a : GL r R) :
      ((↑g⁻¹ : Matrix (Fin n) (Fin n) R) * M * (a : Matrix r r R)).submatrix O.splitEquiv id =
      (↑(O.splitEquiv.symm.reindexGL R g)⁻¹ : Matrix _ _ R) *
        M.submatrix O.splitEquiv id * (a : Matrix r r R) := by
    rw [Matrix.submatrix_mul (e₂ := id) _ _ _ _ Function.bijective_id,
      Matrix.submatrix_mul (e₂ := O.splitEquiv) _ _ _ _ O.splitEquiv.bijective]
    simp [← map_inv, Equiv.coe_reindexGL]
  have hcov := descentBlockDatum_inv_mul_mul O.twistMulChar
    (fun w ↦ (X w).submatrix O.splitEquiv id) (fun w ↦ (Y w).submatrix O.splitEquiv id)
    kC h (fun w ↦ O.reindex_chosen_mul_fromRows_one_zero w (kC w) (k'C w) j
      ((hC w).trans (congrArg (· * j.val (.inl w)) (chosenResidueHom_apply_inl O kC w))))
    (fun w ↦ (kT w : Matrix r r (𝔽 w.val))) (fun w ↦ O.reindexResidueLevelTwist w j)
  rw [residueBlockDatum]
  have hL : (fun w ↦ ((↑(k'C w)⁻¹ : Matrix (Fin n) (Fin n) (𝔽 w.val)) * X w *
      (kC w : Matrix r r (𝔽 w.val))).submatrix O.splitEquiv id) =
      fun w ↦ (↑(h w)⁻¹ : Matrix _ _ (𝔽 w.val)) * (X w).submatrix O.splitEquiv id *
        (kC w : Matrix r r (𝔽 w.val)) :=
    funext fun w ↦ hsub (k'C w) (X w) (kC w)
  have hR : (fun w ↦ ((↑(k'T w)⁻¹ : Matrix (Fin n) (Fin n) (𝔽 w.val)) * Y w *
      (kT w : Matrix r r (𝔽 w.val))).submatrix O.splitEquiv id) =
      fun w ↦ ((O.reindexResidueLevelTwist w j).val⁻¹).val * (Y w).submatrix O.splitEquiv id *
        (kT w : Matrix r r (𝔽 w.val)) :=
    funext fun w ↦ (hsub (k'T w) (Y w) (kT w)).trans (by simp [reindexResidueLevelTwist, hT w])
  rw [hL, hR, hcov, residueBlockDatum]
  congr 1
  rw [mul_comm (O.residueLevelGroupChar j)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [twistMulChar, ← GeneralLinearGroup.val_det_apply, MulChar.ofUnitHom_coe]
    simp [Circle.toUnits_apply]
  · rw [descentBlockCharacter_apply, residueLevelGroupChar_apply]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [residueLevelChar_apply, O.det_toBlocks₁₁_reindexResidueLevelTwist, twistMulChar,
      MulChar.inv_apply, Ring.inverse_unit, MulChar.ofUnitHom_coe]
    simp [Circle.toUnits_apply]

open Classical in
/-- Covariance of `blockDatumFn` under the Kronecker action modulo `O.levelModulus c`: if
`k' mod (C ⊕ Q) = O.chosenResidueHom (k mod C) · j` for `j ∈ O.residueLevelGroup`, then
`([k']⁻¹ ⊗ [k]ᵀ) *ᵥ y` scales `O.blockDatumFn c hc y` by
`O.residueLevelGroupChar j * ∏_{w ∈ Q} ψ_w(det(k mod w))`. -/
theorem blockDatumFn_kronecker_mulVec {c : ℕ} (hc : c ≠ 0)
    (k : integralAdelicUnitaryGroup E r) (k' : integralAdelicUnitaryGroup E (Fin n))
    (j : O.residueLevelGroup)
    (hred : residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) k' =
      O.chosenResidueHom (fun w ↦ residueProj E r w.val k) * j.val)
    (y : Fin n × r → integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus c).finitePart) :
    O.blockDatumFn c hc
        ((((integralAdelicUnitaryReduction E (Fin n) (O.levelModulus c).finitePart k')⁻¹ :
              GL (Fin n) _) : Matrix (Fin n) (Fin n) _) ⊗ₖ
            ((integralAdelicUnitaryReduction E r (O.levelModulus c).finitePart k : GL r _) :
              Matrix r r _)ᵀ *ᵥ y) =
      (O.residueLevelGroupChar j *
        ∏ w : O.twist,
          (O.twistTamePart w (GeneralLinearGroup.det (residueProj E r w.val k)) : ℂ)) *
        O.blockDatumFn c hc y := by
  have hC (w : O.chosen) : residueProj E (Fin n) w.val k' =
      O.chosenResidueHom (fun w ↦ residueProj E r w.val k) (.inl w) * j.val (.inl w) := by
    have := congrFun hred (.inl w)
    rw [residuePi_apply, Pi.mul_apply] at this
    -- `columnFixingPlaces_inl` holds definitionally (`rfl`) and cannot be rewritten in the
    -- dependent `GL` type.
    exact this
  have hT (w : O.twist) : residueProj E (Fin n) w.val k' = j.val (.inr w) := by
    have := congrFun hred (.inr w)
    rw [residuePi_apply, Pi.mul_apply, chosenResidueHom_apply_inr, one_mul] at this
    -- `columnFixingPlaces_inr` holds definitionally (`rfl`) and cannot be rewritten in the
    -- dependent `GL` type.
    exact this
  simp only [blockDatumFn, map_quotientCompletedIdealResidue_kronecker_mulVec]
  exact O.residueBlockDatum_inv_mul_mul _ _ _ _ j hC hT _ _

open Classical in
/-- **Covariance of the block datum.** Let `k ∈ K₀(r)` and `k' ∈ K₀(Fin n)` be integral points
whose reductions at the level places satisfy
`k' mod (C ⊕ Q) = O.chosenResidueHom (k mod C) · j` for `j ∈ O.residueLevelGroup`. Then the pair
`(k, k')` multiplies `O.blockDatum W c hc v` by
`(O.chosenDetChar (k mod C))⁻¹ · O.residueLevelGroupChar j`. -/
theorem pairWeilRep_ofFinite_blockDatum (W : WeilData Φ) [DecidableEq (InfinitePlace E)]
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {c : ℕ} (hc : c ≠ 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns (1 : Fin n → ℤˣ) O.signs)))
    {k : finiteAdelicUnitaryGroup E r} (hk : k ∈ integralAdelicUnitaryGroup E r)
    {k' : finiteAdelicUnitaryGroup E (Fin n)} (hk' : k' ∈ integralAdelicUnitaryGroup E (Fin n))
    (j : O.residueLevelGroup)
    (hred : residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) ⟨k', hk'⟩ =
      O.chosenResidueHom (fun w ↦ residueProj E r w.val ⟨k, hk⟩) * j.val) :
    W.pairWeilRep O.signs 1 (O.charWAut W) (O.charVAut W) h₄ h₇
        (adelicUnitaryGroup.ofFinite E O.signs k, adelicUnitaryGroup.ofFinite E 1 k')
        (O.blockDatum W c hc v) =
      ((O.chosenDetChar (fun w ↦ residueProj E r w.val ⟨k, hk⟩) : ℂ)⁻¹ *
          O.residueLevelGroupChar j) • O.blockDatum W c hc v := by
  rw [blockDatum_def,
    W.pairWeilRep_ofFinite_modDatum (O.charWAut W) (O.charVAut W) h₄ h₇
      (O.isConjFree_levelModulus c) hk hk' (O.blockDatumFn c hc) v]
  have hfn : (fun y ↦ O.blockDatumFn c hc
      ((((integralAdelicUnitaryReduction E (Fin n) (O.levelModulus c).finitePart ⟨k', hk'⟩)⁻¹ :
            GL (Fin n) _) : Matrix (Fin n) (Fin n) _) ⊗ₖ
          ((integralAdelicUnitaryReduction E r (O.levelModulus c).finitePart ⟨k, hk⟩ : GL r _) :
            Matrix r r _)ᵀ *ᵥ y)) =
      (O.residueLevelGroupChar j *
        ∏ w : O.twist,
          (O.twistTamePart w (GeneralLinearGroup.det (residueProj E r w.val ⟨k, hk⟩)) : ℂ)) •
      O.blockDatumFn c hc :=
    funext fun y ↦ O.blockDatumFn_kronecker_mulVec hc ⟨k, hk⟩ ⟨k', hk'⟩ j hred y
  rw [hfn, W.modDatum_smul_left, smul_smul]
  congr 1
  rw [WeilData.pairCharacter_apply, Units.val_mul, Units.val_inv_eq_inv_val,
    O.coe_charWAut_det_ofFinite W hk', O.coe_charVAut_det_ofFinite W hk, one_mul, mul_inv]
  have hne : (∏ w : O.twist,
      (O.twistTamePart w (GeneralLinearGroup.det (residueProj E r w.val ⟨k, hk⟩)) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ Circle.coe_ne_zero _
  field_simp [hne]

/-- Elements of `O.levelGroup` act on `O.blockDatum` on the right by `O.levelChar`. -/
theorem pairWeilRep_ofFinite_right_blockDatum_of_mem_levelGroup (W : WeilData Φ)
    [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {c : ℕ} (hc : c ≠ 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns (1 : Fin n → ℤˣ) O.signs)))
    (k' : O.levelGroup) :
    W.pairWeilRep O.signs 1 (O.charWAut W) (O.charVAut W) h₄ h₇
        (1, adelicUnitaryGroup.ofFinite E 1 k'.val) (O.blockDatum W c hc v) =
      O.levelChar k' • O.blockDatum W c hc v := by
  rcases k' with ⟨k', hk'⟩
  have hmem : k' ∈ O.levelGroup := hk'
  rw [O.levelGroup_eq_residueLevel, mem_residueLevel_iff] at hmem
  obtain ⟨hk'₀, hj⟩ := hmem
  have h1 : (⟨1, one_mem _⟩ : integralAdelicUnitaryGroup E r) = 1 := rfl
  have h := O.pairWeilRep_ofFinite_blockDatum W h₄ h₇ hc v (one_mem _) hk'₀ ⟨_, hj⟩ (by
    have hfun : (fun w : O.chosen ↦ residueProj E r w.val ⟨1, one_mem _⟩) = 1 :=
      funext fun w ↦ by rw [h1, map_one]; rfl
    rw [hfun, map_one, one_mul])
  rw [O.levelChar_eq_residueLevelGroupChar ⟨k', hk'₀⟩ hk' hj]
  simpa [h1] using h

/-- An integral pair `(k, k')` with `k'` reducing to `O.chosenResidueHom (k mod C)` scales
`O.blockDatum` by `(O.chosenDetChar (k mod C))⁻¹`. -/
theorem pairWeilRep_ofFinite_blockDatum_chosenResidueHom (W : WeilData Φ)
    [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {c : ℕ} (hc : c ≠ 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns (1 : Fin n → ℤˣ) O.signs)))
    {k : finiteAdelicUnitaryGroup E r} (hk : k ∈ integralAdelicUnitaryGroup E r)
    {k' : finiteAdelicUnitaryGroup E (Fin n)} (hk' : k' ∈ integralAdelicUnitaryGroup E (Fin n))
    (hred : residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) ⟨k', hk'⟩ =
      O.chosenResidueHom (fun w ↦ residueProj E r w.val ⟨k, hk⟩)) :
    W.pairWeilRep O.signs 1 (O.charWAut W) (O.charVAut W) h₄ h₇
        (adelicUnitaryGroup.ofFinite E O.signs k, adelicUnitaryGroup.ofFinite E 1 k')
        (O.blockDatum W c hc v) =
      (O.chosenDetChar (fun w ↦ residueProj E r w.val ⟨k, hk⟩) : ℂ)⁻¹ •
        O.blockDatum W c hc v := by
  simpa using O.pairWeilRep_ofFinite_blockDatum W h₄ h₇ hc v hk hk' 1 (by simpa using hred)

end TauCeti.ThetaLift.DescentPair
