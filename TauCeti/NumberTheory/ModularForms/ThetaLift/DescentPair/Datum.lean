/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.ChosenAction
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Fock
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.LevelModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.ThetaLift.DescentBlock.Basic
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TameModulus
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.Basic

/-!
# The block datum, Fock datum and theta kernel of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) over a CM field `E` with CM type `Φ`
and Weil data `W`, with source space `W_O` of rank `r` and signs `ε`, definite target `V = I_n`,
chosen places `C`, twist places `Q`, and character `μ` with tame part `ψ` at the level places.

This file assembles the theta-lift datum and kernel of `O`:

* the automorphic characters `O.charWAut W` and `O.charVAut W` of `U(1)` (`ν_W = υ^{r₋}` and
  `ν_V = μ υ^{⌊n/2⌋}`, read in `normOneAutomorphicCharacters E`), together with the pair theta
  kernel `O.pairThetaKernel`;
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

* `TauCeti.ThetaLift.DescentPair.charWAut`, `TauCeti.ThetaLift.DescentPair.charVAut`: the
  characters `ν_W` and `ν_V` as automorphic characters of `U(1)`.
* `TauCeti.ThetaLift.DescentPair.pairThetaKernel`: the pair theta kernel of `O`.
* `TauCeti.ThetaLift.DescentPair.residueBlockDatum`: the block datum on residue matrices at `C`
  and `Q`.
* `TauCeti.ThetaLift.DescentPair.blockDatumFn`: the block datum pulled back modulo
  `O.levelModulus c`.
* `TauCeti.ThetaLift.DescentPair.blockDatum`, `TauCeti.ThetaLift.DescentPair.fockDatum`: the
  block datum and the Fock datum of `O` in `W.spaceOfData`.

## Main results

* `TauCeti.ThetaLift.DescentPair.residueBlockDatum_eq`: explicit formula for `residueBlockDatum`.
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

/-! ### Automorphic characters and pair theta kernel -/

/-- The character `ν_W = υ^{r₋}` of `W`, read as an automorphic character of `U(1)`. -/
def charWAut (W : WeilData Φ) : normOneAutomorphicCharacters E :=
  W.υ.normOneAutomorphicRestriction ^ O.negCount

/-- `charWAut` agrees with `O.charW W` as a complex-valued function on `normOneIdeles`. -/
@[simp]
theorem coe_charWAut_apply (W : WeilData Φ) (x : normOneIdeles E⁺ E) :
    ((O.charWAut W).val x : ℂ) = O.charW W x := by
  simp [charWAut, HeckeCharacter.normOneAutomorphicRestriction_apply]

/-- The character `ν_V = μ υ^{⌊n/2⌋}` of `V`, read as an automorphic character of `U(1)`. -/
def charVAut (W : WeilData Φ) : normOneAutomorphicCharacters E :=
  circleNormOneAutomorphicCharacter
      (O.character.comp (normOneIdelesEquivKer E⁺ E).toContinuousMonoidHom)
      (fun x hx ↦ show (O.character.comp (normOneIdelesEquivKer E⁺ E).toContinuousMonoidHom) x = 1
        from O.apply_principal (normOneIdelesEquivKer E⁺ E x) (by simpa using hx)) *
    W.υ.normOneAutomorphicRestriction ^ (n / 2)

/-- `charVAut` agrees with `O.charV W` as a complex-valued function on `normOneIdeles`. -/
@[simp]
theorem coe_charVAut_apply (W : WeilData Φ) (x : normOneIdeles E⁺ E) :
    ((O.charVAut W).val x : ℂ) = O.charV W x := by
  rw [charVAut, Subgroup.coe_mul, _root_.mul_apply, Units.val_mul,
    coe_circleNormOneAutomorphicCharacter_apply, Subgroup.coe_pow, _root_.pow_apply,
    Units.val_pow_eq_pow_val, HeckeCharacter.normOneAutomorphicRestriction_apply]
  simp [charV_apply]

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

/-- On determinants of integral finite points of `U(V)`, `O.charWAut` is `1`. -/
theorem coe_charWAut_det_ofFinite (W : WeilData Φ) {k' : finiteAdelicUnitaryGroup E (Fin n)}
    (hk' : k' ∈ integralAdelicUnitaryGroup E (Fin n)) :
    ((O.charWAut W).val (adelicUnitaryGroup.det E 1 (adelicUnitaryGroup.ofFinite E 1 k')) : ℂ) =
      1 := by
  have hdet : adelicUnitaryGroup.det E 1 (adelicUnitaryGroup.ofFinite E 1 k') =
      detNormOne E (Fin n) k' :=
    Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite k')
  rw [hdet, charWAut, Subgroup.coe_pow, _root_.pow_apply,
    W.isSplitting.normOneAutomorphicRestriction_detNormOne hk', one_pow, Units.val_one]

/-- On determinants of integral finite points of `U(W)`, `O.charVAut` is the product of the tame
parts at the chosen and twist places applied to the determinants of the reductions. -/
theorem coe_charVAut_det_ofFinite (W : WeilData Φ) {k : finiteAdelicUnitaryGroup E r}
    (hk : k ∈ integralAdelicUnitaryGroup E r) :
    ((O.charVAut W).val
        (adelicUnitaryGroup.det E O.signs (adelicUnitaryGroup.ofFinite E O.signs k)) : ℂ) =
      (∏ w : O.chosen,
          (O.chosenTamePart w (GeneralLinearGroup.det (residueProj E r w.val ⟨k, hk⟩)) : ℂ)) *
        ∏ w : O.twist,
          (O.twistTamePart w (GeneralLinearGroup.det (residueProj E r w.val ⟨k, hk⟩)) : ℂ) := by
  have hdet : adelicUnitaryGroup.det E O.signs (adelicUnitaryGroup.ofFinite E O.signs k) =
      detNormOne E r k :=
    Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite k)
  have hυ : HeckeCharacter.normOneRestriction W.υ (detNormOne E r k) = 1 := by
    have h := W.isSplitting.normOneAutomorphicRestriction_detNormOne hk
    rw [HeckeCharacter.normOneAutomorphicRestriction_apply] at h
    exact Subtype.ext (by simpa [Circle.toUnits_apply] using congrArg Units.val h)
  rw [hdet, O.coe_charVAut_apply, charV_apply, hυ, one_pow, mul_one]
  have hker : normOneIdelesEquivKer E⁺ E (detNormOne E r k) =
      detNormOne E r k :=
    Subtype.ext (by simp)
  rw [hker, O.hasWeightTamePart.apply_detNormOne ⟨k, hk⟩]
  refine (Circle.coeHom_apply _).symm.trans ((map_prod Circle.coeHom _ _).trans ?_)
  have hprod : ∏ v : O.chosen.disjUnion O.twist O.disjoint,
      Circle.coeHom (O.tamePart v (GeneralLinearGroup.det (residueProj E r v.val ⟨k, hk⟩))) =
      ∏ v : O.chosen.disjUnion O.twist O.disjoint,
        (O.tamePart v (GeneralLinearGroup.det (residueProj E r v.val ⟨k, hk⟩)) : ℂ) :=
    Finset.prod_congr rfl fun _ _ ↦ Circle.coeHom_apply _
  rw [hprod]
  let e : O.chosen ⊕ O.twist ≃ O.chosen.disjUnion O.twist O.disjoint :=
    Equiv.ofBijective
      (Sum.elim (fun w ↦ ⟨w.val, Finset.mem_disjUnion.mpr (.inl w.property)⟩)
        (fun w ↦ ⟨w.val, Finset.mem_disjUnion.mpr (.inr w.property)⟩))
      ⟨fun a b h ↦ by
          rcases a with a | a <;> rcases b with b | b
          · exact congrArg Sum.inl (Subtype.ext (by simpa using congrArg Subtype.val h))
          · exact (Finset.disjoint_left.mp O.disjoint a.property
              ((by simpa using congrArg Subtype.val h : a.val = b.val) ▸ b.property)).elim
          · exact (Finset.disjoint_right.mp O.disjoint a.property
              ((by simpa using congrArg Subtype.val h : a.val = b.val) ▸ b.property)).elim
          · exact congrArg Sum.inr (Subtype.ext (by simpa using congrArg Subtype.val h)),
        fun ⟨v, hv⟩ ↦ by
          rcases Finset.mem_disjUnion.mp hv with h | h
          · exact ⟨.inl ⟨v, h⟩, rfl⟩
          · exact ⟨.inr ⟨v, h⟩, rfl⟩⟩
  rw [← Fintype.prod_equiv e _ _ (fun _ ↦ rfl), Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [chosenTamePart_def]
    rfl
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [twistTamePart_def]
    rfl

/-! ### The block datum and the Fock datum -/

open Classical in
/-- Splitting `Fin n` into the image of `O.embedding` and its complement. -/
private def splitEquiv : r ⊕ {i : Fin n // i ∉ Set.range O.embedding} ≃ Fin n :=
  ((Equiv.ofInjective O.embedding O.embedding.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range O.embedding))

@[simp]
private theorem splitEquiv_inl (a : r) : O.splitEquiv (.inl a) = O.embedding a := by
  simp [splitEquiv]

@[simp]
private theorem splitEquiv_inr (b : {i : Fin n // i ∉ Set.range O.embedding}) :
    O.splitEquiv (.inr b) = b.val := by
  simp [splitEquiv]

open Classical in
private theorem descentLabel_splitEquiv (x : r ⊕ {i : Fin n // i ∉ Set.range O.embedding}) :
    descentLabel (Set.range O.embedding) (O.splitEquiv x) = x.isLeft := by
  rcases x with a | b
  · simp
  · simp only [splitEquiv_inr, Sum.isLeft_inr]
    exact Bool.eq_false_iff.mpr (mt descentLabel_eq_true_iff.mp b.property)

private theorem submatrix_one_submatrix_splitEquiv (R : Type*) [Zero R] [One R] :
    ((1 : Matrix (Fin n) (Fin n) R).submatrix id O.embedding).submatrix O.splitEquiv id =
      Matrix.fromRows (1 : Matrix r r R) 0 := by
  ext (a | b) j
  · simp [Matrix.one_apply, O.embedding.injective.eq_iff]
  · simp [ne_of_mem_of_not_mem (Set.mem_range_self j) b.property |>.symm]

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
    rw [← O.submatrix_one_submatrix_splitEquiv (𝔽 w.val)]
    exact ⟨fun h ↦ by
        ext i j
        have := congrFun (congrFun h (O.splitEquiv.symm i)) j
        simpa using this,
      fun h ↦ by rw [h]⟩
  refine if_congr hcond ?_ rfl
  refine Finset.prod_congr rfl fun w _ ↦ congrArg (O.twistMulChar w) (congrArg Matrix.det ?_)
  ext i j
  simp [Matrix.toRows₁]

/-- Every chosen place divides `(O.levelModulus c).finitePart` when `c ≠ 0`. -/
theorem levelModulus_finitePart_le_of_mem_chosen {c : ℕ} (hc : c ≠ 0) (w : O.chosen) :
    (O.levelModulus c).finitePart ≤ w.val.asIdeal := by
  rw [finitePart_levelModulus, ← Ideal.dvd_iff_le]
  exact dvd_mul_of_dvd_left (dvd_pow (Finset.dvd_prod_of_mem _ w.property) hc) _

/-- Every twist place divides `(O.levelModulus c).finitePart`. -/
theorem levelModulus_finitePart_le_of_mem_twist (c : ℕ) (w : O.twist) :
    (O.levelModulus c).finitePart ≤ w.val.asIdeal := by
  rw [finitePart_levelModulus, ← Ideal.dvd_iff_le]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ w.property) _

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

open Classical in
/-- The **Fock datum** `v_{P_ξ} ⊗ (lift Ψ_bl · vac)` of `O` for a weight vector `ξ` of the Weyl
module of `c_O`. -/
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

/-! ### Covariance of the block datum -/

open Classical in
/-- The component of `j ∈ O.residueLevelGroup` at a chosen place `w`, read in `GL (Fin n) (𝔽 w)`. -/
private abbrev residueLevelChosen (w : O.chosen) (j : O.residueLevelGroup) :
    GL (Fin n) (𝔽 w.val) :=
  j.val (.inl w)

open Classical in
/-- The component of `j ∈ O.residueLevelGroup` at a twist place `w`, read in `GL (Fin n) (𝔽 w)`. -/
private abbrev residueLevelTwist (w : O.twist) (j : O.residueLevelGroup) :
    GL (Fin n) (𝔽 w.val) :=
  j.val (.inr w)

open Classical in
/-- At a chosen place, `j ∈ O.residueLevelGroup` fixes the inclusion matrix of `O.embedding`. -/
private theorem coe_residueLevelChosen_mul_submatrix_one (w : O.chosen)
    (j : O.residueLevelGroup) :
    (O.residueLevelChosen w j : Matrix (Fin n) (Fin n) (𝔽 w.val)) *
        (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding =
      (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding := by
  ext i a
  have hcol := (mem_columnRowFixingSubgroup_iff.mp
    ((mem_columnFixingResidueSubgroup_iff.mp j.property).1 w)).1
    (O.embedding a) (Set.mem_range_self a)
  rw [Matrix.mul_apply, Finset.sum_eq_single (O.embedding a)]
  · rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, id_eq, Matrix.one_apply_eq, mul_one]
    exact hcol i
  · intro x _ hx
    rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hx, mul_zero]
  · intro hx
    exact (hx (Finset.mem_univ _)).elim

open Classical in
/-- At a twist place, reindexing `j ∈ O.residueLevelGroup` along `O.splitEquiv.symm` gives a block
lower triangular matrix for `Sum.isLeft`. -/
private def reindexResidueLevelTwist (w : O.twist) (j : O.residueLevelGroup) :
    blockTriangularGroup (𝔽 w.val)
      (Sum.isLeft : r ⊕ {i : Fin n // i ∉ Set.range O.embedding} → Bool) :=
  ⟨GeneralLinearGroup.reindex (𝔽 w.val) O.splitEquiv.symm (O.residueLevelTwist w j), by
    rw [mem_blockTriangularGroup_iff]
    intro x y hxy
    have hjb : O.residueLevelTwist w j ∈
        blockTriangularGroup (𝔽 w.val) (descentLabel (Set.range O.embedding)) :=
      (mem_columnFixingResidueSubgroup_iff.mp j.property).2 w
    have hmem := (mem_blockTriangularGroup_iff.mp hjb)
      (i := O.splitEquiv x) (j := O.splitEquiv y) (by simpa [descentLabel_splitEquiv] using hxy)
    simpa [GeneralLinearGroup.reindex] using hmem⟩

open Classical in
/-- The upper-left determinant of `reindexResidueLevelTwist` equals the determinant of the
`true`-diagonal block of `O.residueLevelGroupProj w j`. -/
private theorem det_toBlocks₁₁_reindexResidueLevelTwist (w : O.twist) (j : O.residueLevelGroup) :
    ((O.reindexResidueLevelTwist w j).val.val.toBlocks₁₁).det =
      (GeneralLinearGroup.det (BlockTriangularGroup.diagBlock
        (descentLabel (Set.range O.embedding)) true (O.residueLevelGroupProj w j)) : 𝔽 w.val) := by
  rw [GeneralLinearGroup.val_det_apply]
  let e : r ≃ {i : Fin n // descentLabel (Set.range O.embedding) i = true} :=
    (Equiv.ofInjective O.embedding O.embedding.injective).trans
      (Equiv.subtypeEquivRight fun _ ↦ descentLabel_eq_true_iff.symm)
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext a c
  have harg (x : {i : Fin n // descentLabel (Set.range O.embedding) i = true}) :
      O.embedding ((Equiv.ofInjective O.embedding O.embedding.injective).symm
        ((Equiv.subtypeEquivRight fun _ ↦ descentLabel_eq_true_iff.symm).symm x)) = x.val :=
    congrArg Subtype.val ((Equiv.ofInjective O.embedding O.embedding.injective).apply_symm_apply
      ((Equiv.subtypeEquivRight fun _ ↦ descentLabel_eq_true_iff.symm).symm x))
  simp [reindexResidueLevelTwist, e, GeneralLinearGroup.reindex, Matrix.toBlocks₁₁, harg]

open Classical in
/-- Covariance of `residueBlockDatum`: if `k' = diag(k, 1) * j` at the chosen places and `k' = j`
at the twist places for `j ∈ O.residueLevelGroup`, then replacing `(X, Y)` by `(k'⁻¹ X k, k'⁻¹ Y k)`
multiplies `residueBlockDatum` by `O.residueLevelGroupChar j * ∏_{w ∈ Q} ψ_w(det k_w)`. -/
private theorem residueBlockDatum_inv_mul_mul
    (kC : ∀ w : O.chosen, GL r (𝔽 w.val)) (kT : ∀ w : O.twist, GL r (𝔽 w.val))
    (k'C : ∀ w : O.chosen, GL (Fin n) (𝔽 w.val)) (k'T : ∀ w : O.twist, GL (Fin n) (𝔽 w.val))
    (j : O.residueLevelGroup)
    (hC : ∀ w : O.chosen, k'C w = O.embedding.extendGL (𝔽 w.val) (kC w) * O.residueLevelChosen w j)
    (hT : ∀ w : O.twist, k'T w = O.residueLevelTwist w j)
    (X : ∀ w : O.chosen, Matrix (Fin n) r (𝔽 w.val))
    (Y : ∀ w : O.twist, Matrix (Fin n) r (𝔽 w.val)) :
    O.residueBlockDatum
        (fun w ↦ (↑(k'C w)⁻¹ : Matrix (Fin n) (Fin n) (𝔽 w.val)) * X w * (kC w : Matrix r r _))
        (fun w ↦ (↑(k'T w)⁻¹ : Matrix (Fin n) (Fin n) (𝔽 w.val)) * Y w * (kT w : Matrix r r _)) =
      O.residueLevelGroupChar j *
        (∏ w : O.twist, (O.twistTamePart w (GeneralLinearGroup.det (kT w)) : ℂ)) *
        O.residueBlockDatum X Y := by
  let h : ∀ w : O.chosen, GL (r ⊕ {i : Fin n // i ∉ Set.range O.embedding}) (𝔽 w.val) :=
    fun w ↦ GeneralLinearGroup.reindex (𝔽 w.val) O.splitEquiv.symm (k'C w)
  have hhg (w : O.chosen) :
      (h w : Matrix _ _ (𝔽 w.val)) *
          (Matrix.fromRows (1 : Matrix r r (𝔽 w.val))
            (0 : Matrix {i : Fin n // i ∉ Set.range O.embedding} r (𝔽 w.val))) =
        Matrix.fromRows (1 : Matrix r r (𝔽 w.val))
            (0 : Matrix {i : Fin n // i ∉ Set.range O.embedding} r (𝔽 w.val)) *
          (kC w : Matrix r r (𝔽 w.val)) := by
    rw [← O.submatrix_one_submatrix_splitEquiv (𝔽 w.val)]
    have hmul : (k'C w : Matrix (Fin n) (Fin n) (𝔽 w.val)) *
        (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding =
        (1 : Matrix (Fin n) (Fin n) (𝔽 w.val)).submatrix id O.embedding *
          (kC w : Matrix r r (𝔽 w.val)) := by
      rw [hC w, Units.val_mul, Matrix.mul_assoc, O.coe_residueLevelChosen_mul_submatrix_one,
        Function.Embedding.coe_extendGL_mul_submatrix_one]
    have hsub := congrArg (fun M : Matrix (Fin n) r (𝔽 w.val) ↦ M.submatrix O.splitEquiv id) hmul
    rw [Matrix.submatrix_mul (e₂ := O.splitEquiv) _ _ _ _ O.splitEquiv.bijective,
      Matrix.submatrix_mul (e₂ := id) _ _ _ _ Function.bijective_id] at hsub
    simpa [h, GeneralLinearGroup.reindex] using hsub
  have hsub {R : Type} [CommRing R] (g : GL (Fin n) R) (M : Matrix (Fin n) r R) (a : GL r R) :
      ((↑g⁻¹ : Matrix (Fin n) (Fin n) R) * M * (a : Matrix r r R)).submatrix O.splitEquiv id =
      (↑(GeneralLinearGroup.reindex R O.splitEquiv.symm g)⁻¹ : Matrix _ _ R) *
        M.submatrix O.splitEquiv id * (a : Matrix r r R) := by
    rw [Matrix.submatrix_mul (e₂ := id) _ _ _ _ Function.bijective_id,
      Matrix.submatrix_mul (e₂ := O.splitEquiv) _ _ _ _ O.splitEquiv.bijective]
    simp [GeneralLinearGroup.reindex]
  have hcov := descentBlockDatum_inv_mul_mul O.twistMulChar
    (fun w ↦ (X w).submatrix O.splitEquiv id) (fun w ↦ (Y w).submatrix O.splitEquiv id)
    kC h hhg (fun w ↦ (kT w : Matrix r r (𝔽 w.val))) (fun w ↦ O.reindexResidueLevelTwist w j)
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

/-- Reducing the Kronecker action `([k']⁻¹ ⊗ [k]ᵀ) *ᵥ y` at a place `w` dividing `N` gives
`(k' mod w)⁻¹ * (y mod w) * (k mod w)`. -/
private theorem map_quotientCompletedIdealResidue_kronecker_mulVec {N : Ideal (𝓞 E)}
    {w : HeightOneSpectrum (𝓞 E)} (hw : N ≤ w.asIdeal)
    {k : finiteAdelicUnitaryGroup E r} (hk : k ∈ integralAdelicUnitaryGroup E r)
    {k' : finiteAdelicUnitaryGroup E (Fin n)} (hk' : k' ∈ integralAdelicUnitaryGroup E (Fin n))
    (y : Fin n × r → integralAdeles (𝓞 E) E ⧸ completedIdeal E N) :
    (Matrix.of (Function.curry
        ((((integralAdelicUnitaryReduction E (Fin n) N ⟨k', hk'⟩)⁻¹ : GL (Fin n) _) :
            Matrix (Fin n) (Fin n) _) ⊗ₖ
          ((integralAdelicUnitaryReduction E r N ⟨k, hk⟩ : GL r _) :
            Matrix r r _)ᵀ *ᵥ y))).map (w.quotientCompletedIdealResidue E hw) =
      (↑(residueProj E (Fin n) w ⟨k', hk'⟩)⁻¹ : Matrix (Fin n) (Fin n) (𝔽 w)) *
        (Matrix.of (Function.curry y)).map (w.quotientCompletedIdealResidue E hw) *
        (residueProj E r w ⟨k, hk⟩ : Matrix r r (𝔽 w)) := by
  have hmul : Matrix.of (Function.curry
      ((((integralAdelicUnitaryReduction E (Fin n) N ⟨k', hk'⟩)⁻¹ : GL (Fin n) _) :
          Matrix (Fin n) (Fin n) _) ⊗ₖ
        ((integralAdelicUnitaryReduction E r N ⟨k, hk⟩ : GL r _) : Matrix r r _)ᵀ *ᵥ y)) =
      (((integralAdelicUnitaryReduction E (Fin n) N ⟨k', hk'⟩)⁻¹ : GL (Fin n) _) :
          Matrix (Fin n) (Fin n) _) *
        Matrix.of (Function.curry y) *
        ((integralAdelicUnitaryReduction E r N ⟨k, hk⟩ : GL r _) : Matrix r r _) := by
    have hy : y = Function.uncurry (Matrix.of (Function.curry y)) := rfl
    conv_lhs => rw [hy, Matrix.kronecker_mulVec_uncurry, Matrix.transpose_transpose]
    rfl
  rw [hmul, Matrix.map_mul, Matrix.map_mul,
    residueProj_eq_map_integralAdelicUnitaryReduction hw,
    residueProj_eq_map_integralAdelicUnitaryReduction hw,
    ← (GeneralLinearGroup.map _).map_inv]
  rfl

open Classical in
/-- **Covariance of the block datum.** Let `k ∈ K₀(r)` and `k' ∈ K₀(Fin n)` be integral points
whose reductions at the level places satisfy
`k' mod (C ⊕ Q) = O.chosenResidueHom (k mod C) · j` for `j ∈ O.residueLevelGroup`. Then the pair
`(k, k')` multiplies `O.blockDatum W c hc v` by
`(∏_{w ∈ C} ψ_w(det(k mod w)))⁻¹ · O.residueLevelGroupChar j`. -/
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
      ((∏ w : O.chosen,
            (O.chosenTamePart w (GeneralLinearGroup.det (residueProj E r w.val ⟨k, hk⟩)) : ℂ))⁻¹ *
          O.residueLevelGroupChar j) • O.blockDatum W c hc v := by
  rw [blockDatum_def,
    W.pairWeilRep_ofFinite_modDatum (O.charWAut W) (O.charVAut W) h₄ h₇
      (O.isConjFree_levelModulus c) hk hk' (O.blockDatumFn c hc) v]
  have hC (w : O.chosen) : residueProj E (Fin n) w.val ⟨k', hk'⟩ =
      O.embedding.extendGL (𝔽 w.val) (residueProj E r w.val ⟨k, hk⟩) *
        O.residueLevelChosen w j := by
    have := congrFun hred (.inl w)
    rw [residuePi_apply, Pi.mul_apply, chosenResidueHom_apply_inl] at this
    exact this
  have hT (w : O.twist) :
      residueProj E (Fin n) w.val ⟨k', hk'⟩ = O.residueLevelTwist w j := by
    have := congrFun hred (.inr w)
    rw [residuePi_apply, Pi.mul_apply, chosenResidueHom_apply_inr, one_mul] at this
    exact this
  have hfn : (fun y ↦ O.blockDatumFn c hc
      ((((integralAdelicUnitaryReduction E (Fin n) (O.levelModulus c).finitePart ⟨k', hk'⟩)⁻¹ :
            GL (Fin n) _) : Matrix (Fin n) (Fin n) _) ⊗ₖ
          ((integralAdelicUnitaryReduction E r (O.levelModulus c).finitePart ⟨k, hk⟩ : GL r _) :
            Matrix r r _)ᵀ *ᵥ y)) =
      (O.residueLevelGroupChar j *
        ∏ w : O.twist,
          (O.twistTamePart w (GeneralLinearGroup.det (residueProj E r w.val ⟨k, hk⟩)) : ℂ)) •
      O.blockDatumFn c hc := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, blockDatumFn,
      map_quotientCompletedIdealResidue_kronecker_mulVec]
    exact O.residueBlockDatum_inv_mul_mul _ _ _ _ j hC hT _ _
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
  have hk'₀ : k' ∈ integralAdelicUnitaryGroup E (Fin n) :=
    (isUnitaryLevel_columnFixingLevel _ _ _ _).le_integralAdelicUnitaryGroup hk'
  have hj : residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) ⟨k', hk'₀⟩ ∈
      O.residueLevelGroup := by
    have hmem : k' ∈ O.levelGroup := hk'
    rw [O.levelGroup_eq_residueLevel, mem_residueLevel_iff] at hmem
    exact hmem.2
  have h1 : (⟨1, one_mem _⟩ : integralAdelicUnitaryGroup E r) = 1 := rfl
  have h := O.pairWeilRep_ofFinite_blockDatum W h₄ h₇ hc v (one_mem _) hk'₀ ⟨_, hj⟩ (by
    have hfun : (fun w : O.chosen ↦ residueProj E r w.val ⟨1, one_mem _⟩) = 1 :=
      funext fun w ↦ by rw [h1, map_one]; rfl
    rw [hfun, map_one, one_mul])
  rw [O.levelChar_eq_residueLevelGroupChar ⟨k', hk'₀⟩ hk' hj]
  simpa [h1] using h

/-- An integral pair `(k, k')` with `k'` reducing to `O.chosenResidueHom (k mod C)` scales
`O.blockDatum` by `(∏_{w ∈ C} ψ_w(det(k mod w)))⁻¹`. -/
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
      (∏ w : O.chosen,
          (O.chosenTamePart w (GeneralLinearGroup.det (residueProj E r w.val ⟨k, hk⟩)) : ℂ))⁻¹ •
        O.blockDatum W c hc v := by
  simpa using O.pairWeilRep_ofFinite_blockDatum W h₄ h₇ hc v hk hk' 1 (by simpa using hred)

end TauCeti.ThetaLift.DescentPair
