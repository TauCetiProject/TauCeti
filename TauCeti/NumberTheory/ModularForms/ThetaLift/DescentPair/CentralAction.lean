/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.TypeProjection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Centralizer
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar
public import TauCeti.NumberTheory.ModularForms.ThetaLift.OrbitSumDenominator

/-!
# The central action on the forms of a descent pair

The scalar matrices `z · 1` of the norm-one finite adeles `z` are central in the finite adelic
unitary group, so right translation by them acts on the forms of a descent pair
(`TauCeti.ThetaLift.DescentPair.centralRep`) by isometries of the pairing of forms. Twisted by a
character `ν` of the norm-one finite adeles this is the normalized central action
`T_ν(z) = ν(z) · centralRep z` (`TauCeti.ThetaLift.DescentPair.normalizedCentralRep`); the adjoint
of `T_ν(z)` is `T_ν(z⁻¹)`. The central action commutes with the Hecke operators `T_{w,j}` and the
Hecke polynomials `H_w(X)` at the places off the level, and with the action of
`G_O = ∏_{w ∈ 𝒞_O} GL_r(k_w)`. The normalized central action commutes with the Hecke polynomials
`H_w(X)` and with the action of the group algebra `ℂ[G_O]`.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.centralRep`: the central action of `unitary 𝔸ᶠ[E]`.
* `TauCeti.ThetaLift.DescentPair.normalizedCentralRep`: the normalized central action `T_ν`.

## Main results

* `TauCeti.ThetaLift.DescentPair.isInvariantSesqForm_centralRep`,
  `TauCeti.ThetaLift.DescentPair.isInvariantSesqForm_normalizedCentralRep`: the central action and
  its twist `T_ν` are isometric.
* `TauCeti.ThetaLift.DescentPair.formsPairing_normalizedCentralRep_right`: the adjoint of `T_ν(z)`
  is `T_ν(z⁻¹)`.
* `TauCeti.ThetaLift.DescentPair.isPosDef_formsPairing`: for a positive definite hermitian `B` the
  pairing of forms is positive definite and hermitian.
* `TauCeti.ThetaLift.DescentPair.norm_linePairing_formsPairing_le_exp_mul_pow`: the denominator
  bound for the pairing of the projections to a line fixed by the central action.
* `TauCeti.ThetaLift.DescentPair.commute_centralRep_formsSplitHeckeOperator`,
  `TauCeti.ThetaLift.DescentPair.commute_centralRep_formsHeckePolynomialOperator`: the central
  action commutes with `T_{w,j}` and `H_w(X)`.
* `TauCeti.ThetaLift.DescentPair.commute_centralRep_formsAction`: the central action commutes
  with `G_O`.
* `TauCeti.ThetaLift.DescentPair.commute_normalizedCentralRep_asAlgebraHom`,
  `TauCeti.ThetaLift.DescentPair.commute_normalizedCentralRep_formsHeckePolynomialOperator`: the
  normalized central action commutes with `ℂ[G_O]` and `H_w(X)`.

## Attribution

Adapted from `New.LValueData.centralRep`, `New.LValueData.normalizedCentralOp`,
`New.LValueData.inner_centralRep_centralRep`, `New.LValueData.inner_normalizedCentralOp`,
`New.LValueData.centralRep_heckePolyOnForms` and
`New.LValueData.centralRep_mem_range_groupAlgAction` in
`src/New/OneLift/HeckeValues/CentralAction.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
pair is a lift from `U(1)`, the character `ν` is that of the pair, and the pairing is the inner
product of forms; here the pair and `ν` are arbitrary and the pairing is that of any invariant
form `B`. The commutation with `ℂ[G_O]` replaces the stability of the image of an element of the
group algebra.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField Representation
open scoped NumberField.AdeleRing

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The residue field of `E` at a finite place `w`. -/
local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The **central action**: a norm-one finite adele `z` acts on the forms of the pair by right
translation by the scalar matrix `z · 1`. -/
def centralRep : Representation ℂ (unitary 𝔸ᶠ[E]) O.formsV :=
  ((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevelCentralizerAction
    O.weightRep O.levelChar).comp
    ((finiteAdelicUnitaryGroup.scalar E (Fin n)).codRestrict _ fun z ↦
      finiteAdelicUnitaryGroup.scalar_mem_centralizer z O.levelGroup)

/-- On values of a form, `centralRep z` is right translation by `z · 1`. -/
@[simp]
theorem centralRep_apply (z : unitary 𝔸ᶠ[E]) (f : O.formsV)
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    (O.centralRep z f).val.val g = f.val.val (g * finiteAdelicUnitaryGroup.scalar E (Fin n) z) :=
  FramedHermitianSpace.algebraicModularFormsOfLevelCentralizerAction_apply _ _ _ _ f g

/-- As a coinduced function, `centralRep z f` is the right translate of `f` by `z · 1`. -/
theorem coe_centralRep_apply (z : unitary 𝔸ᶠ[E]) (f : O.formsV) :
    ((O.centralRep z f : O.formsV) : coindV
        (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)) =
      coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)
        (finiteAdelicUnitaryGroup.scalar E (Fin n) z) f :=
  Subtype.ext <| funext fun g ↦ by rw [coe_coind_apply]; exact O.centralRep_apply z f g

/-- The **normalized central action** `T_ν`: the twist of the central action by a character `ν` of
the norm-one finite adeles, so that `T_ν(z)` is `ν(z)` times the central translation by `z`. -/
def normalizedCentralRep (ν : unitary 𝔸ᶠ[E] →* Circle) :
    Representation ℂ (unitary 𝔸ᶠ[E]) O.formsV :=
  charTwist (Circle.toUnits.comp ν) O.centralRep

/-- `T_ν(z)` is `ν(z)` times the central translation by `z`. -/
@[simp]
theorem normalizedCentralRep_apply (ν : unitary 𝔸ᶠ[E] →* Circle) (z : unitary 𝔸ᶠ[E]) :
    O.normalizedCentralRep ν z = (ν z : ℂ) • O.centralRep z := by
  rw [normalizedCentralRep, charTwist_apply, MonoidHom.comp_apply, Circle.toUnits_apply,
    Units.val_mk0]

/-! ### The pairing -/

section Pairing

variable {B : (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace →ₗ⋆[ℂ]
  (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace →ₗ[ℂ] ℂ}
  (hB : IsInvariantSesqForm ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)
    B)

/-- **The central action is isometric** for the pairing of the forms of the pair. -/
theorem isInvariantSesqForm_centralRep : IsInvariantSesqForm O.centralRep (O.formsPairing hB) :=
  isInvariantSesqForm_iff.2 fun z ↦
    O.formsPairing_apply_apply_of_coe_eq_coind hB (O.coe_centralRep_apply z)

/-- **The normalized central action is isometric** for the pairing of forms, as `|ν(z)| = 1`. -/
theorem isInvariantSesqForm_normalizedCentralRep (ν : unitary 𝔸ᶠ[E] →* Circle) :
    IsInvariantSesqForm (O.normalizedCentralRep ν) (O.formsPairing hB) :=
  (O.isInvariantSesqForm_centralRep hB).charTwist fun z ↦ by simp [Complex.conj_mul']

/-- **The adjoint of the normalized central operator** at `z` is the operator at `z⁻¹`. -/
theorem formsPairing_normalizedCentralRep_right (ν : unitary 𝔸ᶠ[E] →* Circle) (z : unitary 𝔸ᶠ[E])
    (f f' : O.formsV) :
    O.formsPairing hB f (O.normalizedCentralRep ν z f') =
      O.formsPairing hB (O.normalizedCentralRep ν z⁻¹ f) f' := by
  rw [(O.isInvariantSesqForm_normalizedCentralRep hB ν).apply_left, inv_inv]

/-- For a hermitian, positive definite invariant form `B`, the pairing of the forms of the pair is
positive definite and hermitian, so the forms carry the inner product space
`LinearMap.PairingSpace (O.formsPairing hB)`. -/
theorem isPosDef_formsPairing (hBs : B.IsSymm)
    (hBpos : ∀ w, w ≠ 0 → 0 < RCLike.re (B w w)) : (O.formsPairing hB).IsPosDef where
  isSymm := ⟨fun f f' ↦ by
    rw [formsPairing_apply, formsPairing_apply]
    exact ((FramedHermitianSpace.standard E (Fin n)).isSymm_algebraicModularFormsPairing hB
      hBs).eq _ _⟩
  re_apply_self_pos f hf := by
    rw [formsPairing_apply]
    exact (FramedHermitianSpace.standard E (Fin n)).re_algebraicModularFormsPairing_self_pos hB
      hBpos fun h ↦ hf (Submodule.inclusion_injective _ (h.trans (map_zero _).symm))

open _root_.LinearMap _root_.LinearMap.PairingSpace in
/-- **The denominator of products of projections to a line fixed by the central action.** Let the
pairing of forms be positive definite and hermitian, and let the projection to the line of a form
`φ` have denominator at most `β` at a place to `ℂ_[p]`. If `T_ν(z) φ = φ` for `z` in a nonempty
finite set `s`, and the sum of the `T_ν(z) y`, `z ∈ s`, is locally integral and admissible, then
for a globally integral `y'` the pairing `⟨y', φ⟩⟨φ, y⟩/⟨φ, φ⟩` of the projections of `y'` and `y`
to the line of `φ` has norm at most `exp(r * β) * p ^ v_p(#s)`. -/
theorem norm_linePairing_formsPairing_le_exp_mul_pow [(O.formsPairing hB).IsPosDef] {p : ℕ}
    [Fact p.Prime] {place : ℂ →+* ℂ_[p]} {ι : Type*}
    {b : Module.Basis ι ℂ (PairingSpace (O.formsPairing hB))} {φ : O.formsV}
    {admissible : Submodule ℂ (PairingSpace (O.formsPairing hB))} {r : ℕ} {β : ℝ}
    (h : DenominatorLe p place b (ℂ ∙ equiv _ φ) admissible r β) (ν : unitary 𝔸ᶠ[E] →* Circle)
    {s : Finset (unitary 𝔸ᶠ[E])} (hs : s.Nonempty)
    (hφ : ∀ z ∈ s, O.normalizedCentralRep ν z φ = φ) {y y' : O.formsV}
    (hy : ∑ z ∈ s, equiv _ (O.normalizedCentralRep ν z y) ∈ coordinateIntegralLattice place b)
    (hadm : ∑ z ∈ s, equiv _ (O.normalizedCentralRep ν z y) ∈ admissible)
    (hy' : IsCoordinateIntegralEverywhere p b (equiv _ y')) :
    ‖place (linePairing (O.formsPairing hB) φ y' y)‖ ≤
      Real.exp (r * β) * (p : ℝ) ^ padicValNat p s.card := by
  let U (z : unitary 𝔸ᶠ[E]) := linearIsometry _ (O.normalizedCentralRep ν z)
    ((O.isInvariantSesqForm_normalizedCentralRep hB ν).apply z)
  refine h.norm_linePairing_le_exp_mul_pow U hs (fun z hz ↦ ?_) ?_ ?_ hy'
  · rw [linearIsometry_apply, hφ z hz]
  · simpa [U] using hy
  · simpa [U] using hadm

end Pairing

/-! ### Commutation -/

/-- **The central action commutes with the Hecke operators** `T_{w,j}` at the places off the
level: translation by a scalar commutes with every translation. -/
theorem commute_centralRep_formsSplitHeckeOperator (z : unitary 𝔸ᶠ[E]) (w : O.liftPlaces)
    (j : ℕ) : Commute (O.centralRep z) (O.formsSplitHeckeOperator w j) := by
  refine LinearMap.ext fun f ↦ Subtype.ext ?_
  simp only [mul_apply_eq_comp, coe_centralRep_apply, coe_formsSplitHeckeOperator_apply]
  refine map_splitHeckeOperator_apply _ _ (fun x y ↦ ?_) j _
  rw [← mul_apply_eq_comp, ← map_mul, (finiteAdelicUnitaryGroup.commute_scalar z _).eq,
    map_mul, mul_apply_eq_comp]

/-- **The central action commutes with the Hecke polynomials** `H_w(X)` at the places off the
level. -/
theorem commute_centralRep_formsHeckePolynomialOperator (z : unitary 𝔸ᶠ[E])
    (w : O.liftPlaces) (X : ℂ) :
    Commute (O.centralRep z) (O.formsHeckePolynomialOperator w X) := by
  rw [formsHeckePolynomialOperator_def]
  exact commute_glnHeckePolynomialOperator_right (R := ℂ) (V := O.formsV) _
    (fun i ↦ O.commute_centralRep_formsSplitHeckeOperator z w i) X

/-- **The central action commutes with `G_O`**: translation by a scalar commutes with the right
translation by any lift of `g`. -/
theorem commute_centralRep_formsAction (z : unitary 𝔸ᶠ[E]) (g : (w : O.chosen) → GL r (𝔽 w.val)) :
    Commute (O.centralRep z) (O.formsAction g) := by
  obtain ⟨k, -, hk⟩ := O.exists_lift_chosenResidueHom g
  refine LinearMap.ext fun f ↦ Subtype.ext ?_
  simp only [mul_apply_eq_comp, formsAction_apply, LinearMap.smul_apply, map_smul,
    Submodule.coe_smul, coe_centralRep_apply, O.coe_chosenAction_apply hk]
  rw [← mul_apply_eq_comp, ← map_mul, (finiteAdelicUnitaryGroup.commute_scalar z _).eq, map_mul,
    mul_apply_eq_comp]

/-- **The normalized central operators commute with `ℂ[G_O]`.** -/
theorem commute_normalizedCentralRep_asAlgebraHom (ν : unitary 𝔸ᶠ[E] →* Circle)
    (z : unitary 𝔸ᶠ[E]) (a : MonoidAlgebra ℂ ((w : O.chosen) → GL r (𝔽 w.val))) :
    Commute (O.normalizedCentralRep ν z) (O.formsAction.asAlgebraHom a) :=
  O.normalizedCentralRep_apply ν z ▸ ((O.formsAction.commute_asAlgebraHom_of_forall_commute
    (O.commute_centralRep_formsAction z) a).smul_left (ν z : ℂ))

/-- **The normalized central operators commute with the Hecke polynomials** at the places off the
level. -/
theorem commute_normalizedCentralRep_formsHeckePolynomialOperator (ν : unitary 𝔸ᶠ[E] →* Circle)
    (z : unitary 𝔸ᶠ[E]) (w : O.liftPlaces) (X : ℂ) :
    Commute (O.normalizedCentralRep ν z) (O.formsHeckePolynomialOperator w X) :=
  O.normalizedCentralRep_apply ν z ▸
    (O.commute_centralRep_formsHeckePolynomialOperator z w X).smul_left (ν z : ℂ)

end DescentPair

end TauCeti.ThetaLift
