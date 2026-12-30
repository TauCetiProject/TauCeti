/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.LastPath
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Lift
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice.Definite
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.GramFactor
public import TauCeti.NumberTheory.ModularForms.ThetaLift.LastLevel.Index
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InnerProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Petersson
import TauCeti.GroupTheory.Index.Pi

/-!
# Class inner product and normalized level index of the lower theta chain

For admissible data `D` with chain length `m = 2 ^ D.e`, base rank `r = 3 ^ D.e'` and step length
`t = 5 * r`, the lower chain `lowerChainAtLevel` sends principal forms on `Y_0` to algebraic
modular forms on the definite terminal space `Y_m = D.gridSpace W 0 false 0 m` of level
`D.chainLevel (D.lowerChainBlockNumber m) ξ` and character
`D.chainLevelChar (D.lowerChainBlockNumber m) ξ`.

This file supplies two concrete ingredients connecting the lower chain to the Gram operator of the
chain of theta lifts:

* **Class inner product and kernel reduction**: because `Y_m` is definite
  (`gridSign_lastPath_eq_one`) and the last level is free (`mackeySubgroup_chainLevel_eq_bot`),
  the class inner product of two images under `lowerChainAtLevel` equals
  `dim(W') · [K₀ : J_ξ(Y_m)]` times the Petersson inner product of their `lowerChainUpTo` scalar
  forms (`inner_lowerChainAtLevel`). Since `dim(W')`, `[K₀ : J_ξ(Y_m)]`, and the Petersson form on
  bounded automorphic functions are nondegenerate, `lowerChainAtLevel` has the same kernel and
  injectivity as `lowerChainUpTo` at the final stage `2 ^ D.e` (`lowerChainAtLevel_eq_zero_iff`,
  `lowerChainAtLevel_injective_iff`).
* **Normalized last-level index**: specializing
  `ThetaLift.relIndex_residueLevel_mul_div_eq_prod_rallisResidueFactor` to `D.chainLevel` and
  `D.lowerChainStepLevel` expresses `[K₀ : J_ξ(Y_m)] · g₀ · g₁^m / g_m / D_mat^m` as an explicit
  chosen-place constant times `(∏_{w ∈ Q(ξ)} rallisResidueFactor r t q_w)^m / Nm(Q(ξ))^e`
  (`relIndex_chainLevel_mul_div_eq_prod_rallisResidueFactor`), and over `ℂ` in terms of
  `O.twistFactor` for any descent pair `O` with twist places `ξ.modulus` and ranks `(r, r + t)`
  (`relIndex_chainLevel_mul_div_eq_twistFactor`).

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.finite_quotient_chainLevel_last`: the terminal space `Y_m`
  has finitely many double-coset classes at `D.chainLevel`.
* `TauCeti.OneSidedBound.AdmissibleData.inner_lowerChainAtLevel`: the class inner product of
  `lowerChainAtLevel` in terms of the Petersson product of `lowerChainUpTo`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainAtLevel_eq_zero_iff`,
  `TauCeti.OneSidedBound.AdmissibleData.lowerChainAtLevel_injective_iff`: vanishing and injectivity
  of `lowerChainAtLevel` reduce to `lowerChainUpTo` at stage `2 ^ D.e`.
* `TauCeti.OneSidedBound.AdmissibleData.relIndex_lowerChainStepLevel`: the relative index of
  `D.lowerChainStepLevel ξ j` as a product of `GL` orders over the auxiliary and twist places.
* `TauCeti.OneSidedBound.AdmissibleData.natCard_matrix_quotient_triangleRayModulus_false`: the
  number of `Y_1 × Y_0` matrices modulo `D.triangleRayModulus false ξ` as a product over places.
* `TauCeti.OneSidedBound.AdmissibleData.relIndex_chainLevel_mul_div_eq_prod_rallisResidueFactor`,
  `TauCeti.OneSidedBound.AdmissibleData.relIndex_chainLevel_mul_div_eq_twistFactor`: the normalized
  last-level index factorization for `D.chainLevel`.

## Provenance

Adapted from `New.Data.inner_lowerChainAtLevel`, `New.Data.lowerChainAtLevel_injective`, and
`New.Data.exists_stdLevelIndex_lastLevel_eq` in `src/New/Determinant/Chain/ChainNorms.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing Matrix MeasureTheory Module
open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped InnerProductSpace NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

local notation "𝔽" w => ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

variable [IsCMField (P.hostField (22 * D.e))]

/-! ### Class inner product and kernel reduction for `lowerChainAtLevel` -/

section InnerProduct

/-- Helper transferring `Finite` on double-coset classes across an equality `s = 1` of signs. -/
private theorem finite_quotient_chainLevel_of_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℤˣ} (hs : s = 1) (V : FramedHermitianSpace E s) (blocks : ι → ℕ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) :
    Finite (DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup E ι))) := by
  subst hs
  exact D.finite_quotient_chainLevel V blocks ξ

/-- Helper computing the class inner product via the Petersson product across `s = 1`. -/
private theorem levelClassInnerProductSpace_inner_eq_mul_petersson_of_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (hs : s = 1)
    [CompactSpace (infiniteAdelicUnitaryGroup E s)]
    (V : FramedHermitianSpace E s) {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    [FiniteDimensional ℂ W'] (π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E s) W')
    (hπ : ∀ w : W', Continuous fun z : infiniteAdelicUnitaryGroup E s ↦ (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) {v : W'} (hv : ‖v‖ = 1)
    (blocks : ι → ℕ) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    [Fintype (DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup E ι)))]
    (f g : V.algebraicModularFormsOfLevel (A := ℂ) (W := W') π.toRepresentation
      (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)) :
    letI := V.levelClassNormedAddCommGroup π.toRepresentation
      (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI := V.levelClassInnerProductSpace π.toRepresentation
      (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    ⟪f, g⟫_ℂ =
      (finrank ℂ W' : ℂ) *
        ((D.chainLevel blocks ξ).relIndex (integralAdelicUnitaryGroup E ι) : ℂ) *
        adelicUnitaryGroup.petersson (V.rationalPoints.cutoffMeasure
            (adelicUnitaryGroup.prodHaar E s (haarProb (infiniteAdelicUnitaryGroup E s))))
          (Representation.adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap f.val.val)
          (Representation.adelicFunction π.toRepresentation
            (innerSL ℂ v).toLinearMap g.val.val) := by
  subst hs
  let := V.levelClassNormedAddCommGroup π.toRepresentation
    (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  let := V.levelClassInnerProductSpace π.toRepresentation
    (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  rw [V.levelClassInnerProductSpace_inner_eq_doubleCosetClassSum π.toRepresentation
      (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ) f g (fun q ↦ by
        rw [D.mackeySubgroup_chainLevel_eq_bot V blocks ξ q.out, Subgroup.card_bot])]
  exact V.doubleCosetClassSum_inner_eq_mul_petersson π hπ hu hi hv
    (ThetaLift.isUnitaryLevel_lastLevel D.auxiliaryPrimePlaces ξ.modulus blocks) f.prop g.prop

/-- On the terminal definite space `Y_m = D.gridSpace W 0 false 0 (2 ^ D.e)`, the last level
`D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ` has finitely many double-coset classes. -/
instance finite_quotient_chainLevel_last
    (W : WeilData (P.hostCMType (22 * D.e)))
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) :
    Finite (DoubleCoset.Quotient
      ((D.gridSpace W 0 false 0 (2 ^ D.e)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))))
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ :
        Set (finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))))) :=
  D.finite_quotient_chainLevel_of_eq_one (D.gridSign_lastPath_eq_one false 0)
    (D.gridSpace W 0 false 0 (2 ^ D.e)) (D.lowerChainBlockNumber (2 ^ D.e)) ξ

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {D} (T : D.TriangleTypes)

/-- **Class inner product of `lowerChainAtLevel`.** On the definite terminal space `Y_m`, the class
inner product of `lowerChainAtLevel x` and `lowerChainAtLevel y` equals
`dim(W') · [K₀ : J_ξ(Y_m)]` times the Petersson inner product of their `lowerChainUpTo` scalar
forms at the final stage `2 ^ D.e`. -/
theorem inner_lowerChainAtLevel
    {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
    {v : W'}
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    [Fintype (DoubleCoset.Quotient
      ((D.gridSpace W 0 false 0 (2 ^ D.e)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))))
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ :
        Set (finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)))))]
    (x y : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    letI := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassNormedAddCommGroup π.toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    letI := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassInnerProductSpace π.toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    ⟪lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ x,
        lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ y⟫_ℂ =
      (finrank ℂ W' : ℂ) *
        ((D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ).relIndex
          (integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))) : ℂ) *
        adelicUnitaryGroup.petersson (triangleMeasure W T false 0 (2 ^ D.e))
          (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) x).val
          (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) y).val := by
  let := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassNormedAddCommGroup π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  let := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassInnerProductSpace π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  have h := D.levelClassInnerProductSpace_inner_eq_mul_petersson_of_eq_one
    (D.gridSign_lastPath_eq_one false 0) (D.gridSpace W 0 false 0 (2 ^ D.e))
    π hπ hu hi hv (D.lowerChainBlockNumber (2 ^ D.e)) ξ
    (lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ x)
    (lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ y)
  have hcoeff (z : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
      Representation.adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap
          (lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ z).val.val =
        (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) z).val := by
    rw [coe_lowerChainAtLevel_apply,
      ← FramedHermitianSpace.scalarCoefficient_apply (D.gridSpace W 0 false 0 (2 ^ D.e)) π v,
      scalarCoefficient_lowerChain]
  have hph {μ₁ μ₂ : Measure (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)))}
      [μ₁.IsMulLeftInvariant] [μ₂.IsMulLeftInvariant] (hμ' : μ₁ = μ₂) :
      adelicUnitaryGroup.prodHaar E (D.gridSign false 0 0 (2 ^ D.e)) μ₁ =
        adelicUnitaryGroup.prodHaar E (D.gridSign false 0 0 (2 ^ D.e)) μ₂ := by
    subst hμ'
    rfl
  rw [h, hcoeff x, hcoeff y]
  congr 1
  dsimp only [triangleMeasure]
  rw [hph hμ]

/-- `lowerChainAtLevel` vanishes on `x` if and only if `lowerChainUpTo` at stage `2 ^ D.e` vanishes
on `x`. -/
theorem lowerChainAtLevel_eq_zero_iff
    {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
    {v : W'}
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (x : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ x = 0 ↔
      lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) x = 0 := by
  classical
  have : Fintype (DoubleCoset.Quotient
      ((D.gridSpace W 0 false 0 (2 ^ D.e)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))))
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ :
        Set (finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))))) :=
    Fintype.ofFinite _
  let := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassNormedAddCommGroup π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  let := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassInnerProductSpace π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  have hdim : (finrank ℂ W' : ℂ) ≠ 0 := Representation.IsIrreducible.natCast_finrank_ne_zero hi
  have hidx : ((D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ).relIndex
      (integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2
      (ThetaLift.isUnitaryLevel_lastLevel D.auxiliaryPrimePlaces ξ.modulus _).relIndex_ne_zero
  rw [← inner_self_eq_zero (𝕜 := ℂ),
    inner_lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ x x]
  simp only [mul_eq_zero, hdim, hidx, false_or]
  rw [← FramedHermitianSpace.peterssonForm_apply]
  dsimp only [triangleMeasure]
  rw [FramedHermitianSpace.peterssonForm_cutoffMeasure_self_eq_zero_iff]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [h]; rfl⟩

/-- `lowerChainAtLevel` is injective if and only if `lowerChainUpTo` at stage `2 ^ D.e` is
injective. -/
theorem lowerChainAtLevel_injective_iff
    {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
    {v : W'}
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j)) :
    Function.Injective (lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ) ↔
      Function.Injective (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e)) := by
  let f := lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ
  let g := lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e)
  have hfg : ∀ z, f z = 0 ↔ g z = 0 :=
    lowerChainAtLevel_eq_zero_iff h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ
  have hadd_zero (a b : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
      (g a = g b ↔ g (a + (-1 : ℂ) • b) = 0) ∧ (f a = f b ↔ f (a + (-1 : ℂ) • b) = 0) := by
    refine ⟨⟨fun h ↦ by
        rw [map_add, map_smul, h]; nth_rw 1 [← one_smul ℂ (g b)]
        rw [← add_smul, add_neg_cancel, zero_smul],
      fun h ↦ by
        calc g a = g a + ((-1 : ℂ) • g b + (1 : ℂ) • g b) := by
              rw [← add_smul, neg_add_cancel, zero_smul, add_zero]
          _ = g (a + (-1 : ℂ) • b) + g b := by rw [one_smul, ← add_assoc, map_add, map_smul]
          _ = g b := by rw [h, zero_add]⟩,
      ⟨fun h ↦ by
        rw [map_add, map_smul, h]; nth_rw 1 [← one_smul ℂ (f b)]
        rw [← add_smul, add_neg_cancel, zero_smul],
      fun h ↦ by
        calc f a = f a + ((-1 : ℂ) • f b + (1 : ℂ) • f b) := by
              rw [← add_smul, neg_add_cancel, zero_smul, add_zero]
          _ = f (a + (-1 : ℂ) • b) + f b := by rw [one_smul, ← add_assoc, map_add, map_smul]
          _ = f b := by rw [h, zero_add]⟩⟩
  constructor <;> intro hinj a b hab
  · exact hinj ((hadd_zero a b).2.2 ((hfg _).2 ((hadd_zero a b).1.1 hab)))
  · exact hinj ((hadd_zero a b).1.2 ((hfg _).1 ((hadd_zero a b).2.1 hab)))

end InnerProduct

/-! ### Normalized last-level index of the lower chain -/

section IndexFactorization

/-- Canonical equivalence reindexing `D.GridIndex false 0 j` to
`D.GridIndex false 0 0 ⊕ Fin j × Fin (5 * 3 ^ D.e')`. -/
private def lowerChainGridEquivBlock (j : ℕ) :
    D.GridIndex false 0 j ≃ D.GridIndex false 0 0 ⊕ Fin j × Fin (5 * 3 ^ D.e') where
  toFun
    | .inl n => .inl (.inl n)
    | .inr (.inl ⟨p, _⟩) => p.elim0
    | .inr (.inr ⟨l, b⟩) => .inr (l, b)
  invFun
    | .inl (.inl n) => .inl n
    | .inl (.inr (.inl ⟨p, _⟩)) => p.elim0
    | .inl (.inr (.inr ⟨p, _⟩)) => p.elim0
    | .inr (l, b) => .inr (.inr (l, b))
  left_inv
    | .inl _ => rfl
    | .inr (.inl ⟨p, _⟩) => p.elim0
    | .inr (.inr _) => rfl
  right_inv
    | .inl (.inl _) => rfl
    | .inl (.inr (.inl ⟨p, _⟩)) => p.elim0
    | .inl (.inr (.inr ⟨p, _⟩)) => p.elim0
    | .inr _ => rfl

/-- The places `ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus` are pairwise
non-conjugate. -/
private theorem conjPlace_ne_columnFixingPlaces {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (i j : D.auxiliaryPrimePlaces ⊕ ξ.modulus) :
    (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i).conjPlace ≠
      ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus j :=
  D.conjPlace_ne_of_mem_union ξ
    (by cases i with | inl w => exact Or.inl w.prop | inr w => exact Or.inr w.prop)
    (by cases j with | inl w => exact Or.inl w.prop | inr w => exact Or.inr w.prop)

/-- The relative index of the step level `D.lowerChainStepLevel ξ j` in `K₀` is the product of
`|GL(Y_j, 𝔽_w)|` over the auxiliary places and the twist places `ξ.modulus`. -/
theorem relIndex_lowerChainStepLevel {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (j : ℕ) :
    (D.lowerChainStepLevel ξ j).relIndex
        (integralAdelicUnitaryGroup E (D.GridIndex false 0 j)) =
      ∏ i : D.auxiliaryPrimePlaces ⊕ ξ.modulus,
        Nat.card (GL (D.GridIndex false 0 j)
          (𝔽 (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i))) := by
  rw [lowerChainStepLevel_def,
    relIndex_residueLevel
      (ThetaLift.columnFixingPlaces_injective (D.disjoint_auxiliaryPrimePlaces_modulus ξ))
      (D.conjPlace_ne_columnFixingPlaces ξ),
    Subgroup.index_bot, Nat.card_pi]

/-- The number of `Y_1 × Y_0` matrices modulo `D.triangleRayModulus false ξ` is the product of the
corresponding matrix counts over the auxiliary places and the twist places `ξ.modulus`. -/
theorem natCard_matrix_quotient_triangleRayModulus_false {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0)
        (integralAdeles (𝓞 E) E ⧸
          completedIdeal E (D.triangleRayModulus false ξ).finitePart)) =
      ∏ i : D.auxiliaryPrimePlaces ⊕ ξ.modulus,
        Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0)
          (𝔽 (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i))) := by
  classical
  have hmod : (D.triangleRayModulus false ξ).finitePart =
      ∏ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus, w.asIdeal := by
    rw [triangleRayModulus_finitePart, triangleModulus_eq_twistModulus]
    exact D.twistModulus_one_eq_prod ξ
  have hcard : Nat.card (integralAdeles (𝓞 E) E ⧸
        completedIdeal E (D.triangleRayModulus false ξ).finitePart) =
      ∏ i : D.auxiliaryPrimePlaces ⊕ ξ.modulus,
        Nat.card (𝔽 (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i)) := by
    rw [natCard_quotient_completedIdeal E (D.triangleRayModulus false ξ).finitePart_ne_bot,
      hmod, map_prod, Finset.prod_union (D.disjoint_auxiliaryPrimePlaces_modulus ξ),
      Fintype.prod_sum_type,
      ← Finset.prod_coe_sort D.auxiliaryPrimePlaces (fun w ↦ Ideal.absNorm w.asIdeal),
      ← Finset.prod_coe_sort ξ.modulus (fun w ↦ Ideal.absNorm w.asIdeal)]
    simp only [HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm,
      ThetaLift.columnFixingPlaces_inl, ThetaLift.columnFixingPlaces_inr]
  simp only [Matrix, Nat.card_fun, hcard, Finset.prod_pow]

/-- `D.chainLevel (D.lowerChainBlockNumber m) ξ` as a `residueLevel` for a product of local
subgroups over `D.auxiliaryPrimePlaces ⊕ ξ.modulus`. -/
private theorem chainLevel_eq_residueLevel_pi
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) :
    let m := 2 ^ D.e
    let w := ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus
    let H₀ : ∀ i, Subgroup (GL (D.GridIndex false 0 m) (𝔽 (w i))) :=
      Sum.rec (fun _ ↦ ⊥) (fun b ↦ blockTriangularGroup (𝔽 (w (.inr b)))
        (D.lowerChainBlockNumber m))
    D.chainLevel (D.lowerChainBlockNumber m) ξ =
      residueLevel E (D.GridIndex false 0 m) w (Subgroup.pi Set.univ H₀) := by
  intro m w H₀
  ext g
  rw [mem_chainLevel_iff, mem_residueLevel_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, rfl, hC, hQ⟩
    refine ⟨h.prop, (Subgroup.mem_pi _).2 fun i _ ↦ ?_⟩
    cases i with
    | inl a =>
      rw [Subgroup.mem_bot, integralAdelicUnitaryGroup.residuePi_apply]
      exact hC a.val a.prop
    | inr b =>
      rw [mem_blockTriangularGroup_iff, integralAdelicUnitaryGroup.residuePi_apply]
      exact hQ b.val b.prop
  · rintro ⟨hg, hpi⟩
    refine ⟨⟨g, hg⟩, rfl, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have h1 := (Subgroup.mem_pi _).1 hpi (.inl ⟨a, ha⟩) (Set.mem_univ _)
      rwa [Subgroup.mem_bot, integralAdelicUnitaryGroup.residuePi_apply] at h1
    · have h2 := (Subgroup.mem_pi _).1 hpi (.inr ⟨b, hb⟩) (Set.mem_univ _)
      rwa [mem_blockTriangularGroup_iff, integralAdelicUnitaryGroup.residuePi_apply] at h2

omit [IsCMField (P.hostField (22 * D.e))] in
/-- Reindexing along `lowerChainGridEquivBlock m` preserves the index of the block upper triangular
group at every place. -/
private theorem index_blockTriangularGroup_lowerChainBlockNumber (R : Type*) [CommRing R] :
    let m := 2 ^ D.e
    let N := D.GridIndex false 0 0
    let T := Fin (5 * 3 ^ D.e')
    (blockTriangularGroup R (D.lowerChainBlockNumber m)).index =
      (blockTriangularGroup R
        (Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin m × T → Fin (m + 1))).index := by
  intro m N T
  let eGL : GL (D.GridIndex false 0 m) R ≃* GL (N ⊕ Fin m × T) R :=
    Units.mapEquiv
      (Matrix.reindexAlgEquiv R R (D.lowerChainGridEquivBlock m)).toRingEquiv.toMulEquiv
  have hval (x : N ⊕ Fin m × T) :
      D.lowerChainBlockNumber m ((D.lowerChainGridEquivBlock m).symm x) =
        ((Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin m × T → Fin (m + 1)) x).val := by
    rcases x with (nx | ⟨px, _⟩ | ⟨px, _⟩) | ⟨lx, bx⟩
    · dsimp only [lowerChainGridEquivBlock, Equiv.coe_fn_symm_mk]
      rw [lowerChainBlockNumber_inl]
      rfl
    · exact px.elim0
    · exact px.elim0
    · dsimp only [lowerChainGridEquivBlock, Equiv.coe_fn_symm_mk]
      rw [lowerChainBlockNumber_inr_inr]
      rfl
  have hmap : (blockTriangularGroup R (D.lowerChainBlockNumber m)).map (eGL : _ →* _) =
      blockTriangularGroup R (Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin m × T → Fin (m + 1)) := by
    ext g
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_blockTriangularGroup_iff] at hu ⊢
      exact fun x y hxy ↦ hu (by rw [hval, hval]; exact hxy)
    · intro hg
      rw [mem_blockTriangularGroup_iff] at hg
      refine ⟨eGL.symm g, ?_, eGL.apply_symm_apply g⟩
      rw [mem_blockTriangularGroup_iff]
      intro x y hxy
      exact hg (by
        rw [Fin.lt_def, ← hval, ← hval, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hxy)
  rw [← hmap, Subgroup.index_map_equiv]

/-- Transporting the relative index of `D.chainLevel (D.lowerChainBlockNumber m) ξ` along
`lowerChainGridEquivBlock m` matches the standard flag level of
`ThetaLift.relIndex_residueLevel_mul_div_eq_prod_rallisResidueFactor`. -/
private theorem relIndex_chainLevel_eq_flagLevel
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) :
    let m := 2 ^ D.e
    let N := D.GridIndex false 0 0
    let T := Fin (5 * 3 ^ D.e')
    let w := ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus
    let H : ∀ i, Subgroup (GL (N ⊕ Fin m × T) (𝔽 (w i))) :=
      Sum.rec (fun _ ↦ ⊥) (fun b ↦ blockTriangularGroup (𝔽 (w (.inr b)))
        (Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin m × T → Fin (m + 1)))
    (D.chainLevel (D.lowerChainBlockNumber m) ξ).relIndex
        (integralAdelicUnitaryGroup E (D.GridIndex false 0 m)) =
      (residueLevel E (N ⊕ Fin m × T) w (Subgroup.pi Set.univ H)).relIndex
        (integralAdelicUnitaryGroup E (N ⊕ Fin m × T)) := by
  intro m N T w H
  have hw := ThetaLift.columnFixingPlaces_injective (D.disjoint_auxiliaryPrimePlaces_modulus ξ)
  have hc := D.conjPlace_ne_columnFixingPlaces ξ
  rw [D.chainLevel_eq_residueLevel_pi ξ, relIndex_residueLevel hw hc, relIndex_residueLevel hw hc,
    subgroup_index_pi_univ, subgroup_index_pi_univ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases i with
  | inl a =>
    simp only [H, Subgroup.index_bot]
    exact Nat.card_congr (Units.mapEquiv (Matrix.reindexAlgEquiv (𝔽 (w (.inl a))) (𝔽 (w (.inl a)))
      (D.lowerChainGridEquivBlock m)).toRingEquiv.toMulEquiv).toEquiv
  | inr b => exact D.index_blockTriangularGroup_lowerChainBlockNumber (𝔽 (w (.inr b)))

omit [IsCMField (P.hostField (22 * D.e))] in
/-- Reindexing `Nat.card (GL (D.GridIndex false 0 j) R)` along `lowerChainGridEquivBlock j`. -/
private theorem natCard_GL_gridIndex_eq (j : ℕ) (R : Type*) [CommRing R] :
    Nat.card (GL (D.GridIndex false 0 j) R) =
      Nat.card (GL (D.GridIndex false 0 0 ⊕ Fin j × Fin (5 * 3 ^ D.e')) R) :=
  Nat.card_congr (Units.mapEquiv (Matrix.reindexAlgEquiv R R
    (D.lowerChainGridEquivBlock j)).toRingEquiv.toMulEquiv).toEquiv

omit [IsCMField (P.hostField (22 * D.e))] in
/-- Reindexing `Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0) R)` along
`lowerChainGridEquivBlock 1`. -/
private theorem natCard_matrix_gridIndex_eq (R : Type*) :
    Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0) R) =
      Nat.card (Matrix (D.GridIndex false 0 0 ⊕ Fin 1 × Fin (5 * 3 ^ D.e'))
        (D.GridIndex false 0 0) R) :=
  Nat.card_congr (Matrix.reindex (D.lowerChainGridEquivBlock 1) (Equiv.refl _))

/-- Rewriting the products over `columnFixingPlaces` on the right-hand side of
`ThetaLift.relIndex_residueLevel_mul_div_eq_prod_rallisResidueFactor` into explicit products over
`D.auxiliaryPrimePlaces` and `ξ.modulus`. -/
private theorem prod_columnFixingPlaces_rallis_eq
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) :
    let m := 2 ^ D.e
    let r := 3 ^ D.e'
    let t := 5 * r
    let w := ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus
    ((∏ a : D.auxiliaryPrimePlaces, (Nat.card (GL (D.GridIndex false 0 0) (𝔽 (w (.inl a)))) : ℚ)) *
        (∏ a : D.auxiliaryPrimePlaces,
          (Nat.card (GL (D.GridIndex false 0 0 ⊕ Fin 1 × Fin (5 * 3 ^ D.e'))
              (𝔽 (w (.inl a)))) : ℚ) /
            (Nat.card (Matrix (D.GridIndex false 0 0 ⊕ Fin 1 × Fin (5 * 3 ^ D.e'))
              (D.GridIndex false 0 0) (𝔽 (w (.inl a)))) : ℚ)) ^ m) *
      (∏ b : ξ.modulus, ThetaLift.rallisResidueFactor r t (Nat.card (𝔽 (w (.inr b))))) ^ m /
        (∏ b : ξ.modulus, (Nat.card (𝔽 (w (.inr b))) : ℚ)) ^ (m * r * t + m.choose 2 * t ^ 2) =
    ((∏ a : D.auxiliaryPrimePlaces, (Nat.card (GL (D.GridIndex false 0 0) (𝔽 a.val)) : ℚ)) *
        (∏ a : D.auxiliaryPrimePlaces,
          (Nat.card (GL (D.GridIndex false 0 1) (𝔽 a.val)) : ℚ) /
            (Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0) (𝔽 a.val)) : ℚ)) ^
          m) *
      (∏ v ∈ ξ.modulus, ThetaLift.rallisResidueFactor r t (Nat.card (𝔽 v))) ^ m /
        (∏ v ∈ ξ.modulus, (Nat.card (𝔽 v) : ℚ)) ^ (m * r * t + m.choose 2 * t ^ 2) := by
  intro m r t w
  have hc0 : (∏ a : D.auxiliaryPrimePlaces,
        (Nat.card (GL (D.GridIndex false 0 0) (𝔽 (w (.inl a)))) : ℚ)) =
      ∏ a : D.auxiliaryPrimePlaces, (Nat.card (GL (D.GridIndex false 0 0) (𝔽 a.val)) : ℚ) :=
    Finset.prod_congr rfl fun a _ ↦
      congrArg (fun v ↦ (Nat.card (GL (D.GridIndex false 0 0) (𝔽 v)) : ℚ))
        (ThetaLift.columnFixingPlaces_inl a)
  have hc1 : (∏ a : D.auxiliaryPrimePlaces,
        (Nat.card (GL (D.GridIndex false 0 0 ⊕ Fin 1 × Fin (5 * 3 ^ D.e')) (𝔽 (w (.inl a)))) : ℚ) /
        (Nat.card (Matrix (D.GridIndex false 0 0 ⊕ Fin 1 × Fin (5 * 3 ^ D.e'))
          (D.GridIndex false 0 0) (𝔽 (w (.inl a)))) : ℚ)) =
      ∏ a : D.auxiliaryPrimePlaces,
        (Nat.card (GL (D.GridIndex false 0 1) (𝔽 a.val)) : ℚ) /
          (Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0) (𝔽 a.val)) : ℚ) :=
    Finset.prod_congr rfl fun a _ ↦ by
      rw [← D.natCard_GL_gridIndex_eq 1, ← D.natCard_matrix_gridIndex_eq]
      exact congrArg (fun v ↦
        (Nat.card (GL (D.GridIndex false 0 1) (𝔽 v)) : ℚ) /
          (Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0) (𝔽 v)) : ℚ))
        (ThetaLift.columnFixingPlaces_inl a)
  have hqr : (∏ b : ξ.modulus, ThetaLift.rallisResidueFactor r t (Nat.card (𝔽 (w (.inr b))))) =
      ∏ v ∈ ξ.modulus, ThetaLift.rallisResidueFactor r t (Nat.card (𝔽 v)) := by
    rw [← Finset.prod_coe_sort ξ.modulus]
    exact Finset.prod_congr rfl fun b _ ↦
      congrArg (fun v ↦ ThetaLift.rallisResidueFactor r t (Nat.card (𝔽 v)))
        (ThetaLift.columnFixingPlaces_inr b)
  have hq : (∏ b : ξ.modulus, (Nat.card (𝔽 (w (.inr b))) : ℚ)) =
      ∏ v ∈ ξ.modulus, (Nat.card (𝔽 v) : ℚ) := by
    rw [← Finset.prod_coe_sort ξ.modulus]
    exact Finset.prod_congr rfl fun b _ ↦
      congrArg (fun v ↦ (Nat.card (𝔽 v) : ℚ)) (ThetaLift.columnFixingPlaces_inr b)
  rw [hc0, hc1, hqr, hq]

/-- **Normalized last-level index of the lower chain (rational form).** For every `m`-fold twist
`ξ`, the last-level index `[K₀ : J_ξ(Y_m)]` multiplied by `g₀ · g₁^m / g_m / D_mat^m` equals an
explicit chosen-place constant times
`(∏_{w ∈ ξ.modulus} rallisResidueFactor r t q_w)^m / Nm(ξ.modulus)^e`, where `r = 3 ^ D.e'`,
`t = 5 * r`, `m = 2 ^ D.e`, and `e = m * r * t + m.choose 2 * t ^ 2`. -/
theorem relIndex_chainLevel_mul_div_eq_prod_rallisResidueFactor
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) :
    let m := 2 ^ D.e
    let r := 3 ^ D.e'
    let t := 5 * r
    let I : ℚ := (D.chainLevel (D.lowerChainBlockNumber m) ξ).relIndex
      (integralAdelicUnitaryGroup E (D.GridIndex false 0 m))
    let g (j : ℕ) : ℚ := (D.lowerChainStepLevel ξ j).relIndex
      (integralAdelicUnitaryGroup E (D.GridIndex false 0 j))
    let D_mat : ℚ := Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0)
      (integralAdeles (𝓞 E) E ⧸
        completedIdeal E (D.triangleRayModulus false ξ).finitePart))
    I * g 0 * g 1 ^ m / g m / D_mat ^ m =
      ((∏ a : D.auxiliaryPrimePlaces, (Nat.card (GL (D.GridIndex false 0 0) (𝔽 a.val)) : ℚ)) *
          (∏ a : D.auxiliaryPrimePlaces,
            (Nat.card (GL (D.GridIndex false 0 1) (𝔽 a.val)) : ℚ) /
              (Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0) (𝔽 a.val)) : ℚ)) ^
            m) *
        (∏ w ∈ ξ.modulus, ThetaLift.rallisResidueFactor r t (Nat.card (𝔽 w))) ^ m /
          (∏ w ∈ ξ.modulus, (Nat.card (𝔽 w) : ℚ)) ^ (m * r * t + m.choose 2 * t ^ 2) := by
  intro m r t I g D_mat
  have hw := ThetaLift.columnFixingPlaces_injective (D.disjoint_auxiliaryPrimePlaces_modulus ξ)
  have hc := D.conjPlace_ne_columnFixingPlaces ξ
  have hmain := ThetaLift.relIndex_residueLevel_mul_div_eq_prod_rallisResidueFactor
    (N := D.GridIndex false 0 0) (T := Fin (5 * 3 ^ D.e')) m hw hc
  have hcardN : Fintype.card (D.GridIndex false 0 0) = r := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Bool.toNat_false, add_zero, zero_mul, r]
    exact D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow
  have hcardT : Fintype.card (Fin (5 * 3 ^ D.e')) = t := Fintype.card_fin _
  have hg_eq (j : ℕ) : g j = ∏ i : D.auxiliaryPrimePlaces ⊕ ξ.modulus,
      (Nat.card (GL (D.GridIndex false 0 0 ⊕ Fin j × Fin (5 * 3 ^ D.e'))
        (𝔽 (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i))) : ℚ) := by
    simp only [g, D.relIndex_lowerChainStepLevel ξ j, Nat.cast_prod, D.natCard_GL_gridIndex_eq]
  have hg0_eq : g 0 = ∏ i : D.auxiliaryPrimePlaces ⊕ ξ.modulus,
      (Nat.card (GL (D.GridIndex false 0 0)
        (𝔽 (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i))) : ℚ) := by
    simp only [g, D.relIndex_lowerChainStepLevel ξ 0, Nat.cast_prod]
  have hD_eq : D_mat = ∏ i : D.auxiliaryPrimePlaces ⊕ ξ.modulus,
      (Nat.card (Matrix (D.GridIndex false 0 0 ⊕ Fin 1 × Fin (5 * 3 ^ D.e'))
        (D.GridIndex false 0 0)
        (𝔽 (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i))) : ℚ) := by
    simp only [D_mat, D.natCard_matrix_quotient_triangleRayModulus_false ξ, Nat.cast_prod,
      D.natCard_matrix_gridIndex_eq]
  have hI_eq : I = ((residueLevel E (D.GridIndex false 0 0 ⊕ Fin m × Fin (5 * 3 ^ D.e'))
      (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus)
      (Subgroup.pi Set.univ (Sum.rec (fun _ ↦ ⊥) (fun b ↦
        blockTriangularGroup (𝔽 (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus
          (.inr b))) (Sum.elim (fun _ ↦ 0) (·.1.succ)))))).relIndex
      (integralAdelicUnitaryGroup E (D.GridIndex false 0 0 ⊕ Fin m × Fin (5 * 3 ^ D.e'))) : ℚ) :=
    congrArg Nat.cast (D.relIndex_chainLevel_eq_flagLevel ξ)
  rw [hI_eq, hg0_eq, hg_eq 1, hg_eq m, hD_eq]
  dsimp only at hmain
  rw [hcardN, hcardT] at hmain
  exact hmain.trans (D.prod_columnFixingPlaces_rallis_eq ξ)

/-- **Normalized last-level index in terms of `DescentPair.twistFactor`.** Over `ℂ`, for any
descent pair `O` with twist places `ξ.modulus` and ranks `(3 ^ D.e', 6 * 3 ^ D.e')`, the twist-place
numerator of `relIndex_chainLevel_mul_div_eq_prod_rallisResidueFactor` is
`O.twistFactor ^ (2 ^ D.e)`. -/
theorem relIndex_chainLevel_mul_div_eq_twistFactor
    {Φ : CMType E} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (O : ThetaLift.DescentPair Φ ι (6 * 3 ^ D.e'))
    (hcard : Fintype.card ι = 3 ^ D.e') (htwist : O.twist = ξ.modulus) :
    let m := 2 ^ D.e
    let r := 3 ^ D.e'
    let t := 5 * r
    let I : ℂ := (D.chainLevel (D.lowerChainBlockNumber m) ξ).relIndex
      (integralAdelicUnitaryGroup E (D.GridIndex false 0 m))
    let g (j : ℕ) : ℂ := (D.lowerChainStepLevel ξ j).relIndex
      (integralAdelicUnitaryGroup E (D.GridIndex false 0 j))
    let D_mat : ℂ := Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0)
      (integralAdeles (𝓞 E) E ⧸
        completedIdeal E (D.triangleRayModulus false ξ).finitePart))
    I * g 0 * g 1 ^ m / g m / D_mat ^ m =
      ((∏ a : D.auxiliaryPrimePlaces, (Nat.card (GL (D.GridIndex false 0 0) (𝔽 a.val)) : ℂ)) *
          (∏ a : D.auxiliaryPrimePlaces,
            (Nat.card (GL (D.GridIndex false 0 1) (𝔽 a.val)) : ℂ) /
              (Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0) (𝔽 a.val)) : ℂ)) ^
            m) *
        O.twistFactor ^ m /
          (∏ w ∈ ξ.modulus, (Nat.card (𝔽 w) : ℂ)) ^ (m * r * t + m.choose 2 * t ^ 2) := by
  intro m r t I g D_mat
  have hQ := congrArg (Rat.cast (K := ℂ))
    (D.relIndex_chainLevel_mul_div_eq_prod_rallisResidueFactor ξ)
  have hdiff : 6 * 3 ^ D.e' - Fintype.card ι = t := by omega
  have htw : O.twistFactor =
      ∏ w ∈ ξ.modulus, (ThetaLift.rallisResidueFactor r t (Nat.card (𝔽 w)) : ℂ) := by
    rw [O.twistFactor_eq_prod_rallisResidueFactor, hdiff, hcard, htwist]
  simpa only [I, g, D_mat, htw, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_prod,
    Rat.cast_natCast] using hQ

end IndexFactorization

end TauCeti.OneSidedBound.AdmissibleData
