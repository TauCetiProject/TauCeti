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
modular forms on the definite terminal space `Y_m = D.gridSpace W 0 false 0 m` of last level
`J_ξ^last := D.chainLevel (D.lowerChainBlockNumber m) ξ` and character
`D.chainLevelChar (D.lowerChainBlockNumber m) ξ`. Throughout,
`J_ξ(Y_j) := D.lowerChainStepLevel ξ j` denotes the step level at stage `j` (identity reduction at
both auxiliary and twist places), with index `g_j := [K₀ : J_ξ(Y_j)]`.

This file supplies two concrete ingredients connecting the lower chain to the Gram operator of the
chain of theta lifts:

* **Class inner product and kernel reduction**: because `Y_m` is definite
  (`gridSign_lastPath_eq_one`) and the last level is free (`mackeySubgroup_chainLevel_eq_bot`),
  the class inner product of two images under `lowerChainAtLevel` equals
  `dim(W') · [K₀ : J_ξ^last]` times the Petersson inner product of their `lowerChainUpTo` scalar
  forms (`inner_lowerChainAtLevel`). Since `lowerChainAtLevel` is `lowerChain` restricted to its
  level and `lowerChain` is determined by its scalar coefficient `lowerChainUpTo`
  (`lowerChain_eq_iff`), `lowerChainAtLevel` has the same kernel and injectivity as
  `lowerChainUpTo` at the final stage `2 ^ D.e` (`lowerChainAtLevel_eq_zero_iff`,
  `lowerChainAtLevel_injective_iff`).
* **Normalized last-level index**: let `Q(ξ) := ξ.modulus`, `q_w := Nat.card (𝔽_w)` be the residue
  field cardinality at a place `w`, and `D_mat` be the number of `Y_1 × Y_0` matrices modulo
  `D.triangleRayModulus false ξ`. Specializing
  `ThetaLift.relIndex_residueLevel_mul_div_eq_prod_rallisResidueFactor` to `J_ξ^last` and
  `J_ξ(Y_j)` expresses `[K₀ : J_ξ^last] · g_0 · g_1^m / g_m / D_mat^m` as an explicit
  chosen-place constant times
  `(∏_{w ∈ Q(ξ)} rallisResidueFactor r t q_w)^m / (∏_{w ∈ Q(ξ)} q_w)^(m * r * t + m.choose 2 * t ^ 2)`
  (`relIndex_chainLevel_mul_div_eq_prod_rallisResidueFactor`), and over `ℂ` in terms of
  `O.twistFactor` for any descent pair `O` with twist places `ξ.modulus` and ranks `(r, r + t)`
  (`relIndex_chainLevel_mul_div_eq_twistFactor`).

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.finite_quotient_chainLevel_last`: every last-path node
  `D.gridSpace W 0 z j (2 ^ D.e)` has finitely many double-coset classes at `D.chainLevel blocks ξ`.
* `TauCeti.OneSidedBound.AdmissibleData.inner_lowerChainAtLevel`: the class inner product of
  `lowerChainAtLevel` in terms of the Petersson product of `lowerChainUpTo`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainAtLevel_eq_zero_iff`,
  `TauCeti.OneSidedBound.AdmissibleData.lowerChainAtLevel_injective_iff`: vanishing and injectivity
  of `lowerChainAtLevel` reduce to `lowerChainUpTo` at stage `2 ^ D.e`.
* `TauCeti.OneSidedBound.AdmissibleData.relIndex_lowerChainStepLevel`: the relative index of
  `D.lowerChainStepLevel ξ j` as a product of `GL` orders over the auxiliary and twist places.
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

/-- On any last-path definite space `D.gridSpace W 0 z j (2 ^ D.e)`, every last level
`D.chainLevel blocks ξ` has finitely many double-coset classes. -/
instance finite_quotient_chainLevel_last
    (W : WeilData (P.hostCMType (22 * D.e))) (z : Bool) (j : ℕ)
    (blocks : D.GridIndex z j (2 ^ D.e) → ℕ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) :
    Finite (DoubleCoset.Quotient
      ((D.gridSpace W 0 z j (2 ^ D.e)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (D.GridIndex z j (2 ^ D.e))))
      (D.chainLevel blocks ξ :
        Set (finiteAdelicUnitaryGroup E (D.GridIndex z j (2 ^ D.e))))) :=
  (show ∀ {s : D.GridIndex z j (2 ^ D.e) → ℤˣ}, s = 1 →
      ∀ (V : FramedHermitianSpace E s), Finite (DoubleCoset.Quotient
        (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (D.GridIndex z j (2 ^ D.e))))
        (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup E (D.GridIndex z j (2 ^ D.e)))))
    from fun hs V ↦ by subst hs; exact D.finite_quotient_chainLevel V blocks ξ)
    (D.gridSign_lastPath_eq_one z j) (D.gridSpace W 0 z j (2 ^ D.e))

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {D} (T : D.TriangleTypes)

/-- **Class inner product of `lowerChainAtLevel`.** On the definite terminal space `Y_m`, the class
inner product of `lowerChainAtLevel x` and `lowerChainAtLevel y` equals
`dim(W') · [K₀ : J_ξ^last]` times the Petersson inner product of their `lowerChainUpTo` scalar
forms at the final stage `2 ^ D.e`, where
`J_ξ^last = D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ`. -/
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
  let J := D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ
  let χ := D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ
  let := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassNormedAddCommGroup π.toRepresentation J χ
  let := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassInnerProductSpace π.toRepresentation J χ
  have hinner : ∀ {s : D.GridIndex false 0 (2 ^ D.e) → ℤˣ} (_ : s = 1)
      [CompactSpace (infiniteAdelicUnitaryGroup E s)] (V : FramedHermitianSpace E s)
      (π' : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E s) W')
      (_ : ∀ w : W', Continuous fun z : infiniteAdelicUnitaryGroup E s ↦ (π' z w : W'))
      (_ : π'.IsUnitary) (_ : π'.toRepresentation.IsIrreducible)
      [Fintype (DoubleCoset.Quotient
        (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))))
        (J : Set (finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)))))]
      (f g : V.algebraicModularFormsOfLevel (A := ℂ) (W := W') π'.toRepresentation J χ),
      letI := V.levelClassNormedAddCommGroup π'.toRepresentation J χ
      letI := V.levelClassInnerProductSpace π'.toRepresentation J χ
      ⟪f, g⟫_ℂ = (finrank ℂ W' : ℂ) *
        (J.relIndex (integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))) : ℂ) *
        adelicUnitaryGroup.petersson (V.rationalPoints.cutoffMeasure
            (adelicUnitaryGroup.prodHaar E s (haarProb (infiniteAdelicUnitaryGroup E s))))
          (Representation.adelicFunction π'.toRepresentation (innerSL ℂ v).toLinearMap f.val.val)
          (Representation.adelicFunction π'.toRepresentation
            (innerSL ℂ v).toLinearMap g.val.val) := by
    intro s hs _ V π' hπ' hu' hi' _ f g
    subst hs
    let := V.levelClassNormedAddCommGroup π'.toRepresentation J χ
    let := V.levelClassInnerProductSpace π'.toRepresentation J χ
    rw [V.levelClassInnerProductSpace_inner_eq_doubleCosetClassSum π'.toRepresentation J χ f g
        (fun q ↦ by rw [D.mackeySubgroup_chainLevel_eq_bot V _ ξ q.out, Subgroup.card_bot])]
    exact V.doubleCosetClassSum_inner_eq_mul_petersson π' hπ' hu' hi' hv
      (ThetaLift.isUnitaryLevel_lastLevel D.auxiliaryPrimePlaces ξ.modulus _) f.prop g.prop
  have h := hinner (D.gridSign_lastPath_eq_one false 0) (D.gridSpace W 0 false 0 (2 ^ D.e))
    π hπ hu hi (lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ x)
    (lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ y)
  have hcoeff (z) : Representation.adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap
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
@[simp]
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
  have heq : lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ x =
        lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ 0 ↔
      lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) x =
        lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) 0 := by
    rw [Subtype.ext_iff, coe_lowerChainAtLevel_apply, coe_lowerChainAtLevel_apply,
      ← Subtype.ext_iff, lowerChain_eq_iff, scalarCoefficient_lowerChain]
    simp only [DFunLike.coe_injective.eq_iff, Subtype.val_injective.eq_iff]
  simpa only [map_zero] using heq

/-- `lowerChainAtLevel` is injective if and only if `lowerChainUpTo` at stage `2 ^ D.e` is
injective. -/
@[simp]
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
  have heq (a b) :
      lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ a =
          lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ b ↔
        lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) a =
          lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) b := by
    rw [Subtype.ext_iff, coe_lowerChainAtLevel_apply, coe_lowerChainAtLevel_apply,
      ← Subtype.ext_iff, lowerChain_eq_iff, scalarCoefficient_lowerChain]
    simp only [DFunLike.coe_injective.eq_iff, Subtype.val_injective.eq_iff]
  exact ⟨fun h a b hab ↦ h ((heq a b).2 hab), fun h a b hab ↦ h ((heq a b).1 hab)⟩

end InnerProduct

/-! ### Normalized last-level index of the lower chain -/

section IndexFactorization

/-- Canonical equivalence reindexing `D.GridIndex false 0 j` to
`D.GridIndex false 0 0 ⊕ Fin j × Fin (5 * 3 ^ D.e')`. -/
private def lowerChainGridEquivBlock (j : ℕ) :
    D.GridIndex false 0 j ≃ D.GridIndex false 0 0 ⊕ Fin j × Fin (5 * 3 ^ D.e') :=
  Equiv.sumCongr (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _)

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

omit [IsCMField (P.hostField (22 * D.e))] in
/-- Reindexing `Nat.card (GL (D.GridIndex false 0 j) R)` along `lowerChainGridEquivBlock j`. -/
private theorem natCard_GL_gridIndex_eq (j : ℕ) (R : Type*) [CommRing R] :
    Nat.card (GL (D.GridIndex false 0 j) R) =
      Nat.card (GL (D.GridIndex false 0 0 ⊕ Fin j × Fin (5 * 3 ^ D.e')) R) :=
  Nat.card_congr (GeneralLinearGroup.reindex R (D.lowerChainGridEquivBlock j)).toEquiv

omit [IsCMField (P.hostField (22 * D.e))] in
/-- Reindexing `Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0) R)` along
`lowerChainGridEquivBlock 1`. -/
private theorem natCard_matrix_gridIndex_eq (R : Type*) :
    Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0) R) =
      Nat.card (Matrix (D.GridIndex false 0 0 ⊕ Fin 1 × Fin (5 * 3 ^ D.e'))
        (D.GridIndex false 0 0) R) :=
  Nat.card_congr (Matrix.reindex (D.lowerChainGridEquivBlock 1) (Equiv.refl _))

omit [IsCMField (P.hostField (22 * D.e))] in
/-- Reindexing along `lowerChainGridEquivBlock j` preserves the index of the block upper triangular
group at every place. -/
private theorem index_blockTriangularGroup_lowerChainBlockNumber (j : ℕ) (R : Type*) [CommRing R] :
    let N := D.GridIndex false 0 0
    let T := Fin (5 * 3 ^ D.e')
    (blockTriangularGroup R (D.lowerChainBlockNumber j)).index =
      (blockTriangularGroup R
        (Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin j × T → Fin (j + 1))).index := by
  intro N T
  have hval (x : D.GridIndex false 0 j) :
      ((Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin j × T → Fin (j + 1))
          (D.lowerChainGridEquivBlock j x)).val = D.lowerChainBlockNumber j x := by
    rcases x with n | ⟨p, _⟩ | ⟨l, b⟩
    · simp only [lowerChainGridEquivBlock, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
      rw [lowerChainBlockNumber_inl]
      rfl
    · exact p.elim0
    · simp only [lowerChainGridEquivBlock, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.emptySum_apply_inr, Sum.elim_inr, Fin.val_succ]
      rw [lowerChainBlockNumber_inr_inr]
  exact BlockTriangularGroup.index_eq_of_lt_iff (D.lowerChainGridEquivBlock j) fun x y ↦ by
    rw [Fin.lt_def, hval, hval]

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
  rw [chainLevel, ThetaLift.lastLevel_eq_residueLevel_pi, relIndex_residueLevel hw hc,
    relIndex_residueLevel hw hc, subgroup_index_pi_univ, subgroup_index_pi_univ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases i with
  | inl a =>
    simp only [H, Subgroup.index_bot]
    exact D.natCard_GL_gridIndex_eq m _
  | inr b =>
    -- `w (.inr b)` reduces definitionally to `b.val` (`columnFixingPlaces_inr`), and the
    -- residue-group type depends on the place so it cannot be rewritten.
    simp only [H]
    exact D.index_blockTriangularGroup_lowerChainBlockNumber m (𝔽 (w (.inr b)))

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
`ξ` with `m = 2 ^ D.e`, `r = 3 ^ D.e'`, and `t = 5 * r`, let
`J_ξ^last = D.chainLevel (D.lowerChainBlockNumber m) ξ`,
`g_j = [K₀ : D.lowerChainStepLevel ξ j]`, `D_mat` be the number of `Y_1 × Y_0` matrices modulo
`D.triangleRayModulus false ξ`, and `q_w = Nat.card (𝔽_w)` be the residue field cardinality at `w`.
Then `[K₀ : J_ξ^last] · g_0 · g_1^m / g_m / D_mat^m` equals an explicit chosen-place constant times
`(∏_{w ∈ ξ.modulus} rallisResidueFactor r t q_w)^m / (∏_{w ∈ ξ.modulus} q_w)^(m * r * t + m.choose 2 * t ^ 2)`. -/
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
