/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Lift
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Good.Projection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Reindex
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PadicComponents
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.ClassCount
import TauCeti.RepresentationTheory.LevelForms.GroupAlgebra

/-!
# Passage to good forms along the lower chain of theta lifts

Good forms are the source of the lower chain of theta lifts in the one-sided bound. To bound the
covolume of the lattice of their lifts from above one needs good forms whose lifts are integral and
short. Forms with integral, short lifts are first found at principal level; since
`D.goodProjTranslate` is surjective onto the good forms, the results below turn a family of such
forms spanning the principal-level forms into a family spanning the good forms, whose lifts are
still integral and whose length has grown by a controlled factor.

Replacing a principal-level form `z` on `Y₀` by its scaled good projection translate
`D.goodProjTranslate _ _ _ T s z = |G₀| · e₀ · (s · z)` interacts directly with the lower chain
`AdmissibleData.lowerChain` of `m = 2 ^ D.e` theta lifts from `Y₀` to the definite space `Y_m`:

* **Expansion into integral translates** (`exists_lowerChain_goodProjTranslate_apply`): for `υ`
  with trivial tame part at the chosen auxiliary places, by the `G₀`-equivariance of `lowerChain`
  (`exists_toRepresentation_lowerChain_eq_principalRep`), there is a family `γ : G₀ → K₀(Y_m)` of
  integral points, with prescribed reductions, such that the value of `lowerChain
  (goodProjTranslate s z)` at `g` is the sum over `t ∈ G₀` of `(|G₀| · e₀(t)) • (lowerChain z) (g *
  γ(t * s))`.
* **Preservation of gauge integrality** (`weylGauge_lowerChain_goodProjTranslate_le_one`): for `υ`
  with trivial tame part at the chosen auxiliary places, the coefficients `|G₀| · e₀(t)` are
  algebraic integers (`isIntegral_natCard_mul_goodIdempotent_coeff`) and the Weyl gauge is
  ultrametric and invariant under right multiplication by integral points, so gauge integrality of
  `c • lowerChain z` at every finite adelic point is preserved by `goodProjTranslate s`.
* **Archimedean class-sum bound** (`doubleCosetClassSum_norm_sq_lowerChain_goodProjTranslate_le`):
  under the same tame-part condition, and for characters `T w` injective on the relevant roots of
  unity, at the trivial twist the class count of the chain level on `Y_m` is at most `exp (x ^ 30)`
  and the product of the residue field orders at the chosen places is `(p₀ * p₁) ^ f`, so a
  pointwise squared-norm bound `exp B` on `σ`-conjugates of `lowerChain 1 z` yields a class-sum
  bound `exp (x ^ 99 + B)` after applying `goodProjTranslate s`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.exists_lowerChain_goodProjTranslate_apply`: expansion of
  `lowerChain (goodProjTranslate s z)` as a combination of right translates by integral points.
* `TauCeti.OneSidedBound.AdmissibleData.weylGauge_lowerChain_goodProjTranslate_le_one`:
  `goodProjTranslate` preserves gauge integrality of scaled lower-chain lifts.
* `TauCeti.OneSidedBound.AdmissibleData.doubleCosetClassSum_norm_sq_lowerChain_goodProjTranslate_le`:
  the class-sum squared-norm bound `exp (x ^ 99 + B)` for `goodProjTranslate` at the trivial twist.

## Attribution

Adapted from `New.Data.lowerChain_goodProjTranslate_apply`,
`New.Data.goodProjTranslate_mem_integralForms`, and `New.Data.normSqAt_goodProjTranslate_le` in
`grh/src/New/UpperBound/Size/ArchimedeanSize.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

noncomputable section

open IsDedekindDomain IsLocalRing Matrix MeasureTheory NumberField NumberField.IsCMField
open TauCeti.DualWeylModule TauCeti.GlobalNumberFields TauCeti.finiteAdelicUnitaryGroup
open TauCeti.integralAdelicUnitaryGroup (residueProj)
open scoped InnerProductSpace NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-- At the end of the lower chain, the rank is at most twice the final definite rank. -/
private theorem card_gridIndex_two_pow_le :
    Fintype.card (D.GridIndex false 0 (2 ^ D.e)) ≤
      2 * (3 ^ D.e' + 1 - 2 ^ D.e + 2 ^ D.e * (5 * 3 ^ D.e' + 1)) := by
  have h1 := D.chainLength_le_rank
  have h2 : Fintype.card (D.GridIndex false 0 (2 ^ D.e)) =
      3 ^ D.e' + 2 ^ D.e * (5 * 3 ^ D.e') := by simp [D.card_gridIndex]
  have h3 : 2 ^ D.e * (5 * 3 ^ D.e') + 2 ^ D.e = 2 ^ D.e * (5 * 3 ^ D.e' + 1) := by ring
  omega

/-! ### Expansion, gauge integrality, and archimedean size of `goodProjTranslate` on `lowerChain` -/

section LowerChain

variable [IsCMField (P.hostField (22 * D.e))]
  {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {D} (T_types : D.TriangleTypes)
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W'] {v : W'}

/-- The lower chain read as a linear map into functions on `G_f(Y_m)`. -/
private def lowerChainValue
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T_types.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T_types.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j)) :
    (D.gridSpace W 0 false 0 0).principalForms (T_types.μ false 0 0) (T_types.e false 0 0)
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ]
      finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)) → W' :=
  Submodule.subtype _ ∘ₗ Submodule.subtype _ ∘ₗ
    lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ

/-- `G₀`-equivariance of the lower chain on values: `s ∈ G₀` acts by right translation by an
integral point `γ s` reducing to `diag(s_w, 1)` at each auxiliary place `w` and to `1` at each
place of `ξ.modulus`. -/
private theorem exists_lowerChainValue_principalRep_apply
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T_types.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T_types.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e_υ : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e_υ 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j)) :
    ∃ γ : (∀ w : D.auxiliaryPrimePlaces,
        GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) →
        integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)),
      (∀ t, ∀ w : D.auxiliaryPrimePlaces, residueProj E _ w.val (γ t) =
        (D.lowerChainFirstBlock (2 ^ D.e)).extendGL _ (t w)) ∧
      (∀ t, ∀ w ∈ ξ.modulus, residueProj E _ w (γ t) = 1) ∧
      ∀ t z g, lowerChainValue h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ
          ((D.gridSpace W 0 false 0 0).principalRep (T_types.μ false 0 0) (T_types.e false 0 0)
            (D.residuePi_auxiliaryPrimePlaces_surjective _) t z) g =
        lowerChainValue h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ z (g * (γ t).val) := by
  choose γ hγC hγQ hγ using fun s ↦
    exists_toRepresentation_lowerChain_eq_principalRep h₄ h₇ W T_types hπ hu hi hv hμ he hυ ξ
      hχ θ hθ s
  refine ⟨γ, hγC, hγQ, fun t z g ↦ ?_⟩
  refine (congrArg (fun F ↦ F.val.val g) (hγ t z)).trans ?_
  rw [Subrepresentation.coe_toRepresentation_apply, Representation.coe_coind_apply]
  rfl

/-- **Expansion of `lowerChain` on `goodProjTranslate`.** Assuming `υ` has trivial tame part at
the chosen auxiliary places (`hυ`), there is a family of integral points `γ : G₀ → K₀(Y_m)`, with
`γ t` reducing to `diag(t_w, 1)` at each auxiliary place `w` and to `1` at each place of
`ξ.modulus`, such that for every `s ∈ G₀`, every principal-level form `z` on `Y₀`, and every
`g ∈ G_f(Y_m)`, the value at `g` of `lowerChain (goodProjTranslate s z)` is the sum over `t ∈ G₀`
of `(|G₀| · e₀(t)) • (lowerChain z)(g · γ(t · s))`. -/
theorem exists_lowerChain_goodProjTranslate_apply
    [Fintype (∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))]
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T_types.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T_types.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e_υ : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e_υ 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ) :
    ∃ γ : (∀ w : D.auxiliaryPrimePlaces,
        GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) →
        integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)),
      (∀ t, ∀ w : D.auxiliaryPrimePlaces, residueProj E _ w.val (γ t) =
        (D.lowerChainFirstBlock (2 ^ D.e)).extendGL _ (t w)) ∧
      (∀ t, ∀ w ∈ ξ.modulus, residueProj E _ w (γ t) = 1) ∧
      ∀ (s : ∀ w : D.auxiliaryPrimePlaces,
          GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
        (z : (D.gridSpace W 0 false 0 0).principalForms (T_types.μ false 0 0)
          (T_types.e false 0 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val))
        (g : finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))),
        (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ
            (D.goodProjTranslate (D.gridSpace W 0 false 0 0) (T_types.μ false 0 0)
              (T_types.e false 0 0) T s z).val).val.val g =
          ∑ t, ((Nat.card (∀ w : D.auxiliaryPrimePlaces,
              GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) *
              (D.goodIdempotent T (D.GridIndex false 0 0)).coeff t) •
            (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ z).val.val
              (g * (γ (t * s)).val) := by
  obtain ⟨γ, hγC, hγQ, hγ⟩ :=
    exists_lowerChainValue_principalRep_apply h₄ h₇ W T_types hπ hu hi hv hμ he hυ ξ hχ θ hθ
  refine ⟨γ, hγC, hγQ, fun s z g ↦ ?_⟩
  rw [coe_goodProjTranslate_apply, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  exact Representation.lift_card_nsmul_asAlgebraHom_apply _
    (lowerChainValue h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ) (γ := fun t ↦ (γ t).val)
    (D.goodIdempotent T _) s z (fun t g ↦ hγ t z g) g

/-- **Gauge integrality under `goodProjTranslate`.** Let `W' = WeylCoord (fun _ ↦ n) μ` and let
`eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n`. Assume `υ` has trivial tame part at the chosen
auxiliary places (`hυ`). For any characters `T w`, prime `p`, normed field `F` over `ℚ_[p]`,
embedding `j : ℂ →+* F`, scalar `c : ℂ`, `m`-fold twist `ξ`, and `s ∈ G₀`: if the scaled
lower-chain lift `c • lowerChain ξ z` has Weyl gauge at most `1` at every finite adelic point `g`,
then so does `c • lowerChain ξ (goodProjTranslate s z)`. -/
theorem weylGauge_lowerChain_goodProjTranslate_le_one
    {n : ℕ} (eqv : D.GridIndex false 0 (2 ^ D.e) ≃ Fin n)
    (μ : InfinitePlace E → YoungDiagram) [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    (e_wt : InfinitePlace E → ℤ)
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)))
      (WeylCoord (fun _ : InfinitePlace E ↦ n) μ)}
    {v : WeylCoord (fun _ : InfinitePlace E ↦ n) μ}
    (hπ : ∀ w : WeylCoord (fun _ : InfinitePlace E ↦ n) μ,
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : WeylCoord (fun _ : InfinitePlace E ↦ n) μ))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T_types.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T_types.e false 0 (2 ^ D.e) = fun z ↦
      (Module.finrank ℂ (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) : ℂ) * ⟪v, π z v⟫_ℂ)
    {e_υ : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e_υ 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ)
    {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (j : ℂ →+* F) (c : ℂ)
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
    (z : (D.gridSpace W 0 false 0 0).principalForms (T_types.μ false 0 0)
      (T_types.e false 0 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val))
    (h_int : ∀ g : finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)),
      weylGauge (N := fun _ ↦ n) j μ e_wt
        (padicComponents p fun τ ↦
          j.comp (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))
        (finiteAdelicUnitaryGroup.reindexEquiv E eqv g)
        (c • (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ z).val.val g).coords ≤ 1)
    (g : finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))) :
    weylGauge (N := fun _ ↦ n) j μ e_wt
      (padicComponents p fun τ ↦
        j.comp (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))
      (finiteAdelicUnitaryGroup.reindexEquiv E eqv g)
      (c • (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ
        (D.goodProjTranslate (D.gridSpace W 0 false 0 0) (T_types.μ false 0 0)
          (T_types.e false 0 0) T s z).val).val.val g).coords ≤ 1 := by
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  let : Fintype (∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) :=
    Fintype.ofFinite _
  obtain ⟨γ, -, -, hγ⟩ := exists_lowerChain_goodProjTranslate_apply h₄ h₇ W T_types hπ hu hi hv hμ
    he hυ ξ hχ θ hθ T
  have hval : (c • (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ
        (D.goodProjTranslate (D.gridSpace W 0 false 0 0) (T_types.μ false 0 0)
          (T_types.e false 0 0) T s z).val).val.val g).coords =
      ∑ t, ((Nat.card (∀ w : D.auxiliaryPrimePlaces,
          GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) : ℂ) *
          (D.goodIdempotent T (D.GridIndex false 0 0)).coeff t) •
        (c • (lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ ξ hχ θ hθ z).val.val
          (g * (γ (t * s)).val)).coords := by
    rw [hγ s z g, Finset.smul_sum, ← WeylCoord.toCoords_apply, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, map_smul, WeylCoord.toCoords_apply, WeylCoord.coords_smul, smul_comm]
  rw [hval]
  refine weylGauge_sum_smul_le_one _ Finset.univ (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · exact RingHom.mem_integralScalarSubring.mp
      (j.mem_integralScalarSubring_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
        (D.isIntegral_natCard_mul_goodIdempotent_coeff T t))
  · have hk_int : finiteAdelicUnitaryGroup.reindexEquiv E eqv (γ (t * s)).val ∈
        integralOn E (Fin n) (Set.range fun τ ↦ (j.comp
          (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ))).padicPrime p) :=
      integralAdelicUnitaryGroup_le_integralOn _
        ((finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff eqv).mpr
          (γ (t * s)).prop)
    rw [← weylGauge_padicComponents_mul p _ (finiteAdelicUnitaryGroup.reindexEquiv E eqv g) hk_int,
      ← map_mul]
    exact h_int (g * (γ (t * s)).val)

/-- **Archimedean class-sum bound for `goodProjTranslate` on `lowerChain`.** Assume each `T w` is
injective on the relevant roots of unity (`hT`) and `υ` has trivial tame part at the chosen
auxiliary places (`hυ`). At the trivial twist, for any `σ : ℂ ≃+* ℂ` and `σ`-semilinear map `c : W'
→ₛₗ[σ.toRingHom] E'` into a complex seminormed space `E'`, if `‖c ((lowerChain 1 z) g)‖ ^ 2 ≤ exp
B` for every finite adelic point `g`, then the class sum over `Γ(Y_m) \ G_f(Y_m) / J_1` of `‖c
((lowerChain 1 (goodProjTranslate s z)) g)‖ ^ 2` is at most `exp (x ^ 99 + B)`. -/
theorem doubleCosetClassSum_norm_sq_lowerChain_goodProjTranslate_le
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T_types.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T_types.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e_υ : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e_υ 1 υ)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
        D.gridChar υ (1 : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    {T : ∀ w : D.auxiliaryPrimePlaces,
      MulChar (AlgebraicClosure (ResidueField (w.val.adicCompletionIntegers E))) ℂ}
    (hT : ∀ w (Q : Polynomial (ResidueField (w.val.adicCompletionIntegers E))), Irreducible Q →
      Q.natDegree ≤ Fintype.card (D.GridIndex false 0 0) →
        Set.InjOn (T w) {y | y ^ (Nat.card (ResidueField (w.val.adicCompletionIntegers E)) ^
          Q.natDegree - 1) = 1})
    {E' : Type*} [SeminormedAddCommGroup E'] [Module ℂ E'] [IsBoundedSMul ℂ E']
    {σ : ℂ ≃+* ℂ} (c : W' →ₛₗ[σ.toRingHom] E')
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
    (z : (D.gridSpace W 0 false 0 0).principalForms (T_types.μ false 0 0)
      (T_types.e false 0 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val))
    {B : ℝ}
    (hB : ∀ g : finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)),
      ‖c ((lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ
        (1 : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) hχ θ hθ z).val.val g)‖ ^ 2 ≤
        Real.exp B) :
    doubleCosetClassSum
        (D.gridSpace W 0 false 0 (2 ^ D.e)).finiteRationalPoints
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) 1)
        (fun g ↦ ‖c ((lowerChain h₄ h₇ W T_types hπ hu hi hv hμ he υ
          (1 : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) hχ θ hθ
          (D.goodProjTranslate (D.gridSpace W 0 false 0 0) (T_types.μ false 0 0)
            (T_types.e false 0 0) T s z).val).val.val g)‖ ^ 2) ≤
      Real.exp ((x : ℝ) ^ 99 + B) := by
  obtain ⟨hfin_std, hclass_std⟩ :=
    D.finite_and_natCard_doubleCosetQuotient_standard_le_exp_of_principalUnitaryLevel_le
      D.card_gridIndex_two_pow_le
      (D.principalUnitaryLevel_le_chainLevel_one (D.lowerChainBlockNumber (2 ^ D.e)))
  rw [D.finiteRationalPoints_gridSpace_eq_standard_of_le W (Nat.sub_le _ _)]
  let : Fintype (∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) :=
    Fintype.ofFinite _
  -- Number the index set of `Y₀`, as the abstract bound is stated for `GL (Fin (3 ^ e'))`.
  let e₀ : D.GridIndex false 0 0 ≃ Fin (3 ^ D.e') :=
    Fintype.equivFinOfCardEq (by simp [D.card_gridIndex])
  let equiv : (∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) ≃
      (∀ w : D.auxiliaryPrimePlaces,
        GL (Fin (3 ^ D.e')) (ResidueField (w.val.adicCompletionIntegers E))) :=
    Equiv.piCongrRight fun _ ↦ (GeneralLinearGroup.reindex _ e₀).toEquiv
  obtain ⟨γ, -, -, hγ⟩ :=
    exists_lowerChainValue_principalRep_apply h₄ h₇ W T_types hπ hu hi hv hμ he hυ 1 hχ θ hθ
  simp only [coe_goodProjTranslate_apply, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  exact D.doubleCosetClassSum_norm_sq_lift_card_nsmul_asAlgebraHom_apply_le
    (fun w : D.auxiliaryPrimePlaces ↦ ResidueField (w.val.adicCompletionIntegers E))
    hclass_std D.prod_natCard_residueField_auxiliaryPrimePlaces.le equiv _
    (lowerChainValue h₄ h₇ W T_types hπ hu hi hv hμ he υ 1 hχ θ hθ) (γ := fun t ↦ (γ t).val)
    (D.isIdempotentElem_goodIdempotent hT) (D.goodIdempotent_mem_center T _) c s z
    (fun t g ↦ hγ t z g) hB

end LowerChain

end TauCeti.OneSidedBound.AdmissibleData
