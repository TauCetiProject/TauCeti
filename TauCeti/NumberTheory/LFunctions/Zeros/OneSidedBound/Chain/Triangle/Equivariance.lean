/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Triangle.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Unimodular
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Reduction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.Basic

/-!
# Integral points move through the lifts of the triangles

Let `L` be the lift of the triangle `z` from the node `(i, n)` to `(i, n + 1)` (`triangleLift`).
For an integral point `u` of the finite unitary group at `(i, n)`, reduce it modulo the triangle
modulus `𝔪`, extend the reduction by the identity along the embedding `GridIndex.castSucc` of the
node `(0, n)` into `(0, n + 1)`, and lift the extension to an integral point `k'` at `(i, n + 1)`;
this is possible since `𝔪` is conjugation-free. The pair `(u, k')` fixes the point datum of the
embedding, so it acts on the datum of the lift through the pair character `χ`, and
`R(k') ∘ L = c • L ∘ R(u)` for the scalar `c = χ(u, k')` of modulus `1` (when the datum is not an
arrow, `L = 0` and the law is trivial). At every place of `𝔪` at which `u` reduces to `1`, so does
`k'`.

For the triangle `false` this says that the lifts move with the integral points of the level of
the twist `ξ`, those reducing to `1` at the places of `ξ`; the lower chain is its row `0`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.toRepresentation_triangleLift_eq_smul`: the law
  `R(k) ∘ L = χ(u, k) • L ∘ R(u)` for integral points whose reductions intertwine the embedding.
* `TauCeti.OneSidedBound.AdmissibleData.exists_toRepresentation_triangleLift_eq_smul`: integral
  points move through the lift, keeping their level at the places of the triangle modulus.
* `TauCeti.OneSidedBound.AdmissibleData.exists_toRepresentation_triangleLift_false_eq_smul`:
  the lifts of the triangle `false`, among them the lower chain, move with the integral points of
  the level of `ξ`.

## Provenance

Adapted from `New.Data.exists_triangleRep_triangleLift_eq_smul` in
`src/New/Determinant/Chain/TriangleLifts.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), split into the
law of a given intertwining pair and the existence of the pair. The level statement at the places
of the modulus and the lower-chain statement
`exists_toRepresentation_triangleLift_false_eq_smul` have no counterpart there and are new.
-/

public section

noncomputable section

open Matrix MeasureTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} {D : AdmissibleData P vacuumBound x}

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

variable [IsCMField (P.hostField (22 * D.e))]
  {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  (T : D.TriangleTypes)

/-- **The law of an intertwining pair for the lift of the triangle.** Let `u` and `k` be integral
points at the nodes `(i, n)` and `(i, n + 1)` of the triangle `z` whose reductions `r` and `r'`
modulo the triangle ray modulus intertwine the embedding `f = GridIndex.castSucc` of `(0, n)` into
`(0, n + 1)`: `r' · 1_f = 1_f · r`. Then `R(k) ∘ L = χ(u, k) • L ∘ R(u)` for the lift `L` and the
pair character `χ` of the edge characters. -/
theorem toRepresentation_triangleLift_eq_smul {m : ℕ} {z : Bool} {i n : ℕ}
    {υ : U →ₜ* Circle} {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    {u : finiteAdelicUnitaryGroup E (D.GridIndex z 0 n)}
    (hu : u ∈ integralAdelicUnitaryGroup E (D.GridIndex z 0 n))
    {k : finiteAdelicUnitaryGroup E (D.GridIndex z 0 (n + 1))}
    (hk : k ∈ integralAdelicUnitaryGroup E (D.GridIndex z 0 (n + 1)))
    (h : (integralAdelicUnitaryReduction E _ (D.triangleRayModulus z ξ).finitePart ⟨k, hk⟩).val *
        (1 : Matrix (D.GridIndex z 0 (n + 1)) (D.GridIndex z 0 (n + 1)) _).submatrix id
          (ThetaLift.GridIndex.castSucc z (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (5 * 3 ^ D.e')
            0 n) =
      (1 : Matrix (D.GridIndex z 0 (n + 1)) (D.GridIndex z 0 (n + 1)) _).submatrix id
          (ThetaLift.GridIndex.castSucc z (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (5 * 3 ^ D.e')
            0 n) *
        (integralAdelicUnitaryReduction E _ (D.triangleRayModulus z ξ).finitePart ⟨u, hu⟩).val)
    (y : TriangleForm W T z i n) :
    ((D.gridSpace W i z 0 (n + 1)).formsOfType (T.μ z i (n + 1))
        (T.e z i (n + 1))).toRepresentation k (triangleLift h₄ h₇ W T z i n υ ξ hχ hθ y) =
      (WeilData.pairCharacter (D.gridSign z i 0 n) (D.gridSign z i 0 (n + 1))
          (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 n)) (hχ _))
          (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 (n + 1))) (hχ _))
          (adelicUnitaryGroup.ofFinite E _ u, adelicUnitaryGroup.ofFinite E _ k) : ℂ) •
        triangleLift h₄ h₇ W T z i n υ ξ hχ hθ
          (((D.gridSpace W i z 0 n).formsOfType (T.μ z i n) (T.e z i n)).toRepresentation u y) := by
  by_cases h_arr : (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).IsArrow (triangleMeasure W T z i n)
    (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1)) (triangleDatum W z i n ξ)
  swap
  · -- Otherwise the lift is `0`.
    simp [triangleLift_of_not_isArrow _ _ _ _ h_arr]
  rw [triangleLift_of_isArrow _ _ _ _ h_arr]
  refine h_arr.toRepresentation_formLift_of_eq_smul h_arr u k _ ?_ y
  -- The pair `(u, k)` acts on the datum through the pair character, and fixes the point datum.
  simp only [triangleKernel, WeilData.pairThetaKernel_omega, triangleDatum]
  rw [WeilData.pairWeilRep_ofFinite_modDatum W _ _ h₄ h₇ _ hu hk]
  congr 2
  funext r
  exact ThetaLift.pointDatum_kronecker_mulVec _ h r

/-- **Integral points move through the lift of the triangle, keeping their level.** For the lift
`L` from the node `(i, n)` to `(i, n + 1)` of the triangle `z` and every integral point `u` at
`(i, n)`, there are an integral point `k'` at `(i, n + 1)` and a scalar `c` of modulus `1` with
`R(k') ∘ L = c • L ∘ R(u)`, and `k'` reduces to `1` at every place of the triangle modulus at
which `u` reduces to `1`. For a given intertwining pair, `toRepresentation_triangleLift_eq_smul`
gives the scalar explicitly as the pair character. -/
theorem exists_toRepresentation_triangleLift_eq_smul {m : ℕ} {z : Bool} {i n : ℕ}
    {υ : U →ₜ* Circle} {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    {u : finiteAdelicUnitaryGroup E (D.GridIndex z 0 n)}
    (hu : u ∈ integralAdelicUnitaryGroup E (D.GridIndex z 0 n)) :
    ∃ k' : integralAdelicUnitaryGroup E (D.GridIndex z 0 (n + 1)), ∃ c : ℂ, ‖c‖ = 1 ∧
      (∀ w : HeightOneSpectrum (𝓞 E), D.triangleModulus z ξ ≤ w.asIdeal →
        integralAdelicUnitaryGroup.residueProj E _ w ⟨u, hu⟩ = 1 →
          integralAdelicUnitaryGroup.residueProj E _ w k' = 1) ∧
      ∀ y : TriangleForm W T z i n,
        ((D.gridSpace W i z 0 (n + 1)).formsOfType (T.μ z i (n + 1))
            (T.e z i (n + 1))).toRepresentation k' (triangleLift h₄ h₇ W T z i n υ ξ hχ hθ y) =
          c • triangleLift h₄ h₇ W T z i n υ ξ hχ hθ
            (((D.gridSpace W i z 0 n).formsOfType (T.μ z i n) (T.e z i n)).toRepresentation
              u y) := by
  set f := ThetaLift.GridIndex.castSucc z _ _ 0 n
  set red := integralAdelicUnitaryReduction E _ (D.triangleRayModulus z ξ).finitePart ⟨u, hu⟩
  -- Lift the extension of the reduction of `u` by the identity along `f`.
  obtain ⟨k', hk'⟩ := integralAdelicUnitaryReduction_surjective
    (Modulus.isConjFree_iff.mp (D.isConjFree_triangleRayModulus z ξ)) (f.extendGL _ red)
  refine ⟨k', _, WeilData.norm_pairCharacter (s := D.gridSign z i 0 n)
    (s' := D.gridSign z i 0 (n + 1))
    (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 n)) (hχ _))
    (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 (n + 1))) (hχ _))
    (adelicUnitaryGroup.ofFinite E _ u, adelicUnitaryGroup.ofFinite E _ k'.val),
    fun w hw hw1 ↦ ?_, fun y ↦ ?_⟩
  · -- At a place of the modulus, the reduction of `k'` is the extension by `1` of that of `u`.
    rw [← D.triangleRayModulus_finitePart z ξ] at hw
    rw [integralAdelicUnitaryGroup.residueProj_eq_map_integralAdelicUnitaryReduction hw] at hw1 ⊢
    -- `GeneralLinearGroup.map` is the `Units.map` in which `extendGL_map` is stated.
    simp only [Matrix.GeneralLinearGroup.map] at hw1 ⊢
    rw [hk', ← f.extendGL_map, hw1, map_one]
  · refine toRepresentation_triangleLift_eq_smul h₄ h₇ W T hu k'.prop ?_ y
    rw [Subtype.coe_eta, hk']
    exact f.coe_extendGL_mul_submatrix_one red

/-- **The lifts of the triangle `false` move with integral points of the level of the twist.** For
the lift `L` from the node `(i, n)` to `(i, n + 1)` of the triangle `false` and every integral point
`k` at `(i, n)` reducing to `1` at the places of the modulus of `ξ`, there are such a point `k'` at
`(i, n + 1)` and a scalar `c` of modulus `1` with `R(k') ∘ L = c • L ∘ R(k)`. The lower chain is
the row `i = 0`. -/
theorem exists_toRepresentation_triangleLift_false_eq_smul {m i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign false i 0 (n + 1)) (D.gridSign false i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i false 0 n).hom
        (D.gridSpace W i false 0 (n + 1))).rationalVectors θ}
    {k : finiteAdelicUnitaryGroup E (D.GridIndex false 0 n)}
    (hk : k ∈ residueLevel E (D.GridIndex false 0 n) (fun w : ξ.modulus ↦ w.val) ⊥) :
    ∃ k' ∈ residueLevel E (D.GridIndex false 0 (n + 1)) (fun w : ξ.modulus ↦ w.val) ⊥,
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ F : TriangleForm W T false i n,
        ((D.gridSpace W i false 0 (n + 1)).formsOfType (T.μ false i (n + 1))
            (T.e false i (n + 1))).toRepresentation k'
            (triangleLift h₄ h₇ W T false i n υ ξ hχ hθ F) =
          c • triangleLift h₄ h₇ W T false i n υ ξ hχ hθ
            (((D.gridSpace W i false 0 n).formsOfType (T.μ false i n)
              (T.e false i n)).toRepresentation k F) := by
  classical
  obtain ⟨hk₀, hkH⟩ := mem_residueLevel_iff.1 hk
  obtain ⟨k', c, hc, hlev, hF⟩ :=
    exists_toRepresentation_triangleLift_eq_smul h₄ h₇ W T (hχ := hχ) (hθ := hθ) hk₀
  refine ⟨k', coe_mem_residueLevel_iff.2 (Subgroup.mem_bot.2 (funext fun b ↦ ?_)), c, hc, hF⟩
  rw [integralAdelicUnitaryGroup.residuePi_apply]
  refine hlev b.val ?_ ?_
  · rw [triangleModulus_false, D.twistModulus_le_asIdeal_iff ξ one_ne_zero]
    exact Finset.mem_union_right _ b.property
  · have h := congrFun (Subgroup.mem_bot.1 hkH) b
    rwa [integralAdelicUnitaryGroup.residuePi_apply] at h

end TauCeti.OneSidedBound.AdmissibleData
