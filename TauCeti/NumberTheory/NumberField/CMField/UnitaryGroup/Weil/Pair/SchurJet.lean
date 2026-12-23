/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.Series
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.CoefficientPoly

/-!
# Theta values of Schur coefficient polynomials

Let `E` be a CM field with a CM type `Φ`, and consider the definite pair of the unitary groups
`U(1_n)`, `U(1_{n'})`, all signs being `+1`. (The first theta value below does not use the real
points and holds for all signs.) For a family `μ` of Young diagrams at the infinite
places of `E`, a covector `A` and a vector `ξ` in tableau coordinates, let
`P_{A,ξ} = A ⬝ᵥ S_μ(X) *ᵥ ξ` be the Schur coefficient polynomial
(`TauCeti.DualWeylModule.prodSchurCoeffPoly`) in the entries of `n' × n` matrices `X_w`, one for
each infinite place `w`. Write `ρ_e(x)` for the matrix of the weight `(μ, e)` at the entrywise
conjugates of the components of a real point `x`; it is the matrix of
`TauCeti.CMType.schurWeightRep` in tableau coordinates.

The real Weil action of the pair with weights `γ`, `γ'` sends the polynomial vector of `P_{A,ξ}` to
that of `P_{A ρ_γ(y⁻¹), ρ_{γ'}(x) ξ}`: real points move from the polynomial to the two vectors.
Hence, for a bounded linear form `θ` on the space of data, the values of `θ` on the translates of
`v_{P_{A,ξ}} ⊗ f` by the Weil representation of the pair are matrix coefficients of the Schur jet
matrix (`TauCeti.DualWeylModule.prodSchurJetMatrix`) of the jet series of translates of `f` by
finite points.

## Main results

* `TauCeti.realPairWeil_polyVector_prodSchurCoeffPoly`: the action of the real points on `P_{A,ξ}`.
* `TauCeti.WeilData.pow_mul_map_realIntegrated_polyVector_prodSchurCoeffPoly`:
  `c ^ |μ| · θ(v_{P_{A,ξ}} ⊗ f) = A ⬝ᵥ J *ᵥ ξ`, with `J` the Schur jet matrix of `J_c(f)`,
  for all signs.
* `TauCeti.WeilData.pow_mul_map_pairWeilRep_realIntegrated_polyVector_prodSchurCoeffPoly`:
  the same for the translates under the pair.

## Attribution

Adapted from `New.realPairWeil_schurCoeffPoly`, `New.schurJet_jetSeries_eq_smul` and
`New.theta_pairWeil_schurCoeffPoly` in `src/Lib/Weil/CompactLift/ThetaKernelDefs.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0),
which descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC). There the weight goes up from rank `n` to rank `n'`, columns of height `n` are
split off as powers of the determinant, and `θ` is the theta functional of the pair. Here one
family of diagrams serves both ranks, no condition relates `n` and `n'`, and `θ` is any bounded
linear form.
-/

public section
noncomputable section

open NumberField NumberField.IsCMField Matrix MvPolynomial
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.DualWeylModule

namespace TauCeti

open adelicUnitaryGroup

section RealPoints

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n n' : ℕ} (γ γ' : InfinitePlace E → ℤ) (μ : InfinitePlace E → YoungDiagram)
  [∀ w, DecidableEq (BoundedSSYT n (μ w))] [∀ w, DecidableEq (BoundedSSYT n' (μ w))]

/-- **Real points on Schur coefficient polynomials.** For the definite pair with signs `+1`, the
real Weil action of weights `γ`, `γ'` sends the polynomial vector of `P_{A,ξ}` to that of
`P_{A ρ_γ(y⁻¹), ρ_{γ'}(x) ξ}`, where `ρ_e` is the matrix of `TauCeti.CMType.schurWeightRep` of
weight `(μ, e)`. -/
theorem realPairWeil_polyVector_prodSchurCoeffPoly
    (x : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
    (y : infiniteAdelicUnitaryGroup E (1 : Fin n' → ℤˣ))
    (A : (∀ w, BoundedSSYT n' (μ w)) → ℂ) (ξ : (∀ w, BoundedSSYT n (μ w)) → ℂ) :
    realPairWeil Φ 1 1 γ γ' (x, y)
        (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns 1 1))
          (prodSchurCoeffPoly μ A ξ)) =
      Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns 1 1))
        (prodSchurCoeffPoly μ
          (A ᵥ* (prodSchurRep (N := fun _ ↦ n') μ γ fun w ↦
            GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt w 1 y⁻¹ : GL (Fin n') ℂ)).val)
          ((prodSchurRep (N := fun _ ↦ n) μ γ' fun w ↦
            GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt w 1 x : GL (Fin n) ℂ)).val *ᵥ
              ξ)) := by
  -- By unitarity the two factors of the substitution are entrywise conjugates.
  have hx (w : InfinitePlace E) := transpose_inv_fockUnitaryAt_one Φ w x
  have hy (w : InfinitePlace E) : (fockUnitaryAt Φ w 1 y : GL (Fin n') ℂ).valᵀ =
      (GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt w 1 y⁻¹ : GL (Fin n') ℂ)).val := by
    rw [← transpose_inv_fockUnitaryAt_one, map_inv, Subgroup.coe_inv, inv_inv]
  have hsubst := linearSubst_prodSchurCoeffPoly μ
    (fun w ↦ (fockUnitaryAt Φ w 1 y : GL (Fin n') ℂ).valᵀ)
    (fun w ↦ ((fockUnitaryAt Φ w 1 x : GL (Fin n) ℂ)⁻¹ : GL (Fin n) ℂ).valᵀ) A ξ
  simp only [transpose_apply] at hsubst
  -- So are the determinants.
  have hdx (w : InfinitePlace E) : (fockUnitaryAt Φ w 1 x : GL (Fin n) ℂ).val.det ^ (-γ' w) =
      (GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt w 1 x : GL (Fin n) ℂ)).val.det ^
        γ' w := by
    rw [← hx, det_transpose, coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', _root_.inv_zpow']
  have hdy (w : InfinitePlace E) : (fockUnitaryAt Φ w 1 y : GL (Fin n') ℂ).val.det ^ γ w =
      (GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt w 1 y⁻¹ : GL (Fin n') ℂ)).val.det ^
        γ w := by
    rw [← hy, det_transpose]
  rw [realPairWeil_polyVector_of_forall_eq Φ 1 1 γ γ' (ε := 1) (fun _ ↦ rfl) (fun _ ↦ rfl),
    hsubst]
  simp only [hx, hy, hdx, hdy, coe_prodSchurRep_apply, vecMul_smul, smul_mulVec, map_smul,
    LinearMap.smul_apply, smul_smul, Finset.prod_mul_distrib, Units.val_zpow_eq_zpow_val,
    GeneralLinearGroup.val_det_apply]
  ac_rfl

end RealPoints

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : ℕ} [DecidableEq (InfinitePlace E)] (μ : InfinitePlace E → YoungDiagram)

/-- **Theta values of Schur coefficient polynomials.** For a bounded linear form `θ` on the space
of data of a pair with any signs `s`, `s'`, `c ^ |μ| · θ(v_{P_{A,ξ}} ⊗ f)` is the coefficient at
`A` and `ξ` of the Schur jet matrix of the jet series `J_c(f)`, where `|μ|` is the total number of
boxes. -/
theorem pow_mul_map_realIntegrated_polyVector_prodSchurCoeffPoly
    {s : Fin n → ℤˣ} {s' : Fin n' → ℤˣ}
    (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (c : ℂ) (A : (∀ w, BoundedSSYT n' (μ w)) → ℂ)
    (ξ : (∀ w, BoundedSSYT n (μ w)) → ℂ) (f : W.spaceOfData (pairSigns s' s)) :
    c ^ (∑ w, (μ w).card) * θ (W.realIntegrated (pairSigns s' s)
        (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns s' s))
          (prodSchurCoeffPoly μ A ξ)) f) =
      A ⬝ᵥ prodSchurJetMatrix μ (W.jetSeries θ c f) *ᵥ ξ := by
  rw [← jetPairing_prodSchurCoeffPoly,
    W.jetPairing_jetSeries_of_isHomogeneous (isHomogeneous_prodSchurCoeffPoly μ A ξ)]

variable (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {γ γ' : InfinitePlace E → ℤ}
  [∀ w, DecidableEq (BoundedSSYT n (μ w))] [∀ w, DecidableEq (BoundedSSYT n' (μ w))]

/-- **Theta values of Schur coefficient polynomials on the pair.** Suppose `a` has weight `γ` and
`b` has weight `γ'` on norm-one ideles with trivial finite part. For `g = (x, k)`, `h = (y, k')`,
`c ^ |μ| · θ(ω_{a,b}(g, h)(v_{P_{A,ξ}} ⊗ f))` is the coefficient at `A ρ_γ(y⁻¹)` and
`ρ_{γ'}(x) ξ` of the Schur jet matrix of the jet series `J_c(ω_{a,b}((1, k), (1, k')) f)`, where
`ρ_e` is the matrix of `TauCeti.CMType.schurWeightRep` of weight `(μ, e)`. -/
theorem pow_mul_map_pairWeilRep_realIntegrated_polyVector_prodSchurCoeffPoly
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    (θ : W.spaceOfData (pairSigns (1 : Fin n' → ℤˣ) (1 : Fin n → ℤˣ)) →L[ℂ] ℂ) (c : ℂ)
    (p : adelicUnitaryGroup E (1 : Fin n → ℤˣ) × adelicUnitaryGroup E (1 : Fin n' → ℤˣ))
    (A : (∀ w, BoundedSSYT n' (μ w)) → ℂ) (ξ : (∀ w, BoundedSSYT n (μ w)) → ℂ)
    (f : W.spaceOfData (pairSigns (1 : Fin n' → ℤˣ) (1 : Fin n → ℤˣ))) :
    c ^ (∑ w, (μ w).card) * θ (W.pairWeilRep 1 1 a b h₄ h₇ p
        (W.realIntegrated (pairSigns 1 1)
          (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns 1 1))
            (prodSchurCoeffPoly μ A ξ)) f)) =
      (A ᵥ* (prodSchurRep (N := fun _ ↦ n') μ γ fun w ↦ GeneralLinearGroup.map (starRingEnd ℂ)
          (Φ.unitaryAt w 1 (infinitePart E 1 p.2)⁻¹ : GL (Fin n') ℂ)).val) ⬝ᵥ
        prodSchurJetMatrix μ (W.jetSeries θ c (W.pairWeilRep 1 1 a b h₄ h₇
          (ofFinite E 1 (adelicUnitaryGroup.finitePart E 1 p.1),
            ofFinite E 1 (adelicUnitaryGroup.finitePart E 1 p.2)) f)) *ᵥ
        ((prodSchurRep (N := fun _ ↦ n) μ γ' fun w ↦ GeneralLinearGroup.map (starRingEnd ℂ)
          (Φ.unitaryAt w 1 (infinitePart E 1 p.1) : GL (Fin n) ℂ)).val *ᵥ ξ) := by
  rw [W.pairWeilRep_realIntegrated a b h₄ h₇ ha hb, realPairWeil_polyVector_prodSchurCoeffPoly,
    pow_mul_map_realIntegrated_polyVector_prodSchurCoeffPoly]

end WeilData

end TauCeti
