/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Descent
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws

/-!
# The Fock datum of a descent pair at the infinite places

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) with hermitian space `W` of signs `ε`
and definite space `V = I_n`. The real points `y` of `U(V)`, the compact group `U(n)^Φ`, act on
the Fock variables `x_{τ,i,a}` (`i` in the basis of `V`, `a` in that of `W`) through the rows: by
`x_{τ,i,a} ↦ ∑_j (y_τ)_{j i} x_{τ,j,a}` if `ε_a = 1`, and by
`x_{τ,i,a} ↦ ∑_j (y_τ⁻¹)_{i j} x_{τ,j,a}` otherwise
(`TauCeti.ThetaLift.DescentPair.fockRowSubst`). This is the action of `(1, y)` in the real Weil
representation of the pair when the weight of `U(W)` is the number `r₋` of negative signs of `W`,
which is the weight of `ν_W = υ^{r₋}`.

This file shows that the Fock polynomial `P_ξ` (`TauCeti.ThetaLift.DescentPair.fockPoly`) is
equivariant for this action: the substitution by `y` sends `P_{star ξ}` to `P_{star (ρ(y) ξ)}`,
where `ρ = O.schurWeightRep` is the weight representation `z ↦ ρ_{c_O, e_O}(conj z)` of the forms
on `V`. Consequently `ω(1, y)` sends the Fock datum `v_{P_{star ξ}} ⊗ Ψ_bl ⊗ vac` to
`v_{P_{star (ρ(y) ξ)}} ⊗ Ψ_bl ⊗ vac`.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.fockRowSubst`: the substitution of the Fock variables by which a
  real point of `U(V)` acts.

## Main results

* `TauCeti.ThetaLift.DescentPair.detWeight_eq_neg_rowLen_minusShape`: `e_O` is minus the number of
  columns of `k⁻`.
* `TauCeti.ThetaLift.DescentPair.realPairWeil_one_polyVector`: `(1, y)` acts on polynomial Fock
  vectors by `fockRowSubst`.
* `TauCeti.ThetaLift.DescentPair.fockRowSubst_tensorPoly`: on the polynomial of a tensor,
  `fockRowSubst` is the Schur action of `y` on the first factor and of `y⁻ᵀ` on the second.
* `TauCeti.ThetaLift.DescentPair.fockMatrix_mul_kroneckerPi_schurRep`: `fockMatrix` intertwines
  the weight representation with these Schur actions.
* `TauCeti.ThetaLift.DescentPair.fockRowSubst_fockPoly_star`: the equivariance
  `P_{star ξ} ∘ y = P_{star (ρ(y) ξ)}`.
* `TauCeti.ThetaLift.DescentPair.pairWeilRep_ofInfinite_fockDatum_star`: `ω(1, y)` sends the Fock
  datum of `star ξ` to that of `star (ρ(y) ξ)`.

## Provenance

Adapted from `New.fockRowSubst`, `New.realPairWeil_one_polyVector`, `New.fockRowSubst_fockLetters`,
`New.DescentPair.fockRowSubst_tensorPoly`, `New.DescentPair.realPairWeil_fockPoly` and the real
part of `New.DescentPair.omega_fockDatum_star` in
`grh/src/New/UpperBound/Objects/AuxiliaryPair.lean` of lsernau/grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the intertwining comes from a chosen embedding
(`New.MixedCartanEmbedding.intertwines`); here it is `mixedCartanMatrix_mul_schurRep` at each
place.
-/

public noncomputable section

open MvPolynomial Matrix NumberField NumberField.IsCMField TauCeti.DualWeylModule
open TauCeti.adelicUnitaryGroup TauCeti.GlobalNumberFields
open scoped Kronecker

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {r : Type*}
  [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

local notation "E⁺" => maximalRealSubfield E

/-- The determinant weight `e_O` is minus the number of columns of the diagram of `k⁻`. -/
theorem detWeight_eq_neg_rowLen_minusShape (τ : InfinitePlace E) :
    O.detWeight τ = -((O.minusShape τ).rowLen 0 : ℤ) := by
  rw [detWeight_def, minusShape_def, YoungDiagram.rowLen_ofColCounts, Nat.cast_sum,
    ← Finset.Ico_succ_left_eq_Ioo, Order.succ_eq_add_one, zero_add]

/-- The substitution of the Fock variables by a real point `y` of `U(V)`: the variable
`x_{τ,i,a}` goes to `∑_j (y_τ)_{j i} x_{τ,j,a}` if the basis vector `a` of `W` has sign `1`, and
to `∑_j (y_τ⁻¹)_{i j} x_{τ,j,a}` otherwise, `y_τ` being read through `Φ_τ`. -/
def fockRowSubst (y : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) :
    MvPolynomial (InfinitePlace E × Fin n × r) ℂ →ₐ[ℂ]
      MvPolynomial (InfinitePlace E × Fin n × r) ℂ :=
  aeval fun c ↦ if O.signs c.2.2 = 1 then
      ∑ j, C ((Φ.unitaryAt c.1 1 y : GL (Fin n) ℂ) j c.2.1) * X (c.1, j, c.2.2)
    else ∑ j, C (((Φ.unitaryAt c.1 1 y : GL (Fin n) ℂ)⁻¹ : GL (Fin n) ℂ) c.2.1 j) *
      X (c.1, j, c.2.2)

/-- The image of a Fock variable under `fockRowSubst`. -/
theorem fockRowSubst_X (y : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
    (c : InfinitePlace E × Fin n × r) :
    O.fockRowSubst y (X c) = if O.signs c.2.2 = 1 then
      ∑ j, C ((Φ.unitaryAt c.1 1 y : GL (Fin n) ℂ) j c.2.1) * X (c.1, j, c.2.2)
    else ∑ j, C (((Φ.unitaryAt c.1 1 y : GL (Fin n) ℂ)⁻¹ : GL (Fin n) ℂ) c.2.1 j) *
      X (c.1, j, c.2.2) :=
  aeval_X _ _

/-- On the letters of sign `ε` (`fockLetters`), `fockRowSubst y` is the substitution
`prodMvPolynomialMulLeft` of `y_τᵀ` if `ε = 1`, and of `y_τ⁻¹` otherwise. -/
theorem fockRowSubst_fockLetters (y : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) (ε : ℤˣ)
    (F : MvPolynomial (Σ _ : InfinitePlace E, Fin n × Fin n) ℂ) :
    O.fockRowSubst y (O.fockLetters ε F) = O.fockLetters ε
      (prodMvPolynomialMulLeft (n := fun _ ↦ Fin n) (fun τ ↦
        if ε = 1 then ((Φ.unitaryAt τ 1 y : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ
        else (((Φ.unitaryAt τ 1 y : GL (Fin n) ℂ)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
        F) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun x ↦ ?_) F
  simp only [AlgHom.comp_apply, fockLetters_X, prodMvPolynomialMulLeft_X, map_sum, map_mul,
    fockRowSubst_X, algHom_C, algebraMap_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨hε, -⟩ := (Finset.mem_filter.1 ha).2
  subst hε
  split_ifs <;> simp

open Classical in
/-- **`fockRowSubst` on the polynomial of a tensor.** The substitution by `y` sends the polynomial
`tensorPoly v` of a tensor `v` of the Weyl modules of `k⁺` and `k⁻` to that of
`(S_{k⁺}(y) ⊗ S_{k⁻}(y⁻ᵀ)) v`, with `S_k` the Schur matrices (`schurMatrix`) over the places. -/
theorem fockRowSubst_tensorPoly (y : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
    (v : (∀ τ, BoundedSSYT n (O.plusShape τ)) × (∀ τ, BoundedSSYT n (O.minusShape τ)) → ℂ) :
    O.fockRowSubst y (O.tensorPoly v) = O.tensorPoly
      ((kroneckerPi (fun τ ↦ schurMatrix (O.plusShape τ)
          ((Φ.unitaryAt τ 1 y : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
        kroneckerPi (fun τ ↦ schurMatrix (O.minusShape τ)
          ((((Φ.unitaryAt τ 1 y : GL (Fin n) ℂ)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ)))
        *ᵥ v) := by
  -- Both sides are linear in `v`; on a basis tensor `tensorPoly` is a product of two polynomials,
  -- one in the letters of each sign.
  rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
  have hp : (Pi.single p (1 : ℂ) : _ → ℂ) = fun q ↦
      (Pi.single p.1 (1 : ℂ) : (∀ τ, BoundedSSYT n (O.plusShape τ)) → ℂ) q.1 *
        (Pi.single p.2 (1 : ℂ) : (∀ τ, BoundedSSYT n (O.minusShape τ)) → ℂ) q.2 := by
    ext q
    by_cases h₁ : q.1 = p.1 <;> by_cases h₂ : q.2 = p.2 <;>
      simp [Pi.single_apply, Prod.ext_iff, h₁, h₂]
  have hk {α β γ δ : Type} [Fintype β] [Fintype δ] (A : Matrix α β ℂ) (B : Matrix γ δ ℂ)
      (a : β → ℂ) (b : δ → ℂ) :
      (A ⊗ₖ B) *ᵥ (fun q ↦ a q.1 * b q.2) = fun q ↦ (A *ᵥ a) q.1 * (B *ᵥ b) q.2 := by
    ext q
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum,
      mul_mul_mul_comm]
  rw [hp, hk, tensorPoly_apply_mul, tensorPoly_apply_mul, map_mul, fockRowSubst_fockLetters,
    fockRowSubst_fockLetters, prodGramPoly_kroneckerPi_schurMatrix_mulVec,
    prodGramPoly_kroneckerPi_schurMatrix_mulVec]
  simp [(units_ne_neg_self (1 : ℤˣ)).symm]

open Classical in
/-- **`fockMatrix` intertwines the weight representation.** For `g` in `∏_τ GL_n(ℂ)`, the Fock
matrix carries `⊗_τ ρ_{c_O(τ), e_O(τ)}(g_τ)` (`schurRep`) to `S_{k⁺}(g) ⊗ S_{k⁻}(g⁻ᵀ)`. -/
theorem fockMatrix_mul_kroneckerPi_schurRep
    [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))] (g : InfinitePlace E → GL (Fin n) ℂ) :
    O.fockMatrix.map (Int.cast : ℤ → ℂ) *
        kroneckerPi (fun τ ↦ (schurRep (O.weightShape τ) (O.detWeight τ) (g τ) :
          Matrix (BoundedSSYT n (O.weightShape τ)) (BoundedSSYT n (O.weightShape τ)) ℂ)) =
      (kroneckerPi (fun τ ↦ schurMatrix (O.plusShape τ) (g τ : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
        kroneckerPi (fun τ ↦ schurMatrix (O.minusShape τ) ((g τ)⁻¹.valᵀ))) *
        O.fockMatrix.map (Int.cast : ℤ → ℂ) := by
  -- At each place this is `mixedCartanMatrix_mul_schurRep`, since `e_O = -#columns(k⁻)`.
  have hC (τ : InfinitePlace E) := mixedCartanMatrix_mul_schurRep (R := ℂ)
    (O.rowLen_zero_complementShape τ) (O.colLen_complementShape_add_colLen_minusShape τ)
    (O.rowLen_weightShape τ) (g τ)
  simp only [coe_schurRep_apply, ← detWeight_eq_neg_rowLen_minusShape, Int.coe_castRingHom] at hC
  have hF : O.fockMatrix.map (Int.cast : ℤ → ℂ) = (kroneckerPi fun τ ↦
      (mixedCartanMatrix (O.rowLen_zero_complementShape τ)
        (O.colLen_complementShape_add_colLen_minusShape τ) (O.rowLen_weightShape τ)).map
          (Int.cast : ℤ → ℂ)).submatrix (Equiv.arrowProdEquivProdArrow _ _ _).symm id := by
    ext p U
    simp [fockMatrix_apply, kroneckerPi_apply]
  simp only [coe_schurRep_apply, hF, kroneckerPi_kronecker_kroneckerPi, submatrix_mul_equiv]
  rw [← kroneckerPi_mul, ← funext hC, kroneckerPi_mul]
  exact (submatrix_mul _ _ _ id id Function.bijective_id).symm

section Weil

variable [DecidableEq (InfinitePlace E)]

/-- In tableau coordinates, the conjugate of `ρ(y) ξ`, for `ρ = O.schurWeightRep`, is the image
of the conjugate of `ξ` under `⊗_τ ρ_{c_O(τ), e_O(τ)}(y_τ)` (`schurRep`), `y_τ` being read
through `Φ_τ`. -/
theorem star_coords_schurWeightRep_apply [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))]
    (y : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
    (ξ : WeylCoord (fun _ : InfinitePlace E ↦ n) O.weightShape) :
    star (O.schurWeightRep y ξ).coords =
      kroneckerPi (fun τ ↦ (schurRep (O.weightShape τ) (O.detWeight τ)
        (Φ.unitaryAt τ 1 y : GL (Fin n) ℂ) :
          Matrix (BoundedSSYT n (O.weightShape τ)) (BoundedSSYT n (O.weightShape τ)) ℂ)) *ᵥ
        star ξ.coords := by
  rw [CMType.coords_schurWeightRep_apply, coe_prodSchurRep_eq_kroneckerPi]
  ext U
  simp only [schurRep_map, Pi.star_apply, mulVec, dotProduct, star_sum, star_mul',
    kroneckerPi_apply, star_prod, GeneralLinearGroup.map_apply, starRingEnd_apply, star_star]

/-- **Equivariance of the Fock polynomial.** For a real point `y` of `U(V)` and `ξ` in the Weyl
module of weight `(c_O, e_O)`, the substitution `fockRowSubst y` sends `P_{star ξ}` to
`P_{star (ρ(y) ξ)}`, where `ρ = O.schurWeightRep`. -/
theorem fockRowSubst_fockPoly_star [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))]
    (y : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
    (ξ : WeylCoord (fun _ : InfinitePlace E ↦ n) O.weightShape) :
    O.fockRowSubst y (O.fockPoly (star ξ.coords)) =
      O.fockPoly (star (O.schurWeightRep y ξ).coords) := by
  -- The instances of `DecidableEq (InfinitePlace E)` differ, so the last step is a `convert`.
  have h := congrArg (· *ᵥ star ξ.coords)
    (O.fockMatrix_mul_kroneckerPi_schurRep fun τ ↦ (Φ.unitaryAt τ 1 y : GL (Fin n) ℂ))
  simp only [← mulVec_mulVec] at h
  rw [star_coords_schurWeightRep_apply, fockPoly_apply, fockPoly_apply, fockRowSubst_tensorPoly]
  convert congrArg O.tensorPoly h.symm

/-- In the real Weil representation of `(W, V)` with weight `r₋` (the number of negative signs of
`W`) for `U(W)` and any weight `γ'` for `U(V)`, a real point `(1, y)` acts on the Fock vector of
a polynomial `P` as on the Fock vector of `fockRowSubst y P`. -/
theorem realPairWeil_one_polyVector (γ' : InfinitePlace E → ℤ)
    (y : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
    (P : MvPolynomial (InfinitePlace E × Fin n × r) ℂ) :
    realPairWeil Φ O.signs (1 : Fin n → ℤˣ) (fun _ ↦ (O.negCount : ℤ)) γ' (1, y)
        (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns 1 O.signs)) P) =
      Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns 1 O.signs))
        (O.fockRowSubst y P) := by
  rw [realPairWeil_polyVector_of_signBlocks Φ O.signs 1 _ γ' 1 y
    (fun _ i j h ↦ by simp [Matrix.one_apply_ne (fun hij : i = j ↦ h (congrArg O.signs hij))])
    (fun _ _ _ h ↦ absurd rfl h)]
  refine (congrArg₂ (· • ·) ?_ (congrArg _ ?_)).trans (one_smul ℂ _)
  · -- The block of `y_w` of sign `1` has exponent `0`, that of sign `-1` is empty, and `x = 1`.
    refine Finset.prod_eq_one fun w _ ↦ Finset.prod_eq_one fun σ _ ↦ ?_
    have : IsEmpty {i : Fin n // (1 : Fin n → ℤˣ) i = -1} :=
      ⟨fun i ↦ units_ne_neg_self 1 i.property⟩
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp [toBlock_one_self, negCount_def]
  · refine AlgHom.congr_fun (algHom_ext fun c ↦ ?_) P
    obtain ⟨w, a, b⟩ := c
    rw [linearSubst_X, fockRowSubst_X]
    simp only [Fintype.sum_prod_type, Pi.one_apply, map_one, coe_fockUnitaryAt,
      OneMemClass.coe_one, inv_one, Units.val_one, of_apply]
    by_cases hb : O.signs b = 1
    · simp [hb, Matrix.one_apply, apply_ite C, ite_mul, Finset.sum_ite_eq]
    · simp [hb, Ne.symm hb, Matrix.one_apply, apply_ite C, ite_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq']

/-- **`ω(1, y)` on the Fock datum.** For a real point `y` of `U(V)` and `ξ` in the Weyl module of
weight `(c_O, e_O)`, the Weil representation `ω_{ν_W, ν_V}` of `(1, y)` sends the Fock datum
`v_{P_{star ξ}} ⊗ Ψ_bl ⊗ vac` to `v_{P_{star (ρ(y) ξ)}} ⊗ Ψ_bl ⊗ vac`, where
`ρ = O.schurWeightRep`. -/
theorem pairWeilRep_ofInfinite_fockDatum_star
    [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))] (D : WeilData Φ) {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (y : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
    (ξ : WeylCoord (fun _ : InfinitePlace E ↦ n) O.weightShape) :
    D.pairWeilRep O.signs (1 : Fin n → ℤˣ) (O.charWAut D) (O.charVAut D) h₄ h₇
        (ofInfinite E O.signs 1, ofInfinite E 1 y) (O.fockDatum D (star ξ.coords)) =
      O.fockDatum D (star (O.schurWeightRep y ξ).coords) := by
  -- `ν_W = υ^{r₋}` has weight `r₋` on the norm-one ideles with trivial finite part.
  have ha (u : normOneIdeles E⁺ E) (hu : IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1) :
      ((O.charWAut D).val u : ℂ) = Φ.normOneWeightCharacter (fun _ ↦ (O.negCount : ℤ)) u := by
    have h := ((D.isSplitting.hasWeightTamePart_normOneRestriction (Q := ∅)).pow
      O.negCount).apply_of_toFiniteIdele_eq_one u hu
    have hw : (fun _ ↦ (O.negCount : ℤ)) = O.negCount • (1 : InfinitePlace E → ℤ) :=
      funext fun _ ↦ by simp
    rw [hw, ← h, charWAut_apply, charW_apply, _root_.pow_apply]
    simp only [Circle.toUnits_apply, Units.val_mk0]
  rw [fockDatum_eq_realIntegrated, fockDatum_eq_realIntegrated,
    D.pairWeilRep_ofInfinite_one_realIntegrated _ _ h₄ h₇ ha 0, realPairWeil_one_polyVector,
    fockRowSubst_fockPoly_star]

end Weil

end TauCeti.ThetaLift.DescentPair
