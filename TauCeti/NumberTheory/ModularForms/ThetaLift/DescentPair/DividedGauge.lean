/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Fock
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Reindex
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.DividedLattice
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Denominator exponents and `p`-adic gauge bounds for Cartan products

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) over a CM field `E` with CM type `Φ`
and definite space `V = I_n`, split along `ε : Fin N₁ ⊕ Fin N₂ ≃ Fin n` into `V'' = I_{N₁}` and
`V° = I_{N₂}`. For a divided lattice `γ` at the chosen places of `O` such that at each chosen place
the `V''`-columns of `ϖ • γ⁻¹` (after an invertible change of columns modulo `ϖ²`) are killed by
`ϖ` modulo `ϖ²` outside a finset `S ⊆ Fin N₁`, this file bounds the `p`-adic Weyl gauge of the
multi-place Cartan product of a vector `y` of weight `k⁺` on `V''` and a vector `η` of weight `k⁻`
on `V°` at the point `diag(h, h') * γ`.

For any nonzero natural number `M` lying in the ideal `(ϖ)` at each chosen place, the unrestricted
bound (`TauCeti.ThetaLift.DescentPair.weylGauge_prodCartanProduct_le_rowLen`) gives exponent
`∑_τ (#S · (plusShape τ).rowLen 0 + N₂ · (minusShape τ).rowLen 0)`. The denominator exponent
(`TauCeti.ThetaLift.DescentPair.denominatorExponent`) is
`∑_τ (a · #{columns of k⁺(τ) of height < N₁} + N₂ · #{columns of k⁻(τ) of height < N₂})`.
When `k⁺` has no columns of height `≥ N₁` and `k⁻` has no columns of height `≥ N₂`, taking
`a = #S` matches the two exponents, so the `p`-adic gauge of the Cartan product at
`diag(h, h') * γ` is at most `‖M‖⁻¹ ^ O.denominatorExponent S.card N₁ N₂` times the gauge of `y`
at `h` and the gauge of `star η` at `h'` through the conjugate embedding
(`TauCeti.ThetaLift.DescentPair.weylGauge_prodCartanProduct_le`).

## Main definitions

* `TauCeti.ThetaLift.DescentPair.denominatorExponent`: the denominator exponent for a splitting
  into blocks of sizes `N₁` and `N₂` with `a` divided directions in the first block.

## Main results

* `TauCeti.ThetaLift.DescentPair.denominatorExponent_eq_sum_rowLen`: when `k⁺` has no columns of
  height `≥ N₁` and `k⁻` has no columns of height `≥ N₂`, `denominatorExponent` equals
  `∑_τ (a * (plusShape τ).rowLen 0 + N₂ * (minusShape τ).rowLen 0)`.
* `TauCeti.ThetaLift.DescentPair.weylGauge_prodCartanProduct_le_rowLen`: the `p`-adic gauge bound
  for the multi-place Cartan product in terms of `(plusShape τ).rowLen 0` and
  `(minusShape τ).rowLen 0`, without column-height restrictions.
* `TauCeti.ThetaLift.DescentPair.weylGauge_prodCartanProduct_le`: the `p`-adic gauge bound with
  exponent `O.denominatorExponent S.card N₁ N₂` when `k⁺` and `k⁻` have no columns of height `≥ N₁`
  and `≥ N₂`, respectively.

## Attribution

Adapted from `New.Rows.DividedSplitting.denominatorExponent` and
`New.Rows.DividedSplitting.weylGauge_cartanProduct_le` in
`src/New/OneLift/ComparisonOperator/GluedForms.lean` of the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descending from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the
divided lattice is stated place by place (`TauCeti.finiteAdelicUnitaryGroup.IsDividedLattice`),
the Cartan product uses an arbitrary integer left inverse of `O.fockMatrix`, and the bound is
first proved in terms of `rowLen 0` without assuming column-height restrictions.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {r : Type*}
  [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The **denominator exponent** of a splitting `V = I_{N₁} ⊕ I_{N₂}` with `a` divided directions
in the first block: at each infinite place `τ`, `a` times the number of columns of `k⁺(τ)` of
height below `N₁` plus `N₂` times the number of columns of `k⁻(τ)` of height below `N₂`. -/
def denominatorExponent (a N₁ N₂ : ℕ) : ℕ :=
  ∑ τ : InfinitePlace E,
    (a * ∑ h ∈ Finset.range N₁, O.colsPlus τ h +
      N₂ * ∑ h ∈ Finset.range N₂, O.colsMinus τ h)

/-- Defining formula for `denominatorExponent`. -/
theorem denominatorExponent_def (a N₁ N₂ : ℕ) :
    O.denominatorExponent a N₁ N₂ =
      ∑ τ : InfinitePlace E,
        (a * ∑ h ∈ Finset.range N₁, O.colsPlus τ h +
          N₂ * ∑ h ∈ Finset.range N₂, O.colsMinus τ h) :=
  (rfl)

/-- When `k⁺` has no columns of height `≥ N₁` and `k⁻` has no columns of height `≥ N₂`, the
denominator exponent counts all columns of `plusShape` and `minusShape` at each infinite place. -/
theorem denominatorExponent_eq_sum_rowLen (a N₁ N₂ : ℕ)
    (hplus : ∀ τ h, N₁ ≤ h → O.colsPlus τ h = 0)
    (hminus : ∀ τ h, N₂ ≤ h → O.colsMinus τ h = 0) :
    O.denominatorExponent a N₁ N₂ =
      ∑ τ : InfinitePlace E,
        (a * (O.plusShape τ).rowLen 0 + N₂ * (O.minusShape τ).rowLen 0) := by
  have hsum (c : ℕ → ℕ) (hc0 : ∀ {i}, i ∉ Set.Ioo 0 n → c i = 0) (N : ℕ)
      (hN : ∀ h, N ≤ h → c h = 0) :
      ∑ h ∈ Finset.range N, c h = (YoungDiagram.ofColCounts n c).rowLen 0 := by
    rw [YoungDiagram.rowLen_ofColCounts]
    exact Finset.sum_congr_of_eq_on_inter
      (fun h _ hh ↦ hc0 (by simpa using hh))
      (fun h _ hh ↦ hN h (not_lt.mp (by simpa using hh)))
      (fun _ _ _ ↦ rfl)
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [plusShape_def, minusShape_def,
    hsum (O.colsPlus τ) (O.colsPlus_eq_zero_of_notMem τ) N₁ (hplus τ),
    hsum (O.colsMinus τ) (O.colsMinus_eq_zero_of_notMem τ) N₂ (hminus τ)]

/-- Cartan transport identity for `prodSchurRep O.weightShape O.detWeight` applied to the base
change of `prodCartanProduct` along `j : ℂ →+* F`. -/
private theorem prodSchurRep_mulVec_map_prodCartanProduct_eq [DecidableEq (InfinitePlace E)]
    {N₁ N₂ : ℕ} (ε : Fin N₁ ⊕ Fin N₂ ≃ Fin n)
    [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))]
    {L : Matrix (∀ τ, BoundedSSYT n (O.weightShape τ))
      ((∀ τ, BoundedSSYT n (O.plusShape τ)) × (∀ τ, BoundedSSYT n (O.minusShape τ))) ℤ}
    (hL : L * O.fockMatrix = 1)
    {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
    (g : finiteAdelicUnitaryGroup E (Fin n))
    (y : (∀ τ, BoundedSSYT N₁ (O.plusShape τ)) → ℂ)
    (η : (∀ τ, BoundedSSYT N₂ (O.minusShape τ)) → ℂ) :
    let σ := fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))
    let σ_conj := fun τ : InfinitePlace E ↦
      (j.comp (starRingEnd ℂ)).comp (ComplexEmbedding.conjugate (Φ.embedding τ))
    (prodSchurRep (N := fun _ ↦ n) O.weightShape O.detWeight (padicComponents p σ g⁻¹)).val *ᵥ
        (j ∘ prodCartanProduct (L.map (Int.castRingHom ℂ))
          (fun _ ↦ (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℂ).submatrix ε.symm Sum.inl)
          (fun _ ↦ (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℂ).submatrix ε.symm Sum.inr)
          y η) =
      L.map (Int.castRingHom F) *ᵥ fun p' ↦
        (prodSchurMatrix O.plusShape
            (fun τ ↦ (padicComponents p σ g⁻¹ τ).val.submatrix id (ε ∘ Sum.inl)) *ᵥ (j ∘ y)) p'.1 *
          (prodSchurMatrix O.minusShape
            (fun τ ↦ (padicComponents p σ_conj g⁻¹ τ).val.submatrix id (ε ∘ Sum.inr)) *ᵥ
              ((j.comp (starRingEnd ℂ)) ∘ star η)) p'.2 := by
  classical
  intro σ σ_conj
  have hfock : O.fockMatrix = prodMixedCartanMatrix (N := fun _ ↦ n) O.rowLen_zero_complementShape
      O.colLen_complementShape_add_colLen_minusShape O.rowLen_weightShape := by
    ext p' U; simp only [fockMatrix_apply, prodMixedCartanMatrix_apply]
  have hLF : L.map (Int.castRingHom F) *
      (prodMixedCartanMatrix (N := fun _ ↦ n) O.rowLen_zero_complementShape
        O.colLen_complementShape_add_colLen_minusShape O.rowLen_weightShape).map
        (Int.castRingHom F) = 1 := by
    rw [← hfock, ← Matrix.map_mul, hL, Matrix.map_one _ (map_zero _) (map_one _)]
  have htr (τ : InfinitePlace E) :
      (padicComponents p σ g⁻¹ τ)⁻¹.valᵀ = (padicComponents p σ_conj g⁻¹ τ).val := by
    rw [← Pi.inv_apply, ← map_inv, inv_inv]
    exact (padicComponents_inv_comp_conj p j
      (fun τ ↦ ComplexEmbedding.conjugate (Φ.embedding τ)) g τ).symm
  rw [funext O.detWeight_eq_neg_rowLen_minusShape, map_prodCartanProduct,
    show (L.map (Int.castRingHom ℂ)).map j = L.map (Int.castRingHom F) by ext; simp]
  simp_rw [Matrix.map_submatrix_one]
  rw [prodSchurRep_mulVec_prodCartanProduct O.rowLen_zero_complementShape
    O.colLen_complementShape_add_colLen_minusShape O.rowLen_weightShape (fun _ ↦ ε) hLF,
    prodCartanProduct_def]
  simp_rw [htr, Matrix.mul_submatrix_one ε.symm Sum.inl, Matrix.mul_submatrix_one ε.symm Sum.inr,
    Equiv.symm_symm, show j ∘ η = (j.comp (starRingEnd ℂ)) ∘ star η by ext T; simp]

/-- **Gauge bound for the Cartan product at a divided lattice (in terms of `rowLen 0`).**
Let `ε : Fin N₁ ⊕ Fin N₂ ≃ Fin n` split the indices of `V = I_n`, let `L` be an integer left
inverse of `O.fockMatrix`, and let `γ` be a divided lattice at the chosen places `O.chosen` for
`ϖ`, such that at each chosen place the `(ε ∘ Sum.inl)`-columns of `ϖ • γ⁻¹` outside `S` are
killed by `ϖ` modulo `ϖ²` after an invertible change of columns. For any nonzero natural number
`M` lying in `(ϖ)` at every chosen place, the `p`-adic Weyl gauge of the multi-place Cartan product
of `y` and `η` at `diag(h, h') * γ` is at most
`‖M‖⁻¹ ^ ∑_τ (#S * (plusShape τ).rowLen 0 + N₂ * (minusShape τ).rowLen 0)` times the gauge of `y`
at `h` and the gauge of `star η` at `h'` through the conjugate embedding `j ∘ conj`. -/
theorem weylGauge_prodCartanProduct_le_rowLen [DecidableEq (InfinitePlace E)]
    {N₁ N₂ : ℕ} (ε : Fin N₁ ⊕ Fin N₂ ≃ Fin n)
    [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))]
    [∀ τ, DecidableEq (BoundedSSYT N₁ (O.plusShape τ))]
    [∀ τ, DecidableEq (BoundedSSYT N₂ (O.minusShape τ))]
    {L : Matrix (∀ τ, BoundedSSYT n (O.weightShape τ))
      ((∀ τ, BoundedSSYT n (O.plusShape τ)) × (∀ τ, BoundedSSYT n (O.minusShape τ))) ℤ}
    (hL : L * O.fockMatrix = 1)
    {ϖ : ∀ w : O.chosen, w.val.adicCompletionIntegers E}
    {γ : finiteAdelicUnitaryGroup E (Fin n)} (hγ : IsDividedLattice Subtype.val ϖ γ)
    {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
    {M : ℕ} [NeZero M]
    (hM : ∀ w : O.chosen, (M : w.val.adicCompletionIntegers E) ∈ Ideal.span {ϖ w})
    {S : Finset (Fin N₁)}
    (hS : ∀ w : O.chosen, ∃ K : GL (Fin N₁) (w.val.adicCompletionIntegers E ⧸ Ideal.span {ϖ w ^ 2}),
      ∀ (a : Fin n) (b : Fin N₁), b ∉ S →
        Ideal.Quotient.mk (Ideal.span {ϖ w ^ 2}) (ϖ w) *
          ((((hγ.scaledProjInv w).submatrix id (ε ∘ Sum.inl)).map
            (Ideal.Quotient.mk (Ideal.span {ϖ w ^ 2})) * K.val :
              Matrix (Fin n) (Fin N₁) _) a b) = 0)
    (h : finiteAdelicUnitaryGroup E (Fin N₁)) (h' : finiteAdelicUnitaryGroup E (Fin N₂))
    (y : (∀ τ, BoundedSSYT N₁ (O.plusShape τ)) → ℂ)
    (η : (∀ τ, BoundedSSYT N₂ (O.minusShape τ)) → ℂ) :
    let σ := fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))
    let σ_conj := fun τ : InfinitePlace E ↦
      (j.comp (starRingEnd ℂ)).comp (ComplexEmbedding.conjugate (Φ.embedding τ))
    weylGauge (N := fun _ ↦ n) j O.weightShape O.detWeight (padicComponents p σ)
        (reindexEquiv E ε (sumHom E (Fin N₁) (Fin N₂) (h, h')) * γ)
        (prodCartanProduct (L.map (Int.castRingHom ℂ))
          (fun _ ↦ (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℂ).submatrix ε.symm Sum.inl)
          (fun _ ↦ (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℂ).submatrix ε.symm Sum.inr)
          y η) ≤
      ‖(M : F)‖⁻¹ ^ (∑ τ : InfinitePlace E,
          (S.card * (O.plusShape τ).rowLen 0 + N₂ * (O.minusShape τ).rowLen 0)) *
        (weylGauge (N := fun _ ↦ N₁) j O.plusShape 0 (padicComponents p σ) h y *
          weylGauge (N := fun _ ↦ N₂) (j.comp (starRingEnd ℂ)) O.minusShape 0
            (padicComponents p σ_conj) h' (star η)) := by
  classical
  intro σ σ_conj
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  have hconj : ∀ w₁ w₂ : O.chosen, w₁.val.conjPlace ≠ w₂.val := fun w₁ w₂ heq ↦
    O.conjPlace_notMem w₁.val (Finset.mem_disjUnion.2 (.inl w₁.property))
      (heq ▸ Finset.mem_disjUnion.2 (.inl w₂.property))
  have h_big := hγ.norm_prodSchurMatrix_inv_submatrix_mulVec_le_pow_mul_weylGauge
    Subtype.val_injective hconj p σ j (μ := O.plusShape) hM hS
    (inv_reindexEquiv_sumHom_submatrix_inl ε h h') y
  have h_small := hγ.norm_prodSchurMatrix_inv_submatrix_mulVec_le_pow_mul_weylGauge
    Subtype.val_injective hconj p σ_conj (j.comp (starRingEnd ℂ)) (μ := O.minusShape) hM
    (S := Finset.univ) (fun _ ↦ ⟨1, fun _ _ hb ↦ (hb (Finset.mem_univ _)).elim⟩)
    (inv_reindexEquiv_sumHom_submatrix_inr ε h h') (star η)
  rw [weylGauge_apply, O.prodSchurRep_mulVec_map_prodCartanProduct_eq ε hL p j _ y η]
  refine (Matrix.norm_map_int_mulVec_prod_le L _ _).trans ?_
  rw [Finset.sum_add_distrib, pow_add, mul_mul_mul_comm]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    mul_le_mul h_big h_small (norm_nonneg _)
      (mul_nonneg (pow_nonneg (inv_nonneg.2 (norm_nonneg _)) _) (apply_nonneg _ _))

/-- **Gauge bound for the Cartan product at a divided lattice.** Under the column-height
conditions of a divided splitting (`k⁺` has no columns of height `≥ N₁`, `k⁻` none of height
`≥ N₂`), the `p`-adic Weyl gauge of the multi-place Cartan product of `y` and `η` at
`diag(h, h') * γ` is at most `‖M‖⁻¹ ^ O.denominatorExponent S.card N₁ N₂` times the gauge of `y`
at `h` and the gauge of `star η` at `h'` through the conjugate embedding `j ∘ conj`. -/
theorem weylGauge_prodCartanProduct_le [DecidableEq (InfinitePlace E)]
    {N₁ N₂ : ℕ} (ε : Fin N₁ ⊕ Fin N₂ ≃ Fin n)
    (hplus : ∀ τ h, N₁ ≤ h → O.colsPlus τ h = 0)
    (hminus : ∀ τ h, N₂ ≤ h → O.colsMinus τ h = 0)
    [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))]
    [∀ τ, DecidableEq (BoundedSSYT N₁ (O.plusShape τ))]
    [∀ τ, DecidableEq (BoundedSSYT N₂ (O.minusShape τ))]
    {L : Matrix (∀ τ, BoundedSSYT n (O.weightShape τ))
      ((∀ τ, BoundedSSYT n (O.plusShape τ)) × (∀ τ, BoundedSSYT n (O.minusShape τ))) ℤ}
    (hL : L * O.fockMatrix = 1)
    {ϖ : ∀ w : O.chosen, w.val.adicCompletionIntegers E}
    {γ : finiteAdelicUnitaryGroup E (Fin n)} (hγ : IsDividedLattice Subtype.val ϖ γ)
    {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
    {M : ℕ} [NeZero M]
    (hM : ∀ w : O.chosen, (M : w.val.adicCompletionIntegers E) ∈ Ideal.span {ϖ w})
    {S : Finset (Fin N₁)}
    (hS : ∀ w : O.chosen, ∃ K : GL (Fin N₁) (w.val.adicCompletionIntegers E ⧸ Ideal.span {ϖ w ^ 2}),
      ∀ (a : Fin n) (b : Fin N₁), b ∉ S →
        Ideal.Quotient.mk (Ideal.span {ϖ w ^ 2}) (ϖ w) *
          ((((hγ.scaledProjInv w).submatrix id (ε ∘ Sum.inl)).map
            (Ideal.Quotient.mk (Ideal.span {ϖ w ^ 2})) * K.val :
              Matrix (Fin n) (Fin N₁) _) a b) = 0)
    (h : finiteAdelicUnitaryGroup E (Fin N₁)) (h' : finiteAdelicUnitaryGroup E (Fin N₂))
    (y : (∀ τ, BoundedSSYT N₁ (O.plusShape τ)) → ℂ)
    (η : (∀ τ, BoundedSSYT N₂ (O.minusShape τ)) → ℂ) :
    let σ := fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))
    let σ_conj := fun τ : InfinitePlace E ↦
      (j.comp (starRingEnd ℂ)).comp (ComplexEmbedding.conjugate (Φ.embedding τ))
    weylGauge (N := fun _ ↦ n) j O.weightShape O.detWeight (padicComponents p σ)
        (reindexEquiv E ε (sumHom E (Fin N₁) (Fin N₂) (h, h')) * γ)
        (prodCartanProduct (L.map (Int.castRingHom ℂ))
          (fun _ ↦ (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℂ).submatrix ε.symm Sum.inl)
          (fun _ ↦ (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℂ).submatrix ε.symm Sum.inr)
          y η) ≤
      ‖(M : F)‖⁻¹ ^ O.denominatorExponent S.card N₁ N₂ *
        (weylGauge (N := fun _ ↦ N₁) j O.plusShape 0 (padicComponents p σ) h y *
          weylGauge (N := fun _ ↦ N₂) (j.comp (starRingEnd ℂ)) O.minusShape 0
            (padicComponents p σ_conj) h' (star η)) := by
  rw [O.denominatorExponent_eq_sum_rowLen S.card N₁ N₂ hplus hminus]
  exact O.weylGauge_prodCartanProduct_le_rowLen ε hL hγ p j hM hS h h' y η

end TauCeti.ThetaLift.DescentPair
