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

/-!
# Denominator exponents and `p`-adic gauge bounds for Cartan products

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) over a CM field `E` with CM type `Φ`
and definite space `V = I_n`, split along `ε : Fin N₁ ⊕ Fin N₂ ≃ Fin n` into `V'' = I_{N₁}` and
`V° = I_{N₂}`. For a divided lattice `γ` at the chosen places of `O` whose `V''`-columns (after an
invertible change of columns modulo `ϖ²`) are killed by `ϖ` modulo `ϖ²` outside a finset
`S ⊆ Fin N₁`, this file bounds the `p`-adic Weyl gauge of the Cartan product of a vector `y` of
weight `k⁺` on `V''` and a vector `η` of weight `k⁻` on `V°` at the point `diag(h, h') * γ`.

The denominator exponent (`TauCeti.ThetaLift.DescentPair.denominatorExponent`) is
`∑_τ (a · #{columns of k⁺(τ) of height < N₁} + N₂ · #{columns of k⁻(τ) of height < N₂})`.
For any nonzero natural number `M` lying in the ideal `(ϖ)` at each chosen place, the `p`-adic
gauge of the Cartan product at `diag(h, h') * γ` is at most `‖M‖⁻¹ ^ e_den` times the gauge of `y`
at `h` and the gauge of `star η` at `h'` through the conjugate embedding
(`TauCeti.ThetaLift.DescentPair.weylGauge_cartanProduct_le`).

## Main definitions

* `TauCeti.ThetaLift.DescentPair.denominatorExponent`: the denominator exponent for a splitting
  into blocks of sizes `N₁` and `N₂` with `a` divided directions in the first block.

## Main results

* `TauCeti.ThetaLift.DescentPair.denominatorExponent_eq_sum_rowLen`: when `k⁺` has no columns of
  height `≥ N₁` and `k⁻` has no columns of height `≥ N₂`, `denominatorExponent` equals
  `∑_τ (a * (plusShape τ).rowLen 0 + N₂ * (minusShape τ).rowLen 0)`.
* `TauCeti.ThetaLift.DescentPair.weylGauge_cartanProduct_le_rowLen`: the `p`-adic gauge bound for
  the Cartan product in terms of `(plusShape τ).rowLen 0` and `(minusShape τ).rowLen 0`, without
  column-height restrictions.
* `TauCeti.ThetaLift.DescentPair.weylGauge_cartanProduct_le`: the `p`-adic gauge bound with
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
    refine Finset.sum_subset_zero_on_sdiff (s₁ := Finset.range N ∩ Finset.Ioo 0 n)
        (Finset.inter_subset_left) (fun h hh ↦ ?_) (fun _ _ ↦ rfl) |>.symm.trans ?_
    · simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_inter, Finset.mem_Ioo,
        not_and] at hh
      exact hc0 fun hi ↦ hh.2 hh.1 hi.1 hi.2
    · refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right (fun h hh ↦ ?_)
        (fun _ _ ↦ rfl)
      simp only [Finset.mem_sdiff, Finset.mem_Ioo, Finset.mem_inter, Finset.mem_range,
        not_and] at hh
      exact hN h (not_lt.mp fun hlt ↦ hh.2 hlt hh.1.1 hh.1.2)
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [plusShape_def, minusShape_def,
    hsum (O.colsPlus τ) (O.colsPlus_eq_zero_of_notMem τ) N₁ (hplus τ),
    hsum (O.colsMinus τ) (O.colsMinus_eq_zero_of_notMem τ) N₂ (hminus τ)]

/-- The determinant twist of a descent pair is minus the number of columns of `minusShape`. -/
theorem detWeight_eq_neg_rowLen_minusShape (τ : InfinitePlace E) :
    O.detWeight τ = -((O.minusShape τ).rowLen 0 : ℤ) := by
  rw [detWeight_def, minusShape_def, YoungDiagram.rowLen_ofColCounts, Nat.cast_sum]
  congr 1

/-- The `inl`-columns of the inverse of a reindexed block-diagonal point `diag(h, h')` are the
`inl`-inclusion times `h⁻¹`. -/
private theorem inv_reindexEquiv_sumHom_submatrix_inl {N₁ N₂ : ℕ}
    (ε : Fin N₁ ⊕ Fin N₂ ≃ Fin n)
    (h : finiteAdelicUnitaryGroup E (Fin N₁)) (h' : finiteAdelicUnitaryGroup E (Fin N₂)) :
    (reindexEquiv E ε (sumHom E (Fin N₁) (Fin N₂) (h, h')))⁻¹.val.val.submatrix id (ε ∘ Sum.inl) =
      (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E)).submatrix id (ε ∘ Sum.inl) *
        h⁻¹.val.val := by
  ext a b
  rw [← map_inv, ← map_inv, Prod.inv_mk, coe_reindexEquiv, Equiv.coe_reindexGL,
    coe_sumHom, coe_fromBlocksGL]
  cases ha : ε.symm a with
  | inl i =>
    have hε : a = ε (Sum.inl i) := (ε.symm_apply_eq.mp ha)
    subst hε
    simp [Matrix.mul_apply, Matrix.one_apply, ha]
  | inr j =>
    have hε : a = ε (Sum.inr j) := (ε.symm_apply_eq.mp ha)
    subst hε
    simp [Matrix.mul_apply, ha]

/-- The `inr`-columns of the inverse of a reindexed block-diagonal point `diag(h, h')` are the
`inr`-inclusion times `h'⁻¹`. -/
private theorem inv_reindexEquiv_sumHom_submatrix_inr {N₁ N₂ : ℕ}
    (ε : Fin N₁ ⊕ Fin N₂ ≃ Fin n)
    (h : finiteAdelicUnitaryGroup E (Fin N₁)) (h' : finiteAdelicUnitaryGroup E (Fin N₂)) :
    (reindexEquiv E ε (sumHom E (Fin N₁) (Fin N₂) (h, h')))⁻¹.val.val.submatrix id (ε ∘ Sum.inr) =
      (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E)).submatrix id (ε ∘ Sum.inr) *
        h'⁻¹.val.val := by
  ext a b
  rw [← map_inv, ← map_inv, Prod.inv_mk, coe_reindexEquiv, Equiv.coe_reindexGL,
    coe_sumHom, coe_fromBlocksGL]
  cases ha : ε.symm a with
  | inl i =>
    have hε : a = ε (Sum.inl i) := (ε.symm_apply_eq.mp ha)
    subst hε
    simp [Matrix.mul_apply, ha]
  | inr j =>
    have hε : a = ε (Sum.inr j) := (ε.symm_apply_eq.mp ha)
    subst hε
    simp [Matrix.mul_apply, Matrix.one_apply, ha]

/-- Applying an integer matrix to a pointwise product of two vectors in an ultrametric normed ring
does not exceed the product of their sup norms. -/
private theorem norm_map_int_mulVec_prod_le {α β γ F : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [NormedCommRing F] [NormOneClass F] [IsUltrametricDist F]
    (L : Matrix α (β × γ) ℤ) (u : β → F) (v : γ → F) :
    ‖L.map (Int.castRingHom F) *ᵥ fun p : β × γ ↦ u p.1 * v p.2‖ ≤ ‖u‖ * ‖v‖ := by
  have h1 : ‖L.map (Int.castRingHom F) *ᵥ fun p : β × γ ↦ u p.1 * v p.2‖ ≤
      ‖fun p : β × γ ↦ u p.1 * v p.2‖ := by
    simpa only [one_mul] using Matrix.norm_mulVec_le_of_norm_le zero_le_one
      (fun T p' ↦ by
        rw [Matrix.map_apply, Int.coe_castRingHom]
        exact IsUltrametricDist.norm_intCast_le_one F (L T p')) _
  refine h1.trans ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro p'
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_le_pi_norm _ p'.1) (norm_le_pi_norm _ p'.2)
    (norm_nonneg _) (norm_nonneg _))

/-- **Gauge bound for the Cartan product at a divided lattice (in terms of `rowLen 0`).**
Let `ε : Fin N₁ ⊕ Fin N₂ ≃ Fin n` split the indices of `V = I_n`, let `L` be an integer left
inverse of `O.fockMatrix`, and let `γ` be a divided lattice at the chosen places `O.chosen` for
nonzero `ϖ`, such that at each chosen place the `(ε ∘ Sum.inl)`-columns of `ϖ • γ⁻¹` outside `S`
are killed by `ϖ` modulo `ϖ²` after an invertible change of columns. For any nonzero natural number
`M` lying in `(ϖ)` at every chosen place, the `p`-adic Weyl gauge of the Cartan product of `y` and
`η` at `diag(h, h') * γ` is at most
`‖M‖⁻¹ ^ ∑_τ (#S * (plusShape τ).rowLen 0 + N₂ * (minusShape τ).rowLen 0)` times the gauge of `y`
at `h` and the gauge of `star η` at `h'` through the conjugate embedding `j ∘ conj`. -/
theorem weylGauge_cartanProduct_le_rowLen [DecidableEq (InfinitePlace E)]
    {N₁ N₂ : ℕ} (ε : Fin N₁ ⊕ Fin N₂ ≃ Fin n)
    [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))]
    [∀ τ, DecidableEq (BoundedSSYT N₁ (O.plusShape τ))]
    [∀ τ, DecidableEq (BoundedSSYT N₂ (O.minusShape τ))]
    {L : Matrix (∀ τ, BoundedSSYT n (O.weightShape τ))
      ((∀ τ, BoundedSSYT n (O.plusShape τ)) × (∀ τ, BoundedSSYT n (O.minusShape τ))) ℤ}
    (hL : L * O.fockMatrix = 1)
    {ϖ : ∀ w : O.chosen, w.val.adicCompletionIntegers E} (hϖ : ∀ w, ϖ w ≠ 0)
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
  set g : finiteAdelicUnitaryGroup E (Fin n) :=
    reindexEquiv E ε (sumHom E (Fin N₁) (Fin N₂) (h, h')) * γ
  have hconj : ∀ w₁ w₂ : O.chosen, w₁.val.conjPlace ≠ w₂.val := fun w₁ w₂ heq ↦
    O.conjPlace_notMem w₁.val (Finset.mem_disjUnion.2 (.inl w₁.property))
      (heq ▸ Finset.mem_disjUnion.2 (.inl w₂.property))
  have h_big := hγ.norm_prodSchurMatrix_inv_submatrix_le_weylGauge Subtype.val_injective hconj hϖ
    p σ j (μ := O.plusShape) hM hS (inv_reindexEquiv_sumHom_submatrix_inl ε h h') y
  have h_small := hγ.norm_prodSchurMatrix_inv_submatrix_le_weylGauge Subtype.val_injective hconj hϖ
    p σ_conj (j.comp (starRingEnd ℂ)) (μ := O.minusShape) hM (S := Finset.univ)
    (fun _ ↦ ⟨1, fun _ _ hb ↦ (hb (Finset.mem_univ _)).elim⟩)
    (inv_reindexEquiv_sumHom_submatrix_inr ε h h') (star η)
  have hfock : O.fockMatrix = prodMixedCartanMatrix (N := fun _ ↦ n) O.rowLen_zero_complementShape
      O.colLen_complementShape_add_colLen_minusShape O.rowLen_weightShape := by
    ext p' U; simp only [fockMatrix_apply, prodMixedCartanMatrix_apply]
  have hLF : L.map (Int.castRingHom F) *
      (prodMixedCartanMatrix (N := fun _ ↦ n) O.rowLen_zero_complementShape
        O.colLen_complementShape_add_colLen_minusShape O.rowLen_weightShape).map
        (Int.castRingHom F) = 1 := by
    rw [← hfock, ← Matrix.map_mul, hL, Matrix.map_one _ (map_zero _) (map_one _)]
  have hmul_inl (τ : InfinitePlace E) :
      (padicComponents p σ g⁻¹ τ).val *
          (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) F).submatrix ε.symm Sum.inl =
        (padicComponents p σ g⁻¹ τ).val.submatrix id (ε ∘ Sum.inl) := by
    ext a b; simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]
  have hmul_inr (τ : InfinitePlace E) :
      (padicComponents p σ g⁻¹ τ)⁻¹.valᵀ *
          (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) F).submatrix ε.symm Sum.inr =
        (padicComponents p σ_conj g⁻¹ τ).val.submatrix id (ε ∘ Sum.inr) := by
    have htr : (padicComponents p σ g⁻¹ τ)⁻¹.valᵀ = (padicComponents p σ_conj g⁻¹ τ).val := by
      rw [← Pi.inv_apply, ← map_inv, inv_inv]
      exact (padicComponents_inv_comp_conj p j
        (fun τ ↦ ComplexEmbedding.conjugate (Φ.embedding τ)) g τ).symm
    rw [htr]; ext a b; simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]
  have hmap1 {α : Type} (i : α → Fin N₁ ⊕ Fin N₂) :
      (fun _ : InfinitePlace E ↦
        ((1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℂ).submatrix ε.symm i).map j) =
      fun _ ↦ (1 : Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) F).submatrix ε.symm i := by
    funext _; ext a b; simp [Matrix.one_apply]
  rw [weylGauge_apply, funext O.detWeight_eq_neg_rowLen_minusShape, map_prodCartanProduct,
    show (L.map (Int.castRingHom ℂ)).map j = L.map (Int.castRingHom F) by ext; simp,
    hmap1 Sum.inl, hmap1 Sum.inr, prodSchurRep_mulVec_prodCartanProduct
      O.rowLen_zero_complementShape O.colLen_complementShape_add_colLen_minusShape
      O.rowLen_weightShape (fun _ ↦ ε) hLF, prodCartanProduct_def]
  simp_rw [hmul_inl, hmul_inr,
    show j ∘ η = (j.comp (starRingEnd ℂ)) ∘ star η by ext T; simp]
  refine (norm_map_int_mulVec_prod_le L _ _).trans ?_
  rw [Finset.sum_add_distrib, pow_add, mul_mul_mul_comm]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    mul_le_mul h_big h_small (norm_nonneg _)
      (mul_nonneg (pow_nonneg (inv_nonneg.2 (norm_nonneg _)) _) (apply_nonneg _ _))

/-- **Gauge bound for the Cartan product at a divided lattice.** Under the column-height
conditions of a divided splitting (`k⁺` has no columns of height `≥ N₁`, `k⁻` none of height
`≥ N₂`), the `p`-adic Weyl gauge of the Cartan product of `y` and `η` at `diag(h, h') * γ` is at
most `‖M‖⁻¹ ^ O.denominatorExponent S.card N₁ N₂` times the gauge of `y` at `h` and the gauge of
`star η` at `h'` through the conjugate embedding `j ∘ conj`. -/
theorem weylGauge_cartanProduct_le [DecidableEq (InfinitePlace E)]
    {N₁ N₂ : ℕ} (ε : Fin N₁ ⊕ Fin N₂ ≃ Fin n)
    (hplus : ∀ τ h, N₁ ≤ h → O.colsPlus τ h = 0)
    (hminus : ∀ τ h, N₂ ≤ h → O.colsMinus τ h = 0)
    [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))]
    [∀ τ, DecidableEq (BoundedSSYT N₁ (O.plusShape τ))]
    [∀ τ, DecidableEq (BoundedSSYT N₂ (O.minusShape τ))]
    {L : Matrix (∀ τ, BoundedSSYT n (O.weightShape τ))
      ((∀ τ, BoundedSSYT n (O.plusShape τ)) × (∀ τ, BoundedSSYT n (O.minusShape τ))) ℤ}
    (hL : L * O.fockMatrix = 1)
    {ϖ : ∀ w : O.chosen, w.val.adicCompletionIntegers E} (hϖ : ∀ w, ϖ w ≠ 0)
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
  exact O.weylGauge_cartanProduct_le_rowLen ε hL hϖ hγ p j hM hS h h' y η

end TauCeti.ThetaLift.DescentPair
