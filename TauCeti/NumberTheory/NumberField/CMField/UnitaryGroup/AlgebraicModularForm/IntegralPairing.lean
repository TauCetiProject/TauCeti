/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InnerProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic

/-!
# Integrality of the class pairing on integral algebraic modular forms

Let `E` be a CM field with CM type `Φ`, `p` a prime, and `j : ℂ →+* F` a ring homomorphism into
an ultrametric normed field over `ℚ_[p]` (for instance `ℂ → ℂ_[p]`). For a finite adelic unitary
point `g` of the standard definite space, reading `g⁻¹` through the embeddings induced by
`j ∘ conj` gives the transpose of reading `g` through the embeddings induced by `j`
(`TauCeti.CMType.padicComponents_inv_comp_conj`).

Combining this with `TauCeti.DualWeylModule.norm_dotProduct_prodGramMatrix_mulVec_le_one`, if a
Weyl-coordinate vector `u` has gauge at most `1` at `g` for `j ∘ conj` and `v` has gauge at most
`1` at `g` for `j`, then `‖j ⟪u, v⟫_ℂ‖ ≤ 1` (`TauCeti.CMType.norm_map_inner_le_one_of_weylGauge`).
Consequently, for forms `φ` integral at `j ∘ conj` and `φ'` integral at `j` of a level `K`, the
weighted class pairing multiplied by any common multiple `A` of the stabiliser orders
`Nat.card (mackeySubgroup g K Γ)` has `‖j (A • S_{Γ,K}(g ↦ ⟪φ g, φ' g⟫))‖ ≤ 1`
(`TauCeti.CMType.norm_map_nsmul_doubleCosetClassSum_inner_le_one`), and the unweighted class
inner product satisfies `‖j ⟪φ, φ'⟫_ℂ‖ ≤ 1`
(`TauCeti.CMType.norm_map_levelClassInnerProductSpace_inner_le_one`).

## Main results

* `TauCeti.CMType.padicComponents_inv_comp_conj`: `p`-adic components of `g⁻¹` at `j ∘ conj` are
  the transposes of the `p`-adic components of `g` at `j`.
* `TauCeti.CMType.norm_map_inner_le_one_of_weylGauge`: `‖j ⟪u, v⟫_ℂ‖ ≤ 1` for Weyl vectors of
  gauge at most `1` at `g` for `j ∘ conj` and `j`.
* `TauCeti.CMType.norm_map_nsmul_doubleCosetClassSum_inner_le_one`: `‖j (A • S_{Γ,K}(⟪φ, φ'⟫))‖ ≤ 1`
  for `A` divisible by all stabiliser orders.
* `TauCeti.CMType.norm_map_levelClassInnerProductSpace_inner_le_one`: `‖j ⟪φ, φ'⟫_ℂ‖ ≤ 1` for the
  unweighted class inner product.

## Provenance

Adapted from `New.map_inv_weightEmbedding_comp_conj`, `New.gramForm_mem_embValRing`, and
`New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one` in
`src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to any ultrametric normed field `F` over `ℚ_[p]` and any level `K`.
-/

public section

open Matrix NumberField NumberField.IsCMField TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup
open scoped InnerProductSpace NumberField.AdeleRing

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  (Φ : CMType E) {n : ℕ} {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)

/-- For a finite adelic unitary point `g`, the `p`-adic component of `g⁻¹` at the embedding
`(j ∘ conj) ∘ conj ∘ Φ_τ` is the transpose of the `p`-adic component of `g` at
`j ∘ conj ∘ Φ_τ`. -/
theorem padicComponents_inv_comp_conj (g : finiteAdelicUnitaryGroup E (Fin n))
    (τ : InfinitePlace E) :
    (padicComponents p
        (fun τ ↦ (j.comp (starRingEnd ℂ)).comp (ComplexEmbedding.conjugate (Φ.embedding τ)))
        g⁻¹ τ).val =
      (padicComponents p
        (fun τ ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))) g τ).valᵀ := by
  have hinv : ((g⁻¹ : finiteAdelicUnitaryGroup E (Fin n)).val : Matrix (Fin n) (Fin n) 𝔸ᶠ[E]) =
      (g.val : Matrix (Fin n) (Fin n) 𝔸ᶠ[E])ᴴ := by
    simpa only [Subgroup.coe_inv, Matrix.star_eq_conjTranspose] using
      TauCeti.coe_inv_eq_star_of_mem_unitarySubgroup g.property
  have hcomp : ((j.comp (starRingEnd ℂ)).comp (ComplexEmbedding.conjugate (Φ.embedding τ))).comp
      ((complexConj E).toRingEquiv : E →+* E) =
      j.comp (ComplexEmbedding.conjugate (Φ.embedding τ)) := by
    ext x
    -- Unfold the composites `RingHom.comp`, `ComplexEmbedding.conjugate` and `starRingEnd`
    -- (all definitionally `star`) so that `complexEmbedding_complexConj` can rewrite.
    change j (star (star (Φ.embedding τ (complexConj E x)))) = j (star (Φ.embedding τ x))
    rw [NumberField.IsCMField.complexEmbedding_complexConj E (Φ.embedding τ) x, star_star]
    rfl
  ext a b
  simp only [padicComponents_apply, GeneralLinearGroup.map_apply, Matrix.transpose_apply, hinv,
    Matrix.conjTranspose_apply, ← finiteAdeleConj_apply, finiteAdeleConj_def]
  have hext := RingHom.finiteAdeleRingExtension_comp_ringEquiv
    ((j.comp (starRingEnd ℂ)).comp (ComplexEmbedding.conjugate (Φ.embedding τ))) p
    (complexConj E).toRingEquiv
  exact (RingHom.congr_fun hext _).symm.trans
    (congrArg (fun f : E →+* F ↦ f.finiteAdeleRingExtension p _) hcomp)

variable [DecidableEq (InfinitePlace E)]

/-- **Pointwise pairing integrality.** If `u` has Weyl gauge at most `1` at `g` for `j ∘ conj` and
`v` has Weyl gauge at most `1` at `g` for `j`, then `‖j ⟪u, v⟫_ℂ‖ ≤ 1`. -/
theorem norm_map_inner_le_one_of_weylGauge {μ : InfinitePlace E → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] {e : InfinitePlace E → ℤ}
    {g : finiteAdelicUnitaryGroup E (Fin n)}
    {u v : WeylCoord (fun _ : InfinitePlace E ↦ n) μ}
    (hu : weylGauge (N := fun _ ↦ n) (j.comp (starRingEnd ℂ)) μ e
      (padicComponents p fun τ ↦
        (j.comp (starRingEnd ℂ)).comp (ComplexEmbedding.conjugate (Φ.embedding τ)))
      g u.coords ≤ 1)
    (hv : weylGauge (N := fun _ ↦ n) j μ e
      (padicComponents p fun τ ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ)))
      g v.coords ≤ 1) :
    ‖j ⟪u, v⟫_ℂ‖ ≤ 1 := by
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  have hbound := norm_dotProduct_prodGramMatrix_mulVec_le_one
    (fun τ ↦ Φ.padicComponents_inv_comp_conj p j g τ) hu hv
  have heq : j ⟪u, v⟫_ℂ =
      ((j.comp (starRingEnd ℂ)) ∘ u.coords) ⬝ᵥ
        (prodGramMatrix F (fun _ : InfinitePlace E ↦ n) μ *ᵥ (j ∘ v.coords)) := by
    rw [WeylCoord.inner_eq, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [mulVec, dotProduct, map_mul, map_sum, Pi.star_apply, Function.comp_apply,
      RingHom.comp_apply, starRingEnd_apply, WeylCoord.toCoords_apply]
    congr 1
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hG := congrArg (fun M ↦ M T U)
      (prodGramMatrix_map (R := ℂ) (S := F) (N := fun _ : InfinitePlace E ↦ n) j μ)
    simp only [Matrix.map_apply] at hG
    rw [hG]
  rwa [heq]

variable [IsUltrametricDist F]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n

/-- **Class-sum pairing integrality.** Let `A : ℕ` be divisible by the orders of all stabilisers
`Γ ∩ g K g⁻¹` of the rational points of the standard space at the level `K`. If `φ` is integral
for `j ∘ conj` and `φ'` is integral for `j`, then
`‖j (A • doubleCosetClassSum Γ K (fun g ↦ ⟪φ g, φ' g⟫_ℂ))‖ ≤ 1`. -/
theorem norm_map_nsmul_doubleCosetClassSum_inner_le_one
    {μ : InfinitePlace E → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    {e : InfinitePlace E → ℤ} {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    {φ φ' : (X).algebraicModularFormsOfLevel (ρ μ e) K 1} {A : ℕ}
    (hA : ∀ g, Nat.card (mackeySubgroup g K (X).finiteRationalPoints) ∣ A)
    (hφ : φ ∈ Φ.integralFormsOfLevel μ e p (j.comp (starRingEnd ℂ)) K)
    (hφ' : φ' ∈ Φ.integralFormsOfLevel μ e p j K) :
    ‖j (A • doubleCosetClassSum (X).finiteRationalPoints K
      fun g ↦ ⟪φ.val.val g, φ'.val.val g⟫_ℂ)‖ ≤ 1 := by
  have hmem : ∀ g, ⟪φ.val.val g, φ'.val.val g⟫_ℂ ∈
      (RingHom.integralScalarSubring j).toAddSubmonoid :=
    fun g ↦ RingHom.mem_integralScalarSubring.mpr
      (Φ.norm_map_inner_le_one_of_weylGauge p j
        ((Φ.mem_integralFormsOfLevel μ e p (j.comp (starRingEnd ℂ))).mp hφ g)
        ((Φ.mem_integralFormsOfLevel μ e p j).mp hφ' g))
  exact RingHom.mem_integralScalarSubring.mp
    ((RingHom.integralScalarSubring j).toAddSubmonoid.nsmul_doubleCosetClassSum_mem hA hmem)

/-- **Unweighted class inner-product integrality.** If `φ` is integral for `j ∘ conj` and `φ'` is
integral for `j`, then their class inner product satisfies `‖j ⟪φ, φ'⟫_ℂ‖ ≤ 1`. -/
theorem norm_map_levelClassInnerProductSpace_inner_le_one
    {μ : InfinitePlace E → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    {e : InfinitePlace E → ℤ} {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    [Fintype (DoubleCoset.Quotient
      ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (K : Set (finiteAdelicUnitaryGroup E (Fin n))))]
    {φ φ' : (X).algebraicModularFormsOfLevel (ρ μ e) K 1}
    (hφ : φ ∈ Φ.integralFormsOfLevel μ e p (j.comp (starRingEnd ℂ)) K)
    (hφ' : φ' ∈ Φ.integralFormsOfLevel μ e p j K) :
    letI := (X).levelClassNormedAddCommGroup (ρ μ e) K 1
    letI := (X).levelClassInnerProductSpace (ρ μ e) K 1
    ‖j ⟪φ, φ'⟫_ℂ‖ ≤ 1 := by
  rw [(X).levelClassInnerProductSpace_inner (ρ μ e) K 1 φ φ']
  exact RingHom.mem_integralScalarSubring.mp <| Subring.sum_mem _ fun q _ ↦
    RingHom.mem_integralScalarSubring.mpr <| Φ.norm_map_inner_le_one_of_weylGauge p j
      ((Φ.mem_integralFormsOfLevel μ e p (j.comp (starRingEnd ℂ))).mp hφ q.out)
      ((Φ.mem_integralFormsOfLevel μ e p j).mp hφ' q.out)

end TauCeti.CMType
