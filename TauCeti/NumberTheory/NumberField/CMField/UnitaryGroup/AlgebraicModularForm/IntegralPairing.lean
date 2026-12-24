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
Consequently, let `φ` be integral for `j ∘ conj` and `φ'` integral for `j`, at a common base point
(`TauCeti.CMType.integralFormsAt`; the base point `1` is the condition of gauge at most `1`
everywhere). Then the weighted class pairing at a level `K`, multiplied by any common multiple `A`
of the stabiliser orders `Nat.card (mackeySubgroup g K Γ)`, has
`‖j (A • S_{Γ,K}(g ↦ ⟪φ g, φ' g⟫))‖ ≤ 1`
(`TauCeti.CMType.norm_map_nsmul_doubleCosetClassSum_inner_le_one`). For forms of level `K` and any
character `χ` of `K`, the unweighted class inner product satisfies `‖j ⟪φ, φ'⟫_ℂ‖ ≤ 1`
(`TauCeti.CMType.norm_map_levelClassInnerProductSpace_inner_le_one`).

## Main results

* `TauCeti.CMType.padicComponents_inv_comp_conj`: `p`-adic components of `g⁻¹` at `j ∘ conj` are
  the transposes of the `p`-adic components of `g` at `j`.
* `TauCeti.CMType.norm_map_inner_le_one_of_weylGauge`: `‖j ⟪u, v⟫_ℂ‖ ≤ 1` for Weyl vectors of
  gauge at most `1` at `g` for `j ∘ conj` and `j`.
* `TauCeti.CMType.norm_map_inner_le_one_of_mem_integralFormsAt`: `‖j ⟪φ g, φ' g⟫_ℂ‖ ≤ 1` for every
  `g`, for `φ` and `φ'` integral at a common base point for `j ∘ conj` and `j`.
* `TauCeti.CMType.norm_map_nsmul_doubleCosetClassSum_inner_le_one`: `‖j (A • S_{Γ,K}(⟪φ, φ'⟫))‖ ≤ 1`
  for `A` divisible by all stabiliser orders; this covers forms of level `K` and any character.
* `TauCeti.CMType.norm_map_levelClassInnerProductSpace_inner_le_one`: `‖j ⟪φ, φ'⟫_ℂ‖ ≤ 1` for the
  unweighted class inner product on the forms of level `K` and character `χ`.

## Provenance

Adapted from `New.map_inv_weightEmbedding_comp_conj`, `New.gramForm_mem_embValRing`, and
`New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one` in
`src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to any ultrametric normed field `F` over `ℚ_[p]` and any level `K`
and character.
-/

public section

open Matrix NumberField NumberField.IsCMField Representation TauCeti.DualWeylModule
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

/-- **Pairing integrality of integral forms.** If the coinduced functions `φ` and `φ'` are integral
at a common base point `d`, `φ` for `j ∘ conj` and `φ'` for `j`, then `‖j ⟪φ g, φ' g⟫_ℂ‖ ≤ 1` for
every finite adelic point `g`. -/
theorem norm_map_inner_le_one_of_mem_integralFormsAt
    {μ : InfinitePlace E → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    {e : InfinitePlace E → ℤ} {d : finiteAdelicUnitaryGroup E (Fin n)}
    {φ φ' : coindV (X).finiteRationalEmbedding ((X).coefficientRep (ρ μ e))}
    (hφ : φ ∈ Φ.integralFormsAt μ e p (j.comp (starRingEnd ℂ)) d)
    (hφ' : φ' ∈ Φ.integralFormsAt μ e p j d) (g : finiteAdelicUnitaryGroup E (Fin n)) :
    ‖j ⟪φ.val g, φ'.val g⟫_ℂ‖ ≤ 1 :=
  Φ.norm_map_inner_le_one_of_weylGauge p j
    ((Φ.mem_integralFormsAt μ e p (j.comp (starRingEnd ℂ))).mp hφ g)
    ((Φ.mem_integralFormsAt μ e p j).mp hφ' g)

/-- **Class-sum pairing integrality.** Let `A : ℕ` be divisible by the orders of all stabilisers
`Γ ∩ g K g⁻¹` of the rational points of the standard space at the level `K`. If `φ` is integral
for `j ∘ conj` and `φ'` is integral for `j`, at a common base point, then
`‖j (A • doubleCosetClassSum Γ K (fun g ↦ ⟪φ g, φ' g⟫_ℂ))‖ ≤ 1`.

The bound holds for all coinduced functions, so it applies to the underlying functions of forms of
level `K` and any character `χ : K →* ℂ`. At the base point `1`, integrality says that the gauge is
at most `1` everywhere. -/
theorem norm_map_nsmul_doubleCosetClassSum_inner_le_one
    {μ : InfinitePlace E → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    {e : InfinitePlace E → ℤ} {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    {d : finiteAdelicUnitaryGroup E (Fin n)}
    {φ φ' : coindV (X).finiteRationalEmbedding ((X).coefficientRep (ρ μ e))} {A : ℕ}
    (hA : ∀ g, Nat.card (mackeySubgroup g K (X).finiteRationalPoints) ∣ A)
    (hφ : φ ∈ Φ.integralFormsAt μ e p (j.comp (starRingEnd ℂ)) d)
    (hφ' : φ' ∈ Φ.integralFormsAt μ e p j d) :
    ‖j (A • doubleCosetClassSum (X).finiteRationalPoints K
      fun g ↦ ⟪φ.val g, φ'.val g⟫_ℂ)‖ ≤ 1 :=
  RingHom.mem_integralScalarSubring.mp <|
    (RingHom.integralScalarSubring j).toAddSubmonoid.nsmul_doubleCosetClassSum_mem hA fun g ↦
      RingHom.mem_integralScalarSubring.mpr
        (Φ.norm_map_inner_le_one_of_mem_integralFormsAt p j hφ hφ' g)

/-- **Unweighted class inner-product integrality.** Let `φ` and `φ'` be forms of level `K` and
character `χ`. If `φ` is integral for `j ∘ conj` and `φ'` is integral for `j`, at a common base
point, then their class inner product satisfies `‖j ⟪φ, φ'⟫_ℂ‖ ≤ 1`. -/
theorem norm_map_levelClassInnerProductSpace_inner_le_one
    {μ : InfinitePlace E → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    {e : InfinitePlace E → ℤ} {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : K →* ℂ}
    [Fintype (DoubleCoset.Quotient
      ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (K : Set (finiteAdelicUnitaryGroup E (Fin n))))]
    {d : finiteAdelicUnitaryGroup E (Fin n)}
    {φ φ' : (X).algebraicModularFormsOfLevel (ρ μ e) K χ}
    (hφ : φ.val ∈ Φ.integralFormsAt μ e p (j.comp (starRingEnd ℂ)) d)
    (hφ' : φ'.val ∈ Φ.integralFormsAt μ e p j d) :
    letI := (X).levelClassNormedAddCommGroup (ρ μ e) K χ
    letI := (X).levelClassInnerProductSpace (ρ μ e) K χ
    ‖j ⟪φ, φ'⟫_ℂ‖ ≤ 1 := by
  rw [(X).levelClassInnerProductSpace_inner (ρ μ e) K χ φ φ']
  exact RingHom.mem_integralScalarSubring.mp <| Subring.sum_mem _ fun q _ ↦
    RingHom.mem_integralScalarSubring.mpr <|
      Φ.norm_map_inner_le_one_of_mem_integralFormsAt p j hφ hφ' q.out

end TauCeti.CMType
