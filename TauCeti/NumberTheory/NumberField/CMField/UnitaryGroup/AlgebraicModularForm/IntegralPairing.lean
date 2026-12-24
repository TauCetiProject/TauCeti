/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InnerProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
import TauCeti.Data.Matrix.DotProduct

/-!
# Integrality of the class pairing on integral algebraic modular forms

Let `E` be a CM field with CM type `Φ`, `p` a prime, and `j : ℂ →+* F` a ring homomorphism into
an ultrametric normed field over `ℚ_[p]` (for instance `ℂ → ℂ_[p]`). Let `g` be a finite adelic
unitary point of the standard definite space. If a Weyl-coordinate vector `u` has gauge at most `1`
at `g` for `j ∘ conj` and `v` has gauge at most `1` at `g` for `j`, then `‖j ⟪u, v⟫_ℂ‖ ≤ 1`
(`TauCeti.finiteAdelicUnitaryGroup.norm_map_inner_le_one_of_weylGauge`, for any finite family of
complex embeddings of `E`). This combines
`TauCeti.finiteAdelicUnitaryGroup.padicComponents_inv_comp_conj` with
`TauCeti.DualWeylModule.norm_dotProduct_prodGramMatrix_mulVec_le_one`.

Consequently, let `φ` be integral for `j ∘ conj` and `φ'` integral for `j`, at a common base point
(`TauCeti.CMType.integralFormsAt`; the base point `1` is the condition of gauge at most `1`
everywhere). Then the weighted class pairing at a level `K`, multiplied by any common multiple `A`
of the stabiliser orders `Nat.card (mackeySubgroup g K Γ)`, has
`‖j (A • S_{Γ,K}(g ↦ ⟪φ g, φ' g⟫))‖ ≤ 1`
(`TauCeti.CMType.norm_map_nsmul_doubleCosetClassSum_inner_le_one`). For forms of level `K` and any
character `χ` of `K`, the unweighted class inner product satisfies `‖j ⟪φ, φ'⟫_ℂ‖ ≤ 1`
(`TauCeti.CMType.norm_map_levelClassInnerProductSpace_inner_le_one`).

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.norm_map_inner_le_one_of_weylGauge`: `‖j ⟪u, v⟫_ℂ‖ ≤ 1` for
  Weyl vectors of gauge at most `1` at `g` for `j ∘ conj` and `j`.
* `TauCeti.CMType.norm_map_inner_le_one_of_mem_integralFormsAt`: `‖j ⟪φ g, φ' g⟫_ℂ‖ ≤ 1` for every
  `g`, for `φ` and `φ'` integral at a common base point for `j ∘ conj` and `j`.
* `TauCeti.CMType.norm_map_nsmul_doubleCosetClassSum_inner_le_one`: `‖j (A • S_{Γ,K}(⟪φ, φ'⟫))‖ ≤ 1`
  for `A` divisible by all stabiliser orders; this covers forms of level `K` and any character.
* `TauCeti.CMType.norm_map_levelClassInnerProductSpace_inner_le_one`: `‖j ⟪φ, φ'⟫_ℂ‖ ≤ 1` for the
  unweighted class inner product on the forms of level `K` and character `χ`.

## Provenance

Adapted from `New.gramForm_mem_embValRing` and
`New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one` in
`src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to any ultrametric normed field `F` over `ℚ_[p]` and any level `K`
and character.
-/

public section

open Matrix NumberField Representation TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {F : Type*} [NormedField F]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)

/-- **Pointwise pairing integrality.** Let `φ τ : E → ℂ` be a finite family of embeddings, along
which finite adelic unitary points are read. If `u` has Weyl gauge at most `1` at `g` for
`j ∘ conj` and `v` has Weyl gauge at most `1` at `g` for `j`, then `‖j ⟪u, v⟫_ℂ‖ ≤ 1`. -/
theorem finiteAdelicUnitaryGroup.norm_map_inner_le_one_of_weylGauge {T : Type*} [Fintype T]
    [DecidableEq T] (φ : T → E →+* ℂ) {μ : T → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] {e : T → ℤ}
    {g : finiteAdelicUnitaryGroup E (Fin n)} {u v : WeylCoord (fun _ : T ↦ n) μ}
    (hu : weylGauge (N := fun _ ↦ n) (j.comp (starRingEnd ℂ)) μ e
      (padicComponents p fun τ ↦ (j.comp (starRingEnd ℂ)).comp (φ τ)) g u.coords ≤ 1)
    (hv : weylGauge (N := fun _ ↦ n) j μ e
      (padicComponents p fun τ ↦ j.comp (φ τ)) g v.coords ≤ 1) :
    ‖j ⟪u, v⟫_ℂ‖ ≤ 1 := by
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  have hstar : j ∘ star u.coords = j.comp (starRingEnd ℂ) ∘ u.coords := by
    ext T
    simp only [Function.comp_apply, Pi.star_apply, RingHom.comp_apply, starRingEnd_apply]
  rw [WeylCoord.inner_eq, RingHom.map_dotProduct_mulVec, prodGramMatrix_map,
    WeylCoord.toCoords_apply, WeylCoord.toCoords_apply, hstar]
  exact norm_dotProduct_prodGramMatrix_mulVec_le_one
    (fun τ ↦ padicComponents_inv_comp_conj p j φ g τ) hu hv

namespace CMType

variable (Φ : CMType E) [DecidableEq (InfinitePlace E)]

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
  norm_map_inner_le_one_of_weylGauge p j (fun τ ↦ ComplexEmbedding.conjugate (Φ.embedding τ))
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

end CMType

end TauCeti
