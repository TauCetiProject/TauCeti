/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.BlockSucc
import TauCeti.Analysis.Matrix.Ultra.Intertwining

/-!
# Corank-one branching restriction of algebraic modular forms

Let `E` be a CM field with CM type `Φ`, let `(ν, e)` be a weight of `U(n + 1)^Φ` and `(κ₀, e)` a
weight of `U(n)^Φ`, and let `br` be a branching matrix intertwining the block inclusion
`g ↦ glBlockSucc g` of `GL_n(ℂ)^Φ` into `GL_{n+1}(ℂ)^Φ`. Restricting a coinduced function `ψ` on
the standard definite space of rank `n + 1` along the finite adelic block inclusion
`g ↦ glBlockSucc g` (`TauCeti.finiteAdelicUnitaryGroup.blockSuccHom`) and applying `br` to its
Weyl coordinates defines a linear map `TauCeti.CMType.branchingRestriction` to the coinduced
functions of weight `(κ₀, e)` on rank `n`. It preserves algebraic modular forms and carries forms
of a level `(K, χ)` to forms of any level `J ≤ K.comap (blockSuccHom E n)`.

When `br` has integer entries:
* at every complex ring homomorphism `σ : ℂ →+* ℂ`, a Gram operator norm bound on `br` yields the
  corresponding bound on the conjugated squared Gram norms of `c • branchingRestriction ψ`
  (`TauCeti.CMType.re_star_dotProduct_prodGramMatrix_smul_branchingRestriction_le`), and for a
  level-prime factor `π ∈ E` with `π * star π = N`, the scalar `∏ τ, Φ_τ(star π) ^ (-b τ)`
  contributes `(N : ℝ) ^ (-∑ τ, b τ)` (`TauCeti.CMType.norm_map_prod_embedding_star_zpow_sq`);
* at every prime `p` and embedding `j : ℂ →+* F` into an ultrametric normed field over `ℚ_[p]`,
  `GL_n × GL_1`-equivariance of `br` over `F` turns a diagonal shift `d` at the last coordinate
  into a bound on the Weyl gauge of `c • branchingRestriction ψ` at `1`
  (`TauCeti.CMType.weylGauge_smul_branchingRestriction_le_of_diag`), preserving `integralFormsAt`.

## Main definitions

* `TauCeti.CMType.branchingRestriction`: corank-one restriction of coinduced functions via a
  branching matrix.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.padicComponents_blockSuccHom`: `p`-adic components of the
  finite block inclusion.
* `TauCeti.CMType.branchingRestriction_mem_algebraicModularForms`,
  `TauCeti.CMType.branchingRestriction_mem_algebraicModularFormsOfLevel`: preservation of
  smoothness and level.
* `TauCeti.CMType.re_star_dotProduct_prodGramMatrix_smul_branchingRestriction_le`,
  `TauCeti.CMType.norm_map_prod_embedding_star_zpow_sq`: archimedean conjugated squared Gram norm
  bound and level-factor norm identity.
* `TauCeti.CMType.weylGauge_smul_branchingRestriction_le_of_diag`,
  `TauCeti.CMType.smul_branchingRestriction_mem_integralFormsAt_one_of_diag`,
  `TauCeti.CMType.weylGauge_smul_branchingRestriction_le`,
  `TauCeti.CMType.smul_branchingRestriction_mem_integralFormsAt_one`: `p`-adic gauge and
  integrality preservation under branching restriction.

## Attribution

Adapted from `New.Data.restrictToY` in `grh/src/New/UpperBound/Objects/Columns.lean` and
`New.Data.GaugeLe.restrictToY_of_diag`, `New.Data.GaugeLe.restrictToY`, and
`New.Data.weylNormSq_restrictToY_le` in `grh/src/New/UpperBound/Divisibility/ChainValuation.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`, stated in general for `CMType` and
`FramedHermitianSpace.standard`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField Representation TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti

namespace finiteAdelicUnitaryGroup

/-- The `p`-adic components of the finite block inclusion are `glBlockSucc` of the components. -/
@[simp]
theorem padicComponents_blockSuccHom {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {T : Type*} (σ : T → E →+* F) {n : ℕ} (g : finiteAdelicUnitaryGroup E (Fin n)) (τ : T) :
    padicComponents p σ (blockSuccHom E n g) τ = glBlockSucc F n (padicComponents p σ g τ) := by
  rw [padicComponents_apply, coe_blockSuccHom, RingHom.map_glBlockSucc, padicComponents_apply]

end finiteAdelicUnitaryGroup

namespace CMType

section LevelFactor

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)

/-- **Squared modulus of a conjugated level-factor product.** If `π ∈ E` satisfies
`π * star π = (N : E)` for a positive integer `N`, then for any integer exponents `b` on the
infinite places and any complex ring homomorphism `σ : ℂ →+* ℂ`, the squared modulus of
`σ (∏ τ, Φ.embedding τ (star π) ^ (-b τ))` is `(N : ℝ) ^ (-∑ τ, b τ)`. -/
theorem norm_map_prod_embedding_star_zpow_sq
    {π : E} {N : ℕ} (hN : 0 < N) (hπ : π * star π = (N : E))
    (b : InfinitePlace E → ℤ) (σ : ℂ →+* ℂ) :
    ‖σ (∏ τ, Φ.embedding τ (star π) ^ (-b τ))‖ ^ 2 = (N : ℝ) ^ (-∑ τ, b τ) := by
  have hplace (τ : InfinitePlace E) : ‖σ (Φ.embedding τ (star π))‖ ^ 2 = (N : ℝ) := by
    have hmul : ‖σ (Φ.embedding τ π) * σ (Φ.embedding τ (star π))‖ = (N : ℝ) := by
      rw [← map_mul, ← map_mul, hπ, map_natCast, map_natCast, Complex.norm_natCast]
    have hconj : σ (Φ.embedding τ (star π)) = starRingEnd ℂ (σ (Φ.embedding τ π)) := by
      rw [IsCMField.star_eq_complexConj]
      simpa only [RingHom.comp_apply] using
        IsCMField.complexEmbedding_complexConj (K := E) (σ.comp (Φ.embedding τ)) π
    rw [norm_mul, hconj, Complex.norm_conj, ← sq] at hmul
    rw [hconj, Complex.norm_conj]
    exact hmul
  rw [map_prod, norm_prod, ← Finset.prod_pow, ← Finset.sum_neg_distrib,
    ← Real.rpow_intCast, Int.cast_sum, Real.rpow_sum_of_pos (Nat.cast_pos.mpr hN)]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [map_zpow₀, norm_zpow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
    zpow_natCast, hplace τ, Real.rpow_intCast]

end LevelFactor

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) (n : ℕ) (ν κ₀ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] [∀ τ, DecidableEq (BoundedSSYT n (κ₀ τ))]

local notation "X₁" => FramedHermitianSpace.standard E (Fin (n + 1))
local notation "X₀" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ₁" => Φ.schurWeightRep (n + 1) ν e
local notation "ρ₀" => Φ.schurWeightRep n κ₀ e

/-- **Corank-one branching restriction** of coinduced functions on the standard definite space of
rank `n + 1` to rank `n`: evaluate at `blockSuccHom E n g` and apply the branching matrix `br` to
the Weyl coordinates. -/
def branchingRestriction
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) * br) :
    coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁) →ₗ[ℂ]
      coindV (X₀).finiteRationalEmbedding ((X₀).coefficientRep ρ₀) where
  toFun ψ :=
    ⟨fun g ↦ WeylCoord.ofCoords (br *ᵥ (ψ.val (blockSuccHom E n g)).coords), fun γ g ↦ by
      have hγ' : glBlockSucc E n (γ : GL (Fin n) E) ∈ unitaryGroupOf (X₁).gram := by
        rw [FramedHermitianSpace.gram_standard, unitaryGroupOf_one]
        have hγ : (γ : GL (Fin n) E) ∈ unitarySubgroup (GL (Fin n) E) := by
          simpa only [FramedHermitianSpace.gram_standard, unitaryGroupOf_one] using γ.property
        replace hγ := Unitary.mem_iff.1 hγ
        exact Unitary.mem_iff.2
          ⟨by rw [← glBlockSucc_star, ← map_mul, hγ.1, map_one],
           by rw [← glBlockSucc_star, ← map_mul, hγ.2, map_one]⟩
      let γ' : unitaryGroupOf (X₁).gram := ⟨glBlockSucc E n (γ : GL (Fin n) E), hγ'⟩
      have hrat : blockSuccHom E n ((X₀).finiteRationalEmbedding γ) =
          (X₁).finiteRationalEmbedding γ' := Subtype.ext <| by
        rw [coe_blockSuccHom, FramedHermitianSpace.coe_finiteRationalEmbedding_standard,
          FramedHermitianSpace.coe_finiteRationalEmbedding_standard, RingHom.map_glBlockSucc]
      apply WeylCoord.ext
      dsimp only
      rw [map_mul, hrat, ψ.property γ',
        Φ.coords_coefficientRep_schurWeightRep_standard ν e γ',
        Φ.coords_coefficientRep_schurWeightRep_standard κ₀ e γ, mulVec_mulVec]
      have hmap : (fun τ ↦ GeneralLinearGroup.map (ComplexEmbedding.conjugate (Φ.embedding τ))
            (γ' : GL (Fin (n + 1)) E)) =
          fun τ ↦ glBlockSucc ℂ n (GeneralLinearGroup.map
            (ComplexEmbedding.conjugate (Φ.embedding τ)) (γ : GL (Fin n) E)) := by
        funext τ
        exact RingHom.map_glBlockSucc _ _
      rw [hmap, hbr, ← mulVec_mulVec]⟩
  map_add' ψ₁ ψ₂ := Subtype.ext <| funext fun g ↦ WeylCoord.ext <| by
    simp [mulVec_add]
  map_smul' c ψ := Subtype.ext <| funext fun g ↦ WeylCoord.ext <| by
    simp [mulVec_smul]

variable {Φ n ν κ₀ e}

/-- Evaluating `branchingRestriction` at `g` applies `br` to the coordinates of `ψ` at
`blockSuccHom E n g`. -/
@[simp]
theorem branchingRestriction_apply
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) * br)
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    (Φ.branchingRestriction n ν κ₀ e br hbr ψ).val g =
      WeylCoord.ofCoords (br *ᵥ (ψ.val (blockSuccHom E n g)).coords) :=
  (rfl)

/-- In coordinates, `branchingRestriction` multiplies the value at `blockSuccHom E n g` by `br`. -/
theorem coords_branchingRestriction_apply
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) * br)
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    ((Φ.branchingRestriction n ν κ₀ e br hbr ψ).val g).coords =
      br *ᵥ (ψ.val (blockSuccHom E n g)).coords :=
  (rfl)

/-- **Branching restriction preserves algebraic modular forms**: the stabilizer of the restriction
contains the open preimage under `blockSuccHom E n` of the stabilizer of `ψ`. -/
theorem branchingRestriction_mem_algebraicModularForms
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ}
    {hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) * br}
    {ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁)}
    (hψ : ψ ∈ (X₁).algebraicModularForms ρ₁) :
    Φ.branchingRestriction n ν κ₀ e br hbr ψ ∈ (X₀).algebraicModularForms ρ₀ := by
  rw [FramedHermitianSpace.mem_algebraicModularForms_iff] at hψ ⊢
  obtain ⟨U, hU⟩ := hψ
  refine ⟨⟨U.toSubgroup.comap (blockSuccHom E n),
    U.isOpen.preimage (continuous_blockSuccHom E n)⟩, fun k hk g ↦ ?_⟩
  simp only [branchingRestriction_apply, map_mul, hU (blockSuccHom E n k) hk (blockSuccHom E n g)]

/-- **Branching restriction preserves level forms** for any subgroup `J` mapping into `K` under
`blockSuccHom E n`, with the pulled-back character. -/
theorem branchingRestriction_mem_algebraicModularFormsOfLevel
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ}
    {hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) * br}
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin (n + 1)))} {χ : K →* ℂ}
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ' : J →* ℂ}
    (hJK : J ≤ K.comap (blockSuccHom E n))
    (hχ : ∀ k : J, χ' k = χ ⟨blockSuccHom E n k, hJK k.property⟩)
    {ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁)}
    (hψ : ψ ∈ (X₁).algebraicModularFormsOfLevel ρ₁ K χ) :
    Φ.branchingRestriction n ν κ₀ e br hbr ψ ∈ (X₀).algebraicModularFormsOfLevel ρ₀ J χ' := by
  rw [FramedHermitianSpace.mem_algebraicModularFormsOfLevel_iff] at hψ ⊢
  refine ⟨branchingRestriction_mem_algebraicModularForms hψ.1, fun k g ↦ ?_⟩
  apply WeylCoord.ext
  rw [coords_branchingRestriction_apply, map_mul,
    hψ.2 ⟨blockSuccHom E n k, hJK k.property⟩ (blockSuccHom E n g),
    ← hχ k, WeylCoord.coords_smul, mulVec_smul, WeylCoord.coords_smul,
    coords_branchingRestriction_apply]

/-- Applying any ring homomorphism `f : ℂ →+* R` to the coordinates of `c • branchingRestriction ψ`
for an integer matrix `br` factors out `f c` and `br.map (Int.castRingHom R)`. -/
private theorem comp_coords_smul_branchingRestriction {R : Type*} [CommRing R] (f : ℂ →+* R)
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    (c : ℂ) (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    f ∘ ((c • Φ.branchingRestriction n ν κ₀ e (br.map (Int.castRingHom ℂ)) hbr ψ).val g).coords =
      f c • (br.map (Int.castRingHom R) *ᵥ (f ∘ (ψ.val (blockSuccHom E n g)).coords)) := by
  ext i
  simp only [Function.comp_apply, Submodule.coe_smul, Pi.smul_apply, WeylCoord.coords_smul,
    coords_branchingRestriction_apply, smul_eq_mul, map_mul, mulVec, dotProduct, map_sum,
    map_apply, Int.coe_castRingHom, map_intCast]

/-! ### Archimedean squared Gram norm bound -/

/-- **Archimedean squared-norm bound under integral branching restriction.** If an integer
branching matrix `br` has squared multi-place Gram operator norm at most `C`, then for every ring
homomorphism `σ : ℂ →+* ℂ` and scalar `c : ℂ`, multiplying the restriction by `c` multiplies the
conjugated squared Gram norm at `g` by at most `‖σ c‖ ^ 2 * C` relative to `ψ` at
`blockSuccHom E n g`. -/
theorem re_star_dotProduct_prodGramMatrix_smul_branchingRestriction_le
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    {C : ℝ}
    (hnorm : ∀ ξ : (∀ τ, BoundedSSYT (n + 1) (ν τ)) → ℂ,
      (star (br.map (Int.castRingHom ℂ) *ᵥ ξ) ⬝ᵥ
          prodGramMatrix ℂ (fun _ ↦ n) κ₀ *ᵥ (br.map (Int.castRingHom ℂ) *ᵥ ξ)).re ≤
        C * (star ξ ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ n + 1) ν *ᵥ ξ).re)
    (σ : ℂ →+* ℂ) (c : ℂ)
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    let v := σ ∘ ((c • Φ.branchingRestriction n ν κ₀ e (br.map (Int.castRingHom ℂ)) hbr ψ).val
      g).coords
    let w := σ ∘ (ψ.val (blockSuccHom E n g)).coords
    (star v ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ n) κ₀ *ᵥ v).re ≤
      ‖σ c‖ ^ 2 * C * (star w ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ n + 1) ν *ᵥ w).re := by
  intro v w
  have hv : v = σ c • (br.map (Int.castRingHom ℂ) *ᵥ w) :=
    comp_coords_smul_branchingRestriction σ c ψ g
  have hsq : (star v ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ n) κ₀ *ᵥ v).re =
      ‖σ c‖ ^ 2 * (star (br.map (Int.castRingHom ℂ) *ᵥ w) ⬝ᵥ
        prodGramMatrix ℂ (fun _ ↦ n) κ₀ *ᵥ (br.map (Int.castRingHom ℂ) *ᵥ w)).re := by
    have hstar : star v = star (σ c) • star (br.map (Int.castRingHom ℂ) *ᵥ w) := by
      ext i
      simp only [hv, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
    rw [hstar, hv, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.re_ofReal_mul]
  rw [hsq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hnorm w) (sq_nonneg _)

/-! ### `p`-adic gauge bounds under integral branching restriction -/

section PadicGauge

variable {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)

local notation "σp" => fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))

/-- **`p`-adic gauge bound under diagonal shift.** Let `br` be an integer branching matrix that is
`GL_n × GL_1`-equivariant over `F` with exponents `b`. If a finite adelic point `d` of rank `n + 1`
has `p`-adic components `diagonal (Fin.snoc 1 (s τ))` and `c : ℂ` satisfies
`‖j c‖ ≤ ‖∏ τ, (((s τ)⁻¹ ^ b τ : Fˣ) : F)‖`, then the Weyl gauge of `c • branchingRestriction ψ`
at `g` is at most the Weyl gauge of `ψ` at `blockSuccHom E n g * d`. -/
theorem weylGauge_smul_branchingRestriction_le_of_diag
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbrℂ : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    {b : InfinitePlace E → ℤ}
    (hbrF : ∀ (g : InfinitePlace E → GL (Fin n) F) (z : InfinitePlace E → Fˣ),
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) * glBlockSucc F n (g τ)) :
              Matrix _ _ F) =
        (∏ τ, ((z τ ^ b τ : Fˣ) : F)) •
          ((prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ F) *
            br.map (Int.castRingHom F)))
    {d : finiteAdelicUnitaryGroup E (Fin (n + 1))} {s : InfinitePlace E → Fˣ}
    (hd : ∀ τ, padicComponents p σp d τ = GeneralLinearGroup.diagonal (Fin.snoc 1 (s τ)))
    {c : ℂ} (hc : ‖j c‖ ≤ ‖∏ τ, (((s τ)⁻¹ ^ b τ : Fˣ) : F)‖)
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    weylGauge (N := fun _ ↦ n) j κ₀ e (padicComponents p σp) g
        ((c • Φ.branchingRestriction n ν κ₀ e (br.map (Int.castRingHom ℂ)) hbrℂ ψ).val g).coords ≤
      weylGauge (N := fun _ ↦ n + 1) j ν e (padicComponents p σp) (blockSuccHom E n g * d)
        (ψ.val (blockSuccHom E n g)).coords := by
  have hgd : padicComponents p σp (blockSuccHom E n g * d)⁻¹ =
      fun τ ↦ GeneralLinearGroup.diagonal (Fin.snoc 1 (s τ)⁻¹) *
        glBlockSucc F n (padicComponents p σp g⁻¹ τ) := by
    funext τ
    rw [_root_.mul_inv_rev, map_mul, Pi.mul_apply, map_inv, Pi.inv_apply, hd τ,
      ← map_inv (blockSuccHom E n), padicComponents_blockSuccHom]
    congr 1
    rw [← map_inv GeneralLinearGroup.diagonal]
    congr 1
    ext i
    induction i using Fin.lastCases <;> simp
  rw [weylGauge_apply, weylGauge_apply, comp_coords_smul_branchingRestriction j c ψ g,
    mulVec_smul, hgd]
  exact Matrix.norm_smul_mulVec_mulVec_le_of_mul_eq_smul
    (br.map (Int.castRingHom F)) _ _ (j ∘ (ψ.val (blockSuccHom E n g)).coords)
    (fun i k ↦ by simpa only [map_apply, Int.coe_castRingHom] using
      IsUltrametricDist.norm_intCast_le_one F (br i k))
    (hbrF (padicComponents p σp g⁻¹) (fun τ ↦ (s τ)⁻¹)) hc

/-- **Integrality preservation under diagonal shift.** Under the hypotheses of
`weylGauge_smul_branchingRestriction_le_of_diag`, a form integral at `d` restricts to a form
integral at `1`. -/
theorem smul_branchingRestriction_mem_integralFormsAt_one_of_diag
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbrℂ : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    {b : InfinitePlace E → ℤ}
    (hbrF : ∀ (g : InfinitePlace E → GL (Fin n) F) (z : InfinitePlace E → Fˣ),
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) * glBlockSucc F n (g τ)) :
              Matrix _ _ F) =
        (∏ τ, ((z τ ^ b τ : Fˣ) : F)) •
          ((prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ F) *
            br.map (Int.castRingHom F)))
    {d : finiteAdelicUnitaryGroup E (Fin (n + 1))} {s : InfinitePlace E → Fˣ}
    (hd : ∀ τ, padicComponents p σp d τ = GeneralLinearGroup.diagonal (Fin.snoc 1 (s τ)))
    {c : ℂ} (hc : ‖j c‖ ≤ ‖∏ τ, (((s τ)⁻¹ ^ b τ : Fˣ) : F)‖)
    {ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁)}
    (hψ : ψ ∈ Φ.integralFormsAt ν e p j d) :
    c • Φ.branchingRestriction n ν κ₀ e (br.map (Int.castRingHom ℂ)) hbrℂ ψ ∈
      Φ.integralFormsAt κ₀ e p j 1 := by
  rw [mem_integralFormsAt] at hψ ⊢
  intro g
  rw [mul_one]
  exact (weylGauge_smul_branchingRestriction_le_of_diag p j hbrF hd hc ψ g).trans
    (hψ (blockSuccHom E n g))

/-- **`p`-adic gauge bound at base point `1`.** If `br` is an integer branching matrix intertwining
`glBlockSucc` over `F` and `‖j c‖ ≤ 1`, then `c • branchingRestriction ψ` does not increase the
Weyl gauge at `g` relative to `ψ` at `blockSuccHom E n g`. -/
theorem weylGauge_smul_branchingRestriction_le
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbrℂ : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    (hbrF : ∀ g : InfinitePlace E → GL (Fin n) F,
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ glBlockSucc F n (g τ)) : Matrix _ _ F) =
        (prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ F) *
          br.map (Int.castRingHom F))
    {c : ℂ} (hc : ‖j c‖ ≤ 1)
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    weylGauge (N := fun _ ↦ n) j κ₀ e (padicComponents p σp) g
        ((c • Φ.branchingRestriction n ν κ₀ e (br.map (Int.castRingHom ℂ)) hbrℂ ψ).val g).coords ≤
      weylGauge (N := fun _ ↦ n + 1) j ν e (padicComponents p σp) (blockSuccHom E n g)
        (ψ.val (blockSuccHom E n g)).coords := by
  have hgl : padicComponents p σp (blockSuccHom E n g)⁻¹ =
      fun τ ↦ glBlockSucc F n (padicComponents p σp g⁻¹ τ) := by
    funext τ
    rw [← map_inv, padicComponents_blockSuccHom]
  rw [weylGauge_apply, weylGauge_apply, comp_coords_smul_branchingRestriction j c ψ g,
    mulVec_smul, hgl]
  exact Matrix.norm_smul_mulVec_mulVec_le_of_mul_eq_smul (a := (1 : F))
    (br.map (Int.castRingHom F)) _ _ (j ∘ (ψ.val (blockSuccHom E n g)).coords)
    (fun i k ↦ by simpa only [map_apply, Int.coe_castRingHom] using
      IsUltrametricDist.norm_intCast_le_one F (br i k))
    (by simpa only [one_smul] using hbrF (padicComponents p σp g⁻¹))
    (by simpa only [norm_one] using hc)

/-- **Integrality preservation at base point `1`.** If `br` is an integer branching matrix
intertwining `glBlockSucc` over `F` and `‖j c‖ ≤ 1`, then `c • branchingRestriction` carries forms
integral at `1` to forms integral at `1`. -/
theorem smul_branchingRestriction_mem_integralFormsAt_one
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbrℂ : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    (hbrF : ∀ g : InfinitePlace E → GL (Fin n) F,
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ glBlockSucc F n (g τ)) : Matrix _ _ F) =
        (prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ F) *
          br.map (Int.castRingHom F))
    {c : ℂ} (hc : ‖j c‖ ≤ 1)
    {ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁)}
    (hψ : ψ ∈ Φ.integralFormsAt ν e p j 1) :
    c • Φ.branchingRestriction n ν κ₀ e (br.map (Int.castRingHom ℂ)) hbrℂ ψ ∈
      Φ.integralFormsAt κ₀ e p j 1 := by
  rw [mem_integralFormsAt] at hψ ⊢
  intro g
  rw [mul_one]
  exact (weylGauge_smul_branchingRestriction_le p j hbrF hc ψ g).trans
    (by simpa only [mul_one] using hψ (blockSuccHom E n g))

end PadicGauge

end CMType

end TauCeti
