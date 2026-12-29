/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.BlockSucc
import TauCeti.Algebra.Group.Fin.Tuple
import TauCeti.Analysis.Matrix.Ultra.Intertwining
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.PadicComponents
import TauCeti.RepresentationTheory.Coinduced.Precomp

/-!
# Corank-one branching restriction of algebraic modular forms

Let `E` be a CM field with CM type `Φ`, let `(ν, e)` be a weight of `U(n + 1)^Φ` and `(κ₀, e₀)` a
weight of `U(n)^Φ`, and let `br` be a branching matrix intertwining the block inclusion
`g ↦ glBlockSucc g` of `GL_n(ℂ)^Φ` into `GL_{n+1}(ℂ)^Φ`. Restricting a coinduced function `ψ` on
the standard definite space of rank `n + 1` along the finite adelic block inclusion
`g ↦ glBlockSucc g` (`TauCeti.finiteAdelicUnitaryGroup.blockSuccHom`) and applying `br` to its
Weyl coordinates defines a linear map `TauCeti.CMType.branchingRestriction` to the coinduced
functions of weight `(κ₀, e₀)` on rank `n`. It is equivariant for right translation along
`blockSuccHom E n`, preserves algebraic modular forms, and carries forms of a level `(K, χ)` to
forms of level `(J, χ')` for any `J ≤ K.comap (blockSuccHom E n)`, where `χ'` is `χ` pulled back
along `blockSuccHom E n` (`χ' k = χ (blockSuccHom E n k)`).

When `br` has integer entries:
* at every complex ring homomorphism `σ : ℂ →+* ℂ`, a Gram operator norm bound on `br` yields the
  corresponding bound on the conjugated squared Gram norms of `c • branchingRestriction ψ`
  (`TauCeti.CMType.re_star_dotProduct_prodGramMatrix_smul_branchingRestriction_le`);
* at every prime `p` and embedding `j : ℂ →+* F` into a normed field over `ℚ_[p]`, intertwining
  with a shift `d` by a scalar `a : F` yields, for any `c : ℂ` with `‖j c‖ ≤ ‖a‖`, a bound at
  every finite adelic point `g` on the Weyl gauge of `(c • branchingRestriction ψ) g` relative to
  the Weyl gauge at `blockSuccHom E n g * d` of `ψ (blockSuccHom E n g)`
  (`TauCeti.CMType.weylGauge_smul_branchingRestriction_le_of_mul_eq_smul`), so
  `c • branchingRestriction` carries forms integral at `d` to forms integral at `1`
  (`TauCeti.CMType.smul_branchingRestriction_mem_integralFormsAt_one_of_mul_eq_smul`). Specializing
  to a diagonal shift `d` or to `d = 1` gives the diagonal-shift and base-point-`1` corollaries.

## Main definitions

* `TauCeti.CMType.branchingRestriction`: corank-one restriction of coinduced functions via a
  branching matrix.

## Main results

* `TauCeti.CMType.branchingRestriction_coind`: equivariance with respect to right translation along
  `blockSuccHom`.
* `TauCeti.CMType.branchingRestriction_mem_algebraicModularForms`,
  `TauCeti.CMType.branchingRestriction_mem_algebraicModularFormsOfLevel`: preservation of
  smoothness and level.
* `TauCeti.CMType.re_star_dotProduct_prodGramMatrix_smul_branchingRestriction_le`: archimedean
  conjugated squared Gram norm bound.
* `TauCeti.CMType.weylGauge_smul_branchingRestriction_le_of_mul_eq_smul`,
  `TauCeti.CMType.smul_branchingRestriction_mem_integralFormsAt_one_of_mul_eq_smul`,
  `TauCeti.CMType.weylGauge_smul_branchingRestriction_le_of_diag`,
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

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) (n : ℕ) (ν κ₀ : InfinitePlace E → YoungDiagram) (e e₀ : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] [∀ τ, DecidableEq (BoundedSSYT n (κ₀ τ))]

local notation "X₁" => FramedHermitianSpace.standard E (Fin (n + 1))
local notation "X₀" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ₁" => Φ.schurWeightRep (n + 1) ν e
local notation "ρ₀" => Φ.schurWeightRep n κ₀ e₀

/-- Rational block inclusion on the standard definite unitary group. -/
private def standardBlockSuccHom (E : Type*) [Field E] [NumberField E] [IsCMField E] (n : ℕ) :
    unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram →*
      unitaryGroupOf (FramedHermitianSpace.standard E (Fin (n + 1))).gram :=
  ((glBlockSucc E n).comp
    (unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram).subtype).codRestrict
      (unitaryGroupOf (FramedHermitianSpace.standard E (Fin (n + 1))).gram) fun γ ↦ by
        rw [MonoidHom.comp_apply, Subgroup.coe_subtype, FramedHermitianSpace.gram_standard,
          unitaryGroupOf_one]
        exact glBlockSucc_mem_unitarySubgroup E n <| by
          simpa only [FramedHermitianSpace.gram_standard, unitaryGroupOf_one] using γ.property

private theorem coe_standardBlockSuccHom (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (n : ℕ) (γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram) :
    (standardBlockSuccHom E n γ : GL (Fin (n + 1)) E) = glBlockSucc E n γ :=
  rfl

private theorem finiteRationalEmbedding_comp_standardBlockSuccHom (E : Type*) [Field E]
    [NumberField E] [IsCMField E] (n : ℕ) :
    (FramedHermitianSpace.standard E (Fin (n + 1))).finiteRationalEmbedding.comp
        (standardBlockSuccHom E n) =
      (blockSuccHom E n).comp
        (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding :=
  MonoidHom.ext fun γ ↦ Subtype.ext <| by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, coe_blockSuccHom,
      FramedHermitianSpace.coe_finiteRationalEmbedding_standard,
      FramedHermitianSpace.coe_finiteRationalEmbedding_standard, coe_standardBlockSuccHom]
    exact RingHom.map_glBlockSucc (algebraMap E (FiniteAdeleRing (𝓞 E) E)) (γ : GL (Fin n) E)

/-- The corank-one branching restriction bundled as an intertwining map along `blockSuccHom E n`. -/
private def branchingRestrictionMap
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) * br) :
    Representation.IntertwiningMap
      ((coind (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁)).comp (blockSuccHom E n) :
        Representation ℂ (finiteAdelicUnitaryGroup E (Fin n)) _)
      (coind (X₀).finiteRationalEmbedding ((X₀).coefficientRep ρ₀)) :=
  let f : Representation.IntertwiningMap
      (((X₁).coefficientRep ρ₁).comp (standardBlockSuccHom E n)) ((X₀).coefficientRep ρ₀) :=
    { toLinearMap :=
        (WeylCoord.toCoords (fun _ ↦ n + 1) ν).symm.arrowCongr
          (WeylCoord.toCoords (fun _ ↦ n) κ₀).symm (Matrix.toLin' br)
      isIntertwining' γ := LinearMap.ext fun x ↦ WeylCoord.ext <| by
        simp only [LinearMap.comp_apply, MonoidHom.comp_apply]
        rw [WeylCoord.coords_arrowCongr_toLin',
          Φ.coords_coefficientRep_schurWeightRep_standard ν e (standardBlockSuccHom E n γ),
          Φ.coords_coefficientRep_schurWeightRep_standard κ₀ e₀ γ,
          WeylCoord.coords_arrowCongr_toLin', mulVec_mulVec]
        have hmap : (fun τ ↦ GeneralLinearGroup.map (ComplexEmbedding.conjugate (Φ.embedding τ))
              (standardBlockSuccHom E n γ : GL (Fin (n + 1)) E)) =
            fun τ ↦ glBlockSucc ℂ n (GeneralLinearGroup.map
              (ComplexEmbedding.conjugate (Φ.embedding τ)) (γ : GL (Fin n) E)) := by
          funext τ
          rw [coe_standardBlockSuccHom, RingHom.map_glBlockSucc]
        rw [hmap, hbr, ← mulVec_mulVec] }
  (coindMap (X₀).finiteRationalEmbedding f).comp
    (coindPrecomp (τ := ((X₁).coefficientRep ρ₁).comp (standardBlockSuccHom E n))
      (finiteRationalEmbedding_comp_standardBlockSuccHom E n) (fun _ ↦ rfl))

/-- **Corank-one branching restriction** of coinduced functions on the standard definite space of
rank `n + 1` to rank `n`: evaluate at `blockSuccHom E n g` and apply the branching matrix `br` to
the Weyl coordinates. -/
def branchingRestriction
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) * br) :
    coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁) →ₗ[ℂ]
      coindV (X₀).finiteRationalEmbedding ((X₀).coefficientRep ρ₀) :=
  (Φ.branchingRestrictionMap n ν κ₀ e e₀ br hbr).toLinearMap

variable {Φ n ν κ₀ e e₀}

/-- Evaluating `branchingRestriction` at `g` applies `br` to the coordinates of `ψ` at
`blockSuccHom E n g`. -/
@[simp]
theorem branchingRestriction_apply
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) * br)
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    (Φ.branchingRestriction n ν κ₀ e e₀ br hbr ψ).val g =
      WeylCoord.ofCoords (br *ᵥ (ψ.val (blockSuccHom E n g)).coords) :=
  WeylCoord.ext <| by
    simp only [branchingRestriction, branchingRestrictionMap, IntertwiningMap.coe_toLinearMap,
      IntertwiningMap.comp_apply, coe_coindMap_apply_apply, coindPrecomp_apply,
      IntertwiningMap.coe_mk, WeylCoord.coords_arrowCongr_toLin']

/-- In coordinates, `branchingRestriction` multiplies the value at `blockSuccHom E n g` by `br`. -/
theorem coords_branchingRestriction_apply
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) * br)
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    ((Φ.branchingRestriction n ν κ₀ e e₀ br hbr ψ).val g).coords =
      br *ᵥ (ψ.val (blockSuccHom E n g)).coords := by
  rw [branchingRestriction_apply]

/-- `branchingRestriction` is equivariant with respect to right translation along
`blockSuccHom E n`. -/
theorem branchingRestriction_coind
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) * br)
    (h : finiteAdelicUnitaryGroup E (Fin n))
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁)) :
    Φ.branchingRestriction n ν κ₀ e e₀ br hbr
        (coind (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁) (blockSuccHom E n h) ψ) =
      coind (X₀).finiteRationalEmbedding ((X₀).coefficientRep ρ₀) h
        (Φ.branchingRestriction n ν κ₀ e e₀ br hbr ψ) :=
  IntertwiningMap.isIntertwining _ _ (Φ.branchingRestrictionMap n ν κ₀ e e₀ br hbr) h ψ

/-- **Branching restriction preserves algebraic modular forms**: if `ψ` is an algebraic modular
form of weight `(ν, e)` on rank `n + 1`, then its branching restriction is an algebraic modular
form of weight `(κ₀, e₀)` on rank `n`. -/
theorem branchingRestriction_mem_algebraicModularForms
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ}
    {hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) * br}
    {ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁)}
    (hψ : ψ ∈ (X₁).algebraicModularForms ρ₁) :
    Φ.branchingRestriction n ν κ₀ e e₀ br hbr ψ ∈ (X₀).algebraicModularForms ρ₀ := by
  rw [FramedHermitianSpace.algebraicModularForms_def] at hψ ⊢
  rw [mem_smoothVectors_iff] at hψ
  refine (Φ.branchingRestrictionMap n ν κ₀ e e₀ br hbr).apply_mem_smoothVectors ?_
  rw [mem_smoothVectors_iff, stabilizer_comp]
  exact hψ.preimage (continuous_blockSuccHom E n)

/-- **Branching restriction preserves level forms** for any subgroup `J` mapping into `K` under
`blockSuccHom E n`, with the pulled-back character. -/
theorem branchingRestriction_mem_algebraicModularFormsOfLevel
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ}
    {hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) * br}
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin (n + 1)))} {χ : K →* ℂ}
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ' : J →* ℂ}
    (hJK : J ≤ K.comap (blockSuccHom E n))
    (hχ : ∀ k : J, χ' k = χ ⟨blockSuccHom E n k, hJK k.property⟩)
    {ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁)}
    (hψ : ψ ∈ (X₁).algebraicModularFormsOfLevel ρ₁ K χ) :
    Φ.branchingRestriction n ν κ₀ e e₀ br hbr ψ ∈ (X₀).algebraicModularFormsOfLevel ρ₀ J χ' := by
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
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    (c : ℂ) (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    f ∘ ((c • Φ.branchingRestriction n ν κ₀ e e₀ (br.map (Int.castRingHom ℂ)) hbr ψ).val g).coords =
      f c • (br.map (Int.castRingHom R) *ᵥ (f ∘ (ψ.val (blockSuccHom E n g)).coords)) := by
  ext i
  simp only [Function.comp_apply, Submodule.coe_smul, Pi.smul_apply, WeylCoord.coords_smul,
    coords_branchingRestriction_apply, smul_eq_mul, map_mul, f.map_mulVec, Matrix.map_map]
  rw [← RingHom.coe_comp, RingHom.ext_int (f.comp (Int.castRingHom ℂ)) (Int.castRingHom R)]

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
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    {C : ℝ}
    (hnorm : ∀ ξ : (∀ τ, BoundedSSYT (n + 1) (ν τ)) → ℂ,
      (star (br.map (Int.castRingHom ℂ) *ᵥ ξ) ⬝ᵥ
          prodGramMatrix ℂ (fun _ ↦ n) κ₀ *ᵥ (br.map (Int.castRingHom ℂ) *ᵥ ξ)).re ≤
        C * (star ξ ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ n + 1) ν *ᵥ ξ).re)
    (σ : ℂ →+* ℂ) (c : ℂ)
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    let v := σ ∘ ((c • Φ.branchingRestriction n ν κ₀ e e₀ (br.map (Int.castRingHom ℂ)) hbr ψ).val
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
    have hsmul : WeylCoord.ofCoords (N := fun _ ↦ n) (μ := κ₀) v =
        σ c • WeylCoord.ofCoords (br.map (Int.castRingHom ℂ) *ᵥ w) :=
      WeylCoord.ext <| by rw [WeylCoord.coords_smul, hv]
    have hnormsq := congrArg (‖·‖ ^ 2) hsmul
    rw [norm_smul, mul_pow, WeylCoord.norm_sq_eq, WeylCoord.norm_sq_eq,
      WeylCoord.toCoords_apply, WeylCoord.toCoords_apply] at hnormsq
    exact hnormsq
  rw [hsq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hnorm w) (sq_nonneg _)

/-! ### `p`-adic gauge bounds under integral branching restriction -/

section PadicGauge

variable {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)

local notation "σp" => fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))

/-- **`p`-adic gauge bound under an arbitrary shift.** Let `br` be an integer branching matrix,
`d` a finite adelic point of rank `n + 1`, and `a : F` a scalar such that `br` intertwines the
action of `(padicComponents p σp d τ)⁻¹ * glBlockSucc F n (g τ)` with `a` times the action of `g`
over `F`. If `‖j c‖ ≤ ‖a‖`, then at every finite adelic point `g`, the Weyl gauge at `g` of the
value of `c • branchingRestriction ψ` at `g` is at most the Weyl gauge at `blockSuccHom E n g * d`
of the value `ψ (blockSuccHom E n g)`. -/
theorem weylGauge_smul_branchingRestriction_le_of_mul_eq_smul
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbrℂ : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    {d : finiteAdelicUnitaryGroup E (Fin (n + 1))} {a : F}
    (hbrF : ∀ g : InfinitePlace E → GL (Fin n) F,
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ (padicComponents p σp d τ)⁻¹ * glBlockSucc F n (g τ)) :
              Matrix _ _ F) =
        a • ((prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ F) *
            br.map (Int.castRingHom F)))
    {c : ℂ} (hc : ‖j c‖ ≤ ‖a‖)
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    weylGauge (N := fun _ ↦ n) j κ₀ e₀ (padicComponents p σp) g
        ((c • Φ.branchingRestriction n ν κ₀ e e₀
          (br.map (Int.castRingHom ℂ)) hbrℂ ψ).val g).coords ≤
      weylGauge (N := fun _ ↦ n + 1) j ν e (padicComponents p σp) (blockSuccHom E n g * d)
        (ψ.val (blockSuccHom E n g)).coords := by
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  have hgd : padicComponents p σp (blockSuccHom E n g * d)⁻¹ =
      fun τ ↦ (padicComponents p σp d τ)⁻¹ * glBlockSucc F n (padicComponents p σp g⁻¹ τ) := by
    funext τ
    simp only [_root_.mul_inv_rev, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply,
      padicComponents_blockSuccHom]
  rw [weylGauge_apply, weylGauge_apply, comp_coords_smul_branchingRestriction j c ψ g,
    mulVec_smul, hgd]
  exact Matrix.norm_smul_mulVec_mulVec_le_of_mul_eq_smul
    (br.map (Int.castRingHom F)) _ _ (j ∘ (ψ.val (blockSuccHom E n g)).coords)
    (fun i k ↦ by simpa only [map_apply, Int.coe_castRingHom] using
      IsUltrametricDist.norm_intCast_le_one F (br i k))
    (hbrF (padicComponents p σp g⁻¹)) hc

/-- **Integrality preservation under an arbitrary shift.** Under the hypotheses of
`weylGauge_smul_branchingRestriction_le_of_mul_eq_smul`, if `ψ` is integral at `d`, then
`c • branchingRestriction ψ` is integral at `1`. -/
theorem smul_branchingRestriction_mem_integralFormsAt_one_of_mul_eq_smul [IsUltrametricDist F]
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbrℂ : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    {d : finiteAdelicUnitaryGroup E (Fin (n + 1))} {a : F}
    (hbrF : ∀ g : InfinitePlace E → GL (Fin n) F,
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ (padicComponents p σp d τ)⁻¹ * glBlockSucc F n (g τ)) :
              Matrix _ _ F) =
        a • ((prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ F) *
            br.map (Int.castRingHom F)))
    {c : ℂ} (hc : ‖j c‖ ≤ ‖a‖)
    {ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁)}
    (hψ : ψ ∈ Φ.integralFormsAt ν e p j d) :
    c • Φ.branchingRestriction n ν κ₀ e e₀ (br.map (Int.castRingHom ℂ)) hbrℂ ψ ∈
      Φ.integralFormsAt κ₀ e₀ p j 1 := by
  rw [mem_integralFormsAt] at hψ ⊢
  intro g
  rw [mul_one]
  exact (weylGauge_smul_branchingRestriction_le_of_mul_eq_smul p j hbrF hc ψ g).trans
    (hψ (blockSuccHom E n g))

private theorem intertwining_of_diag
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {b : InfinitePlace E → ℤ}
    (hbrF : ∀ (g : InfinitePlace E → GL (Fin n) F) (z : InfinitePlace E → Fˣ),
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) * glBlockSucc F n (g τ)) :
              Matrix _ _ F) =
        (∏ τ, ((z τ ^ b τ : Fˣ) : F)) •
          ((prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ F) *
            br.map (Int.castRingHom F)))
    {d : finiteAdelicUnitaryGroup E (Fin (n + 1))} {s : InfinitePlace E → Fˣ}
    (hd : ∀ τ, padicComponents p σp d τ = GeneralLinearGroup.diagonal (Fin.snoc 1 (s τ)))
    (g : InfinitePlace E → GL (Fin n) F) :
    br.map (Int.castRingHom F) *
        (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ (padicComponents p σp d τ)⁻¹ * glBlockSucc F n (g τ)) :
            Matrix _ _ F) =
      (∏ τ, (((s τ)⁻¹ ^ b τ : Fˣ) : F)) •
        ((prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ F) *
          br.map (Int.castRingHom F)) := by
  have hd_inv (τ : InfinitePlace E) :
      (padicComponents p σp d τ)⁻¹ = GeneralLinearGroup.diagonal (Fin.snoc 1 (s τ)⁻¹) := by
    rw [hd τ, ← map_inv GeneralLinearGroup.diagonal, Fin.inv_snoc, inv_one]
  simpa only [hd_inv] using hbrF g (fun τ ↦ (s τ)⁻¹)

private theorem intertwining_of_one
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    (hbrF : ∀ g : InfinitePlace E → GL (Fin n) F,
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ glBlockSucc F n (g τ)) : Matrix _ _ F) =
        (prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ F) *
          br.map (Int.castRingHom F))
    (g : InfinitePlace E → GL (Fin n) F) :
    br.map (Int.castRingHom F) *
        (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ (padicComponents p σp (1 : finiteAdelicUnitaryGroup E (Fin (n + 1))) τ)⁻¹ *
            glBlockSucc F n (g τ)) : Matrix _ _ F) =
      (1 : F) • ((prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ F) *
          br.map (Int.castRingHom F)) := by
  simpa only [map_one, Pi.one_apply, inv_one, one_mul, one_smul] using hbrF g

/-- **`p`-adic gauge bound under diagonal shift.** Let `br` be an integer branching matrix that is
`GL_n × GL_1`-equivariant over `F` with exponents `b`. If a finite adelic point `d` of rank `n + 1`
has `p`-adic components `diagonal (Fin.snoc 1 (s τ))` and `c : ℂ` satisfies
`‖j c‖ ≤ ‖∏ τ, (((s τ)⁻¹ ^ b τ : Fˣ) : F)‖`, then the Weyl gauge at `g` of the value of
`c • branchingRestriction ψ` at `g` is at most the Weyl gauge at `blockSuccHom E n g * d` of the
value `ψ (blockSuccHom E n g)`. -/
theorem weylGauge_smul_branchingRestriction_le_of_diag
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbrℂ : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    {b : InfinitePlace E → ℤ}
    (hbrF : ∀ (g : InfinitePlace E → GL (Fin n) F) (z : InfinitePlace E → Fˣ),
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) * glBlockSucc F n (g τ)) :
              Matrix _ _ F) =
        (∏ τ, ((z τ ^ b τ : Fˣ) : F)) •
          ((prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ F) *
            br.map (Int.castRingHom F)))
    {d : finiteAdelicUnitaryGroup E (Fin (n + 1))} {s : InfinitePlace E → Fˣ}
    (hd : ∀ τ, padicComponents p σp d τ = GeneralLinearGroup.diagonal (Fin.snoc 1 (s τ)))
    {c : ℂ} (hc : ‖j c‖ ≤ ‖∏ τ, (((s τ)⁻¹ ^ b τ : Fˣ) : F)‖)
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    weylGauge (N := fun _ ↦ n) j κ₀ e₀ (padicComponents p σp) g
        ((c • Φ.branchingRestriction n ν κ₀ e e₀
          (br.map (Int.castRingHom ℂ)) hbrℂ ψ).val g).coords ≤
      weylGauge (N := fun _ ↦ n + 1) j ν e (padicComponents p σp) (blockSuccHom E n g * d)
        (ψ.val (blockSuccHom E n g)).coords :=
  weylGauge_smul_branchingRestriction_le_of_mul_eq_smul p j
    (intertwining_of_diag p j hbrF hd) hc ψ g

/-- **Integrality preservation under diagonal shift.** Under the hypotheses of
`weylGauge_smul_branchingRestriction_le_of_diag`, if `ψ` is integral at `d`, then
`c • branchingRestriction ψ` is integral at `1`. -/
theorem smul_branchingRestriction_mem_integralFormsAt_one_of_diag [IsUltrametricDist F]
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbrℂ : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    {b : InfinitePlace E → ℤ}
    (hbrF : ∀ (g : InfinitePlace E → GL (Fin n) F) (z : InfinitePlace E → Fˣ),
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) * glBlockSucc F n (g τ)) :
              Matrix _ _ F) =
        (∏ τ, ((z τ ^ b τ : Fˣ) : F)) •
          ((prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ F) *
            br.map (Int.castRingHom F)))
    {d : finiteAdelicUnitaryGroup E (Fin (n + 1))} {s : InfinitePlace E → Fˣ}
    (hd : ∀ τ, padicComponents p σp d τ = GeneralLinearGroup.diagonal (Fin.snoc 1 (s τ)))
    {c : ℂ} (hc : ‖j c‖ ≤ ‖∏ τ, (((s τ)⁻¹ ^ b τ : Fˣ) : F)‖)
    {ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁)}
    (hψ : ψ ∈ Φ.integralFormsAt ν e p j d) :
    c • Φ.branchingRestriction n ν κ₀ e e₀ (br.map (Int.castRingHom ℂ)) hbrℂ ψ ∈
      Φ.integralFormsAt κ₀ e₀ p j 1 :=
  smul_branchingRestriction_mem_integralFormsAt_one_of_mul_eq_smul p j
    (intertwining_of_diag p j hbrF hd) hc hψ

/-- **`p`-adic gauge bound at base point `1`.** If `br` is an integer branching matrix intertwining
`glBlockSucc` over `F` and `‖j c‖ ≤ 1`, then the Weyl gauge at `g` of the value of
`c • branchingRestriction ψ` at `g` is at most the Weyl gauge at `blockSuccHom E n g` of the value
`ψ (blockSuccHom E n g)`. -/
theorem weylGauge_smul_branchingRestriction_le
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbrℂ : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    (hbrF : ∀ g : InfinitePlace E → GL (Fin n) F,
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ glBlockSucc F n (g τ)) : Matrix _ _ F) =
        (prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ F) *
          br.map (Int.castRingHom F))
    {c : ℂ} (hc : ‖j c‖ ≤ 1)
    (ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁))
    (g : finiteAdelicUnitaryGroup E (Fin n)) :
    weylGauge (N := fun _ ↦ n) j κ₀ e₀ (padicComponents p σp) g
        ((c • Φ.branchingRestriction n ν κ₀ e e₀
          (br.map (Int.castRingHom ℂ)) hbrℂ ψ).val g).coords ≤
      weylGauge (N := fun _ ↦ n + 1) j ν e (padicComponents p σp) (blockSuccHom E n g)
        (ψ.val (blockSuccHom E n g)).coords := by
  simpa only [mul_one] using
    weylGauge_smul_branchingRestriction_le_of_mul_eq_smul p j (d := 1) (a := (1 : F))
      (intertwining_of_one p j hbrF) (by simpa only [norm_one] using hc) ψ g

/-- **Integrality preservation at base point `1`.** If `br` is an integer branching matrix
intertwining `glBlockSucc` over `F` and `‖j c‖ ≤ 1`, then `c • branchingRestriction` carries forms
integral at `1` to forms integral at `1`. -/
theorem smul_branchingRestriction_mem_integralFormsAt_one [IsUltrametricDist F]
    {br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℤ}
    {hbrℂ : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br.map (Int.castRingHom ℂ) * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ ℂ) *
          br.map (Int.castRingHom ℂ)}
    (hbrF : ∀ g : InfinitePlace E → GL (Fin n) F,
      br.map (Int.castRingHom F) *
          (prodSchurRep (R := F) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ glBlockSucc F n (g τ)) : Matrix _ _ F) =
        (prodSchurRep (R := F) (N := fun _ ↦ n) κ₀ e₀ g : Matrix _ _ F) *
          br.map (Int.castRingHom F))
    {c : ℂ} (hc : ‖j c‖ ≤ 1)
    {ψ : coindV (X₁).finiteRationalEmbedding ((X₁).coefficientRep ρ₁)}
    (hψ : ψ ∈ Φ.integralFormsAt ν e p j 1) :
    c • Φ.branchingRestriction n ν κ₀ e e₀ (br.map (Int.castRingHom ℂ)) hbrℂ ψ ∈
      Φ.integralFormsAt κ₀ e₀ p j 1 :=
  smul_branchingRestriction_mem_integralFormsAt_one_of_mul_eq_smul p j (d := 1) (a := (1 : F))
    (intertwining_of_one p j hbrF) (by simpa only [norm_one] using hc) hψ

end PadicGauge

end TauCeti.CMType
