/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.Diagonal.Line
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Edge.Seesaw
import TauCeti.Algebra.MvPolynomial.Supported
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.OrthogonalSum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.Multiplier

/-!
# Seesaws and line-flip integration on diagonal turns

Throughout this file, `Y^i_j` denotes `gridSpace W 0 false i j` (the ordinary grid `z = false`),
while `Y'^i_j` denotes `gridSpace W 0 true j i` (the enlarged grid `z = true`).

A diagonal turn at `(j, j)` moves periods across the common subdiagonal space
`S = Y'^(j+1)_j = Y^(j+1)_j` in three steps:

* **First seesaw** (`exists_forall_sum_integral_mul_swap_lift_diagEmbed_eq`): using the
  orthogonal-sum factorisation `exists_norm_eq_one_modKernel_eq_columnLineKernel_mul` and the
  proportionality of periods
  (`IsEdgeFamily.exists_forall_sum_integral_mul_swap_lift_mul_ofInfinite_eq`),
  proportionality of `columnLineKernel`-weighted integrals on `S` implies proportionality of
  diagonal periods along `diagEmbed : G(Y^j_j) → G(Y'^j_j)`.
* **Line-flip integration** (`exists_integral_columnLineKernel_eq`): integrating the pointwise
  line-flip identity `exists_columnLineKernel_eq` turns a `columnLineKernel`-weighted integral into
  a Fourier sum of `rowLineKernel`-weighted integrals.
* **Second seesaw** (`exists_forall_sum_integral_rowLineKernel_mul_swap_lift_eq`): using
  `exists_norm_eq_one_modKernel_eq_rowLineKernel_mul` and the proportionality of periods again,
  proportionality of diagonal periods along `diagEmbed : G(Y^(j+1)_(j+1)) → G(Y'^(j+1)_(j+1))`
  implies proportionality of `rowLineKernel`-weighted integrals on `S`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.diagEmbed`: the embedding `G(Y^j_j) → G(Y'^j_j)` sending
  `h` to `h ⊕ f^j` (with `f = W.lineFlipScalar (D.gridRayModulus ξ)`), reindexed along
  `gridDiagEquiv`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.height_subdiagGroupEquiv`,
  `TauCeti.OneSidedBound.AdmissibleData.height_diagEmbed_le`: height compatibility of
  `subdiagGroupEquiv` and `diagEmbed`.
* `TauCeti.OneSidedBound.AdmissibleData.continuous_columnLineKernel`,
  `TauCeti.OneSidedBound.AdmissibleData.hasModerateGrowth_columnLineKernel`,
  `TauCeti.OneSidedBound.AdmissibleData.continuous_rowLineKernel`,
  `TauCeti.OneSidedBound.AdmissibleData.hasModerateGrowth_rowLineKernel`: continuity and moderate
  growth of the two diagonal line kernels on `G(Y'^(j+1)_j)`.
* `TauCeti.OneSidedBound.AdmissibleData.exists_forall_sum_integral_mul_swap_lift_diagEmbed_eq`:
  the first seesaw of a diagonal turn.
* `TauCeti.OneSidedBound.AdmissibleData.exists_forall_sum_integral_rowLineKernel_mul_swap_lift_eq`:
  the second seesaw of a diagonal turn.
* `TauCeti.OneSidedBound.AdmissibleData.exists_integral_columnLineKernel_eq`: the integral form
  of the line-flip identity.

## Attribution

Adapted from `New.Data.height_subdiagMap`, `New.Data.columnLineKernel`, `New.Data.rowLineKernel`,
`New.Data.isProportional_of_columnPeriod`, `New.Data.IsProportional.exists_rowPeriod_eq_mul`, and
`New.Data.periodPairing_columnLineKernel_eq` in
`src/New/Determinant/AuxiliaryForms/DiagonalTurns.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Matrix NumberField
open NumberField.IsCMField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

variable [IsCMField (P.hostField (22 * D.e))]

/-! ### Diagonal embedding, subdiagonal heights, and moderate growth of line kernels -/

/-- The diagonal embedding `G(Y^j_j) → G(Y'^j_j)` sending `h` to `h ⊕ f^j` reindexed along
`gridDiagEquiv hj`, where `f = W.lineFlipScalar (D.gridRayModulus ξ)`. -/
def diagEmbed (W : WeilData (P.hostCMType (22 * D.e))) {m j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (h : adelicUnitaryGroup E (D.gridSign false 0 j j)) :
    adelicUnitaryGroup E (D.gridSign true 0 j j) :=
  adelicUnitaryGroup.reindexEquivOfEq E (D.gridDiagEquiv hj)
    (((D.gridDiagEquiv hj).comp_symm_eq _ _).2 (D.gridSign_comp_gridDiagEquiv hj).symm)
    (adelicUnitaryGroup.sumHom E _ _
      (h, adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j)))

/-- The underlying adelic matrix pair of `diagEmbed`. -/
@[simp]
theorem coe_diagEmbed (W : WeilData (P.hostCMType (22 * D.e))) {m j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (h : adelicUnitaryGroup E (D.gridSign false 0 j j)) :
    (D.diagEmbed W hj ξ h : GL (D.GridIndex true j j) (InfiniteAdeleRing E) ×
        GL (D.GridIndex true j j) 𝔸ᶠ[E]) =
      adelicUnitaryGroup.reindexEquiv E (D.gridDiagEquiv hj)
        (Sum.elim (D.gridSign false 0 j j) (fun _ : Unit ↦ (-1 : ℤˣ) ^ j))
        (adelicUnitaryGroup.sumHom E _ _
          (h, adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j))) := by
  simp [diagEmbed]

/-- `diagEmbed` is continuous. -/
@[fun_prop]
theorem continuous_diagEmbed (W : WeilData (P.hostCMType (22 * D.e))) {m j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    Continuous (D.diagEmbed W hj ξ) := by
  unfold diagEmbed
  fun_prop

omit [IsCMField (P.hostField (22 * D.e))] in
/-- `subdiagGroupEquiv j` is continuous, as an instance of `continuous_reindexEquivOfEq`. -/
@[fun_prop]
theorem continuous_subdiagGroupEquiv (j : ℕ) :
    Continuous (D.subdiagGroupEquiv j) :=
  (adelicUnitaryGroup.continuous_reindexEquivOfEq (D.subdiagEquiv j)
      (((D.subdiagEquiv j).comp_symm_eq _ _).2 (D.gridSign_comp_subdiagEquiv j).symm)).congr
    fun g ↦ Subtype.ext ((adelicUnitaryGroup.coe_reindexEquivOfEq _ _ g).trans
      (D.coe_subdiagGroupEquiv j g).symm)

/-- `subdiagGroupEquiv j` preserves heights between `Y'^(j+1)_j` and `Y^(j+1)_j`. -/
@[simp]
theorem height_subdiagGroupEquiv (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (g : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1))) :
    (D.gridSpace W 0 false (j + 1) j).height (D.subdiagGroupEquiv j g) =
      (D.gridSpace W 0 true j (j + 1)).height g := by
  rw [FramedHermitianSpace.height_eq_of_frame_eq (D.frame_gridSpace_subdiag W j) (g' :=
      adelicUnitaryGroup.reindexEquiv E (D.subdiagEquiv j).symm _ (D.subdiagGroupEquiv j g)),
    FramedHermitianSpace.height_reindex]
  simp [coe_subdiagGroupEquiv]

/-- The height of `diagEmbed W hj ξ h` in `Y'^j_j` is bounded by a constant multiple of the height
of `h` in `Y^j_j`. -/
theorem height_diagEmbed_le (W : WeilData (P.hostCMType (22 * D.e))) {m j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (h : adelicUnitaryGroup E (D.gridSign false 0 j j)) :
    (D.gridSpace W 0 true j j).height (D.diagEmbed W hj ξ h) ≤
      (D.lineSpace j).height
          (adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j)) *
        (D.gridSpace W 0 false j j).height h := by
  calc (D.gridSpace W 0 true j j).height (D.diagEmbed W hj ξ h)
      = (((D.gridSpace W 0 false j j).sum (D.lineSpace j)).reindex (D.gridDiagEquiv hj)).height
          (adelicUnitaryGroup.reindexEquiv E (D.gridDiagEquiv hj)
            (Sum.elim (D.gridSign false 0 j j) (fun _ : Unit ↦ (-1 : ℤˣ) ^ j))
            (adelicUnitaryGroup.sumHom E _ _
              (h, adelicUnitaryGroup.ofFinite E _
                (W.lineFlipScalar (D.gridRayModulus ξ) ^ j)))) :=
        FramedHermitianSpace.height_eq_of_frame_eq (D.frame_gridSpace_diag W hj)
          (D.coe_diagEmbed W hj ξ h)
    _ = ((D.gridSpace W 0 false j j).sum (D.lineSpace j)).height
          (adelicUnitaryGroup.sumHom E _ _
            (h, adelicUnitaryGroup.ofFinite E _
              (W.lineFlipScalar (D.gridRayModulus ξ) ^ j))) :=
        FramedHermitianSpace.height_reindex _ _ _
    _ ≤ (D.gridSpace W 0 false j j).height h *
          (D.lineSpace j).height
            (adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j)) :=
        FramedHermitianSpace.height_sum_le_mul _ _ _ _
    _ = _ := mul_comm _ _

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]

omit [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))] in
/-- Moderate growth on `Y^(j+1)_j` transfers along `subdiagGroupEquiv j` to `Y'^(j+1)_j`, since
the latter preserves heights (`height_subdiagGroupEquiv`). -/
private theorem hasModerateGrowth_comp_subdiagGroupEquiv (j : ℕ)
    {F : adelicUnitaryGroup E (D.gridSign false 0 (j + 1) j) → ℂ}
    (hF : (D.gridSpace W 0 false (j + 1) j).HasModerateGrowth F) :
    (D.gridSpace W 0 true j (j + 1)).HasModerateGrowth fun g ↦ F (D.subdiagGroupEquiv j g) := by
  obtain ⟨C, B, hC⟩ := (D.gridSpace W 0 false (j + 1) j).hasModerateGrowth_iff.1 hF
  refine (D.gridSpace W 0 true j (j + 1)).hasModerateGrowth_iff.2 ⟨C, B, fun g ↦ ?_⟩
  rw [← D.height_subdiagGroupEquiv W j g]
  exact hC (D.subdiagGroupEquiv j g)

/-- `columnLineKernel` is continuous on `G(Y'^(j+1)_j)`. -/
@[fun_prop]
theorem continuous_columnLineKernel {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ false j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (θ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) j)
      (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)) →L[ℂ] ℂ)
    (Ψ : (D.GridIndex false (j + 1) j × Unit →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) j × Unit) ℂ) :
    Continuous (D.columnLineKernel h₄ h₇ W j υ ξ hχ θ Ψ P) := by
  have hcont := (W.continuous_modKernel 1 (D.gridAutChar υ ξ false j _ hχ) h₄ h₇ θ
    (D.isConjFree_gridRayModulus ξ) Ψ P).comp
    ((continuous_const (y := adelicUnitaryGroup.ofFinite E (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)
      (W.lineFlipScalar (D.gridRayModulus ξ) ^ j))).prodMk (D.continuous_subdiagGroupEquiv j))
  exact hcont.congr fun g ↦ (D.columnLineKernel_def h₄ h₇ W j υ ξ hχ θ Ψ P g).symm

/-- `rowLineKernel` is continuous on `G(Y'^(j+1)_j)`. -/
@[fun_prop]
theorem continuous_rowLineKernel {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (θ : W.spaceOfData (pairSigns (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
      (D.gridSign false 0 (j + 1) j)) →L[ℂ] ℂ)
    (Ψ : (Unit × D.GridIndex false (j + 1) j →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × Unit × D.GridIndex false (j + 1) j) ℂ) :
    Continuous (D.rowLineKernel h₄ h₇ W j υ ξ hχ θ Ψ P) := by
  have hcont := (W.continuous_modKernel (D.gridAutChar υ ξ true j _ hχ)
    (normOneAutomorphicRestriction W.υ) h₄ h₇ θ (D.isConjFree_gridRayModulus ξ) Ψ P).comp
    ((D.continuous_subdiagGroupEquiv j).prodMk
      (continuous_const (y := adelicUnitaryGroup.ofFinite E (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
        (W.lineFlipScalar (D.gridRayModulus ξ) ^ (j + 1)))))
  exact hcont.congr fun g ↦ (D.rowLineKernel_def h₄ h₇ W j υ ξ hχ θ Ψ P g).symm

/-- `columnLineKernel` has moderate growth on `Y'^(j+1)_j`. -/
theorem hasModerateGrowth_columnLineKernel {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ false j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) j)
      (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.lineSpace j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors θ)
    (Ψ : (D.GridIndex false (j + 1) j × Unit →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) j × Unit) ℂ) :
    (D.gridSpace W 0 true j (j + 1)).HasModerateGrowth
      (D.columnLineKernel h₄ h₇ W j υ ξ hχ θ Ψ P) := by
  have hmod := (W.pairThetaKernel 1 (D.gridAutChar υ ξ false j _ hχ) h₄ h₇ hθ).swap
    |>.hasModerateGrowth_theta_omega
      (W.modDatum (D.isConjFree_gridRayModulus ξ) Ψ (Fock.polyVector _ P))
      (adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j))
  refine (D.hasModerateGrowth_comp_subdiagGroupEquiv W j hmod).of_norm_le fun g ↦ le_of_eq ?_
  rw [D.columnLineKernel_def]
  simp only [WeilData.modKernel_apply, WeilData.pairTheta_apply, WeilData.pairThetaKernel_theta,
    WeilData.pairThetaKernel_omega, FramedHermitianSpace.ThetaKernel.swap_theta,
    FramedHermitianSpace.ThetaKernel.swap_omega_apply]

/-- `rowLineKernel` has moderate growth on `Y'^(j+1)_j`. -/
theorem hasModerateGrowth_rowLineKernel {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    {θ : W.spaceOfData (pairSigns (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
      (D.gridSign false 0 (j + 1) j)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false (j + 1) j).hom (D.lineSpace (j + 1))).rationalVectors θ)
    (Ψ : (Unit × D.GridIndex false (j + 1) j →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × Unit × D.GridIndex false (j + 1) j) ℂ) :
    (D.gridSpace W 0 true j (j + 1)).HasModerateGrowth
      (D.rowLineKernel h₄ h₇ W j υ ξ hχ θ Ψ P) := by
  have hmod := W.hasModerateGrowth_modKernel (D.gridAutChar υ ξ true j _ hχ)
    (normOneAutomorphicRestriction W.υ) h₄ h₇ hθ (D.isConjFree_gridRayModulus ξ) Ψ P
    (adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ (j + 1)))
  refine (D.hasModerateGrowth_comp_subdiagGroupEquiv W j hmod).of_norm_le fun g ↦ le_of_eq ?_
  rw [D.rowLineKernel_def]

/-! ### First seesaw: from `columnLineKernel`-weighted integrals to diagonal periods -/

omit [IsCMField (P.hostField (22 * D.e))] [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))] in
/-- The coordinate embeddings for the `Y^k_k` and line blocks cover all coordinates of
`Y'^(k+1)_k × Y'^k_k`. -/
private theorem range_diagCoord_union {k : ℕ} (hk : k ≤ 2 ^ D.e) :
    Set.range (Prod.map (id : InfinitePlace E → InfinitePlace E)
        (Prod.map (D.subdiagEquiv k).symm (D.gridDiagEquiv hk ∘ Sum.inl))) ∪
      Set.range (Prod.map (id : InfinitePlace E → InfinitePlace E)
        (Prod.map (D.subdiagEquiv k).symm (D.gridDiagEquiv hk ∘ Sum.inr))) = Set.univ := by
  ext ⟨τ, a, b⟩
  simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  cases hb : (D.gridDiagEquiv hk).symm b with
  | inl b₁ => exact Or.inl ⟨(τ, D.subdiagEquiv k a, b₁), by simp [← hb]⟩
  | inr b₂ => exact Or.inr ⟨(τ, D.subdiagEquiv k a, b₂), by simp [← hb]⟩

/-- **First seesaw of a diagonal turn.** For `k ≤ 2 ^ D.e`, if the `columnLineKernel`-weighted
periods on `S = Y'^(k+1)_k = Y^(k+1)_k` of `f j i` against the real translates of the lifts of
`y j i` along `Y^k_k → Y^(k+1)_k` are proportional to `c` for every line polynomial `P₂` and every
real point `z` of `Y^(k+1)_k`, then for every real point `r` of `Y'^k_k` and every Fock vector `v`
the diagonal periods of `y j i` against the real translates of the transposed lifts of `f j i`
along `Y'^k_k → Y'^(k+1)_k` are proportional to `c`. -/
theorem exists_forall_sum_integral_mul_swap_lift_diagEmbed_eq {m k : ℕ} (hk : k ≤ 2 ^ D.e)
    {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)]
    {υ : U →ₜ* Circle} {ξ : J → MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ_diag : ∀ j x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ (ξ j) false k (Fintype.card (D.GridIndex false k k)) x = 1}
    {hχ_sub : ∀ j x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ (ξ j) false k (Fintype.card (D.GridIndex false (k + 1) k)) x = 1}
    {ν : Measure (((D.GridIndex true k (k + 1) × D.GridIndex true k k → InfiniteAdeleRing E) ×
        (D.GridIndex true k (k + 1) × D.GridIndex true k k → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 true k k).hom (D.gridSpace W 0 true k (k + 1))).rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns (D.gridSign true 0 k (k + 1)) (D.gridSign true 0 k k)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 true k k).hom (D.gridSpace W 0 true k (k + 1))).rationalVectors ν θ)
    {ν₁ : Measure (((D.GridIndex false (k + 1) k × D.GridIndex false k k → InfiniteAdeleRing E) ×
        (D.GridIndex false (k + 1) k × D.GridIndex false k k → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 false k k).hom (D.gridSpace W 0 false (k + 1) k)).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns (D.gridSign false 0 (k + 1) k)
      (D.gridSign false 0 k k)) →L[ℂ] ℂ}
    (hθ₁ : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 false k k).hom (D.gridSpace W 0 false (k + 1) k)).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((D.GridIndex false (k + 1) k × Unit → InfiniteAdeleRing E) ×
        (D.GridIndex false (k + 1) k × Unit → 𝔸ᶠ[E])) ⧸
      ((D.lineSpace k).hom (D.gridSpace W 0 false (k + 1) k)).rationalVectors.range)}
    [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns (D.gridSign false 0 (k + 1) k)
      (fun _ : Unit ↦ (-1 : ℤˣ) ^ k)) →L[ℂ] ℂ}
    (hθ₂ : ReproducingModel.IsThetaFunctional
      ((D.lineSpace k).hom (D.gridSpace W 0 false (k + 1) k)).rationalVectors ν₂ θ₂)
    {μ : Measure (adelicUnitaryGroup E (D.gridSign false 0 k k))} [IsFiniteMeasure μ]
    {μT : Measure (adelicUnitaryGroup E (D.gridSign false 0 (k + 1) k))}
    {ρ : Measure (infiniteAdelicUnitaryGroup E (D.gridSign false 0 k k))}
    {ρT : Measure (infiniteAdelicUnitaryGroup E (D.gridSign false 0 (k + 1) k))} [SFinite ρT]
    {e : Bool → infiniteAdelicUnitaryGroup E (D.gridSign false 0 k k) → ℂ}
    {l : Bool → infiniteAdelicUnitaryGroup E (D.gridSign false 0 (k + 1) k) → ℂ}
    {d : Bool} {P : MvPolynomial (InfinitePlace E × D.GridIndex false (k + 1) k ×
      D.GridIndex false k k) ℂ}
    (hEdge : W.IsEdgeFamily h₄ h₇
      (fun j ↦ D.gridChar υ (ξ j) false k (Fintype.card (D.GridIndex false k k)))
      (fun j ↦ D.gridChar υ (ξ j) false k (Fintype.card (D.GridIndex false (k + 1) k)))
      hχ_diag hχ_sub hθ₁.isLatticeInvariant μ μT ρ ρT e l d P)
    {μT' : Measure (adelicUnitaryGroup E (D.gridSign true 0 k k))}
    {μ' : Measure (adelicUnitaryGroup E (D.gridSign true 0 k (k + 1)))} [IsFiniteMeasure μ']
    {ρT' : Measure (infiniteAdelicUnitaryGroup E (D.gridSign true 0 k k))}
    {ρ' : Measure (infiniteAdelicUnitaryGroup E (D.gridSign true 0 k (k + 1)))}
    {l' : Bool → infiniteAdelicUnitaryGroup E (D.gridSign true 0 k k) → ℂ}
    {e' : Bool → infiniteAdelicUnitaryGroup E (D.gridSign true 0 k (k + 1)) → ℂ}
    {d' : Bool} {P' : MvPolynomial (InfinitePlace E × D.GridIndex true k (k + 1) ×
      D.GridIndex true k k) ℂ}
    (hEdge' : W.IsEdgeFamily h₄ h₇
      (fun j ↦ D.gridChar υ (ξ j) false k (Fintype.card (D.GridIndex true k k)))
      (fun j ↦ D.gridChar υ (ξ j) false k (Fintype.card (D.GridIndex true k (k + 1))))
      (fun j x hx ↦ by rw [D.gridChar_false_diag_true]; exact hχ_diag j x hx)
      (fun j x hx ↦ by rw [D.gridChar_subdiag]; exact hχ_sub j x hx)
      hθ.isLatticeInvariant μT' μ' ρT' ρ' l' e' d' P')
    (Ψ₁ : ∀ j, I j → (D.GridIndex false (k + 1) k × D.GridIndex false k k →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus (ξ j)).finitePart) → ℂ)
    (Ψ₂ : ∀ j, I j → (D.GridIndex false (k + 1) k × Unit →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus (ξ j)).finitePart) → ℂ)
    {u : ∀ j, I j → ℂ} {c : J → ℂ}
    (y : ∀ j, I j → ((D.gridSpace W 0 false k k).formsOfType ρ (e d)).toSubmodule)
    (f : ∀ j, I j → ((D.gridSpace W 0 true k (k + 1)).formsOfType ρ' (e' !d')).toSubmodule)
    (hcol : ∀ (P₂ : MvPolynomial (InfinitePlace E × D.GridIndex false (k + 1) k × Unit) ℂ)
      (z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 (k + 1) k)),
      ∃ β : ℂ, ∀ j, ∑ i, u j i * ∫ g,
        D.columnLineKernel h₄ h₇ W k υ (ξ j) (hχ_sub j) θ₂ (Ψ₂ j i) P₂ g *
        (f j i).val g *
        (W.pairThetaKernel (D.gridAutChar υ (ξ j) false k _ (hχ_diag j))
          (D.gridAutChar υ (ξ j) false k _ (hχ_sub j)) h₄ h₇ hθ₁.isLatticeInvariant).lift μ
          (W.modDatum (D.isConjFree_gridRayModulus (ξ j)) (Ψ₁ j i) (Fock.polyVector _ P))
          (y j i).val (D.subdiagGroupEquiv k g * adelicUnitaryGroup.ofInfinite E _ z) ∂μ' =
        β * c j)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E)
      (pairSigns (D.gridSign true 0 k (k + 1)) (D.gridSign true 0 k k))))
    (r : infiniteAdelicUnitaryGroup E (D.gridSign true 0 k k)) :
    ∃ β : ℂ, ∀ j, ∑ i, u j i * ∫ h, (y j i).val h *
      (W.pairThetaKernel
        (D.gridAutChar υ (ξ j) false k (Fintype.card (D.GridIndex true k k))
          (fun x hx ↦ by rw [D.gridChar_false_diag_true]; exact hχ_diag j x hx))
        (D.gridAutChar υ (ξ j) false k (Fintype.card (D.GridIndex true k (k + 1)))
          (fun x hx ↦ by rw [D.gridChar_subdiag]; exact hχ_sub j x hx))
        h₄ h₇ hθ.isLatticeInvariant).swap.lift μ'
        (W.modDatum (D.isConjFree_gridRayModulus (ξ j))
          (fun r ↦ Ψ₁ j i (r ∘ Prod.map (D.subdiagEquiv k).symm (D.gridDiagEquiv hk ∘ Sum.inl)) *
            Ψ₂ j i (r ∘ Prod.map (D.subdiagEquiv k).symm (D.gridDiagEquiv hk ∘ Sum.inr))) v)
        (f j i).val (D.diagEmbed W hk (ξ j) h * adelicUnitaryGroup.ofInfinite E _ r) ∂μ =
      β * c j := by
  obtain ⟨c₀, -, hsplit⟩ :=
    D.exists_norm_eq_one_modKernel_eq_columnLineKernel_mul h₄ h₇ W hk hθ hθ₁ hθ₂
  have h := hEdge.exists_forall_sum_integral_mul_swap_lift_mul_ofInfinite_eq hEdge'
    (fun j ↦ D.isConjFree_gridRayModulus (ξ j))
    (fun j i r ↦ Ψ₁ j i (r ∘ Prod.map (D.subdiagEquiv k).symm (D.gridDiagEquiv hk ∘ Sum.inl)) *
      Ψ₂ j i (r ∘ Prod.map (D.subdiagEquiv k).symm (D.gridDiagEquiv hk ∘ Sum.inr)))
    (u := u) (c := c) y f
    (N := fun _ _ _ ↦ 1) (n := fun j _ ↦ D.diagEmbed W hk (ξ j))
    (fun _ _ ↦ FramedHermitianSpace.hasModerateGrowth_const (1 : ℂ))
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun j _ ↦ (D.continuous_diagEmbed W hk (ξ j)).measurable)
    (fun j _ ↦ ⟨_, D.height_diagEmbed_le W hk (ξ j)⟩) ?_ v r
  · simpa only [one_mul, gridAutChar_def] using h
  -- Products of renamed polynomials in the `Y^k_k` and line variables span all polynomials.
  rw [eq_top_iff,
    ← MvPolynomial.toSubmodule_range_rename_mul_range_rename (R := ℂ) (D.range_diagCoord_union hk),
    Submodule.mul_le]
  rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩
  refine Submodule.subset_span ⟨P₁, Ψ₁,
    fun j i g ↦ c₀ * D.columnLineKernel h₄ h₇ W k υ (ξ j) (hχ_sub j) θ₂ (Ψ₂ j i) P₂ g,
    fun _ _ ↦ D.subdiagGroupEquiv k,
    fun j i ↦ (D.hasModerateGrowth_columnLineKernel h₄ h₇ W k υ (ξ j) (hχ_sub j)
      hθ₂.isLatticeInvariant (Ψ₂ j i) P₂).const_smul c₀,
    fun j i ↦ (continuous_const.mul
      (D.continuous_columnLineKernel h₄ h₇ W k υ (ξ j) (hχ_sub j) θ₂ (Ψ₂ j i) P₂))
      |>.aestronglyMeasurable,
    fun _ _ ↦ (D.continuous_subdiagGroupEquiv k).measurable, fun z ↦ ?_, fun j i g x ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := hcol P₂ z
    refine ⟨c₀ * β, fun j ↦ ?_⟩
    rw [mul_assoc, ← hβ j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_assoc, integral_const_mul, gridAutChar_def]
    ring
  · have hfac := hsplit υ (ξ j) (hχ_diag j) (hχ_sub j) (Ψ₁ j i) (Ψ₂ j i) P₁ P₂ g
      (D.diagEmbed W hk (ξ j) g) x (D.coe_diagEmbed W hk (ξ j) g)
    simpa only [one_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, gridAutChar_def,
      WeilData.modKernel_apply, WeilData.pairTheta_apply, WeilData.pairThetaKernel_theta,
      WeilData.pairThetaKernel_omega, FramedHermitianSpace.ThetaKernel.swap_theta,
      FramedHermitianSpace.ThetaKernel.swap_omega_apply] using hfac

/-! ### Second seesaw: from diagonal periods to `rowLineKernel`-weighted integrals -/

/-- **Second seesaw of a diagonal turn.** For `k < 2 ^ D.e`, when `υ` is the restriction to the
norm-one ideles of `W.υ`, if the diagonal periods of `y j i` against the real translates of the
lifts of `f j i` along `Y'^(k+1)_k → Y'^(k+1)_(k+1)` are proportional to `c` for every real point
of `Y'^(k+1)_(k+1)`, then for every line polynomial `P₂`, every Fock vector `v`, and every real
point `z` of `Y^(k+1)_k`, the `rowLineKernel`-weighted periods on `S = Y'^(k+1)_k = Y^(k+1)_k` of
`f j i` against the real translates of the transposed lifts of `y j i` along
`Y^(k+1)_k → Y^(k+1)_(k+1)` are proportional to `c`. -/
theorem exists_forall_sum_integral_rowLineKernel_mul_swap_lift_eq {m k : ℕ} (hk : k < 2 ^ D.e)
    {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)]
    {υ : U →ₜ* Circle}
    (hυ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ x = 1)
    (hυ_eq : circleNormOneAutomorphicCharacter υ hυ = normOneAutomorphicRestriction W.υ)
    {ξ : J → MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ_sub : ∀ j x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ (ξ j) true k (Fintype.card (D.GridIndex false (k + 1) k)) x = 1}
    {hχ_diag : ∀ j x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ (ξ j) true k (Fintype.card (D.GridIndex false (k + 1) (k + 1))) x = 1}
    {ν : Measure (((D.GridIndex true (k + 1) (k + 1) × D.GridIndex true k (k + 1) →
        InfiniteAdeleRing E) ×
        (D.GridIndex true (k + 1) (k + 1) × D.GridIndex true k (k + 1) → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 true k (k + 1)).hom
        (D.gridSpace W 0 true (k + 1) (k + 1))).rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns (D.gridSign true 0 (k + 1) (k + 1))
      (D.gridSign true 0 k (k + 1))) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 true k (k + 1)).hom
        (D.gridSpace W 0 true (k + 1) (k + 1))).rationalVectors ν θ)
    {ν₁ : Measure (((D.GridIndex false (k + 1) (k + 1) × D.GridIndex false (k + 1) k →
        InfiniteAdeleRing E) ×
        (D.GridIndex false (k + 1) (k + 1) × D.GridIndex false (k + 1) k → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 false (k + 1) k).hom
        (D.gridSpace W 0 false (k + 1) (k + 1))).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns (D.gridSign false 0 (k + 1) (k + 1))
      (D.gridSign false 0 (k + 1) k)) →L[ℂ] ℂ}
    (hθ₁ : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 false (k + 1) k).hom
        (D.gridSpace W 0 false (k + 1) (k + 1))).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((Unit × D.GridIndex false (k + 1) k → InfiniteAdeleRing E) ×
        (Unit × D.GridIndex false (k + 1) k → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 false (k + 1) k).hom (D.lineSpace (k + 1))).rationalVectors.range)}
    [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns (fun _ : Unit ↦ (-1 : ℤˣ) ^ (k + 1))
      (D.gridSign false 0 (k + 1) k)) →L[ℂ] ℂ}
    (hθ₂ : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 false (k + 1) k).hom (D.lineSpace (k + 1))).rationalVectors ν₂ θ₂)
    {μ : Measure (adelicUnitaryGroup E (D.gridSign true 0 k (k + 1)))} [IsFiniteMeasure μ]
    {μT : Measure (adelicUnitaryGroup E (D.gridSign true 0 (k + 1) (k + 1)))}
    {ρ : Measure (infiniteAdelicUnitaryGroup E (D.gridSign true 0 k (k + 1)))}
    {ρT : Measure (infiniteAdelicUnitaryGroup E (D.gridSign true 0 (k + 1) (k + 1)))} [SFinite ρT]
    {e : Bool → infiniteAdelicUnitaryGroup E (D.gridSign true 0 k (k + 1)) → ℂ}
    {l : Bool → infiniteAdelicUnitaryGroup E (D.gridSign true 0 (k + 1) (k + 1)) → ℂ}
    {d : Bool} {P : MvPolynomial (InfinitePlace E × D.GridIndex true (k + 1) (k + 1) ×
      D.GridIndex true k (k + 1)) ℂ}
    (hEdge : W.IsEdgeFamily h₄ h₇
      (fun j ↦ D.gridChar υ (ξ j) true k (Fintype.card (D.GridIndex true k (k + 1))))
      (fun j ↦ D.gridChar υ (ξ j) true k (Fintype.card (D.GridIndex true (k + 1) (k + 1))))
      (fun j x hx ↦ by rw [D.gridChar_subdiag]; exact hχ_sub j x hx)
      (fun j x hx ↦ by
        rw [D.gridChar_true_diag_true, _root_.mul_apply, hχ_diag j x hx, hυ x hx, one_mul])
      hθ.isLatticeInvariant μ μT ρ ρT e l d P)
    {μT' : Measure (adelicUnitaryGroup E (D.gridSign false 0 (k + 1) k))}
    {μ' : Measure (adelicUnitaryGroup E (D.gridSign false 0 (k + 1) (k + 1)))} [IsFiniteMeasure μ']
    {ρT' : Measure (infiniteAdelicUnitaryGroup E (D.gridSign false 0 (k + 1) k))}
    {ρ' : Measure (infiniteAdelicUnitaryGroup E (D.gridSign false 0 (k + 1) (k + 1)))}
    {l' : Bool → infiniteAdelicUnitaryGroup E (D.gridSign false 0 (k + 1) k) → ℂ}
    {e' : Bool → infiniteAdelicUnitaryGroup E (D.gridSign false 0 (k + 1) (k + 1)) → ℂ}
    {d' : Bool} {P' : MvPolynomial (InfinitePlace E × D.GridIndex false (k + 1) (k + 1) ×
      D.GridIndex false (k + 1) k) ℂ}
    (hEdge' : W.IsEdgeFamily h₄ h₇
      (fun j ↦ D.gridChar υ (ξ j) true k (Fintype.card (D.GridIndex false (k + 1) k)))
      (fun j ↦ D.gridChar υ (ξ j) true k (Fintype.card (D.GridIndex false (k + 1) (k + 1))))
      hχ_sub hχ_diag hθ₁.isLatticeInvariant μT' μ' ρT' ρ' l' e' d' P')
    (Ψ₁ : ∀ j, I j → (D.GridIndex false (k + 1) (k + 1) × D.GridIndex false (k + 1) k →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus (ξ j)).finitePart) → ℂ)
    (Ψ₂ : ∀ j, I j → (Unit × D.GridIndex false (k + 1) k →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus (ξ j)).finitePart) → ℂ)
    {u : ∀ j, I j → ℂ} {c : J → ℂ}
    (f : ∀ j, I j → ((D.gridSpace W 0 true k (k + 1)).formsOfType ρ (e d)).toSubmodule)
    (y : ∀ j, I j → ((D.gridSpace W 0 false (k + 1) (k + 1)).formsOfType ρ' (e' !d')).toSubmodule)
    (hdiag : ∀ r : infiniteAdelicUnitaryGroup E (D.gridSign true 0 (k + 1) (k + 1)),
      ∃ β : ℂ, ∀ j, ∑ i, u j i * ∫ x, (y j i).val x *
        (W.pairThetaKernel
          (D.gridAutChar υ (ξ j) true k (Fintype.card (D.GridIndex true k (k + 1)))
            (fun x hx ↦ by rw [D.gridChar_subdiag]; exact hχ_sub j x hx))
          (D.gridAutChar υ (ξ j) true k (Fintype.card (D.GridIndex true (k + 1) (k + 1)))
            (fun x hx ↦ by
              rw [D.gridChar_true_diag_true, _root_.mul_apply, hχ_diag j x hx, hυ x hx, one_mul]))
          h₄ h₇ hθ.isLatticeInvariant).lift μ
          (W.modDatum (D.isConjFree_gridRayModulus (ξ j))
            (fun r ↦ Ψ₁ j i (r ∘ Prod.map (D.gridDiagEquiv hk ∘ Sum.inl) (D.subdiagEquiv k).symm) *
              Ψ₂ j i (r ∘ Prod.map (D.gridDiagEquiv hk ∘ Sum.inr) (D.subdiagEquiv k).symm))
            (Fock.polyVector _ P))
          (f j i).val (D.diagEmbed W hk (ξ j) x * adelicUnitaryGroup.ofInfinite E _ r) ∂μ' =
        β * c j)
    (P₂ : MvPolynomial (InfinitePlace E × Unit × D.GridIndex false (k + 1) k) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E)
      (pairSigns (D.gridSign false 0 (k + 1) (k + 1)) (D.gridSign false 0 (k + 1) k))))
    (z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 (k + 1) k)) :
    ∃ β : ℂ, ∀ j, ∑ i, u j i * ∫ g,
      D.rowLineKernel h₄ h₇ W k υ (ξ j) (hχ_sub j) θ₂ (Ψ₂ j i) P₂ g *
      (f j i).val g *
      (W.pairThetaKernel (D.gridAutChar υ (ξ j) true k _ (hχ_sub j))
        (D.gridAutChar υ (ξ j) true k _ (hχ_diag j)) h₄ h₇ hθ₁.isLatticeInvariant).swap.lift μ'
        (W.modDatum (D.isConjFree_gridRayModulus (ξ j)) (Ψ₁ j i) v) (y j i).val
        (D.subdiagGroupEquiv k g * adelicUnitaryGroup.ofInfinite E _ z) ∂μ =
      β * c j := by
  obtain ⟨c₀, hc₀, hsplit⟩ :=
    D.exists_norm_eq_one_modKernel_eq_rowLineKernel_mul h₄ h₇ W hk hθ hθ₁ hθ₂
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc₀
    exact zero_ne_one hc₀
  have h := hEdge.exists_forall_sum_integral_mul_swap_lift_mul_ofInfinite_eq hEdge'
    (fun j ↦ D.isConjFree_gridRayModulus (ξ j)) Ψ₁ (u := u) (c := c) f y
    (N := fun j i g ↦ c₀ * D.rowLineKernel h₄ h₇ W k υ (ξ j) (hχ_sub j) θ₂ (Ψ₂ j i) P₂ g)
    (n := fun _ _ ↦ D.subdiagGroupEquiv k)
    (fun j i ↦ (D.hasModerateGrowth_rowLineKernel h₄ h₇ W k υ (ξ j) (hχ_sub j)
      hθ₂.isLatticeInvariant (Ψ₂ j i) P₂).const_smul c₀)
    (fun j i ↦ (continuous_const.mul
      (D.continuous_rowLineKernel h₄ h₇ W k υ (ξ j) (hχ_sub j) θ₂ (Ψ₂ j i) P₂))
      |>.aestronglyMeasurable)
    (fun _ _ ↦ (D.continuous_subdiagGroupEquiv k).measurable)
    (fun _ _ ↦ ⟨1, fun g ↦ by rw [one_mul, D.height_subdiagGroupEquiv W k g]⟩) ?_ v z
  · obtain ⟨β, hβ⟩ := h
    refine ⟨c₀⁻¹ * β, fun j ↦ ?_⟩
    have hj := congrArg (c₀⁻¹ * ·) (hβ j)
    rw [Finset.mul_sum] at hj
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans (hj.trans (by ring))
    simp only [mul_assoc, integral_const_mul, gridAutChar_def]
    rw [mul_left_comm c₀⁻¹ (u j i), inv_mul_cancel_left₀ hc₀_ne]
  -- Every polynomial `p` on `(Y^(k+1)_k, Y^(k+1)_(k+1))` is directly matched.
  refine Submodule.eq_top_iff'.2 fun p ↦ Submodule.subset_span ?_
  refine ⟨MvPolynomial.rename
      (Prod.map id (Prod.map (D.gridDiagEquiv hk ∘ Sum.inl) (D.subdiagEquiv k).symm)) p *
    MvPolynomial.rename
      (Prod.map id (Prod.map (D.gridDiagEquiv hk ∘ Sum.inr) (D.subdiagEquiv k).symm)) P₂,
    fun j i r ↦ Ψ₁ j i (r ∘ Prod.map (D.gridDiagEquiv hk ∘ Sum.inl) (D.subdiagEquiv k).symm) *
      Ψ₂ j i (r ∘ Prod.map (D.gridDiagEquiv hk ∘ Sum.inr) (D.subdiagEquiv k).symm),
    fun _ _ _ ↦ 1, fun j _ ↦ D.diagEmbed W hk (ξ j),
    fun _ _ ↦ FramedHermitianSpace.hasModerateGrowth_const (1 : ℂ),
    fun _ _ ↦ aestronglyMeasurable_const,
    fun j _ ↦ (D.continuous_diagEmbed W hk (ξ j)).measurable,
    fun r ↦ by simpa only [one_mul, gridAutChar_def] using hdiag r, fun j i g x ↦ ?_⟩
  have hfac := hsplit υ (ξ j) hυ hυ_eq (hχ_sub j) (hχ_diag j) (Ψ₁ j i) (Ψ₂ j i) p P₂ g x
    (D.diagEmbed W hk (ξ j) x) (D.coe_diagEmbed W hk (ξ j) x)
  simpa only [one_mul, gridAutChar_def, WeilData.modKernel_apply, WeilData.pairTheta_apply,
    WeilData.pairThetaKernel_theta, WeilData.pairThetaKernel_omega,
    FramedHermitianSpace.ThetaKernel.swap_theta,
    FramedHermitianSpace.ThetaKernel.swap_omega_apply] using hfac.symm

/-! ### Integral form of the line-flip identity -/

/-- **Integral line-flip identity.** Integrating `exists_columnLineKernel_eq` against any function
`F` on `G(Y'^(j+1)_j)` whose products with the `rowLineKernel` summands are integrable turns the
`columnLineKernel`-weighted integral into `C` times the finite Fourier sum of the
`rowLineKernel`-weighted integrals, with `‖C‖ ^ 2 * #(R_𝔪 ^ rk S) = 1`. -/
theorem exists_integral_columnLineKernel_eq {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ_false : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ false j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (hχ_true : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    {μθ : Measure (((D.GridIndex false (j + 1) j × Unit → InfiniteAdeleRing E) ×
        (D.GridIndex false (j + 1) j × Unit → 𝔸ᶠ[E])) ⧸
      ((D.lineSpace j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors.range)}
    [IsProbabilityMeasure μθ] [μθ.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) j)
      (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional
      ((D.lineSpace j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors μθ θ)
    {μθ' : Measure (((Unit × D.GridIndex false (j + 1) j → InfiniteAdeleRing E) ×
        (Unit × D.GridIndex false (j + 1) j → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 false (j + 1) j).hom (D.lineSpace (j + 1))).rationalVectors.range)}
    [IsProbabilityMeasure μθ'] [μθ'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
      (D.gridSign false 0 (j + 1) j)) →L[ℂ] ℂ}
    (hθ' : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 false (j + 1) j).hom (D.lineSpace (j + 1))).rationalVectors μθ' θ')
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)]
    [DecidableEq (integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)] :
    ∃ (ψ : AddChar (integralAdeles (𝓞 E) E ⧸
        completedIdeal E (D.gridRayModulus ξ).finitePart) ℂ) (C : ℂ),
      ‖C‖ ^ 2 * Fintype.card (D.GridIndex false (j + 1) j × Unit →
        integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) = 1 ∧
      ∀ (μ : Measure (adelicUnitaryGroup E (D.gridSign true 0 j (j + 1))))
        (v : D.GridIndex false (j + 1) j × Unit →
          integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)
        (P : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) j × Unit) ℂ)
        (F : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1)) → ℂ),
        (∀ v' : Unit × D.GridIndex false (j + 1) j →
            integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart,
          Integrable (fun g ↦ D.rowLineKernel h₄ h₇ W j υ ξ hχ_true θ' (Pi.single v' 1)
            (Fock.pairFlipPoly (D.gridSign false 0 (j + 1) j)
              (fun _ : Unit ↦ (-1 : ℤˣ) ^ j) (InfinitePlace E) ℂ P) g * F g) μ) →
        ∫ g, D.columnLineKernel h₄ h₇ W j υ ξ hχ_false θ (Pi.single v 1) P g * F g ∂μ =
          C * ∑ v' : Unit × D.GridIndex false (j + 1) j →
              integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart,
            ψ (v' ⬝ᵥ fun q ↦ v q.swap) *
              ∫ g, D.rowLineKernel h₄ h₇ W j υ ξ hχ_true θ' (Pi.single v' 1)
                (Fock.pairFlipPoly (D.gridSign false 0 (j + 1) j)
                  (fun _ : Unit ↦ (-1 : ℤˣ) ^ j) (InfinitePlace E) ℂ P) g * F g ∂μ := by
  obtain ⟨ψ, C, hC, hflip⟩ :=
    D.exists_columnLineKernel_eq h₄ h₇ W j υ ξ hχ_false hχ_true hθ hθ'
  refine ⟨ψ, C, hC, fun μ v P F hint ↦ ?_⟩
  simp_rw [hflip v P, mul_assoc, integral_const_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ fun v' _ ↦ (hint v').const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun v' _ ↦ ?_
  rw [integral_const_mul]

end TauCeti.OneSidedBound.AdmissibleData
