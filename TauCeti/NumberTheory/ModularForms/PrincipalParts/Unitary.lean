/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.NumberTheory.ModularForms.LevelOne.MaximumModulus
import TauCeti.NumberTheory.ModularForms.VectorValued.Slash

/-!
# Uniqueness from nonpositive exponents for unitary representations

Let `ρ : SL₂(ℤ) → GL_ι(ℂ)` preserve a positive definite Hermitian form `H`, that is,
`ρ(γ)ᴴ H ρ(γ) = H` for every `γ`, and let `η` be an exponent for `ρ`, so that
`ρ(T) = diag (exp (2πi η_j))`. The numbers `η_j` are then real. A vector-valued weak form `F` of
weight `k` for `ρ` has expansions `F_j(τ) = ∑ₙ a_F(n) exp (2πi (η_j + n) τ)`. The exponents that
occur are the numbers `η_j + n`; they do not change if `η` is shifted by integers.

This file proves that in weight `k ≤ 0` a weak form is determined by its coefficients at the
exponents `η_j + n ≤ 0`, exponent zero included. If they all vanish, the form tends to zero at
`i∞`, its `H`-norm has a maximum on the upper half-plane, and the form is zero. This is false in
positive weight: every exponent of the cusp form `Δ` of weight `12` is positive. Exponent zero is
needed in weight zero, where constants fixed by `ρ` are weak forms.

Two injective linear coordinate maps follow. The second one has finitely many coordinates.

* The inclusive principal part `P_η`, which records the coefficients at `η_j + n` with `n ≤ 0`, is
  injective as soon as `-1 < η_j` for every `j`. The bound is strict: for `η = -1` constants have
  zero principal part (`gaugePrincipalPart_neg_one_const`). For any exponent `η`, the shifted
  exponent `η + ⌊-η⌋` has components in `(-1, 0]`, and its principal part records exactly the
  coefficients at the exponents `η_j + n ≤ 0` (`gaugePrincipalMap_add_intCast_apply`).
* For weak forms whose coefficients in the gauge `η` vanish below given indices `n₀ j`, the
  coefficients at the finitely many `(j, n)` with `n₀ j ≤ n` and `η_j + n ≤ 0` form an injective
  key. In particular the space `M^η_k(ρ)` of weak forms without negative coefficients in the gauge
  `η` is finite-dimensional, of dimension at most `∑ j, (⌊-η_j⌋ + 1)⁺`.

The components of `F` may be linearly dependent, and `ι` may be empty. No statement is made about
which values of a key occur.

## Main declarations

* `TauCeti.PrincipalPartsOfVectorValuedModularForms.IsVectorWeakForm.eq_of_gaugeCoeff_eq`: two weak
  forms of weight `k ≤ 0` with equal coefficients at all exponents `η_j + n ≤ 0` are equal.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.gaugePrincipalMap_injective`: `P_η` is
  injective if `-1 < η_j` for all `j`.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.nonposExponentKey`: the coefficients at the
  finitely many exponents `η_j + n ≤ 0` with `n₀ j ≤ n`, as a linear map, and
  `TauCeti.PrincipalPartsOfVectorValuedModularForms.injOn_nonposExponentKey`: its injectivity.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.finrank_gaugeHolomorphicForms_le`: the
  dimension bound.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*, in
  *Conformal Field Theory, Automorphic Forms and Related Topics*, Contrib. Math. Comput. Sci. 8,
  Springer, 2014, 247–286 (arXiv:1310.4458), §3.2, for the principal-part map `P_η`.
-/

public noncomputable section

open UpperHalfPlane TauCeti.UpperHalfPlane Function Filter Complex Matrix Module
open scoped ComplexOrder Manifold MatrixGroups MatrixOrder ModularForm Real Topology

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ}
  {H : Matrix ι ι ℂ} {F G : ℍ → ι → ℂ}

/-! ### Consequences of an invariant positive definite form -/

/-- If `ρ(T)` preserves a positive definite Hermitian form, every exponent for `ρ` is real. -/
theorem IsExponent.im_eq_zero (hη : IsExponent ρ η) (hH : H.PosDef)
    (hT : (ρ ModularGroup.T : Matrix ι ι ℂ)ᴴ * H * ρ ModularGroup.T = H) (j : ι) :
    (η j).im = 0 := by
  have h := energyNorm_mulVec_of_conjTranspose_mul_mul_eq hT (Pi.single j 1)
  have hne : energyNorm H (Pi.single j 1) ≠ 0 := by simp [hH.energyNorm_eq_zero_iff]
  have hsmul : (ρ ModularGroup.T : Matrix ι ι ℂ) *ᵥ Pi.single j 1 =
      cexp (2 * π * I * η j) • Pi.single j 1 := by
    rw [isExponent_iff.1 hη, diagonal_mulVec_single, ← Pi.single_smul, smul_eq_mul]
  rw [hsmul, energyNorm_smul, mul_eq_right₀ hne] at h
  exact norm_exp_two_pi_mul_I_mul_eq_one_iff.1 h

namespace IsVectorWeakForm

/-- The norm of a weak form for an invariant Hermitian form `H` transforms by
`‖F (γ • τ)‖_H = ‖c τ + d‖ ^ k * ‖F τ‖_H`. -/
theorem energyNorm_apply_smul (hF : IsVectorWeakForm k ρ F) {γ : SL(2, ℤ)}
    (hγ : (ρ γ : Matrix ι ι ℂ)ᴴ * H * ρ γ = H) (τ : ℍ) :
    energyNorm H (F (γ • τ)) = ‖denom γ τ‖ ^ k * energyNorm H (F τ) := by
  rw [(VectorValuedModularForm.slash_apply_eq_mulVec_iff τ).1 fun j ↦ congrFun (hF.slash_eq γ j) τ,
    energyNorm_smul, norm_zpow, energyNorm_mulVec_of_conjTranspose_mul_mul_eq hγ]

/-- Let `η` be a real exponent. A weak form whose coefficients at the exponents `η_j + n ≤ 0` all
vanish tends to zero at `i∞`. -/
theorem tendsto_zero_of_gaugeCoeff_eq_zero (hF : IsVectorWeakForm k ρ F) (hη : IsExponent ρ η)
    (him : ∀ j, (η j).im = 0) (h0 : ∀ j (n : ℤ), n + (η j).re ≤ 0 → gaugeCoeff 1 η F j n = 0) :
    Tendsto F atImInfty (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun j ↦ ?_
  have hre : ((η j).re : ℂ) = η j := Complex.ext (by simp) (by simp [him j])
  refine tendsto_zero_of_laurentQExpansion_exponentGauge_coeff_eq_zero (r := (η j).re) one_pos
    ?_ ?_ fun n hn ↦ ?_ <;> rw [hre, ← gaugeComponent_def]
  · exact hF.periodic_gaugeComponent hη j
  · exact hF.meromorphicAt_cuspFunction_gaugeComponent hη j
  · rw [← gaugeCoeff_def, h0 j n hn]

/-- **Vanishing from nonpositive exponents.** Let `ρ` preserve a positive definite Hermitian form
and let `k ≤ 0`. A weak form of weight `k` for `ρ` whose coefficients at the exponents
`η_j + n ≤ 0` all vanish is zero. -/
theorem eq_zero_of_gaugeCoeff_eq_zero (hF : IsVectorWeakForm k ρ F) (hk : k ≤ 0)
    (hη : IsExponent ρ η) (hH : H.PosDef) (hρ : ∀ γ, (ρ γ : Matrix ι ι ℂ)ᴴ * H * ρ γ = H)
    (h0 : ∀ j (n : ℤ), n + (η j).re ≤ 0 → gaugeCoeff 1 η F j n = 0) : F = 0 := by
  -- The linear map `L` is an isometry from the norm of `H` to the Euclidean norm.
  let L : (ι → ℂ) →L[ℂ] EuclideanSpace ℂ ι := LinearMap.toContinuousLinearMap <|
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap ∘ₗ (CFC.sqrt H).mulVecLin
  have hL (v : ι → ℂ) : ‖L v‖ = energyNorm H v :=
    (hH.posSemidef.energyNorm_eq_norm_sqrt_mulVec v).symm
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, EuclideanSpace ℂ ι) (L ∘ F) :=
    L.mdifferentiable.comp (mdifferentiable_pi_space_iff.2 hF.mdifferentiable)
  have hlim : Tendsto (L ∘ F) atImInfty (𝓝 0) := by
    simpa using (L.continuous.tendsto 0).comp
      (hF.tendsto_zero_of_gaugeCoeff_eq_zero hη (hη.im_eq_zero hH (hρ _)) h0)
  have hzero := eq_zero_of_norm_smul_eq_of_tendsto_atImInfty hk hhol
    (fun γ τ ↦ by simp only [Function.comp_apply, hL, hF.energyNorm_apply_smul (hρ γ)]) hlim
  funext τ
  rw [Pi.zero_apply, ← hH.energyNorm_eq_zero_iff, ← hL]
  simpa using congrFun hzero τ

end IsVectorWeakForm

/-! ### Uniqueness from the coefficients at nonpositive exponents -/

/-- **Uniqueness from nonpositive exponents.** Let `ρ` preserve a positive definite Hermitian form
and let `k ≤ 0`. Two weak forms of weight `k` for `ρ` with the same coefficients at all exponents
`η_j + n ≤ 0`, exponent zero included, are equal. -/
theorem IsVectorWeakForm.eq_of_gaugeCoeff_eq (hF : IsVectorWeakForm k ρ F)
    (hG : IsVectorWeakForm k ρ G) (hk : k ≤ 0) (hη : IsExponent ρ η) (hH : H.PosDef)
    (hρ : ∀ γ, (ρ γ : Matrix ι ι ℂ)ᴴ * H * ρ γ = H)
    (h : ∀ j (n : ℤ), n + (η j).re ≤ 0 → gaugeCoeff 1 η F j n = gaugeCoeff 1 η G j n) : F = G := by
  rw [← mem_vectorWeakForms_iff] at hF hG
  refine sub_eq_zero.1 (IsVectorWeakForm.eq_zero_of_gaugeCoeff_eq_zero
    (mem_vectorWeakForms_iff.1 (sub_mem hF hG)) hk hη hH hρ fun j n hn ↦ ?_)
  simpa [h j n hn] using map_sub (gaugeCoeffLinearMap k ρ η hη j n) ⟨F, hF⟩ ⟨G, hG⟩

/-- **Injectivity of the inclusive principal part.** Let `ρ` preserve a positive definite Hermitian
form and let `k ≤ 0`. If every component of the exponent `η` is greater than `-1`, the map `P_η` is
injective on weak forms of weight `k`. -/
theorem gaugePrincipalMap_injective (hk : k ≤ 0) (hη : IsExponent ρ η) (hH : H.PosDef)
    (hρ : ∀ γ, (ρ γ : Matrix ι ι ℂ)ᴴ * H * ρ γ = H) (hη' : ∀ j, -1 < (η j).re) :
    Injective (gaugePrincipalMap k ρ η hη) := by
  refine fun F G h ↦ Subtype.ext <|
    IsVectorWeakForm.eq_of_gaugeCoeff_eq (mem_vectorWeakForms_iff.1 F.property)
      (mem_vectorWeakForms_iff.1 G.property) hk hη hH hρ fun j n hn ↦ ?_
  have hn' : n ≤ 0 := by
    have : (n : ℝ) < (1 : ℤ) := by push_cast; linarith [hη' j]
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn'
  simpa only [gaugePrincipalMap_apply] using DFunLike.congr_fun (congrFun h j) m

/-- Let `ρ` preserve a positive definite Hermitian form and let `k ≤ 0`. For every exponent `η`,
the inclusive principal part in the gauge `η + ⌊-η⌋` is injective on weak forms of weight `k`. By
`gaugePrincipalMap_add_intCast_apply` it consists of the coefficients in the gauge `η` at the
indices `⌊-η_j⌋ - n` for natural numbers `n`, that is, at all nonpositive exponents. -/
theorem gaugePrincipalMap_add_floor_neg_injective (hk : k ≤ 0) (hη : IsExponent ρ η) (hH : H.PosDef)
    (hρ : ∀ γ, (ρ γ : Matrix ι ι ℂ)ᴴ * H * ρ γ = H) :
    Injective (gaugePrincipalMap k ρ _ (hη.add_intCast fun i ↦ ⌊-(η i).re⌋)) :=
  gaugePrincipalMap_injective hk _ hH hρ fun j ↦ by
    simpa using by linarith [Int.lt_floor_add_one (-(η j).re)]

/-! ### The finite key -/

omit [DecidableEq ι] in
/-- The finitely many pairs `(j, n)` with `n₀ j ≤ n` whose exponent `η_j + n` has nonpositive real
part. -/
def nonposExponentIndices (η : ι → ℂ) (n₀ : ι → ℤ) : Finset (Σ _ : ι, ℤ) :=
  Finset.univ.sigma fun j ↦ Finset.Icc (n₀ j) ⌊-(η j).re⌋

omit [DecidableEq ι] in
@[simp]
theorem mem_nonposExponentIndices_iff {η : ι → ℂ} {n₀ : ι → ℤ} {x : Σ _ : ι, ℤ} :
    x ∈ nonposExponentIndices η n₀ ↔ n₀ x.1 ≤ x.2 ∧ x.2 + (η x.1).re ≤ 0 := by
  simp [nonposExponentIndices, Int.le_floor, le_neg_iff_add_nonpos_right]

omit [DecidableEq ι] in
/-- The number of pairs `(j, n)` with `n₀ j ≤ n` whose exponent `η_j + n` has nonpositive real
part. -/
theorem card_nonposExponentIndices (η : ι → ℂ) (n₀ : ι → ℤ) :
    (nonposExponentIndices η n₀).card = ∑ j, (⌊-(η j).re⌋ + 1 - n₀ j).toNat := by
  simp [nonposExponentIndices, Finset.card_sigma]

/-- The coefficients of a weak form at the finitely many exponents `η_j + n` with nonpositive real
part and `n₀ j ≤ n`, as a linear map. Exponent zero is included. -/
def nonposExponentKey (k : ℤ) (ρ : SL(2, ℤ) →* GL ι ℂ) (η : ι → ℂ) (hη : IsExponent ρ η)
    (n₀ : ι → ℤ) : vectorWeakForms k ρ →ₗ[ℂ] (nonposExponentIndices η n₀ → ℂ) :=
  LinearMap.pi fun x ↦ gaugeCoeffLinearMap k ρ η hη x.val.fst x.val.snd

@[simp]
theorem nonposExponentKey_apply (hη : IsExponent ρ η) (n₀ : ι → ℤ) (F : vectorWeakForms k ρ)
    (x : nonposExponentIndices η n₀) :
    nonposExponentKey k ρ η hη n₀ F x = gaugeCoeff 1 η F x.val.fst x.val.snd := by
  rw [nonposExponentKey, LinearMap.pi_apply, gaugeCoeffLinearMap_apply]

/-- **The key of nonpositive exponents is injective.** Let `ρ` preserve a positive definite
Hermitian form and let `k ≤ 0`. Among the weak forms of weight `k` for `ρ` whose coefficients in the
gauge `η` vanish below the indices `n₀ j`, a form is determined by its coefficients at the finitely
many exponents `η_j + n ≤ 0` with `n₀ j ≤ n`. -/
theorem injOn_nonposExponentKey (hk : k ≤ 0) (hη : IsExponent ρ η) (hH : H.PosDef)
    (hρ : ∀ γ, (ρ γ : Matrix ι ι ℂ)ᴴ * H * ρ γ = H) (n₀ : ι → ℤ) :
    Set.InjOn (nonposExponentKey k ρ η hη n₀) {F | ∀ j, ∀ n < n₀ j, gaugeCoeff 1 η F j n = 0} := by
  refine fun F hF G hG h ↦ Subtype.ext <|
    IsVectorWeakForm.eq_of_gaugeCoeff_eq (mem_vectorWeakForms_iff.1 F.property)
      (mem_vectorWeakForms_iff.1 G.property) hk hη hH hρ fun j n hn ↦ ?_
  rcases lt_or_ge n (n₀ j) with hlt | hle
  · rw [hF j n hlt, hG j n hlt]
  · simpa only [nonposExponentKey_apply] using
      congrFun h ⟨⟨j, n⟩, mem_nonposExponentIndices_iff.2 ⟨hle, hn⟩⟩

/-- The key of nonpositive exponents, restricted to the space `M^η_k(ρ)` of weak forms without
negative coefficients in the gauge `η`, is injective. -/
private theorem injective_nonposExponentKey_comp_inclusion (hk : k ≤ 0) (hη : IsExponent ρ η)
    (hH : H.PosDef) (hρ : ∀ γ, (ρ γ : Matrix ι ι ℂ)ᴴ * H * ρ γ = H) :
    Injective (nonposExponentKey k ρ η hη 0 ∘ₗ Submodule.inclusion
      (fun _ hF ↦ mem_vectorWeakForms_iff.2 ((mem_gaugeHolomorphicForms_iff hη).1 hF).1 :
        gaugeHolomorphicForms k ρ η hη ≤ vectorWeakForms k ρ)) :=
  fun F G h ↦ Submodule.inclusion_injective _ <|
    injOn_nonposExponentKey hk hη hH hρ 0
      ((mem_gaugeHolomorphicForms_iff hη).1 F.property).2
      ((mem_gaugeHolomorphicForms_iff hη).1 G.property).2 h

/-- Let `ρ` preserve a positive definite Hermitian form and let `k ≤ 0`. The space `M^η_k(ρ)` of
weak forms without negative coefficients in the gauge `η` is finite-dimensional. -/
theorem finiteDimensional_gaugeHolomorphicForms (hk : k ≤ 0) (hη : IsExponent ρ η) (hH : H.PosDef)
    (hρ : ∀ γ, (ρ γ : Matrix ι ι ℂ)ᴴ * H * ρ γ = H) :
    FiniteDimensional ℂ (gaugeHolomorphicForms k ρ η hη) :=
  .of_injective _ (injective_nonposExponentKey_comp_inclusion hk hη hH hρ)

/-- Let `ρ` preserve a positive definite Hermitian form and let `k ≤ 0`. The dimension of the space
`M^η_k(ρ)` of weak forms without negative coefficients in the gauge `η` is at most the number of
pairs `(j, n)` with `0 ≤ n` and `η_j + n ≤ 0`. -/
theorem finrank_gaugeHolomorphicForms_le (hk : k ≤ 0) (hη : IsExponent ρ η) (hH : H.PosDef)
    (hρ : ∀ γ, (ρ γ : Matrix ι ι ℂ)ᴴ * H * ρ γ = H) :
    finrank ℂ (gaugeHolomorphicForms k ρ η hη) ≤ ∑ j, (⌊-(η j).re⌋ + 1).toNat := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (injective_nonposExponentKey_comp_inclusion hk hη hH hρ)
  simpa [card_nonposExponentIndices] using h

end TauCeti.PrincipalPartsOfVectorValuedModularForms
