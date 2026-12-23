/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ConstantTerm
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RankOneMap
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.FullRank

/-!
# Terms of the constant term on local data of full rank

Let `E` be a CM field with Weil data `W`. A linear map on the space of data invariant under the
Heisenberg translations by the adelic matrices `X ξ Z`, for `X ∈ GL_b(𝔸)` and a nonzero rational
matrix `ξ`, kills the Weil translates of the local data `v ⊗ (Ψ ∘ π)·vac` whose function `Ψ` lives
on matrices of full rank
(`TauCeti.WeilData.apply_pairWeilRep_localDatum_eq_zero_of_mul_map_mul_invariant`).

The terms `CT_ξ(f)` of the constant term of the theta kernel along an isotropic splitting
(`TauCeti.IsotropicSplitting.radicalThetaTerm`) have this form. For each rational `ξ`, `CT_ξ(f)` is
the value at the matrix slice `f[x_T⁻¹ ξ]` of a bounded form `ℓ` invariant under the translations
by `x_T⁻¹ ξ Z`: for isotropic `ξ`, `ξ* J_T ξ = 0`, the mean of the Heisenberg translates of `θ₀`
along the radical, and `ℓ = 0` otherwise. So `CT_ξ(f) = 0` for `ξ ≠ 0` whenever that slice is, up
to a scalar and a Weil translate, a local datum of full rank. This applies to the constant term of
the theta integral of the standard column data of a split tame character once their slices are
shown to be of this form.

## Main results

* `TauCeti.IsotropicSplitting.exists_radicalThetaTerm_eq_apply_homSlice`: `CT_ξ(f) = ℓ(f[x_T⁻¹ ξ])`
  for a bounded form `ℓ` invariant under the translations by `x_T⁻¹ ξ Z`.
* `TauCeti.IsotropicSplitting.radicalThetaTerm_eq_zero_of_homSlice_eq_smul`: `CT_ξ(f) = 0` for
  `ξ ≠ 0` when the slice `f[x_T⁻¹ ξ]` is a multiple of a Weil translate of a local datum of full
  rank.

## Attribution

Adapted from `New.Exchange.theta_zeroTerm_stdColDatum_eq_zero` and
`New.Exchange.constTermAt_replicateCol_eq_zero_of_ne_zero` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the splitting is along one line and the
function is the standard column datum of a split tame character; the vanishing is shown for the
zero term along a splitting of the target space through each nonzero isotropic vector, which needs
the existence of such splittings. Here `Ψ` is any function of full rank, the splitting is along any
number of lines, and the term of `ξ` is written directly as a form on the slice at `ξ`, so no
splitting of the target space is used.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n₀ n' p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) (T : FramedHermitianSpace E s')
  (μ : MeasureTheory.Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (a c : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : MeasureTheory.Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [MeasureTheory.IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **The term of `ξ` is a form on the slice at `ξ`.** For every rational `n′ × p` matrix `ξ` there
is a bounded form `ℓ` on the space of data of `Hom(V₀, T)` with `CT_ξ(f) = ℓ(f[X])` for every `f`,
where `X = x_T⁻¹ ξ`, and `ℓ` is invariant under the Heisenberg translations by the adelic
`n′ × n₀` matrices `X Z`. The hypotheses on `θ`, `θ₀` and `μ` are those of
`TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_zero`. -/
theorem exists_radicalThetaTerm_eq_apply_homSlice (ξ : Matrix n' p E) :
    ∃ ℓ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ,
      (∀ f, D.radicalThetaTerm T W μ θ θ₀ a c h₄ h₇ ξ f = ℓ (D.homSlice T W μ θ θ₀
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f)) ∧
      ∀ (Z : Matrix p n₀ (InfiniteAdeleRing E) × Matrix p n₀ 𝔸ᶠ[E]) f,
        ℓ (W.dataHeisenbergRep (pairSigns s' s₀) (adelicUncurry E n' n₀
          (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _) * Z.1,
            ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _) * Z.2)) f) =
          ℓ f := by
  by_cases hξ : ξᴴ * T.gram * ξ = 0
  swap
  · exact ⟨0, fun f ↦ by simp [hξ], fun _ _ ↦ by simp⟩
  -- The translations by the adelic vectors `ξ c* J₀` of `Hom(V₀, T)` form an isotropic image,
  -- under whose rational points `θ₀` is invariant.
  have hφ := V₀.adelicHeisenbergDatum_adelicMulConjTransposeGram_eq_one T (W.j / 2)
    W.half_j_mem_skewAdjoint hξ
  have hinv : ∀ γ ∈ principalMatrixProdSubgroup E n₀ p, ∀ f,
      θ₀ (W.dataHeisenbergRep (pairSigns s' s₀) (V₀.adelicMulConjTransposeGram T ξ γ) f) =
        θ₀ f := by
    intro γ hγ f
    obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup E).1 hγ
    rw [adelicMulConjTransposeGram_map_algebraMap, dataHeisenbergRep_eq]
    exact hθ₀.isLatticeInvariant.apply_heisenbergRep _ _
  let _ : MeasurableSpace ((Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) ⧸
    principalMatrixProdSubgroup E n₀ p) := borel _
  have : BorelSpace ((Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) ⧸
    principalMatrixProdSubgroup E n₀ p) := ⟨rfl⟩
  let ν := MeasureTheory.Measure.addHaarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts ((Matrix n₀ p (InfiniteAdeleRing E) ×
      Matrix n₀ p 𝔸ᶠ[E]) ⧸ principalMatrixProdSubgroup E n₀ p))
  refine ⟨(W.dataHeisenbergRep (pairSigns s' s₀)).isotropicMean ν hφ hinv, fun f ↦ ?_,
    fun Z f ↦ ?_⟩
  · rw [D.radicalThetaTerm_of_isotropic T W μ θ θ₀ a c h₄ h₇ hξ,
      AddSubgroup.quotientMean_eq_integral_out _ ν,
      HeisenbergDatum.Representation.isotropicMean_apply]
    simp only [D.thetaTerm_adelicUnipotent_zero T W μ a c h₄ h₇ hθ hθ₀,
      adelicMulConjTransposeGram_apply]
  · -- Every adelic `Z` is `(x₀⁻¹ c)* ε₀` for `c = (x₀ (Z ε₀)*, x₀ Z*)`, as `ε₀² = 1`.
    have hZ : V₀.adelicMulConjTransposeGram T ξ ((V₀.frame.1 : Matrix n₀ n₀ _) *
          (Z.1 * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)))ᴴ,
        (V₀.frame.2 : Matrix n₀ n₀ _) * Z.2ᴴ) = adelicUncurry E n' n₀
          (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _) * Z.1,
            ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _) * Z.2) := by
      rw [adelicMulConjTransposeGram_apply]
      congr 2
      · simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, conjTranspose_conjTranspose]
        rw [Matrix.mul_assoc _ (diagonal _), diagonal_intCast_units_mul_self, Matrix.mul_one]
      · simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, conjTranspose_conjTranspose]
    rw [← hZ]
    exact (W.dataHeisenbergRep (pairSigns s' s₀)).isotropicMean_apply_map ν hφ hinv _ f

variable {F : Type*} [Ring F] [Nontrivial F] [TopologicalSpace F] {O : Subring F}
  {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F} [DecidableEq (InfinitePlace E)]
  (a' c' : normOneAutomorphicCharacters E)

include hθ hθ₀ in
/-- **Terms of local data of full rank.** Let `ξ ≠ 0` be a rational `n′ × p` matrix, and suppose
that the slice `f[x_T⁻¹ ξ]` is `r • ω_{a′,c′}(q)(v ⊗ (Ψ ∘ π)·vac)` for a function `Ψ` that
vanishes off the matrices `w` over `F` with `L wᵀ = 1` for some `L`. Then the term `CT_ξ(f)` of the
constant term along `D` is `0`. The hypotheses on `θ`, `θ₀` and `μ` are those of
`TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_zero`. -/
theorem radicalThetaTerm_eq_zero_of_homSlice_eq_smul
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    {ξ : Matrix n' p E} (hξ : ξ ≠ 0) {f : W.spaceOfData (pairSigns s' s)} {r : ℂ}
    {q : adelicUnitaryGroup E s₀ × adelicUnitaryGroup E s'}
    {Ψ : LocallyConstant.compactlySupported ℂ (n' × n₀ → F) ℂ}
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s₀))}
    (hf : D.homSlice T W μ θ θ₀
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f =
      r • W.pairWeilRep s₀ s' a' c' h₄ h₇ q (W.localDatum (pairSigns s' s₀) hc h Ψ v))
    (hΨ : ∀ w, Ψ.val w ≠ 0 → ∃ L : Matrix n' n₀ F, L * (of (Function.curry w))ᵀ = 1) :
    D.radicalThetaTerm T W μ θ θ₀ a c h₄ h₇ ξ f = 0 := by
  obtain ⟨ℓ, hℓ, h_inv⟩ := D.exists_radicalThetaTerm_eq_apply_homSlice W T μ a c h₄ h₇ hθ hθ₀ ξ
  have h0 := W.apply_pairWeilRep_localDatum_eq_zero_of_mul_map_mul_invariant a' c' h₄ h₇ hc h
    T.frame⁻¹ hξ (ℓ := (ℓ : W.spaceOfData (pairSigns s' s₀) →ₗ[ℂ] ℂ)) h_inv hΨ q v
  rw [ContinuousLinearMap.coe_coe] at h0
  rw [hℓ, hf, map_smul, h0, smul_zero]

end IsotropicSplitting

end TauCeti

