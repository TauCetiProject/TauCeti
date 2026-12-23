/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum

/-!
# Absolute sums of theta values of rational matrix slices

Let `D` split `V` over `V₀` along `p`, let `T` be a framed hermitian space, and write `ω` for
the pair Weil representation on the space of data of `Hom(V, T)`. Wiener's bound for the
induced splitting gives a uniform estimate for the sum of absolute values of the theta
terms of `ω(g, h) f` over any family of distinct rational matrices. The estimate uses only the
operator norm of the representation for the trivial characters. Its constant is independent
of both points and of the choice of characters and family.

The estimate in `TauCeti.IsotropicSplitting.exists_tsum_enorm_apply_homSlice_pairWeilRep_le`
allows the reindexing `x ↦ δ x` when moving the target point by a rational isometry `δ`.
`TauCeti.IsotropicSplitting.summable_norm_homSlice_inv_frame_mul_map` records the summability of
the norms of the slices themselves.

## Attribution

Adapted from the estimate for the moved datum in
`New.Space.Splitting.exists_tsum_thetaTerm_le` in `src/Lib/Weil/DualPair/ThetaIntegrals.lean`
(lines 142–162) of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The summability of the slices is the
domination step of `New.Exchange.hasSum_constTermAt` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean`
of the same repository and commit.
-/

public section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- If the slices of the induced splitting obey the mixed law, the sum of the absolute theta
values of the slices of `ω(g,h) f` at `x_T⁻¹ ξ`, over any family of distinct rational matrices
`ξ`, is at most `C ‖ω_{1,1}(g,h)‖ ‖f‖`. Here `ω_{1,1}` uses the trivial characters.
One may take the family to be all rational matrices.
The mixed law for theta functionals is supplied by
`TauCeti.IsotropicSplitting.isMixedLaw_slice`. -/
theorem exists_tsum_enorm_apply_homSlice_pairWeilRep_le
    (hD : (D.homSource T).IsMixedLaw W ((D.homSource T).slice W μ θ θ₀)) :
    ∃ C : NNReal, ∀ {ι : Type*} (X : ι ↪ Matrix n' p E)
      (a b : normOneAutomorphicCharacters E) (g : adelicUnitaryGroup E s)
      (h : adelicUnitaryGroup E s') (f : W.spaceOfData (pairSigns s' s)),
      ∑' i, ‖θ₀ (D.homSlice T W μ θ θ₀
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * (X i).map (algebraMap E _),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * (X i).map (algebraMap E _))
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f))‖ₑ ≤
        C * ‖(W.pairWeilRep s s' 1 1 h₄ h₇).toContRepresentation (g, h)‖ₑ * ‖f‖ₑ := by
  obtain ⟨M, hM⟩ := hD.exists_tsum_enorm_rationalVectors_le W h₄ h₇
  refine ⟨‖θ₀‖₊ * M, fun {ι} X a b g h f ↦ ?_⟩
  let ρ := (W.pairWeilRep s s' 1 1 h₄ h₇).toContRepresentation (g, h)
  have hρ : W.pairWeilRep s s' a b h₄ h₇ (g, h) f =
      (pairCharacter s s' a b (g, h) : ℂ) • ρ f := by
    simpa only [one_mul, ρ, ContinuousRep.toContRepresentation_apply] using
      W.pairWeilRep_twist 1 1 h₄ h₇ a b (g, h) f
  have hχ : ‖(pairCharacter s s' a b (g, h) : ℂ)‖ₑ = 1 := by
    rw [← ofReal_norm, norm_pairCharacter, ENNReal.ofReal_one]
  let F := fun y : n' × p → E ↦ ‖(D.homSource T).slice W μ θ θ₀
    ((FramedHermitianSpace.standard E (n' × p)).rationalVectors y) (ρ f)‖ₑ
  have hinj : Function.Injective fun i ↦ vec (X i)ᵀ :=
    vec_bijective.1.comp ((transposeAddEquiv n' p E).injective.comp X.injective)
  simp only [homSlice_inv_frame_mul_map, hρ, map_smul, eNorm_smul, hχ, one_mul]
  calc
    _ ≤ ∑' i, ‖θ₀‖ₑ * F (vec (X i)ᵀ) := tsum_le_tsum fun _ ↦ θ₀.le_opENorm _
    _ ≤ ‖θ₀‖ₑ * (M * ‖ρ f‖ₑ) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right ((tsum_comp_le_tsum_of_injective hinj F).trans (hM (ρ f))) _
    _ ≤ ‖θ₀‖ₑ * (M * (‖ρ‖ₑ * ‖f‖ₑ)) := by
      gcongr
      exact ρ.le_opENorm f
    _ = _ := by simp only [ρ, ENNReal.coe_mul, eNorm_eq_nnNorm, mul_assoc]

include h₄ h₇ in
/-- **Summability of the matrix slices.** If the slices of the induced splitting obey the mixed
law, the norms `‖f[x_T⁻¹ ξ]‖` of the matrix slices of `f` along the rational `n′ × p` matrices `ξ`
are summable. -/
theorem summable_norm_homSlice_inv_frame_mul_map
    (hD : (D.homSource T).IsMixedLaw W ((D.homSource T).slice W μ θ θ₀))
    (f : W.spaceOfData (pairSigns s' s)) :
    Summable fun ξ : Matrix n' p E ↦ ‖D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f‖ := by
  have hv : Function.Injective fun ξ : Matrix n' p E ↦ vec ξᵀ :=
    vec_bijective.injective.comp (transposeAddEquiv n' p E).injective
  refine (hD.summable_norm_rationalVectors W h₄ h₇ f).comp_injective hv |>.congr fun ξ ↦ ?_
  simp only [Function.comp_apply, homSlice_inv_frame_mul_map]

end TauCeti.IsotropicSplitting
