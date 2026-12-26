/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.SignedFrame
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.PosDef

/-!
# Rational matrices between polarized period maps

Let `Y` and `Y'` be polarized period maps for `(g, ℓ)` on `V` and `(g', ℓ')` on `V'`, with period
maps `Q` and `Q'`, and let `z ∈ GL_n(E)` with `φ₀(z) ℓ φ₀(z)⁻¹ = ℓ'`, so that `Q w ↦ Q' (z w)` is a
complex linear map `F : V → V'` (`TauCeti.CMType.IsPeriodMap.matrixMap`). If `g'⁻¹ z g` is
integral, `F` maps the period lattice of `Y` into that of `Y'`. If `(g'⁻¹ z g)⁻¹` is a frame for
the scalar `μ > 0`, then `zᴴ β_Y' z = μ β_Y`, and `F` pulls the Riemann form of `Y'` back to `μ`
times that of `Y`.

So `F` descends to a homomorphism of the complex tori `V / Λ_0 → V' / Λ'_0` that pulls the
polarization of the second back to `μ` times that of the first: the homomorphisms between the
abelian varieties uniformised by `Y` and `Y'` that are given by matrices over `E`.

## Main results

* `TauCeti.PolarizedPeriodMap.mapsTo_periodLattice`
* `TauCeti.PolarizedPeriodMap.conjTranspose_mul_formMatrix_mul_eq`
* `TauCeti.PolarizedPeriodMap.riemannForm_map_eq_mul`

## References

The proofs of `New.ThetaObject.TorusModel.exists_isIsogenyOfMatrix` and of the private
`New.ThetaObject.TorusModel.exists_hasThetaCoords_of_isScalarFrame` in
`src/Lib/Shimura/Uniformisation/TorusModel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix

open scoped NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g g' : GL n 𝔸ᶠ[E]}
  {ℓ ℓ' : Matrix n n ℂ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V']

/-- **Integral matrices map period lattices.** If `g'⁻¹ z g` is integral, a map with
`F (Q w) = Q' (z w)` maps the period lattice `Λ_0` of `Y` into that of `Y'`, since `z` maps
`Eⁿ ∩ g Ôⁿ` into `Eⁿ ∩ g' Ôⁿ` (`Matrix.GeneralLinearGroup.mulVec_mem_frameLattice`). -/
theorem mapsTo_periodLattice (Y : PolarizedPeriodMap D g ℓ V)
    (Y' : PolarizedPeriodMap D g' ℓ' V') {z : GL n E}
    (hk : ∀ i j, ((g'⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * g :
      GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E)
    {F : V → V'} (hF : ∀ w, F (Y.periodMap w) = Y'.periodMap (Φ.matrixAction z w)) :
    Set.MapsTo F Y.periodLattice Y'.periodLattice := by
  intro l hl
  obtain ⟨y, hy, rfl⟩ := mem_latticeOver.1 hl
  rw [AddSubgroup.mem_bot, GeneralLinearGroup.torsionClass_eq_zero_iff] at hy
  rw [SetLike.mem_coe, periodPoint_apply, hF, CMType.matrixAction_vecEmbedding,
    ← periodPoint_apply, periodPoint_mem_latticeOver, AddSubgroup.mem_bot,
    GeneralLinearGroup.torsionClass_eq_zero_iff]
  exact GeneralLinearGroup.mulVec_mem_frameLattice (fun i j ↦ by simpa using hk i j) hy

/-- **Rational matrices with a similitude pull back the Riemann form.** If `zᴴ β_Y' z = μ β_Y` for
`μ ∈ ℚ`, a real linear map `F` with `F (Q w) = Q' (z w)` pulls the Riemann form of `Y'` back to `μ`
times that of `Y`. -/
theorem riemannForm_map_eq_mul (Y : PolarizedPeriodMap D g ℓ V)
    (Y' : PolarizedPeriodMap D g' ℓ' V') {z : Matrix n n E} {μ : ℚ}
    (hz : zᴴ * Y'.formMatrix * z = (μ : E) • Y.formMatrix) (F : V →ₗ[ℝ] V')
    (hF : ∀ w, F (Y.periodMap w) = Y'.periodMap (Φ.matrixAction z w)) (u v : V) :
    Y'.form.riemannForm (F u) (F v) = μ * Y.form.riemannForm u v := by
  -- on `Eⁿ`, the form `β_Y'` at `z y`, `z y'` is the form `zᴴ β_Y' z` at `y`, `y'`
  have hdot (y y' : n → E) : star (z *ᵥ y') ⬝ᵥ Y'.formMatrix *ᵥ (z *ᵥ y) =
      star y' ⬝ᵥ (zᴴ * Y'.formMatrix * z) *ᵥ y := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  -- both sides are real bilinear in `(u, v)`, so it suffices to compare them on period points
  have h : (Y'.form.riemannForm.compl₁₂ F F : LinearMap.BilinForm ℝ V) =
      (μ : ℝ) • Y.form.riemannForm :=
    LinearMap.ext_on_range Y.span_range_periodPoint fun y ↦
      LinearMap.ext_on_range Y.span_range_periodPoint fun y' ↦ by
        simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, periodPoint_apply, hF,
          CMType.matrixAction_vecEmbedding, riemannForm_periodMap_vecEmbedding, hdot, hz,
          smul_mulVec, dotProduct_smul, smul_eq_mul]
        -- the trace is `ℚ`-linear
        rw [mul_left_comm, ← Rat.smul_def, map_smul, smul_eq_mul, Rat.cast_mul]
  simpa using LinearMap.congr_fun₂ h u v

/-- **The frame condition gives a similitude.** Let `z ∈ GL_n(E)` carry `ℓ` to `ℓ'` at `φ₀`, and
let `(g'⁻¹ z g)⁻¹` be a frame for `μ·1` with `μ > 0` rational. Then `zᴴ β_Y' z = μ β_Y`. -/
theorem conjTranspose_mul_formMatrix_mul_eq (Y : PolarizedPeriodMap D g ℓ V)
    (Y' : PolarizedPeriodMap D g' ℓ' V') {z : GL n E}
    (hz : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • ℓ = ℓ') {μ : ℚ}
    (hμ : 0 < μ)
    (hk : IsFrameFor E ((μ : E) • 1) (g'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * g)⁻¹) :
    (z : Matrix n n E)ᴴ * Y'.formMatrix * z = (μ : E) • Y.formMatrix := by
  have h := Y.isFrameFor.neg.conjTranspose_mul_mul_eq_smul Y.posDef_map_neg_formMatrix_mul
    Y'.isFrameFor.neg Y'.posDef_map_neg_formMatrix_mul hμ hk hz
  rwa [Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_inj] at h

end TauCeti.PolarizedPeriodMap
