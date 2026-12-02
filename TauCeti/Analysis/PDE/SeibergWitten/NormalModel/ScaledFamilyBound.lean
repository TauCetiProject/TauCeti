/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.LinearEstimate
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.PhysicalScale
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.PDE.Vortex.FramedGauge.WindowBound

/-!
# Moving vortex families vary on the scale `h`

Near a pseudoholomorphic curve, Taubes's approximate Seiberg–Witten solutions in a flat chart
`V = ℂ_base × ℂ_normal` are moving families of plane vortices: for a family `Φ : ℂ × ℂ → ℝ⁴` of
plane fields over the base, the pair at scale `h = (2r)^(-1/2)`
(`TauCeti.SeibergWitten.scaledFamilyConnection`, `TauCeti.SeibergWitten.scaledFamilySpinor`) has
at `y` the connection `h⁻¹ (Φ₀ e² + Φ₁ e³)` and the spinor `α_Φ u₀`, read at the vortex coordinates
`(w(y), z(y) / h)`. The linear estimate and the mapping property of Taubes's physical section in
the rescaled norms (`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatDeformation_le`,
`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_le`) hold at every
pair `(b, χ)` that varies on the scale `h`:

`h^(i+1) ‖Dⁱ b‖ ≤ M`, `hⁱ ‖Dⁱ χ‖ ≤ M` for `i ≤ k`.

This file shows that the pair at scale `h ∈ (0, 1]` of a family with bounded derivatives varies
on the scale `h`, with `M` independent of `h`, and so supplies these estimates at moving vortex
families.

**The bounds.** The vortex coordinates `y ↦ (w(y), z(y) / h)` are linear of norm at most `h⁻¹`
when `h ≤ 1`: they dilate only the normal plane. The pair at scale `h` is a fixed linear map of
`Φ` read through them, times `h⁻¹` for the connection, the factor of a one-form under the
dilation. So a derivative of order `i` costs at most `h⁻ⁱ`, and if `Φ` has derivatives bounded by
`B` through order `k`, then `h^(i+1) ‖Dⁱ b‖` and `hⁱ ‖Dⁱ χ‖` are bounded by a constant times `B`
(`TauCeti.SeibergWitten.exists_pow_succ_mul_norm_iteratedFDeriv_scaledFamilyConnection_le`,
`TauCeti.SeibergWitten.exists_pow_mul_norm_iteratedFDeriv_scaledFamilySpinor_le`). The bound
fails for `h > 1`, where the base derivatives are not absorbed by the weights `hⁱ`.

**The physical section at a moving family.** Consequently the linear part of the physical section
at the pair of `Φ` is bounded from `E_(r,k+1)` to `F_(r,k)`, and the section maps `E_(r,k+1)` into
`F_(r,k)` with linear and quadratic bounds, with constants depending only on `k`, `B`, `u₀` and
the frame
(`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatDeformation_scaledFamily_le`,
`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_sub_le`).
For the moving normalized vortices `(w, z) ↦ y_{σ w}(z)`, whose divisor coefficients `σ` stay in a
bounded set and have bounded derivatives, the family has bounded derivatives
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_normalizedVortex_comp_le`), so the mapping property
holds there uniformly in `h`
(`TauCeti.SeibergWitten.`
`exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_normalizedVortex_sub_le`).

The statements are in a flat chart; the curvature of the normal tube, the background connection
and the cutoffs, which enter the section on a four-manifold, are not treated here.

## Main results

* `TauCeti.SeibergWitten.exists_pow_succ_mul_norm_iteratedFDeriv_scaledFamilyConnection_le`,
  `TauCeti.SeibergWitten.exists_pow_mul_norm_iteratedFDeriv_scaledFamilySpinor_le`: the pair of a
  family with bounded derivatives varies on the scale `h`.
* `TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatDeformation_scaledFamily_le`: the
  linear estimate of the physical section at a moving family.
* `TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_sub_le`,
  `TauCeti.SeibergWitten.`
  `exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_normalizedVortex_sub_le`: the
  mapping property of the physical section at a moving family and at moving normalized vortices.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower MeasureTheory CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} (e : OrthonormalBasis (Fin 4) ℝ V)

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### The pair at scale `h` through the vortex coordinates -/

section Coordinates

/-- The vortex coordinates `y ↦ (w(y), z(y) / h)` of the pair at scale `h`. -/
private def scaledCoord (h : ℝ) : V →L[ℝ] ℂ × ℂ :=
  (baseCoord e).prod (h⁻¹ • normalCoord e)

private theorem scaledCoord_apply (h : ℝ) (y : V) :
    scaledCoord e h y = (baseCoord e y, h⁻¹ • normalCoord e y) :=
  (rfl)

/-- For `0 < h ≤ 1` the vortex coordinates at scale `h` have norm at most `h⁻¹`: the normal
coordinate is dilated by `h⁻¹` and the base coordinate is not. -/
private theorem norm_scaledCoord_le {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) :
    ‖scaledCoord e h‖ ≤ h⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hh.le) fun y ↦ ?_
  have hy := norm_baseCoord_sq_add_norm_normalCoord_sq (e := e) y
  have hb : ‖baseCoord e y‖ ≤ ‖y‖ := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
    two_ne_zero).1 (by nlinarith [sq_nonneg ‖normalCoord e y‖])
  have hz : ‖normalCoord e y‖ ≤ ‖y‖ := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
    two_ne_zero).1 (by nlinarith [sq_nonneg ‖baseCoord e y‖])
  rw [scaledCoord_apply, Prod.norm_def, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
  exact max_le (hb.trans (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hh).2 hh₁)))
    (mul_le_mul_of_nonneg_left hz (inv_nonneg.2 hh.le))

/-- The covector `x₀ ⟪e₂, ·⟫ + x₁ ⟪e₃, ·⟫` of the connection coefficients of a plane field value
`x`, as a one-form. -/
private def connectionL : EuclideanSpace ℝ (Fin 4) →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1) :
      (V →L[ℝ] ℝ) ≃L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ) : (V →L[ℝ] ℝ) →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ).comp
    ((EuclideanSpace.proj (0 : Fin 4)).smulRight (innerSL ℝ (e 2)) +
      (EuclideanSpace.proj (1 : Fin 4)).smulRight (innerSL ℝ (e 3)))

/-- The connection of the pair at scale `h` is `h⁻¹` times the covector of the connection
coefficients of `Φ`, read in the vortex coordinates. -/
private theorem scaledFamilyConnection_eq_comp (h : ℝ) (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    scaledFamilyConnection e h Φ = (h⁻¹ • connectionL e) ∘ Φ ∘ scaledCoord e h := by
  funext y
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [show v = fun _ ↦ v 0 from funext fun i ↦ by rw [Subsingleton.elim i 0]]
  simp [connectionL, scaledCoord_apply, mul_add]

variable [Fact (finrank ℝ V = 4)]

/-- The spinor `α u₀ = 2 (x₂ + i x₃) u₀` of the section of a plane field value `x`. -/
private def spinorL (u₀ : positiveHalfSpinors o ρ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] positiveHalfSpinors o ρ :=
  ContinuousLinearMap.smulRight ((2 : ℝ) • ((EuclideanSpace.proj (2 : Fin 4)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (3 : Fin 4)).smulRight I) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) u₀

/-- The spinor of the pair at scale `h ≠ 0` is the spinor of the section of `Φ`, read in the
vortex coordinates. -/
private theorem scaledFamilySpinor_eq_comp {h : ℝ} (hh : h ≠ 0) (u₀ : positiveHalfSpinors o ρ)
    (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    scaledFamilySpinor e u₀ h Φ = spinorL u₀ ∘ Φ ∘ scaledCoord e h := by
  funext y
  rw [scaledFamilySpinor_apply hh]
  simp [spinorL, scaledCoord_apply, Vortex.sectionValue_apply, mul_add]

end Coordinates

/-! ### Derivative bounds at scale `h` -/

section Bounds

/-- A family with bounded derivatives, read through a linear map `L` in the vortex coordinates
at scale `h ∈ (0, 1]`, has its `i`-th derivative bounded by `‖L‖ B h⁻ⁱ`. -/
private theorem norm_iteratedFDeriv_comp_scaledCoord_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] G) {k : ℕ} {B h : ℝ} (hh : 0 < h)
    (hh₁ : h ≤ 1) {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hΦ : ContDiff ℝ k Φ)
    (hB : ∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i Φ p‖ ≤ B) {i : ℕ} (hi : i ≤ k) (y : V) :
    h ^ i * ‖iteratedFDeriv ℝ i (L ∘ Φ ∘ scaledCoord e h) y‖ ≤ ‖L‖ * B := by
  have hik : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast hi
  have hLΦ : ContDiff ℝ k (L ∘ Φ) := L.contDiff.comp hΦ
  have h₁ := (scaledCoord e h).norm_iteratedFDeriv_comp_right_le hLΦ y hik
  have h₂ := L.norm_iteratedFDeriv_comp_left (hΦ.contDiffAt (x := scaledCoord e h y)) hik
  have hA : h * ‖scaledCoord e h‖ ≤ 1 := by
    calc h * ‖scaledCoord e h‖ ≤ h * h⁻¹ := by gcongr; exact norm_scaledCoord_le e hh hh₁
      _ = 1 := mul_inv_cancel₀ hh.ne'
  have hAi : h ^ i * ‖scaledCoord e h‖ ^ i ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hA
  have hLB : ‖L‖ * ‖iteratedFDeriv ℝ i Φ (scaledCoord e h y)‖ ≤ ‖L‖ * B :=
    mul_le_mul_of_nonneg_left (hB i hi _) (norm_nonneg _)
  calc h ^ i * ‖iteratedFDeriv ℝ i (L ∘ Φ ∘ scaledCoord e h) y‖
      ≤ h ^ i * (‖L‖ * ‖iteratedFDeriv ℝ i Φ (scaledCoord e h y)‖ * ‖scaledCoord e h‖ ^ i) := by
        gcongr
        exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = (h ^ i * ‖scaledCoord e h‖ ^ i) *
          (‖L‖ * ‖iteratedFDeriv ℝ i Φ (scaledCoord e h y)‖) := by ring
    _ ≤ 1 * (‖L‖ * B) := mul_le_mul hAi hLB (by positivity) zero_le_one
    _ = ‖L‖ * B := one_mul _

/-- The connection of the pair at scale `h` of a `Cⁿ` family is `Cⁿ`. -/
theorem contDiff_scaledFamilyConnection {n : WithTop ℕ∞} {h : ℝ}
    {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hΦ : ContDiff ℝ n Φ) :
    ContDiff ℝ n (scaledFamilyConnection e h Φ) := by
  rw [scaledFamilyConnection_eq_comp]
  exact (h⁻¹ • connectionL e).contDiff.comp (hΦ.comp (scaledCoord e h).contDiff)

/-- **The connection of a moving family varies on the scale `h`.** If a family `Φ` of plane fields
over the base has derivatives bounded by `B` through order `k`, then for `0 < h ≤ 1` the
connection `b` of the pair at scale `h` satisfies `h^(i+1) ‖Dⁱ b‖ ≤ M` for `i ≤ k`, with `M`
depending only on `B` (and the frame), not on `h` or `Φ`. The normal derivatives cost `h⁻¹` each,
the base derivatives nothing, and the connection carries the factor `h⁻¹` of a one-form. -/
theorem exists_pow_succ_mul_norm_iteratedFDeriv_scaledFamilyConnection_le (k : ℕ) (B : ℝ) :
    ∃ M, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ k Φ →
      (∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i Φ p‖ ≤ B) →
      ∀ i ≤ k, ∀ y, h ^ (i + 1) * ‖iteratedFDeriv ℝ i (scaledFamilyConnection e h Φ) y‖ ≤ M := by
  refine ⟨‖connectionL e‖ * B, fun h hh hh₁ Φ hΦ hB i hi y ↦ ?_⟩
  have := norm_iteratedFDeriv_comp_scaledCoord_le e (h⁻¹ • connectionL e) hh hh₁ hΦ hB hi y
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le] at this
  rw [scaledFamilyConnection_eq_comp, pow_succ, mul_comm (h ^ i) h, mul_assoc]
  calc _ ≤ h * (h⁻¹ * ‖connectionL e‖ * B) := mul_le_mul_of_nonneg_left this hh.le
    _ = ‖connectionL e‖ * B := by field_simp

variable [Fact (finrank ℝ V = 4)]

/-- The spinor of the pair at scale `h ≠ 0` of a `Cⁿ` family is `Cⁿ`. -/
theorem contDiff_scaledFamilySpinor {n : WithTop ℕ∞} {h : ℝ} (hh : h ≠ 0)
    (u₀ : positiveHalfSpinors o ρ) {Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hΦ : ContDiff ℝ n Φ) : ContDiff ℝ n (scaledFamilySpinor e u₀ h Φ) := by
  rw [scaledFamilySpinor_eq_comp e hh]
  exact (spinorL u₀).contDiff.comp (hΦ.comp (scaledCoord e h).contDiff)

/-- **The spinor of a moving family varies on the scale `h`.** If a family `Φ` of plane fields over
the base has derivatives bounded by `B` through order `k`, then for `0 < h ≤ 1` the spinor `χ` of
the pair at scale `h` satisfies `hⁱ ‖Dⁱ χ‖ ≤ M` for `i ≤ k`, with `M` depending only on `B` and
`u₀`, not on `h` or `Φ`. -/
theorem exists_pow_mul_norm_iteratedFDeriv_scaledFamilySpinor_le (u₀ : positiveHalfSpinors o ρ)
    (k : ℕ) (B : ℝ) :
    ∃ M, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ k Φ →
      (∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i Φ p‖ ≤ B) →
      ∀ i ≤ k, ∀ y, h ^ i * ‖iteratedFDeriv ℝ i (scaledFamilySpinor e u₀ h Φ) y‖ ≤ M := by
  refine ⟨‖spinorL u₀‖ * B, fun h hh hh₁ Φ hΦ hB i hi y ↦ ?_⟩
  rw [scaledFamilySpinor_eq_comp e hh.ne']
  exact norm_iteratedFDeriv_comp_scaledCoord_le e (spinorL u₀) hh hh₁ hΦ hB hi y

end Bounds

/-! ### The physical section at a moving family -/

section PhysicalSection

variable [FiniteDimensional ℂ W] [Fact (finrank ℝ V = 4)] [MeasurableSpace V] [BorelSpace V]
  (hkl : 2 + 2 = finrank ℝ V)

variable (o ρ) in
/-- **The linear estimate at a moving family.** Let `Φ` be a family of plane fields over the base
with derivatives bounded by `B` through order `k`, and `(b, χ)` its pair at scale `h ∈ (0, 1]`.
For increments `(b', ζ)` of class `Cᵏ⁺¹` with square-integrable derivatives through order `k + 1`,
the linear part of Taubes's physical section at `(b, χ)` satisfies

`‖(d₀*(h² b', ζ), F'_χ(h² b', ζ), h D'_{(b, χ)}(b', ζ))‖_(F_(r,k)) ≤ C ‖(b', ζ)‖_(E_(r,k+1))`,

with `C` depending on `k`, `B`, `u₀` and the frame, but not on `h`, `Φ` or the increments. -/
theorem exists_sqrt_rescaledTargetNormSq_flatDeformation_scaledFamily_le
    (u₀ : positiveHalfSpinors o ρ) (k : ℕ) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ k Φ → (∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i Φ p‖ ≤ B) →
      ∀ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ),
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦
        (flatDeformationGauge e (h ^ 2 • b') (scaledFamilySpinor e u₀ h Φ) ζ y,
          flatDeformationCurvature o ρ hkl (h ^ 2 • b') (scaledFamilySpinor e u₀ h Φ) ζ y,
          (h : ℂ) • flatDeformationDirac e (scaledFamilyConnection e h Φ) b'
            (scaledFamilySpinor e u₀ h Φ) ζ y)) 2) ∧
        √(rescaledTargetNormSq (k + 1) h fun y ↦
            (flatDeformationGauge e (h ^ 2 • b') (scaledFamilySpinor e u₀ h Φ) ζ y,
              flatDeformationCurvature o ρ hkl (h ^ 2 • b') (scaledFamilySpinor e u₀ h Φ) ζ y,
              (h : ℂ) • flatDeformationDirac e (scaledFamilyConnection e h Φ) b'
                (scaledFamilySpinor e u₀ h Φ) ζ y)) ≤
          C * √(rescaledFieldNormSq (k + 1) h b' ζ) := by
  obtain ⟨M₁, hM₁⟩ := exists_pow_succ_mul_norm_iteratedFDeriv_scaledFamilyConnection_le e k B
  obtain ⟨M₂, hM₂⟩ := exists_pow_mul_norm_iteratedFDeriv_scaledFamilySpinor_le e u₀ k B
  obtain ⟨C, hC, hL⟩ := exists_sqrt_rescaledTargetNormSq_flatDeformation_le o ρ e hkl k (max M₁ M₂)
  exact ⟨C, hC, fun h hh hh₁ Φ hΦ hB b' ζ ↦ hL h hh _ b' _ ζ (contDiff_scaledFamilyConnection e hΦ)
    (contDiff_scaledFamilySpinor e hh.ne' u₀ hΦ)
    (fun i hi y ↦ (hM₁ h hh hh₁ Φ hΦ hB i hi y).trans (le_max_left _ _))
    (fun i hi y ↦ (hM₂ h hh hh₁ Φ hΦ hB i hi y).trans (le_max_right _ _))⟩

variable (o ρ) in
/-- **The physical section at a moving family maps `E_(r,k+1)` into `F_(r,k)`.** Let `k ≥ 3`, let
`Φ` be a family of plane fields over the base with derivatives bounded by `B` through order `k`,
and `(b, χ)` its pair at scale `h ∈ (0, 1]`. For increments `(b', ζ)` of class `Cᵏ⁺¹` with
square-integrable derivatives through order `k + 1`, Taubes's physical section `S` at `(b, χ)`
satisfies

`‖S(b', ζ) - S(0, 0)‖_(F_(r,k)) ≤ C ‖(b', ζ)‖_(E_(r,k+1)) + (C / h²) ‖(b', ζ)‖²_(E_(r,k+1))`,

with `C` depending on `k`, `B`, `u₀` and the frame, but not on `h`, `Φ`, the forms `ω`, `η` or the
increments, and the derivatives of `S(b', ζ) - S(0, 0)` through order `k` are square integrable. -/
theorem exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_sub_le
    (u₀ : positiveHalfSpinors o ρ) {k : ℕ} (hk : 2 < k) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (ω η : ⋀[ℝ]^2 V)
      (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)), ContDiff ℝ k Φ →
      (∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i Φ p‖ ≤ B) →
      ∀ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ),
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦
        flatPhysicalSection o ρ e hkl h ω η (scaledFamilyConnection e h Φ)
            (scaledFamilySpinor e u₀ h Φ) b' ζ y -
          flatPhysicalSection o ρ e hkl h ω η (scaledFamilyConnection e h Φ)
            (scaledFamilySpinor e u₀ h Φ) 0 0 y) 2) ∧
        √(rescaledTargetNormSq (k + 1) h fun y ↦
            flatPhysicalSection o ρ e hkl h ω η (scaledFamilyConnection e h Φ)
                (scaledFamilySpinor e u₀ h Φ) b' ζ y -
              flatPhysicalSection o ρ e hkl h ω η (scaledFamilyConnection e h Φ)
                (scaledFamilySpinor e u₀ h Φ) 0 0 y) ≤
          C * √(rescaledFieldNormSq (k + 1) h b' ζ) +
            C / h ^ 2 * rescaledFieldNormSq (k + 1) h b' ζ := by
  obtain ⟨M₁, hM₁⟩ := exists_pow_succ_mul_norm_iteratedFDeriv_scaledFamilyConnection_le e k B
  obtain ⟨M₂, hM₂⟩ := exists_pow_mul_norm_iteratedFDeriv_scaledFamilySpinor_le e u₀ k B
  obtain ⟨C, hC, hS⟩ :=
    exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_le o ρ e hkl hk (max M₁ M₂)
  exact ⟨C, hC, fun h hh hh₁ ω η Φ hΦ hB b' ζ ↦ hS h hh ω η _ b' _ ζ
    (contDiff_scaledFamilyConnection e hΦ) (contDiff_scaledFamilySpinor e hh.ne' u₀ hΦ)
    (fun i hi y ↦ (hM₁ h hh hh₁ Φ hΦ hB i hi y).trans (le_max_left _ _))
    (fun i hi y ↦ (hM₂ h hh hh₁ Φ hΦ hB i hi y).trans (le_max_right _ _))⟩

variable (o ρ) in
/-- **The physical section at moving normalized vortices maps `E_(r,k+1)` into `F_(r,k)`.** Let
`m ≥ 1` and `k ≥ 3`, let `S` be a bounded set of divisor coefficients, and let `σ : ℂ → ℂᵐ` be a
`Cᵏ` family of divisor coefficients over the base with values in `S` and derivatives of orders
`1` through `k` bounded by `B`. Let `(b, χ)` be the pair at scale `h ∈ (0, 1]` of the moving
normalized vortices `(w, z) ↦ y_{σ w}(z)`. For increments `(b', ζ)` of class `Cᵏ⁺¹` with
square-integrable derivatives through order `k + 1`, Taubes's physical section `S` at `(b, χ)`
satisfies

`‖S(b', ζ) - S(0, 0)‖_(F_(r,k)) ≤ C ‖(b', ζ)‖_(E_(r,k+1)) + (C / h²) ‖(b', ζ)‖²_(E_(r,k+1))`,

with `C` depending on `m`, `S`, `k`, `B`, `u₀` and the frame, but not on `h`, `σ`, the forms `ω`,
`η` or the increments, and the derivatives of `S(b', ζ) - S(0, 0)` through order `k` are square
integrable. -/
theorem exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_normalizedVortex_sub_le
    (u₀ : positiveHalfSpinors o ρ) {m : ℕ} (hm : 0 < m) {S : Set (Fin m → ℂ)}
    (hS : Bornology.IsBounded S) {k : ℕ} (hk : 2 < k) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (ω η : ⋀[ℝ]^2 V) (σ : ℂ → Fin m → ℂ),
      ContDiff ℝ k σ → (∀ w, σ w ∈ S) →
      (∀ i, 1 ≤ i → i ≤ k → ∀ w, ‖iteratedFDeriv ℝ i σ w‖ ≤ B) →
      ∀ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ),
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦
        flatPhysicalSection o ρ e hkl h ω η
            (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
            (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) b' ζ y -
          flatPhysicalSection o ρ e hkl h ω η
            (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
            (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) 0 0 y) 2) ∧
        √(rescaledTargetNormSq (k + 1) h fun y ↦
            flatPhysicalSection o ρ e hkl h ω η
                (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
                (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) b' ζ y -
              flatPhysicalSection o ρ e hkl h ω η
                (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
                (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) 0 0 y) ≤
          C * √(rescaledFieldNormSq (k + 1) h b' ζ) +
            C / h ^ 2 * rescaledFieldNormSq (k + 1) h b' ζ := by
  obtain ⟨B', hB'⟩ := Vortex.exists_norm_iteratedFDeriv_normalizedVortex_comp_le hm hS k B
  obtain ⟨C, hC, hS'⟩ :=
    exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_sub_le o ρ e hkl u₀ hk B'
  exact ⟨C, hC, fun h hh hh₁ ω η σ hσ hσS hσB ↦ hS' h hh hh₁ ω η _
    ((Vortex.contDiff_normalizedVortex_uncurry.of_le (by exact_mod_cast le_top)).comp
      ((hσ.comp contDiff_fst).prodMk contDiff_snd)) (hB' σ hσ hσS hσB)⟩

end PhysicalSection

end TauCeti.SeibergWitten
