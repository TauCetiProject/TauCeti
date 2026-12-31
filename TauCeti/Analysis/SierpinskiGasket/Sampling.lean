/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Harmonic
public import TauCeti.Analysis.SierpinskiGasket.Poisson
import TauCeti.Analysis.SierpinskiGasket.Dirichlet
import TauCeti.Analysis.SierpinskiGasket.PoissonEquation
import TauCeti.Analysis.SierpinskiGasket.ProductIntegral

/-!
# Sampling the right-hand side of Poisson's equation on the Sierpiński gasket

Let `L_m` be the Laplacian of the level-`m` network of the gasket, `ψ_x^m` the tent function of a
vertex `x` of level `m`, and `μ` the self-similar probability measure with weights `1/3`. A solution
of `Δg = φ` solves, at every level `m`, the system `-(L_m g)(x) = ∫ ψ_x^m φ dμ`, for `x` in `V_m`
outside the corners. Since `∫ ψ_x^m dμ = (2/3) 3^(-m)`, replacing `φ` under the integral by its
value at `x` gives the *sampled* system

`-(L_m s)(x) = (2/3) 3^(-m) φ(x)`, that is, `-(3/2) 3^m (L_m s)(x) = φ(x)`,

which is the discretisation of `Δs = φ` by the difference operators defining `Δ`. This file computes
exactly what sampling changes when `φ` is piecewise harmonic, that is, follows the
`(2/5, 2/5, 1/5)` rule from level `m`. This rule constrains `φ` only at the vertices of the levels,
so the statements about integrals of `φ` also assume that `φ` is continuous on the gasket.

For such a continuous `φ`, the integral differs from the sample by a multiple of the Laplacian of
`φ` itself:

`∫ ψ_x^m φ dμ = (2/3) 3^(-m) φ(x) - (4/45) 5^(-m) (L_m φ)(x)`

(`FollowsRuleFrom.integral_tentFunction_mul`). So if `g` solves the system of level `m` with
integrated right-hand side, the solution of the sampled system with the same corner values is,
on `V_m`,

`s = g - (4/45) 5^(-m) (φ - h)`,

where `h` has the corner values of `φ` and is harmonic in the level-`m` network outside the corners,
for example the harmonic function with these corner values
(`FollowsRuleFrom.eqOn_sub_smul_of_sampled`). This applies to the solutions `g` of `Δg = φ`
(`IsLaplacianOn.eqOn_sub_smul_of_sampled`), where `φ` is continuous on the gasket by the definition
of `Δ`. In particular the two right-hand sides, and the two solutions, coincide when `φ` is harmonic
and continuous on the gasket (`IsHarmonic.integral_tentFunction_mul`).

The sampled systems involve only the values of `φ` at the vertices, and the comparison of two of
them needs no continuity: for `φ` piecewise harmonic from level `m`, the sampled solutions of level
`m` and of a higher level with the same corner values agree on the vertices of level `m` exactly
when `φ` is harmonic (`FollowsRuleFrom.eqOn_sampled_iff_isHarmonic`). So the integrals
cannot be replaced by samples when `φ` is continuous and piecewise harmonic, but not harmonic.

## Main results

* `TauCeti.SierpinskiGasket.FollowsRuleFrom.integral_tentFunction_mul`: the integral of a tent
  function against a continuous piecewise harmonic function.
* `TauCeti.SierpinskiGasket.IsHarmonic.integral_tentFunction_mul`: for a continuous harmonic
  function it is the sample.
* `TauCeti.SierpinskiGasket.FollowsRuleFrom.eqOn_sub_smul_of_sampled`: the solution of the sampled
  system in terms of the solution of the system of the same level with integrated right-hand side.
* `TauCeti.SierpinskiGasket.IsLaplacianOn.eqOn_sub_smul_of_sampled`: the solution of the sampled
  system in terms of the solution of Poisson's equation.
* `TauCeti.SierpinskiGasket.FollowsRuleFrom.eqOn_sampled_iff_isHarmonic`: the sampled systems of
  different levels are consistent only for harmonic right-hand sides.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definition 6.1 and Theorem 5.8 (2), for the difference operators and the level
  systems.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace TauCeti.SierpinskiGasket

variable {K : Set Plane} {m : ℕ} {φ : Plane → ℝ}

section Integral

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- **The integral of a tent function against a piecewise harmonic function.** Let `φ` be continuous
on the gasket and follow the `(2/5, 2/5, 1/5)` rule from level `m`. At a vertex `x` of level `m`
outside the corners, the integral of `ψ_x^m φ` against the self-similar probability measure with
weights `1/3` is `(2/3) 3^(-m) φ(x) - (4/45) 5^(-m) (L_m φ)(x)`. -/
theorem FollowsRuleFrom.integral_tentFunction_mul (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hφ : FollowsRuleFrom m φ)
    (hφc : ContinuousOn φ K) (x : ↥(vertices m)) (hx : (x : Plane) ∉ vertices 0) :
    ∫ y, tentFunction m x y * φ y ∂μ = 2 / 3 * (3 ^ m : ℝ)⁻¹ * φ x -
      4 / 45 * (5 ^ m : ℝ)⁻¹ * ((levelNetwork m).laplacian *ᵥ fun y ↦ φ y) x := by
  classical
  have hsum : ∑ y ∈ vertices m \ vertices 0, tentFunction m x y * φ y = φ x := by
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_sdiff.2 ⟨x.property, hx⟩) fun y hy hyx ↦ by
      rw [tentFunction_of_ne (Finset.mem_sdiff.1 hy).1 hyx, zero_mul],
      tentFunction_self x.property, one_mul]
  rw [(followsRuleFrom_tentFunction m x).integral_mul_eq hK hμ hφ (continuousOn_tentFunction hK m x)
    hφc, hsum, energyForm_tentFunction_left le_rfl x.property]
  simp only [tentFunction_apply_corner hx, zero_mul, Finset.sum_const_zero]
  ring

/-- **For harmonic functions sampling is exact.** If `φ` is harmonic and continuous on the gasket,
the integral of `ψ_x^m φ` at a vertex `x` of level `m` outside the corners is
`(2/3) 3^(-m) φ(x)`, for every `m`. -/
theorem IsHarmonic.integral_tentFunction_mul (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hφ : IsHarmonic φ)
    (hφc : ContinuousOn φ K) (x : ↥(vertices m)) (hx : (x : Plane) ∉ vertices 0) :
    ∫ y, tentFunction m x y * φ y ∂μ = 2 / 3 * (3 ^ m : ℝ)⁻¹ * φ x := by
  have hr := (followsRuleFrom_zero_iff.2 (isHarmonic_iff_followsRule.1 hφ)).mono (Nat.zero_le m)
  rw [hr.integral_tentFunction_mul hK hμ hφc x hx,
    (ElectricalNetwork.harmonicAt_iff_laplacian_mulVec_apply_eq_zero _).1
      (isHarmonic_def.1 hφ m x hx), mul_zero, sub_zero]

/-- **The solution of the sampled system.** Let `φ` be continuous on the gasket and follow the
`(2/5, 2/5, 1/5)` rule from level `m`, and let `g` solve the level-`m` system with integrated
right-hand side, `-(L_m g)(x) = ∫ ψ_x^m φ dμ` at the vertices `x` of level `m` outside the corners.
Let `h` have the same corner values as `φ` and be harmonic in the level-`m` network at the vertices
outside the corners. If `s` has the same corner values as `g` and solves the sampled system
`-(3/2) 3^m (L_m s)(x) = φ(x)` at the vertices `x` of level `m` outside the corners, then
`s = g - (4/45) 5^(-m) (φ - h)` on the vertices of level `m`. -/
theorem FollowsRuleFrom.eqOn_sub_smul_of_sampled (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hφ : FollowsRuleFrom m φ)
    (hφc : ContinuousOn φ K) {g h s : Plane → ℝ}
    (hg : ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
      ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x = -∫ y, tentFunction m x y * φ y ∂μ)
    (hh : ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
      (levelNetwork m).HarmonicAt (fun y ↦ h y) x)
    (hhφ : EqOn h φ (vertices 0)) (hs₀ : EqOn s g (vertices 0))
    (hs : ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
      -(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ s y) x = φ x) :
    EqOn s (g - (4 / 45 * (5 ^ m : ℝ)⁻¹) • (φ - h)) (vertices m) := by
  refine eqOn_vertices_of_levelNetwork_laplacian_mulVec_eq
    (fun x hx ↦ by simp [hs₀ hx, hhφ hx]) fun x hx ↦ ?_
  have hsx : ((levelNetwork m).laplacian *ᵥ fun y ↦ s y) x = -(2 / 3 * (3 ^ m : ℝ)⁻¹ * φ x) := by
    rw [← hs x hx]
    field_simp
  have hfun : (fun y : ↥(vertices m) ↦ (g - (4 / 45 * (5 ^ m : ℝ)⁻¹) • (φ - h)) y) =
      (fun y : ↥(vertices m) ↦ g y) - (4 / 45 * (5 ^ m : ℝ)⁻¹) •
        ((fun y : ↥(vertices m) ↦ φ y) - fun y : ↥(vertices m) ↦ h y) := by
    ext y
    simp only [Pi.sub_apply, Pi.smul_apply]
  rw [hfun, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsx, hg x hx, hφ.integral_tentFunction_mul hK hμ hφc x hx,
    (ElectricalNetwork.harmonicAt_iff_laplacian_mulVec_apply_eq_zero _).1
      (hh x hx)]
  ring

end Integral

/-- **The solution of the sampled system and Poisson's equation.** Let `Δg = φ` on the gasket, where
`φ` follows the `(2/5, 2/5, 1/5)` rule from level `m`, and let `h` have the same corner values as
`φ` and be harmonic in the level-`m` network at the vertices outside the corners. If `s` has the
same corner values as `g` and solves the sampled system `-(3/2) 3^m (L_m s)(x) = φ(x)` at the
vertices `x` of level `m` outside the corners, then `s = g - (4/45) 5^(-m) (φ - h)` on the vertices
of level `m`. -/
theorem IsLaplacianOn.eqOn_sub_smul_of_sampled (hK : sierpinskiIFS.IsAttractor K)
    {g h s : Plane → ℝ} (hg : IsLaplacianOn K g φ) (hφ : FollowsRuleFrom m φ)
    (hh : ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
      (levelNetwork m).HarmonicAt (fun y ↦ h y) x)
    (hhφ : EqOn h φ (vertices 0)) (hs₀ : EqOn s g (vertices 0))
    (hs : ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
      -(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ s y) x = φ x) :
    EqOn s (g - (4 / 45 * (5 ^ m : ℝ)⁻¹) • (φ - h)) (vertices m) := by
  obtain ⟨μ, ⟨hμ, hμs⟩, -⟩ := hK.existsUnique_isSelfSimilarMeasure (p := fun _ ↦ 3⁻¹)
    (by simp [ENNReal.mul_inv_cancel])
  exact hφ.eqOn_sub_smul_of_sampled hK hμs hg.continuousOn_laplacian
    (hg.levelNetwork_laplacian_mulVec_eq_neg_integral hK hμs) hh hhφ hs₀ hs

/-- **Sampling is consistent only for harmonic functions.** Let `φ` follow the `(2/5, 2/5, 1/5)`
rule from level `m`, and let `s` and `t` have the same corner values and solve the sampled systems
of levels `m` and `n > m` for `φ`. Then `s` and `t` agree on the vertices of level `m` exactly when
`φ` is harmonic. -/
theorem FollowsRuleFrom.eqOn_sampled_iff_isHarmonic {n : ℕ} (hφ : FollowsRuleFrom m φ)
    (hmn : m < n) {s t : Plane → ℝ} (hst : EqOn s t (vertices 0))
    (hs : ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
      -(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ s y) x = φ x)
    (ht : ∀ x : ↥(vertices n), (x : Plane) ∉ vertices 0 →
      -(3 / 2 * 3 ^ n) * ((levelNetwork n).laplacian *ᵥ fun y ↦ t y) x = φ x) :
    EqOn s t (vertices m) ↔ IsHarmonic φ := by
  -- Replace `φ` by a function continuous on the gasket with the same values on the vertices.
  obtain ⟨K, hK, -⟩ := sierpinskiIFS.existsUnique_isAttractor
  have hψ := followsRuleFrom_harmonicExtension m φ
  have hψφ := hψ.eqOn_vertexSet hφ (eqOn_harmonicExtension m φ)
  have hV (k : ℕ) := hψφ.mono (vertices_subset_vertexSet k)
  obtain ⟨g, hg, hgs⟩ := exists_isLaplacianOn hK (continuousOn_harmonicExtension hK m φ)
    (s ∘ corner)
  have hgs₀ : EqOn s g (vertices 0) := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hx
    exact (hgs i).symm
  obtain ⟨h, hh, hhφ⟩ := exists_isHarmonic_eqOn φ
  have hs' := hg.eqOn_sub_smul_of_sampled hK hψ (isHarmonic_def.1 hh m)
    (hhφ.trans (hV 0).symm) hgs₀ fun x hx ↦ (hs x hx).trans (hV m x.property).symm
  have ht' := hg.eqOn_sub_smul_of_sampled hK (hψ.mono hmn.le) (isHarmonic_def.1 hh n)
    (hhφ.trans (hV 0).symm) (hst.symm.trans hgs₀) fun x hx ↦ (ht x hx).trans (hV n x.property).symm
  have hpow : (5 ^ m : ℝ)⁻¹ ≠ (5 ^ n)⁻¹ := by simpa using hmn.ne
  have key : EqOn s t (vertices m) ↔ EqOn φ h (vertices m) := forall₂_congr fun x hx ↦ by
    rw [hs' hx, ht' (monotone_vertices hmn.le hx)]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hV m hx, sub_right_inj,
      mul_eq_mul_right_iff, mul_right_inj' (show (4 / 45 : ℝ) ≠ 0 by norm_num), hpow, false_or,
      sub_eq_zero]
  rw [key]
  refine ⟨fun h' ↦ hh.congr (hφ.eqOn_vertexSet ?_ h').symm, fun hφ' ↦ hφ'.eqOn_vertices hh
    (fun i ↦ (hhφ (corner_mem_vertices 0 i)).symm) m⟩
  exact (followsRuleFrom_zero_iff.2 (isHarmonic_iff_followsRule.1 hh)).mono (Nat.zero_le m)

end TauCeti.SierpinskiGasket
