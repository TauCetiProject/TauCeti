/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.SpecialFunctions.Zonal.Harmonic
public import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.InnerProductSpace.IsometricSMul
import TauCeti.Analysis.Matrix.SpecialOrthogonal
import TauCeti.Analysis.SpecialFunctions.Zonal.Fischer
import TauCeti.Analysis.SpecialFunctions.Zonal.FunkHecke
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Zonal spherical functions

Let `η` be a unit vector of `ℝⁿ` and `K_η` its stabilizer in `SO(n)`. The **zonal spherical
function** of degree `l` is `g ↦ ω_{n,l}(⟪η, g η⟫)`, where `ω_{n,l}` is the normalized zonal
polynomial (`TauCeti.zonalPolynomial`). For `n ≥ 3` it is a spherical function of the pair
`(SO(n), K_η)`: it is continuous, `K_η`-bi-invariant, equal to `1` at `1`, and satisfies

`∫ φ(x k y) dν(k) = φ(x) φ(y)`

for a left invariant probability measure `ν` on `K_η`. It is also positive definite.

The functional equation is a case of a mean value theorem for spherical harmonics: the mean of a
harmonic homogeneous polynomial `p` of degree `l` over the `K_η`-orbit of `x` is
`p(η) Z_{l,η}(x)`, where `Z_{l,η}` is the zonal harmonic (`TauCeti.zonalHarmonic`).

For `n = 2` the group `K_η` is trivial and `ω_{2,l}(cos θ) = cos l θ` is nonmultiplicative
for `l > 0`. Thus the functional equation and the mean value theorem need `n ≥ 3` in general.

## Main definitions and results

* `TauCeti.zonalSpherical n l η`: the function `g ↦ ω_{n,l}(⟪η, g η⟫)` on `SO(n)`.
* `TauCeti.integral_eval_smul_eq_mul_eval_zonalHarmonic`: the mean value theorem
  `∫ p(k x) dν(k) = p(η) Z_{l,η}(x)`, for `n ≥ 3`.
* `TauCeti.isSphericalFunction_zonalSpherical`: for `n ≥ 3`, `zonalSpherical n l η` is a spherical
  function of `(SO(n), K_η)`.
* `TauCeti.posSemidef_zonalSpherical_inv_mul`: `zonalSpherical n l η` is positive definite.

## Implementation notes

The functional `q ↦ ∫ q(k x) dν(k)` on polynomials is invariant under `K_η`, because `ν` is left
invariant. Such functionals are determined on the harmonic polynomials of degree `l` by their value
at the zonal harmonic (`TauCeti.apply_eq_eval_smul_apply_zonalHarmonic`), which is itself
`K_η`-invariant. The functional equation at `(g, h)` is the mean value theorem for the zonal
harmonic with axis `g⁻¹ η` at the point `h η`. Compactness of `K_η` and right invariance of `ν` are
not used.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.3.2 (4), p. 47.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, Theorem 9.2.4,
  pp. 326–327, and (9.5.1), p. 337.
-/

public section

open MeasureTheory
open scoped ComplexOrder InnerProductSpace Matrix.UnitaryGroup

namespace TauCeti

variable {n l : ℕ} {η : EuclideanSpace ℝ (Fin n)}

/-- **Mean value theorem for spherical harmonics.** For `n ≥ 3`, a unit vector `η` and a left
invariant probability measure `ν` on the stabilizer `K_η` of `η` in `SO(n)`, the mean of a harmonic
homogeneous polynomial `p` of degree `l` over the `K_η`-orbit of `x` is `p(η) Z_{l,η}(x)`. -/
theorem integral_eval_smul_eq_mul_eval_zonalHarmonic (hn : 3 ≤ n) (hη : ‖η‖ = 1)
    (ν : Measure (MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η))
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ l) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ k, MvPolynomial.eval (fun i ↦ ((k : Matrix.specialOrthogonalGroup (Fin n) ℝ) • x) i) p ∂ν =
      MvPolynomial.eval (fun i ↦ η i) p *
        MvPolynomial.eval (fun i ↦ x i) (zonalHarmonic n l η) := by
  have hcont (q : MvPolynomial (Fin n) ℝ) :
      Continuous fun k : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
        MvPolynomial.eval (fun i ↦ (k • x) i) q := by
    simp only [Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec]
    exact (MvPolynomial.continuous_eval q).comp (by fun_prop)
  have hint (q : MvPolynomial (Fin n) ℝ) :
      Integrable (fun k : MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η ↦
        MvPolynomial.eval (fun i ↦ ((k : Matrix.specialOrthogonalGroup (Fin n) ℝ) • x) i) q) ν := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont q).continuousOn
    exact .of_bound ((hcont q).comp continuous_subtypeVal).aestronglyMeasurable C
      (.of_forall fun k ↦ hC k (Set.mem_univ _))
  -- the functional `q ↦ ∫ q(k x) dν(k)`, which is `K_η`-invariant as `ν` is left invariant
  let Λ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun q := ∫ k, MvPolynomial.eval
        (fun i ↦ ((k : Matrix.specialOrthogonalGroup (Fin n) ℝ) • x) i) q ∂ν
      map_add' q q' := by
        simp only [map_add]
        exact integral_add (hint q) (hint q')
      map_smul' c q := by
        simp only [MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul c _ }
  have key := apply_eq_eval_smul_apply_zonalHarmonic hn hη Λ (fun k hk q _ ↦ ?_) hp
  · simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at key
    rw [key]
    simp only [eval_smul_zonalHarmonic l η (Subtype.property _)]
    simp
  · simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, ← MvPolynomial.eval_smul_eq_eval_linearSubst]
    simpa only [Subgroup.coe_mul, mul_smul] using integral_mul_left_eq_self (μ := ν)
      (fun k' ↦ MvPolynomial.eval
        (fun i ↦ ((k' : Matrix.specialOrthogonalGroup (Fin n) ℝ) • x) i) q) ⟨k, hk⟩

/-- The **zonal spherical function** `g ↦ ω_{n,l}(⟪η, g η⟫)` of degree `l` on `SO(n)`, for the
normalized zonal polynomial `ω_{n,l}`. It is meant for a unit vector `η`. -/
noncomputable def zonalSpherical (n l : ℕ) (η : EuclideanSpace ℝ (Fin n))
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) : ℂ :=
  ((zonalPolynomial n l).eval ⟪η, g • η⟫_ℝ : ℝ)

theorem zonalSpherical_apply (n l : ℕ) (η : EuclideanSpace ℝ (Fin n))
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    zonalSpherical n l η g = ((zonalPolynomial n l).eval ⟪η, g • η⟫_ℝ : ℝ) :=
  (rfl)

/-- The zonal spherical function of degree `0` is the constant `1`. -/
@[simp]
theorem zonalSpherical_zero (n : ℕ) (η : EuclideanSpace ℝ (Fin n)) : zonalSpherical n 0 η = 1 := by
  ext g
  simp [zonalSpherical_apply]

/-- The zonal spherical function of a unit vector takes the value `1` at `1`. -/
@[simp]
theorem zonalSpherical_one (l : ℕ) (hη : ‖η‖ = 1) : zonalSpherical n l η 1 = 1 := by
  rw [zonalSpherical_apply, one_smul, real_inner_self_eq_norm_sq, hη, one_pow,
    zonalPolynomial_eval_one, Complex.ofReal_one]

/-- The kernel `(g, h) ↦ zonalSpherical n l η (g⁻¹ h)` is `ω_{n,l}(⟪g η, h η⟫)`. -/
theorem zonalSpherical_inv_mul (n l : ℕ) (η : EuclideanSpace ℝ (Fin n))
    (g h : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    zonalSpherical n l η (g⁻¹ * h) = ((zonalPolynomial n l).eval ⟪g • η, h • η⟫_ℝ : ℝ) := by
  rw [zonalSpherical_apply, ← inner_smul_smul_of_isIsometricSMul g, smul_smul, mul_inv_cancel_left]

/-- The zonal spherical functions are continuous. -/
@[fun_prop]
theorem continuous_zonalSpherical (n l : ℕ) (η : EuclideanSpace ℝ (Fin n)) :
    Continuous (zonalSpherical n l η) := by
  have h : Continuous fun g : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ ⟪η, g • η⟫_ℝ := by
    simp only [Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec]
    fun_prop
  exact Complex.continuous_ofReal.comp ((zonalPolynomial n l).continuous.comp h)

/-- The zonal spherical function of `η` is bi-invariant under the stabilizer of `η`. -/
theorem biInvariant_zonalSpherical (n l : ℕ) (η : EuclideanSpace ℝ (Fin n)) :
    (MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η).BiInvariant
      (zonalSpherical n l η) := by
  refine Subgroup.biInvariant_iff.2 fun a b g ↦ ?_
  have ha : (a : Matrix.specialOrthogonalGroup (Fin n) ℝ)⁻¹ • η = η := (a⁻¹).property
  have hb : (b : Matrix.specialOrthogonalGroup (Fin n) ℝ) • η = η := b.property
  rw [mul_assoc, ← inv_inv (a : Matrix.specialOrthogonalGroup (Fin n) ℝ), zonalSpherical_inv_mul,
    ha, mul_smul, hb, zonalSpherical_apply]

/-- **Zonal spherical functions.** For `n ≥ 3`, a unit vector `η` and a left invariant probability
measure `ν` on the stabilizer `K_η` of `η` in `SO(n)`, the function `g ↦ ω_{n,l}(⟪η, g η⟫)` is a
spherical function of `(SO(n), K_η)`. -/
theorem isSphericalFunction_zonalSpherical (hn : 3 ≤ n) (l : ℕ) (hη : ‖η‖ = 1)
    (ν : Measure (MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η))
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] :
    (MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η).IsSphericalFunction ν
      (zonalSpherical n l η) where
  continuous := continuous_zonalSpherical n l η
  biInvariant := biInvariant_zonalSpherical n l η
  map_one := zonalSpherical_one l hη
  integral_eq_mul g h := by
    -- the mean value theorem for the zonal harmonic with axis `g⁻¹ η` at the point `h η`
    have hnorm (k : Matrix.specialOrthogonalGroup (Fin n) ℝ) : ‖k • η‖ = 1 := by
      rw [IsIsometricSMul.norm_smul, hη]
    have hmean := integral_eval_smul_eq_mul_eval_zonalHarmonic hn hη ν
      (zonalHarmonic_mem_harmonicSubmodule (by omega) l (hnorm g⁻¹)) (h • η)
    rw [eval_zonalHarmonic (by omega) l _ hη, eval_zonalHarmonic (by omega) l _ (hnorm h)] at hmean
    have hg : zonalSpherical n l η g = ((zonalPolynomial n l).eval ⟪g⁻¹ • η, η⟫_ℝ : ℝ) := by
      simpa using zonalSpherical_inv_mul n l η g⁻¹ 1
    rw [hg, zonalSpherical_apply, ← Complex.ofReal_mul, ← hmean, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only
    rw [← mul_smul, eval_zonalHarmonic (by omega) l _ (hnorm _), ← zonalSpherical_inv_mul, inv_inv,
      mul_assoc]

/-- The zonal spherical function of a unit vector is **positive definite**: the kernel
`(g, h) ↦ zonalSpherical n l η (g⁻¹ h)` on `SO(n)` is positive semidefinite. -/
theorem posSemidef_zonalSpherical_inv_mul (l : ℕ) (hη : ‖η‖ = 1) :
    Matrix.PosSemidef fun g h : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      zonalSpherical n l η (g⁻¹ * h) := by
  simp only [zonalSpherical_inv_mul]
  exact (posSemidef_zonalPolynomial_inner l fun g ↦ by
    rw [IsIsometricSMul.norm_smul, hη]).map_ofReal

end TauCeti
