/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.MappingTorus.ReturnDerivative

/-!
# Examples: return maps of closed orbits of suspensions of linear maps of the line

For a unit `a` of `ℝ`, multiplication `x ↦ x a` is a diffeomorphism of the real line fixing `0`.
On its mapping torus the suspension vector field `T = ∂_t` has the closed orbit through `[t, 0]`,
of period `1`, and its `m`-th iterate of period `m`. By
`TauCeti.SmoothMappingTorus.hasEigenvalue_normalReturnDerivative_timeVectorField_iff`, for every
local section transverse to `T` the normal return derivative at time `m` has the single eigenvalue
`a ^ m` (`TauCeti.Examples.SuspensionReturn.hasEigenvalue_normalReturnDerivative_iff`). Transverse
sections exist at every point, since `T` vanishes nowhere
(`TauCeti.Examples.SuspensionReturn.exists_transverse_section`).

These are the two model behaviours of iterates in closed-return genericity.

* For `a = 2`, the closed orbit and all of its iterates are nondegenerate: the `m`-th iterate has
  return derivative `2 ^ m ≠ 1` (`TauCeti.Examples.SuspensionReturn.not_hasEigenvalue_one_two`).
* For `a = -1`, the mapping torus is the open Möbius band. The primitive closed orbit is
  nondegenerate, its return derivative being `-1`
  (`TauCeti.Examples.SuspensionReturn.not_hasEigenvalue_one_neg_one`), but its second iterate has
  return derivative `(-1) ^ 2 = 1` and is degenerate
  (`TauCeti.Examples.SuspensionReturn.hasEigenvalue_one_neg_one_two`). So nondegeneracy of a
  primitive closed orbit does not imply nondegeneracy of its iterates.
-/

public section

open Function Manifold
open scoped Manifold ContDiff

namespace TauCeti.Examples.SuspensionReturn

open SmoothMappingTorus

/-- Multiplication `x ↦ x a` by a unit `a` of `ℝ`, as a diffeomorphism of the real line. -/
noncomputable def scalarDiffeomorph (a : ℝˣ) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ a).toDiffeomorph

@[simp]
theorem scalarDiffeomorph_apply (a : ℝˣ) (x : ℝ) : scalarDiffeomorph a x = x * a :=
  (rfl)

/-- The `m`-th iterate of multiplication by `a` is multiplication by `a ^ m`. -/
theorem iterate_scalarDiffeomorph (a : ℝˣ) (m : ℕ) :
    (⇑(scalarDiffeomorph a))^[m] = fun x ↦ x * (a : ℝ) ^ m := by
  induction m with
  | zero => funext x; simp
  | succ m ih =>
    funext x
    rw [iterate_succ_apply', ih, scalarDiffeomorph_apply, pow_succ, mul_assoc]

/-- The differential of the `m`-th iterate of multiplication by `a` is multiplication by
`a ^ m`. -/
theorem mfderiv_iterate_scalarDiffeomorph (a : ℝˣ) (m : ℕ) (x : ℝ) (u : TangentSpace 𝓘(ℝ) x) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (⇑(scalarDiffeomorph a))^[m] x u = (a : ℝ) ^ m • u := by
  rw [iterate_scalarDiffeomorph]
  refine (congrArg (fun L ↦ L u)
    (hasDerivAt_mul_const (x := x) ((a : ℝ) ^ m)).hasFDerivAt.hasMFDerivAt.mfderiv).trans ?_
  -- Tangent vectors of the line are real numbers, on which both scalar actions are multiplication.
  exact (ContinuousLinearMap.toSpanSingleton_apply ℝ ((a : ℝ) ^ m) u).trans
    ((smul_eq_mul _ _).trans (mul_comm _ _) |>.trans (smul_eq_mul _ _).symm)

/-- The origin is a fixed point of multiplication by `a`, so a periodic point of every period. -/
theorem isPeriodicPt_scalarDiffeomorph_zero (a : ℝˣ) (m : ℕ) :
    IsPeriodicPt (scalarDiffeomorph a) m 0 :=
  IsFixedPt.isPeriodicPt (by simp [IsFixedPt]) m

/-- Through every point of the mapping torus passes a local section transverse to the suspension
vector field. -/
theorem exists_transverse_section (a : ℝˣ) (y : SmoothMappingTorus (scalarDiffeomorph a)) :
    ∃ g : SmoothMappingTorus (scalarDiffeomorph a) → ℝ,
      ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 g y ∧
        mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) g y (timeVectorField (scalarDiffeomorph a) y) ≠ 0 :=
  exists_contMDiffAt_mvfderiv_ne_zero (timeVectorField_ne_zero _ y) 1

variable {a : ℝˣ} {m : ℕ} {t : ℝ} {g : SmoothMappingTorus (scalarDiffeomorph a) → ℝ}

/-- **The return derivative of the suspension of `x ↦ x a`.** For every local section through
`[t, 0]` transverse to the suspension vector field, the normal return derivative of the closed
orbit through `[t, 0]` at time `m` has the single eigenvalue `a ^ m`. -/
theorem hasEigenvalue_normalReturnDerivative_iff
    (hg : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 g (mk _ t 0))
    (hgT : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) g (mk _ t 0)
      (timeVectorField (scalarDiffeomorph a) (mk _ t 0)) ≠ 0)
    {h : LinearMap.range (returnDerivative (timeVectorField (scalarDiffeomorph a)) g m
        (mk _ t 0)) ≤
      LinearMap.ker (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) g (mk _ t 0) :
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) (mk (scalarDiffeomorph a) t 0) →ₗ[ℝ] ℝ)} (μ : ℝ) :
    (normalReturnDerivative (timeVectorField (scalarDiffeomorph a)) g m (mk _ t 0) h).HasEigenvalue
        μ ↔ μ = (a : ℝ) ^ m := by
  rw [hasEigenvalue_normalReturnDerivative_timeVectorField_iff _
    (isPeriodicPt_scalarDiffeomorph_zero a m) hg hgT]
  refine ⟨fun ⟨u, hu0, hu⟩ ↦ ?_, fun hμ ↦ ⟨(1 : ℝ), (one_ne_zero : (1 : ℝ) ≠ 0), ?_⟩⟩
  · rw [mfderiv_iterate_scalarDiffeomorph] at hu
    exact (smul_left_injective ℝ hu0 hu).symm
  · exact (mfderiv_iterate_scalarDiffeomorph a m 0 (1 : ℝ)).trans (by rw [hμ])

/-- **Dilation by `2`: every iterate is nondegenerate.** For the suspension of `x ↦ 2 x`, the
`m`-th iterate of the closed orbit through `[t, 0]`, for `m ≥ 1`, has return derivative `2 ^ m`,
which is not `1`. -/
theorem not_hasEigenvalue_one_two
    {g : SmoothMappingTorus (scalarDiffeomorph (Units.mk0 2 two_ne_zero)) → ℝ} (hm : m ≠ 0)
    (hg : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 g (mk _ t 0))
    (hgT : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) g (mk _ t 0)
      (timeVectorField (scalarDiffeomorph (Units.mk0 2 two_ne_zero)) (mk _ t 0)) ≠ 0)
    {h : LinearMap.range (returnDerivative
        (timeVectorField (scalarDiffeomorph (Units.mk0 2 two_ne_zero))) g m (mk _ t 0)) ≤
      LinearMap.ker (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) g (mk _ t 0) :
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) (mk (scalarDiffeomorph (Units.mk0 2 two_ne_zero)) t 0) →ₗ[ℝ]
          ℝ)} :
    ¬ (normalReturnDerivative (timeVectorField (scalarDiffeomorph (Units.mk0 2 two_ne_zero))) g m
        (mk _ t 0) h).HasEigenvalue 1 := by
  rw [hasEigenvalue_normalReturnDerivative_iff hg hgT, Units.val_mk0]
  exact (one_lt_pow₀ one_lt_two hm).ne

/-- **Reflection: the primitive closed orbit is nondegenerate.** For the suspension of `x ↦ -x`, the
closed orbit through `[t, 0]` has return derivative `-1` at time `1`, which is not `1`. -/
theorem not_hasEigenvalue_one_neg_one {g : SmoothMappingTorus (scalarDiffeomorph (-1)) → ℝ}
    (hg : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 g (mk _ t 0))
    (hgT : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) g (mk _ t 0)
      (timeVectorField (scalarDiffeomorph (-1)) (mk _ t 0)) ≠ 0)
    {h : LinearMap.range (returnDerivative (timeVectorField (scalarDiffeomorph (-1))) g (1 : ℕ)
        (mk _ t 0)) ≤
      LinearMap.ker (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) g (mk _ t 0) :
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) (mk (scalarDiffeomorph (-1)) t 0) →ₗ[ℝ] ℝ)} :
    ¬ (normalReturnDerivative (timeVectorField (scalarDiffeomorph (-1))) g (1 : ℕ) (mk _ t 0)
        h).HasEigenvalue 1 := by
  rw [hasEigenvalue_normalReturnDerivative_iff hg hgT]
  norm_num

/-- **Reflection: the second iterate is degenerate.** For the suspension of `x ↦ -x`, the doubly
traversed closed orbit through `[t, 0]` has return derivative `(-1) ^ 2 = 1` at time `2`. -/
theorem hasEigenvalue_one_neg_one_two {g : SmoothMappingTorus (scalarDiffeomorph (-1)) → ℝ}
    (hg : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 g (mk _ t 0))
    (hgT : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) g (mk _ t 0)
      (timeVectorField (scalarDiffeomorph (-1)) (mk _ t 0)) ≠ 0)
    {h : LinearMap.range (returnDerivative (timeVectorField (scalarDiffeomorph (-1))) g (2 : ℕ)
        (mk _ t 0)) ≤
      LinearMap.ker (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) g (mk _ t 0) :
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) (mk (scalarDiffeomorph (-1)) t 0) →ₗ[ℝ] ℝ)} :
    (normalReturnDerivative (timeVectorField (scalarDiffeomorph (-1))) g (2 : ℕ) (mk _ t 0)
        h).HasEigenvalue 1 := by
  rw [hasEigenvalue_normalReturnDerivative_iff hg hgT]
  norm_num

end TauCeti.Examples.SuspensionReturn
