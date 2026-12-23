/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Along
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.SignedDistance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# The normal exponential of the unit sphere

In a finite-dimensional inner product space, the unit sphere `Σ` is a regular level set both of
`1 - ‖x‖²` and of `‖x‖² - 1`. The normal exponential `E (q, r) = exp_q (r grad f q / |grad f q|)` is

* `E (q, r) = (1 - r) q` for `f = 1 - ‖x‖²`, whose unit gradient is the inward normal `-q`
  (`TauCeti.Manifold.riemannianExpAlong_one_sub_norm_sq`);
* `E (q, r) = (1 + r) q` for `f = ‖x‖² - 1`, whose unit gradient is the outward normal `q`
  (`TauCeti.Manifold.riemannianExpAlong_norm_sq_sub_one`).

So the sign of the normal coordinate is determined by `f`, not by `Σ`. In the first case all normal
geodesics meet at the centre at time `1`: the radius of a tube on which `E` is injective cannot
exceed `1` at two distinct points
(`TauCeti.Manifold.not_injOn_riemannianExpAlong_one_sub_norm_sq`).

On a normal tube of radius at most `1` the signed distance (`TauCeti.NormalCollar.coordinate`) is
accordingly `1 - ‖y‖` in the first case (`TauCeti.Manifold.coordinate_one_sub_norm_sq`), and
`‖y‖ - 1` in the second (`TauCeti.Manifold.coordinate_norm_sq_sub_one`), as for the boundary of
the unit ball and of its exterior.
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open NormalCollar (coordinate)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem norm_eq_one_of_one_sub (q : {x : F // 1 - ‖x‖ ^ 2 = 0}) : ‖(q : F)‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 q.property).symm

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem norm_eq_one_of_sub_one (q : {x : F // ‖x‖ ^ 2 - 1 = 0}) : ‖(q : F)‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 q.property)

/-- The normal exponential of the unit sphere for `f = 1 - ‖x‖²` is `(q, r) ↦ (1 - r) q`. -/
theorem riemannianExpAlong_one_sub_norm_sq (q : {x : F // 1 - ‖x‖ ^ 2 = 0}) (r : ℝ) :
    riemannianExpAlong 𝓘(ℝ, F) (Subtype.val : {x : F // 1 - ‖x‖ ^ 2 = 0} → F)
      (fun q ↦ NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ 1 - ‖x‖ ^ 2) q)) (q, r) =
      (1 - r) • (q : F) := by
  have hq := norm_eq_one_of_one_sub q
  have hν : NormedSpace.fromTangentSpace (q : F)
      (NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ 1 - ‖x‖ ^ 2) q)) = -(q : F) := by
    rw [NormedSpace.normalize, map_smul, mgradient_const_sub, norm_neg,
      norm_mgradient_norm_sq_model_space, map_neg,
      fromTangentSpace_mgradient_norm_sq_model_space, hq]
    module
  rw [riemannianExpAlong_def, riemannianExp_model_space, map_smul, hν]
  module

/-- The normal exponential of the unit sphere for `f = ‖x‖² - 1` is `(q, r) ↦ (1 + r) q`. -/
theorem riemannianExpAlong_norm_sq_sub_one (q : {x : F // ‖x‖ ^ 2 - 1 = 0}) (r : ℝ) :
    riemannianExpAlong 𝓘(ℝ, F) (Subtype.val : {x : F // ‖x‖ ^ 2 - 1 = 0} → F)
      (fun q ↦ NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ‖x‖ ^ 2 - 1) q)) (q, r) =
      (1 + r) • (q : F) := by
  have hq := norm_eq_one_of_sub_one q
  have hν : NormedSpace.fromTangentSpace (q : F)
      (NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ‖x‖ ^ 2 - 1) q)) = (q : F) := by
    rw [NormedSpace.normalize, map_smul, mgradient_sub_const, norm_mgradient_norm_sq_model_space,
      fromTangentSpace_mgradient_norm_sq_model_space, hq]
    module
  rw [riemannianExpAlong_def, riemannianExp_model_space, map_smul, hν]
  module

/-- The normal exponential of the unit sphere for `f = 1 - ‖x‖²` is not injective on a tube whose
radius exceeds `1` at two distinct points: the normals meet at the centre at time `1`. -/
theorem not_injOn_riemannianExpAlong_one_sub_norm_sq {ε : {x : F // 1 - ‖x‖ ^ 2 = 0} → ℝ}
    {q q' : {x : F // 1 - ‖x‖ ^ 2 = 0}} (hne : q ≠ q') (hq : 1 < ε q) (hq' : 1 < ε q') :
    ¬InjOn (riemannianExpAlong 𝓘(ℝ, F) (Subtype.val : {x : F // 1 - ‖x‖ ^ 2 = 0} → F)
      fun q ↦ NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ 1 - ‖x‖ ^ 2) q))
      {p | |p.2| < ε p.1} := fun h ↦ by
  have := h (x₁ := (q, 1)) (x₂ := (q', 1)) (by simpa using hq) (by simpa using hq')
    (by
      rw [riemannianExpAlong_one_sub_norm_sq, riemannianExpAlong_one_sub_norm_sq, sub_self,
        zero_smul, zero_smul])
  exact hne (congrArg Prod.fst this)

section SignedDistance

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {y : F}

/-- The signed distance of the unit sphere for `f = 1 - ‖x‖²`, whose unit gradient is the inward
normal, is `1 - ‖y‖` on a normal tube of radius at most `1`. -/
theorem coordinate_one_sub_norm_sq [ChartedSpace H' {x : F // 1 - ‖x‖ ^ 2 = 0}]
    {ε : {x : F // 1 - ‖x‖ ^ 2 = 0} → ℝ}
    {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ({x : F // 1 - ‖x‖ ^ 2 = 0} × ℝ) F ∞}
    (h : IsNormalTube (Subtype.val : {x : F // 1 - ‖x‖ ^ 2 = 0} → F)
      (fun q ↦ NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ 1 - ‖x‖ ^ 2) q)) ε c)
    (hε : ∀ q, ε q ≤ 1) (hy : y ∈ c.target) : coordinate c.toOpenPartialHomeomorph y = 1 - ‖y‖ := by
  obtain ⟨⟨q, r⟩, hp, rfl⟩ := h.exists_eq_riemannianExpAlong hy
  have hr := abs_lt.1 ((h.mem_source_iff.1 hp).trans_le (hε q))
  have hq := norm_eq_one_of_one_sub q
  rw [h.coordinate_riemannianExpAlong hp, riemannianExpAlong_one_sub_norm_sq, norm_smul, hq,
    Real.norm_of_nonneg (by linarith [hr.2])]
  ring

/-- The signed distance of the unit sphere for `f = ‖x‖² - 1`, whose unit gradient is the outward
normal, is `‖y‖ - 1` on a normal tube of radius at most `1`. -/
theorem coordinate_norm_sq_sub_one [ChartedSpace H' {x : F // ‖x‖ ^ 2 - 1 = 0}]
    {ε : {x : F // ‖x‖ ^ 2 - 1 = 0} → ℝ}
    {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ({x : F // ‖x‖ ^ 2 - 1 = 0} × ℝ) F ∞}
    (h : IsNormalTube (Subtype.val : {x : F // ‖x‖ ^ 2 - 1 = 0} → F)
      (fun q ↦ NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ‖x‖ ^ 2 - 1) q)) ε c)
    (hε : ∀ q, ε q ≤ 1) (hy : y ∈ c.target) : coordinate c.toOpenPartialHomeomorph y = ‖y‖ - 1 := by
  obtain ⟨⟨q, r⟩, hp, rfl⟩ := h.exists_eq_riemannianExpAlong hy
  have hr := abs_lt.1 ((h.mem_source_iff.1 hp).trans_le (hε q))
  have hq := norm_eq_one_of_sub_one q
  rw [h.coordinate_riemannianExpAlong hp, riemannianExpAlong_norm_sq_sub_one, norm_smul, hq,
    Real.norm_of_nonneg (by linarith [hr.1])]
  ring

end SignedDistance

end TauCeti.Manifold
