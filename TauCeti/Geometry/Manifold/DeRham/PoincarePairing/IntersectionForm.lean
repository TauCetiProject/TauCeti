/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality

/-!
# The intersection form on middle-degree de Rham cohomology

Let `M` be a compact oriented boundaryless manifold of dimension `k + k`. The wedge product
`H^k_dR(M) × H^k_dR(M) → H^(k+k)_dR(M)` followed by integration is the bilinear form

`Q([φ], [ψ]) = ∫_M φ ∧ ψ`

on the middle-degree de Rham cohomology (`TauCeti.deRhamCohomology.intersectionForm`), the real
intersection form of `M`. On a closed oriented four-manifold (`k = 2`) its positive and negative
indices of inertia are the Betti numbers `b₂⁺` and `b₂⁻`, which enter the index of the
Seiberg–Witten deformation complex and the chamber structure of the Seiberg–Witten invariant when
`b₂⁺ = 1`.

* On the classes of closed forms the form is `∫_M φ ∧ ψ`
  (`TauCeti.deRhamCohomology.intersectionForm_mk`).
* Through the comparison map `H^k_c(M) → H^k_dR(M)`, which is bijective on a compact manifold, it
  is the Poincaré pairing (`TauCeti.deRhamCohomology.intersectionForm_toDeRhamCohomology`).
* It is graded symmetric, `Q(y, x) = (-1)^(k k) Q(x, y)`
  (`TauCeti.deRhamCohomology.intersectionForm_swap`), and in particular symmetric for even `k`
  (`TauCeti.deRhamCohomology.isSymm_intersectionForm`).
* In odd middle degree it is alternating
  (`TauCeti.deRhamCohomology.isAlt_intersectionForm`), so its quadratic form vanishes
  (`TauCeti.deRhamCohomology.toQuadraticMap_intersectionForm_of_odd`).
* Reversing the orientation negates it
  (`TauCeti.deRhamCohomology.intersectionForm_neg_orientation`), so it interchanges the positive
  and negative indices of inertia in every middle degree
  (`TauCeti.deRhamCohomology.sigPos_intersectionForm_neg_orientation`,
  `TauCeti.deRhamCohomology.sigNeg_intersectionForm_neg_orientation`).
* It is nondegenerate in every middle degree, by Poincaré duality
  (`TauCeti.deRhamCohomology.intersectionForm_nondegenerate`).
* It vanishes on the classes pulled back along a smooth map to a manifold of dimension less than
  `k + k` (`TauCeti.deRhamCohomology.intersectionForm_map_map_eq_zero_of_finrank_lt`).

For `k = 1` on a closed oriented surface it is the reduced Atiyah–Bott form
`TauCeti.deRhamCohomology.atiyahBottForm`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §5 (Poincaré duality).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press
  (1990), §1.1.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.deRhamCohomology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M] {k : ℕ}
  (o : Manifold.Orientation I M (Fin (k + k)))

/-- The **intersection form** `Q([φ], [ψ]) = ∫_M φ ∧ ψ` on the middle-degree de Rham cohomology
of a compact oriented boundaryless manifold of dimension `k + k`: the wedge product
`H^k × H^k → H^(k+k)` followed by integration. -/
def intersectionForm : LinearMap.BilinForm ℝ (deRhamCohomology I M k) :=
  (wedge I M k k).compr₂ (integral o)

theorem intersectionForm_apply (x y : deRhamCohomology I M k) :
    intersectionForm o x y = integral o (wedge I M k k x y) :=
  (rfl)

/-- On the classes of two closed forms, the intersection form is `∫_M φ ∧ ψ`. -/
@[simp]
theorem intersectionForm_mk (φ ψ : closedForms I M k) :
    intersectionForm o (mk I k φ) (mk I k ψ) =
      integralTopForm o (RoughForm.wedge (φ.val : RoughForm I M ℝ k) ψ.val.val) := by
  rw [intersectionForm_apply, wedge_mk, integral_mk, SmoothForm.coe_wedge]

/-- **The intersection form is the Poincaré pairing.** On a compact manifold the comparison map
`H^k_c(M) → H^k_dR(M)` is bijective
(`TauCeti.compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective`), and the intersection
form of a class `x` and the image of a compactly supported class `y` is the Poincaré pairing of
`x` and `y`. -/
theorem intersectionForm_toDeRhamCohomology (x : deRhamCohomology I M k)
    (y : compactlySupportedDeRhamCohomology I M k) :
    intersectionForm o x (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M k y) =
      poincarePairing I M o x y := by
  obtain ⟨φ, rfl⟩ := mk_surjective I k x
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I k y
  rw [compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk, intersectionForm_mk,
    poincarePairing_mk]

/-- **The intersection form is graded symmetric**: `Q(y, x) = (-1)^(k k) Q(x, y)`. -/
theorem intersectionForm_swap (x y : deRhamCohomology I M k) :
    intersectionForm o y x = (-1 : ℝ) ^ (k * k) * intersectionForm o x y := by
  obtain ⟨φ, rfl⟩ := mk_surjective I k x
  obtain ⟨ψ, rfl⟩ := mk_surjective I k y
  rw [intersectionForm_mk, intersectionForm_mk, ← SmoothForm.coe_wedge, ← SmoothForm.coe_wedge,
    SmoothForm.wedge_eq_neg_one_pow_smul_wedge_comm ψ.val, Submodule.coe_smul,
    integralTopForm_smul]

/-- **The intersection form is symmetric in even middle degree.** -/
theorem isSymm_intersectionForm (hk : Even k) : (intersectionForm o).IsSymm :=
  LinearMap.BilinForm.isSymm_def.2 fun x y ↦ by
    rw [intersectionForm_swap o x y, (hk.mul_right k).neg_one_pow, one_mul]

/-- **The intersection form is alternating in odd middle degree.** -/
theorem isAlt_intersectionForm (hk : Odd k) : (intersectionForm o).IsAlt := fun x ↦ by
  have h := intersectionForm_swap o x x
  rw [(hk.mul hk).neg_one_pow, neg_one_mul] at h
  linarith

/-- **The quadratic form of the intersection form vanishes in odd middle degree**, since the form
is alternating there. -/
theorem toQuadraticMap_intersectionForm_of_odd (hk : Odd k) :
    (intersectionForm o).toQuadraticMap = 0 :=
  QuadraticMap.ext fun x ↦ isAlt_intersectionForm o hk x

/-- **Reversing the orientation negates the intersection form**, in every middle degree. -/
@[simp]
theorem intersectionForm_neg_orientation : intersectionForm (-o) = -intersectionForm o := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective I k x
  obtain ⟨ψ, rfl⟩ := mk_surjective I k y
  rw [LinearMap.neg_apply, LinearMap.neg_apply, intersectionForm_mk, intersectionForm_mk,
    integralTopForm_neg]

/-- **Reversing the orientation interchanges the two inertia indices** of the intersection form,
in every middle degree and with no metric, since it negates the form
(`TauCeti.deRhamCohomology.intersectionForm_neg_orientation`). In the Riemannian description of
the indices (`TauCeti.deRhamCohomology.sigPos_intersectionForm`), reversing the orientation
preserves the harmonic space and negates the Hodge star, interchanging its two eigenspaces. -/
theorem sigPos_intersectionForm_neg_orientation :
    sigPos (intersectionForm (-o)).toQuadraticMap = sigNeg (intersectionForm o).toQuadraticMap := by
  rw [intersectionForm_neg_orientation, LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg]

/-- **Reversing the orientation interchanges the two inertia indices** of the intersection form,
in every middle degree and with no metric, since it negates the form
(`TauCeti.deRhamCohomology.intersectionForm_neg_orientation`). In the Riemannian description of
the indices (`TauCeti.deRhamCohomology.sigNeg_intersectionForm`), reversing the orientation
preserves the harmonic space and negates the Hodge star, interchanging its two eigenspaces. -/
theorem sigNeg_intersectionForm_neg_orientation :
    sigNeg (intersectionForm (-o)).toQuadraticMap = sigPos (intersectionForm o).toQuadraticMap := by
  rw [intersectionForm_neg_orientation, LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg]

/-- **The intersection form is nondegenerate** (Poincaré duality), in every middle degree. -/
theorem intersectionForm_nondegenerate : (intersectionForm o).Nondegenerate := by
  -- Separating on the left is injectivity of the Poincaré pairing; the graded symmetry
  -- `TauCeti.deRhamCohomology.intersectionForm_swap` transfers it to the right.
  have hleft : (intersectionForm o).SeparatingLeft := fun x hx ↦
    (bijective_poincarePairing (k := k) (l := k) o).1 (LinearMap.ext fun y ↦ by
      rw [← intersectionForm_toDeRhamCohomology, hx, map_zero, LinearMap.zero_apply])
  refine ⟨hleft, fun y hy ↦ hleft y fun x ↦ ?_⟩
  rw [intersectionForm_swap, hy, mul_zero]

/-- **Classes pulled back from a manifold of smaller dimension are orthogonal.** If `f : M → N` is a
smooth map and `dim N < k + k`, the intersection form of `M` vanishes on the image of
`f^* : H^k_dR(N) → H^k_dR(M)`: a product of pullbacks is the pullback of a form of degree
`k + k` on `N`, which is zero. -/
theorem intersectionForm_map_map_eq_zero_of_finrank_lt {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N} (hf : ContMDiff I J ∞ f)
    (hN : Module.finrank ℝ E' < k + k) (x y : deRhamCohomology J N k) :
    intersectionForm o (map f hf k x) (map f hf k y) = 0 := by
  obtain ⟨φ, rfl⟩ := mk_surjective J k x
  obtain ⟨ψ, rfl⟩ := mk_surjective J k y
  rw [map_mk, map_mk, intersectionForm_mk, ← SmoothForm.coe_wedge, closedForms.coe_mpullback,
    closedForms.coe_mpullback, ← SmoothForm.mpullback_wedge,
    SmoothForm.eq_zero_of_finrank_lt hN (SmoothForm.wedge φ.val ψ.val), map_zero]
  exact integralTopForm_zero _

end TauCeti.deRhamCohomology
