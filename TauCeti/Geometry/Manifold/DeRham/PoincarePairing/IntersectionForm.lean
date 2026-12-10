/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
* For even `k` it is symmetric, since forms of even degree commute
  (`TauCeti.deRhamCohomology.isSymm_intersectionForm`), and nondegenerate by Poincaré duality
  (`TauCeti.deRhamCohomology.intersectionForm_nondegenerate`).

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

/-- **The intersection form is symmetric in even middle degree**, since forms of even degree
commute under the wedge product. -/
theorem isSymm_intersectionForm (hk : Even k) : (intersectionForm o).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun x y ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective I k x
  obtain ⟨ψ, rfl⟩ := mk_surjective I k y
  rw [intersectionForm_mk, intersectionForm_mk, ← SmoothForm.coe_wedge, ← SmoothForm.coe_wedge,
    SmoothForm.wedge_comm_of_even hk]

/-- **The intersection form is nondegenerate in even middle degree.** It is the Poincaré pairing
(`TauCeti.deRhamCohomology.intersectionForm_toDeRhamCohomology`), which is a perfect pairing
(`TauCeti.bijective_poincarePairing`), and it is symmetric. -/
theorem intersectionForm_nondegenerate (hk : Even k) :
    (intersectionForm o).Nondegenerate := by
  refine (isSymm_intersectionForm o hk).isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx ↦ ?_
  refine (bijective_poincarePairing (k := k) (l := k) o).1 (LinearMap.ext fun y ↦ ?_)
  rw [← intersectionForm_toDeRhamCohomology, hx, map_zero, LinearMap.zero_apply]

end TauCeti.deRhamCohomology
