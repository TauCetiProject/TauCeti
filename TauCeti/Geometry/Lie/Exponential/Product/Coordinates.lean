/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CurveProduct
public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic

/-!
# Ordered exponential product coordinates

The ordered product of the one-parameter subgroups of a finite family `v` in the Lie algebra,
indexed by a finite linear order, at independent times. When `v` is a basis it gives coordinates
of the second kind at the identity. It is the ordered product `TauCeti.curveProd` of the curves
`s ↦ lieExp (s • v i)`, and its differential and the local diffeomorphism are those of a general
ordered product of curves.

## Main results

* `lieExpProd_def`: the product of the one-parameter subgroups at the given times.
* `lieExpProd_eq_curveProd`: it is an ordered product of curves.
* `lieExpProd_mem`: a submonoid containing every factor contains the product.
* `lieExpProd_zero` and `lieExpProd_single`: evaluation at zero and on a coordinate axis.
* `contMDiff_lieExpProd`: the product is smooth for any ordered family.
* `mfderiv_lieExpProd_zero_apply`: its differential at zero sends `t` to `∑ i, t i • v i`.
* `Module.Basis.isLocalDiffeomorphAt_lieExpProd_zero`: for a basis the product is a local
  diffeomorphism at zero.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 20.8 and Theorem 4.5.
* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), Theorem 3.1, step (1).
-/

public section

open Set
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]
  {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The ordered exponential product `lieExp (t i₁ • v i₁) * ⋯ * lieExp (t iₙ • v iₙ)` of the
one-parameter subgroups of `v`, with the indices `i₁ < ⋯ < iₙ` in increasing order, at independent
times `t`. When `v` is a basis it gives local coordinates of the second kind at the identity
(`Module.Basis.isLocalDiffeomorphAt_lieExpProd_zero`). -/
noncomputable def lieExpProd (v : ι → LeftInvariantDerivation I G) (t : ι → ℝ) : G :=
  ((Finset.univ.sort (· ≤ ·)).map fun i ↦ lieExp (t i • v i)).prod

/-- The ordered exponential product at `t` is the product of the factors `lieExp (t i • v i)` in
increasing order of `i`; the body of `lieExpProd` is not exposed to importing modules. -/
theorem lieExpProd_def (v : ι → LeftInvariantDerivation I G) (t : ι → ℝ) :
    lieExpProd v t = ((Finset.univ.sort (· ≤ ·)).map fun i ↦ lieExp (t i • v i)).prod :=
  (rfl)

/-- A submonoid containing each factor `lieExp (t i • v i)` contains their ordered product. -/
theorem lieExpProd_mem {S : Type*} [SetLike S G] [SubmonoidClass S G] {s : S}
    {v : ι → LeftInvariantDerivation I G} {t : ι → ℝ}
    (h : ∀ i, lieExp (t i • v i) ∈ s) : lieExpProd v t ∈ s := by
  rw [lieExpProd_def]
  exact list_prod_mem fun _ hg ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact h i

/-- The ordered exponential product is the ordered product of the one-parameter subgroups. -/
theorem lieExpProd_eq_curveProd (v : ι → LeftInvariantDerivation I G) :
    lieExpProd v = curveProd fun i (s : ℝ) ↦ lieExp (s • v i) :=
  funext fun t ↦ (lieExpProd_def v t).trans
    (curveProd_def (fun i (s : ℝ) ↦ lieExp (s • v i)) t).symm

/-- The ordered exponential product at zero times is the identity. -/
@[simp] theorem lieExpProd_zero (v : ι → LeftInvariantDerivation I G) :
    lieExpProd v 0 = 1 := by simp [lieExpProd_def]

/-- The product of the given one-parameter subgroups is smooth in the time coordinates. -/
theorem contMDiff_lieExpProd (v : ι → LeftInvariantDerivation I G) :
    ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ (lieExpProd v) := by
  rw [lieExpProd_eq_curveProd]
  exact contMDiff_curveProd fun i ↦ contMDiff_lieExp_smul (v i)

/-- Along the `i`-th coordinate axis the product is the one-parameter subgroup of `v i`. -/
@[simp]
theorem lieExpProd_single (v : ι → LeftInvariantDerivation I G) (i : ι) (s : ℝ) :
    lieExpProd v (Pi.single i s) = lieExp (s • v i) := by
  rw [lieExpProd_eq_curveProd]
  exact curveProd_single (fun j ↦ by simp) i s

/-- The differential at `0` of the product sends a tangent vector `t` to the combination
`∑ i, t i • v i`, read in the tangent space at the identity. -/
theorem mfderiv_lieExpProd_zero_apply (v : ι → LeftInvariantDerivation I G) (t : ι → ℝ) :
    mfderiv 𝓘(ℝ, ι → ℝ) I (lieExpProd v) 0 t =
      leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (∑ i, t i • v i) := by
  rw [lieExpProd_eq_curveProd]
  refine (mfderiv_curveProd_zero_apply (c := fun i (s : ℝ) ↦ lieExp (s • v i))
    (w := fun i ↦ leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint (v i)) (fun i ↦ by simp)
    (fun i ↦ hasMFDerivAt_lieExp_smul_zero (v i)) t).trans ?_
  exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ map_smul _ (t i) (v i))).symm

/-- An ordered basis of the Lie algebra gives local coordinates of the second kind at the
identity: the ordered exponential product of the basis is a local diffeomorphism at zero. -/
theorem _root_.Module.Basis.isLocalDiffeomorphAt_lieExpProd_zero
    (v : Module.Basis ι ℝ (LeftInvariantDerivation I G)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ι → ℝ) I ∞ (lieExpProd v) 0 := by
  rw [lieExpProd_eq_curveProd]
  refine isLocalDiffeomorphAt_curveProd_zero (by simp)
    (v.map (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint))
    (fun i ↦ by simp) (fun i ↦ contMDiff_lieExp_smul (v i)) fun i ↦ ?_
  rw [Module.Basis.map_apply]
  exact hasMFDerivAt_lieExp_smul_zero (v i)

end TauCeti
