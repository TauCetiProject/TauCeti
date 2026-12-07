/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic

/-!
# Naturality of the Laplacian of a differential and a codifferential

The Laplacian `δ D + D δ` of a pair of operator families (`TauCeti.SmoothForm.laplacian`)
commutes with pullback along a smooth map `φ` as soon as each of the two families does
(`TauCeti.SmoothForm.laplacian_mpullback`). No metric is involved: the statement only uses how
the Laplacian is assembled from `D` and `δ` in each degree. It is applied to the Hodge Laplacian
and the Witten Laplacian under local Riemannian isometries.

## Main results

* `TauCeti.SmoothForm.laplacian_mpullback`: if pullback intertwines the differentials and the
  codifferentials, it intertwines their Laplacians.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {m : ℕ} {φ : M → N}

/-- **The Laplacian commutes with pullback when its two operator families do.** If smooth pullback
along `φ` intertwines the differentials `D'` on `N` with `D` on `M` and the codifferentials `δ'`
with `δ`, it intertwines the Laplacians `δ' D' + D' δ'` and `δ D + D δ`. -/
theorem laplacian_mpullback (hφ : ContMDiff I J ∞ φ)
    {D : ∀ k, SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ (k + 1)}
    {δ : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm I M ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k}
    {D' : ∀ k, SmoothForm J N ℝ k →ₗ[ℝ] SmoothForm J N ℝ (k + 1)}
    {δ' : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm J N ℝ (k + 1) →ₗ[ℝ] SmoothForm J N ℝ k}
    (hD : ∀ k (α : SmoothForm J N ℝ k), D k (mpullback φ hφ α) = mpullback φ hφ (D' k α))
    (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (β : SmoothForm J N ℝ (k + 1)),
      δ hkl (mpullback φ hφ β) = mpullback φ hφ (δ' hkl β))
    {k l : ℕ} (hkl : k + l = m) (α : SmoothForm J N ℝ k) :
    laplacian D δ hkl (mpullback φ hφ α) = mpullback φ hφ (laplacian D' δ' hkl α) := by
  match k, l, hkl with
  | 0, 0, hkl => simp [laplacian_zero_zero]
  | 0, l + 1, hkl =>
    rw [laplacian_zero_add_one D δ hkl (by omega), laplacian_zero_add_one D' δ' hkl (by omega),
      hD, hδ]
  | k + 1, 0, hkl =>
    rw [laplacian_add_one_zero D δ hkl, laplacian_add_one_zero D' δ' hkl, hδ, hD]
  | k + 1, l + 1, hkl =>
    rw [laplacian_add_one_add_one D δ hkl (by omega),
      laplacian_add_one_add_one D' δ' hkl (by omega), map_add, hD, hδ, hδ, hD]

end TauCeti.SmoothForm
