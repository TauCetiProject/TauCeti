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
is carried to the Laplacian `δ' D' + D' δ'` by any degree-preserving additive family of maps of
forms that carries `D` to `D'` and `δ` to `δ'`
(`TauCeti.SmoothForm.map_laplacian_of_intertwining`). In particular it commutes with pullback
along a smooth map `φ` as soon as each of the two families does
(`TauCeti.SmoothForm.laplacian_mpullback`). No metric is involved: the statements only use how
the Laplacian is assembled from `D` and `δ` in each degree. Pullback is applied to the Hodge
Laplacian and the Witten Laplacian under local Riemannian isometries, and conjugation of the
coefficients to the Dolbeault Laplacians.

## Main results

* `TauCeti.SmoothForm.map_laplacian_of_intertwining`: a degree-preserving family of additive maps
  that intertwines the differentials and the codifferentials intertwines their Laplacians.
* `TauCeti.SmoothForm.laplacian_mpullback`: if pullback intertwines the differentials and the
  codifferentials, it intertwines their Laplacians.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  {m : ℕ}

/-- **A degree-preserving map intertwines two Laplacians** `δD + Dδ` and `δ'D' + D'δ'` as soon as
it intertwines the differentials and the codifferentials: if a family `T` of additive maps from
`k`-forms on `M` to `k`-forms on `N` satisfies `T(Dα) = D'(Tα)` and `T(δβ) = δ'(Tβ)` in all
degrees, then `T(Δα) = Δ'(Tα)`. This is the degree-preserving counterpart of
`TauCeti.SmoothForm.map_laplacian`; pullback (`TauCeti.SmoothForm.laplacian_mpullback`) and
conjugation of complex coefficients
(`TauCeti.SmoothAlmostComplexStructure.mapCoeff_conj_delBarLaplacian`) are such families. -/
theorem map_laplacian_of_intertwining [IsManifold I 1 M] [IsManifold J 1 N]
    {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G']
    [NormedSpace ℝ G'] {S S' : Type*} [Semiring S] [Module S G] [ContinuousConstSMul S G]
    [SMulCommClass ℝ S G] [Semiring S'] [Module S' G'] [ContinuousConstSMul S' G']
    [SMulCommClass ℝ S' G']
    {D : ∀ k, SmoothForm I M G k →ₗ[S] SmoothForm I M G (k + 1)}
    {δ : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm I M G (k + 1) →ₗ[S] SmoothForm I M G k}
    {D' : ∀ k, SmoothForm J N G' k →ₗ[S'] SmoothForm J N G' (k + 1)}
    {δ' : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm J N G' (k + 1) →ₗ[S'] SmoothForm J N G' k}
    (T : ∀ k, SmoothForm I M G k →+ SmoothForm J N G' k)
    (hD : ∀ k (α : SmoothForm I M G k), T (k + 1) (D k α) = D' k (T k α))
    (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (β : SmoothForm I M G (k + 1)),
      T k (δ hkl β) = δ' hkl (T (k + 1) β))
    {k l : ℕ} (hkl : k + l = m) (α : SmoothForm I M G k) :
    T k (laplacian D δ hkl α) = laplacian D' δ' hkl (T k α) := by
  match k, l, hkl with
  | 0, 0, hkl => simp [laplacian_zero_zero]
  | 0, l + 1, hkl =>
    rw [laplacian_zero_add_one D δ hkl (by omega), laplacian_zero_add_one D' δ' hkl (by omega),
      hδ, hD]
  | k + 1, 0, hkl =>
    rw [laplacian_add_one_zero D δ hkl, laplacian_add_one_zero D' δ' hkl, hD, hδ]
  | k + 1, l + 1, hkl =>
    rw [laplacian_add_one_add_one D δ hkl (by omega),
      laplacian_add_one_add_one D' δ' hkl (by omega), map_add, hδ, hD, hD, hδ]

/-- **The Laplacian commutes with pullback when its two operator families do.** If smooth pullback
along `φ` intertwines the differentials `D'` on `N` with `D` on `M` and the codifferentials `δ'`
with `δ`, it intertwines the Laplacians `δ' D' + D' δ'` and `δ D + D δ`, for `G`-valued forms and
`S`-linear families on both manifolds. -/
theorem laplacian_mpullback [IsManifold I ∞ M] [IsManifold J ∞ N] {φ : M → N}
    (hφ : ContMDiff I J ∞ φ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Type*} [Semiring S] [Module S G] [ContinuousConstSMul S G] [SMulCommClass ℝ S G]
    {D : ∀ k, SmoothForm I M G k →ₗ[S] SmoothForm I M G (k + 1)}
    {δ : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm I M G (k + 1) →ₗ[S] SmoothForm I M G k}
    {D' : ∀ k, SmoothForm J N G k →ₗ[S] SmoothForm J N G (k + 1)}
    {δ' : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm J N G (k + 1) →ₗ[S] SmoothForm J N G k}
    (hD : ∀ k (α : SmoothForm J N G k), D k (mpullback φ hφ α) = mpullback φ hφ (D' k α))
    (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (β : SmoothForm J N G (k + 1)),
      δ hkl (mpullback φ hφ β) = mpullback φ hφ (δ' hkl β))
    {k l : ℕ} (hkl : k + l = m) (α : SmoothForm J N G k) :
    laplacian D δ hkl (mpullback φ hφ α) = mpullback φ hφ (laplacian D' δ' hkl α) :=
  (map_laplacian_of_intertwining (fun _ ↦ (mpullback φ hφ).toAddMonoidHom)
    (fun k α ↦ (hD k α).symm) (fun hkl β ↦ (hδ hkl β).symm) hkl α).symm

end TauCeti.SmoothForm
