/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension

/-!
# Smooth isotopy extension with prescribed support

`TauCeti.SmoothIsotopy.exists_diffeotopy_apply_eq_of_mem_nhdsSet` localizes relative isotopy
extension to a compact subset of a prescribed neighborhood of the moving track. Its proof applies
`TauCeti.SmoothIsotopy.exists_diffeotopy_apply_eq_of_forall_notMem` to the closed complement of the
interior of a compact neighborhood.

The PaperLib contributors' complex bigon push is a topological example of prescribing a
neighborhood for the support of an ambient isotopy.
[PaperLib's complex bigon push](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/BigonPush.lean#L1160-L1172)
-/

public section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [I.Boundaryless] [J.Boundaryless] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- **Isotopy extension with prescribed support.** Let `F` be a `C^n` isotopy through smooth
embeddings from a boundaryless manifold into a finite-dimensional boundaryless manifold. Let `A`
and `A₀` be compact subsets of the source, with `F` stationary on `A \ A₀`. For any neighborhood
`V` of the track `F '' (univ ×ˢ A₀)`, there is a compact set `K ⊆ V` whose interior contains the
track and a `C^m` ambient diffeotopy `Φ` fixing every point outside `interior K` at every time.
On `A` it realizes `F` after the time change `unitInterval.smoothTransition`, for `1 ≤ m` and
`m + 1 ≤ n`. -/
theorem SmoothIsotopy.exists_diffeotopy_apply_eq_of_mem_nhdsSet {n m : ℕ∞} [IsManifold I n M]
    {f₀ f₁ : C^n⟮I, M; J, N⟯} (F : SmoothIsotopy f₀ f₁) {A₀ A : Set M} {V : Set N}
    (hA₀ : IsCompact A₀) (hA : IsCompact A) (hV : V ∈ 𝓝ˢ (F '' (univ ×ˢ A₀)))
    (hstat : ∀ t, ∀ x ∈ A, x ∉ A₀ → F (t, x) = f₀ x) (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    ∃ (Φ : Diffeotopy J m N) (K : Set N), IsCompact K ∧ K ⊆ V ∧
      F '' (univ ×ˢ A₀) ⊆ interior K ∧ (∀ t, ∀ y ∉ interior K, Φ (t, y) = y) ∧
      ∀ t, ∀ x ∈ A, Φ (t, f₀ x) = F (unitInterval.smoothTransition t, x) := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  have hT : IsCompact (F '' (univ ×ˢ A₀)) :=
    (isCompact_univ.prod hA₀).image F.contMDiff.continuous
  obtain ⟨K, ⟨hKnhds, hK⟩, hKV⟩ := hT.nhdsSet_basis_isCompact.mem_iff.mp hV
  have hTK : F '' (univ ×ˢ A₀) ⊆ interior K := subset_interior_iff_mem_nhdsSet.mpr hKnhds
  obtain ⟨Φ, -, -, -, hΦ, hfix⟩ := F.exists_diffeotopy_apply_eq_of_forall_notMem
    (C := (interior K)ᶜ) hA₀ hA isOpen_interior.isClosed_compl
    (fun t x hx ↦ notMem_compl_iff.2 (hTK ⟨(t, x), ⟨mem_univ _, hx⟩, rfl⟩)) hstat hm hmn
  exact ⟨Φ, K, hK, hKV, hTK, hfix, hΦ⟩

end TauCeti
