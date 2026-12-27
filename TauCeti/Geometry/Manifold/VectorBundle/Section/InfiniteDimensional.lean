/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module

/-!
# The space of smooth sections is infinite dimensional

Let `V` be a real vector bundle of nonzero rank over a Hausdorff manifold `M` with infinitely many
points, for instance a nonempty manifold of positive dimension
(`ModelWithCorners.infinite_of_nontrivial`). For any finite set of points, bump functions give
sections each of which is nonzero at exactly one of them, and these are linearly independent. So
the space of `C^n` sections of `V` is infinite dimensional
(`ContMDiffSection.not_finiteDimensional`). The manifold may have a boundary and need not be
compact, and the rank of `V` may be infinite.
-/

public section

open Bundle Module
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- For a point `x` outside a closed set `S`, some `C^n` section of a bundle of nonzero rank is
nonzero at `x` and vanishes on `S`. -/
theorem exists_apply_ne_zero_and_forall_mem_eq_zero [Nontrivial F] {n : ℕ∞ω} [ENat.LEInfty n]
    [IsManifold I n M] [ContMDiffVectorBundle n F V I] {S : Set M} (hS : IsClosed S) {x : M}
    (hx : x ∉ S) : ∃ s : Cₛ^n⟮I; F, V⟯, s x ≠ 0 ∧ ∀ y ∈ S, s y = 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : F)
  let e := (trivializationAt F V x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt F V x)
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F n (e.symm w)
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hS.isOpen_compl.mem_nhds hx)
  refine ⟨⟨fun y ↦ f y • s y, f.contMDiff_of_isManifold.smul_section hs⟩, ?_, fun y hy ↦ ?_⟩
  · simpa [hsx] using hw
  · have : f y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hf h hy
    simp [this]

/-- **The space of `C^n` sections is infinite dimensional**, `n ≤ ∞`, for a bundle of nonzero rank
over a manifold with infinitely many points. -/
theorem not_finiteDimensional [Infinite M] [Nontrivial F] (n : ℕ∞ω) [ENat.LEInfty n]
    [IsManifold I n M] [ContMDiffVectorBundle n F V I] :
    ¬ FiniteDimensional ℝ Cₛ^n⟮I; F, V⟯ := by
  intro _
  let p := Infinite.natEmbedding M
  -- Sections `s i`, for `i ≤ d = dim Γ(V)`, nonzero at the `i`-th point and zero at the others.
  let d := finrank ℝ Cₛ^n⟮I; F, V⟯
  have h (i : Fin (d + 1)) := exists_apply_ne_zero_and_forall_mem_eq_zero (I := I) (F := F) (V := V)
    (n := n) (S := (fun j : Fin (d + 1) ↦ p j) '' {j | j ≠ i})
    (Set.toFinite _).isClosed (x := p i) (by
      rintro ⟨j, hj, hji⟩
      exact hj (Fin.ext (p.injective hji)))
  choose s hs hs₀ using h
  have hli : LinearIndependent ℝ s := by
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have hi := congrArg (evalLinearMap I F n V (p i)) hc
    rw [map_sum, Finset.sum_eq_single i, map_smul, map_zero, evalLinearMap_apply] at hi
    · exact (smul_eq_zero.1 hi).resolve_right (hs i)
    · intro j _ hj
      rw [map_smul, evalLinearMap_apply, hs₀ j _ ⟨i, hj.symm, rfl⟩, smul_zero]
    · simp
  simpa [d] using hli.fintype_card_le_finrank

end ContMDiffSection
