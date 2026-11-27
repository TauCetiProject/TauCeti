/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Finite Parseval frames of sections over a compact set

Let `V` be a `C^n` Riemannian vector bundle of finite rank over a finite-dimensional Hausdorff
manifold `M`, and `K` a compact subset of `M`. This file shows that there are finitely many
compactly supported `C^n` sections `sᵢ` of `V` forming a **Parseval frame** of every fibre over
`K`: `y = ∑ᵢ ⟪sᵢ(x), y⟫ sᵢ(x)` for all `x ∈ K` and `y ∈ V x`
(`IsCompact.exists_sum_inner_smul_apply_eq`).

The sections are `gⱼ eⱼₐ`, where the `eⱼₐ` are orthonormal frames near points `cⱼ`
(`TauCeti.exists_nhds_orthonormal_sections`) and the `gⱼ` are smooth functions with compact
supports in their domains such that `∑ⱼ gⱼ² = 1` on `K` (`IsCompact.exists_sum_sq_eq_one`). Then
`∑ⱼ ∑ₐ ⟪gⱼ eⱼₐ, y⟫ gⱼ eⱼₐ = ∑ⱼ gⱼ² y = y`.

Such a frame turns operators between sections of bundles into finite matrices of scalar operators:
every section `u` is the finite sum `∑ᵢ ⟪sᵢ, u⟫ sᵢ` over `K`. Unlike frames read off
trivializations, its coefficients are the pairings with the frame sections themselves, which is
what makes it compatible with adjoints.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]

/-- **Finite Parseval frames of sections.** Let `V` be a `C^n` Riemannian vector bundle of finite
rank over a finite-dimensional Hausdorff manifold, and `K` a compact subset of the base. There are
finitely many compactly supported `C^n` sections `sᵢ` of `V` such that
`y = ∑ᵢ ⟪sᵢ(x), y⟫ sᵢ(x)` for every `x ∈ K` and every `y ∈ V x`. -/
theorem IsCompact.exists_sum_inner_smul_apply_eq {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (s : Fin N → Cₛ^n⟮I; F, V⟯), (∀ i, IsCompact (s i).tsupport) ∧
      ∀ x ∈ K, ∀ y : V x, ∑ i, ⟪s i x, y⟫ • s i x = y := by
  choose U hU _ e he using fun x : M ↦
    TauCeti.exists_nhds_orthonormal_sections (I := I) (n := n) (F := F) (V := V) x
  obtain ⟨ι, _, c, g, hg, hg1⟩ := hK.exists_sum_sq_eq_one I (U := U) fun x _ ↦ hU x
  -- The cut-off frames `gⱼ eⱼₐ`, indexed by `ι × Fin (finrank ℝ F)` and then by `Fin N`.
  set g' : ι → C^n⟮I, M; ℝ⟯ := fun j ↦ ⟨g j, (g j).contMDiff.of_le ENat.LEInfty.out⟩
  set t : ι × Fin (Module.finrank ℝ F) → Cₛ^n⟮I; F, V⟯ := fun p ↦ g' p.1 • e (c p.1) p.2
  set σ := Fintype.equivFin (ι × Fin (Module.finrank ℝ F))
  refine ⟨_, t ∘ σ.symm, fun i ↦ ?_, fun x hx y ↦ ?_⟩
  · exact (hg (σ.symm i).1).1.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _)
      ((ContMDiffSection.tsupport_smul_function_subset _ _).trans inter_subset_left)
  -- Each `j` contributes `gⱼ(x)² y`: where `gⱼ(x) ≠ 0`, `x` lies in the domain of the orthonormal
  -- frame `eⱼ`.
  have key (j : ι) : ∑ a, ⟪t (j, a) x, y⟫ • t (j, a) x = (g j x ^ 2) • y := by
    by_cases hj : g j x = 0
    · refine (Finset.sum_eq_zero fun a _ ↦ ?_).trans (by simp [hj])
      rw [ContMDiffSection.smul_apply]
      simp [g', hj]
    obtain ⟨hon, hsp⟩ := he (c j) x ((hg j).2 (subset_tsupport _ hj))
    conv_rhs => rw [← (OrthonormalBasis.mk hon hsp).sum_repr' y, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ContMDiffSection.smul_apply]
    simp only [g', ContMDiffMap.coeFn_mk, inner_smul_left, OrthonormalBasis.coe_mk,
      RCLike.conj_to_real, smul_smul]
    congr 1
    ring
  simp only [Function.comp_apply]
  rw [σ.symm.sum_comp (fun p ↦ ⟪t p x, y⟫ • t p x), Fintype.sum_prod_type,
    Finset.sum_congr rfl fun j _ ↦ key j, ← Finset.sum_smul, hg1 x hx, one_smul]
